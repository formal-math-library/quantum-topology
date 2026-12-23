import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule.Category
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.Valuation.RamificationGroup

universe u

open TensorProduct Module CategoryTheory
open scoped Isocrystal

noncomputable section

/-- The standing data of §4.2: `K₀ = Frac W(k) → L₀ → L`, both extensions algebraic (`L ⊆ K̄` in
the source), the Frobenius `σ` of `L₀` (bijective, extending that of `K₀`), `G` (`= G_{L/K}`)
acting on `L` and `L₀` compatibly, fixing `K₀`, commuting with `σ`; `𝒪_{L₀}` is unramified
(`𝔪 = (p)`) and `σ x ≡ x^p mod p` on it. `L₀` sits in `L` as the maximal unramified
subextension: `𝒪_{L₀} = 𝒪_L ∩ L₀`, `W(k) ⊆ 𝒪_{L₀}`, and the residue map `k_{L₀} → k_L` is
surjective (every `y ∈ 𝒪_L` is congruent mod `𝔪_L` to some `x ∈ 𝒪_{L₀}`).
See more: Fontaine, Représentations p-adiques semi-stables, §4.2, unnumbered setup (p. 144).
Catalogue: nt-con-k-0-l-k-l-l-0-g-l-k-g-l-standing-notation-for-4-2. -/
structure UnramifiedFrobenius (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (L₀ L G : Type*) [Field L₀] [Field L] [Algebra K(p, k) L₀] [Algebra L₀ L]
    [Group G] [MulSemiringAction G L₀] [MulSemiringAction G L] where
  /-- The Frobenius `σ` of `L₀`. -/
  σ : L₀ →+* L₀
  bijective : Function.Bijective σ
  σ_algebraMap : ∀ x, σ (algebraMap K(p, k) L₀ x) =
    algebraMap K(p, k) L₀ (WittVector.FractionRing.frobenius p k x)
  smul_algebraMap : ∀ (g : G) x, g • algebraMap K(p, k) L₀ x = algebraMap K(p, k) L₀ x
  algebraMap_smul : ∀ (g : G) a, algebraMap L₀ L (g • a) = g • algebraMap L₀ L a
  σ_smul : ∀ (g : G) a, σ (g • a) = g • σ a
  /-- `L₀` is algebraic over `K₀`. -/
  isAlgebraic_L₀ : Algebra.IsAlgebraic K(p, k) L₀
  /-- `L` is algebraic over `L₀`. -/
  isAlgebraic_L : Algebra.IsAlgebraic L₀ L
  /-- The valuation ring `𝒪_{L₀}`. -/
  integers : ValuationSubring L₀
  /-- The valuation ring `𝒪_L`. -/
  integersL : ValuationSubring L
  comap_integersL : integersL.comap (algebraMap L₀ L) = integers
  residue_surjective : ∀ y ∈ integersL, ∃ x ∈ integers,
    y - algebraMap L₀ L x ∈ integersL.nonunits
  algebraMap_witt_mem : ∀ w : WittVector p k,
    algebraMap K(p, k) L₀ (algebraMap (WittVector p k) K(p, k) w) ∈ integers
  maximalIdeal_eq : IsLocalRing.maximalIdeal integers = Ideal.span {(p : integers)}
  σ_congr : ∀ x ∈ integers, ∃ y ∈ integers, σ x = x ^ p + p * y

/-- `Γ₀ = ⟨φ, U | Uφ = φU^p⟩`, with `φ = of 0` and `U = of 1`.
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 4.2.3 (p. 145).
Catalogue: nt-con-0-u-u-u-p-and-l-k-0-g-l-k-acting-on-l-0. -/
abbrev FrobeniusMonodromyGroup (p : ℕ) : Type :=
  PresentedGroup {FreeGroup.of (1 : Fin 2) * .of 0 * (FreeGroup.of 0 * .of 1 ^ p)⁻¹}

/-- The exponent of `φ` on `Γ₀`: `φ ↦ 1`, `U ↦ 0` (`U^r φ^s ↦ s`).
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 4.2.3 (p. 145).
Catalogue: nt-con-0-u-u-u-p-and-l-k-0-g-l-k-acting-on-l-0. -/
def FrobeniusMonodromyGroup.degree (p : ℕ) : FrobeniusMonodromyGroup p →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := ![Multiplicative.ofAdd 1, 1]) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, mul_inv_rev, map_mul,
      FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      one_mul, map_inv, map_pow, one_pow, inv_one, mul_inv_cancel]

variable {p : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} [RingHomSurjective σ] {G : Type*}
  [Group G] [MulSemiringAction G L₀] {D D₁ D₂ : Type*} [AddCommGroup D] [Module L₀ D]
  [AddCommGroup D₁] [Module L₀ D₁] [AddCommGroup D₂] [Module L₀ D₂]

variable (p G) in
/-- `Γ_{L/K} = Γ₀ × G_{L/K}` acting on `L₀`: `(U^r φ^s, g)(λ) = σ^s(gλ)` (`σ` bijective, `σg = gσ`).
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 4.2.3 (p. 145).
Catalogue: nt-con-0-u-u-u-p-and-l-k-0-g-l-k-acting-on-l-0. -/
def FrobeniusMonodromyGroup.toRingAut (hσ : Function.Bijective σ)
    (hσG : ∀ (g : G) (a : L₀), σ (g • a) = g • σ a) : FrobeniusMonodromyGroup p × G →* RingAut L₀ :=
  ((zpowersHom _ (RingEquiv.ofBijective σ hσ)).comp (degree p)).noncommCoprod
    (MulSemiringAction.toRingAut G L₀) fun γ g => by
      simp only [MonoidHom.comp_apply, zpowersHom_apply]
      exact Commute.zpow_left (RingEquiv.ext fun a => hσG g a) _

namespace PhiNGModule

/-- A morphism of `(φ, N, G_{L/K})`-modules: an `L₀`-linear map commuting with `φ`, `N` and `G`.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
@[ext] structure Hom (M₁ : PhiNGModule p σ G D₁) (M₂ : PhiNGModule p σ G D₂) where
  /-- The underlying `L₀`-linear map. -/
  toLinearMap : D₁ →ₗ[L₀] D₂
  map_phi : ∀ d, toLinearMap (M₁.phi d) = M₂.phi (toLinearMap d)
  map_monodromy : ∀ d, toLinearMap (M₁.monodromy d) = M₂.monodromy (toLinearMap d)
  map_act : ∀ g d, toLinearMap (M₁.act g d) = M₂.act g (toLinearMap d)

namespace Hom

variable {M₁ : PhiNGModule p σ G D₁} {M₂ : PhiNGModule p σ G D₂}

/-- The zero morphism.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : Zero (Hom M₁ M₂) :=
  ⟨⟨0, fun _ => (map_zero _).symm, fun _ => (map_zero _).symm, fun _ _ => (map_zero _).symm⟩⟩

/-- The sum of morphisms: the sum of the underlying linear maps.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : Add (Hom M₁ M₂) :=
  ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap,
    fun d => by simp only [LinearMap.add_apply, f.map_phi, g.map_phi, map_add],
    fun d => by simp only [LinearMap.add_apply, f.map_monodromy, g.map_monodromy, map_add],
    fun _ d => by simp only [LinearMap.add_apply, f.map_act, g.map_act, map_add]⟩⟩

/-- The negative of a morphism: the negative of the underlying linear map.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : Neg (Hom M₁ M₂) :=
  ⟨fun f => ⟨-f.toLinearMap,
    fun d => by simp only [LinearMap.neg_apply, f.map_phi, map_neg],
    fun d => by simp only [LinearMap.neg_apply, f.map_monodromy, map_neg],
    fun _ d => by simp only [LinearMap.neg_apply, f.map_act, map_neg]⟩⟩

/-- The difference of morphisms: the difference of the underlying linear maps.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : Sub (Hom M₁ M₂) :=
  ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap,
    fun d => by simp only [LinearMap.sub_apply, f.map_phi, g.map_phi, map_sub],
    fun d => by simp only [LinearMap.sub_apply, f.map_monodromy, g.map_monodromy, map_sub],
    fun _ d => by simp only [LinearMap.sub_apply, f.map_act, g.map_act, map_sub]⟩⟩

/-- `n • f` for `n ∈ ℕ`, on the underlying linear map.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : SMul ℕ (Hom M₁ M₂) :=
  ⟨fun n f => ⟨n • f.toLinearMap,
    fun d => by simp only [LinearMap.smul_apply, f.map_phi, map_nsmul],
    fun d => by simp only [LinearMap.smul_apply, f.map_monodromy, map_nsmul],
    fun _ d => by simp only [LinearMap.smul_apply, f.map_act, map_nsmul]⟩⟩

/-- `n • f` for `n ∈ ℤ`, on the underlying linear map.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : SMul ℤ (Hom M₁ M₂) :=
  ⟨fun n f => ⟨n • f.toLinearMap,
    fun d => by simp only [LinearMap.smul_apply, f.map_phi, map_zsmul],
    fun d => by simp only [LinearMap.smul_apply, f.map_monodromy, map_zsmul],
    fun _ d => by simp only [LinearMap.smul_apply, f.map_act, map_zsmul]⟩⟩

/-- Morphisms `D₁ → D₂` form an abelian group under the operations of the linear maps.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : AddCommGroup (Hom M₁ M₂) :=
  Function.Injective.addCommGroup toLinearMap (fun _ _ => Hom.ext) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable {F : Type*} [Field F] [Algebra F L₀]
  [hF : Fact (∀ c : F, σ (algebraMap F L₀ c) = algebraMap F L₀ c ∧
    ∀ g : G, g • algebraMap F L₀ c = algebraMap F L₀ c)]

/-- `c • f` for `c` in a field `F → L₀` fixed by `σ` and `G` (`ℚ_p` in the source).
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : SMul F (Hom M₁ M₂) :=
  ⟨fun c f => ⟨algebraMap F L₀ c • f.toLinearMap,
    fun d => by simp only [LinearMap.smul_apply, f.map_phi, map_smulₛₗ, (hF.out c).1],
    fun d => by simp only [LinearMap.smul_apply, f.map_monodromy, map_smul],
    fun g d => by simp only [LinearMap.smul_apply, f.map_act, map_smulₛₗ,
      MulSemiringAction.toRingHom_apply, (hF.out c).2 g]⟩⟩

/-- The `F`-vector space of morphisms (`F` fixed by `σ` and `G`; `ℚ_p` in the source).
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : Module F (Hom M₁ M₂) where
  one_smul f := Hom.ext (by
    change algebraMap F L₀ 1 • f.toLinearMap = f.toLinearMap; rw [map_one, one_smul])
  mul_smul a b f := Hom.ext (by
    change algebraMap F L₀ (a * b) • f.toLinearMap = algebraMap F L₀ a • algebraMap F L₀ b •
      f.toLinearMap
    rw [map_mul, mul_smul])
  smul_zero a := Hom.ext (smul_zero (algebraMap F L₀ a))
  smul_add a f g := Hom.ext (smul_add (algebraMap F L₀ a) f.toLinearMap g.toLinearMap)
  add_smul a b f := Hom.ext (by
    change algebraMap F L₀ (a + b) • f.toLinearMap = algebraMap F L₀ a • f.toLinearMap +
      algebraMap F L₀ b • f.toLinearMap
    rw [map_add, add_smul])
  zero_smul f := Hom.ext (by
    change algebraMap F L₀ 0 • f.toLinearMap = 0; rw [map_zero, zero_smul])

end Hom

/-- The internal Hom `Hom_{L₀}(D₁, D₂)` (`φ₁` bijective, as on `Mod`): `φ(η) = φ₂ ∘ η ∘ φ₁⁻¹`,
`N(η) = N₂ ∘ η - η ∘ N₁`, `(g η)(d) = g η(g⁻¹ d)`.
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.4 (p. 146).
Catalogue: nt-con-unit-object-l-0-and-tensor-product-internal-hom-of-n-g-l-k-m. -/
def ihom (M₁ : PhiNGModule p σ G D₁) (M₂ : PhiNGModule p σ G D₂)
    (hφ₁ : Function.Bijective M₁.phi) : PhiNGModule p σ G (D₁ →ₗ[L₀] D₂) where
  phi :=
    { toFun := fun η =>
        { toFun := fun d => M₂.phi (η (M₁.phiInv hφ₁ d))
          map_add' := fun x y => by simp only [map_add]
          map_smul' := fun c x => by
            simp only [map_smulₛₗ, RingHom.id_apply]
            exact congrArg (· • M₂.phi (η (M₁.phiInv hφ₁ x))) ((RingEquiv.ofBijective σ
              ⟨σ.injective, RingHomSurjective.is_surjective⟩).apply_symm_apply c) }
      map_add' := fun η η' => by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun c η => by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smulₛₗ] }
  phi_injective η η' h := LinearMap.ext fun x => M₂.phi_injective (by
    simpa only [phiInv, LinearMap.coe_mk, AddHom.coe_mk, Function.leftInverse_surjInv hφ₁ x]
      using LinearMap.congr_fun h (M₁.phi x))
  monodromy :=
    { toFun := fun η => M₂.monodromy ∘ₗ η - η ∘ₗ M₁.monodromy
      map_add' := fun η η' => by
        ext; simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
        abel
      map_smul' := fun c η => by
        ext; simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          map_smul, RingHom.id_apply, smul_sub] }
  monodromy_phi η := LinearMap.ext fun d => by
    have h : M₁.phiInv hφ₁ (M₁.monodromy d) = p • M₁.monodromy (M₁.phiInv hφ₁ d) := hφ₁.1 (by
      simp only [phiInv, LinearMap.coe_mk, AddHom.coe_mk, map_nsmul, Function.surjInv_eq hφ₁.2]
      rw [← M₁.monodromy_phi, Function.surjInv_eq hφ₁.2])
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, h, M₂.monodromy_phi, map_nsmul, map_sub, smul_sub]
  act g :=
    { toFun := fun η =>
        { toFun := fun d => M₂.act g (η (M₁.act g⁻¹ d))
          map_add' := fun x y => by simp only [map_add]
          map_smul' := fun c x => by
            simp only [map_smulₛₗ, MulSemiringAction.toRingHom_apply, RingHom.id_apply,
              smul_inv_smul] }
      map_add' := fun η η' => by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun c η => by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smulₛₗ] }
  act_one η := LinearMap.ext fun d => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, M₂.act_one]
    exact congrArg η ((congrArg (fun x => M₁.act x d) inv_one).trans (M₁.act_one d))
  act_mul g h η := LinearMap.ext fun d => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, M₂.act_mul]
    exact congrArg (fun y => M₂.act g (M₂.act h (η y)))
      ((congrArg (fun x => M₁.act x d) (mul_inv_rev g h)).trans (M₁.act_mul _ _ d))
  act_phi g η := LinearMap.ext fun d => by
    have hinv : ∀ (h : G) d, M₁.phiInv hφ₁ (M₁.act h d) = M₁.act h (M₁.phiInv hφ₁ d) :=
      fun h d => hφ₁.1 (by
        simp only [phiInv, LinearMap.coe_mk, AddHom.coe_mk, ← M₁.act_phi,
          Function.surjInv_eq hφ₁.2])
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hinv, M₂.act_phi]
  act_monodromy g η := LinearMap.ext fun d => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      map_sub, M₂.act_monodromy, M₁.act_monodromy]

/-- `D` is discrete: every stabiliser `{g | g d = d}` is open in `G_{L/K}`. (The dimension of `D` is
`Module.finrank L₀ D`.)
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.2 (p. 145).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §5.1, p. 47, unnumbered.
Catalogue: nt-def-discrete-representation. -/
def IsDiscrete [TopologicalSpace G] (M : PhiNGModule p σ G D) : Prop :=
  ∀ d, IsOpen {g : G | M.act g d = d}

/-- A discrete `(φ, G_{L/K})`-module: discrete, `N = 0` (for `G` trivial, a `φ`-module over `K`).
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.7 (p. 147).
Catalogue: nt-def-module-3. -/
def IsPhiGModule [TopologicalSpace G] (M : PhiNGModule p σ G D) : Prop :=
  M.IsDiscrete ∧ M.monodromy = 0

/-- Restriction along `π : G' →* G` (`G_{L'/K} ↠ G_{L/K}`), `G'` acting on `L₀` through `π`;
`L'₀ ⊗_{L₀} D` is then `(M.inflate π hπ).baseChange σ' …` (`φ = σ' ⊗ φ`, `N = 1 ⊗ N`, `g ⊗ π(g)`).
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.5 (p. 146).
Catalogue: nt-con-base-change-d-d-l-0-l-0-d-from-mod-n-g-l-k-to-mod-n-g-l-k. -/
def inflate {G' : Type*} [Group G'] [MulSemiringAction G' L₀] (π : G' →* G)
    (hπ : ∀ (g : G') (a : L₀), g • a = π g • a) (M : PhiNGModule p σ G D) :
    PhiNGModule p σ G' D where
  phi := M.phi
  phi_injective := M.phi_injective
  monodromy := M.monodromy
  monodromy_phi := M.monodromy_phi
  act g :=
    { toFun := M.act (π g)
      map_add' := map_add _
      map_smul' := fun a d => by simp only [map_smulₛₗ, MulSemiringAction.toRingHom_apply, hπ] }
  act_one d := (congrArg (fun x => M.act x d) (map_one π)).trans (M.act_one d)
  act_mul g h d := (congrArg (fun x => M.act x d) (map_mul π g h)).trans (M.act_mul _ _ d)
  act_phi g d := M.act_phi _ _
  act_monodromy g d := M.act_monodromy _ _

variable (p σ G) in
/-- The unit object `L₀`: `φ = σ`, `N = 0`, `G_{L/K}` acting naturally (`σ` commuting with `G`).
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.4 (p. 146).
Catalogue: nt-con-unit-object-l-0-and-tensor-product-internal-hom-of-n-g-l-k-m. -/
def unit (hσG : ∀ (g : G) (a : L₀), σ (g • a) = g • σ a) : PhiNGModule p σ G L₀ where
  phi := { toFun := σ, map_add' := map_add σ, map_smul' := map_mul σ }
  phi_injective := σ.injective
  monodromy := 0
  monodromy_phi _ := by simp only [LinearMap.zero_apply, map_zero, smul_zero]
  act g := { toFun := (g • ·), map_add' := smul_add g, map_smul' := smul_mul' g }
  act_one := one_smul G
  act_mul := mul_smul
  act_phi g a := (hσG g a).symm
  act_monodromy _ _ := by simp only [LinearMap.zero_apply, map_zero]

/-- `D₁ ⊗_{L₀} D₂`: `φ = φ ⊗ φ`, `N = N ⊗ 1 + 1 ⊗ N`, `g = g ⊗ g` (`φ` bijective, as on `Mod`).
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.4 (p. 146).
Catalogue: nt-con-unit-object-l-0-and-tensor-product-internal-hom-of-n-g-l-k-m. -/
def tensor (M₁ : PhiNGModule p σ G D₁) (M₂ : PhiNGModule p σ G D₂)
    (hφ₁ : Function.Bijective M₁.phi) (hφ₂ : Function.Bijective M₂.phi) :
    PhiNGModule p σ G (D₁ ⊗[L₀] D₂) where
  phi := TensorProduct.map M₁.phi M₂.phi
  phi_injective x y h := by
    have key : ∀ z, TensorProduct.map (M₁.phiInv hφ₁) (M₂.phiInv hφ₂)
        (TensorProduct.map M₁.phi M₂.phi z) = z := fun z => z.induction_on (by simp only [map_zero])
      (fun a b => by
        rw [map_tmul, map_tmul]
        exact congrArg₂ (· ⊗ₜ ·) (Function.leftInverse_surjInv hφ₁ a)
          (Function.leftInverse_surjInv hφ₂ b))
      fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂]
    rw [← key x, ← key y, h]
  monodromy := M₁.monodromy.rTensor D₂ + M₂.monodromy.lTensor D₁
  monodromy_phi z := z.induction_on (by simp only [map_zero, smul_zero]) (fun a b => by
      simp only [map_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul, M₁.monodromy_phi,
        LinearMap.lTensor_tmul, M₂.monodromy_phi, tmul_smul, smul_tmul', map_add, smul_add])
    fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂, smul_add]
  act g := TensorProduct.map (M₁.act g) (M₂.act g)
  act_one z := z.induction_on (map_zero _) (fun a b => by simp only [map_tmul, M₁.act_one,
    M₂.act_one]) fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂]
  act_mul g h z := z.induction_on (by simp only [map_zero]) (fun a b => by simp only [map_tmul,
    M₁.act_mul, M₂.act_mul]) fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂]
  act_phi g z := z.induction_on (by simp only [map_zero]) (fun a b => by simp only [map_tmul,
    M₁.act_phi, M₂.act_phi]) fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂]
  act_monodromy g z := z.induction_on (by simp only [map_zero]) (fun a b => by
    simp only [map_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      map_add, M₁.act_monodromy, M₂.act_monodromy]) fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂]

/-- `D_K = (D_L)^{G_{L/K}}`: the `K`-subspace of `D_L = L ⊗_{L₀} D` fixed by every `g ⊗ g` (`N`
extends to `D_L` as `N.baseChange L`).
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.1 (p. 147).
Catalogue: nt-con-d-l-l-l-0-d-and-d-k-d-l-g-l-k. -/
def invariants (L : Type*) [Field L] [Algebra L₀ L] [MulSemiringAction G L]
    (hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a) (K : Type*)
    [Field K] [Algebra K L] (hK : ∀ (g : G) (c : K), g • algebraMap K L c = algebraMap K L c)
    (M : PhiNGModule p σ G D) : Submodule K (RestrictScalars K L (L ⊗[L₀] D)) where
  carrier := {x | ∀ g : G, TensorProduct.map (galoisSemilinear L hG g) (M.act g) x = x}
  add_mem' {x y} hx hy g := (map_add _ x y).trans (congrArg₂ (· + ·) (hx g) (hy g))
  zero_mem' _ := map_zero _
  smul_mem' c {x} hx g := by
    have key : ∀ y : L ⊗[L₀] D, TensorProduct.map (galoisSemilinear L hG g) (M.act g)
        (algebraMap K L c • y) = algebraMap K L c • TensorProduct.map (galoisSemilinear L hG g)
          (M.act g) y := fun y => y.induction_on (by simp only [smul_zero, map_zero])
      (fun l d => by simp only [smul_tmul', map_tmul, galoisSemilinear, LinearMap.coe_mk,
        AddHom.coe_mk, smul_eq_mul, smul_mul', hK]) fun _ _ h₁ h₂ => by
          simp only [smul_add, map_add, h₁, h₂]
    exact (key x).trans (congrArg _ (hx g))

section Absolute

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [MulSemiringAction Gal(Kbar/K) L₀]

/-- `M` over `G = G_K` is semi-stable over `L ⊆ K̄`: discrete, with `I_L` (for the valuation ring
`A` of `K̄`) acting trivially.
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.6 (p. 147).
Catalogue: nt-def-semistable-n-module. -/
def IsSemistableOverField (A : ValuationSubring Kbar) (E : IntermediateField K Kbar)
    (M : PhiNGModule p σ Gal(Kbar/K) D) : Prop :=
  M.IsSemistableOver ((A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype ⊓
    E.fixingSubgroup)

/-- A discrete `(φ, G_K)`-module has good reduction over `L`: `N = 0` and semi-stable over `L`.
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.7 (p. 147).
Catalogue: nt-def-g-k-module-with-good-reduction-over-l. -/
def HasGoodReductionOverField (A : ValuationSubring Kbar) (E : IntermediateField K Kbar)
    (M : PhiNGModule p σ Gal(Kbar/K) D) : Prop :=
  M.IsPhiGModule ∧ M.IsSemistableOverField A E

end Absolute

end PhiNGModule

variable (p σ G) in
/-- A bundled `(φ, N, G_{L/K})`-module (no finiteness), for the category of Définition 4.2.1.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
structure PhiNGModuleCat where
  /-- The underlying `L₀`-space. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module L₀ carrier]
  /-- The `(φ, N, G)`-structure. -/
  str : PhiNGModule p σ G carrier

namespace PhiNGModuleCat

attribute [instance] isAddCommGroup isModule

/-- The category of `(φ, N, G_{L/K})`-modules, with morphisms `PhiNGModule.Hom`.
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : Category (PhiNGModuleCat p σ G) where
  Hom X Y := PhiNGModule.Hom X.str Y.str
  id X := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap,
    fun d => by simp only [LinearMap.comp_apply, f.map_phi, g.map_phi],
    fun d => by simp only [LinearMap.comp_apply, f.map_monodromy, g.map_monodromy],
    fun _ d => by simp only [LinearMap.comp_apply, f.map_act, g.map_act]⟩
  id_comp f := PhiNGModule.Hom.ext (LinearMap.comp_id _)
  comp_id f := PhiNGModule.Hom.ext (LinearMap.id_comp _)
  assoc f g h := PhiNGModule.Hom.ext (LinearMap.comp_assoc _ _ _)

/-- The category of `(φ, N, G_{L/K})`-modules is preadditive (sums of the underlying linear maps).
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance : Preadditive (PhiNGModuleCat p σ G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (PhiNGModule.Hom X.str Y.str))
  add_comp _ _ _ _ _ _ := PhiNGModule.Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := PhiNGModule.Hom.ext (LinearMap.add_comp _ _ _)

/-- The category of `(φ, N, G_{L/K})`-modules is `F`-linear for a field `F → L₀` fixed by `σ` and
`G` (`ℚ_p` in the source).
See more: Fontaine, Représentations p-adiques semi-stables, Définition 4.2.1 (p. 145).
Catalogue: nt-def-n-module-with-galois-action. -/
instance {F : Type*} [Field F] [Algebra F L₀]
    [Fact (∀ c : F, σ (algebraMap F L₀ c) = algebraMap F L₀ c ∧
      ∀ g : G, g • algebraMap F L₀ c = algebraMap F L₀ c)] :
    Linear F (PhiNGModuleCat p σ G) where
  homModule X Y := inferInstanceAs (Module F (PhiNGModule.Hom X.str Y.str))
  smul_comp _ _ _ _ _ _ := PhiNGModule.Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := PhiNGModule.Hom.ext (LinearMap.smul_comp _ _ _)

variable (p σ G) in
/-- The objects of `Mod(φ,N,G_{L/K})`: discrete and finite-dimensional.
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.2 (p. 145).
Catalogue: nt-def-mod-n-g-l-k-the-category-of-discrete-finite-dimensional-n-g. -/
def discreteFinite [TopologicalSpace G] : ObjectProperty (PhiNGModuleCat p σ G) :=
  fun X => X.str.IsDiscrete ∧ FiniteDimensional L₀ X.carrier

end PhiNGModuleCat

variable (p σ G) in
/-- `Mod(φ,N,G_{L/K})`: the full subcategory of `PhiNGModuleCat` on the discrete,
finite-dimensional objects.
See more: Fontaine, Représentations p-adiques semi-stables, §4.2.2 (p. 145).
Catalogue: nt-def-mod-n-g-l-k-the-category-of-discrete-finite-dimensional-n-g. -/
abbrev DiscretePhiNGModuleCat [TopologicalSpace G] :=
  (PhiNGModuleCat.discreteFinite p σ G).FullSubcategory

namespace FilteredPhiNModule.Hom

variable {L : Type*} [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}
  {M₁ : FilteredPhiNModule p σ G L hG D₁} {M₂ : FilteredPhiNModule p σ G L hG D₂}

/-- The zero morphism of filtered `(φ, N, G)`-modules.
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : Zero (Hom M₁ M₂) :=
  ⟨⟨0, fun _ => (map_zero _).symm, fun _ => (map_zero _).symm, fun _ _ => (map_zero _).symm,
    fun _ _ _ => by rw [LinearMap.baseChange_zero, LinearMap.zero_apply]; exact zero_mem _⟩⟩

/-- The sum of morphisms: the sum of the underlying linear maps (`Fil^i` is an `L`-subspace).
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : Add (Hom M₁ M₂) :=
  ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap,
    fun d => by simp only [LinearMap.add_apply, f.map_phi, g.map_phi, map_add],
    fun d => by simp only [LinearMap.add_apply, f.map_monodromy, g.map_monodromy, map_add],
    fun _ d => by simp only [LinearMap.add_apply, f.map_act, g.map_act, map_add],
    fun i x hx => by
      rw [LinearMap.baseChange_add, LinearMap.add_apply]
      exact add_mem (f.map_fil i x hx) (g.map_fil i x hx)⟩⟩

/-- The negative of a morphism: the negative of the underlying linear map.
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : Neg (Hom M₁ M₂) :=
  ⟨fun f => ⟨-f.toLinearMap,
    fun d => by simp only [LinearMap.neg_apply, f.map_phi, map_neg],
    fun d => by simp only [LinearMap.neg_apply, f.map_monodromy, map_neg],
    fun _ d => by simp only [LinearMap.neg_apply, f.map_act, map_neg],
    fun i x hx => by
      rw [LinearMap.baseChange_neg, LinearMap.neg_apply]
      exact neg_mem (f.map_fil i x hx)⟩⟩

/-- The difference of morphisms: the difference of the underlying linear maps.
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : Sub (Hom M₁ M₂) :=
  ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap,
    fun d => by simp only [LinearMap.sub_apply, f.map_phi, g.map_phi, map_sub],
    fun d => by simp only [LinearMap.sub_apply, f.map_monodromy, g.map_monodromy, map_sub],
    fun _ d => by simp only [LinearMap.sub_apply, f.map_act, g.map_act, map_sub],
    fun i x hx => by
      rw [LinearMap.baseChange_sub, LinearMap.sub_apply]
      exact sub_mem (f.map_fil i x hx) (g.map_fil i x hx)⟩⟩

/-- `n • f` for `n ∈ ℕ`, on the underlying linear map.
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : SMul ℕ (Hom M₁ M₂) :=
  ⟨fun n f => ⟨n • f.toLinearMap,
    fun d => by simp only [LinearMap.smul_apply, f.map_phi, map_nsmul],
    fun d => by simp only [LinearMap.smul_apply, f.map_monodromy, map_nsmul],
    fun _ d => by simp only [LinearMap.smul_apply, f.map_act, map_nsmul],
    fun i x hx => by
      rw [← LinearMap.baseChangeHom_apply, map_nsmul, LinearMap.smul_apply,
        LinearMap.baseChangeHom_apply]
      exact nsmul_mem (f.map_fil i x hx) n⟩⟩

/-- `n • f` for `n ∈ ℤ`, on the underlying linear map.
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : SMul ℤ (Hom M₁ M₂) :=
  ⟨fun n f => ⟨n • f.toLinearMap,
    fun d => by simp only [LinearMap.smul_apply, f.map_phi, map_zsmul],
    fun d => by simp only [LinearMap.smul_apply, f.map_monodromy, map_zsmul],
    fun _ d => by simp only [LinearMap.smul_apply, f.map_act, map_zsmul],
    fun i x hx => by
      rw [← LinearMap.baseChangeHom_apply, map_zsmul, LinearMap.smul_apply,
        LinearMap.baseChangeHom_apply]
      exact zsmul_mem (f.map_fil i x hx) n⟩⟩

/-- Morphisms of filtered `(φ, N, G)`-modules form an abelian group (operations of linear maps).
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : AddCommGroup (Hom M₁ M₂) :=
  Function.Injective.addCommGroup toLinearMap (fun _ _ => Hom.ext) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable {F : Type*} [Field F] [Algebra F L₀]
  [hF : Fact (∀ c : F, σ (algebraMap F L₀ c) = algebraMap F L₀ c ∧
    ∀ g : G, g • algebraMap F L₀ c = algebraMap F L₀ c)]

/-- `c • f` for `c` in a field `F → L₀` fixed by `σ` and `G` (`ℚ_p` in the source).
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : SMul F (Hom M₁ M₂) :=
  ⟨fun c f => ⟨algebraMap F L₀ c • f.toLinearMap,
    fun d => by simp only [LinearMap.smul_apply, f.map_phi, map_smulₛₗ, (hF.out c).1],
    fun d => by simp only [LinearMap.smul_apply, f.map_monodromy, map_smul],
    fun g d => by simp only [LinearMap.smul_apply, f.map_act, map_smulₛₗ,
      MulSemiringAction.toRingHom_apply, (hF.out c).2 g],
    fun i x hx => by
      rw [LinearMap.baseChange_smul, LinearMap.smul_apply]
      exact Submodule.smul_of_tower_mem _ _ (f.map_fil i x hx)⟩⟩

/-- The `F`-vector space of morphisms of filtered `(φ, N, G)`-modules (`ℚ_p` in the source).
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : Module F (Hom M₁ M₂) where
  one_smul f := Hom.ext (by
    change algebraMap F L₀ 1 • f.toLinearMap = f.toLinearMap; rw [map_one, one_smul])
  mul_smul a b f := Hom.ext (by
    change algebraMap F L₀ (a * b) • f.toLinearMap = algebraMap F L₀ a • algebraMap F L₀ b •
      f.toLinearMap
    rw [map_mul, mul_smul])
  smul_zero a := Hom.ext (smul_zero (algebraMap F L₀ a))
  smul_add a f g := Hom.ext (smul_add (algebraMap F L₀ a) f.toLinearMap g.toLinearMap)
  add_smul a b f := Hom.ext (by
    change algebraMap F L₀ (a + b) • f.toLinearMap = algebraMap F L₀ a • f.toLinearMap +
      algebraMap F L₀ b • f.toLinearMap
    rw [map_add, add_smul])
  zero_smul f := Hom.ext (by
    change algebraMap F L₀ 0 • f.toLinearMap = 0; rw [map_zero, zero_smul])

end FilteredPhiNModule.Hom

namespace FilteredPhiNModuleCat

variable {L : Type*} [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}

/-- Filtered `(φ, N, G)`-modules form a preadditive category (sums of the linear maps), and so
does its full subcategory `MF_{L/K}(φ,N)`.
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance : Preadditive (FilteredPhiNModuleCat p σ G L hG) where
  homGroup X Y := inferInstanceAs (AddCommGroup (FilteredPhiNModule.Hom X.str Y.str))
  add_comp _ _ _ _ _ _ := FilteredPhiNModule.Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := FilteredPhiNModule.Hom.ext (LinearMap.add_comp _ _ _)

/-- Filtered `(φ, N, G)`-modules, and `MF_{L/K}(φ,N)`, form an `F`-linear category for a field
`F → L₀` fixed by `σ` and `G` (`ℚ_p` in the source).
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
instance {F : Type*} [Field F] [Algebra F L₀]
    [Fact (∀ c : F, σ (algebraMap F L₀ c) = algebraMap F L₀ c ∧
      ∀ g : G, g • algebraMap F L₀ c = algebraMap F L₀ c)] :
    Linear F (FilteredPhiNModuleCat p σ G L hG) where
  homModule X Y := inferInstanceAs (Module F (FilteredPhiNModule.Hom X.str Y.str))
  smul_comp _ _ _ _ _ _ := FilteredPhiNModule.Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := FilteredPhiNModule.Hom.ext (LinearMap.smul_comp _ _ _)

end FilteredPhiNModuleCat

variable (p σ G) (L : Type*) [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  (hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a)

/-- The objects of `MF_{L/K}(φ,N)`: filtered modules whose `(φ, N, G)`-module is discrete.
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
def FilteredPhiNModuleCat.isDiscrete [TopologicalSpace G] :
    ObjectProperty (FilteredPhiNModuleCat p σ G L hG) :=
  fun X => X.str.toPhiNGModule.IsDiscrete

/-- `MF_{L/K}(φ,N)`: discrete finite-dimensional filtered `(φ, N, G)`-modules; `η` is a morphism
when it is one of `(φ, N, G)`-modules with `η_L(Fil^i) ⊆ Fil^i` (`FilteredPhiNModule.Hom`). It is
preadditive and `F`-linear (`ℚ_p` in the source), inherited from `FilteredPhiNModuleCat`.
See more: Fontaine, Représentations p-adiques semi-stables, §4.3.3 (p. 148).
Catalogue: nt-def-category-of-filtered-n-modules. -/
abbrev DiscreteFilteredPhiNModuleCat [TopologicalSpace G] :=
  (FilteredPhiNModuleCat.isDiscrete p σ G L hG).FullSubcategory
