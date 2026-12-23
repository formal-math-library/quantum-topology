import Canon.NumberTheory.Automorphic.FunctionField.Cuspidal
import Mathlib.NumberTheory.HeckeRing.Defs
import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.RepresentationTheory.Smooth.SphericalHecke.Basic

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Pointwise

namespace HopfAlgebra

/-- The level subgroup `K_N = Ker(G(O) → G(O_N))` of `G = Spec H`, for `O_N = O / I`: the kernel
of reduction modulo `I` (for `O = ∏_x O_x` and `I = I_N` the ideal of `N`, see
`FunctionField.adelicLevelSubgroup`).
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
def levelSubgroup (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] {O : Type*}
    [CommRing O] [Algebra k O] (I : Ideal O) : Subgroup (Points k H O) :=
  (pointsMap k H (Ideal.Quotient.mkₐ k I)).ker

/-- The topology on `G(R) = Points k H R` induced by that of `R`: the coarsest making every
coordinate `g ↦ g(h)`, `h ∈ H`, continuous (for `R = A`, the adelic topology on `G(A)`, in which
`K_N` is compact open).
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
@[instance_reducible]
def pointsTopology (k H R : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R]
    [Algebra k R] [TopologicalSpace R] : TopologicalSpace (Points k H R) :=
  TopologicalSpace.induced (fun g h => (g : WithConv (H →ₐ[k] R)).ofConv h) inferInstance

end HopfAlgebra

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The ideal `I_N ⊆ O = ∏_x O_x` of a finite subscheme `N = Σ n_x x` of `X`: the integral adèles
with `a_x ∈ 𝔪_x^{n_x}` at every place `x`, so that `O_N = O / I_N = ∏_x O_x / 𝔪_x^{n_x}`.
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
def levelIdeal (N : Place k F →₀ ℕ) : Ideal (integralAdeles k F) :=
  ⨅ x, (IsLocalRing.maximalIdeal x.integers ^ N x).comap
    (((RestrictedProduct.evalRingHom _ x).comp (integralAdeles k F).subtype).codRestrict
      x.integers fun a => a.2 x)

variable (k F) in
/-- The constants `k → O = ∏_x O_x`, `c ↦ (c)_x`, embedded diagonally: the structure map of the
`k`-algebra `O` through which `G(O)` is formed for `G` over `k`. A constant is integral in every
completion `K_x`, because the place `x` contains `k`.
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
def constantsToIntegralAdeles : k →+* integralAdeles k F :=
  have hint : ∀ (x : Place k F) (c : k),
      ((WithVal.equiv x.valuation).symm (algebraMap k F c) : x.Completion) ∈ x.integers :=
    fun x c => by
      refine (Valuation.mem_integer_iff _ _).2 ?_
      rw [Valued.valuedCompletion_apply]
      exact x.1.valuation_le_one ⟨_, x.2.2 c⟩
  { toFun c := ⟨⟨fun x => ((WithVal.equiv x.valuation).symm (algebraMap k F c) : x.Completion),
      Filter.Eventually.of_forall fun x => hint x c⟩, fun x => hint x c⟩
    map_one' := Subtype.ext <| Subtype.ext <| funext fun x =>
      map_one (UniformSpace.Completion.coeRingHom.comp
        ((WithVal.equiv x.valuation).symm.toRingHom.comp (algebraMap k F)))
    map_mul' a b := Subtype.ext <| Subtype.ext <| funext fun x =>
      map_mul (UniformSpace.Completion.coeRingHom.comp
        ((WithVal.equiv x.valuation).symm.toRingHom.comp (algebraMap k F))) a b
    map_zero' := Subtype.ext <| Subtype.ext <| funext fun x =>
      map_zero (UniformSpace.Completion.coeRingHom.comp
        ((WithVal.equiv x.valuation).symm.toRingHom.comp (algebraMap k F)))
    map_add' a b := Subtype.ext <| Subtype.ext <| funext fun x =>
      map_add (UniformSpace.Completion.coeRingHom.comp
        ((WithVal.equiv x.valuation).symm.toRingHom.comp (algebraMap k F))) a b }

/-- `O = ∏_x O_x` is a `k`-algebra through the diagonal constants.
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
instance : Algebra k (integralAdeles k F) := (constantsToIntegralAdeles k F).toAlgebra

variable (k F) in
/-- The level subgroup `K_N = Ker(G(O) → G(O_N)) ⊆ G(O)` of a finite subscheme `N = Σ n_x x`,
for `G = Spec H` over `k`, `O = ∏_x O_x` and `O_N = O / I_N`.
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
def adelicLevelSubgroup (H : Type*) [CommRing H] [HopfAlgebra k H] (N : Place k F →₀ ℕ) :
    Subgroup (HopfAlgebra.Points k H (integralAdeles k F)) :=
  HopfAlgebra.levelSubgroup k H (levelIdeal N)

/-- The adèles `A` are a `k`-algebra through the diagonal constants `k → O ⊆ A`, so that
`G(A) = Points k H A` is formed for `G = Spec H` over `k`.
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
instance : Algebra k (AdeleRing k F) :=
  ((integralAdeles k F).subtype.comp (constantsToIntegralAdeles k F)).toAlgebra

variable (k F) in
/-- The inclusion `O = ∏_x O_x → A` as a map of `k`-algebras; it induces `G(O) → G(A)`.
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
def integralAdelesToAdeleRing : integralAdeles k F →ₐ[k] AdeleRing k F :=
  { (integralAdeles k F).subtype with commutes' := fun _ => rfl }

variable (k F) in
/-- The level subgroup `K_N ⊆ G(A)` of a finite subscheme `N = Σ n_x x`: the image of
`Ker(G(O) → G(O_N))` under `G(O) → G(A)`, for `G = Spec H` over `k`.
See more: lafforgue-v-chtoucas, equation (0.1), p. 2.
Catalogue: nt-def-level-subgroup. -/
def levelSubgroupAdeleRing (H : Type*) [CommRing H] [HopfAlgebra k H] (N : Place k F →₀ ℕ) :
    Subgroup (HopfAlgebra.Points k H (AdeleRing k F)) :=
  (adelicLevelSubgroup k F H N).map (HopfAlgebra.pointsMap k H (integralAdelesToAdeleRing k F))

variable {GA : Type*} [Group GA]

/-- `Ξ` is a lattice in `Z(F)\Z(A)` for `G(F) = rat ⊆ G(A)`: `Ξ ⊆ Z(A) = Z(G(A))`; the image of
`Ξ` in `Z(F)\Z(A)` (`Z(F) = rat ∩ Z(A)`) is discrete; and `Z(A) = Z(F) Ξ C` for a compact `C`.
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-fixed-lattice-in-the-center-for-the-cuspidal-spectrum. -/
def IsCentralLattice [TopologicalSpace GA] (rat Ξ : Subgroup GA) : Prop :=
  Ξ ≤ Subgroup.center GA ∧
  (∃ U : Set GA, IsOpen U ∧ 1 ∈ U ∧
    ∀ ξ ∈ Ξ, ∀ γ ∈ rat ⊓ Subgroup.center GA, γ⁻¹ * ξ ∈ U → ξ ∈ rat) ∧
  ∃ C : Set GA, IsCompact C ∧ C ⊆ Subgroup.center GA ∧ ∀ z ∈ Subgroup.center GA,
    ∃ γ ∈ rat ⊓ Subgroup.center GA, ∃ ξ ∈ Ξ, ∃ c ∈ C, z = γ * ξ * c

variable (E : Type*) [CommRing E] (K : Subgroup GA)

/-- The Hecke algebra `C_c(K_N\G(A)/K_N, E)` as a space: bi-`K_N`-invariant `f : G(A) → E`
supported on finitely many cosets `sK_N` (compact support when `K_N` is compact open). An
abbreviation of the library's `Subgroup.heckeAlgebra K E`
(`Canon.RepresentationTheory.Smooth.SphericalHecke.Basic`); its product is convolution
`Subgroup.heckeConv K E` (the `Ring` instance below, stated on `K.heckeAlgebra E`).
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
abbrev heckeAlgebra : Submodule E (GA → E) := K.heckeAlgebra E

/-- The right-`K_N`-invariant functions `h : G(A) → E`, `h(gκ) = h(g)`, on which the Hecke
operators act (`C_c^cusp(G(F)\G(A)/K_N Ξ, E)` is a subspace).
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
def rightInvariants : Submodule E (GA → E) where
  carrier := {h | ∀ κ ∈ K, ∀ g, h (g * κ) = h g}
  add_mem' ha hb κ hκ g := by simp only [Pi.add_apply, ha κ hκ g, hb κ hκ g]
  zero_mem' _ _ _ := rfl
  smul_mem' c h hh κ hκ g := by simp only [Pi.smul_apply, hh κ hκ g]

/-- The sum `Σ_{xK} f(x) h(gx)` over `G(A)/K_N`, through representatives `x`. For right-`K_N`-
invariant `f` and `h` it does not depend on the representatives and is `∫ f(x) h(gx) dx` with
`vol(K_N) = 1`; it is used only there (`heckeAlgebraOperator`).
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
def heckeSum (f h : GA → E) : GA → E := fun g => ∑ᶠ c : GA ⧸ K, f c.out * h (g * c.out)

/-- Convolution `(f₁ * f₂)(x) = ∫ f₁(y) f₂(y⁻¹x) dy = Σ_{yK_N} f₁(y) f₂(y⁻¹x)` (`vol(K_N) = 1`):
an abbreviation of the library's `Subgroup.heckeConv K E`
(`Canon.RepresentationTheory.Smooth.SphericalHecke.Basic`).
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
abbrev heckeConv : (GA → E) → (GA → E) → GA → E := K.heckeConv E

/-- The unit `1_{K_N}` of the Hecke algebra: the characteristic function of `K_N`.
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
def heckeUnit : GA → E := Set.indicator (K : Set GA) 1

/-- The unit `1_{K_N}` of the Hecke algebra.
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
instance : One (K.heckeAlgebra E) :=
  ⟨⟨heckeUnit E K, by
    classical
    refine ⟨fun κ hκ g => ?_, fun κ hκ g => ?_,
      (Set.finite_singleton (QuotientGroup.mk 1 : GA ⧸ K)).subset ?_⟩
    · simp only [heckeUnit, Set.indicator_apply, SetLike.mem_coe, Pi.one_apply,
        Subgroup.mul_mem_cancel_left K hκ]
    · simp only [heckeUnit, Set.indicator_apply, SetLike.mem_coe, Pi.one_apply,
        Subgroup.mul_mem_cancel_right K hκ]
    · rintro _ ⟨g, hg, rfl⟩
      refine Set.mem_singleton_iff.2 (QuotientGroup.eq.2 ?_).symm
      rw [inv_one, one_mul]
      by_contra h
      exact hg (Set.indicator_of_notMem h _)⟩⟩

/-- Convolution on the Hecke algebra, for any subgroup `K_N`: `f₁ * f₂` is again supported on
finitely many cosets, since `xK_N = y · (y⁻¹x)K_N` with `yK_N` in the support of `f₁` and
`y⁻¹xK_N` in that of `f₂`.
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
instance : Mul (K.heckeAlgebra E) :=
  ⟨fun f₁ f₂ => ⟨K.heckeConv E f₁ f₂, by
    classical
    have hout : ∀ {ψ : GA → E}, (∀ κ ∈ K, ∀ g, ψ (g * κ) = ψ g) → ∀ x : GA,
        ψ (QuotientGroup.mk x : GA ⧸ K).out = ψ x := fun hψ x => by
      obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
      rw [hκ, hψ κ κ.2]
    have htrans : ∀ {ψ : GA → E}, (∀ κ ∈ K, ∀ g, ψ (g * κ) = ψ g) → ∀ a : GA,
        ∑ᶠ c : GA ⧸ K, ψ (a * c.out) = ∑ᶠ c : GA ⧸ K, ψ c.out := fun hψ a => by
      refine Eq.trans (finsum_congr fun c => ?_) (finsum_comp_equiv (MulAction.toPerm a))
      have : (MulAction.toPerm a c : GA ⧸ K) = QuotientGroup.mk (a * c.out) := by
        rw [MulAction.toPerm_apply, ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
          QuotientGroup.out_eq']
      rw [this, hout hψ]
    obtain ⟨l₁, r₁, hS₁⟩ := f₁.2
    obtain ⟨l₂, r₂, hS₂⟩ := f₂.2
    refine ⟨fun κ hκ x => ?_, fun κ hκ x => ?_, ?_⟩
    · have hψ : ∀ κ' ∈ K, ∀ y, f₁.1 (y * κ') * f₂.1 ((y * κ')⁻¹ * x) = f₁.1 y * f₂.1 (y⁻¹ * x) :=
        fun κ' hκ' y => by rw [r₁ κ' hκ', mul_inv_rev, mul_assoc, l₂ _ (inv_mem hκ')]
      refine Eq.trans (finsum_congr fun c => ?_)
        (htrans (ψ := fun y => f₁.1 y * f₂.1 (y⁻¹ * x)) hψ κ⁻¹)
      rw [l₁ _ (inv_mem hκ), mul_inv_rev, inv_inv, mul_assoc]
    · exact finsum_congr fun c => by rw [← mul_assoc, r₂ κ hκ]
    · refine (hS₁.biUnion fun c _ => hS₂.image fun q : GA ⧸ K => c.out • q).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : GA ⧸ K, f₁.1 c.out * f₂.1 (c.out⁻¹ * x) ≠ 0 := by
        by_contra h
        exact hx (finsum_eq_zero_of_forall_eq_zero fun c => not_not.1 fun hc => h ⟨c, hc⟩)
      refine Set.mem_biUnion ⟨c.out, left_ne_zero_of_mul hc, QuotientGroup.out_eq' c⟩
        ⟨QuotientGroup.mk (c.out⁻¹ * x), ⟨_, right_ne_zero_of_mul hc, rfl⟩, ?_⟩
      dsimp only
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left]⟩⟩

/-- The Hecke operator `T(f)h(g) = ∫_{G(A)} f(x) h(gx) dx = Σ_{xK_N ∈ G(A)/K_N} f(x) h(gx)` on
right-`K_N`-invariant `h`, Haar measure with `vol(K_N) = 1`; `E`-linear in `f`. `T(f)h` is again
right-`K_N`-invariant, because left translation permutes `G(A)/K_N`.
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
def heckeAlgebraOperator : K.heckeAlgebra E →ₗ[E] Module.End E (rightInvariants E K) :=
  have hout : ∀ {ψ : GA → E}, (∀ κ ∈ K, ∀ g, ψ (g * κ) = ψ g) → ∀ x : GA,
      ψ (QuotientGroup.mk x : GA ⧸ K).out = ψ x := fun hψ x => by
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
    rw [hκ, hψ κ κ.2]
  have htrans : ∀ {ψ : GA → E}, (∀ κ ∈ K, ∀ g, ψ (g * κ) = ψ g) → ∀ a : GA,
      ∑ᶠ c : GA ⧸ K, ψ (a * c.out) = ∑ᶠ c : GA ⧸ K, ψ c.out := fun hψ a => by
    refine Eq.trans (finsum_congr fun c => ?_) (finsum_comp_equiv (MulAction.toPerm a))
    have : (MulAction.toPerm a c : GA ⧸ K) = QuotientGroup.mk (a * c.out) := by
      rw [MulAction.toPerm_apply, ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
        QuotientGroup.out_eq']
    rw [this, hout hψ]
  have hfin : ∀ {f : GA → E}, f ∈ K.heckeAlgebra E → ∀ φ : GA ⧸ K → E,
      (Function.support fun c : GA ⧸ K => f c.out * φ c).Finite := by
    rintro f ⟨-, -, hS⟩ φ
    exact hS.subset fun c hc => ⟨c.out, left_ne_zero_of_mul hc, QuotientGroup.out_eq' c⟩
  have hmem : ∀ {f h : GA → E}, f ∈ K.heckeAlgebra E → h ∈ rightInvariants E K →
      heckeSum E K f h ∈ rightInvariants E K := @fun f h hf hh κ hκ g => by
    have hψ : ∀ κ' ∈ K, ∀ y, f (y * κ') * h (g * (y * κ')) = f y * h (g * y) :=
      fun κ' hκ' y => by rw [hf.2.1 κ' hκ', ← mul_assoc, hh κ' hκ']
    simp only [heckeSum]
    refine Eq.trans (finsum_congr fun c => ?_) (htrans (ψ := fun y => f y * h (g * y)) hψ κ)
    rw [hf.1 κ hκ, mul_assoc]
  { toFun f :=
      { toFun h := ⟨heckeSum E K f h, hmem f.2 h.2⟩
        map_add' h₁ h₂ := Subtype.ext <| funext fun g => by
          simp only [heckeSum, Submodule.coe_add, Pi.add_apply, mul_add]
          exact finsum_add_distrib (hfin f.2 _) (hfin f.2 _)
        map_smul' a h := Subtype.ext <| funext fun g => by
          simp only [heckeSum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a,
            RingHom.id_apply]
          exact (mul_finsum' _ a (hfin f.2 _)).symm }
    map_add' f₁ f₂ := LinearMap.ext fun h => Subtype.ext <| funext fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
        heckeSum, Pi.add_apply, add_mul]
      exact finsum_add_distrib (hfin f₁.2 _) (hfin f₂.2 _)
    map_smul' a f := LinearMap.ext fun h => Subtype.ext <| funext fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
        heckeSum, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
      exact (mul_finsum' _ a (hfin f.2 _)).symm }

/-- The Hecke algebra `C_c(K_N\G(A)/K_N, E)` is a ring under convolution, with unit `1_{K_N}`,
for any subgroup `K_N`. The ring axioms are checked
through `f ↦ T(f)`, which is injective (`T(f) 1_{K_N} (g) = f(g⁻¹)`), sends `1_{K_N}` to the
identity and turns convolution into composition (`T(f₁) ∘ T(f₂) = T(f₁ * f₂)`).
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
instance : Ring (K.heckeAlgebra E) :=
  have hout : ∀ {ψ : GA → E}, (∀ κ ∈ K, ∀ g, ψ (g * κ) = ψ g) → ∀ x : GA,
      ψ (QuotientGroup.mk x : GA ⧸ K).out = ψ x := fun hψ x => by
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
    rw [hκ, hψ κ κ.2]
  have htrans : ∀ {ψ : GA → E}, (∀ κ ∈ K, ∀ g, ψ (g * κ) = ψ g) → ∀ a : GA,
      ∑ᶠ c : GA ⧸ K, ψ (a * c.out) = ∑ᶠ c : GA ⧸ K, ψ c.out := fun hψ a => by
    refine Eq.trans (finsum_congr fun c => ?_) (finsum_comp_equiv (MulAction.toPerm a))
    have : (MulAction.toPerm a c : GA ⧸ K) = QuotientGroup.mk (a * c.out) := by
      rw [MulAction.toPerm_apply, ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
        QuotientGroup.out_eq']
    rw [this, hout hψ]
  have hfin : ∀ {f : GA → E}, f ∈ K.heckeAlgebra E → ∀ (a : GA) (φ : GA ⧸ K → E),
      (Function.support fun c : GA ⧸ K => f (a * c.out) * φ c).Finite := by
    rintro f ⟨-, -, hS⟩ a φ
    refine (hS.image fun q : GA ⧸ K => a⁻¹ • q).subset fun c hc => ?_
    refine ⟨QuotientGroup.mk (a * c.out), ⟨_, left_ne_zero_of_mul hc, rfl⟩, ?_⟩
    dsimp only
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_left, QuotientGroup.out_eq']
  have hfin₁ : ∀ {f : GA → E}, f ∈ K.heckeAlgebra E → ∀ φ : GA ⧸ K → E,
      (Function.support fun c : GA ⧸ K => f c.out * φ c).Finite := fun hf φ => by
    simpa only [one_mul] using hfin hf 1 φ
  have hinj : Function.Injective (heckeAlgebraOperator E K) := fun f₁ f₂ h => by
    have hright : ∀ {f : GA → E}, (∀ κ ∈ K, ∀ g, f (g * κ) = f g) → ∀ g : GA,
        heckeSum E K f (heckeUnit E K) g = f g⁻¹ := fun hf g => by
      have hin : ∀ c : GA ⧸ K, g * c.out ∈ K ↔ c = QuotientGroup.mk g⁻¹ := fun c => by
        conv_rhs => rw [← QuotientGroup.out_eq' c]
        rw [eq_comm, QuotientGroup.eq, inv_inv]
      rw [heckeSum, finsum_eq_single _ (QuotientGroup.mk g⁻¹)]
      · rw [heckeUnit, Set.indicator_of_mem ((hin _).2 rfl), Pi.one_apply, mul_one, hout hf]
      · intro c hc
        rw [heckeUnit, Set.indicator_of_notMem (fun h' => hc ((hin c).1 h')), mul_zero]
    have hu : heckeUnit E K ∈ rightInvariants E K := (1 : K.heckeAlgebra E).2.2.1
    have := congrArg (fun T => ((T ⟨_, hu⟩ : rightInvariants E K) : GA → E)) h
    refine Subtype.ext (funext fun x => ?_)
    have hx := congrFun this x⁻¹
    simp only [heckeAlgebraOperator, LinearMap.coe_mk, AddHom.coe_mk] at hx
    rwa [hright f₁.2.2.1, hright f₂.2.2.1, inv_inv] at hx
  have hone : heckeAlgebraOperator E K 1 = 1 := LinearMap.ext fun h => Subtype.ext <| funext
    fun g => by
      have hk : ∀ c : GA ⧸ K, c.out ∈ K ↔ c = QuotientGroup.mk 1 := fun c => by
        conv_rhs => rw [← QuotientGroup.out_eq' c]
        rw [QuotientGroup.eq, mul_one, inv_mem_iff]
      change ∑ᶠ c : GA ⧸ K, heckeUnit E K c.out * (h : GA → E) (g * c.out) = _
      rw [finsum_eq_single _ (QuotientGroup.mk 1)]
      · rw [heckeUnit, Set.indicator_of_mem ((hk _).2 rfl), Pi.one_apply, one_mul,
          h.2 _ ((hk _).2 rfl)]
        rfl
      · intro c hc
        rw [heckeUnit, Set.indicator_of_notMem (fun h' => hc ((hk c).1 h')), zero_mul]
  have hmul : ∀ f₁ f₂ : K.heckeAlgebra E, heckeAlgebraOperator E K (f₁ * f₂) =
      heckeAlgebraOperator E K f₁ * heckeAlgebraOperator E K f₂ := fun f₁ f₂ =>
    LinearMap.ext fun h => Subtype.ext <| funext fun g => by
      classical
      obtain ⟨s, hs⟩ : ∃ s : Finset (GA ⧸ K), ∀ c : GA ⧸ K, f₁.1 c.out ≠ 0 → c ∈ s :=
        ⟨f₁.2.2.2.toFinset, fun c hc =>
          (Set.Finite.mem_toFinset _).2 ⟨c.out, hc, QuotientGroup.out_eq' c⟩⟩
      have hin : ∀ c : GA ⧸ K, heckeSum E K f₂.1 h.1 (g * c.out) =
          ∑ᶠ d : GA ⧸ K, f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out) := fun c => by
        have hψ : ∀ κ ∈ K, ∀ y, f₂.1 (c.out⁻¹ * (y * κ)) * h.1 (g * (y * κ)) =
            f₂.1 (c.out⁻¹ * y) * h.1 (g * y) := fun κ hκ y => by
          rw [← mul_assoc, f₂.2.2.1 κ hκ, ← mul_assoc, h.2 κ hκ]
        refine Eq.trans (finsum_congr fun d => ?_)
          (htrans (ψ := fun y => f₂.1 (c.out⁻¹ * y) * h.1 (g * y)) hψ c.out)
        rw [inv_mul_cancel_left, mul_assoc]
      have hfin₂ : ∀ c : GA ⧸ K, (Function.support fun d : GA ⧸ K =>
          f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)).Finite := fun c =>
        hfin f₂.2 c.out⁻¹ _
      have hfin₃ : ∀ c : GA ⧸ K, (Function.support fun d : GA ⧸ K =>
          f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out))).Finite := fun c =>
        (hfin₂ c).subset fun d hd => right_ne_zero_of_mul hd
      symm
      calc heckeSum E K f₁.1 (heckeSum E K f₂.1 h.1) g
          = ∑ᶠ c : GA ⧸ K, ∑ᶠ d : GA ⧸ K,
              f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)) :=
            finsum_congr fun c => by rw [hin c]; exact mul_finsum' _ _ (hfin₂ c)
        _ = ∑ c ∈ s, ∑ᶠ d : GA ⧸ K, f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)) :=
            finsum_eq_sum_of_support_subset _ fun c hc => hs c fun h0 => hc (by
              simp only [h0, zero_mul, finsum_zero])
        _ = ∑ᶠ d : GA ⧸ K, ∑ c ∈ s, f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)) :=
            (finsum_sum_comm s _ fun c _ => hfin₃ c).symm
        _ = ∑ᶠ d : GA ⧸ K, ∑ᶠ c : GA ⧸ K,
              f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)) :=
            finsum_congr fun d => (finsum_eq_sum_of_support_subset _ fun c hc =>
              hs c (left_ne_zero_of_mul hc)).symm
        _ = heckeSum E K (K.heckeConv E f₁.1 f₂.1) h.1 g := by
            refine finsum_congr fun d => ?_
            rw [Subgroup.heckeConv, finsum_mul' _ _ (hfin₁ f₁.2 _)]
            exact finsum_congr fun c => (mul_assoc _ _ _).symm
  { (inferInstance : AddCommGroup (K.heckeAlgebra E)) with
    mul := (· * ·)
    one := 1
    left_distrib a b c := hinj (by rw [hmul, map_add, map_add, hmul, hmul, mul_add])
    right_distrib a b c := hinj (by rw [hmul, map_add, map_add, hmul, hmul, add_mul])
    zero_mul a := hinj (by rw [hmul, map_zero, zero_mul])
    mul_zero a := hinj (by rw [hmul, map_zero, mul_zero])
    mul_assoc a b c := hinj (by rw [hmul, hmul, hmul, hmul, mul_assoc])
    one_mul a := hinj (by rw [hmul, hone, one_mul])
    mul_one a := hinj (by rw [hmul, hone, mul_one]) }

/-- The Hecke algebra is an `E`-algebra: scalars pull out of either factor of a convolution.
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
instance : Algebra E (K.heckeAlgebra E) :=
  have hfin : ∀ {f : GA → E}, f ∈ K.heckeAlgebra E → ∀ φ : GA ⧸ K → E,
      (Function.support fun c : GA ⧸ K => f c.out * φ c).Finite := by
    rintro f ⟨-, -, hS⟩ φ
    exact hS.subset fun c hc => ⟨c.out, left_ne_zero_of_mul hc, QuotientGroup.out_eq' c⟩
  Algebra.ofModule
    (fun a x y => Subtype.ext <| funext fun g => by
      change ∑ᶠ c : GA ⧸ K, a * x.1 c.out * y.1 (c.out⁻¹ * g) =
        a * ∑ᶠ c : GA ⧸ K, x.1 c.out * y.1 (c.out⁻¹ * g)
      simp only [mul_assoc]
      exact (mul_finsum' _ a (hfin x.2 _)).symm)
    (fun a x y => Subtype.ext <| funext fun g => by
      change ∑ᶠ c : GA ⧸ K, x.1 c.out * (a * y.1 (c.out⁻¹ * g)) =
        a * ∑ᶠ c : GA ⧸ K, x.1 c.out * y.1 (c.out⁻¹ * g)
      simp only [mul_left_comm _ a]
      exact (mul_finsum' _ a (hfin x.2 _)).symm)

/-- `f ↦ T(f)` as an `E`-algebra map `C_c(K_N\G(A)/K_N, E) → End(right-K_N-invariant functions)`:
the right-`K_N`-invariant functions form a module over the Hecke algebra, for any subgroup `K_N`.
`T(1_{K_N}) = 1`, and `T(f₁ * f₂) = T(f₁) ∘ T(f₂)` (the composition law, checked in the body).
See more: lafforgue-v-chtoucas, §0, unnumbered, p. 2, prose.
Catalogue: nt-con-hecke-operator-6. -/
def heckeAlgHom : K.heckeAlgebra E →ₐ[E] Module.End E (rightInvariants E K) :=
  have hout : ∀ {ψ : GA → E}, (∀ κ ∈ K, ∀ g, ψ (g * κ) = ψ g) → ∀ x : GA,
      ψ (QuotientGroup.mk x : GA ⧸ K).out = ψ x := fun hψ x => by
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
    rw [hκ, hψ κ κ.2]
  have htrans : ∀ {ψ : GA → E}, (∀ κ ∈ K, ∀ g, ψ (g * κ) = ψ g) → ∀ a : GA,
      ∑ᶠ c : GA ⧸ K, ψ (a * c.out) = ∑ᶠ c : GA ⧸ K, ψ c.out := fun hψ a => by
    refine Eq.trans (finsum_congr fun c => ?_) (finsum_comp_equiv (MulAction.toPerm a))
    have : (MulAction.toPerm a c : GA ⧸ K) = QuotientGroup.mk (a * c.out) := by
      rw [MulAction.toPerm_apply, ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
        QuotientGroup.out_eq']
    rw [this, hout hψ]
  have hfin : ∀ {f : GA → E}, f ∈ K.heckeAlgebra E → ∀ (a : GA) (φ : GA ⧸ K → E),
      (Function.support fun c : GA ⧸ K => f (a * c.out) * φ c).Finite := by
    rintro f ⟨-, -, hS⟩ a φ
    refine (hS.image fun q : GA ⧸ K => a⁻¹ • q).subset fun c hc => ?_
    refine ⟨QuotientGroup.mk (a * c.out), ⟨_, left_ne_zero_of_mul hc, rfl⟩, ?_⟩
    dsimp only
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_left, QuotientGroup.out_eq']
  have hfin₁ : ∀ {f : GA → E}, f ∈ K.heckeAlgebra E → ∀ φ : GA ⧸ K → E,
      (Function.support fun c : GA ⧸ K => f c.out * φ c).Finite := fun hf φ => by
    simpa only [one_mul] using hfin hf 1 φ
  have hone : heckeAlgebraOperator E K 1 = 1 := LinearMap.ext fun h => Subtype.ext <| funext
    fun g => by
      have hk : ∀ c : GA ⧸ K, c.out ∈ K ↔ c = QuotientGroup.mk 1 := fun c => by
        conv_rhs => rw [← QuotientGroup.out_eq' c]
        rw [QuotientGroup.eq, mul_one, inv_mem_iff]
      change ∑ᶠ c : GA ⧸ K, heckeUnit E K c.out * (h : GA → E) (g * c.out) = _
      rw [finsum_eq_single _ (QuotientGroup.mk 1)]
      · rw [heckeUnit, Set.indicator_of_mem ((hk _).2 rfl), Pi.one_apply, one_mul,
          h.2 _ ((hk _).2 rfl)]
        rfl
      · intro c hc
        rw [heckeUnit, Set.indicator_of_notMem (fun h' => hc ((hk c).1 h')), zero_mul]
  have hmul : ∀ f₁ f₂ : K.heckeAlgebra E, heckeAlgebraOperator E K (f₁ * f₂) =
      heckeAlgebraOperator E K f₁ * heckeAlgebraOperator E K f₂ := fun f₁ f₂ =>
    LinearMap.ext fun h => Subtype.ext <| funext fun g => by
      classical
      obtain ⟨s, hs⟩ : ∃ s : Finset (GA ⧸ K), ∀ c : GA ⧸ K, f₁.1 c.out ≠ 0 → c ∈ s :=
        ⟨f₁.2.2.2.toFinset, fun c hc =>
          (Set.Finite.mem_toFinset _).2 ⟨c.out, hc, QuotientGroup.out_eq' c⟩⟩
      have hin : ∀ c : GA ⧸ K, heckeSum E K f₂.1 h.1 (g * c.out) =
          ∑ᶠ d : GA ⧸ K, f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out) := fun c => by
        have hψ : ∀ κ ∈ K, ∀ y, f₂.1 (c.out⁻¹ * (y * κ)) * h.1 (g * (y * κ)) =
            f₂.1 (c.out⁻¹ * y) * h.1 (g * y) := fun κ hκ y => by
          rw [← mul_assoc, f₂.2.2.1 κ hκ, ← mul_assoc, h.2 κ hκ]
        refine Eq.trans (finsum_congr fun d => ?_)
          (htrans (ψ := fun y => f₂.1 (c.out⁻¹ * y) * h.1 (g * y)) hψ c.out)
        rw [inv_mul_cancel_left, mul_assoc]
      have hfin₂ : ∀ c : GA ⧸ K, (Function.support fun d : GA ⧸ K =>
          f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)).Finite := fun c =>
        hfin f₂.2 c.out⁻¹ _
      have hfin₃ : ∀ c : GA ⧸ K, (Function.support fun d : GA ⧸ K =>
          f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out))).Finite := fun c =>
        (hfin₂ c).subset fun d hd => right_ne_zero_of_mul hd
      symm
      calc heckeSum E K f₁.1 (heckeSum E K f₂.1 h.1) g
          = ∑ᶠ c : GA ⧸ K, ∑ᶠ d : GA ⧸ K,
              f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)) :=
            finsum_congr fun c => by rw [hin c]; exact mul_finsum' _ _ (hfin₂ c)
        _ = ∑ c ∈ s, ∑ᶠ d : GA ⧸ K, f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)) :=
            finsum_eq_sum_of_support_subset _ fun c hc => hs c fun h0 => hc (by
              simp only [h0, zero_mul, finsum_zero])
        _ = ∑ᶠ d : GA ⧸ K, ∑ c ∈ s, f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)) :=
            (finsum_sum_comm s _ fun c _ => hfin₃ c).symm
        _ = ∑ᶠ d : GA ⧸ K, ∑ᶠ c : GA ⧸ K,
              f₁.1 c.out * (f₂.1 (c.out⁻¹ * d.out) * h.1 (g * d.out)) :=
            finsum_congr fun d => (finsum_eq_sum_of_support_subset _ fun c hc =>
              hs c (left_ne_zero_of_mul hc)).symm
        _ = heckeSum E K (K.heckeConv E f₁.1 f₂.1) h.1 g := by
            refine finsum_congr fun d => ?_
            rw [Subgroup.heckeConv, finsum_mul' _ _ (hfin₁ f₁.2 _)]
            exact finsum_congr fun c => (mul_assoc _ _ _).symm
  AlgHom.ofLinearMap (heckeAlgebraOperator E K) hone hmul

end FunctionField

namespace AlgebraicGeometry

/-- The Hecke functor `φ_{I,W}(F) = q_{1,!}(q_0^* F ⊗ F_{I,W})`, functorial in `W ∈ Rep((Ĝ)^I)`,
for `Bun_G ←q_0— Hecke_I —q_1→ Bun_G × X^I`: `q₀ = q_0^*`, `q₁ = q_{1,!}` and
`kernel : W ↦ F_{I,W}` (the pullback of the Satake sheaf `S_{I,W}`, up to shift the IC sheaf of
`Hecke_{I,W}` for `W` irreducible).
See more: lafforgue-v-chtoucas, §15, unnumbered, p. 173, prose.
See more: agkrrv-restricted-variation, §20.2.1, unnumbered.
See more: agkrrv-restricted-variation, formula (0.8), §0.7.3.
See more: beilinson-drinfeld-hitchin, §5.2.4, equation (254).
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 11.
See more: fgv-whittaker-patterns, Formula (1.2).
See more: fgv-whittaker-patterns, §1.4.
See more: fgv-whittaker-patterns, §1.4, unnumbered (end of section).
See more: fgv-whittaker-patterns, §A.1, unnumbered.
See more: frenkel-lectures-langlands-cft, equation (6.1).
See more: gaitsgory-recent-progress-bourbaki, §2.2.1.
See more: gaitsgory-seminar-notes-2009, §1.3, unnumbered.
See more: gaitsgory-seminar-notes-2009, §1.2, unnumbered.
See more: gaitsgory-vanishing-conjecture, §7.1, unnumbered.
See more: gaitsgory-vanishing-conjecture, §7.2, unnumbered.
See more: gaitsgory-vanishing-conjecture, §1.7, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose and displayed equations.
See more: ginzburg-perverse-loop-group, equation (1.5.0) [unnumbered or garbled display], p. 12.
Catalogue: nt-con-hecke-functor-geometric-langlands. -/
def heckeFunctor {C M D R : Type*} [Category C] [Category M] [MonoidalCategory M] [Category D]
    [Category R] (q₀ : C ⥤ M) (kernel : R ⥤ M) (q₁ : M ⥤ D) : R ⥤ C ⥤ D :=
  kernel ⋙ tensoringRight M ⋙ (Functor.whiskeringLeft C M M).obj q₀ ⋙
    (Functor.whiskeringRight C M D).obj q₁

variable {C : Type*} [Category C] {R D L : ℕ → Type*} [∀ n, Category (R n)] [∀ n, Category (D n)]
  [∀ n, Category (L n)]

/-- A Hecke eigensheaf structure (⸢propre pour `E`⸣) on `F ∈ D^b_c(Bun_G)`: isomorphisms
`φ_{I,W}(F) ≅ F ⊠ W_E` natural in `W` (`eigen`), compatible with fusion along `ζ : I → J`:
`Δ_ζ^*` of the isomorphism for `W` is the one for `W^ζ`, through `fus`
(`Δ_ζ^* φ_{I,W} ≅ φ_{J,W^ζ}`), `boxFus` (`Δ_ζ^*(F ⊠ -) ≅ F ⊠ Δ_ζ^*`) and `locFus`
(`Δ_ζ^* W_E ≅ (W^ζ)_E`); and compatible with exterior products (`exterior`): for
`W₁ ∈ Rep(Ĝ^{I₁})`, `W₂ ∈ Rep(Ĝ^{I₂})` the isomorphism for `W₁ ⊠ W₂` (`boxR`) is the composite
of those for `W₂` and `W₁` through `comp` (`φ_{I₁⊔I₂,W₁⊠W₂} ≅ φ_{I₁,W₁} ∘ φ_{I₂,W₂}`, with
`φrel` the relative Hecke functor `φ_{I₁,W₁}` on `D(Bun_G × X^{I₂})`), `relBox`
(`φ_{I₁,W₁}(F ⊠ V) ≅ φ_{I₁,W₁}(F) ⊠ V`, `boxD` the exterior product with a local system on
`X^{I₂}`), `boxAssoc` (`(F ⊠ V₁) ⊠ V₂ ≅ F ⊠ (V₁ ⊠ V₂)`, `boxL` the exterior product of local
systems) and `locBox` (`(W₁ ⊠ W₂)_E ≅ W₁_E ⊠ W₂_E`).
See more: lafforgue-v-chtoucas, §15, unnumbered, pp. 173-174, prose.
See more: decataldo-migliorini-decomposition, §4.8, unnumbered, p. 80, prose.
See more: agkrrv-restricted-variation, §13.1.4, formulas (13.3)-(13.4).
See more: agkrrv-restricted-variation, §0.1, unnumbered.
See more: arinkin-gaitsgory-singular-support, §1.1.8, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.4.2.
See more: beilinson-drinfeld-hitchin, 5.4.10.
See more: decataldo-migliorini-decomposition, §4.8, unnumbered, p. 80, prose.
See more: fgv-whittaker-patterns, §1.1, formulas (1.3)-(1.4).
See more: frenkel-gaitsgory-local-geometric-langlands, §0.1, eq. (0.1).
See more: frenkel-langlands-loop-groups, §10.5.2, unnumbered, p. 372.
See more: frenkel-langlands-loop-groups, §10.5.1, unnumbered (p. 368, prose).
See more: frenkel-lectures-langlands-cft, equation (6.2).
See more: frenkel-lectures-langlands-cft, equation (3.9).
See more: gaitsgory-outline-gl2, §3.5.3, unnumbered.
See more: gaitsgory-outline-gl2, §0.3.2, unnumbered.
See more: gaitsgory-seminar-notes-2009, Definition 1.7.
See more: gaitsgory-seminar-notes-2009, Definition 1.9.
See more: gaitsgory-vanishing-conjecture, §0.1, prose.
See more: ginzburg-perverse-loop-group, equation (1.5.4).
See more: glc-i-construction-functor, §6.1.1.
See more: glc-i-construction-functor, §6.1.1.
See more: glc-v-multiplicity-one, §0.2.1, unnumbered.
Catalogue: nt-def-hecke-eigensheaf. -/
structure HeckeEigensheaf (φ : ∀ n, R n ⥤ C ⥤ D n)
    (res : ∀ {m n}, (Fin m → Fin n) → R m ⥤ R n) (Δ : ∀ {m n}, (Fin m → Fin n) → D m ⥤ D n)
    (fus : ∀ {m n} (ζ : Fin m → Fin n),
      φ m ⋙ (Functor.whiskeringRight C _ _).obj (Δ ζ) ≅ res ζ ⋙ φ n)
    (box : ∀ n, C ⥤ L n ⥤ D n) (ΔL : ∀ {m n}, (Fin m → Fin n) → L m ⥤ L n)
    (boxFus : ∀ {m n} (ζ : Fin m → Fin n) (F : C), (box m).obj F ⋙ Δ ζ ≅ ΔL ζ ⋙ (box n).obj F)
    (loc : ∀ n, R n ⥤ L n) (locFus : ∀ {m n} (ζ : Fin m → Fin n), loc m ⋙ ΔL ζ ≅ res ζ ⋙ loc n)
    (φrel : ∀ m n, R m ⥤ D n ⥤ D (m + n)) (boxR : ∀ m n, R m ⥤ R n ⥤ R (m + n))
    (comp : ∀ m n (W₁ : R m) (W₂ : R n),
      (φ (m + n)).obj (((boxR m n).obj W₁).obj W₂) ≅ (φ n).obj W₂ ⋙ (φrel m n).obj W₁)
    (boxL : ∀ m n, L m ⥤ L n ⥤ L (m + n))
    (locBox : ∀ m n (W₁ : R m) (W₂ : R n), (loc (m + n)).obj (((boxR m n).obj W₁).obj W₂) ≅
      ((boxL m n).obj ((loc m).obj W₁)).obj ((loc n).obj W₂))
    (boxD : ∀ m n, D m ⥤ L n ⥤ D (m + n))
    (relBox : ∀ m n (W₁ : R m) (G : C),
      (box n).obj G ⋙ (φrel m n).obj W₁ ≅ (boxD m n).obj (((φ m).obj W₁).obj G))
    (boxAssoc : ∀ m n (G : C) (V₁ : L m) (V₂ : L n),
      ((boxD m n).obj (((box m).obj G).obj V₁)).obj V₂ ≅
        ((box (m + n)).obj G).obj (((boxL m n).obj V₁).obj V₂))
    (F : C) where
  /-- `φ_{I,W}(F) ≅ F ⊠ W_E`, natural in `W`. -/
  eigen : ∀ n, (φ n).flip.obj F ≅ loc n ⋙ (box n).obj F
  /-- Compatibility with fusion: `Δ_ζ^*(eigen_{I,W})` is `eigen_{J,W^ζ}` up to the given isos. -/
  fusion : ∀ {m n} (ζ : Fin m → Fin n) (W : R m),
    (Δ ζ).map ((eigen m).hom.app W) ≫ (boxFus ζ F).hom.app ((loc m).obj W) ≫
      ((box n).obj F).map ((locFus ζ).hom.app W) =
    ((fus ζ).hom.app W).app F ≫ (eigen n).hom.app ((res ζ).obj W)
  /-- Compatibility with exterior products: `eigen_{I₁⊔I₂,W₁⊠W₂}` is the composite of
  `eigen_{I₂,W₂}` and `eigen_{I₁,W₁}` through `comp`, `relBox`, `boxAssoc` and `locBox`. -/
  exterior : ∀ m n (W₁ : R m) (W₂ : R n),
    (comp m n W₁ W₂).hom.app F ≫ ((φrel m n).obj W₁).map ((eigen n).hom.app W₂) ≫
      (relBox m n W₁ F).hom.app ((loc n).obj W₂) ≫
      ((boxD m n).map ((eigen m).hom.app W₁)).app ((loc n).obj W₂) ≫
      (boxAssoc m n F ((loc m).obj W₁) ((loc n).obj W₂)).hom ≫
      ((box (m + n)).obj F).map (locBox m n W₁ W₂).inv =
    (eigen (m + n)).hom.app (((boxR m n).obj W₁).obj W₂)

end AlgebraicGeometry

namespace CategoryTheory.ShriekSheafFormalism

open AlgebraicGeometry

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (F : ShriekSheafFormalism C)

/-- The exterior product `K ⊠ V = pr₁^*K ⊗ pr₂^*V` on `B × Y` (`B ⊗ Y` in `C`), for `K ∈ D(B)`
and `V ∈ D(Y)`.
See more: lafforgue-v-chtoucas, §15, unnumbered, pp. 173-174, prose.
Catalogue: nt-def-hecke-eigensheaf. -/
def boxProduct (B Y : C) : F.D B ⥤ F.D Y ⥤ F.D (B ⊗ Y) :=
  F.pull (CartesianMonoidalCategory.fst B Y) ⋙ curriedTensor (F.D (B ⊗ Y)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (F.pull (CartesianMonoidalCategory.snd B Y))

/-- A Hecke eigensheaf structure (⸢propre pour `E`⸣) on `K ∈ D(Bun_G)` in the sheaf formalism
`F`: the `HeckeEigensheaf` whose Hecke functors are `φ_{I,W} = q_{1,!}(q_0^*(-) ⊗ F_{I,W})`
(`heckeFunctor` at `F.pull q_0`, `F.pushShriek q_1`, for `Bun_G ←q_0— Hecke_I —q_1→ Bun_G × X^I`),
whose fusion functors are the inverse images `Δ_ζ^*` along the diagonals
`Bun_G × X^J → Bun_G × X^I` and `X^J → X^I` (`δ ζ`, for `ζ : I → J`), and whose exterior product
is `K ⊠ V = pr₁^*K ⊗ pr₂^*V` (`boxProduct`). The spaces `X^I` with their diagonals, the Hecke
stacks with `q_0`, `q_1`, the kernels `W ↦ F_{I,W}`, `W ↦ W^ζ`, `W ↦ W_E` and the isomorphisms
and exterior-product data of `HeckeEigensheaf` stay parameters.
See more: lafforgue-v-chtoucas, §15, unnumbered, pp. 173-174, prose.
Catalogue: nt-def-hecke-eigensheaf. -/
abbrev HeckeEigensheaf (Bun : C) (XI : ℕ → C) (δ : ∀ {m n : ℕ}, (Fin m → Fin n) → (XI n ⟶ XI m))
    (Hck : ℕ → C) (q₀ : ∀ n, Hck n ⟶ Bun) (q₁ : ∀ n, Hck n ⟶ Bun ⊗ XI n)
    {R : ℕ → Type*} [∀ n, Category (R n)] (kernel : ∀ n, R n ⥤ F.D (Hck n))
    (res : ∀ {m n}, (Fin m → Fin n) → R m ⥤ R n)
    (fus : ∀ {m n} (ζ : Fin m → Fin n),
      heckeFunctor (F.pull (q₀ m)) (kernel m) (F.pushShriek (q₁ m)) ⋙
          (Functor.whiskeringRight _ _ _).obj (F.pull (Bun ◁ δ ζ)) ≅
        res ζ ⋙ heckeFunctor (F.pull (q₀ n)) (kernel n) (F.pushShriek (q₁ n)))
    (boxFus : ∀ {m n} (ζ : Fin m → Fin n) (K : F.D Bun),
      (F.boxProduct Bun (XI m)).obj K ⋙ F.pull (Bun ◁ δ ζ) ≅
        F.pull (δ ζ) ⋙ (F.boxProduct Bun (XI n)).obj K)
    (loc : ∀ n, R n ⥤ F.D (XI n))
    (locFus : ∀ {m n} (ζ : Fin m → Fin n), loc m ⋙ F.pull (δ ζ) ≅ res ζ ⋙ loc n)
    (φrel : ∀ m n, R m ⥤ F.D (Bun ⊗ XI n) ⥤ F.D (Bun ⊗ XI (m + n)))
    (boxR : ∀ m n, R m ⥤ R n ⥤ R (m + n))
    (comp : ∀ m n (W₁ : R m) (W₂ : R n),
      (heckeFunctor (F.pull (q₀ (m + n))) (kernel (m + n)) (F.pushShriek (q₁ (m + n)))).obj
          (((boxR m n).obj W₁).obj W₂) ≅
        (heckeFunctor (F.pull (q₀ n)) (kernel n) (F.pushShriek (q₁ n))).obj W₂ ⋙
          (φrel m n).obj W₁)
    (boxL : ∀ m n, F.D (XI m) ⥤ F.D (XI n) ⥤ F.D (XI (m + n)))
    (locBox : ∀ m n (W₁ : R m) (W₂ : R n), (loc (m + n)).obj (((boxR m n).obj W₁).obj W₂) ≅
      ((boxL m n).obj ((loc m).obj W₁)).obj ((loc n).obj W₂))
    (boxD : ∀ m n, F.D (Bun ⊗ XI m) ⥤ F.D (XI n) ⥤ F.D (Bun ⊗ XI (m + n)))
    (relBox : ∀ m n (W₁ : R m) (G : F.D Bun),
      (F.boxProduct Bun (XI n)).obj G ⋙ (φrel m n).obj W₁ ≅ (boxD m n).obj
        (((heckeFunctor (F.pull (q₀ m)) (kernel m) (F.pushShriek (q₁ m))).obj W₁).obj G))
    (boxAssoc : ∀ m n (G : F.D Bun) (V₁ : F.D (XI m)) (V₂ : F.D (XI n)),
      ((boxD m n).obj (((F.boxProduct Bun (XI m)).obj G).obj V₁)).obj V₂ ≅
        ((F.boxProduct Bun (XI (m + n))).obj G).obj (((boxL m n).obj V₁).obj V₂))
    (K : F.D Bun) : Type _ :=
  AlgebraicGeometry.HeckeEigensheaf (C := F.D Bun) (R := R) (D := fun n => F.D (Bun ⊗ XI n))
    (L := fun n => F.D (XI n))
    (fun n => heckeFunctor (F.pull (q₀ n)) (kernel n) (F.pushShriek (q₁ n))) res
    (fun ζ => F.pull (Bun ◁ δ ζ)) fus (fun n => F.boxProduct Bun (XI n)) (fun ζ => F.pull (δ ζ))
    boxFus loc locFus φrel boxR comp boxL locBox boxD relBox boxAssoc K

end CategoryTheory.ShriekSheafFormalism
