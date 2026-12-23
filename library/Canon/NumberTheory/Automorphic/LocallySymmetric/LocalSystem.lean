import Canon.NumberTheory.Automorphic.LocallySymmetric.Neat
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

open CategoryTheory TopologicalSpace Opposite IsDedekindDomain

universe w

noncomputable section

namespace DoubleCoset

variable {Δ P : Type} [Group Δ] [Group P] (V : Type) [MulAction Δ V] (ι : Δ →* P) (L : Subgroup P)

/-- The relation `(v, p) ∼ (δ • v, ι(δ) p l)` (`δ ∈ Δ`, `l ∈ L`) on `V × P`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.1)-(15.2.2), unnumbered.
Catalogue: nt-con-local-system. -/
def twistedSetoid : Setoid (V × P) where
  r a b := ∃ δ : Δ, ∃ l ∈ L, b.1 = δ • a.1 ∧ b.2 = ι δ * a.2 * l
  iseqv := ⟨fun _ => ⟨1, 1, L.one_mem, (one_smul _ _).symm, by rw [map_one, one_mul, mul_one]⟩,
    fun ⟨δ, l, hl, h1, h2⟩ => ⟨δ⁻¹, l⁻¹, L.inv_mem hl, by rw [h1, inv_smul_smul],
      by rw [h2, map_inv]; group⟩,
    fun ⟨δ, l, hl, h1, h2⟩ ⟨δ', l', hl', h1', h2'⟩ => ⟨δ' * δ, l * l', L.mul_mem hl hl',
      by rw [h1', h1, mul_smul], by rw [h2', h2, map_mul]; group⟩⟩

/-- The quotient `Δ\(V × P)/L` by `twistedSetoid`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.1)-(15.2.2), unnumbered.
Catalogue: nt-con-local-system. -/
def TwistedQuotient : Type := _root_.Quotient (twistedSetoid V ι L)

/-- `Δ\(V × P)/L` carries the quotient topology of `V × P`, `V` discrete.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.1)-(15.2.2), unnumbered.
Catalogue: nt-con-local-system. -/
instance [TopologicalSpace P] : TopologicalSpace (TwistedQuotient V ι L) :=
  letI : TopologicalSpace V := ⊥
  inferInstanceAs (TopologicalSpace (_root_.Quotient (twistedSetoid V ι L)))

variable {V ι L} in
/-- The projection `Δ\(V × P)/L → H\P/L`, `[v, p] ↦ [p]`, for `ι(Δ) ⊆ H`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.1)-(15.2.2), unnumbered.
Catalogue: nt-con-local-system. -/
def TwistedQuotient.proj (H : Subgroup P) (hH : ∀ δ, ι δ ∈ H) :
    TwistedQuotient V ι L → Quotient (H : Set P) L :=
  _root_.Quotient.lift (fun a => mk H L a.2) fun _ _ ⟨δ, l, hl, _, h2⟩ =>
    (DoubleCoset.eq H L _ _).2 ⟨ι δ, hH δ, l, hl, h2⟩

end DoubleCoset

namespace LinearAlgebraicGroup

variable {N : ℕ} (G : LinearAlgebraicGroup N) (Γ : Subgroup (G.points ℚ))
  (Kinf : Subgroup (G.points ℝ)) (V : Type) [AddCommGroup V] [DistribMulAction (G.points ℚ) V]

/-- The local system `𝒱_Γ = Γ\(V × X) = Γ\(V × G(ℝ))/(A_G K_∞)`, `Γ` acting diagonally.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.1)-(15.2.2), unnumbered.
Catalogue: nt-con-local-system. -/
abbrev LocalSystemSpace : Type :=
  DoubleCoset.TwistedQuotient V ((G.pointsMap (Algebra.ofId ℚ ℝ)).comp Γ.subtype)
    (G.splitComponent ⊔ Kinf)

/-- The projection `𝒱_Γ → Γ\X`, `Γ(v, x) ↦ Γx`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.1)-(15.2.2), unnumbered.
Catalogue: nt-con-local-system. -/
def localSystemProj : C(G.LocalSystemSpace Γ Kinf V, G.ArithmeticQuotient Γ Kinf) where
  toFun := DoubleCoset.TwistedQuotient.proj (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ)))
    fun γ => Subgroup.mem_map_of_mem _ γ.2
  continuous_toFun := by
    let _ : TopologicalSpace V := ⊥
    exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_snd)

/-- Sections of `𝒱_Γ` over `U ⊆ Γ\X`: locally constant `f` on the preimage of `U` in `G(ℝ)` with
`f(γxl) = γ • f(x)` (`γ ∈ Γ`, `l ∈ A_G K_∞`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.3)-(15.2.4), unnumbered.
Catalogue: nt-con-the-sheaf-of-sections-of-a-local-system. -/
def localSystemSections (U : Opens (TopCat.of (G.ArithmeticQuotient Γ Kinf))) :
    AddSubgroup ({x : G.points ℝ // (DoubleCoset.mk _ _ x : G.ArithmeticQuotient Γ Kinf) ∈ U} → V)
    where
  carrier := {f | (∀ y y' (γ : Γ) l, l ∈ G.splitComponent ⊔ Kinf →
      y'.1 = G.pointsMap (Algebra.ofId ℚ ℝ) γ * y.1 * l → f y' = γ • f y) ∧ IsLocallyConstant f}
  zero_mem' := ⟨fun _ _ γ _ _ _ => (smul_zero γ).symm, IsLocallyConstant.const 0⟩
  add_mem' ha hb := ⟨fun y y' γ l hl e => by
    rw [Pi.add_apply, Pi.add_apply, ha.1 y y' γ l hl e, hb.1 y y' γ l hl e, smul_add],
    ha.2.add hb.2⟩
  neg_mem' ha := ⟨fun y y' γ l hl e => by
    rw [Pi.neg_apply, Pi.neg_apply, ha.1 y y' γ l hl e, smul_neg], ha.2.neg⟩

/-- The presheaf `U ↦ 𝒱|U` of abelian groups on `Γ\X`, with restriction of functions.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.3)-(15.2.4), unnumbered.
Catalogue: nt-con-the-sheaf-of-sections-of-a-local-system. -/
def localSystemPresheaf : (TopCat.of (G.ArithmeticQuotient Γ Kinf)).Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (G.localSystemSections Γ Kinf V U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f => ⟨f.1 ∘ fun y => ⟨y.1, i.unop.le y.2⟩,
        fun y y' γ l hl e => f.2.1 ⟨y.1, i.unop.le y.2⟩ ⟨y'.1, i.unop.le y'.2⟩ γ l hl e,
        f.2.2.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of sections `𝒱` of the local system `𝒱_Γ → Γ\X`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.3)-(15.2.4), unnumbered.
Catalogue: nt-con-the-sheaf-of-sections-of-a-local-system. -/
def localSystemSheaf : (TopCat.of (G.ArithmeticQuotient Γ Kinf)).Sheaf AddCommGrpCat.{0} :=
  (presheafToSheaf (Opens.grothendieckTopology _) _).obj (G.localSystemPresheaf Γ Kinf V)

/-- `H^n(Γ\X, 𝒱)`: the `n`-th sheaf cohomology (`Sheaf.H`) of the local system sheaf `𝒱_Γ`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, equation (15.2.5), unnumbered.
Catalogue: nt-not-cohomology-h-x-of-a-locally-symmetric-space-with-local-syste. -/
abbrev localSystemCohomology
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (TopCat.of (G.ArithmeticQuotient Γ Kinf)))
      AddCommGrpCat.{0})]
    (n : ℕ) : Type w :=
  Sheaf.H (G.localSystemSheaf Γ Kinf V) n

/-- `H^n(Γ\X, 𝒱)` is an abelian group (the group structure of `Ext`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, equation (15.2.5), unnumbered.
Catalogue: nt-not-cohomology-h-x-of-a-locally-symmetric-space-with-local-syste. -/
instance instAddCommGroupLocalSystemCohomology
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (TopCat.of (G.ArithmeticQuotient Γ Kinf)))
      AddCommGrpCat.{0})]
    (n : ℕ) : AddCommGroup (G.localSystemCohomology Γ Kinf V n) :=
  Abelian.Ext.instAddCommGroup

variable (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ)))

/-- The adelic local system `𝒱_K = G(ℚ)\(V × X × G(𝔸^∞))/K`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, §15.2, unnumbered (p. 79,
prose, adelic setting).
Catalogue: nt-con-the-adelic-local-system-k. -/
abbrev AdelicLocalSystemSpace : Type :=
  DoubleCoset.TwistedQuotient V G.diagonal ((G.splitComponent ⊔ Kinf).prod K)

/-- The projection `𝒱_K → Sh_K`, `[v, x, h] ↦ [x, h]`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, §15.2, unnumbered (p. 79,
prose, adelic setting).
Catalogue: nt-con-the-adelic-local-system-k. -/
def adelicLocalSystemProj : C(G.AdelicLocalSystemSpace Kinf V K, G.ShimuraManifold Kinf K) where
  toFun := DoubleCoset.TwistedQuotient.proj G.diagonal.range fun δ => ⟨δ, rfl⟩
  continuous_toFun := by
    let _ : TopologicalSpace V := ⊥
    exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_snd)

/-- Sections of `𝒱_K` over `U ⊆ Sh_K`: locally constant `f` on the preimage of `U` in
`G(ℝ) × G(𝔸^∞)` with `f(δyl) = δ • f(y)` (`δ ∈ G(ℚ)`, `l ∈ A_G K_∞ × K`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, §15.2, unnumbered (p. 79,
prose, adelic setting).
Catalogue: nt-con-the-adelic-local-system-k. -/
def adelicLocalSystemSectionsOn (U : Opens (TopCat.of (G.ShimuraManifold Kinf K))) :
    AddSubgroup ({y : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ) //
      (DoubleCoset.mk G.diagonal.range ((G.splitComponent ⊔ Kinf).prod K) y :
        G.ShimuraManifold Kinf K) ∈ U} → V) where
  carrier := {f | (∀ y y' (δ : G.points ℚ) l, l ∈ (G.splitComponent ⊔ Kinf).prod K →
      y'.1 = G.diagonal δ * y.1 * l → f y' = δ • f y) ∧ IsLocallyConstant f}
  zero_mem' := ⟨fun _ _ δ _ _ _ => (smul_zero δ).symm, IsLocallyConstant.const 0⟩
  add_mem' ha hb := ⟨fun y y' δ l hl e => by
    rw [Pi.add_apply, Pi.add_apply, ha.1 y y' δ l hl e, hb.1 y y' δ l hl e, smul_add],
    ha.2.add hb.2⟩
  neg_mem' ha := ⟨fun y y' δ l hl e => by
    rw [Pi.neg_apply, Pi.neg_apply, ha.1 y y' δ l hl e, smul_neg], ha.2.neg⟩

/-- The presheaf `U ↦ 𝒱_K|U` of abelian groups on `Sh_K`, with restriction of functions.
See more: Getz–Hahn, An Introduction to Automorphic Representations, §15.2, unnumbered (p. 79,
prose, adelic setting).
Catalogue: nt-con-the-adelic-local-system-k. -/
def adelicLocalSystemPresheaf :
    (TopCat.of (G.ShimuraManifold Kinf K)).Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (G.adelicLocalSystemSectionsOn Kinf V K U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f => ⟨f.1 ∘ fun y => ⟨y.1, i.unop.le y.2⟩,
        fun y y' δ l hl e => f.2.1 ⟨y.1, i.unop.le y.2⟩ ⟨y'.1, i.unop.le y'.2⟩ δ l hl e,
        f.2.2.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of sections `𝒱` of the adelic local system `𝒱_K → Sh_K`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, §15.2, unnumbered (p. 79,
prose, adelic setting).
Catalogue: nt-con-the-adelic-local-system-k. -/
def adelicLocalSystemSheaf : (TopCat.of (G.ShimuraManifold Kinf K)).Sheaf AddCommGrpCat.{0} :=
  (presheafToSheaf (Opens.grothendieckTopology _) _).obj (G.adelicLocalSystemPresheaf Kinf V K)

/-- `H^n(Sh_K, 𝒱)`: the `n`-th sheaf cohomology (`Sheaf.H`) of the local system sheaf `𝒱_K`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.8), unnumbered (p. 80).
Catalogue: nt-con-hecke-operator-5. -/
abbrev adelicLocalSystemCohomology
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (TopCat.of (G.ShimuraManifold Kinf K)))
      AddCommGrpCat.{0})]
    (n : ℕ) : Type w :=
  Sheaf.H (G.adelicLocalSystemSheaf Kinf V K) n

/-- `H^n(Sh_K, 𝒱)` is an abelian group (the group structure of `Ext`).
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.8), unnumbered (p. 80).
Catalogue: nt-con-hecke-operator-5. -/
instance instAddCommGroupAdelicLocalSystemCohomology
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology (TopCat.of (G.ShimuraManifold Kinf K)))
      AddCommGrpCat.{0})]
    (n : ℕ) : AddCommGroup (G.adelicLocalSystemCohomology Kinf V K n) :=
  Abelian.Ext.instAddCommGroup

variable {K} {K' : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))}
  (g : G.points (FiniteAdeleRing ℤ ℚ)) (h : K' ≤ K.map (MulAut.conj g).toMonoidHom)

/-- The pullback `T_g^*𝒱_K = 𝒱_K ×_{Sh_K} Sh_{K'}` along `T_g : Sh_{K'} → Sh_K`, with the
subspace topology of `𝒱_K × Sh_{K'}`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, equation (15.2.7), unnumbered
(p. 79); named on p. 80.
Catalogue: nt-con-lift-of-a-hecke-correspondence-to-local-systems. -/
abbrev HeckePullback : Type :=
  {p : G.AdelicLocalSystemSpace Kinf V K × G.ShimuraManifold Kinf K' //
    G.adelicLocalSystemProj Kinf V K p.1 = G.heckeCorrespondence Kinf g h p.2}

/-- The lift `θ : 𝒱_{K'} → T_g^*𝒱_K`, `[v, x, h] ↦ ([v, x, hg], [x, h])`, a continuous map.
See more: Getz–Hahn, An Introduction to Automorphic Representations, equation (15.2.7), unnumbered
(p. 79); named on p. 80.
Catalogue: nt-con-lift-of-a-hecke-correspondence-to-local-systems. -/
def heckeLift : C(G.AdelicLocalSystemSpace Kinf V K', G.HeckePullback Kinf V g h) where
  toFun := Quotient.lift
    (fun a => ⟨(Quotient.mk _ (a.1, a.2 * (1, g)), DoubleCoset.mk _ _ a.2), rfl⟩)
    fun a b ⟨δ, l, hl, h1, h2⟩ => by
      obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.mp (h (Subgroup.mem_prod.mp hl).2)
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at hk'
      have e : l * (1, g) = (1, g) * (l.1, k) :=
        Prod.ext (by rw [Prod.fst_mul, Prod.fst_mul, mul_one, one_mul])
          (by rw [Prod.snd_mul, Prod.snd_mul, ← hk']; group)
      refine Subtype.ext (Prod.ext (Quotient.sound ⟨δ, (l.1, k),
        Subgroup.mem_prod.mpr ⟨(Subgroup.mem_prod.mp hl).1, hk⟩, h1, ?_⟩)
        ((DoubleCoset.eq _ _ _ _).2 ⟨G.diagonal δ, ⟨δ, rfl⟩, l, hl, h2⟩))
      rw [h2, mul_assoc _ l, e]; simp only [mul_assoc]
  continuous_toFun := by
    let _ : TopologicalSpace V := ⊥
    exact continuous_quot_lift _ (Continuous.subtype_mk ((continuous_quot_mk.comp
      (continuous_fst.prodMk (continuous_snd.mul continuous_const))).prodMk
        (continuous_quot_mk.comp continuous_snd)) _)

/-- `K ∩ g⁻¹Kg`, as a subgroup of `K`: `T_g⁻¹[x, a] = {[x, akg⁻¹] | k ∈ K/(K ∩ g⁻¹Kg)}`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.8), unnumbered (p. 80).
Catalogue: nt-con-hecke-operator-5. -/
def heckeIndex (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))) : Subgroup K :=
  (K.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K

/-- Global sections of `𝒱_K` (`H^0(Sh_K, 𝒱)`): `f : G(ℝ) × G(𝔸^∞) → V` with
`f(δyl) = δ • f(y)` (`δ ∈ G(ℚ)`, `l ∈ A_G K_∞ × K`), locally constant on `G(ℝ) × G(𝔸^∞)`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.8), unnumbered (p. 80).
Catalogue: nt-con-hecke-operator-5. -/
def adelicLocalSystemSections (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))) :
    AddSubgroup (G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ) → V) where
  carrier := {f | (∀ y (δ : G.points ℚ) l, l ∈ (G.splitComponent ⊔ Kinf).prod K →
      f (G.diagonal δ * y * l) = δ • f y) ∧ IsLocallyConstant f}
  zero_mem' := ⟨fun _ δ _ _ => (smul_zero δ).symm, IsLocallyConstant.const 0⟩
  add_mem' ha hb := ⟨fun y δ l hl => by
    rw [Pi.add_apply, Pi.add_apply, ha.1 y δ l hl, hb.1 y δ l hl, smul_add], ha.2.add hb.2⟩
  neg_mem' ha := ⟨fun y δ l hl => by rw [Pi.neg_apply, Pi.neg_apply, ha.1 y δ l hl, smul_neg],
    ha.2.neg⟩

/-- The Hecke operator `T(g) = T_{g*} ∘ θ ∘ T_1^*` on `H^0(Sh_K, 𝒱)`:
`(T(g)f)(y) = ∑_{k ∈ K/(K ∩ g⁻¹Kg)} f(y(1, kg⁻¹))`.
See more: Getz–Hahn, An Introduction to Automorphic Representations, (15.2.8), unnumbered (p. 80).
Catalogue: nt-con-hecke-operator-5. -/
def heckeOperator (K : Subgroup (G.points (FiniteAdeleRing ℤ ℚ)))
    [Finite (K ⧸ G.heckeIndex g K)] :
    G.adelicLocalSystemSections Kinf V K →+ G.adelicLocalSystemSections Kinf V K :=
  letI := Fintype.ofFinite (K ⧸ G.heckeIndex g K)
  let t (f : G.adelicLocalSystemSections Kinf V K) (y : G.points ℝ × G.points _)
      (c : K ⧸ G.heckeIndex g K) : V :=
    Quotient.liftOn' c (fun k : K => f.1 (y.1, y.2 * ((k : G.points _) * g⁻¹))) fun k k' hkk' => by
      rw [QuotientGroup.leftRel_apply, heckeIndex, Subgroup.mem_subgroupOf] at hkk'
      obtain ⟨m, hm, e⟩ := Subgroup.mem_map.mp hkk'
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv,
        Subgroup.coe_mul, Subgroup.coe_inv] at e
      have key : ((y.1, y.2 * ((k' : G.points _) * g⁻¹)) : G.points ℝ × G.points _) =
          G.diagonal 1 * (y.1, y.2 * ((k : G.points _) * g⁻¹)) * (1, m) := by
        rw [map_one, one_mul, Prod.mk_mul_mk, mul_one,
          show (k' : G.points _) = (k : G.points _) * (g⁻¹ * m * g) by rw [e]; group]
        congr 1; group
      rw [key, f.2.1 _ 1 _ (Subgroup.mem_prod.mpr ⟨one_mem _, hm⟩), one_smul]
  { toFun := fun f => ⟨fun y => ∑ c, t f y c, fun y δ l hl => by
        have hl2 := (Subgroup.mem_prod.mp hl).2
        show ∑ c, t f _ c = δ • ∑ c, t f y c
        rw [Finset.smul_sum]
        refine Fintype.sum_equiv (MulAction.toPerm (⟨l.2, hl2⟩ : K)) _ _ fun c => ?_
        induction c using QuotientGroup.induction_on with | H k => ?_
        have ht : ∀ (y : G.points ℝ × G.points _) (k : K),
            t f y (k : K ⧸ G.heckeIndex g K) = f.1 (y.1, y.2 * ((k : G.points _) * g⁻¹)) :=
          fun _ _ => rfl
        rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, ht, ht, smul_eq_mul]
        have e : ((G.diagonal δ * y * l).1, (G.diagonal δ * y * l).2 * ((k : G.points _) * g⁻¹)) =
            G.diagonal δ * (y.1, y.2 * (((⟨l.2, hl2⟩ * k : K) : G.points _) * g⁻¹)) * (l.1, 1) :=
          Prod.ext (by simp only [Prod.fst_mul])
            (by simp only [Prod.snd_mul, Subgroup.coe_mul, mul_one, mul_assoc])
        exact (congrArg f.1 e).trans
          (f.2.1 _ δ _ (Subgroup.mem_prod.mpr ⟨(Subgroup.mem_prod.mp hl).1, one_mem _⟩)),
      by
        show IsLocallyConstant fun y => ∑ c, t f y c
        rw [show (fun y => ∑ c, t f y c) = ∑ c, fun y => t f y c from
          funext fun y => (Finset.sum_apply y Finset.univ fun c y => t f y c).symm]
        refine Finset.sum_induction _ IsLocallyConstant (fun _ _ h1 h2 => h1.add h2)
          (IsLocallyConstant.const 0) fun c _ => ?_
        induction c using QuotientGroup.induction_on with
        | H k =>
          exact (show IsLocallyConstant
              (f.1 ∘ fun y : G.points ℝ × G.points (FiniteAdeleRing ℤ ℚ) =>
                (y.1, y.2 * ((k : G.points _) * g⁻¹))) from
            f.2.2.comp_continuous (continuous_fst.prodMk (continuous_snd.mul continuous_const)))⟩
    map_zero' := Subtype.ext <| funext fun _ => Finset.sum_eq_zero fun c _ => by
      induction c using QuotientGroup.induction_on with | H k => rfl
    map_add' := fun f f' => Subtype.ext <| funext fun y => by
      show ∑ c, t (f + f') y c = ∑ c, t f y c + ∑ c, t f' y c
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      induction c using QuotientGroup.induction_on with | H k => rfl }

end LinearAlgebraicGroup
