import Canon.NumberTheory.GaloisRepresentation.AdicLocalSystem
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Basic

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme
open scoped Pointwise

noncomputable section

namespace AdicLocalSystemSanity

section Constant

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {R : Type} [CommRing R]
  [HasWeakSheafify J (ModuleCat.{0} R)]

/-- `constantSheaf` commutes with the scalar action of `R`. -/
theorem constantSheaf_map_smul (M : ModuleCat.{0} R) (c : R) :
    (constantSheaf J (ModuleCat.{0} R)).map (c • 𝟙 M) =
      ObjectProperty.homMk (c • 𝟙 ((constantSheaf J (ModuleCat.{0} R)).obj M).obj) := by
  have hc : (Functor.const Cᵒᵖ).map (c • 𝟙 M) =
      c • 𝟙 ((Functor.const Cᵒᵖ).obj M) := by
    ext
    rfl
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext J _ _ ((constantSheaf J (ModuleCat.{0} R)).obj M).property
  change toSheafify J _ ≫ sheafifyMap J ((Functor.const Cᵒᵖ).map (c • 𝟙 M)) = _
  rw [← toSheafify_naturality, hc, Linear.smul_comp, Category.id_comp, ObjectProperty.homMk_hom]
  change _ = toSheafify J _ ≫ (c • 𝟙 (sheafify J ((Functor.const Cᵒᵖ).obj M)))
  rw [Linear.comp_smul, Category.comp_id]

/-- `constantSheaf` preserves zero morphisms. -/
theorem preservesZeroMorphisms_constantSheaf :
    (constantSheaf J (ModuleCat.{0} R)).PreservesZeroMorphisms where
  map_zero M N := by
    have h : (Functor.const Cᵒᵖ).map (0 : M ⟶ N) = 0 := by
      ext
      rfl
    change (presheafToSheaf J _).map ((Functor.const Cᵒᵖ).map (0 : M ⟶ N)) = 0
    rw [h, Functor.map_zero]

/-- `constantSheaf` preserves colimits. -/
theorem preservesColimitsOfSize_constantSheaf :
    PreservesColimitsOfSize.{0, 0} (constantSheaf J (ModuleCat.{0} R)) :=
  inferInstanceAs (PreservesColimitsOfSize (Functor.const Cᵒᵖ ⋙ presheafToSheaf J _))

variable (π : R)

/-- The reduction `R/π^{n+2} → R/π^{n+1}`. -/
def quotMap (n : ℕ) : ModuleCat.of R (R ⧸ Ideal.span {π ^ (n + 2)}) ⟶
    ModuleCat.of R (R ⧸ Ideal.span {π ^ (n + 1)}) :=
  ModuleCat.ofHom (Submodule.factor (Ideal.span_singleton_le_span_singleton.2
    (pow_dvd_pow π (Nat.le_succ _))))

omit [HasWeakSheafify J (ModuleCat.{0} R)] in
/-- `π^{n+1}` then the reduction is zero. -/
theorem smul_quotMap (n : ℕ) : (π ^ (n + 1) • 𝟙 _) ≫ quotMap π n = 0 := by
  ext
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply, quotMap,
    ModuleCat.hom_ofHom]
  rw [← map_smul, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, mul_one]
  exact Ideal.mem_span_singleton_self _

omit [HasWeakSheafify J (ModuleCat.{0} R)] in
/-- Multiplication by `π^{n+1}`, then the reduction, is exact. -/
theorem exact_quotMap (n : ℕ) : (ShortComplex.mk _ _ (smul_quotMap π n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with | H r => ?_
  change (quotMap π n).hom (Submodule.Quotient.mk r) = 0 at hx
  rw [quotMap, ModuleCat.hom_ofHom, ← Submodule.mkQ_apply, Submodule.factor_mk,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, rfl⟩ := hx
  refine ⟨(Submodule.Quotient.mk a : R ⧸ Ideal.span {π ^ (n + 2)}), ?_⟩
  change π ^ (n + 1) • (Submodule.Quotient.mk a : R ⧸ Ideal.span {π ^ (n + 2)}) = _
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm]

omit [HasWeakSheafify J (ModuleCat.{0} R)] in
/-- The reduction is an epimorphism. -/
theorem epi_quotMap (n : ℕ) : Epi (quotMap π n) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  induction x using Submodule.Quotient.induction_on with | H r => ?_
  exact ⟨Submodule.Quotient.mk r, rfl⟩

omit [CommRing R] [HasWeakSheafify J (ModuleCat.{0} R)] in
/-- A cokernel cofork stays colimit when its first map is replaced by an equal one. -/
theorem nonempty_isColimit_cokernelCofork_of_eq {A : Type*} [Category A] [HasZeroMorphisms A]
    {P Q S : A} {f f' : P ⟶ Q} (e : f = f') {p : Q ⟶ S} (hw : f ≫ p = 0) (hw' : f' ≫ p = 0)
    (h : IsColimit (CokernelCofork.ofπ p hw)) :
    Nonempty (IsColimit (CokernelCofork.ofπ p hw')) := by
  subst e
  exact ⟨h⟩

/-- The constant `π`-adic sheaf `(R/π^{n+1})ₙ`. -/
def constant : AdicSheaf J R π where
  level n := (constantSheaf J (ModuleCat.{0} R)).obj
    (ModuleCat.of R (R ⧸ Ideal.span {π ^ (n + 1)}))
  transition n := (constantSheaf J (ModuleCat.{0} R)).map (quotMap π n)
  w n := by
    have := preservesZeroMorphisms_constantSheaf J (R := R)
    rw [← constantSheaf_map_smul, ← Functor.map_comp, smul_quotMap, Functor.map_zero]
  isCokernel n := by
    have := epi_quotMap π n
    have := preservesZeroMorphisms_constantSheaf J (R := R)
    have := preservesColimitsOfSize_constantSheaf J (R := R)
    exact (nonempty_isColimit_cokernelCofork_of_eq (constantSheaf_map_smul J _ _)
      ((CokernelCofork.ofπ _ (smul_quotMap π n)).map_condition _) _
      (CokernelCofork.mapIsColimit _ (exact_quotMap π n).gIsCokernel _)).some

/-- The constant adic sheaf is lisse. -/
theorem isLisse_constant : (constant J π).IsLisse := fun _ U =>
  ⟨⊤, J.top_mem U, fun _ _ _ => ⟨_, inferInstance, ⟨Iso.refl _⟩⟩⟩

end Constant

section LocalSystem

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- (Characterisation) `ℓ` kills the level `F₀ = F ⊗ 𝒪_E/ℓ` of an ℓ-adic local system.
Catalogue: rt-def-adic-local-system. -/
theorem ell_smul_level_zero {X : Scheme.{0}} (L : LAdicLocalSystem ℓ X) :
    (ObjectProperty.homMk ((ℓ : L.E.adicIntegers) • 𝟙 (L.sheaf.level 0).obj) :
      L.sheaf.level 0 ⟶ L.sheaf.level 0) = 0 := by
  have : Epi (L.sheaf.transition 0) := epi_of_isColimit_cofork (L.sheaf.isCokernel 0)
  refine (cancel_epi (L.sheaf.transition 0)).1 ?_
  rw [comp_zero, ← L.sheaf.w 0, Sheaf.hom_ext_iff]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp, zero_add, pow_one]

/-- The constant sheaf `(𝒪/ℓ^{n+1})ₙ` with `E = Q_ℓ` is an ℓ-adic local system (the
trivial rank-one local system `Q_ℓ`), so there is one with coefficients `Q_ℓ`.
Catalogue: rt-def-adic-local-system. -/
theorem exists_constant (X : Scheme.{0}) : ∃ L : LAdicLocalSystem ℓ X, L.E = ⊥ :=
  ⟨⟨⊥, inferInstance, constant _ _, isLisse_constant _ _⟩, rfl⟩

/-- The trivial rank-one ℓ-adic local system `Q_ℓ` on `X`: coefficients `E = Q_ℓ`, the
constant sheaf `(𝒪/ℓ^{n+1})ₙ`. -/
def trivialLocalSystem (X : Scheme.{0}) : LAdicLocalSystem ℓ X :=
  ⟨⊥, inferInstance, constant _ _, isLisse_constant _ _⟩

end LocalSystem

/-- (Model) The trivial rank-one `2`-adic local system `Q_2` on the affine line `A¹` over `F_5`
(`ℓ = 2 ∤ 5`): coefficients `E = Q_2`, the constant sheaf `(ℤ_2/2^{n+1})ₙ` on `A¹_et`.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.2, unnumbered, prose.
Catalogue: rt-def-adic-local-system. -/
def trivialLocalSystemAffineLine :
    LAdicLocalSystem 2 (Spec (.of (Polynomial (ZMod 5)))) :=
  trivialLocalSystem _

section LocalSystem

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- (Non-instance) `1/ℓ` is not in `𝒪_E`, so `𝒪_E`-adic sheaves are not `E`-sheaves.
Catalogue: rt-def-adic-local-system. -/
theorem inv_ell_not_mem_adicIntegers (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) :
    (ℓ : E)⁻¹ ∉ E.adicIntegers := by
  intro h
  have h1 : (ℓ : PadicAlgCl ℓ)⁻¹ ∈ Valued.integer (PadicAlgCl ℓ) := by
    simpa only [Subring.mem_comap, AlgHom.toRingHom_eq_coe, map_inv₀, map_natCast] using h
  have h' := (Valuation.mem_integer_iff _ _).1 h1
  rw [map_inv₀, PadicAlgCl.valuation_p, one_div, inv_inv] at h'
  exact absurd h' (not_le.2 (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt))

end LocalSystem

section Frobenius

variable {X : Scheme.{u}} {k : Type u} [Field k] [Fintype k] (y : Spec (.of k) ⟶ X)

/-- (Characterisation) `f_y` is the geometric Frobenius on fibres: precomposing its action on a
point of the fibre of a finite étale cover with `Spec(x ↦ x^q)` gives the point back.
Catalogue: rt-def-frobenius-element. -/
theorem frobeniusElement_hom_app_left (Y : X.FiniteEtale)
    (c : (FiniteEtale.fiberFunctor ⟨AlgebraicClosure k,
      Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ y⟩).obj Y) :
    Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgEquivOfAlgebraic k
      (AlgebraicClosure k) : AlgebraicClosure k →+* AlgebraicClosure k)) ≫
      ((frobeniusElement y).hom.app Y c).left = c.left := by
  have h : CommRingCat.ofHom (((FiniteField.frobeniusAlgEquivOfAlgebraic k
      (AlgebraicClosure k))⁻¹ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k) ≫ CommRingCat.ofHom
      (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k) = 𝟙 _ := by
    ext x
    exact (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)).apply_symm_apply x
  change _ ≫ Spec.map (CommRingCat.ofHom (((FiniteField.frobeniusAlgEquivOfAlgebraic k
      (AlgebraicClosure k))⁻¹ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k)) ≫ c.left = c.left
  rw [← Category.assoc, ← Spec.map_comp, h, Spec.map_id]
  exact Category.id_comp _

/-- (Characterisation) Naturality: `π₁(f) : π₁(X, ȳ) → π₁(S, f(ȳ))` sends `f_y` to `f_{y ≫ f}`.
Catalogue: rt-def-frobenius-element. -/
theorem map_frobeniusElement {S : Scheme.{u}} (f : X ⟶ S) :
    EtaleFundamentalGroup.map f _ (frobeniusElement y) = frobeniusElement (y ≫ f) := by
  apply Iso.ext
  ext Y c
  apply Over.OverMorphism.ext
  let A : Over X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ y)
  let c' : (Over.map f).obj A ⟶ (MorphismProperty.Over.forget _ ⊤ S).obj Y := c
  have hw : (Scheme.Spec.mapIso (FiniteField.frobeniusAlgEquivOfAlgebraic k
      (AlgebraicClosure k))⁻¹.toRingEquiv.toCommRingCatIso.op).hom ≫ A.hom = A.hom := by
    change Spec.map _ ≫ Spec.map _ ≫ y = _
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    exact ((FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))⁻¹ :
      AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k).commutes a
  change (((Over.mapPullbackAdj f).homEquiv A _).symm
    ((Over.isoMk (Scheme.Spec.mapIso (FiniteField.frobeniusAlgEquivOfAlgebraic k
        (AlgebraicClosure k))⁻¹.toRingEquiv.toCommRingCatIso.op) hw).hom ≫
      (Over.mapPullbackAdj f).homEquiv A _ c')).left = _
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rfl

end Frobenius

section ScalarExtension

variable {X : Scheme.{u}} {K L : Type u} [Field K] [Field L] [Algebra K L]
  (p : X ⟶ Spec (.of K)) (x : Spec (.of L) ⟶ X)
  (hx : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- (Characterisation) The point of `X_L` defined by `x` is `L`-rational: a section of
`X_L → Spec L`. Catalogue: rt-con-construction-x-q-n-degree-n-frobenius-elements-their-conjuga. -/
theorem scalarExtensionPoint_snd : scalarExtensionPoint p x hx ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- (Characterisation) The point of `X_L` defined by `x` lies over `x` in `X₀`.
Catalogue: rt-con-construction-x-q-n-degree-n-frobenius-elements-their-conjuga. -/
theorem scalarExtensionPoint_fst : scalarExtensionPoint p x hx ≫ pullback.fst _ _ = x :=
  pullback.lift_fst _ _ _

end ScalarExtension

section DefinedOver

open EtaleFundamentalGroup

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {K : Type u} [Field K] {p : X ⟶ Spec (.of K)}
  {s : Spec (.of K) ⟶ X} (hs : s ≫ p = 𝟙 _) (t : (Spec (.of K)).GeometricPoint)

/-- (Characterisation) The restriction to the geometric part of an ℓ-adic representation of
the arithmetic `π₁(X)` is defined over `K`. Catalogue: rt-def-adic-sheaf-defined-base-field-k. -/
theorem isDefinedOverBase_comp_subtype {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    (ρ : Representation (PadicAlgCl ℓ) (EtaleFundamentalGroup X (t.map s)) V)
    (hρ : ρ.IsLAdic) :
    Representation.IsDefinedOverBase hs t (ρ.comp (map p (t.map s)).ker.subtype) := by
  refine ⟨?_, fun σ => ?_⟩
  · obtain ⟨E, hE, d, b, h1, h2⟩ := hρ
    exact ⟨E, hE, d, b, fun g i j => h1 g i j, h2.comp continuous_subtype_val⟩
  · refine ⟨LinearEquiv.ofLinearMap (ρ (map s t σ)) (ρ (map s t σ)⁻¹) ?_ ?_, fun g => ?_⟩
    · rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id]
    · rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id]
    · change ρ ((MulAut.conjNormal (map s t σ) g : EtaleFundamentalGroup X (t.map s))) = _
      rw [MulAut.conjNormal_apply, map_mul, map_mul]
      rfl

/-- (Degenerate) The trivial representation on `Q̄_ℓ^d` is defined over `K`.
Catalogue: rt-def-adic-sheaf-defined-base-field-k. -/
theorem isDefinedOverBase_trivial (d : ℕ) :
    Representation.IsDefinedOverBase hs t
      (Representation.trivial (PadicAlgCl ℓ) (map p (t.map s)).ker (Fin d → PadicAlgCl ℓ)) := by
  refine ⟨⟨⊥, inferInstance, d, Pi.basisFun _ _, fun g i j => ?_, ?_⟩,
    fun σ => ⟨LinearEquiv.refl _ _, fun g => rfl⟩⟩
  · rw [show Representation.trivial (PadicAlgCl ℓ) (map p (t.map s)).ker
      (Fin d → PadicAlgCl ℓ) g = LinearMap.id from rfl, LinearMap.toMatrix_id, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · refine (continuous_const (y := (1 : Matrix (Fin d) (Fin d) (PadicAlgCl ℓ)))).congr fun g => ?_
    rw [show Representation.trivial (PadicAlgCl ℓ) (map p (t.map s)).ker
      (Fin d → PadicAlgCl ℓ) g = LinearMap.id from rfl, LinearMap.toMatrix_id]

end DefinedOver

section Rigid

/-- (Degenerate) Every representation in `GL₀` is rigid.
Catalogue: rt-def-rigid-continuous-adic-representation-arithmetic-fundamental-. -/
theorem isRigid_fin_zero {Γ G K : Type*} [Group Γ] [Group G] [Field K] [TopologicalSpace K]
    (ρ : G →* GL (Fin 0) K) (ι : Γ →* G) : ρ.IsRigid ι :=
  ⟨Set.univ, Filter.univ_mem, fun _ _ => ⟨1, fun _ => Units.ext (Subsingleton.elim _ _)⟩⟩

/-- `e^t ∈ GL₁(ℝ)`. -/
def expGL (t : ℝ) : GL (Fin 1) ℝ :=
  ⟨Matrix.diagonal fun _ => Real.exp t, Matrix.diagonal fun _ => Real.exp (-t),
    by simp only [Matrix.diagonal_mul_diagonal, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Matrix.diagonal_one],
    by simp only [Matrix.diagonal_mul_diagonal, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Matrix.diagonal_one]⟩

/-- The character `m ↦ e^{mt}` of `ℤ`. -/
def expRep (t : ℝ) : Multiplicative ℤ →* GL (Fin 1) ℝ where
  toFun m := expGL (m.toAdd * t)
  map_one' := by
    ext i j
    fin_cases i; fin_cases j
    simp only [expGL, toAdd_one, Int.cast_zero, zero_mul, Real.exp_zero, Matrix.diagonal_one,
      neg_zero, Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq, Units.val_one]
  map_mul' m n := by
    ext i j
    fin_cases i; fin_cases j
    simp only [expGL, toAdd_mul, Int.cast_add, add_mul, Real.exp_add, neg_add_rev, Fin.zero_eta,
      Fin.isValue, Matrix.diagonal_apply_eq, Units.val_mul, Matrix.mul_diagonal]

/-- (Non-instance) The trivial character of `ℤ` in `GL₁(ℝ)` is not rigid: the characters
`m ↦ e^{mt}`, `t ≠ 0`, tend to it and are not conjugate to it.
Catalogue: rt-def-rigid-continuous-adic-representation-arithmetic-fundamental-. -/
theorem not_isRigid_one :
    ¬ (1 : Multiplicative ℤ →* GL (Fin 1) ℝ).IsRigid (MonoidHom.id _) := by
  rintro ⟨U, hU, h⟩
  have hc : Continuous fun t : ℝ => ⇑(expRep t) := by
    refine continuous_pi fun m => Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact Continuous.matrix_diagonal (continuous_pi fun _ =>
        Real.continuous_exp.comp (continuous_const.mul continuous_id))
    · exact Continuous.matrix_diagonal (continuous_pi fun _ =>
        Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have h0 : ⇑(expRep 0) = ⇑((1 : Multiplicative ℤ →* GL (Fin 1) ℝ).comp (MonoidHom.id _)) := by
    funext m
    ext i j
    fin_cases i; fin_cases j
    simp only [expRep, expGL, mul_zero, Real.exp_zero, Matrix.diagonal_one, neg_zero,
      MonoidHom.coe_mk, OneHom.coe_mk, Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq,
      MonoidHom.CompTriple.comp_eq, MonoidHom.one_apply, Units.val_one]
  have hU' : U ∈ nhds (⇑(expRep 0)) := by rw [h0]; exact hU
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, ⇑(expRep t) ∈ U :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds hU'
  obtain ⟨t, htU, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨A, hA⟩ := h (expRep t) htU
  have h1 := congrArg (fun B : GL (Fin 1) ℝ => (B : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
    (hA (Multiplicative.ofAdd 1))
  simp only [expRep, expGL, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Int.cast_one, one_mul,
    Fin.isValue, Matrix.diagonal_apply_eq, MonoidHom.id_apply, MonoidHom.one_apply, mul_one,
    mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, Real.exp_eq_one_iff] at h1
  exact ht h1

/-- (Instance) The trivial character of `ℤ/2` in `GL₁(ℝ)` is rigid: a character `r` with
`r(1) = x > 0` near it has `x² = r(1 + 1) = 1`, so `x = 1` and `r` is trivial.
Catalogue: rt-def-rigid-continuous-adic-representation-arithmetic-fundamental-. -/
theorem isRigid_one_zmod_two :
    (1 : Multiplicative (ZMod 2) →* GL (Fin 1) ℝ).IsRigid (MonoidHom.id _) := by
  refine ⟨{f | 0 < (f (Multiplicative.ofAdd 1) : Matrix (Fin 1) (Fin 1) ℝ) 0 0},
    IsOpen.mem_nhds ?_ ?_, fun r hr => ⟨1, fun g => ?_⟩⟩
  · refine isOpen_lt continuous_const (Continuous.matrix_elem ?_ 0 0)
    exact Units.continuous_val.comp (continuous_apply _)
  · change (0 : ℝ) < ((1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    simp only [Units.val_one, Matrix.one_apply_eq, zero_lt_one]
  have hsq : r (Multiplicative.ofAdd 1) * r (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul, ← map_one r]
    rfl
  have h1 := congrArg (fun B : GL (Fin 1) ℝ => (B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) hsq
  simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Units.val_one, Matrix.one_apply_eq] at h1
  have hx : (r (Multiplicative.ofAdd 1) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact h
    · have hr' : (0 : ℝ) < (r (Multiplicative.ofAdd 1) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := hr
      linarith
  have hr1 : r (Multiplicative.ofAdd 1) = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hx, Units.val_one, Matrix.one_apply_eq]
  rw [MonoidHom.one_apply, mul_one, inv_one, mul_one]
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  fin_cases a
  · exact map_one r
  · exact hr1

end Rigid

section Unramified

variable {F Fs H : Type*} [Field F] [Field Fs] [Algebra F Fs] [Monoid H]

/-- For a valuation subring containing everything, the residue map is injective. -/
theorem residue_injective_of_forall_mem {K : Type*} [Field K] (A : ValuationSubring K)
    (hA : ∀ x, x ∈ A) : Function.Injective (IsLocalRing.residue A) := by
  intro a b hab
  have h' := Ideal.Quotient.eq.1 hab
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h'
  by_contra hne
  have hne' : ((a - b : A) : K) ≠ 0 := fun h0 => hne (sub_eq_zero.1 (Subtype.ext h0))
  exact h' (isUnit_iff_exists_inv.2 ⟨⟨((a - b : A) : K)⁻¹, hA _⟩,
    Subtype.ext (mul_inv_cancel₀ hne')⟩)

/-- The inertia group of the trivial place `⊤` is trivial. -/
theorem coe_eq_one_of_mem_inertia_top
    {g : (⊤ : ValuationSubring Fs).decompositionSubgroup F}
    (hg : g ∈ (⊤ : ValuationSubring Fs).inertiaSubgroup F) : (g : Fs ≃ₐ[F] Fs) = 1 := by
  ext b
  have h1 := DFunLike.congr_fun (MonoidHom.mem_ker.1 hg)
    (IsLocalRing.residue (⊤ : ValuationSubring Fs) ⟨b, ValuationSubring.mem_top b⟩)
  have h2 : g • (⟨b, ValuationSubring.mem_top b⟩ : (⊤ : ValuationSubring Fs)) =
      ⟨b, ValuationSubring.mem_top b⟩ :=
    residue_injective_of_forall_mem _ ValuationSubring.mem_top h1
  exact congrArg Subtype.val h2

/-- (Degenerate) Every homomorphism is unramified at the trivial place `⊤` (the generic point),
whose inertia group is trivial. Catalogue: rt-def-frobenius-conjugacy-class. -/
theorem isUnramifiedAt_top (σ : (Fs ≃ₐ[F] Fs) →* H) : σ.IsUnramifiedAt ⊤ := by
  intro g hg
  rw [coe_eq_one_of_mem_inertia_top hg, map_one]

/-- (Characterisation) For `σ` unramified at `B`, `σ(Fr_x)` is the class of `σ(g)` for every
geometric Frobenius `g` at `B`. Catalogue: rt-def-frobenius-conjugacy-class. -/
theorem frobeniusClass_eq {σ : (Fs ≃ₐ[F] Fs) →* H} {B : ValuationSubring Fs}
    (hσ : σ.IsUnramifiedAt B) {g : Fs ≃ₐ[F] Fs} (hg : B.IsGeomFrobenius g) :
    σ.frobeniusClass B = ConjClasses.mk (σ g) := by
  have h : ∃ g, B.IsGeomFrobenius g := ⟨g, hg⟩
  rw [MonoidHom.frobeniusClass, dif_pos h]
  obtain ⟨hgD, hgR⟩ := hg
  obtain ⟨hgD', hgR'⟩ := h.choose_spec
  let d : B.decompositionSubgroup F := ⟨g, hgD⟩
  let d' : B.decompositionSubgroup F := ⟨h.choose, hgD'⟩
  have hmem : d'⁻¹ * d ∈ B.inertiaSubgroup F := by
    refine MonoidHom.mem_ker.2 (RingEquiv.ext fun x => ?_)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (d'⁻¹ * d) • IsLocalRing.residue B b = IsLocalRing.residue B b
    rw [mul_smul, ← IsLocalRing.ResidueField.residue_smul, ← IsLocalRing.ResidueField.residue_smul,
      hgR' (d • b), ← hgR (d • b), inv_smul_smul]
  have h1 := hσ _ hmem
  congr 1
  calc σ h.choose = σ h.choose * σ ((d'⁻¹ * d : B.decompositionSubgroup F) : Fs ≃ₐ[F] Fs) := by
        rw [h1, mul_one]
    _ = σ g := by
        rw [← map_mul]
        congr 1
        change h.choose * (h.choose⁻¹ * g) = g
        rw [mul_inv_cancel_left]

/-- For `F` finite and `Fs = F̄`, `(x ↦ x^q)⁻¹` is a geometric Frobenius at the trivial
place, so `σ(Fr) = σ((x ↦ x^q)⁻¹)`: the Frobenius class is geometric, with `q = |F|`.
Catalogue: rt-def-frobenius-conjugacy-class. -/
theorem frobeniusClass_top [Fintype F]
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* H) :
    σ.frobeniusClass ⊤ =
      ConjClasses.mk (σ (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F))⁻¹) := by
  refine frobeniusClass_eq (isUnramifiedAt_top σ) ?_
  have hq : Nat.card (IsLocalRing.ResidueField
      ((⊤ : ValuationSubring (AlgebraicClosure F)).comap (algebraMap F (AlgebraicClosure F)))) =
        Fintype.card F := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun x : F => IsLocalRing.residue _ ⟨x, ValuationSubring.mem_comap.2
        (ValuationSubring.mem_top _)⟩) ⟨fun a b hab => ?_, fun z => ?_⟩)).symm
    · exact congrArg Subtype.val (residue_injective_of_forall_mem _
        (fun _ => ValuationSubring.mem_comap.2 (ValuationSubring.mem_top _)) hab)
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨c.1, rfl⟩
  have hD : (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F))⁻¹ ∈
      (⊤ : ValuationSubring (AlgebraicClosure F)).decompositionSubgroup F := by
    refine MulAction.mem_stabilizer_iff.2 (SetLike.ext fun x => ?_)
    simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_top]
  refine ⟨hD, fun b => ?_⟩
  rw [hq, ← map_pow]
  congr 1

/-- (Degenerate) Every `G`-module is unramified at the trivial place `⊤`.
Catalogue: rt-def-unramified-galois-representation. -/
theorem isUnramified_top {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k (Fs ≃ₐ[F] Fs) V) : ρ.IsUnramified ⊤ := by
  intro g hg v
  rw [coe_eq_one_of_mem_inertia_top hg, map_one, Module.End.one_apply]

/-- (Agreement) A `G`-module is unramified iff the homomorphism `G → End(V)` is unramified.
Catalogue: rt-def-unramified-galois-representation. -/
theorem isUnramified_iff {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k (Fs ≃ₐ[F] Fs) V) (B : ValuationSubring Fs) :
    ρ.IsUnramified B ↔ MonoidHom.IsUnramifiedAt ρ B :=
  forall₂_congr fun _ _ => ⟨fun h => LinearMap.ext h, fun h v => by rw [h]; rfl⟩

end Unramified

section Angle

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- Under the Hasse bound `|a| ≤ 2√Q`, `#E(F_Q) = 1 - 2 cos θ √Q + Q`. Catalogue: rt-def-frobenius-angle. -/
theorem card_point_eq
    (hW : |(Nat.card F : ℝ) + 1 - Nat.card W.toAffine.Point| ≤ 2 * Real.sqrt (Nat.card F)) :
    (Nat.card W.toAffine.Point : ℝ) =
      1 - 2 * Real.cos W.frobeniusAngle * Real.sqrt (Nat.card F) + Nat.card F := by
  have hs : 0 < Real.sqrt (Nat.card F) := Real.sqrt_pos.2 (by exact_mod_cast Nat.card_pos)
  have h2 : 0 < 2 * Real.sqrt (Nat.card F) := by positivity
  rw [WeierstrassCurve.frobeniusAngle, Real.cos_arccos]
  · field_simp
    ring
  · rw [le_div_iff₀ h2]
    linarith [(abs_le.1 hW).1]
  · rw [div_le_one h2]
    linarith [(abs_le.1 hW).2]

/-- (Degenerate) Trace `a = 0` (`#E(F_Q) = Q + 1`) gives the angle `π/2`.
Catalogue: rt-def-frobenius-angle. -/
theorem frobeniusAngle_eq_pi_div_two (h : Nat.card W.toAffine.Point = Nat.card F + 1) :
    W.frobeniusAngle = Real.pi / 2 := by
  rw [WeierstrassCurve.frobeniusAngle, h]
  push_cast
  simp only [sub_self, zero_div, Real.arccos_zero]

end Angle

end AdicLocalSystemSanity
