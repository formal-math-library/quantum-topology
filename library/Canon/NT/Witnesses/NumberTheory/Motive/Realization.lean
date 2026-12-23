import Canon.NumberTheory.Motive.Realization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Smooth.StandardSmooth

open CategoryTheory Limits MvPolynomial HomogeneousLocalization

noncomputable section

universe u

namespace NT.Witnesses.NumberTheory.Motive.Realization

attribute [local instance] MvPolynomial.gradedAlgebra

section Algebra

variable (k : Type u) [Field k] (σ : Type u) [DecidableEq σ]

/-- The grading of `k[Xₗ : l ∈ σ]` by total degree. -/
abbrev grading : ℕ → Submodule k (MvPolynomial σ k) := homogeneousSubmodule σ k

variable {k σ}

omit [DecidableEq σ] in
theorem X_mem_grading (l : σ) : (X l : MvPolynomial σ k) ∈ grading k σ 1 :=
  isHomogeneous_X k l

omit [DecidableEq σ] in
theorem X_mem_grading' (l : σ) : (X l : MvPolynomial σ k) ∈ grading k σ (1 • 1) :=
  isHomogeneous_X k l

variable (k) (i : σ)

/-- Dehomogenisation at `Xᵢ`: `Xᵢ ↦ 1`, `Xₗ ↦ Xₗ` for `l ≠ i`. -/
def dehom : MvPolynomial σ k →ₐ[k] MvPolynomial {l // l ≠ i} k :=
  aeval fun l => if h : l = i then 1 else X ⟨l, h⟩

theorem dehom_X_self : dehom k i (X i : MvPolynomial σ k) = 1 := by simp [dehom]

/-- `(k[X]_{Xᵢ})₀ → k[Xₗ : l ≠ i]`, `a / Xᵢⁿ ↦ a(Xᵢ = 1)`. -/
def chartInv : Away (grading k σ) (X i) →+* MvPolynomial {l // l ≠ i} k :=
  (Localization.awayLift (dehom k i).toRingHom (X i)
    (isUnit_iff_exists_inv.mpr ⟨1, by simp [dehom_X_self]⟩)).comp
    (algebraMap (Away (grading k σ) (X i)) (Localization.Away (X i : MvPolynomial σ k)))

/-- The structure map `k → (k[X]_{Xᵢ})₀`. -/
def baseMap : k →+* Away (grading k σ) (X i) :=
  (HomogeneousLocalization.fromZeroRingHom _ _).comp (algebraMap k (grading k σ 0))

/-- `Xₗ / Xᵢ ∈ (k[X]_{Xᵢ})₀`. -/
def ratio (l : σ) : Away (grading k σ) (X i) :=
  Away.mk _ (X_mem_grading i) 1 (X l) (X_mem_grading' l)

/-- `k[Xₗ : l ≠ i] → (k[X]_{Xᵢ})₀`, `Xₗ ↦ Xₗ / Xᵢ`. -/
def chart : MvPolynomial {l // l ≠ i} k →+* Away (grading k σ) (X i) :=
  eval₂Hom (baseMap k i) fun l => ratio k i l.1

/-- The image of `a ∈ k[X]` in `k[X]_{Xᵢ}`. -/
abbrev toLoc : MvPolynomial σ k →+* Localization.Away (X i : MvPolynomial σ k) :=
  algebraMap _ _

omit [DecidableEq σ] in
theorem val_baseMap (c : k) : (baseMap k i c).val = toLoc k i (C c) := by
  simp only [baseMap, RingHom.comp_apply, fromZeroRingHom]
  exact (Localization.mk_one_eq_algebraMap _).trans rfl

omit [DecidableEq σ] in
theorem val_ratio (l : σ) :
    (ratio k i l).val = Localization.mk (X l)
      (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial σ k)) := rfl

theorem chartInv_val (a : MvPolynomial σ k) (n : ℕ) :
    (Localization.awayLift (dehom k i).toRingHom (X i)
      (isUnit_iff_exists_inv.mpr ⟨1, by simp [dehom_X_self]⟩))
      (Localization.mk a (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : MvPolynomial σ k))) =
        dehom k i a := by
  rw [Localization.awayLift_mk _ _ _ 1 (by simp [dehom_X_self]), one_pow, mul_one]
  rfl

theorem chartInv_baseMap (c : k) : chartInv k i (baseMap k i c) = C c := by
  rw [chartInv, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_baseMap, toLoc,
    ← Localization.mk_one_eq_algebraMap]
  have := chartInv_val k i (C c) 0
  simp only [pow_zero] at this
  exact this.trans (by simp [dehom])

theorem chartInv_ratio (l : {l // l ≠ i}) : chartInv k i (ratio k i l.1) = X l := by
  rw [chartInv, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_ratio,
    chartInv_val]
  simp [dehom, l.2]

theorem chartInv_chart : (chartInv k i).comp (chart k i) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
  · rw [RingHom.comp_apply, chart, coe_eval₂Hom, eval₂_C, chartInv_baseMap, RingHom.id_apply]
  · rw [RingHom.comp_apply, chart, coe_eval₂Hom, eval₂_X, chartInv_ratio, RingHom.id_apply]

/-- `a ↦ (a(Xᵢ = 1) as an element of (k[X]_{Xᵢ})₀) ∈ k[X]_{Xᵢ}`. -/
abbrev rehom : MvPolynomial σ k →+* Localization.Away (X i : MvPolynomial σ k) :=
  (algebraMap (Away (grading k σ) (X i)) _).comp ((chart k i).comp (dehom k i).toRingHom)

theorem rehom_C (c : k) : rehom k i (C c) = toLoc k i (C c) := by
  simp [rehom, chart, val_baseMap]

theorem toLoc_X_mul_rehom_X (l : σ) : toLoc k i (X i) * rehom k i (X l) = toLoc k i (X l) := by
  by_cases h : l = i
  · subst h
    simp [rehom, dehom]
  · simp only [rehom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dehom,
      aeval_X, dif_neg h, chart, coe_eval₂Hom, eval₂_X, HomogeneousLocalization.algebraMap_apply,
      val_ratio]
    rw [toLoc, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩

variable [Fintype σ]

theorem toLoc_eq_pow_mul_rehom {n : ℕ} {a : MvPolynomial σ k} (ha : a ∈ grading k σ n) :
    toLoc k i a = toLoc k i (X i) ^ n * rehom k i a := by
  induction ha using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial d r hr =>
    have hn : n = ∑ l, d l := by
      rw [← hr, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, map_mul, rehom_C, map_prod,
      map_prod, hn, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_pow, map_pow, ← mul_pow, toLoc_X_mul_rehom_X]

theorem chart_chartInv : (chart k i).comp (chartInv k i) = RingHom.id _ := by
  ext z : 1
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (grading k σ) (X_mem_grading i) z
  apply val_injective
  have h1 : chartInv k i (Away.mk _ (X_mem_grading i) n a ha) = dehom k i a := by
    rw [chartInv, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    convert chartInv_val k i a n using 3
  rw [RingHom.comp_apply, h1, RingHom.id_apply, Away.val_mk]
  have ha' : a ∈ grading k σ n := by simpa using ha
  have := toLoc_eq_pow_mul_rehom k i ha'
  rw [Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq]
  rw [this, map_pow, mul_comm]
  rfl

/-- The standard chart `k[Xₗ : l ≠ i] ≃ (k[X]_{Xᵢ})₀`. -/
def chartEquiv : MvPolynomial {l // l ≠ i} k ≃+* Away (grading k σ) (X i) :=
  RingEquiv.ofRingHom (chart k i) (chartInv k i) (chart_chartInv k i) (chartInv_chart k i)

omit [Fintype σ] [DecidableEq σ] in
theorem chart_comp_C : (chart k i).comp C = baseMap k i := eval₂Hom_comp_C _ _

end Algebra

section Smooth

variable (k : Type u) [Field k] (ι : Type u) [Finite ι]

/-- `k[Xₗ : l ∈ ι]` presented by its variables and no relations. -/
def polyPresentation : Algebra.Presentation k (MvPolynomial ι k) ι PEmpty.{u + 1} where
  toGenerators := Algebra.Generators.mvPolynomial k ι
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    rw [Set.range_eq_empty, Ideal.span_empty, Algebra.Generators.ker_eq_ker_aeval_val]
    symm
    rw [← RingHom.injective_iff_ker_eq_bot]
    change Function.Injective (aeval X : MvPolynomial ι k →ₐ[k] MvPolynomial ι k)
    rw [aeval_X_left]
    exact Function.injective_id

/-- The submersive presentation of `k[Xₗ : l ∈ ι]` with no relations. -/
def polySubmersive : Algebra.SubmersivePresentation k (MvPolynomial ι k) ι PEmpty.{u + 1} where
  toPresentation := polyPresentation k ι
  map := PEmpty.elim
  map_inj a := a.elim
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one

instance isStandardSmooth_poly :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) k (MvPolynomial ι k) :=
  (polySubmersive k ι).isStandardSmoothOfRelativeDimension (by
    simp [Algebra.Presentation.dimension])

variable {σ : Type u} [Fintype σ] [DecidableEq σ] (i : σ)

theorem isStandardSmooth_baseMap :
    (baseMap k i).IsStandardSmoothOfRelativeDimension (Nat.card {l // l ≠ i}) := by
  rw [← chart_comp_C, ← RingHom.algebraMap_toAlgebra (C : k →+* MvPolynomial {l // l ≠ i} k)]
  have h0 := RingHom.IsStandardSmoothOfRelativeDimension.equiv (chartEquiv k i)
  have h1 : (algebraMap k (MvPolynomial {l // l ≠ i} k)).IsStandardSmoothOfRelativeDimension
      (Nat.card {l // l ≠ i}) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 inferInstance
  have := h0.comp h1
  rw [zero_add] at this
  exact this

end Smooth

end NT.Witnesses.NumberTheory.Motive.Realization

namespace NT.Witnesses.NumberTheory.Motive.Realization

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry

section Scheme

variable (k : Type u) [Field k] (σ : Type u) [Fintype σ] [DecidableEq σ]

instance : IsScalarTower k (grading k σ 0) (MvPolynomial σ k) :=
  ⟨fun a b c => smul_mul_assoc a (b : MvPolynomial σ k) c⟩

instance : Algebra.FiniteType (grading k σ 0) (MvPolynomial σ k) :=
  Algebra.FiniteType.of_restrictScalars_finiteType k _ _

omit [Fintype σ] [DecidableEq σ] in
theorem bijective_algebraMap_zero : Function.Bijective (algebraMap k (grading k σ 0)) := by
  refine ⟨fun a b h => C_injective σ k (congrArg Subtype.val h), fun x => ?_⟩
  have hx := x.2
  simp only [grading, homogeneousSubmodule_zero, Submodule.mem_one] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, Subtype.ext hc⟩

/-- `ℙ(σ)_k = Proj k[Xₗ : l ∈ σ] → Spec k`. -/
def structureMap : Proj (grading k σ) ⟶ Spec (.of k) :=
  Proj.toSpecZero (grading k σ) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (grading k σ 0)))

instance : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (grading k σ 0)))) := by
  have : IsIso (CommRingCat.ofHom (algebraMap k (grading k σ 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_algebraMap_zero k σ)
  infer_instance

instance : IsProper (structureMap k σ) := by
  rw [structureMap]
  infer_instance

omit [Fintype σ] [DecidableEq σ] in
theorem irrelevant_le_span_X :
    (HomogeneousIdeal.irrelevant (grading k σ)).toIdeal ≤ Ideal.span (Set.range X) := by
  intro a ha
  replace ha : a ∈ HomogeneousIdeal.irrelevant (grading k σ) := ha
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at ha
  have h0 : coeff 0 a = 0 := by
    have : (decomposition.decompose' a 0 : MvPolynomial σ k) = 0 := ha
    rw [decomposition.decompose'_apply, homogeneousComponent_zero, C_eq_zero] at this
    exact this
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.1 hm) h0
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hm0
  exact ⟨l, Set.mem_univ l, hl⟩

/-- The standard affine cover `{D₊(Xᵢ)}` of `ℙ(σ)_k`. -/
def stdCover : (Proj (grading k σ)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (grading k σ) X (m := fun _ => 1) (X_mem_grading)
    (fun _ => Nat.one_pos) (irrelevant_le_span_X k σ)

omit [Fintype σ] [DecidableEq σ] in
theorem awayι_structureMap (i : σ) :
    Proj.awayι (grading k σ) (X i) (X_mem_grading i) Nat.one_pos ≫ structureMap k σ =
      Spec.map (CommRingCat.ofHom (baseMap k i)) := by
  rw [structureMap, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

instance smooth_structureMap :
    SmoothOfRelativeDimension (Fintype.card σ - 1) (structureMap k σ) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension (Fintype.card σ - 1)) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension _))
  refine IsZariskiLocalAtSource.of_openCover (stdCover k σ).openCover fun (i : σ) => ?_
  have h : (stdCover k σ).openCover.f i ≫ structureMap k σ =
      Spec.map (CommRingCat.ofHom (baseMap k i)) := awayι_structureMap k σ i
  rw [h]
  have := isStandardSmooth_baseMap k i
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_unique] at this
  exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _)).2
    (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ this)

end Scheme

section Hurwitz

variable (k : Type) [Field k]

/-- The projective line `ℙ¹_k = Proj k[X₀, X₁]` as a `k`-scheme. -/
abbrev projectiveLine : Over (Spec (.of k)) := Over.mk (structureMap k (Fin 2))

instance : IsProper (projectiveLine k).hom := inferInstanceAs (IsProper (structureMap k (Fin 2)))

instance : SmoothOfRelativeDimension 1 (projectiveLine k).hom :=
  inferInstanceAs (SmoothOfRelativeDimension (Fintype.card (Fin 2) - 1) (structureMap k (Fin 2)))

instance : Nontrivial (Away (grading k (Fin 2)) (X 0)) :=
  (chartEquiv k (0 : Fin 2)).toEquiv.symm.nontrivial

instance : Nonempty (projectiveLine k).left :=
  ⟨(stdCover k (Fin 2)).openCover.f (0 : Fin 2)
    (Nonempty.some (inferInstance : Nonempty (PrimeSpectrum (Away (grading k (Fin 2)) (X 0)))))⟩

/-- The base `S = Spec k`. -/
abbrev pointBase : Over (Spec (.of k)) := Over.mk (𝟙 _)

instance : IsIso (pointBase k).hom := inferInstanceAs (IsIso (𝟙 _))

instance : Subsingleton (pointBase k).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))

/-- `π : ℙ¹ → ℙ¹ × Spec k`, the canonical isomorphism. -/
def piP1 : (projectiveLine k).left ⟶ pullback (projectiveLine k).hom (pointBase k).hom :=
  pullback.lift (𝟙 _) (projectiveLine k).hom (by simp [pointBase])

instance : IsIso (piP1 k) := by
  have : IsIso (piP1 k ≫ pullback.fst (projectiveLine k).hom (pointBase k).hom) := by
    rw [piP1, pullback.lift_fst]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (pullback.fst _ _)

theorem piP1_snd : piP1 k ≫ pullback.snd _ _ = (projectiveLine k).hom := pullback.lift_snd _ _ _

instance {Y Z : Scheme.{0}} (f : Unit → (Y ⟶ Z)) [∀ w, IsIso (f w)] : IsIso (Sigma.desc f) := by
  have : Sigma.desc f = (coproductUniqueIso fun _ : Unit => Y).hom ≫ f () := by
    ext
    simp
  rw [this]
  infer_instance

instance {Y Z W : Scheme.{0}} (g : Z ⟶ W) [IsIso g] (a b : Y ⟶ Z) [IsIso a] (w : a ≫ g = b ≫ g) :
    IsIso (pullback.lift a b w) := by
  have : IsIso (pullback.lift a b w ≫ pullback.fst g g) := by
    rw [pullback.lift_fst]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (pullback.fst _ _)

instance {Y : Scheme.{0}} {A B : Over Y} (e : A ≅ B) : IsIso e.hom.left :=
  ⟨⟨e.inv.left, by rw [← Over.comp_left, e.hom_inv_id, Over.id_left],
    by rw [← Over.comp_left, e.inv_hom_id, Over.id_left]⟩⟩

/-- The Hurwitz cover `𝟙 : ℙ¹_k → ℙ¹_k` over `S = Spec k`, for the trivial group. -/
def p1Cover : HurwitzCover (projectiveLine k) Unit (pointBase k) where
  cover := (projectiveLine k).left
  π := piP1 k
  act := 1
  proper := by rw [piP1_snd]; infer_instance
  smooth := by rw [piP1_snd]; infer_instance
  finite := inferInstance
  flat := inferInstance
  torsor := by
    refine ⟨⊤, by simp, fun y _ => ?_, inferInstance, ?_⟩
    · obtain ⟨x⟩ := (inferInstance : Nonempty (projectiveLine k).left)
      exact ⟨piP1 k x, trivial, Subsingleton.elim _ _⟩
    · exact inferInstance

/-- `t_D = ℙ¹` over `X = ℙ¹` (identity), with the trivial action. -/
abbrev tDP1 : Over (projectiveLine k).left := Over.mk (𝟙 _)

/-- `γ : ℙ¹ → t_D × Spec k`, the canonical isomorphism. -/
def gammaP1 : (projectiveLine k).left ⟶
    pullback ((tDP1 k).hom ≫ (projectiveLine k).hom) (pointBase k).hom :=
  pullback.lift (𝟙 _) (projectiveLine k).hom (by simp [pointBase])

/-- The point `(ℙ¹ → ℙ¹, γ)` of `B'` over `S = Spec k`, for the trivial group, `t_D = ℙ¹` and
`t_D^{rs} = ℙ¹`. -/
def p1WithMap : HurwitzCover.WithMap (tDP1 k) (1 : Unit →* Aut (tDP1 k)) ⊤ (pointBase k) where
  toHurwitzCover := p1Cover k
  γ := gammaP1 k
  over_S := by
    change gammaP1 k ≫ _ = piP1 k ≫ _
    rw [gammaP1, piP1, pullback.lift_snd, pullback.lift_snd]
  over_X := by
    change gammaP1 k ≫ _ = piP1 k ≫ _
    rw [gammaP1, piP1, pullback.lift_fst_assoc, pullback.lift_fst]
    simp
  equivariant _ := by
    change 𝟙 _ ≫ _ = _ ≫ _ ≫ 𝟙 _
    simp
  dense_rs _ := by
    convert dense_univ
    ext x
    simp

end Hurwitz

/-- A point of Ngô's Hurwitz-type functor `H` (Le lemme fondamental, §5.2): over `S = Spec ℚ`,
the proper smooth curve `X = ℙ¹_ℚ` with the trivial group `W = 1` and `X̃ = ℙ¹_ℚ`,
`π : X̃ ≅ X × S`, a `W`-torsor over all of `X × S`. -/
def p1CoverQ : HurwitzCover (projectiveLine ℚ) Unit (pointBase ℚ) := p1Cover ℚ

/-- A point of Ngô's `B'` (Le lemme fondamental, §5.2): the Hurwitz cover `p1CoverQ` of `ℙ¹_ℚ`
over `S = Spec ℚ` with `t_D = ℙ¹_ℚ`, `t_D^{rs} = t_D` and `γ : X̃ ≅ t_D × S`. -/
def p1WithMapQ :
    HurwitzCover.WithMap (tDP1 ℚ) (1 : Unit →* Aut (tDP1 ℚ)) ⊤ (pointBase ℚ) :=
  p1WithMap ℚ

section Split

variable (W : Type u) [Group W] (Z : Scheme.{u})

/-- The split `W`-cover `∐_{w ∈ W} Z` of a scheme `Z`. -/
abbrev splitCover : Scheme.{u} := ∐ fun _ : W => Z

/-- The fold map `∐_{w ∈ W} Z → Z`. -/
def fold : splitCover W Z ⟶ Z := Sigma.desc fun _ => 𝟙 Z

/-- `w ∈ W` acts on `∐_{v ∈ W} Z` by moving the summand `v` to the summand `w v`. -/
def shift (w : W) : splitCover W Z ⟶ splitCover W Z :=
  Sigma.desc fun v => Sigma.ι (fun _ : W => Z) (w * v)

omit [Group W] in
@[reassoc (attr := simp)]
theorem ι_fold (v : W) : Sigma.ι (fun _ : W => Z) v ≫ fold W Z = 𝟙 Z := Sigma.ι_desc _ _

@[reassoc (attr := simp)]
theorem ι_shift (w v : W) :
    Sigma.ι (fun _ : W => Z) v ≫ shift W Z w = Sigma.ι (fun _ : W => Z) (w * v) :=
  Sigma.ι_desc _ _

theorem shift_mul (w w' : W) : shift W Z (w * w') = shift W Z w' ≫ shift W Z w := by
  refine Sigma.hom_ext _ _ fun v => ?_
  simp [mul_assoc]

theorem shift_one : shift W Z 1 = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun v => ?_
  simp

@[reassoc (attr := simp)]
theorem shift_fold (w : W) : shift W Z w ≫ fold W Z = fold W Z := by
  refine Sigma.hom_ext _ _ fun v => ?_
  simp

/-- `shift w` as an automorphism, with inverse `shift w⁻¹`. -/
def shiftIso (w : W) : splitCover W Z ≅ splitCover W Z where
  hom := shift W Z w
  inv := shift W Z w⁻¹
  hom_inv_id := by rw [← shift_mul, inv_mul_cancel, shift_one]
  inv_hom_id := by rw [← shift_mul, mul_inv_cancel, shift_one]

/-- The action of `W` on the split cover by automorphisms over `Z`. -/
def splitAct : W →* Aut (Over.mk (fold W Z)) where
  toFun w := Over.isoMk (shiftIso W Z w) (shift_fold W Z w)
  map_one' := by
    ext : 2
    exact shift_one W Z
  map_mul' w w' := by
    ext : 2
    exact shift_mul W Z w w'

/-- The diagonal `Z → Z ×_Z Z` of the identity. -/
def diagId : Z ⟶ pullback (𝟙 Z) (𝟙 Z) := pullback.lift (𝟙 Z) (𝟙 Z) rfl

@[reassoc (attr := simp)]
theorem diagId_fst : diagId Z ≫ pullback.fst (𝟙 Z) (𝟙 Z) = 𝟙 Z := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem diagId_snd : diagId Z ≫ pullback.snd (𝟙 Z) (𝟙 Z) = 𝟙 Z := pullback.lift_snd _ _ _

theorem fst_diagId : pullback.fst (𝟙 Z) (𝟙 Z) ≫ diagId Z = 𝟙 _ := by
  apply pullback.hom_ext
  · simp
  · simpa using pullback.condition (f := 𝟙 Z) (g := 𝟙 Z)

/-- `∐_w ∐_v Z ≅ ∐_{(u, v)} Z ×_Z Z`, the summand `(w, v)` going to `(w v, v)`. -/
def reindex : (∐ fun _ : W => splitCover W Z) ≅ ∐ fun _ : W × W => pullback (𝟙 Z) (𝟙 Z) where
  hom := Sigma.desc fun w => Sigma.desc fun v =>
    diagId Z ≫ Sigma.ι (fun _ : W × W => pullback (𝟙 Z) (𝟙 Z)) (w * v, v)
  inv := Sigma.desc fun p => pullback.fst _ _ ≫ Sigma.ι (fun _ : W => Z) p.2 ≫
    Sigma.ι (fun _ : W => splitCover W Z) (p.1 * p.2⁻¹)
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun w => Sigma.hom_ext _ _ fun v => ?_
    simp
  inv_hom_id := by
    refine Sigma.hom_ext _ _ fun ⟨a, b⟩ => ?_
    simp [reassoc_of% fst_diagId]

/-- The split cover is a `W`-torsor: `∐_W X̃ → X̃ ×_Z X̃`, `(w, x) ↦ (w x, x)`, is an
isomorphism. -/
theorem isIso_torsor [Finite W] (a : W → (splitCover W Z ⟶ splitCover W Z))
    (ha : ∀ w, a w = shift W Z w) (h : ∀ w, a w ≫ fold W Z = 𝟙 _ ≫ fold W Z) :
    IsIso (Sigma.desc fun w => pullback.lift (a w) (𝟙 (splitCover W Z)) (h w)) := by
  obtain rfl : a = shift W Z := funext ha
  have hΦ := FinitaryPreExtensive.isIso_sigmaDesc_map (fun _ : W => 𝟙 Z) (fun _ : W => 𝟙 Z)
  have : (Sigma.desc fun w => pullback.lift (shift W Z w) (𝟙 (splitCover W Z)) (h w)) =
      (reindex W Z).hom ≫ Sigma.desc fun (p : W × W) ↦
        pullback.map (𝟙 Z) (𝟙 Z) (fold W Z) (fold W Z) (Sigma.ι (fun _ : W => Z) p.1)
          (Sigma.ι (fun _ : W => Z) p.2) (𝟙 Z) (by simp) (by simp) := by
    refine Sigma.hom_ext _ _ fun w => Sigma.hom_ext _ _ fun v => ?_
    simp only [reindex, Category.assoc, Sigma.ι_desc_assoc, Sigma.ι_desc]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst]
      simp
    · rw [Category.assoc, Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd]
      simp
  rw [this]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ _ hΦ

end Split

section SplitHurwitz

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev W2 : Type := Multiplicative (ZMod 2)

theorem W2_cases (w : W2) : w = 1 ∨ w = Multiplicative.ofAdd 1 := by
  revert w
  decide

theorem ofAdd_one_ne_one : (Multiplicative.ofAdd (1 : ZMod 2) : W2) ≠ 1 := by decide

variable (Z : Scheme.{0})

/-- `∐_{ℤ/2} Z ≅ Z ⨿ Z`. -/
def splitCoprodIso : splitCover W2 Z ≅ Z ⨿ Z where
  hom := Sigma.desc fun w => if w = 1 then coprod.inl else coprod.inr
  inv := coprod.desc (Sigma.ι (fun _ : W2 => Z) 1) (Sigma.ι (fun _ : W2 => Z) (.ofAdd 1))
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun w => ?_
    rcases W2_cases w with rfl | rfl
    · simp
      exact coprod.inl_desc _ _
    · simp
      exact coprod.inr_desc _ _
  inv_hom_id := by
    apply coprod.hom_ext
    · erw [coprod.inl_desc_assoc, Sigma.ι_desc, if_pos rfl, Category.comp_id]
    · erw [coprod.inr_desc_assoc, Sigma.ι_desc, if_neg ofAdd_one_ne_one, Category.comp_id]

theorem fold_eq : fold W2 Z = (splitCoprodIso Z).hom ≫ coprod.desc (𝟙 Z) (𝟙 Z) := by
  refine Sigma.hom_ext _ _ fun w => ?_
  rcases W2_cases w with rfl | rfl
  · simp only [splitCoprodIso, ι_fold, Sigma.ι_desc_assoc]
    exact (coprod.inl_desc _ _).symm
  · simp only [splitCoprodIso, ι_fold, Sigma.ι_desc_assoc, if_neg ofAdd_one_ne_one]
    exact (coprod.inr_desc _ _).symm

instance : IsFinite (fold W2 Z) := by
  rw [fold_eq]
  infer_instance

instance : Surjective (fold W2 Z) := by
  have : Surjective (Sigma.ι (fun _ : W2 => Z) 1 ≫ fold W2 Z) := by
    rw [ι_fold]
    infer_instance
  exact Surjective.of_comp (Sigma.ι (fun _ : W2 => Z) 1) (fold W2 Z)

theorem isIso_morphismRestrict {X Y : Scheme.{0}} (f : X ⟶ Y) (hf : IsIso f) (U : Y.Opens) :
    IsIso (f ∣_ U) :=
  inferInstance

/-- `X × S` for `X = ℙ¹_ℚ`, `S = Spec ℚ`. -/
abbrev p1Prod : Scheme.{0} := pullback (projectiveLine ℚ).hom (pointBase ℚ).hom

instance : SmoothOfRelativeDimension 1 (pullback.snd (projectiveLine ℚ).hom (pointBase ℚ).hom) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
    (IsPullback.of_hasPullback _ _) inferInstance

/-- A point of Ngô's Hurwitz-type functor `H` (Le lemme fondamental, §5.2) with a nontrivial
group: over `S = Spec ℚ`, the curve `X = ℙ¹_ℚ`, `W = ℤ/2`, and the split double cover
`X̃ = (X × S) ⊔ (X × S) → X × S` (the fold map), `W` exchanging the two sheets; `X̃ → S` is proper
and smooth of relative dimension one, `π` is finite flat, and `π` is the trivial `ℤ/2`-torsor
over all of `X × S`.
Catalogue: nt-con-auxiliary-hurwitz-type-moduli-functor-h-and-the-scheme-b-of. -/
def splitP1Cover : HurwitzCover (projectiveLine ℚ) W2 (pointBase ℚ) where
  cover := splitCover W2 p1Prod
  π := fold W2 p1Prod
  act := splitAct W2 p1Prod
  proper := inferInstance
  smooth := by
    have h : fold W2 p1Prod ≫ pullback.snd (projectiveLine ℚ).hom (pointBase ℚ).hom =
        Sigma.desc fun _ : W2 => pullback.snd (projectiveLine ℚ).hom (pointBase ℚ).hom := by
      refine Sigma.hom_ext _ _ fun w => ?_
      rw [ι_fold_assoc]
      exact (Sigma.ι_desc
        (fun _ : W2 => pullback.snd (projectiveLine ℚ).hom (pointBase ℚ).hom) w).symm
    rw [h]
    have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
      HasRingHomProperty.instIsZariskiLocalAtSource
        (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension _))
    exact IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance
  finite := inferInstance
  flat := inferInstanceAs (Flat (Sigma.desc fun _ : W2 => 𝟙 p1Prod))
  torsor := by
    refine ⟨⊤, by simp, fun y _ => ?_,
      IsZariskiLocalAtTarget.restrict (P := @Surjective) inferInstance ⊤, ?_⟩
    · obtain ⟨x⟩ := (inferInstance : Nonempty (projectiveLine ℚ).left)
      exact ⟨piP1 ℚ x, trivial, Subsingleton.elim _ _⟩
    · exact isIso_morphismRestrict _ (isIso_torsor W2 p1Prod
        (fun w => (splitAct W2 p1Prod w).hom.left) (fun _ => rfl)
        (fun w => (Over.w (splitAct W2 p1Prod w).hom).trans (Category.id_comp _).symm)) _

/-- `t_D = ℙ¹_ℚ ⊔ ℙ¹_ℚ` over `X = ℙ¹_ℚ` (the fold map), `ℤ/2` exchanging the two copies. -/
abbrev tDSplit : Over (projectiveLine ℚ).left := Over.mk (fold W2 (projectiveLine ℚ).left)

/-- `γ : X̃ → t_D × S`, the sheet `v` of `X̃ = ∐_v X × S` going to the copy `v` of `X` in
`t_D`. -/
def gammaSplit : splitCover W2 p1Prod ⟶
    pullback (tDSplit.hom ≫ (projectiveLine ℚ).hom) (pointBase ℚ).hom :=
  Sigma.desc fun v => pullback.lift
    (pullback.fst _ _ ≫ Sigma.ι (fun _ : W2 => (projectiveLine ℚ).left) v)
    (pullback.snd _ _) (by simp [pullback.condition])

@[reassoc (attr := simp)]
theorem ι_gammaSplit_fst (v : W2) :
    Sigma.ι (fun _ : W2 => p1Prod) v ≫ gammaSplit ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ Sigma.ι (fun _ : W2 => (projectiveLine ℚ).left) v := by
  rw [gammaSplit, Sigma.ι_desc_assoc]
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem ι_gammaSplit_snd (v : W2) :
    Sigma.ι (fun _ : W2 => p1Prod) v ≫ gammaSplit ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [gammaSplit, Sigma.ι_desc_assoc]
  exact pullback.lift_snd _ _ _

theorem gammaSplit_equivariant (w : W2) :
    shift W2 p1Prod w ≫ gammaSplit ≫ pullback.fst _ _ =
      gammaSplit ≫ pullback.fst _ _ ≫ shift W2 (projectiveLine ℚ).left w := by
  refine Sigma.hom_ext _ _ fun v => ?_
  rw [ι_shift_assoc, ι_gammaSplit_fst_assoc, ι_gammaSplit_fst, ι_shift]

/-- A point `(X̃, γ)` of Ngô's `B'` (Le lemme fondamental, §5.2) with a nontrivial group: over
`S = Spec ℚ`, the split double cover `splitP1Cover` of `X = ℙ¹_ℚ` with `W = ℤ/2`,
`t_D = ℙ¹_ℚ ⊔ ℙ¹_ℚ → X` (the fold map) with `ℤ/2` exchanging the copies, `t_D^{rs} = t_D`, and
`γ : X̃ → t_D × S` the `ℤ/2`-equivariant isomorphism over `X × S`.
Catalogue: nt-con-auxiliary-hurwitz-type-moduli-functor-h-and-the-scheme-b-of. -/
def splitP1WithMap :
    HurwitzCover.WithMap tDSplit (splitAct W2 (projectiveLine ℚ).left) ⊤ (pointBase ℚ) where
  toHurwitzCover := splitP1Cover
  γ := gammaSplit
  over_S := by
    change gammaSplit ≫ _ = fold W2 p1Prod ≫ _
    refine Sigma.hom_ext _ _ fun v => ?_
    rw [ι_gammaSplit_snd, ι_fold_assoc]
  over_X := by
    change gammaSplit ≫ _ = fold W2 p1Prod ≫ _
    refine Sigma.hom_ext _ _ fun v => ?_
    rw [ι_gammaSplit_fst_assoc, ι_fold_assoc]
    exact (congrArg (pullback.fst _ _ ≫ ·) (ι_fold W2 _ v)).trans (Category.comp_id _)
  equivariant w := gammaSplit_equivariant w
  dense_rs _ := by
    convert dense_univ
    ext x
    simp

end SplitHurwitz

end NT.Witnesses.NumberTheory.Motive.Realization
