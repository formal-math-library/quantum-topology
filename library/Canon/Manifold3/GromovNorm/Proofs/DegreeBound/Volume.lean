/-
The volume covered by a straight cycle with the right local classes.
-/
import Canon.Lemmas.TopManifold.ChainCoefficient
import Canon.Manifold3.GromovNorm.Proofs.LocalClass

/-!
# The volume covered by a straight cycle

Let `c` be a real chain of `X ≃ H³/Γ` whose simplices outside `U` are projections of straight
tetrahedra and which has at every point off `U` the class of an integral generator.  Then the
volume of the part of a fundamental set over the complement of `U` is at most `v₃` times the norm
of `c` relative to `U`: almost every point of the part is covered, counted with the absolute
values of the coefficients, at least once by the lifts of the simplices.

## Main results

* `Manifold3.GromovThurston.ofChain_compl_singleton_eq_sum`: the local class of a chain as a sum
  over its simplices.
* `Manifold3.GromovThurston.volume_le_v3_mul_relativeChainNorm`: the bound.
* `Manifold3.GromovThurston.volume_le_v3_mul_of_straight_cycle`: the bound for the classes of an
  orientation.
-/

noncomputable section

open CategoryTheory Set MeasureTheory AlgebraicTopology TopManifold Hyperbolic
open Hyperbolic.UpperHalfSpace Manifold3.Straighten
open scoped ENNReal

universe u

namespace Manifold3.GromovThurston

variable {X : Type u} [TopologicalSpace X]

/-- **The local class of a straight simplex.**  If the only points of the straight tetrahedron
over `p` are interior points of a non-degenerate tetrahedron, its real class at `p` is a multiple
`m` of the image of an integral generator, with `|m|` at most the number of these points. -/
theorem exists_real_ofSimplex_straightSimplex_eq (S : CompleteStructure X)
    (v : Fin 4 → UpperHalfSpace) {p : X}
    (hp : ∀ t, S.proj (straightSimplex v t) = p →
      (LinearIndependent ℝ fun i => toHyperboloid (v i)) ∧ ∀ i, t i ≠ 0)
    (κ : relativeHomology ℤ (univ : Set X) ({p}ᶜ : Set X) (subset_univ _) 3)
    (hκ : Function.Bijective fun r : ℤ => r • κ)
    (σ : C(stdSimplex ℝ (Fin 4), X)) (hσ : ∀ t, σ t = S.proj (straightSimplex v t)) :
    ∃ m : ℤ, m.natAbs ≤ (range (straightSimplex v) ∩ S.proj ⁻¹' {p}).ncard ∧
      relativeHomology.ofSimplex ℝ univ {p}ᶜ (subset_univ _) 3 σ =
        (m : ℝ) •
          relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {p}ᶜ (subset_univ _) 3 κ := by
  obtain ⟨q, rfl⟩ := S.proj_isQuotientCoveringMap.surjective p
  obtain rfl : σ = (projMap S).comp (straightSimplex v) := ContinuousMap.ext hσ
  obtain ⟨m, hm, hmκ⟩ := Straighten.exists_relativeClass_straightSimplex_eq_zsmul S v q
    (fun i t h => (hp _ h).2 i (stdFace_apply_self i t)) κ hκ
  refine ⟨m, hm, ?_⟩
  rw [← relativeHomology.changeCoeff_ofSimplex (Int.castRingHom ℝ) (subset_univ _)
    Int.cast_injective, ← SingularSubdivision.relativeClass_single, hmκ, map_zsmul,
    Int.cast_smul_eq_zsmul]

/-- The class of a chain at a point `p` outside `B` is the sum, over the simplices not inside
`B`, of the coefficient times the class of the simplex, when none of these has a face through
`p`. -/
theorem ofChain_compl_singleton_eq_sum {n : ℕ} {B : Set X} {p : X} (hp : p ∉ B)
    (c : (singularChainComplexB ℝ (univ : Set X)).X (n + 1))
    (F : Finset C(stdSimplex ℝ (Fin (n + 2)), X))
    (hF : ∀ σ, σ ∈ F ↔ chainCoefficient (n + 1) c σ ≠ 0 ∧ ¬range σ ⊆ B)
    (hface : ∀ σ ∈ F, ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))),
      σ (stdFace i x) ≠ p) :
    relativeHomology.ofChain ℝ univ {p}ᶜ (subset_univ _) (n + 1) c =
      ∑ σ ∈ F, chainCoefficient (n + 1) c σ •
        relativeHomology.ofSimplex ℝ univ {p}ᶜ (subset_univ _) (n + 1) σ := by
  classical
  let G := (finite_chainCoefficient_ne_zero (n + 1) c).toFinset
  have hG : ∀ σ, σ ∈ G ↔ chainCoefficient (n + 1) c σ ≠ 0 := fun σ =>
    Set.Finite.mem_toFinset _
  let C' : C(stdSimplex ℝ (Fin (n + 2)), X) → (singularChainComplexB ℝ (univ : Set X)).X (n + 1) :=
    fun σ => singularChainComplexB.ofSimplex ℝ (n + 1) (corestrict σ univ fun _ => mem_univ _)
  let rel : C(stdSimplex ℝ (Fin (n + 2)), X) →
      (relativeChainComplex ℝ univ ({p}ᶜ : Set X) (subset_univ _)).X (n + 1) := fun σ =>
    ((toRelativeChainComplex ℝ univ ({p}ᶜ : Set X) (subset_univ _)).f (n + 1)).hom (C' σ)
  have hz : ∀ σ : C(stdSimplex ℝ (Fin (n + 2)), X), range σ ⊆ B → rel σ = 0 := fun σ hσ => by
    simp only [rel, C']
    rw [← inclusionChainMap_ofSimplex ℝ univ {p}ᶜ (subset_univ _) (n + 1) σ
      (fun t h => hp (mem_singleton_iff.1 h ▸ hσ (mem_range_self t))),
      toRelativeChainComplex_inclusionChainMap_apply]
  have hc : ((toRelativeChainComplex ℝ univ ({p}ᶜ : Set X) (subset_univ _)).f (n + 1)).hom c =
      ∑ σ ∈ F, chainCoefficient (n + 1) c σ • rel σ := by
    conv_lhs => rw [← finsum_chainCoefficient_smul (n + 1) c,
      finsum_eq_sum_of_support_subset _ (s := G)
        fun σ hσ => (hG σ).2 fun h => hσ (by simp only [h, zero_smul])]
    rw [map_sum]
    simp only [map_smul]
    refine (Finset.sum_subset (fun σ hσ => (hG σ).2 ((hF σ).1 hσ).1) fun σ hσ hσF => ?_).symm
    show chainCoefficient (n + 1) c σ • rel σ = 0
    rw [hz σ (not_not.1 fun h => hσF ((hF σ).2 ⟨(hG σ).1 hσ, h⟩)), smul_zero]
  have hcyc : ∀ σ ∈ F,
      IsCycle ℝ (relativeChainComplex ℝ univ ({p}ᶜ : Set X) (subset_univ _)) (n + 1) (rel σ) :=
    fun σ hσ => isCycle_toRelativeChainComplex_ofSimplex ℝ _ _ _ n σ (fun _ => mem_univ _)
      fun i x => hface σ hσ i x
  rw [relativeHomology.ofChain, hc,
    cycleClass_sum ℝ (n + 1) F _ fun σ hσ => (hcyc σ hσ).smul ℝ (n + 1) _]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [cycleClass_smul ℝ (n + 1) _ _ (hcyc σ hσ),
    relativeHomology.ofSimplex_of_mem ℝ univ {p}ᶜ (subset_univ _) (n + 1) σ fun _ => mem_univ _]
  rfl

/-- The simplices of a chain that are not inside `B` contribute at most its relative norm. -/
theorem sum_abs_chainCoefficient_le {k : ℕ} {B : Set X}
    (c : (singularChainComplexB ℝ (univ : Set X)).X k) (F : Finset C(stdSimplex ℝ (Fin (k + 1)), X))
    (hF : ∀ σ ∈ F, ¬range σ ⊆ B) :
    ∑ σ ∈ F, |chainCoefficient k c σ| ≤ relativeChainNorm univ B k c := by
  classical
  have hterm : ∀ σ ∈ F, |chainCoefficient k c σ| =
      (fun s r => if ∀ t, ((TopCat.toSSetObjEquiv (TopCat.of ↥(univ : Set X))
          (Opposite.op (SimplexCategory.mk k)) s t : ↥(univ : Set X)) : X) ∈ B then (0 : ℝ)
        else |r|) (simplexToUniv k σ)
        (singularChainLinearEquivFinsupp ℝ (univ : Set X) k c (simplexToUniv k σ)) := fun σ hσ => by
    simp only [simplexToUniv, Equiv.apply_symm_apply, chainCoefficient]
    rw [if_neg]
    exact fun h => hF σ hσ (range_subset_iff.2 fun t => h t)
  rw [Finset.sum_congr rfl hterm, relativeChainNorm, Finsupp.sum]
  rw [← Finset.sum_image (f := fun s => (fun s r => if ∀ t,
      ((TopCat.toSSetObjEquiv (TopCat.of ↥(univ : Set X))
        (Opposite.op (SimplexCategory.mk k)) s t : ↥(univ : Set X)) : X) ∈ B then (0 : ℝ)
      else |r|) s (singularChainLinearEquivFinsupp ℝ (univ : Set X) k c s))
      fun a _ b _ h => (bijective_simplexToUniv k).1 h]
  refine le_of_eq_of_le (Finset.sum_filter_ne_zero _).symm
    (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finsupp.mem_support_iff.2 fun h =>
      (Finset.mem_filter.1 hs).2 (by simp only [h, abs_zero, ite_self])) fun s _ _ => ?_)
  simp only
  split_ifs <;> simp

variable (S : CompleteStructure X)

/-- Almost every point of hyperbolic space has an image that avoids a null set. -/
theorem ae_proj_notMem_image {Z : Set UpperHalfSpace} (hZ : volume Z = 0) :
    ∀ᵐ q, S.proj q ∉ S.proj '' Z := by
  have := countable_group S
  refine measure_mono_null (t := ⋃ g : S.Γ, g.1 '' Z) ?_ (measure_iUnion_null fun g => by
    rw [volume_image_isometryEquiv, hZ])
  rintro q hq
  obtain ⟨z, hz, hzq⟩ := not_not.1 hq
  obtain ⟨g, hg⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hzq.symm
  exact mem_iUnion.2 ⟨g, z, hz, hg⟩

/-- The points of a set over the point of `q` are counted by the group. -/
theorem ncard_fibre_inter_le_tsum {C : Set UpperHalfSpace} (hC : IsCompact C)
    (q : UpperHalfSpace) :
    ((C ∩ S.proj ⁻¹' {S.proj q}).ncard : ℝ≥0∞) ≤
      ∑' g : S.Γ, (g.1 ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) q := by
  classical
  have hfin := finite_fibre_inter S (S.proj q) hC
  have hex : ∀ z : ↥(C ∩ S.proj ⁻¹' {S.proj q}), ∃ g : S.Γ, g.1 q = z := fun z =>
    S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 z.2.2
  choose f hf using hex
  have hinj : Function.Injective f := fun z z' h => Subtype.ext (by rw [← hf z, ← hf z', h])
  have : Fintype ↥(C ∩ S.proj ⁻¹' {S.proj q}) := hfin.fintype
  calc ((C ∩ S.proj ⁻¹' {S.proj q}).ncard : ℝ≥0∞)
      = ∑ _z : ↥(C ∩ S.proj ⁻¹' {S.proj q}), (1 : ℝ≥0∞) := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        simp
    _ = ∑ g ∈ Finset.univ.image f, (g.1 ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) q := by
        rw [Finset.sum_image fun a _ b _ h => hinj h]
        refine Finset.sum_congr rfl fun z _ => (indicator_of_mem ?_ fun _ => (1 : ℝ≥0∞)).symm
        show (f z).1 q ∈ C
        rw [hf z]
        exact z.2.1
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- The translates of a compact set meet a set with disjoint translates in total in at most the
volume of the compact set. -/
theorem lintegral_tsum_indicator_le {C : Set UpperHalfSpace} (hC : IsCompact C)
    {B : Set UpperHalfSpace} (hBm : MeasurableSet B)
    (hBd : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B) :
    ∫⁻ q in B, ∑' g : S.Γ, (g.1 ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) q ≤ volume C := by
  have := countable_group S
  have hm : ∀ g : S.Γ, MeasurableSet (g.1 ⁻¹' C) := fun g =>
    (hC.isClosed.preimage g.1.continuous).measurableSet
  rw [lintegral_tsum fun g => (measurable_const.indicator (hm g)).aemeasurable]
  simp only [lintegral_indicator_const (hm _), one_mul, Measure.restrict_apply (hm _)]
  have himg : ∀ g : S.Γ, g.1 '' (g.1 ⁻¹' C ∩ B) = C ∩ g.1 '' B := fun g => by
    rw [image_preimage_inter]
  have hdisj : Pairwise (Function.onFun Disjoint fun g : S.Γ => C ∩ g.1 '' B) := by
    intro g h hgh
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    have h1 := hBd (h⁻¹ * g : S.Γ).1 (h⁻¹ * g).2 fun he =>
      hgh (inv_mul_eq_one.1 (Subtype.ext he)).symm
    rw [Set.disjoint_left] at h1 ⊢
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', hbb'⟩
    refine h1 ⟨b, hb, ?_⟩ hb'
    show h.1.symm (g.1 b) = b'
    rw [← hbb', IsometryEquiv.symm_apply_apply]
  calc ∑' g : S.Γ, volume (g.1 ⁻¹' C ∩ B)
      = ∑' g : S.Γ, volume (C ∩ g.1 '' B) :=
        tsum_congr fun g => by rw [← himg, volume_image_isometryEquiv]
    _ = volume (⋃ g : S.Γ, C ∩ g.1 '' B) := (measure_iUnion hdisj fun g =>
        hC.isClosed.measurableSet.inter (measurableSet_image_isometryEquiv g.1 hBm)).symm
    _ ≤ volume C := measure_mono (iUnion_subset fun g => inter_subset_left)

/-- **The degree bound.**  Let the simplices of the real chain `c` that are not inside `U` be
projections of straight tetrahedra, and let `c` have at every point off `U` the class of an
integral generator.  Then the part over the complement of `U` of a set with disjoint translates
has volume at most `v₃` times the norm of `c` relative to `U`. -/
theorem volume_le_v3_mul_relativeChainNorm {U : Set X}
    (c : (singularChainComplexB ℝ (univ : Set X)).X 3)
    (hstr : ∀ σ, chainCoefficient 3 c σ ≠ 0 → ¬range σ ⊆ U →
      ∃ v : Fin 4 → UpperHalfSpace, ∀ t, σ t = S.proj (straightSimplex v t))
    (hclass : ∀ p ∉ U, ∃ κ : relativeHomology ℤ (univ : Set X) ({p}ᶜ : Set X) (subset_univ _) 3,
      (Function.Bijective fun r : ℤ => r • κ) ∧
        relativeHomology.ofChain ℝ univ {p}ᶜ (subset_univ _) 3 c =
          relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {p}ᶜ (subset_univ _) 3 κ)
    {B : Set UpperHalfSpace} (hBm : MeasurableSet B)
    (hBd : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B) :
    volume (B ∩ S.proj ⁻¹' Uᶜ) ≤
      ENNReal.ofReal Hyperbolic.v3 * ENNReal.ofReal (relativeChainNorm univ U 3 c) := by
  classical
  let F := (finite_chainCoefficient_ne_zero 3 c).toFinset.filter
    fun σ : C(stdSimplex ℝ (Fin 4), X) => ¬range σ ⊆ U
  have hF : ∀ σ, σ ∈ F ↔ chainCoefficient 3 c σ ≠ 0 ∧ ¬range σ ⊆ U := fun σ => by simp [F]
  choose v hv using fun σ : ↥F => hstr σ ((hF σ).1 σ.2).1 ((hF σ).1 σ.2).2
  -- the points to avoid
  let Z : ↥F → Set UpperHalfSpace := fun σ =>
    if LinearIndependent ℝ fun i => toHyperboloid (v σ i) then
      ⋃ i : Fin 4, straightSimplex (v σ) '' {t | t i = 0}
    else range (straightSimplex (v σ))
  have hZ : ∀ σ, volume (Z σ) = 0 := fun σ => by
    by_cases h : LinearIndependent ℝ fun i => toHyperboloid (v σ i)
    · simp only [Z, if_pos h]
      exact measure_iUnion_null fun i => volume_straightSimplex_face_eq_zero _ i
    · simp only [Z, if_neg h]
      exact volume_range_straightSimplex_eq_zero h
  -- almost every point over the complement is covered once
  have hkey : ∀ᵐ q, S.proj q ∈ Uᶜ → (1 : ℝ≥0∞) ≤ ∑ σ : ↥F,
      ENNReal.ofReal |chainCoefficient 3 c σ| *
        ∑' g : S.Γ, (g.1 ⁻¹' range (straightSimplex (v σ))).indicator (fun _ => (1 : ℝ≥0∞)) q := by
    filter_upwards [ae_all_iff.2 fun σ => ae_proj_notMem_image S (hZ σ)] with q hq hqU
    obtain ⟨κ, hκ, hcκ⟩ := hclass _ hqU
    have hp : ∀ σ : ↥F, ∀ t, S.proj (straightSimplex (v σ) t) = S.proj q →
        (LinearIndependent ℝ fun i => toHyperboloid (v σ i)) ∧ ∀ i, t i ≠ 0 := by
      intro σ t ht
      by_cases h : LinearIndependent ℝ fun i => toHyperboloid (v σ i)
      · exact ⟨h, fun i hi => hq σ ⟨_, by
          simp only [Z, if_pos h]
          exact mem_iUnion.2 ⟨i, t, hi, rfl⟩, ht⟩⟩
      · exact absurd ⟨_, by simp only [Z, if_neg h]; exact mem_range_self t, ht⟩ (hq σ)
    choose m hm hmσ using fun σ : ↥F =>
      exists_real_ofSimplex_straightSimplex_eq S (v σ) (hp σ) κ hκ σ.1 (hv σ)
    have hsum := ofChain_compl_singleton_eq_sum hqU c F hF fun σ hσ i x h =>
      (hp ⟨σ, hσ⟩ (stdFace i x) ((hv ⟨σ, hσ⟩ _).symm.trans h)).2 i (stdFace_apply_self i x)
    rw [hcκ, ← Finset.sum_coe_sort] at hsum
    simp only [hmσ, smul_smul, ← Finset.sum_smul] at hsum
    have h1 : ∑ σ : ↥F, chainCoefficient 3 c σ * (m σ : ℝ) = 1 := by
      by_contra hne
      refine changeCoeff_generator_ne_zero S _ κ hκ.2
        ((smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne))
      rw [sub_smul, one_smul, ← hsum, sub_self]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal |∑ σ : ↥F, chainCoefficient 3 c σ * (m σ : ℝ)| := by
          rw [h1, abs_one, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (∑ σ : ↥F, |chainCoefficient 3 c σ| * ((m σ).natAbs : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
          exact Finset.sum_congr rfl fun σ _ => by rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      _ ≤ _ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => by positivity]
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_natCast]
          exact mul_le_mul_right ((Nat.cast_le.2 (hm σ)).trans (ncard_fibre_inter_le_tsum S
            (isCompact_range_straightSimplex _) q)) _
  -- integrate
  have hnorm : 0 ≤ ∑ σ ∈ F, |chainCoefficient 3 c σ| := Finset.sum_nonneg fun σ _ => abs_nonneg _
  calc volume (B ∩ S.proj ⁻¹' Uᶜ) = ∫⁻ _ in B ∩ S.proj ⁻¹' Uᶜ, (1 : ℝ≥0∞) :=
        (setLIntegral_one _).symm
    _ ≤ ∫⁻ q in B ∩ S.proj ⁻¹' Uᶜ, ∑ σ : ↥F, ENNReal.ofReal |chainCoefficient 3 c σ| *
          ∑' g : S.Γ,
            (g.1 ⁻¹' range (straightSimplex (v σ))).indicator (fun _ => (1 : ℝ≥0∞)) q := by
        refine setLIntegral_mono_ae ?_ (hkey.mono fun q hq hqB => hq hqB.2)
        have := countable_group S
        exact (Finset.measurable_sum _ fun σ _ => (Measurable.tsum fun g =>
          measurable_const.indicator (((isCompact_range_straightSimplex _).isClosed.preimage
            g.1.continuous).measurableSet)).const_mul _).aemeasurable
    _ ≤ ∫⁻ q in B, ∑ σ : ↥F, ENNReal.ofReal |chainCoefficient 3 c σ| *
          ∑' g : S.Γ, (g.1 ⁻¹' range (straightSimplex (v σ))).indicator (fun _ => (1 : ℝ≥0∞)) q :=
        lintegral_mono_set inter_subset_left
    _ = ∑ σ : ↥F, ∫⁻ q in B, ENNReal.ofReal |chainCoefficient 3 c σ| *
          ∑' g : S.Γ,
            (g.1 ⁻¹' range (straightSimplex (v σ))).indicator (fun _ => (1 : ℝ≥0∞)) q := by
        have := countable_group S
        exact lintegral_finsetSum _ fun σ _ => (Measurable.tsum fun g =>
          measurable_const.indicator (((isCompact_range_straightSimplex _).isClosed.preimage
            g.1.continuous).measurableSet)).const_mul _
    _ ≤ ∑ σ : ↥F, ENNReal.ofReal |chainCoefficient 3 c σ| * ENNReal.ofReal Hyperbolic.v3 := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right ((lintegral_tsum_indicator_le S
          (isCompact_range_straightSimplex _) hBm hBd).trans
            (volume_range_straightSimplex_le_v3 _)) _
    _ = ENNReal.ofReal Hyperbolic.v3 * ENNReal.ofReal (∑ σ ∈ F, |chainCoefficient 3 c σ|) := by
        rw [← Finset.sum_mul, mul_comm, ← ENNReal.ofReal_sum_of_nonneg fun σ _ => abs_nonneg _,
          Finset.sum_coe_sort F fun σ => |chainCoefficient 3 c σ|]
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (sum_abs_chainCoefficient_le c F fun σ hσ => ((hF σ).1 hσ).2)) _

include S in
/-- A local orientation of a complete hyperbolic manifold freely generates the local homology. -/
theorem bijective_zsmul_localOrientation {x : X} (o : LocalOrientation ℤ 3 X x) :
    Function.Bijective fun r : ℤ => r • o.val := by
  have hsurj : Function.Surjective fun r : ℤ => r • o.val := fun y => by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (o.span_eq_top ▸ Submodule.mem_top :
      y ∈ Submodule.span ℤ {o.val})
    exact ⟨r, (int_smul_eq_zsmul _ r _).symm.trans hr⟩
  refine ⟨fun a b hab => ?_, hsurj⟩
  have h := congrArg (relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) 3)
    (sub_eq_zero.2 hab)
  rw [map_sub, map_zsmul, map_zsmul, map_zero, ← Int.cast_smul_eq_zsmul ℝ a,
    ← Int.cast_smul_eq_zsmul ℝ b, ← sub_smul] at h
  exact Int.cast_inj.1 (sub_eq_zero.1
    ((smul_eq_zero.1 h).resolve_right (changeCoeff_generator_ne_zero S x o.val hsurj)))

/-- **Straight cycles bound the volume outside.**  A chain of projected straight tetrahedra that
has off `U` the local classes of an orientation bounds the volume over the complement of `U` by
`v₃` times its norm relative to `U`. -/
theorem volume_le_v3_mul_of_straight_cycle (μ : ROrientation ℤ 3 X) {U : Set X}
    (c : (singularChainComplexB ℝ (univ : Set X)).X 3)
    (hstr : ∀ τ ∈ (singularChainLinearEquivFinsupp ℝ (univ : Set X) 3 c).support,
      ∃ v : Fin 4 → UpperHalfSpace, ∀ t,
        ((TopCat.toSSetObjEquiv (TopCat.of (univ : Set X))
          (Opposite.op (SimplexCategory.mk 3)) τ t : (univ : Set X)) : X) =
            S.proj (straightSimplex v t))
    (hclass : ∀ x, x ∉ U → relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) 3 c =
      relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) 3
        (μ.toFun x).val)
    {B : Set UpperHalfSpace} (hBm : MeasurableSet B)
    (hBd : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B) :
    volume (B ∩ S.proj ⁻¹' Uᶜ) ≤
      ENNReal.ofReal (Hyperbolic.v3 * relativeChainNorm univ U 3 c) := by
  rw [ENNReal.ofReal_mul (show 0 ≤ Hyperbolic.v3 from ENNReal.toReal_nonneg)]
  refine volume_le_v3_mul_relativeChainNorm S c (fun σ hσ _ => ?_)
    (fun x hx => ⟨_, bijective_zsmul_localOrientation S (μ.toFun x), hclass x hx⟩) hBm hBd
  obtain ⟨v, hv⟩ := hstr (simplexToUniv 3 σ) (Finsupp.mem_support_iff.2 hσ)
  refine ⟨v, fun t => ?_⟩
  rw [← hv t, simplexToUniv, Equiv.apply_symm_apply]
  rfl

end Manifold3.GromovThurston

end
