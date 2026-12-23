/-
Simplices that generate local homology in pieces of normed spaces.
-/
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.SingularHomology.DetectionUnion
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.SimplexDetect

/-!
# Generators of local homology given by simplices

In an open piece of a normed space of dimension `d + 1` small affine simplices, and embedded
simplices with convex interior, give free generators of the local homology at their interior
points; open embeddings carry such generators to generators.

## Main results

* `Manifold3.GromovThurston.bijective_smul_ofSimplex_comp_iff`: open embeddings carry generators
  of local homology given by simplices to generators.
* `Manifold3.GromovThurston.bijective_smul_ofSimplex_interior`: the class of an embedded simplex
  generates at each interior point.
* `Manifold3.GromovThurston.isDetectedAlong_finset`: classes along finite sets are detected by
  their points.
-/

noncomputable section

open CategoryTheory Set Topology AlgebraicTopology Module

universe u v

namespace Manifold3.GromovThurston

variable {d : ℕ}

/-- Two free generators of a cyclic group differ by a sign. -/
theorem exists_natAbs_eq_one_smul_eq {M : Type u} [AddCommGroup M] {x y : M}
    (hx : Function.Bijective fun r : ℤ => r • x) (hy : Function.Bijective fun r : ℤ => r • y) :
    ∃ ε : ℤ, ε.natAbs = 1 ∧ x = ε • y := by
  obtain ⟨a, ha⟩ := hy.2 x
  obtain ⟨c, hc⟩ := hx.2 y
  refine ⟨a, ?_, ha.symm⟩
  have h : (a * c) • y = (1 : ℤ) • y := by
    rw [one_smul, mul_comm, mul_smul]
    exact (congrArg (c • ·) ha).trans hc
  exact Int.isUnit_iff_natAbs_eq.1 (.of_mul_eq_one c (hy.1 h))

/-- The free generators for a module structure over `ℤ` are those for the multiples. -/
theorem bijective_zsmul_iff {M : Type u} [AddCommGroup M] (inst : Module ℤ M) (x : M) :
    (Function.Bijective fun r : ℤ =>
        @HSMul.hSMul ℤ M M (@instHSMul ℤ M inst.toDistribMulAction.toDistribSMul.toSMul) r x) ↔
      Function.Bijective fun r : ℤ => r • x := by
  rw [show (fun r : ℤ =>
      @HSMul.hSMul ℤ M M (@instHSMul ℤ M inst.toDistribMulAction.toDistribSMul.toSMul) r x) =
      fun r : ℤ => r • x from funext fun r => int_smul_eq_zsmul inst r x]

/-- The image of a simplex is the image of the class of the simplex. -/
theorem map_ofSimplex_univ (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {B : Set X} {B' : Set Y} (f : C(X, Y)) (hB : MapsTo f B B')
    (σ : C(stdSimplex ℝ (Fin (d + 2)), X))
    (hface : ∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))), σ (stdFace i x) ∈ B) :
    (relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ f univ) hB
        (d + 1)).hom (relativeHomology.ofSimplex R univ B (subset_univ _) (d + 1) σ) =
      relativeHomology.ofSimplex R univ B' (subset_univ _) (d + 1) (f.comp σ) :=
  relativeHomology.map_ofSimplex R (subset_univ B) (d + 1) f (subset_univ B') _ hB σ
    (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex R _ _ _ d σ (fun _ => mem_univ _) hface)

/-- The restriction of the class of a simplex. -/
theorem restrict_ofSimplex (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]
    {A B : Set X} (h : B ⊆ A) (σ : C(stdSimplex ℝ (Fin (d + 2)), X))
    (hface : ∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))), σ (stdFace i x) ∉ A) :
    (homologyAlong.restrict R h (d + 1)).hom
        (relativeHomology.ofSimplex R univ Aᶜ (subset_univ _) (d + 1) σ) =
      relativeHomology.ofSimplex R univ Bᶜ (subset_univ _) (d + 1) σ := by
  have := map_ofSimplex_univ R (ContinuousMap.id X)
    (fun _ hx => compl_subset_compl.2 h hx : MapsTo (ContinuousMap.id X) Aᶜ Bᶜ) σ hface
  rwa [ContinuousMap.id_comp] at this

/-- **Open embeddings carry generators to generators.** -/
theorem bijective_smul_ofSimplex_comp_iff (R : Type v) [CommRing R] {W X : Type u}
    [TopologicalSpace W] [TopologicalSpace X] [T1Space X] (f : C(W, X)) (hf : IsOpenEmbedding f)
    {w : W} {x : X} (hwx : f w = x) (σ : C(stdSimplex ℝ (Fin (d + 2)), W))
    (hface : ∀ (i : Fin (d + 2)) (s : stdSimplex ℝ (Fin (d + 1))), σ (stdFace i s) ≠ w) :
    (Function.Bijective fun r : R =>
        r • relativeHomology.ofSimplex R univ {x}ᶜ (subset_univ _) (d + 1) (f.comp σ)) ↔
      Function.Bijective fun r : R =>
        r • relativeHomology.ofSimplex R univ {w}ᶜ (subset_univ _) (d + 1) σ := by
  subst hwx
  have hm : MapsTo f ({w}ᶜ : Set W) ({f w}ᶜ : Set X) := fun _ hv h => hv (hf.injective h)
  rw [← map_ofSimplex_univ R f hm σ hface]
  exact bijective_smul_apply_iff _
    (homologyAlong.bijective_map_singleton_of_isOpenEmbedding R f hf w isClosed_singleton hm _) _

/-- **Open embeddings carry integral generators to generators.** -/
theorem bijective_zsmul_ofSimplex_comp_iff {W X : Type u} [TopologicalSpace W]
    [TopologicalSpace X] [T1Space X] (f : C(W, X)) (hf : IsOpenEmbedding f)
    {w : W} {x : X} (hwx : f w = x) (σ : C(stdSimplex ℝ (Fin (d + 2)), W))
    (hface : ∀ (i : Fin (d + 2)) (s : stdSimplex ℝ (Fin (d + 1))), σ (stdFace i s) ≠ w) :
    (Function.Bijective fun r : ℤ =>
        r • relativeHomology.ofSimplex ℤ univ {x}ᶜ (subset_univ _) (d + 1) (f.comp σ)) ↔
      Function.Bijective fun r : ℤ =>
        r • relativeHomology.ofSimplex ℤ univ {w}ᶜ (subset_univ _) (d + 1) σ :=
  (bijective_zsmul_iff _ _).symm.trans
    ((bijective_smul_ofSimplex_comp_iff ℤ f hf hwx σ hface).trans (bijective_zsmul_iff _ _))

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every point of an open subset of a normed space of dimension `d + 1` is an interior point of
an affine simplex of full dimension inside the subset. -/
theorem exists_affineSimplex_subset (hE : finrank ℝ E = d + 1) {O : Set E} (hO : IsOpen O)
    {x : E} (hx : x ∈ O) :
    ∃ (a : Fin (d + 2) → E) (w : Basis (Fin (d + 1)) ℝ E),
      (∀ i, w i = a i.succ - a 0) ∧ x ∈ openSimplex a ∧ ∀ t, SingularSimplex.affine a t ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx
  let b := (finBasis ℝ E).reindex (finCongr hE)
  set S : E := ∑ i, b i with hS
  set M : ℝ := ‖S‖ + ∑ i, ((d + 2 : ℕ) : ℝ) * ‖b i‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  set δ : ℝ := ε / (2 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  have hc : 0 < δ * ((d + 2 : ℕ) : ℝ) := by positivity
  let a : Fin (d + 2) → E := Fin.cons (x - δ • S)
    fun i => x - δ • S + (δ * ((d + 2 : ℕ) : ℝ)) • b i
  let w : Basis (Fin (d + 1)) ℝ E := b.unitsSMul fun _ => Units.mk0 _ hc.ne'
  refine ⟨a, w, fun i => ?_, ?_, fun t => hball ?_⟩
  · simp [a, w, Basis.unitsSMul_apply, Units.smul_def]
  · refine ⟨stdSimplex.barycenter, fun k => ?_, ?_⟩
    · show (0 : ℝ) < (Fintype.card (Fin (d + 2)) : ℝ)⁻¹
      positivity
    · rw [affine_eq_add_sum]
      simp only [a, Fin.cons_succ, Fin.cons_zero, add_sub_cancel_left, smul_smul]
      rw [hS, Finset.smul_sum, sub_add, sub_eq_self, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← sub_smul]
      convert zero_smul ℝ (b i)
      rw [show (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 2))) i.succ =
          ((d + 2 : ℕ) : ℝ)⁻¹ from
        (stdSimplex.barycenter_apply i.succ).trans (by rw [Fintype.card_fin])]
      field_simp
      ring
  · rw [SingularSimplex.affine_apply]
    refine (convex_ball x ε).sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ => ?_
    have hS' : δ * ‖S‖ ≤ δ * M ∧ ∀ i, δ * (((d + 2 : ℕ) : ℝ) * ‖b i‖) + δ * ‖S‖ ≤ δ * M := by
      have h1 : ∀ i, ((d + 2 : ℕ) : ℝ) * ‖b i‖ ≤ ∑ j, ((d + 2 : ℕ) : ℝ) * ‖b j‖ := fun i =>
        Finset.single_le_sum (f := fun j => ((d + 2 : ℕ) : ℝ) * ‖b j‖)
          (fun j _ => by positivity) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j, ((d + 2 : ℕ) : ℝ) * ‖b j‖ := by positivity
      refine ⟨mul_le_mul_of_nonneg_left (by linarith) hδ0.le, fun i => ?_⟩
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [h1 i]) hδ0.le
    have hδM : δ * M < ε := by
      rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hδM
    induction i using Fin.cases with
    | zero =>
      simp only [a, Fin.cons_zero, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ0.le]
      exact hS'.1
    | succ i =>
      simp only [a, Fin.cons_succ]
      refine le_trans ?_ (hS'.2 i)
      calc ‖x - δ • S + (δ * ((d + 2 : ℕ) : ℝ)) • b i - x‖
          = ‖(δ * ((d + 2 : ℕ) : ℝ)) • b i - δ • S‖ := by congr 1; abel
        _ ≤ ‖(δ * ((d + 2 : ℕ) : ℝ)) • b i‖ + ‖δ • S‖ := norm_sub_le _ _
        _ = _ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hδ0.le, Real.norm_of_nonneg hc.le,
            mul_assoc]

variable {W : Type u} [TopologicalSpace W] [T2Space W]

omit [T2Space W] in
/-- Every point of an open piece of a normed space has a small simplex around it, in a given
neighbourhood, whose class generates the local homology there for every ring. -/
theorem exists_simplex_generator (hE : finrank ℝ E = d + 1) (j : C(W, E))
    (hj : IsOpenEmbedding j) {O : Set W} (hO : IsOpen O) {w : W} (hw : w ∈ O) :
    ∃ τ : C(stdSimplex ℝ (Fin (d + 2)), W), range τ ⊆ O ∧
      (∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))), τ (stdFace i x) ≠ w) ∧
      ∀ (R : Type v) [CommRing R], Function.Bijective fun r : R =>
        r • relativeHomology.ofSimplex R univ {w}ᶜ (subset_univ _) (d + 1) τ := by
  obtain ⟨a, b, hab, hwa, hat⟩ :=
    exists_affineSimplex_subset hE (hj.isOpenMap _ hO) (mem_image_of_mem j hw)
  let e := hj.isEmbedding.toHomeomorph
  let τ : C(stdSimplex ℝ (Fin (d + 2)), W) :=
    ⟨fun t => e.symm ⟨SingularSimplex.affine a t, image_subset_range _ _ (hat t)⟩,
      e.symm.continuous.comp ((SingularSimplex.affine a).continuous.subtype_mk _)⟩
  have hjτ : ∀ t, j (τ t) = SingularSimplex.affine a t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hcomp : j.comp τ = SingularSimplex.affine a := ContinuousMap.ext hjτ
  have hface : ∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))), τ (stdFace i x) ≠ w :=
    fun i x h => affine_notMem_openSimplex a b hab ⟨i, stdFace_apply_self i x⟩ (by
      rw [← hjτ, h]
      exact hwa)
  refine ⟨τ, ?_, hface, fun R _ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨o, ho, hot⟩ := hat t
    rwa [← hj.injective (hot.trans (hjτ t).symm)]
  · rw [← bijective_smul_ofSimplex_comp_iff R j hj rfl τ hface, hcomp]
    exact relativeHomology.bijective_smul_ofSimplex_affine R a b hab hwa

omit [FiniteDimensional ℝ E] in
/-- The integral class of an embedded simplex generates the local homology at every point of its
interior, when the interior is convex in the normed space. -/
theorem bijective_smul_ofSimplex_interior (j : C(W, E)) (hj : IsOpenEmbedding j)
    (σ : C(stdSimplex ℝ (Fin (d + 2)), W)) (hinj : Function.Injective σ)
    (hopen : IsOpen (σ '' {t | ∀ i, t i ≠ 0}))
    (hconv : Convex ℝ (j '' (σ '' {t | ∀ i, t i ≠ 0})))
    {w : W} (hw : w ∈ σ '' {t | ∀ i, t i ≠ 0}) :
    Function.Bijective fun r : ℤ =>
      r • relativeHomology.ofSimplex ℤ univ {w}ᶜ (subset_univ _) (d + 1) σ := by
  obtain ⟨b, hb, hgen⟩ :=
    relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds_of_commRing.{u} ℤ d
  have : CompactSpace (stdSimplex ℝ (Fin (d + 2))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  have hb' : σ b ∈ σ '' {t | ∀ i, t i ≠ 0} := mem_image_of_mem σ hb
  have hg₀ := hgen σ (σ.continuous.isClosedEmbedding hinj).isEmbedding
    (Filter.mem_of_superset (hopen.mem_nhds hb') (image_subset_range _ _))
  -- the segment between the two points, in the chart
  set C : Set E := segment ℝ (j (σ b)) (j w) with hC
  have hCO : C ⊆ j '' (σ '' {t | ∀ i, t i ≠ 0}) :=
    hconv.segment_subset (mem_image_of_mem j hb') (mem_image_of_mem j hw)
  have hK : IsCompact C := by
    rw [hC, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  set A : Set W := (ContinuousMap.id W) '' (j ⁻¹' C) with hA
  have hfaceA : ∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))), σ (stdFace i x) ∉ A := by
    rintro i x ⟨v, hv, hvx⟩
    obtain ⟨u, ⟨t, ht, rfl⟩, huv⟩ := hCO hv
    exact ht i (hinj ((hj.injective huv).trans hvx) ▸ stdFace_apply_self i x)
  have key : ∀ v, j v ∈ C →
      ((Function.Bijective fun r : ℤ =>
          r • relativeHomology.ofSimplex ℤ univ {v}ᶜ (subset_univ _) (d + 1) σ) ↔
        Function.Bijective fun r : ℤ =>
          r • relativeHomology.ofSimplex ℤ univ Aᶜ (subset_univ _) (d + 1) σ) := by
    intro v hv
    have := homologyAlong.isIso_restrict_singleton_of_isOpenEmbedding_of_convex_subset ℤ
      (ContinuousMap.id W) IsOpenEmbedding.id j hj hK (hCO.trans (image_subset_range _ _))
      (convex_segment _ _) Subset.rfl hv (d + 1)
    have hvA : ({v} : Set W) ⊆ A := singleton_subset_iff.2 ⟨v, hv, rfl⟩
    have : IsIso (homologyAlong.restrict ℤ hvA (d + 1)) := this
    rw [← restrict_ofSimplex ℤ hvA σ hfaceA]
    exact (bijective_zsmul_iff _ _).symm.trans ((bijective_smul_apply_iff _
      (ConcreteCategory.bijective_of_isIso (homologyAlong.restrict ℤ hvA (d + 1))) _).trans
        (bijective_zsmul_iff _ _))
  exact (key w (right_mem_segment _ _ _)).2
    ((key _ (left_mem_segment _ _ _)).1 ((bijective_zsmul_iff _ _).1 hg₀))

/-- In a piece of a normed space of dimension `d + 1` the classes along a finite set in that
degree are detected by its points. -/
theorem isDetectedAlong_finset (R : Type v) [CommRing R] (hE : finrank ℝ E = d + 1) (j : C(W, E))
    (hj : IsOpenEmbedding j) (F : Finset W) : IsDetectedAlong R (d + 1) (↑F : Set W) := by
  have hFeq : (↑F : Set W) = ⋃ q ∈ F, ({q} : Set W) := by
    ext
    simp
  rw [hFeq]
  refine (vanishesAlongAbove_and_isDetectedAlong_biUnion R
    (𝒦 := {K : Set W | K.Subsingleton}) (fun K hK => hK.finite.isClosed)
    (fun K hK K' _ => hK.anti inter_subset_left) (fun K hK => ?_) F _
    fun q _ => subsingleton_singleton).2
  rcases Set.Subsingleton.eq_empty_or_singleton hK with rfl | ⟨v, rfl⟩
  · exact ⟨fun i _ α => homologyAlong.eq_zero_of_empty R rfl i α,
      fun α _ => homologyAlong.eq_zero_of_empty R rfl _ α⟩
  · refine ⟨fun i hi α => ?_, fun α hα => ?_⟩
    · have := ModuleCat.isZero_iff_subsingleton.1
        (homologyAlong.isZero_singleton_of_isOpenEmbedding_of_ne_finrank R j hj v
          (i := i) (by omega))
      exact Subsingleton.elim _ _
    · have h := hα v rfl
      rwa [show homologyAlong.restrict R (singleton_subset_iff.2 (mem_singleton v)) (d + 1) = 𝟙 _
        from homologyAlong.restrict_self R _ _] at h

end Manifold3.GromovThurston

end
