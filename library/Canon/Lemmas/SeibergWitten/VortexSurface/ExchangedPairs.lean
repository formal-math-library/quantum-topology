/-
The linearised Seiberg-Witten equations on pairs of variations over two three-manifolds.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.VortexSurface.PairTurn

/-!
# Exchanged variations over two three-manifolds

Two three-manifolds have common parts, their cores. On pairs of variations over both of them there
is a complex structure that exchanges the variations in the cores and mixes the cores by an
orthogonal matrix. Elsewhere it multiplies the variations from the right by unit fields. The
linearised Seiberg-Witten equations on these pairs are complex linear up to terms of order zero.

## Main definitions

* `SeibergWitten.VortexSurface.mixedField`: variations of the second copy in the cores of the first.
* `SeibergWitten.VortexSurface.HasCommonCores`: the common coordinates.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_comp`: the equations in other coordinates.
* `SeibergWitten.VortexSurface.HasCommonCores.pathHessian_add_exchange`: **the terms of order
  zero.**
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology
open private turnPair_add turnPair_smul from Canon.Lemmas.SeibergWitten.VortexSurface.PairTurn

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}

section Mixed

variable {X ι W : Type*} [TopologicalSpace X] [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {B : Matrix ι ι ℝ} {H : ι → OpenPartialHomeomorph X Y} {H' : ι → OpenPartialHomeomorph X Y'}

variable (B H H') in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] in
/-- The variation `V` of the second copy in the cores `H i` of the first one, mixed by the matrix
`B`. -/
def mixedField (V : ℝ → Y' → W) (t : ℝ) (y : Y) : W :=
  ∑ i, (H i).target.indicator (fun y => ∑ k, B i k • V t (H' k ((H i).symm y))) y

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] in
theorem mixedField_of_mem (hd : Pairwise fun i j => Disjoint (H i).target (H j).target)
    (V : ℝ → Y' → W) (t : ℝ) {i : ι} {y : Y} (hy : y ∈ (H i).target) :
    mixedField B H H' V t y = ∑ k, B i k • V t (H' k ((H i).symm y)) := by
  rw [mixedField, Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem
    (disjoint_left.1 (hd hj.symm) hy) _) (by simp), indicator_of_mem hy]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] in
theorem mixedField_of_notMem (V : ℝ → Y' → W) (t : ℝ) {y : Y} (hy : ∀ i, y ∉ (H i).target) :
    mixedField B H H' V t y = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (hy i) _

end Mixed

variable [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y']
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {u' : (y : Y') → TangentSpace (𝓡 3) y}

/-- **The linearised equations** on a part of another three-manifold. -/
theorem pathHessian_comp {j : OpenPartialHomeomorph Y Y'} (hj : IsFrameIdentification e e' j)
    (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y'))) (hu0' : ∀ x, u' x ≠ 0)
    (hn : ∀ y ∈ j.source, direction he u y = direction he' u' (j y)) {A φ : ℝ → Y' → ℍ[ℝ]}
    {V : ℝ → Y' → SpinorPair} {s t : ℝ} {y : Y} (hy : y ∈ j.source)
    (hV : MDifferentiableAt (𝓡 3) 𝓘(ℝ, SpinorPair) (V t) (j y)) :
    pathHessian he u s (fun t y => A t (j y)) (fun t y => φ t (j y)) (fun t y => V t (j y)) t y =
      pathHessian he' u' s A φ V t (j y) := by
  have h1 (k : Fin 3) : frameDeriv e k (fun y => V t (j y)) y = frameDeriv e' k (V t) (j y) :=
    hj.frameDeriv_comp hy k hV
  have h2 : sliceTerm u 0 he y = sliceTerm u' 0 he' (j y) := by
    refine ContinuousLinearMap.ext fun V => congrArg tripleValue ?_
    exact Cylinder.linearizationSymbol_of_identification hj ⟨hu', hu0'⟩ hn hy _ _ _
  simp only [pathHessian, pathDeriv, h1, h2, hn y hy]

/-- The linearised equations at a point see the variation near it. -/
theorem pathHessian_congr {A φ : ℝ → Y → ℍ[ℝ]} {V W : ℝ → Y → SpinorPair} {s t : ℝ} {y : Y}
    (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), V p.1 p.2 = W p.1 p.2) :
    pathHessian he u s A φ V t y = pathHessian he u s A φ W t y := by
  simp only [pathHessian, pathDeriv_congr h, h.self_of_nhds]

/-- The linearised equations on finite sums. -/
theorem pathHessian_sum_smul {ι : Type*} (S : Finset ι) {A φ : ℝ → Y → ℍ[ℝ]}
    {V : ι → ℝ → Y → SpinorPair} (c : ι → ℝ) {s t : ℝ} {y : Y}
    (hV : ∀ k ∈ S, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => V k p.1 p.2) (t, y)) :
    pathHessian he u s A φ (fun t y => ∑ k ∈ S, c k • V k t y) t y =
      ∑ k ∈ S, c k • pathHessian he u s A φ (V k) t y := by
  classical
  have h0 {V : ℝ → Y → SpinorPair} (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => V p.1 p.2) (t, y)) (c : ℝ) :
      pathHessian he u s A φ (fun t y => c • V t y) t y = c • pathHessian he u s A φ V t y := by
    have h1 := pathHessian_smul (he := he) (u := u) (s := s) (A := A) (φ := φ) (f := fun _ _ => c)
      mdifferentiableAt_const hV
    have h2 : pathGradient e (fun _ _ => c) t y = 0 := by
      simp [pathGradient, VortexSurface.pathDeriv_const]
    rwa [h2, ← symbolBilin_apply, map_zero, zero_apply, add_zero] at h1
  refine And.right (a := MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
    (fun p : ℝ × Y => ∑ l ∈ S, c l • V l p.1 p.2) (t, y)) ?_
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const, by simpa using h0 (V := fun _ _ => 0) mdifferentiableAt_const 0⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih fun l hl => hV l (Finset.mem_insert_of_mem hl)
    have h3 := (mdifferentiableAt_const (c := c k)).smul (hV k (Finset.mem_insert_self k S))
    have h4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
        (fun p : ℝ × Y => ∑ l ∈ insert k S, c l • V l p.1 p.2) (t, y) := by
      simp only [Finset.sum_insert hk]
      exact h3.add h1
    refine ⟨h4, ?_⟩
    have h5 := pathHessian_sub (he := he) (u := u) (s := s) (A := A) (φ := φ)
      (V := fun t y => ∑ l ∈ insert k S, c l • V l t y) (W := fun t y => ∑ l ∈ S, c l • V l t y) h4
      h1
    simp only [Finset.sum_insert hk, add_sub_cancel_right] at h5 ⊢
    rw [← h2, ← h0 (hV k (Finset.mem_insert_self k S)), h5, sub_add_cancel]

section Exchange

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] {v : ℝ → Y → Fin 3 → ℝ}
  {v' : ℝ → Y' → Fin 3 → ℝ} {B : Matrix ι ι ℝ} {H : ι → OpenPartialHomeomorph X Y}
  {H' : ι → OpenPartialHomeomorph X Y'} {c d : Y → ℝ} {c' d' : Y' → ℝ}

variable (he he' u u' v v' B H H' c d c' d') in
/-- Two three-manifolds with the fields `u`, `v` and `u'`, `v'` have common parts, the cores `H i`
and `H' k`, which are mixed by the orthogonal matrix `B`. Where this matrix is not zero, the frames,
the directions, the moving unit fields and the factors `c`, `d` agree in the coordinates of the
cores, up to the sign of the factors. The factors `c` and `c'` vanish outside the cores. -/
structure HasCommonCores : Prop where
  contMDiff_field : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)
  contMDiff_field' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y')
  field_ne_zero (x : Y) : u x ≠ 0
  field_ne_zero' (x : Y') : u' x ≠ 0
  contMDiff_unit : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2
  contMDiff_unit' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y' => v' p.1 p.2
  dotProduct_self (t : ℝ) {y : Y} (h0 : d y ≠ 0) : v t y ⬝ᵥ v t y = 1
  dotProduct_self' (t : ℝ) {y : Y'} (h0 : d' y ≠ 0) : v' t y ⬝ᵥ v' t y = 1
  contMDiff_factor : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ d
  contMDiff_factor' : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c' ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ d'
  sq_add_sq (y : Y) : c y ^ 2 + d y ^ 2 = 1
  sq_add_sq' (y : Y') : c' y ^ 2 + d' y ^ 2 = 1
  mul_transpose : B * Bᵀ = 1
  source_eq {i k : ι} (hB : B i k ≠ 0) : (H' k).source = (H i).source
  disjoint : Pairwise fun i j => Disjoint (H i).target (H j).target
  disjoint' : Pairwise fun i j => Disjoint (H' i).target (H' j).target
  isFrameIdentification {i k : ι} (hB : B i k ≠ 0) :
    IsFrameIdentification e e' ((H i).symm.trans (H' k))
  direction_eq {i k : ι} (hB : B i k ≠ 0) {p : X} (hp : p ∈ (H i).source) :
    direction he' u' (H' k p) = direction he u (H i p)
  factor_eq {i k : ι} (hB : B i k ≠ 0) {p : X} (hp : p ∈ (H i).source) :
    c' (H' k p) = -c (H i p) ∧ d' (H' k p) = -d (H i p)
  unit_eq {i k : ι} (hB : B i k ≠ 0) (t : ℝ) {p : X} (hp : p ∈ (H i).source) (h0 : c (H i p) ≠ 0) :
    v' t (H' k p) = v t (H i p)
  tsupport_subset : tsupport c ⊆ ⋃ i, (H i).target
  tsupport_subset' : tsupport c' ⊆ ⋃ k, (H' k).target

namespace HasCommonCores

/-- Both copies have the same rights. -/
theorem symm (h : HasCommonCores he he' u u' v v' B H H' c d c' d') :
    HasCommonCores he' he u' u v' v Bᵀ H' H c' d' c d where
  contMDiff_field := h.contMDiff_field'
  contMDiff_field' := h.contMDiff_field
  field_ne_zero := h.field_ne_zero'
  field_ne_zero' := h.field_ne_zero
  contMDiff_unit := h.contMDiff_unit'
  contMDiff_unit' := h.contMDiff_unit
  dotProduct_self := h.dotProduct_self'
  dotProduct_self' := h.dotProduct_self
  contMDiff_factor := h.contMDiff_factor'
  contMDiff_factor' := h.contMDiff_factor
  sq_add_sq := h.sq_add_sq'
  sq_add_sq' := h.sq_add_sq
  mul_transpose := mul_eq_one_comm.1 h.mul_transpose
  source_eq hB := (h.source_eq hB).symm
  disjoint := h.disjoint'
  disjoint' := h.disjoint
  isFrameIdentification {i k} hB := by
    have h1 := (h.isFrameIdentification (k := i) (i := k) hB).symm
    rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] at h1
  direction_eq hB p hp := (h.direction_eq hB (h.source_eq hB ▸ hp)).symm
  factor_eq hB p hp := by
    obtain ⟨h1, h2⟩ := h.factor_eq hB (h.source_eq hB ▸ hp)
    rw [h1, h2, neg_neg, neg_neg]
    exact ⟨rfl, rfl⟩
  unit_eq hB t p hp h0 := by
    obtain ⟨h1, -⟩ := h.factor_eq hB (h.source_eq hB ▸ hp)
    exact (h.unit_eq hB t (h.source_eq hB ▸ hp) (neg_ne_zero.1 (h1 ▸ h0))).symm
  tsupport_subset := h.tsupport_subset'
  tsupport_subset' := h.tsupport_subset

variable (h : HasCommonCores he he' u u' v v' B H H' c d c' d')

include h

/-- The coordinates of a core of the second copy, on a core of the first one. -/
theorem source_trans {i k : ι} (hB : B i k ≠ 0) :
    ((H i).symm.trans (H' k)).source = (H i).target := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, h.source_eq hB]
  exact inter_eq_left.2 fun y hy => (H i).map_target hy

/-- The mixed variation is smooth in the cores. -/
theorem contMDiffAt_mixedField {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : ℝ → Y' → W}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y' => V p.1 p.2) (t : ℝ) {i : ι}
    {y : Y} (hy : y ∈ (H i).target) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
      (fun p : ℝ × Y => mixedField B H H' V p.1 p.2) (t, y) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y =>
      ∑ k, B i k • V p.1 (H' k ((H i).symm p.2))) (t, y) := by
    refine ContMDiffAt.sum fun k _ => ?_
    by_cases hB : B i k = 0
    · simp only [hB, zero_smul]
      exact contMDiffAt_const
    · have h2 := (h.isFrameIdentification hB).contMDiffOn.contMDiffAt
        (((H i).symm.trans (H' k)).open_source.mem_nhds ((h.source_trans hB).symm ▸ hy))
      have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun p : ℝ × Y => (p.1, H' k ((H i).symm p.2))) (t, y) :=
        contMDiffAt_fst.prodMk (ContMDiffAt.comp (g := (H i).symm.trans (H' k)) (t, y) h2
          contMDiffAt_snd)
      have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × Y => B i k) (t, y) :=
        contMDiffAt_const
      exact h4.smul (hV.contMDiffAt.comp (t, y) h3)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually_mem ((H i).open_target.mem_nhds hy)]
    with p hp using mixedField_of_mem h.disjoint V p.1 hp

omit h in
private theorem contMDiff_turnPair (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    {V : ℝ → Y → SpinorPair}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y =>
      turnPair (v p.1 p.2) (direction he u p.2) (V p.1 p.2) := by
  have h1 := isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (f := fun t y => (V t y).fst)
    (g := fun t y => imQ (v t y)) ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV)
      (imQCLM.contMDiff.comp hv)
  have h2 := isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (f := fun t y => (V t y).snd)
    (g := fun _ y => imQ (direction he u y)) ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV)
      ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
    ℍ[ℝ]).symm.toContinuousLinearMap.contMDiff.comp (h1.prodMk_space h2)

/-- The exchanged variation of the second copy, mixed in the cores of the first one. -/
theorem mixedField_exchange (V : ℝ → Y → SpinorPair) (V' : ℝ → Y' → SpinorPair) (t : ℝ)
    {i : ι} {y : Y} (hy : y ∈ (H i).target) (h0 : c y ≠ 0) :
    mixedField B H H' (fun t y => d' y • turnPair (v' t y) (direction he' u' y) (V' t y) -
      c' y • mixedField Bᵀ H' H V t y) t y = c y • V t y -
        d y • turnPair (v t y) (direction he u y) (mixedField B H H' V' t y) := by
  have hp := (H i).map_target hy
  let T : SpinorPair →ₗ[ℝ] SpinorPair := ⟨⟨turnPair (v t y) (direction he u y), turnPair_add _ _⟩,
    turnPair_smul _ _⟩
  have h1 (k : ι) : B i k • (d' (H' k ((H i).symm y)) • turnPair (v' t (H' k ((H i).symm y)))
      (direction he' u' (H' k ((H i).symm y))) (V' t (H' k ((H i).symm y))) -
        c' (H' k ((H i).symm y)) • mixedField Bᵀ H' H V t (H' k ((H i).symm y))) =
      c y • ∑ l, (B i k * B l k) • V t (H l ((H i).symm y)) -
        d y • T (B i k • V' t (H' k ((H i).symm y))) := by
    by_cases hB : B i k = 0
    · simp [hB]
    · have hp' : (H i).symm y ∈ (H' k).source := h.source_eq hB ▸ hp
      obtain ⟨h1, h2⟩ := h.factor_eq hB hp
      have h3 := h.direction_eq hB hp
      have h4 := h.unit_eq hB t hp
      rw [(H i).right_inv hy] at h1 h2 h3 h4
      rw [h1, h2, h3, h4 h0, mixedField_of_mem h.disjoint' V t ((H' k).map_source hp'),
        (H' k).left_inv hp', neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub, smul_sub,
        smul_comm, smul_comm (B i k), map_smul, Finset.smul_sum]
      simp only [smul_smul]
      rfl
  have h2 (l : ι) : ∑ k, B i k * B l k = (1 : Matrix ι ι ℝ) i l := by
    rw [← h.mul_transpose, Matrix.mul_apply]
    rfl
  rw [mixedField_of_mem h.disjoint _ t hy]
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← map_sum, Finset.sum_comm,
    mixedField_of_mem h.disjoint V' t hy]
  simp only [← Finset.sum_smul, h2, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, (H i).right_inv hy]
  rfl

variable {a b : ℝ → Y → ℍ[ℝ]} {A' φ' : ℝ → Y' → ℍ[ℝ]}
  (hab : ∀ {i k}, B i k ≠ 0 → ∀ (t : ℝ), ∀ p ∈ (H i).source, c (H i p) ≠ 0 →
    A' t (H' k p) = a t (H i p) ∧ φ' t (H' k p) = b t (H i p))

include hab

/-- **The equations of the second copy**, seen in the cores of the first one. -/
theorem pathHessian_mixedField (s t : ℝ) {U : ℝ → Y' → SpinorPair}
    (hU : ∀ k, ∀ z ∈ (H' k).target, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y' => U p.1 p.2) (t, z)) {i : ι} {y : Y} (hy : y ∈ (H i).target)
    (h0 : c y ≠ 0) : pathHessian he u s a b (mixedField B H H' U) t y =
      mixedField B H H' (pathHessian he' u' s A' φ' U) t y := by
  have hp : (H i).symm y ∈ (H i).source := (H i).map_target hy
  have hk {k : ι} (hB : B i k ≠ 0) : H' k ((H i).symm y) ∈ (H' k).target :=
    (H' k).map_source (by rwa [h.source_eq hB])
  let X (k : ι) : ℝ → Y → SpinorPair :=
    if B i k = 0 then 0 else fun t y => U t (H' k ((H i).symm y))
  have h1 (k : ι) : B i k • pathHessian he' u' s A' φ' U t (H' k ((H i).symm y)) =
      B i k • pathHessian he u s a b (X k) t y := by
    by_cases hB : B i k = 0
    · rw [hB, zero_smul, zero_smul]
    · have hy' : y ∈ ((H i).symm.trans (H' k)).source := (h.source_trans hB).symm ▸ hy
      have h1 := pathHessian_comp (he := he) (he' := he') (u := u) (A := A') (φ := φ') (V := U)
        (s := s) (t := t) (h.isFrameIdentification hB) h.contMDiff_field' h.field_ne_zero'
        (fun z hz => ?_) hy' ((hU k _ (hk hB)).comp (H' k ((H i).symm y))
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      · refine congrArg (B i k • ·) (h1.symm.trans ?_)
        obtain ⟨h2, h3⟩ := hab hB t _ hp (by rwa [(H i).right_inv hy])
        rw [(H i).right_inv hy] at h2 h3
        simp only [X, if_neg hB, pathHessian, ← h2, ← h3]
        rfl
      · have h2 : z ∈ (H i).target := (h.source_trans hB).subset hz
        have h3 := h.direction_eq hB ((H i).map_target h2)
        rw [(H i).right_inv h2] at h3
        exact h3.symm
  have h2 (k : ι) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => X k p.1 p.2) (t, y) := by
    by_cases hB : B i k = 0
    · simp only [X, if_pos hB]
      exact mdifferentiableAt_const
    · have h2 := (h.isFrameIdentification hB).mdifferentiableAt
        ((h.source_trans hB).symm ▸ hy : y ∈ ((H i).symm.trans (H' k)).source)
      simp only [X, if_neg hB]
      exact (hU k _ (hk hB)).comp (t, y)
        (mdifferentiableAt_fst.prodMk (h2.comp (t, y) mdifferentiableAt_snd))
  rw [mixedField_of_mem h.disjoint _ _ hy]
  simp only [h1]
  rw [← pathHessian_sum_smul Finset.univ (fun k => B i k) fun k _ => h2 k]
  refine pathHessian_congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually_mem ((H i).open_target.mem_nhds hy)]
    with p hp
  rw [mixedField_of_mem h.disjoint U p.1 hp]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hB : B i k = 0
  · rw [hB, zero_smul, zero_smul]
  · simp only [X, if_neg hB]

variable {V : ℝ → Y → SpinorPair} {V' : ℝ → Y' → SpinorPair}
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
  (hV' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y' => V' p.1 p.2)

include hV hV'

/-- The equations for the exchanged variation of the second copy. -/
private theorem mixedField_pathHessian (s t : ℝ) {i : ι} {y : Y} (hy : y ∈ (H i).target)
    (h0 : c y ≠ 0) :
    mixedField B H H' (pathHessian he' u' s A' φ' fun t y => d' y • turnPair (v' t y)
      (direction he' u' y) (V' t y) - c' y • mixedField Bᵀ H' H V t y) t y =
    pathHessian he u s a b (fun t y => c y • V t y - d y • turnPair (v t y) (direction he u y)
      (mixedField B H H' V' t y)) t y := by
  rw [← h.pathHessian_mixedField hab s t (fun k z hz => ?_) hy h0]
  · refine pathHessian_congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem ((H i).open_target.mem_nhds hy),
      (h.contMDiff_factor.1.continuous.comp continuous_snd).continuousAt.eventually_ne h0]
      with p hp h0 using h.mixedField_exchange V V' p.1 hp h0
  · have h1 := h.symm.contMDiffAt_mixedField hV t hz
    have h2 := contMDiff_turnPair (he := he') (contMDiff_direction he' u' h.contMDiff_field'
      h.field_ne_zero') h.contMDiff_unit' hV'
    exact (((h.contMDiff_factor'.2.comp contMDiff_snd).smul h2).contMDiffAt.sub
      ((h.contMDiff_factor'.1.comp contMDiff_snd).contMDiffAt.smul h1)).mdifferentiableAt (by simp)

/-- **The equations on pairs** are complex linear up to terms of order zero. Here `(a, b)` is the
pair of the second copy in the cores of the first one. -/
theorem pathHessian_add_exchange (A φ : ℝ → Y → ℍ[ℝ]) (s t : ℝ) (y : Y) :
    let J := turnPair (v t y) (direction he u y)
    let W := mixedField B H H' V'
    let U (t : ℝ) (y : Y) := d y • turnPair (v t y) (direction he u y) (V t y) - c y • W t y
    let U' (t : ℝ) (y : Y') := d' y • turnPair (v' t y) (direction he' u' y) (V' t y) -
      c' y • mixedField Bᵀ H' H V t y
    pathHessian he u s A φ V t y + (d y • J (pathHessian he u s A φ U t y) -
      c y • mixedField B H H' (pathHessian he' u' s A' φ' U') t y) =
        exchangeDefect he u v c d s A φ V W t y - c y • fieldTerm s (direction he u y)
          (a t y - A t y) (b t y - φ t y) (c y • V t y - d y • J (W t y)) := by
  intro J W U U'
  have hV1 := hV.mdifferentiable (by simp) (t, y)
  by_cases hy : ∃ i, y ∈ (H i).target
  · obtain ⟨i, hy⟩ := hy
    have h1 := pathHessian_add_turn (he := he) h.contMDiff_field h.field_ne_zero h.contMDiff_unit
      h.contMDiff_factor.1 h.contMDiff_factor.2 h.sq_add_sq A φ s (h.dotProduct_self t) hV1
      ((h.contMDiffAt_mixedField hV' t hy).mdifferentiableAt (by simp))
    have h2 : c y • mixedField B H H' (pathHessian he' u' s A' φ' U') t y =
        c y • pathHessian he u s a b (fun t y => c y • V t y - d y • turnPair (v t y)
          (direction he u y) (W t y)) t y := by
      by_cases h0 : c y = 0
      · rw [h0, zero_smul, zero_smul]
      · exact congrArg _ (h.mixedField_pathHessian hab hV hV' s t hy h0)
    rw [h2, pathHessian_eq_add A φ a b, smul_add, ← sub_sub, ← add_sub_assoc]
    exact congrArg (· - _) h1
  · have h0 : ∀ᶠ z in 𝓝 y, c z = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h1 =>
      hy (mem_iUnion.1 (h.tsupport_subset h1))
    have h1 := pathHessian_add_turn (he := he) h.contMDiff_field h.field_ne_zero h.contMDiff_unit
      h.contMDiff_factor.1 h.contMDiff_factor.2 h.sq_add_sq A φ s (h.dotProduct_self t) hV1
      (W := 0) mdifferentiableAt_const
    have h2 : pathHessian he u s A φ U t y = pathHessian he u s A φ (fun t y => d y •
        turnPair (v t y) (direction he u y) (V t y) - c y • (0 : ℝ → Y → SpinorPair) t y) t y :=
      pathHessian_congr <| by
        filter_upwards [continuous_snd.continuousAt.eventually h0] with p hp
        simp only [U, hp, zero_smul]
    have h3 : W t y = 0 := mixedField_of_notMem V' t (not_exists.1 hy)
    rw [h2]
    simp only [exchangeDefect, h0.self_of_nhds, zero_smul, sub_zero, mul_zero, zero_mul, h3, J]
      at h1 ⊢
    exact h1

end HasCommonCores

end Exchange

end SeibergWitten.VortexSurface
