/-
The full faces of all pieces add up to the integral over the manifold.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.DiagonalRate
import Canon.Lemmas.Manifold3.KKT.Stokes.GlobalSum
import Mathlib.Data.Real.Sign

/-!
# The pieces along the small diagonal

The pieces whose places are all one point carry the weights of the configurations of coincident
points.  Read on the configurations of one point these weights add up to one, so the sum over
these pieces of the weighted integrals of the rate of a graph is its integral over the manifold.

## Main results

* `Manifold3.KKT.sum_constant_pieces`: a top form on configurations of one point.
* `Manifold3.KKT.sum_fullFace_pieces`: the rate of a graph on the diagonal.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Module Manifold Jacobi Jacobi.PointClusters Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations IsLinearTopForm)

variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {z : Fin m → M} {φ : (Fin m → M) → ℝ}

omit [NeZero m] in
/-- The signs of places are units. -/
theorem placeSign_mul_self (x : M) : placeSign o e x * placeSign o e x = 1 := by
  unfold placeSign ConfigurationPartition.coordinateSign Manifold.frameSign
  split_ifs <;> norm_num

omit [NeZero m] in
/-- A constant piece of evenly many points has the sign one. -/
theorem pieceSign_of_constant (hm : Even m) {x : M} (hz : ∀ v, z v = x) :
    pieceSign o e z = 1 := by
  obtain ⟨n, rfl⟩ := hm
  simp only [pieceSign, hz, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_add, ← mul_pow, placeSign_mul_self, one_pow]

omit [NeZero m] in
/-- The sign of a place is the sign of the determinant of its coordinates read in a positive
basis of the tangent space there. -/
theorem placeSign_eq_sign_det_of_positive (he : IsEndParametrisation o e) (hr : r ≤ 1)
    (hε : IsRadius e r z ε) (v : Fin m) {u : E3}
    (hu : u ∈ Metric.closedBall (placeCentre e (z v)) ε)
    (τy : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (placeMap e (z v) u))
    (hpos : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) τy
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun (placeMap e (z v) u)) :
    Real.sign (LinearMap.det (τy.symm.toLinearMap.comp
      (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) u).toLinearMap : E3 →ₗ[ℝ] E3)) =
      placeSign o e (z v) := by
  revert τy
  set y := placeMap e (z v) u
  intro τy hpos
  set L : E3 →ₗ[ℝ] E3 := τy.symm.toLinearMap.comp
    (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) u).toLinearMap with hL
  have hunit : LinearMap.det L ≠ 0 := by
    intro h0
    obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hd' : τy.symm (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) u d) = 0 := hd
    have hd'' := τy.symm.map_eq_zero_iff.1 hd'
    refine hd0 ?_
    by_cases hz : z v = e 0
    · have hu1 : u ∈ Metric.ball (0 : E3) 1 :=
        (norm_lt_of_mem_ball hr hε (a := some v) hz hu).2
      obtain ⟨A, hA, -⟩ := he.2.2 u hu1
      rw [show placeMap e (z v) = e from hz ▸ placeMap_infinity] at hd''
      exact A.map_eq_zero_iff.1 ((hA d).trans hd'')
    · have hut : u ∈ (extChartAt (𝓡 3) (z v)).target := hε.mem_target (some v) hz u hu
      rw [placeMap_finite hz, mfderiv_chart_symm (z v) hut] at hd''
      have hdet := Manifold.det_tangentCoordChange_ne_zero (𝓡 3)
        ((extChartAt (𝓡 3) (z v)).map_target hut)
      exact (LinearMap.equivOfDetNeZero _ hdet).map_eq_zero_iff.1 hd''
  rw [← frameSign_placeFrame he hr hε v hu]
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 := ConfigurationPartition.slotBasis
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) y) := inferInstanceAs (FiniteDimensional ℝ E3)
  let bτ : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) y) := b.map τy
  have hτ1 : frameSign (o.toFun y) bτ = 1 := by
    refine frameSign_basis_of_eq ?_
    rw [← hpos]
    exact (Basis.orientation_map b τy).trans
      (congrArg _ (Basis.orientation_reindex _ _))
  let T : TangentSpace (𝓡 3) y →ₗ[ℝ] TangentSpace (𝓡 3) y :=
    τy.toLinearMap.comp (L.comp τy.symm.toLinearMap)
  have hTd : LinearMap.det T = LinearMap.det L := LinearMap.det_conj L τy
  have hTb : (fun i => (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) u
      (ConfigurationPartition.slotBasis i) : TangentSpace (𝓡 3) y)) = ⇑T ∘ ⇑bτ := by
    funext i
    simp only [T, bτ, hL, Function.comp_apply, Basis.map_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact (τy.apply_symm_apply _).symm
  rw [hTb, frameSign_comp_basis _ bτ T (hTd ▸ hunit), hTd, hτ1, mul_one]
  rcases hunit.lt_or_gt with hneg | hpos'
  · simp [Real.sign_of_neg hneg, sign_neg hneg]
  · simp [Real.sign_of_pos hpos', sign_pos hpos']

omit [NeZero m] in
/-- The sign of a place is the sign of the determinant of its coordinates read in a positive
framing. -/
theorem placeSign_eq_sign_det (hτ : IsStandardAtInfinity o e r τ) (hε : IsRadius e r z ε)
    (v : Fin m) {u : E3} (hu : u ∈ Metric.closedBall (placeCentre e (z v)) ε)
    (hne : placeMap e (z v) u ≠ e 0) :
    Real.sign (LinearMap.det ((τ (placeMap e (z v) u)).symm.toLinearMap.comp
      (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) u).toLinearMap : E3 →ₗ[ℝ] E3)) =
      placeSign o e (z v) := by
  obtain ⟨he, -, hr, -, hpos, -⟩ := hτ
  exact placeSign_eq_sign_det_of_positive he hr hε v hu (τ _) (hpos _ hne)

section Constant

variable [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] {z : ι → Fin m → M} {ε : ι → ℝ}
  {ρ : ι → (Fin m → M) → ℝ} (hε : ∀ k, IsRadius e r (z k) (ε k))
  (hρ1 : ∀ x, ∑ k, ρ k x = 1) (hρs : ∀ k, IsSmoothOnTuples (ρ k))
  (hρK : ∀ k, IsPieceSupported e (z k) (ε k) (ρ k))
  {F : (Fin 1 → M) → (Fin 1 × Fin 3 → E3) → ℝ} (hF : IsLinearTopForm F) {c : ℝ}
  (hc : IsIntegralOverConfigurations o F c)
include hε hρ1 hρs hρK hF hc

open scoped Classical in
/-- **The pieces along the small diagonal** add up to the integral over configurations of one
point. -/
theorem sum_constant_pieces (he : IsEndParametrisation o e) (hr : r ≤ 1) :
    c = ∑ k ∈ Finset.univ.filter (fun k => ∀ v, z k v = z k 0), placeSign o e (z k 0) *
      ∫ p, pieceWeight e (z k) (ε k) (ρ k) (fun _ => p) *
        F (fun _ => placeMap e (z k 0) p) (fun a =>
          mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z k 0)) p (EuclideanSpace.single a.2 1)) := by
  let κ := {k : ι // ∀ v, z k v = z k 0}
  let z' : κ → Fin 1 → M := fun k _ => z k.1 0
  let ε' : κ → ℝ := fun k => ε k.1
  let ρ' : κ → (Fin 1 → M) → ℝ := fun k x => ρ k.1 fun _ => x 0
  have hplace : ∀ (k : κ) (a : Option (Fin 1)),
      place e (z' k) a = place e (z k.1) (a.map fun _ => 0) := by
    intro k a
    cases a <;> rfl
  have hε' : ∀ k, IsRadius e r (z' k) (ε' k) := fun k =>
    ⟨(hε k.1).pos, (hε k.1).lt_radius,
      fun a ha u hu => by
        rw [hplace] at ha hu ⊢
        exact (hε k.1).mem_target _ ha u hu,
      fun a b hab u hu w hw => by
        rw [hplace k a, hplace k b] at hab ⊢
        rw [hplace k a] at hu
        rw [hplace k b] at hw
        exact (hε k.1).ne_of_place_ne _ _ hab u hu w hw⟩
  have hzero : ∀ k, (¬∀ v, z k v = z k 0) → ∀ y : M, ρ k (fun _ => y) = 0 := by
    intro k hk y
    obtain ⟨v, hv⟩ := not_forall.1 hk
    refine (hρK k).eq_zero ?_
    rintro ⟨w, hw, hwx⟩
    refine (hε k).ne_of_place_ne (some v) (some 0) hv (w v) ?_ (w 0) ?_
      ((congrFun hwx v).trans (congrFun hwx 0).symm)
    · exact mem_closedBall_of_mem_pieceBox hw v
    · exact mem_closedBall_of_mem_pieceBox hw 0
  have hρ1' : ∀ x, ∑ k, ρ' k x = 1 := fun x => by
    rw [← hρ1 fun _ => x 0]
    refine (Finset.sum_subtype (p := fun k => ∀ v, z k v = z k 0)
      (Finset.univ.filter fun k => ∀ v, z k v = z k 0)
      (fun k => by simp) fun k => ρ k fun _ => x 0).symm.trans ?_
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => hzero k (fun h => hk ?_) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  have hK' : ∀ k, IsPieceSupported e (z' k) (ε' k) (ρ' k) := fun k => by
    obtain ⟨K, hKc, hKB, h0⟩ := hρK k.1
    refine ⟨(fun w (_ : Fin 1) => w 0) '' K,
      hKc.image (continuous_pi fun _ => continuous_apply 0), ?_, fun x hx => h0 _ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact mem_pieceBox.2 fun _ => mem_pieceBox.1 (hKB hw) 0
    · rintro ⟨w, hw, hwx⟩
      refine hx ⟨_, ⟨w, hw, rfl⟩, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact congrFun hwx 0
  have hρs' : ∀ k, IsSmoothOnTuples (ρ' k) := fun k {Q} _ _ g q hg =>
    hρs k.1 (fun q _ => g q 0) q fun _ => hg 0
  have hint : ∀ k, IntegrableOn (fun w => ρ' k (pieceMap e (z' k) w) *
      F (pieceMap e (z' k) w) (pieceFrame e (z' k) w)) (pieceBox e (z' k) (ε' k)) := by
    intro k
    have hW := contDiff_pieceWeight he hr (hε' k) (hρs' k) (hK' k)
    obtain ⟨C, hC⟩ := hW.continuous.bounded_above_of_compact_support
      (hasCompactSupport_pieceWeight he hr (hε' k) (hK' k))
    have h := (integrableOn_piece_of_isIntegralOverConfigurations he hr (hε' k) hF hc).bdd_mul
      (c := C) hW.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    refine IntegrableOn.congr_fun (h.const_mul (pieceSign o e (z' k))) (fun w hw => ?_)
      (isOpen_pieceBox _ _ _).measurableSet
    show pieceSign o e (z' k) * (pieceWeight e (z' k) (ε' k) (ρ' k) w * _) = _
    have hs : pieceSign o e (z' k) = placeSign o e (z k.1 0) := Fin.prod_univ_one _
    rw [pieceWeight_of_mem hw, hs]
    linear_combination (ρ' k (pieceMap e (z' k) w) *
      F (pieceMap e (z' k) w) (pieceFrame e (z' k) w)) * placeSign_mul_self (o := o) (e := e)
        (z k.1 0)
  rw [(isIntegralOverConfigurations_iff_sum_pieces he hr hε' hF (fun x _ => hρ1' x)
    (fun k x _ hx => (hK' k).eq_zero hx) hint c).1 hc]
  rw [Finset.sum_subtype (p := fun k => ∀ v, z k v = z k 0)
      (Finset.univ.filter fun k => ∀ v, z k v = z k 0) (fun k => by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : pieceSign o e (z' k) = placeSign o e (z k.1 0) := Fin.prod_univ_one _
  rw [pieceIntegral, hs]
  refine congrArg _ ?_
  refine ((volume_preserving_funUnique (Fin 1) E3).symm.setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) _ _).symm.trans ?_
  have hbox : (MeasurableEquiv.funUnique (Fin 1) E3).symm ⁻¹' pieceBox e (z' k) (ε' k) =
      Metric.ball (placeCentre e (z k.1 0)) (ε k.1) := by
    ext p
    simp [mem_pieceBox, z', ε']
  have hmem : ∀ p, (fun _ => p) ∈ pieceBox e (z k.1) (ε k.1) ↔
      p ∈ Metric.ball (placeCentre e (z k.1 0)) (ε k.1) := fun p => by
    simp [mem_pieceBox, k.2]
  rw [hbox, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.ball (placeCentre e (z k.1 0)) (ε k.1))
    (f := fun p => pieceWeight e (z k.1) (ε k.1) (ρ k.1) (fun _ => p) * _) fun p hp => ?_]
  swap
  · exact mul_eq_zero_of_left (indicator_of_notMem (fun h => hp ((hmem p).1 h)) _) _
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun p hp => ?_
  show _ = pieceWeight e (z k.1) (ε k.1) (ρ k.1) (fun _ => p) * _
  rw [pieceWeight_of_mem ((hmem p).2 hp)]
  refine congrArg₂ (· * ·) (congrArg (ρ k.1) (funext fun v => ?_)) (congrArg₂ F ?_ ?_)
  · show placeMap e (z k.1 0) p = placeMap e (z k.1 v) p
    rw [k.2 v]
  · rfl
  · rfl

end Constant

variable [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] {z : ι → Fin m → M} {ε : ι → ℝ}
  {ρ : ι → (Fin m → M) → ℝ}

open scoped Classical in
/-- **The full faces of all pieces add up to the rate of the graph.** -/
theorem sum_fullFace_pieces (hm : Even m) (hτ : IsStandardAtInfinity o e r τ)
    (hε : ∀ k, IsRadius e r (z k) (ε k)) (hρ1 : ∀ x, ∑ k, ρ k x = 1)
    (hρs : ∀ k, IsSmoothOnTuples (ρ k)) (hρK : ∀ k, IsPieceSupported e (z k) (ε k) (ρ k))
    {B : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
    {D : Diagram (Fin m) Empty} {t c : ℝ}
    (hc : IsIntegralOverConfigurations o (diagonalForm B D t) c) :
    ∑ k ∈ Finset.univ.filter (fun k => ∀ v, z k v = z k 0), pieceSign o e (z k) *
      ∫ p, pieceWeight e (z k) (ε k) (ρ k) (fun _ => p) *
        Real.sign (LinearMap.det ((τ (placeMap e (z k 0) p)).symm.toLinearMap.comp
          (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z k 0)) p).toLinearMap : E3 →ₗ[ℝ] E3)) *
          diagonalValue B D t (placeMap e (z k 0) p) (fun i =>
            mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z k 0)) p (EuclideanSpace.single i 1)) = c := by
  obtain ⟨he, -, hr, -⟩ := id hτ
  rw [sum_constant_pieces hε hρ1 hρs hρK (isLinearTopForm_diagonalForm B D t) hc he hr]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : ∀ v, z k v = z k 0 := (Finset.mem_filter.1 hk).2
  rw [pieceSign_of_constant hm hk', one_mul, ← integral_const_mul]
  have hnull : volume {p : E3 | p ∈ Metric.closedBall (placeCentre e (z k 0)) (ε k) ∧
      placeMap e (z k 0) p = e 0} = 0 := by
    refine measure_mono_null ?_ (measure_singleton (placeCentre e (z k 0)))
    rintro p ⟨hp, hpe⟩
    by_cases hz : z k 0 = e 0
    · refine placeMap_injective he hr (hε k) (a := some 0) hp
        (Metric.mem_closedBall_self (hε k).pos.le) (hpe.trans ?_)
      show e 0 = placeMap e (z k 0) (placeCentre e (z k 0))
      rw [hz, placeMap_infinity, placeCentre_infinity]
    · refine absurd hpe ?_
      have h := (hε k).ne_of_place_ne (some 0) none hz p hp 0 (by
        rw [show place e (z k) none = e 0 from rfl, placeCentre_infinity]
        exact Metric.mem_closedBall_self (hε k).pos.le)
      rwa [show place e (z k) none = e 0 from rfl, placeMap_infinity] at h
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp
  by_cases hmem : (fun _ : Fin m => p) ∈ pieceBox e (z k) (ε k)
  · have hball := mem_closedBall_of_mem_pieceBox hmem 0
    rw [placeSign_eq_sign_det hτ (hε k) 0 hball fun h => hp ⟨hball, h⟩]
    simp only [diagonalForm]
    ring
  · simp [pieceWeight, indicator_of_notMem hmem]

end Manifold3.KKT

end
