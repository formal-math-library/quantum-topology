/-
Surgeries on knots that correspond under an embedding of an open set.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery

/-!
# Transfer of a surgery along an embedding

An embedding `ι` of an open set `W` of an oriented manifold carries a knot in `W` and a tube
inside `W` to another knot and tube.  Surgeries with the same coefficients along the two then share
the part over `W`: the images of the points of `W` off the knot and the new core.

## Main results

* `Manifold3.CableSurgery.exists_transfer`
* `Manifold3.CableSurgery.isLocalDiffeomorphAt_of_preservesAt`: the maps of a surgery are local
  diffeomorphisms.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold3.CableSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- A smooth map that preserves orientation on an open set is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_preservesAt {g : Y → M} {U : Set Y} (hU : IsOpen U)
    (hg : ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ oY.PreservesAt oM g y) {y : Y} (hy : y ∈ U) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_
    (SurgeryData.bijective_mfderiv_of_preservesAt (hg y hy).2)
  filter_upwards [hU.mem_nhds hy] with z hz using (hg z hz).1

variable [T2Space Y] [T2Space M] [T2Space M'] {L L' : Knot.Link (𝓡 3) Y 1} {τ : Knot.Tube L} {τ' : Knot.Tube L'}
  {g : Y → M} {k : ℝ × ℂ → M} {g' : Y → M'} {k' : ℝ × ℂ → M'} {p q r s : ℤ}

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ M'] [T2Space Y] [T2Space M] in
/-- The new core of a surgery has period `2π`. -/
theorem core_periodic (hks' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k')
    (hgl' : ∀ t u θ : ℝ, g' (τ' 0 ((q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
        k' (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) (t : ℝ) (m : ℤ) :
    k' (t + m * (2 * Real.pi), 0) = k' (t, 0) := by
  have hc : ∀ t₀ : ℝ, Continuous fun w : ℂ => k' (t₀, w) := fun t₀ =>
    hks'.continuous.comp (continuous_const.prodMk continuous_id)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (hc _) (hc _)
    fun w hw => ?_) (0 : ℂ)
  obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
  show k' (_, _) = k' (_, _)
  rw [← hgl', ← hgl']
  congr 1
  rw [show (q : ℝ) * θ + (s : ℝ) * (t + m * (2 * Real.pi)) =
    ((q : ℝ) * θ + (s : ℝ) * t) + ((s * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    τ'.periodic_int]
  congr 2
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨r * m, ?_⟩
  push_cast
  ring

omit [IsManifold (𝓡 3) ∞ Y] in
/-- An embedding that carries the tube of one knot to that of another carries the complement to
the complement. -/
theorem mem_complement_iff_of_comp {ι : Y → Y} {W : Set Y} (hιi : InjOn ι W)
    (hmem : ∀ z, τ 0 z ∈ W) (hcomp : ∀ z, ι (τ 0 z) = τ' 0 z) {x : Y} (hx : x ∈ W) :
    ι x ∈ L'.complement ↔ x ∈ L.complement := by
  simp only [Knot.Link.mem_complement]
  refine forall₂_congr fun i t => ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [← τ'.core 0 t, ← τ.core 0 t, ← hcomp]
  exact not_congr ⟨fun e => hιi (hmem _) hx e, congrArg ι⟩

/-- **Transfer of a surgery along an embedding.** -/
theorem exists_transfer {ι : Y → Y} {W : Set Y} (hW : IsOpen W)
    (hι : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι x ∧ oY.PreservesAt oY ι x)
    (hιi : InjOn ι W) (hmem : ∀ z, τ 0 z ∈ W) (hcomp : ∀ z, ι (τ 0 z) = τ' 0 z)
    (hg : ∀ y ∈ L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ oY.PreservesAt oM g y)
    (hgi : InjOn g (L.complement : Set Y)) (hks : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k)
    (hko : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM k)
    (hgl : ∀ t u θ : ℝ, g (τ 0 ((q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
        k (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hki : ∀ t t' : ℝ, k (t, 0) = k (t', 0) → ∃ m : ℤ, t - t' = m * (2 * Real.pi))
    (hav : ∀ t, ∀ y ∈ L.complement, g y ≠ k (t, 0))
    (hg' : ∀ y ∈ L'.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g' y ∧ oY.PreservesAt oM' g' y)
    (hgi' : InjOn g' (L'.complement : Set Y)) (hks' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k')
    (hko' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM' k')
    (hgl' : ∀ t u θ : ℝ, g' (τ' 0 ((q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
        k' (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hki' : ∀ t t' : ℝ, k' (t, 0) = k' (t', 0) → ∃ m : ℤ, t - t' = m * (2 * Real.pi))
    (hav' : ∀ t, ∀ y ∈ L'.complement, g' y ≠ k' (t, 0)) :
    ∃ Φ : M → M', (∀ y ∈ W, y ∈ L.complement → Φ (g y) = g' (ι y)) ∧
      (∀ t, Φ (k (t, 0)) = k' (t, 0)) ∧
      (∀ m ∈ g '' (W ∩ L.complement) ∪ range (fun t => k (t, 0)),
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ m ∧ oM.PreservesAt oM' Φ m) ∧
      InjOn Φ (g '' (W ∩ L.complement) ∪ range (fun t => k (t, 0))) := by
  classical
  have hιc : ∀ x ∈ W, (ι x ∈ L'.complement ↔ x ∈ L.complement) := fun x hx =>
    mem_complement_iff_of_comp hιi hmem hcomp hx
  have : Nonempty Y := ⟨τ 0 (0, 0)⟩
  set Φ : M → M' := fun m =>
    if h : ∃ t, k (t, 0) = m then k' (h.choose, 0)
    else g' (ι (Function.invFunOn g (L.complement : Set Y) m))
  have hΦg : ∀ y ∈ W, y ∈ L.complement → Φ (g y) = g' (ι y) := fun y _ hy => by
    have h : ¬∃ t, k (t, 0) = g y := fun ⟨t, e⟩ => hav t y hy e.symm
    simp only [Φ, dif_neg h]
    rw [hgi.leftInvOn_invFunOn (show y ∈ (L.complement : Set Y) from hy)]
  have hΦk : ∀ t, Φ (k (t, 0)) = k' (t, 0) := fun t => by
    have h : ∃ t', k (t', 0) = k (t, 0) := ⟨t, rfl⟩
    simp only [Φ, dif_pos h]
    obtain ⟨m, hm⟩ := hki _ _ h.choose_spec
    rw [show h.choose = t + m * (2 * Real.pi) by linarith, core_periodic hks' hgl']
  have hΦkz : ∀ z, Φ (k z) = k' z := by
    rintro ⟨t, w⟩
    rcases eq_or_ne w 0 with rfl | hw
    · exact hΦk t
    obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
    rw [← hgl, ← hgl', ← hcomp, hΦg _ (hmem _) (τ.mem_complement 0 _ (Complex.exp_ne_zero _))]
  refine ⟨Φ, hΦg, hΦk, ?_, ?_⟩
  · rintro m (⟨y, ⟨hyW, hy⟩, rfl⟩ | ⟨t, rfl⟩)
    · have h1 := isLocalDiffeomorphAt_of_preservesAt L.complement.isOpen hg hy
      have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g' ∘ ι) y :=
        (hι y hyW).1.comp (K := 𝓡 3) (P := M')
          (isLocalDiffeomorphAt_of_preservesAt L'.complement.isOpen hg' ((hιc y hyW).2 hy))
      have hev : (fun x => Φ (g x)) =ᶠ[𝓝 y] g' ∘ ι := by
        filter_upwards [(hW.inter L.complement.isOpen).mem_nhds ⟨hyW, hy⟩] with x hx
          using hΦg x hx.1 hx.2
      have hd := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1 h2 hev
      refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (hg y hy).2 ?_
        (hd.contMDiffAt.mdifferentiableAt (by simp)) (h1.contMDiffAt.mdifferentiableAt (by simp))⟩
      exact ((hg' _ ((hιc y hyW).2 hy)).2.comp (hι y hyW).2
        ((hg' _ ((hιc y hyW).2 hy)).1.mdifferentiableAt (by simp))
        ((hι y hyW).1.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm
    · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k (t, 0) :=
        Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hks.contMDiffAt)
          (SurgeryData.bijective_mfderiv_of_preservesAt (hko (t, 0)))
      have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k' (t, 0) :=
        Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hks'.contMDiffAt)
          (SurgeryData.bijective_mfderiv_of_preservesAt (hko' (t, 0)))
      have hd := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1 h2
        (Eventually.of_forall hΦkz)
      refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (hko (t, 0)) ?_
        (hd.contMDiffAt.mdifferentiableAt (by simp)) (h1.contMDiffAt.mdifferentiableAt (by simp))⟩
      rw [show Φ ∘ k = k' from funext hΦkz]
      exact hko' (t, 0)
  · rintro a (⟨y, ⟨hyW, hy⟩, rfl⟩ | ⟨t, rfl⟩) b (⟨y', ⟨hyW', hy'⟩, rfl⟩ | ⟨t', rfl⟩) h
    · rw [hΦg y hyW hy, hΦg y' hyW' hy'] at h
      rw [hιi hyW hyW' (hgi' ((hιc y hyW).2 hy) ((hιc y' hyW').2 hy') h)]
    · rw [hΦg y hyW hy, hΦk] at h
      exact absurd h (hav' t' _ ((hιc y hyW).2 hy))
    · rw [hΦg y' hyW' hy', hΦk] at h
      exact absurd h.symm (hav' t _ ((hιc y' hyW').2 hy'))
    · rw [hΦk, hΦk] at h
      obtain ⟨m, hm⟩ := hki' _ _ h
      show k (t, 0) = k (t', 0)
      rw [show t = t' + m * (2 * Real.pi) by linarith]
      exact core_periodic hks hgl t' m

end Manifold3.CableSurgery

end
