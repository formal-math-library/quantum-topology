/-
Multiples of a section of a vector bundle with transverse zeros.
-/
import Canon.Lemmas.Manifold.BundleMapDerivative
import Canon.Manifold.Intersection

/-!
# Multiples of a section with transverse zeros

## Main results

* `Manifold.surjective_sumDeriv_section_iff`: transverse zeros, by the derivative of the fibre
  coordinate.
* `Manifold.surjective_sumDeriv_smul_section`: multiples of a section with a transverse zero.
* `Manifold.surjective_sumDeriv_sheet`: maps given by multiples of such a section.
-/

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {F EB : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup EB]
  [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- The derivative of a multiple of a section. -/
theorem hasMFDerivAt_smul_section {s : ∀ b, V b} {b : B} {a : EB →L[ℝ] F}
    (ha : HasMFDerivAt IB 𝓘(ℝ, F) (fun x => (trivializationAt F V b ⟨x, s x⟩).2) b a) (t : ℝ) :
    HasMFDerivAt IB (IB.prod 𝓘(ℝ, F)) (fun x => (⟨x, t • s x⟩ : TotalSpace F V)) b
      ((ContinuousLinearMap.id ℝ EB).prod (t • a)) := by
  refine hasMFDerivAt_totalSpace (hasMFDerivAt_id b) ((ha.const_smul t).congr_of_eventuallyEq ?_)
  filter_upwards [(trivializationAt F V b).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' b)] with x hx
  exact ((trivializationAt F V b).linear ℝ hx).map_smul t (s x)

/-- The derivative of the zero section. -/
theorem hasMFDerivAt_zero_section (b : B) : HasMFDerivAt IB (IB.prod 𝓘(ℝ, F))
    (fun x => (⟨x, 0⟩ : TotalSpace F V)) b ((ContinuousLinearMap.id ℝ EB).prod 0) := by
  refine hasMFDerivAt_totalSpace (hasMFDerivAt_id b)
    ((hasMFDerivAt_const (0 : F) b).congr_of_eventuallyEq ?_)
  filter_upwards [(trivializationAt F V b).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' b)] with x hx
  exact ((trivializationAt F V b).linear ℝ hx).map_zero

/-- The multiples of a smooth section depend smoothly on the factor. -/
theorem contMDiffAt_smul_section {n : WithTop ℕ∞} {s : ∀ b, V b} {t : ℝ} {b : B}
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun x => (⟨x, s x⟩ : TotalSpace F V)) b) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod IB) (IB.prod 𝓘(ℝ, F)) n
      (fun p : ℝ × B => (⟨p.2, p.1 • s p.2⟩ : TotalSpace F V)) (t, b) := by
  refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_snd, ?_⟩
  refine (contMDiffAt_fst.smul (((contMDiffAt_section b).1 hs).comp (t, b)
    contMDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((trivializationAt F V b).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' b))] with p hp
  exact ((trivializationAt F V b).linear ℝ hp).map_smul p.1 (s p.2)

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW] {HW : Type*} [TopologicalSpace HW]
  {IW : ModelWithCorners ℝ EW HW} {W : Type*} [TopologicalSpace W] [ChartedSpace HW W]

/-- The zero of a section is transverse exactly if the derivative of its fibre coordinate there is
surjective. -/
theorem surjective_sumDeriv_section_iff {s : ∀ b, V b} {b : B} {a : EB →L[ℝ] F}
    (ha : HasMFDerivAt IB 𝓘(ℝ, F) (fun x => (trivializationAt F V b ⟨x, s x⟩).2) b a) :
    Surjective (sumDeriv IB IB (IB.prod 𝓘(ℝ, F))
      (fun x => (⟨x, s x⟩ : TotalSpace F V)) (fun x => ⟨x, 0⟩) b b) ↔ Surjective a := by
  have h1 : HasMFDerivAt IB (IB.prod 𝓘(ℝ, F)) (fun x => (⟨x, s x⟩ : TotalSpace F V)) b
      ((ContinuousLinearMap.id ℝ EB).prod a) := hasMFDerivAt_totalSpace (hasMFDerivAt_id b) ha
  have h2 (w w' : EB) : sumDeriv IB IB (IB.prod 𝓘(ℝ, F)) (fun x => (⟨x, s x⟩ : TotalSpace F V))
      (fun x => ⟨x, 0⟩) b b (w, w') = (w + w', a w) :=
    (congrArg₂ (fun v w : EB × F => v + w) (DFunLike.congr_fun h1.mfderiv w)
      (DFunLike.congr_fun (hasMFDerivAt_zero_section b).mfderiv w')).trans
        (Prod.ext rfl (add_zero (a w)))
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · obtain ⟨⟨w, w'⟩, hw⟩ := h (0, v)
    exact ⟨w, congrArg Prod.snd ((h2 w w').symm.trans hw)⟩
  · rintro ⟨v, y⟩
    obtain ⟨w, rfl⟩ := h y
    exact ⟨(w, v - w), (h2 w (v - w)).trans (Prod.ext (add_sub_cancel w v) rfl)⟩

/-- A map of the total space of a vector bundle that is a submersion at a transverse zero of a
section makes its multiples transverse to the zero section there. -/
theorem surjective_sumDeriv_smul_section {s : ∀ b, V b} {b : B} (h0 : s b = 0)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun x => (⟨x, s x⟩ : TotalSpace F V)) b)
    (ht : Surjective (sumDeriv IB IB (IB.prod 𝓘(ℝ, F))
      (fun x => (⟨x, s x⟩ : TotalSpace F V)) (fun x => ⟨x, 0⟩) b b))
    {Φ : TotalSpace F V → N} (hΦ : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) IN Φ ⟨b, 0⟩)
    (hΦ' : Surjective (mfderiv (IB.prod 𝓘(ℝ, F)) IN Φ ⟨b, 0⟩)) {t : ℝ} (ht' : t ≠ 0) :
    Surjective (sumDeriv IB IB IN (fun x => Φ ⟨x, t • s x⟩) (fun x => Φ ⟨x, 0⟩) b b) := by
  obtain ⟨a, ha⟩ : ∃ a : EB →L[ℝ] F,
      HasMFDerivAt IB 𝓘(ℝ, F) (fun x => (trivializationAt F V b ⟨x, s x⟩).2) b a :=
    ⟨_, ((mdifferentiableAt_section IB s).1 hs).hasMFDerivAt⟩
  let D : EB × F →L[ℝ] EN := mfderiv (IB.prod 𝓘(ℝ, F)) IN Φ ⟨b, 0⟩
  have h1 : HasMFDerivAt IB IN (fun x => Φ ⟨x, t • s x⟩) b
      (D.comp ((ContinuousLinearMap.id ℝ EB).prod (t • a))) := by
    have e : (⟨b, t • s b⟩ : TotalSpace F V) = ⟨b, 0⟩ := by rw [h0, smul_zero]
    have h : HasMFDerivAt (IB.prod 𝓘(ℝ, F)) IN Φ ⟨b, t • s b⟩ D := by
      rw [e]
      exact hΦ.hasMFDerivAt
    exact h.comp b (hasMFDerivAt_smul_section ha t)
  have h2 : HasMFDerivAt IB IN (fun x => Φ ⟨x, 0⟩) b
      (D.comp ((ContinuousLinearMap.id ℝ EB).prod 0)) :=
    hΦ.hasMFDerivAt.comp b (hasMFDerivAt_zero_section b)
  have hsa : Surjective a := (surjective_sumDeriv_section_iff ha).1 ht
  intro y
  obtain ⟨⟨v, w⟩, hvw⟩ := hΦ' y
  obtain ⟨u, hu⟩ := hsa (t⁻¹ • w)
  refine ⟨(u, v - u), ?_⟩
  refine (congrArg₂ (fun v w : EN => v + w) (DFunLike.congr_fun h1.mfderiv u)
    (DFunLike.congr_fun h2.mfderiv (v - u))).trans ?_
  refine (map_add D (u, (t • a) u) (v - u, 0)).symm.trans (Eq.trans (congrArg D ?_) hvw)
  simp [hu, smul_smul, ht']

/-- **Sheets along multiples of a section**: let a map of a manifold be given, near a point, by the
multiples of a section with a transverse zero, over coordinates which are a submersion.  Where the
multiple is not the zeroth one it is transverse to the zero section. -/
theorem surjective_sumDeriv_sheet {s : ∀ b, V b} {b : B} (h0 : s b = 0)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) 1 (fun x => (⟨x, s x⟩ : TotalSpace F V)) b)
    (ht : Surjective (sumDeriv IB IB (IB.prod 𝓘(ℝ, F))
      (fun x => (⟨x, s x⟩ : TotalSpace F V)) (fun x => ⟨x, 0⟩) b b))
    {Φ : TotalSpace F V → N} (hΦ : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) IN Φ ⟨b, 0⟩)
    (hΦ' : Surjective (mfderiv (IB.prod 𝓘(ℝ, F)) IN Φ ⟨b, 0⟩)) {τ : W → ℝ} {q : W → B} {w : W}
    (hq : q w = b) (hτ : τ w ≠ 0)
    (hk : MDifferentiableAt IW (𝓘(ℝ, ℝ).prod IB) (fun w => (τ w, q w)) w)
    (hk' : Surjective (mfderiv IW (𝓘(ℝ, ℝ).prod IB) (fun w => (τ w, q w)) w)) :
    Surjective (sumDeriv IW IB IN (fun w => Φ ⟨q w, τ w • s (q w)⟩) (fun x => Φ ⟨x, 0⟩) w b) := by
  subst hq
  have e : (⟨q w, τ w • s (q w)⟩ : TotalSpace F V) = ⟨q w, 0⟩ := by rw [h0, smul_zero]
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod IB) IN
      (fun p : ℝ × B => Φ ⟨p.2, p.1 • s p.2⟩) (τ w, q w) :=
    MDifferentiableAt.comp (τ w, q w) (g := Φ) (e ▸ hΦ)
      ((contMDiffAt_smul_section hs).mdifferentiableAt one_ne_zero)
  have h2 := h1.hasMFDerivAt.comp (q w)
    ((hasMFDerivAt_const (τ w) (q w)).prodMk (hasMFDerivAt_id (I := IB) (q w)))
  intro y
  obtain ⟨⟨u, v⟩, huv⟩ := surjective_sumDeriv_smul_section h0 (hs.mdifferentiableAt one_ne_zero) ht
    hΦ hΦ' hτ y
  obtain ⟨z, hz⟩ := hk' ((0 : ℝ), u)
  refine ⟨(z, v), Eq.trans (congrArg
    (fun x : EN => x + (show EN from mfderiv IB IN (fun x => Φ ⟨x, 0⟩) (q w) v)) ?_) huv⟩
  refine (DFunLike.congr_fun (mfderiv_comp w h1 hk) z).trans (Eq.trans ?_
    (DFunLike.congr_fun h2.mfderiv u).symm)
  exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod IB) IN (fun p : ℝ × B => Φ ⟨p.2, p.1 • s p.2⟩)
    (τ w, q w)) hz

end Manifold
