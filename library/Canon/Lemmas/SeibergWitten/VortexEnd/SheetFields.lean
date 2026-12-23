/-
The fields of a solution near an end of a holomorphic curve as smooth fields on the manifold.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeSlow

/-!
# Fields near an end

A solution of the Seiberg-Witten equations in a tube near an end of a holomorphic curve, the planes
along the sheets and the distance from them are periodic functions of the time of the orbit. So they
are the restrictions of smooth fields on the manifold.

## Main results

* `SeibergWitten.VortexEnd.exists_contMDiff_comp_tube`: periodic functions on an end of a tube.
* `SeibergWitten.VortexEnd.IsSheets.exists_isSheetField`: the fields of a solution.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ ν ς ρ k S S' ε d : ℝ} {m : ℕ}
  {a : Fin m → ℂ → ℂ}

/-- Fields on an end of a tube agree with smooth fields on smaller parts. -/
theorem exists_contMDiff_eq_of_tube
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (hd : d < T.radius)
    (hS : S < S') {f : ℝ → Y → W} (hf : ∀ s p, S < ς * s → ‖p.2‖ < T.radius →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun q : ℝ × Y => f q.1 q.2) (s, T p)) :
    ∃ F : ℝ → Y → W, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun q : ℝ × Y => F q.1 q.2) ∧
      ∀ s p, S' < ς * s → ‖p.2‖ < d → F s (T p) = f s (T p) := by
  obtain ⟨K, hK, hK1, hK2⟩ := T.exists_isCompact hd
  have hU : IsOpen {q : ℝ × Y | S < ς * q.1 ∧ q.2 ∈ T.image T.radius} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      ((T.isOpen_image he le_rfl).preimage continuous_snd)
  have hC : IsClosed {q : ℝ × Y | S' ≤ ς * q.1 ∧ q.2 ∈ K} :=
    (isClosed_le continuous_const (continuous_const.mul continuous_fst)).inter
      (hK.isClosed.preimage continuous_snd)
  obtain ⟨F, hF, hF'⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) hC (f := fun q : ℝ × Y => f q.1 q.2) fun q hq =>
      ⟨_, hU.mem_nhds ⟨hS.trans_le hq.1, hK1 hq.2⟩, fun q : ℝ × Y => f q.1 q.2, fun x hx => by
        obtain ⟨h1, p, hp, h2⟩ := hx
        have h3 := hf x.1 p h1 hp
        rw [h2] at h3
        exact h3.contMDiffWithinAt, fun _ _ => rfl⟩
  exact ⟨fun s y => F (s, y), hF, fun s p hs hp => hF' (x := (s, T p)) ⟨hs.le, hK2 p hp.le⟩⟩

/-- Periodic functions on an end of a tube agree with smooth fields on smaller parts. -/
theorem exists_contMDiff_comp_tube
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (hd : d < T.radius)
    (hS : S < S') {f : ℝ × ℝ × ℂ → W} (hf : ∀ q : ℝ × ℝ × ℂ, S < ς * q.1 → ContDiffAt ℝ ∞ f q)
    (hper : ∀ s, S < ς * s → ∀ t z, f (s, t + T.period, z) = f (s, t, z)) :
    ∃ F : ℝ → Y → W, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun q : ℝ × Y => F q.1 q.2) ∧
      ∀ s p, S' < ς * s → ‖p.2‖ < d → F s (T p) = f (s, p) := by
  have h1 (s : ℝ) (p : ℝ × ℂ) (hs : S < ς * s) (hp : ‖p.2‖ < T.radius) :
      T.extend (fun p => f (s, p)) (T p) = f (s, p) := T.extend_apply (hper s hs) hp
  obtain ⟨F, hF, hF'⟩ := exists_contMDiff_eq_of_tube he hd hS (f := fun s =>
    T.extend fun p => f (s, p)) fun s p hs hp => contMDiffAt_path_of_tube (he := he) T (q := (s, p))
      (f := fun s => T.extend fun p => f (s, p)) hp ((hf (s, p) hs).congr_of_eventuallyEq (by
        filter_upwards [((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
          (isOpen_lt continuous_snd.snd.norm continuous_const)).mem_nhds
            (⟨hs, hp⟩ : (s, p) ∈ {q : ℝ × ℝ × ℂ | S < ς * q.1} ∩ {q | ‖q.2.2‖ < T.radius})]
          with q hq using h1 q.1 q.2 hq.1 hq.2))
  exact ⟨F, hF, fun s p hs hp => (hF' s p hs hp).trans (h1 s p (hS.trans hs) (hp.trans hd))⟩

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The planes along the sheets, and the distance from them, as functions on the tube. -/
theorem IsSheets.sheetSlope_endPoint_add {T : LinearTube e} (hς : ς = 1 ∨ ς = -1)
    (ha : IsSheets T.period (ς * ν * T.period) S a) {s : ℝ} (hs : S < ς * s) (t : ℝ) (z : ℂ) :
    tubePlane ρ (fun i b => a i (ς * b)) ν s (t + T.period, z) =
        tubePlane ρ (fun i b => a i (ς * b)) ν s (t, z) ∧
      sheetDistance ρ a (endPoint ν ς s (t + T.period, z)).1 (endPoint ν ς s (t + T.period, z)).2 =
        sheetDistance ρ a (endPoint ν ς s (t, z)).1 (endPoint ν ς s (t, z)).2 := by
  obtain ⟨h1, h2⟩ : exp (ν * (t + T.period : ℝ) * I) * sheetSlope ρ a
        (endPoint ν ς s (t + T.period, z)).1 (endPoint ν ς s (t + T.period, z)).2 =
      exp (ν * t * I) * sheetSlope ρ a (endPoint ν ς s (t, z)).1 (endPoint ν ς s (t, z)).2 ∧
        sheetDistance ρ a (endPoint ν ς s (t + T.period, z)).1
            (endPoint ν ς s (t + T.period, z)).2 =
          sheetDistance ρ a (endPoint ν ς s (t, z)).1 (endPoint ν ς s (t, z)).2 := by
    have hre (p : ℝ × ℂ) : S < (endPoint ν ς s p).1.re := by simpa [endPoint] using hs
    rcases hς with rfl | rfl
    · obtain ⟨h3, h4⟩ := ha.sheetSlope_add ρ (hre (t, z)) (endPoint ν 1 s (t, z)).2
      have h5 : endPoint ν 1 s (t + T.period, z) = ((endPoint ν 1 s (t, z)).1 + T.period * I,
          exp (-((1 * ν * T.period : ℝ) * I)) * (endPoint ν 1 s (t, z)).2) := by
        refine Prod.ext (Complex.ext (by simp [endPoint]) (by simp [endPoint])) ?_
        simp only [endPoint]
        rw [← mul_assoc, ← exp_add]
        push_cast
        ring_nf
      rw [h5, h3, h4, ← mul_assoc, ← exp_add]
      refine ⟨?_, rfl⟩
      push_cast
      ring_nf
    · obtain ⟨h3, h4⟩ := ha.sheetSlope_add ρ (hre (t + T.period, z))
        (endPoint ν (-1) s (t + T.period, z)).2
      have h5 : endPoint ν (-1) s (t, z) = ((endPoint ν (-1) s (t + T.period, z)).1 + T.period * I,
          exp (-((-1 * ν * T.period : ℝ) * I)) * (endPoint ν (-1) s (t + T.period, z)).2) := by
        refine Prod.ext (Complex.ext (by simp [endPoint]) (by simp [endPoint])) ?_
        simp only [endPoint]
        rw [← mul_assoc, ← exp_add]
        push_cast
        ring_nf
      rw [h5, h3, h4, ← mul_assoc, ← exp_add]
      refine ⟨?_, rfl⟩
      push_cast
      ring_nf
  refine ⟨?_, h2⟩
  have h3 (t : ℝ) : ς * (endPoint ν ς s (t, z)).1.im = t := by
    rcases hς with rfl | rfl <;> simp [endPoint]
  rw [tubePlane_eq hς, tubePlane_eq hς, h3, h3, ofReal_mul, ofReal_mul, mul_left_comm, h1,
    mul_left_comm]

/-- **The fields of a solution near an end** are the restrictions of smooth fields. -/
theorem IsSheets.exists_isSheetField (ha : IsSheets T.period (ς * ν * T.period) S a)
    (hT : T.IsAdapted he u v b₀) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hς : ς = 1 ∨ ς = -1) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hk : exp (k * T.period * I) = exp (m * ν * T.period * I)) {g : ℂ → ℂ → ℝ}
    (hg : IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g)
    (hgv : IsEndVortex κ ρ S (sheetPolynomial ρ a) g) (hd : d < T.radius) (hS : S < S') :
    ∃ (n : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun q : ℝ × Y => n q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × Y => w q.1 q.2) ∧
      ∀ s p, S' < ς * s → ‖p.2‖ < d → IsSheetField T κ ν ς k ρ a g n A φ w s p := by
  obtain ⟨A₀, φ₀, h1⟩ := ha.exists_solution hT hn hν hκ hς hk hg hgv (θ := fun _ _ => 0)
    contMDiff_const
  have hre (q : ℝ × ℝ × ℂ) : (endPoint ν ς q.1 q.2).1.re = ς * q.1 := by simp [endPoint]
  have hj : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => endPoint ν ς q.1 q.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (⟨q.1, q.2.1⟩ : ℂ) :=
      equivRealProdCLM.symm.contDiff.comp (contDiff_fst.prodMk contDiff_snd.fst)
    exact (contDiff_const.mul h2).prodMk ((((contDiff_const.mul
      (ofRealCLM.contDiff.comp contDiff_snd.fst)).mul contDiff_const).neg.cexp).mul
        contDiff_snd.snd)
  have hU {q : ℝ × ℝ × ℂ} (hq : S < ς * q.1) :
      {c : ℂ × ℂ | S < c.1.re} ∈ 𝓝 (endPoint ν ς q.1 q.2) := (isOpen_end S).mem_nhds (by
        show S < _
        rwa [hre])
  have hN (q : ℝ × ℝ × ℂ) (hq : S < ς * q.1) :
      ContDiffAt ℝ ∞ (fun q => tubePlane ρ (fun i b => a i (ς * b)) ν q.1 q.2) q := by
    have h2 := ContDiffAt.comp (g := fun c : ℂ × ℂ => sheetSlope ρ a c.1 c.2) q
      ((ha.contDiffOn_sheetSlope hρ).contDiffAt (hU hq)) hj.contDiffAt
    simp only [tubePlane_eq hς]
    exact contDiff_slopePlane.contDiffAt.comp q (((((ofRealCLM.contDiff.comp (contDiff_const.mul
      (contDiff_const.mul (imCLM.contDiff.comp (contDiff_fst.comp hj))))).mul
        contDiff_const).cexp).contDiffAt).mul (contDiffAt_const.mul h2))
  obtain ⟨A, hA, hA'⟩ := exists_contMDiff_eq_of_tube he hd hS (f := A₀)
    fun s p hs hp => (h1 s p hs hp).2.2.1
  obtain ⟨φ, hφ, hφ'⟩ := exists_contMDiff_eq_of_tube he hd hS (f := φ₀)
    fun s p hs hp => (h1 s p hs hp).2.2.2.1
  obtain ⟨n, hn, hn'⟩ := exists_contMDiff_comp_tube he hd hS
    (f := fun q => tubePlane ρ (fun i b => a i (ς * b)) ν q.1 q.2) hN
      fun s hs t z => (ha.sheetSlope_endPoint_add hς hs t z).1
  obtain ⟨w, hw, hw'⟩ := exists_contMDiff_comp_tube he hd hS
    (f := fun q => sheetDistance ρ a (endPoint ν ς q.1 q.2).1 (endPoint ν ς q.1 q.2).2)
      (fun q hq => ContDiffAt.comp (g := fun c : ℂ × ℂ => sheetDistance ρ a c.1 c.2) q
        ((ha.contDiffOn_sheetDistance hρ).1.contDiffAt (hU hq)) hj.contDiffAt)
      fun s hs t z => (ha.sheetSlope_endPoint_add hς hs t z).2
  refine ⟨n, A, φ, w, hn, hA, hφ, hw, fun s p hs hp => ?_⟩
  have h4 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), S' < ς * q.1 ∧ ‖q.2.2‖ < d :=
    ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      (isOpen_lt continuous_snd.snd.norm continuous_const)).mem_nhds ⟨hs, hp⟩
  filter_upwards [h4] with q hq
  obtain ⟨h5, h6, -⟩ := h1 q.1 q.2 (hS.trans hq.1) (hq.2.trans hd)
  refine ⟨?_, ?_, hn' q.1 q.2 hq.1 hq.2, hw' q.1 q.2 hq.1 hq.2⟩
  · rw [hA' q.1 q.2 hq.1 hq.2, h5]
    simp [pathGradient, VortexSurface.pathDeriv, frameDeriv_fun_const]
  · rw [hφ' q.1 q.2 hq.1 hq.2, h6]
    simp [spinorSMul]

end SeibergWitten.VortexEnd
