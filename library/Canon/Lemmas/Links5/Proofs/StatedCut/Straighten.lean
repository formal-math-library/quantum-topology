/-
Straightened bands run along the same framed curves.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Skein.Wall.ExactVertical

/-!
# Straightened bands along framed curves

Bands along a tangle of framed curves still run along it when they are made more upright over a part
of the surface.

## Main results

* `Links5.isAlong_verticalizeBy`: straightened bands.
-/

open Set Canon
open Canon.Skein (FramedPoint IsTangleBand arcVelocity thickeningModel)
open Skein.KRel (verticalizeBy verticalizeBy_core)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

/-- A vector whose horizontal part is shrunk in two stages. -/
theorem isBeside_shrink {u v : EuclideanSpace ℝ (Fin 2) × ℝ} {l k : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Icc (0 : ℝ) 1) (h : IsBeside u v (l • v.1, v.2))
    (h' : ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![u, ((1 - r * k) • l • v.1, v.2)]) :
    IsBeside u v ((1 - k) • l • v.1, v.2) := by
  intro φ hφ
  have e : ∀ ψ c : ℝ, (1 - ψ) • v + ψ • (c • v.1, v.2) = ((1 - ψ + ψ * c) • v.1, v.2) := fun ψ c =>
    Prod.ext (by simp [add_smul, mul_smul]) (by simp; ring)
  rw [smul_smul, e]
  set m := 1 - φ + φ * ((1 - k) * l) with hm
  have hkl : (1 - k) * l ≤ l := by nlinarith [hk.1, hl.1]
  have hm1 : m ≤ 1 := by nlinarith [hφ.1, hl.2, hkl]
  have hm0 : (1 - k) * l ≤ m := by nlinarith [hφ.2, hl.2, hkl]
  rcases le_or_gt l m with hlm | hlm
  · obtain ⟨ψ, hψ, he⟩ : ∃ ψ ∈ Icc (0 : ℝ) 1, 1 - ψ + ψ * l = m := by
      rcases hl.2.lt_or_eq with h1 | rfl
      · refine ⟨(1 - m) / (1 - l), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
        have : 1 - l ≠ 0 := by linarith
        field_simp
        ring
      · exact ⟨0, by simp, by linarith⟩
    rw [← he, ← e]
    exact h ψ hψ
  · have hl0 : 0 < l := lt_of_le_of_ne hl.1 fun h0 => by
      rw [← h0] at hlm hm0
      linarith
    have hk0 : 0 < k := lt_of_le_of_ne hk.1 fun h0 => by
      rw [← h0] at hm0
      linarith
    have he : (1 - (1 - m / l) / k * k) * l = m := by
      field_simp
      ring
    rw [← he, mul_smul]
    refine h' _ ⟨div_nonneg (sub_nonneg.2 ((div_le_one hl0).2 hlm.le)) hk0.le,
      (div_le_one hk0).2 ?_⟩
    rw [sub_le_comm, le_div_iff₀ hl0]
    exact hm0

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- Straightening a band makes its width more upright. -/
theorem bandWidth_verticalizeBy {θ : F → ℝ} {r : ℝ} {b : ℝ × ℝ → F × ℝ} {t : ℝ}
    (hb : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => b (t, s)) 0) :
    bandWidth (verticalizeBy θ r b) t =
      ((1 - r * θ (b (t, 0)).1) • (bandWidth b t).1, (bandWidth b t).2) := by
  set l := 1 - r * θ (b (t, 0)).1
  have h1 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun s => (b (t, s)).1) 0 :=
    mdifferentiableAt_fst.comp (0 : ℝ) hb
  have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun s => (b (t, s)).2) 0 :=
    mdifferentiableAt_snd.comp (0 : ℝ) hb
  have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => l * s) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight l) := by
    have h : HasDerivAt (fun s : ℝ => l * s) l 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul l
    exact h.hasFDerivAt.hasMFDerivAt
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun s => (b (t, s)).1) 0
  have hD : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) (fun s => (b (t, s)).1) (l * 0) D := by
    rw [mul_zero]
    exact h1.hasMFDerivAt
  have h3 := (hD.comp (0 : ℝ) hl).prodMk h2.hasMFDerivAt
  have e : bandWidth b t = (D 1, mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => (b (t, s)).2) 0 (1 : ℝ)) :=
    DFunLike.congr_fun (h1.hasMFDerivAt.prodMk h2.hasMFDerivAt).mfderiv (1 : ℝ)
  rw [e]
  refine (DFunLike.congr_fun h3.mfderiv (1 : ℝ)).trans (Prod.ext ?_ rfl)
  show D ((1 : ℝ) • l) = l • D 1
  rw [← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

variable [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
  {arc : Fin m → ℝ → FramedPoint F} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- Straightened bands run along the framed curves of the bands. -/
theorem isAlong_verticalizeBy (h : IsTangleBand loop arc)
    (hg : Skein.KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {l : ℝ → ℝ}
    (hl : ∀ t, l t ∈ Icc (0 : ℝ) 1) (hc : ∀ i t, coreFrame (c i) t = loop i t)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreFrame (a j) t = tilt (l t) (arc j t))
    (hside : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsBeside (arcVelocity (fun u => (arc j u).proj) t)
      (arc j t).vector (tilt (l t) (arc j t)).vector) {θ : F → ℝ} (hθ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ θ)
    (hθ01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hstr : ∀ k, ∀ s ∈ Skein.KRel.coreDom (n := n) (m := m) k, θ (Skein.KRel.core c a k s).1 ≠ 0 →
      Skein.KRel.IsVerticalizable (𝓡∂ 2) (Skein.KRel.coreDom (n := n) (m := m) k)
        (Sum.elim c a k) s) :
    IsAlong loop arc (fun i => verticalizeBy θ 1 (c i))
      fun j => verticalizeBy θ 1 (a j) := by
  have hcp : ∀ i t, c i (t, 0) = (loop i t).proj := fun i t => congrArg (·.proj) (hc i t)
  have hap : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) = (arc j t).proj := fun j t ht =>
    congrArg (·.proj) (ha j t ht)
  have hb : ∀ r ∈ Icc (0 : ℝ) 1, IsTangleBand
      (fun i => coreFrame (verticalizeBy θ r (c i)))
      fun j => coreFrame (verticalizeBy θ r (a j)) := fun r hr =>
    isTangleBand_coreFrame (hg.verticalizeBy hθ hθ01 hr hstr)
      (isInner_of_core h (fun i t => by simpa using hcp i t)
        fun j t ht => by simpa using hap j t ht)
  have hdc : ∀ i t, MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => c i (t, s)) 0 := fun i t =>
    ((hg.closed.1 i).comp (f := fun s : ℝ => (t, s))
      (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
  have hda : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ) thickeningModel
      (fun s => a j (t, s)) 0 := fun j t ht =>
    (((hg.contMDiffOn j).comp (f := fun s : ℝ => (t, s))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (s := univ)
      fun s _ => ⟨ht, mem_univ _⟩).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  refine ⟨fun i t => by simpa using hcp i t, fun j t ht => by simpa using hap j t ht,
    fun i t => ?_, fun j t ht => ?_⟩
  · have hw : bandWidth (c i) t = (loop i t).vector := congrArg FramedPoint.vector (hc i t)
    have hi : ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity thickeningModel
        (fun u => (loop i u).proj) t, bandWidth (verticalizeBy θ r (c i)) t] :=
      fun r hr => by
        have := (hb r hr).loops.independent i t
        rwa [show (fun u => (coreFrame (verticalizeBy θ r (c i)) u).proj) =
          fun u => (loop i u).proj from
            funext fun u => (verticalizeBy_core θ r (c i) u).trans (hcp i u)] at this
    have h1 := isBeside_shrink (l := 1) (by simp) (hθ01 (c i (t, 0)).1)
      (u := curveVelocity thickeningModel (fun u => (loop i u).proj) t) (v := (loop i t).vector)
      (by rw [one_smul]; exact isBeside_self.2 (h.loops.independent i t)) fun r hr => by
        rw [one_smul, ← hw, ← bandWidth_verticalizeBy (hdc i t)]
        exact hi r hr
    rwa [one_smul, ← one_mul (θ _), ← hw, ← bandWidth_verticalizeBy (hdc i t), hw] at h1
  · have hw : bandWidth (a j) t = (l t • (arc j t).vector.1, (arc j t).vector.2) :=
      congrArg FramedPoint.vector (ha j t ht)
    have hi : ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![arcVelocity
        (fun u => (arc j u).proj) t, bandWidth (verticalizeBy θ r (a j)) t] :=
      fun r hr => by
        have he : ∀ u ∈ Icc (0 : ℝ) 1, (coreFrame (verticalizeBy θ r (a j)) u).proj =
            (arc j u).proj := fun u hu => (verticalizeBy_core θ r (a j) u).trans
          (hap j u hu)
        have := (hb r hr).independent j t ht
        rwa [show arcVelocity (fun u => (coreFrame (verticalizeBy θ r (a j)) u).proj) t =
          arcVelocity (fun u => (arc j u).proj) t by
            show mfderivWithin 𝓘(ℝ) thickeningModel _ (Icc 0 1) t (1 : ℝ) = _
            rw [mfderivWithin_congr he (he t ht)]
            rfl] at this
    have h1 := isBeside_shrink (hl t) (hθ01 (a j (t, 0)).1) (hside j t ht) fun r hr => by
        have := hi r hr
        rwa [bandWidth_verticalizeBy (hda j t ht), hw] at this
    rwa [bandWidth_verticalizeBy (hda j t ht), hw, one_mul]

end Links5
