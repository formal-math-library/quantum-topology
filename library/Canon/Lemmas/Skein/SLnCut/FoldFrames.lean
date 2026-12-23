/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldBox
import Canon.Lemmas.Skein.SLnCut.FoldSplice
import Canon.Lemmas.Skein.SLnCut.TurnExists

/-!
# The framed points of a web with a patch, and rays with upward framing

The oriented framed points of a web with a patch in a window are those of the patch and those of
the web at the other times.  Upward framed points are not turned where only their part in the
plane is contracted, and are upright for the angle `0`.

## Main results

* `Skein.SLnCut.IsStrandPatch.webFrames_splice`: the framed points of a changed web.
* `Skein.SLnCut.turnPair_eq_self_of_mem_upRays`: upward framed points are not turned.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WebPicture

section Splice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ : Fin nC ⊕ Fin nE}
  {t₀ ρ R : ℝ} {N : Set (S × ℝ)} {G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The framed points of the web at the times outside the window. -/
def outerFrames (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : Fin nC ⊕ Fin nE)
    (t₀ ρ : ℝ) : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  {x | ∃ κ', ∃ t ∈ strandTimes κ', ¬(κ' = κ ∧ |strandOffset κ t₀ t| < ρ) ∧
    ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨(strandCurve c e κ' t).proj,
      a • curveVelocity (strandCurve c e κ') (strandTimes κ') t,
      b • (strandCurve c e κ' t).2 + d • curveVelocity (strandCurve c e κ') (strandTimes κ') t⟩}

omit [IsManifold I ∞ S] in
/-- The framed points of a web are those of its strands. -/
theorem mem_webFrames_iff_exists_strand {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} :
    x ∈ webFrames c e ↔ ∃ κ', x ∈ framedPoints (strandCurve c e κ') (strandTimes κ') := by
  simp only [webFrames, mem_union, mem_iUnion, Sum.exists]
  exact Iff.rfl

omit [IsManifold I ∞ S] in
/-- The outer framed points belong to the web. -/
theorem outerFrames_subset : outerFrames c e κ t₀ ρ ⊆ webFrames c e := by
  rintro x ⟨κ', t, ht, -, hx⟩
  exact mem_webFrames_iff_exists_strand.2 ⟨κ', t, ht, hx⟩

omit [IsManifold I ∞ S] in
/-- Outer framed points lie outside the window. -/
theorem fst_notMem_of_mem_outerFrames (hW : IsStrandWindow c e κ t₀ ρ N)
    {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ outerFrames c e κ t₀ ρ) : x.1 ∉ N := by
  obtain ⟨κ', t, ht, hne, a, b, d, -, -, rfl⟩ := hx
  exact fun hN => hne (hW.only κ' t ht hN)

/-- **The framed points of a changed web.** -/
theorem IsStrandPatch.webFrames_splice (hG : IsStrandPatch c e κ t₀ ρ R N G)
    (hW : IsStrandWindow c e κ t₀ ρ N) (hp : IsWebParam n c e) :
    webFrames (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) =
      outerFrames c e κ t₀ ρ ∪ framedPoints G (Ioo (-ρ) ρ) := by
  set c' := spliceCircles c κ t₀ R G
  set e' := spliceEdges e κ t₀ R G
  have hin : ∀ t, |strandOffset κ t₀ t| < ρ →
      (strandCurve c' e' κ t).proj = (G (strandOffset κ t₀ t)).proj ∧
      @Eq (E × ℝ) (strandCurve c' e' κ t).2 (G (strandOffset κ t₀ t)).2 ∧
      @Eq (E × ℝ) (curveVelocity (strandCurve c' e' κ) (strandTimes κ) t)
        (curveVelocity G (Ioo (-ρ) ρ) (strandOffset κ t₀ t)) := by
    intro t ht
    set s := strandOffset κ t₀ t
    set b := t - s with hb
    have hsI : s ∈ Ioo (-ρ) ρ := abs_lt.1 ht
    have hval : strandCurve c' e' κ t = G s := by
      rw [strandCurve_splice, if_pos rfl, hG.splice_eq_of_lt hp ht]
    have h1 := eventually_strandOffset_eq ht hW.lt_half.le
    have h2 : ∀ᶠ z in 𝓝 t, strandCurve c' e' κ z = G (z - b) := by
      filter_upwards [h1, (show ContinuousAt (fun z : ℝ => |z - b|) t by
        fun_prop).eventually_lt_const (show |t - b| < ρ by simpa [hb] using ht)] with z hz hz'
      rw [strandCurve_splice, if_pos rfl, hG.splice_eq_of_lt hp (by rw [hz]; exact hz'), hz]
    have hI : Ioo (-ρ) ρ ∈ 𝓝 (t - b) := by
      simpa [hb] using Ioo_mem_nhds hsI.1 hsI.2
    refine ⟨congrArg TotalSpace.proj hval,
      congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) hval, ?_⟩
    have hts : t - b = s := by simp [hb]
    have e1 := curveVelocity_congr_nhds (s := strandTimes κ) h2
    have e2 := curveVelocity_of_mem_nhds (F := fun z => G (z - b)) (hW.mem_nhds_times ht)
    have e3 := curveVelocity_of_mem_nhds (F := fun z => G (z - b))
      (s := (fun z => z - b) ⁻¹' Ioo (-ρ) ρ) (t := t)
      ((show ContinuousAt (fun z : ℝ => z - b) t by fun_prop).preimage_mem_nhds hI)
    have e4 := curveVelocity_reparam (F := G) (s := Ioo (-ρ) ρ)
      (s' := (fun z => z - b) ⁻¹' Ioo (-ρ) ρ) (τ := fun z => z - b) (τ' := 1) (t := t)
      ((hG.isFramedCurve.1 _ (by rw [hts]; exact hsI)).mdifferentiableWithinAt (by simp))
      ((hasDerivAt_id t).sub_const b).hasDerivWithinAt (mapsTo_preimage _ _)
      ((isOpen_Ioo.preimage (by fun_prop)).uniqueMDiffOn t (by
        rw [mem_preimage, hts]; exact hsI))
    have e5 := e1.trans (e2.trans (e3.symm.trans (e4.trans (one_smul ℝ _))))
    rwa [hts] at e5
  have hout : ∀ κ' t, ¬(κ' = κ ∧ |strandOffset κ t₀ t| < ρ) →
      strandCurve c' e' κ' =ᶠ[𝓝 t] strandCurve c e κ' := by
    intro κ' t hne
    rw [strandCurve_splice]
    split_ifs with h
    · subst h
      exact hG.eventually_splice_eq (not_lt.1 fun h => hne ⟨rfl, h⟩)
    · exact .rfl
  have hpair : ∀ κ' t, ¬(κ' = κ ∧ |strandOffset κ t₀ t| < ρ) → ∀ a b d : ℝ,
      (⟨(strandCurve c' e' κ' t).proj, a • curveVelocity (strandCurve c' e' κ') (strandTimes κ') t,
        b • (strandCurve c' e' κ' t).2 +
          d • curveVelocity (strandCurve c' e' κ') (strandTimes κ') t⟩ :
        TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
      ⟨(strandCurve c e κ' t).proj, a • curveVelocity (strandCurve c e κ') (strandTimes κ') t,
        b • (strandCurve c e κ' t).2 +
          d • curveVelocity (strandCurve c e κ') (strandTimes κ') t⟩ := by
    intro κ' t hne a b d
    have h := hout κ' t hne
    have hv := curveVelocity_congr_nhds (s := strandTimes κ') h
    refine tangentPair_ext (congrArg TotalSpace.proj h.self_of_nhds)
      (congrArg (a • · : E × ℝ → E × ℝ) hv) ?_
    exact congrArg₂ (fun x y : E × ℝ => b • x + d • y)
      (congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
        h.self_of_nhds) hv
  ext x
  rw [mem_union, mem_webFrames_iff_exists_strand]
  constructor
  · rintro ⟨κ', t, ht, a, b, d, ha, hb, rfl⟩
    by_cases hwin : κ' = κ ∧ |strandOffset κ t₀ t| < ρ
    · obtain ⟨rfl, hlt⟩ := hwin
      obtain ⟨h1, h2, h3⟩ := hin t hlt
      refine .inr ⟨_, abs_lt.1 hlt, a, b, d, ha, hb, tangentPair_ext h1 ?_ ?_⟩
      · exact congrArg (a • · : E × ℝ → E × ℝ) h3
      · exact congrArg₂ (fun x y : E × ℝ => b • x + d • y) h2 h3
    · exact .inl ⟨κ', t, ht, hwin, a, b, d, ha, hb, hpair κ' t hwin a b d⟩
  · rintro (⟨κ', t, ht, hne, a, b, d, ha, hb, rfl⟩ | ⟨s, hs, a, b, d, ha, hb, rfl⟩)
    · exact ⟨κ', t, ht, a, b, d, ha, hb, (hpair κ' t hne a b d).symm⟩
    · have hsabs : |s| < ρ := abs_lt.2 hs
      have hoff : strandOffset κ t₀ (t₀ + s) = s := strandOffset_add (hsabs.trans hW.lt_half)
      obtain ⟨h1, h2, h3⟩ := hin (t₀ + s) (by rwa [hoff])
      rw [hoff] at h1 h2 h3
      refine ⟨κ, _, (hW.mem_times hsabs).1, a, b, d, ha, hb, tangentPair_ext h1.symm ?_ ?_⟩
      · exact congrArg (a • · : E × ℝ → E × ℝ) h3.symm
      · exact congrArg₂ (fun x y : E × ℝ => b • x + d • y) h2.symm h3.symm

end Splice

section Rays

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {ψ : Coords → S × ℝ}

/-- Positive multiples of the velocity give the same points. -/
theorem upRays_smul (q v : Coords) {l : ℝ} (hl : 0 < l) : upRays ψ q (l • v) = upRays ψ q v := by
  have hlin : fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (l • v) =
      l • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q v :=
    map_smul (mfderiv 𝓘(ℝ, Coords) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q) l v
  ext x
  simp only [upRays, mem_ofPred_eq, hlin]
  constructor
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨a * l, b, c * l, mul_pos ha hl, hb, by rw [smul_smul, smul_smul]⟩
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨a / l, b, c / l, div_pos ha hl, hb,
      by rw [smul_smul, smul_smul, div_mul_cancel₀ a hl.ne', div_mul_cancel₀ c hl.ne']⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {K : Set Coords} {β θ : Coords → ℝ}

/-- The coordinates of an upward framed point. -/
theorem fibreCoord_of_mem_upRays (hψ : IsWallChart o A ch ψ) {q v : Coords}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ upRays ψ q v) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ fibreCoord ψ x.1 x.2.1 = a • v ∧
      fibreCoord ψ x.1 x.2.2 = b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + c • v := by
  obtain ⟨a, b, c, ha, hb, rfl⟩ := hx
  have hF := hψ.isFibreChart
  set L : Coords →L[ℝ] ModelVec := mfderiv 𝓘(ℝ, Coords) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q
  refine ⟨a, b, c, ha, hb, ?_, ?_⟩
  · refine Eq.trans ?_ (fibreCoord_mfderiv hF q (a • v))
    exact congrArg (fun w : ModelVec => fibreCoord (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (ψ q) w)
      (map_smul L a v).symm
  · refine Eq.trans ?_ (fibreCoord_mfderiv hF q
      (b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + c • v))
    refine congrArg (fun w : ModelVec => fibreCoord (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (ψ q) w) ?_
    show b • ((0, 1) : ModelVec) + c • L v =
      L (b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + c • v)
    have h2 : L (b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = b • ((0, 1) : ModelVec) :=
      (fibreVec_single_two hψ q b).trans (by simp)
    rw [map_add, map_smul L c, h2]

/-- The upward part of a multiple of the axis plus velocity is that multiple. -/
theorem upPart_zero_of_up {v : Coords} (hv : v 0 ≠ 0) {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    upPart 0 (a • v) (b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + c • v) = b := by
  rw [upPart_smul_add hv ha]
  simp [upPart, turnLin, planePart]

/-- **Upward framed points are not turned.** -/
theorem turnPair_eq_self_of_mem_upRays (hψ : IsWallChart o A ch ψ) {q v : Coords}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ upRays ψ q v)
    (h : β q ≠ 0 ∨ θ q ≠ 0 → v 0 ≠ 0 ∧ θ q = 0) : turnPair ψ β θ x = x := by
  have hF := hψ.isFibreChart
  obtain ⟨a, b, c, ha, hb, e1, e2⟩ := fibreCoord_of_mem_upRays hψ hx
  have hx1 := fst_of_mem_upRays hx
  obtain ⟨p, w, f⟩ := x
  obtain rfl : p = ψ q := hx1
  refine tangentPair_ext rfl rfl ?_
  show turnFraming ψ β θ (ψ q) w f = f
  by_cases h0 : β q ≠ 0 ∨ θ q ≠ 0
  · obtain ⟨hv, hθ⟩ := h h0
    refine injective_fibreCoord hF (mem_range_self q) ?_
    rw [fibreCoord_turnFraming hF, hθ, show fibreCoord ψ (ψ q) w = a • v from e1,
      show fibreCoord ψ (ψ q) f = _ from e2, turnCoord_smul_add hv ha.ne']
    simp [turnCoord, turnLin, planePart]
  · push Not at h0
    refine turnFraming_eq_self hF _ _ fun q' hq' => ?_
    rw [hF.injective hq']
    exact h0

end Rays

end Skein.SLnCut
