import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Ends
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.ShiftFamily

/-!
# Surfaces moved by shifts with their orientation

A small shift moves an oriented surface to exactly one other. Two shifts equal outside a closed
set move it to surfaces equal away from that set.

## Main definitions

* `LinkCobordism.IsShifted`.

## Main results

* `LinkCobordism.IsShifted.eq`, `LinkCobordism.IsShifted.comp`;
* `LinkCobordism.IsShifted.isPositiveFrame_iff_of_notMem`, `LinkCobordism.IsShifted.exists_homeomorph`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T G G' H : LinkCobordism L₀ L₁} {ε ε' : ℝ}
  {v w : SpaceTime → SpaceTime}

/-- The surface `G` is `T` moved, with its orientation, by the displacement `v`. -/
structure IsShifted (T : LinkCobordism L₀ L₁) (v : SpaceTime → SpaceTime)
    (G : LinkCobordism L₀ L₁) : Prop where
  /-- The points are the moved ones. -/
  carrier_eq : G.carrier = (fun q => q + v q) '' T.carrier
  /-- The moved positive frames are positive. -/
  isPositiveFrame : ∀ p a b, T.IsPositiveFrame p a b →
    G.IsPositiveFrame (p + v p) (a + fderiv ℝ v p a) (b + fderiv ℝ v p b)

/-- Two oriented surfaces with the same points are equal when the positive frames of one are
positive in the other. -/
theorem eq_of_isPositiveFrame_imp (hc : G.carrier = G'.carrier)
    (h : ∀ p a b, G.IsPositiveFrame p a b → G'.IsPositiveFrame p a b) : G = G' := by
  refine LinkCobordism.ext hc (funext fun p => funext fun a => funext fun b => propext
    ⟨h p a b, fun hG' => ?_⟩)
  obtain ⟨ha, hb⟩ := mem_tangentSpan_of_isPositiveFrame G' hG'
  rw [← hc] at ha hb
  exact (isPositiveFrame_or_swap G (hc ▸ mem_carrier_of_isPositiveFrame G' hG') ha hb
    (linearIndependent_of_isPositiveFrame G' hG')).resolve_right fun h' =>
      not_isPositiveFrame_swap G' hG' (h _ _ _ h')

/-- A surface moved by nothing is itself. -/
theorem isShifted_zero (T : LinkCobordism L₀ L₁) : T.IsShifted 0 T :=
  ⟨by simp, fun p a b h => by simpa using h⟩

/-- A small shift moves a surface to one isotopic to it relative to the ends. -/
theorem exists_isShifted (T : LinkCobordism L₀ L₁) (hv : IsSmallShift ε v) (hε : ε ≤ 1 / 2) :
    ∃ G, T.IsIsotopicRelBoundary G ∧ T.IsShifted v G :=
  let ⟨G, hiso, hc, hf⟩ := T.exists_shifted hv hε
  ⟨G, hiso, hc, hf⟩

/-- General position on an end is common to isotopic surfaces. -/
theorem IsGenericOver.of_isIsotopicRelBoundary {t : ℝ} (h : T.IsGenericOver t univ)
    (ht : t = 0 ∨ t = 1) (hiso : T.IsIsotopicRelBoundary G) : G.IsGenericOver t univ := by
  obtain ⟨F, hF, hF', -, hends, hslab, himg, -⟩ := hiso
  refine h.map_end ht ((contDiff_apply_one hF).differentiable (by simp))
    ((contDiff_symm_apply_one hF').differentiable (by simp)) (hslab 1) (fun y => ?_) himg.symm
  rcases ht with rfl | rfl
  exacts [(hends 1 y).1, (hends 1 y).2]

namespace IsShifted

/-- The positive frames of a moved surface are exactly the moved ones. -/
theorem exists_of_isPositiveFrame (hG : T.IsShifted v G) (hv : IsSmallShift ε v)
    (hε : ε ≤ 1 / 2) {q c d : SpaceTime} (h : G.IsPositiveFrame q c d) :
    ∃ p a b, T.IsPositiveFrame p a b ∧ p + v p = q ∧ a + fderiv ℝ v p a = c ∧
      b + fderiv ℝ v p b = d := by
  obtain ⟨p, hp, rfl⟩ := hG.carrier_eq ▸ mem_carrier_of_isPositiveFrame G h
  obtain ⟨hc, hd⟩ := mem_tangentSpan_of_isPositiveFrame G h
  rw [hG.carrier_eq] at hc hd
  obtain ⟨a, ha, rfl⟩ := (hv.mem_tangentSpan_image_iff hε).1 hc
  obtain ⟨b, hb, rfl⟩ := (hv.mem_tangentSpan_image_iff hε).1 hd
  have hind : LinearIndependent ℝ ![a, b] := by
    have h' := linearIndependent_of_isPositiveFrame G h
    rw [LinearIndependent.pair_iff] at h' ⊢
    intro x y hxy
    refine h' x y ?_
    have h0 := congrArg (fderiv ℝ v p) hxy
    simp only [map_add, map_smul, map_zero] at h0
    linear_combination (norm := module) hxy + h0
  refine ⟨p, a, b, (isPositiveFrame_or_swap T hp ha hb hind).resolve_right fun h' => ?_,
    rfl, rfl, rfl⟩
  exact not_isPositiveFrame_swap G h (hG.isPositiveFrame _ _ _ h')

/-- On the surface only the values of the displacement there matter. -/
theorem congr (hG : T.IsShifted v G) (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (h : EqOn v w T.carrier) : T.IsShifted w G := by
  refine ⟨hG.carrier_eq.trans (image_congr fun q hq => by rw [h hq]), fun p a b hf => ?_⟩
  have hp := mem_carrier_of_isPositiveFrame T hf
  have hker := tangentSpan_le_ker (S := T.carrier) (p := p)
    ((hv p).hasFDerivAt.sub (hw p).hasFDerivAt)
    (eventually_nhdsWithin_of_forall fun q hq => by simp [h hq, h hp])
  obtain ⟨ha, hb⟩ := mem_tangentSpan_of_isPositiveFrame T hf
  have e : ∀ c ∈ tangentSpan T.carrier p, fderiv ℝ v p c = fderiv ℝ w p c := fun c hc =>
    sub_eq_zero.1 (LinearMap.mem_ker.1 (hker hc))
  simpa [h hp, e a ha, e b hb] using hG.isPositiveFrame p a b hf

/-- Shifts equal on a surface move it to one surface. -/
theorem eq (hG : T.IsShifted v G) (hG' : T.IsShifted w G') (hv : IsSmallShift ε v)
    (hε : ε ≤ 1 / 2) (hw : Differentiable ℝ w) (h : EqOn v w T.carrier) : G = G' := by
  have hvd : Differentiable ℝ v := hv.contDiff.differentiable (by simp)
  have hG'' := hG'.congr hw hvd h.symm
  refine eq_of_isPositiveFrame_imp (hG.carrier_eq.trans hG''.carrier_eq.symm) fun q c d hf => ?_
  obtain ⟨p, a, b, hT, rfl, rfl, rfl⟩ := hG.exists_of_isPositiveFrame hv hε hf
  exact hG''.isPositiveFrame _ _ _ hT

/-- A surface moved twice is moved by the composite displacement. -/
theorem comp (hG : T.IsShifted v G) (hH : G.IsShifted w H) (hv : Differentiable ℝ v)
    (hw : Differentiable ℝ w) : T.IsShifted (fun p => v p + w (p + v p)) H := by
  refine ⟨?_, fun p a b h => ?_⟩
  · rw [hH.carrier_eq, hG.carrier_eq, image_image]
    exact image_congr fun q _ => add_assoc _ _ _
  · have hd : fderiv ℝ (fun p => v p + w (p + v p)) p = fderiv ℝ v p +
        (fderiv ℝ w (p + v p)).comp (ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ v p) :=
      ((hv p).hasFDerivAt.add ((hw _).hasFDerivAt.comp p
        ((hasFDerivAt_id p).add (hv p).hasFDerivAt))).fderiv
    simpa [hd, add_assoc] using hH.isPositiveFrame _ _ _ (hG.isPositiveFrame p a b h)

/-- Two shifts equal outside a set are joined by a homeomorphism of space-time that rests away
from it and carries the one moved surface to the other. -/
theorem exists_homeomorph (hG : T.IsShifted v G) (hG' : T.IsShifted w G') (hv : IsSmallShift ε v)
    (hw : IsSmallShift ε w) (hε : ε ≤ 1 / 2) {A : Set SpaceTime} (h : EqOn v w Aᶜ) :
    ∃ e : SpaceTime ≃ₜ SpaceTime, e '' G.carrier = G'.carrier ∧
      ∀ q ∉ cthickening ε A, e q = q := by
  obtain ⟨f, hf, hfs, hfs'⟩ := hv.exists_equiv hε
  obtain ⟨g, hg, hgs, hgs'⟩ := hw.exists_equiv hε
  refine ⟨⟨f.symm.trans g, hgs.continuous.comp hfs'.continuous,
    hfs.continuous.comp hgs'.continuous⟩, ?_, fun q hq => ?_⟩
  · show (g ∘ f.symm) '' G.carrier = G'.carrier
    rw [hG.carrier_eq, hG'.carrier_eq, ← hf, ← hg, image_image]
    simp
  · obtain ⟨p, rfl⟩ := f.surjective q
    show g (f.symm (f p)) = f p
    rw [f.symm_apply_apply, hf, hg]
    simp only [] at hq ⊢
    rw [hf] at hq
    have hp : p ∈ Aᶜ := fun hp => hq (mem_cthickening_of_dist_le (p + v p) p ε A hp (by
      simpa [dist_eq_norm] using hv.norm_le p))
    rw [h hp]

/-- Away from a closed set outside which two shifts are equal, the moved surfaces are equal. -/
theorem isPositiveFrame_iff_of_notMem (hG : T.IsShifted v G) (hG' : T.IsShifted w G')
    (hv : IsSmallShift ε v) (hw : IsSmallShift ε w) (hε : ε ≤ 1 / 2) {A : Set SpaceTime}
    (hA : IsClosed A) (h : EqOn v w Aᶜ) {q c d : SpaceTime} (hq : q ∉ cthickening ε A) :
    G.IsPositiveFrame q c d ↔ G'.IsPositiveFrame q c d := by
  suffices key : ∀ {v w : SpaceTime → SpaceTime} {G G' : LinkCobordism L₀ L₁},
      T.IsShifted v G → T.IsShifted w G' → IsSmallShift ε v → EqOn v w Aᶜ →
      G.IsPositiveFrame q c d → G'.IsPositiveFrame q c d from
    ⟨key hG hG' hv h, key hG' hG hw h.symm⟩
  intro v w G G' hG hG' hv h hf
  obtain ⟨p, a, b, hT, rfl, rfl, rfl⟩ := hG.exists_of_isPositiveFrame hv hε hf
  have hp : p ∈ Aᶜ := fun hp => hq (mem_cthickening_of_dist_le (p + v p) p ε A hp (by
    simpa [dist_eq_norm] using hv.norm_le p))
  rw [(h.eventuallyEq_of_mem (hA.isOpen_compl.mem_nhds hp)).fderiv_eq, h hp]
  exact hG'.isPositiveFrame p a b hT

end IsShifted

end Canon.LinkCobordism
