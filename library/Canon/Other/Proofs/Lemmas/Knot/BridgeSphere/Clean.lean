import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.ColourConnected
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SaddleSides

/-!
# The near side of an outer leaf of a zigzag whose edges change colour is clean

When every edge changes colour, at all joins of either direction the height rises into one colour,
so that colour is connected beyond every level. Every point of the placed sphere beyond the saddle
of a leaf and off it is next to that colour there, hence in one component with the twin, which
reaches the pole when the leaf is outer.

A leaf need not be outer: when the colour misses the pole and the summit is the highest point of
the sphere, the twin lies under the leaf.

## Main statements

* `Canon.BridgeSphere.IsZigzag.isCleanInside`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Knot} {φ : AmbientIsotopy} {down : Bool} {σ m : E} {D : Set E}

/-- The saddle of a leaf is a join in its direction. -/
lemma IsLeaf.isJoin {g : E → ℝ} (h : IsLeaf g σ m D) : IsJoin g σ := by
  obtain ⟨y, hy, -, -, hc⟩ := h.twin
  refine ⟨h.saddle, m, y, h.component ▸ hy, ?_, hc⟩
  rw [← h.component]
  exact h.mem_closure

/-- A join of the height is no join of its opposite. -/
lemma IsPosition.not_isJoin_neg (h : IsPosition M φ) {a : E}
    (ha : IsJoin (radialHeight φ) a) : ¬ IsJoin (fun x => -radialHeight φ x) a :=
  ha.not_isJoin_neg (contDiff_radialHeight φ) h.morse h.injOn

/-- When every edge changes colour, the colour into which the height rises at a saddle, changed
at splits, is one for all saddles. -/
lemma IsZigzag.risesOutward_iff (h : IsPosition M φ) (hz : IsZigzag M φ)
    (hcol : ∀ σ τ A, IsEdge (radialHeight φ) σ τ A → ¬(RisesOutward φ σ ↔ RisesOutward φ τ))
    {a b : E} (ha : IsJoin (radialHeight φ) a ∨ IsJoin (fun x => -radialHeight φ x) a)
    (hb : IsJoin (radialHeight φ) b ∨ IsJoin (fun x => -radialHeight φ x) b) :
    (IsJoin (radialHeight φ) a ↔ RisesOutward φ a) ↔
      (IsJoin (radialHeight φ) b ↔ RisesOutward φ b) := by
  have hl := hz.linked a b ha hb
  clear ha hb
  induction hl with
  | rel x y hxy =>
    obtain ⟨A, hA⟩ := hxy
    have hx := hz.join x y A hA
    have hy := fun hJ => h.not_isJoin_neg hJ (hz.split x y A hA)
    have := hcol x y A hA
    tauto
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- When every edge changes colour, the height rises outwards at one join of a direction if it
does at another. -/
lemma IsZigzag.pos_iff_pos (h : IsPosition M φ) (hz : IsZigzag M φ)
    (hcol : ∀ σ τ A, IsEdge (radialHeight φ) σ τ A → ¬(RisesOutward φ σ ↔ RisesOutward φ τ))
    {a b : E} (ha : IsJoin (directedHeight down φ) a) (hb : IsJoin (directedHeight down φ) b) :
    0 < fderiv ℝ (directedHeight down φ) a a ↔ 0 < fderiv ℝ (directedHeight down φ) b b := by
  cases down
  · have e : directedHeight false φ = radialHeight φ := by
      funext x; simp [directedHeight, sign]
    rw [e] at ha hb ⊢
    have h' := hz.risesOutward_iff h hcol (Or.inl ha) (Or.inl hb)
    simpa [RisesOutward, ha, hb] using h'
  · have e : directedHeight true φ = fun x => -radialHeight φ x := by
      funext x; simp [directedHeight, sign]
    have hd : ∀ x, fderiv ℝ (directedHeight true φ) x x = -fderiv ℝ (radialHeight φ) x x :=
      fun x => by simp [fderiv_directedHeight_apply, sign]
    rw [hd, hd, neg_pos, neg_pos]
    rw [e] at ha hb
    have hnot : ∀ {x}, IsJoin (fun y => -radialHeight φ y) x →
        ¬ IsJoin (radialHeight φ) x ∧ fderiv ℝ (radialHeight φ) x x ≠ 0 := fun {x} hx => by
      refine ⟨fun hJ => h.not_isJoin_neg hJ hx, fun h0 => ?_⟩
      refine fderiv_directedHeight_self_ne_zero (down := true)
        (h.ne_zero x (norm_of_mem_sphereCritical hx.1)) ?_ (by rw [hd, h0, neg_zero])
      rw [e]; exact hx.1
    obtain ⟨hna, ha0⟩ := hnot ha
    obtain ⟨hnb, hb0⟩ := hnot hb
    have h' := hz.risesOutward_iff h hcol (Or.inr ha) (Or.inr hb)
    simp only [RisesOutward, hna, hnb, false_iff, not_lt] at h'
    exact ⟨fun hh => (h'.1 hh.le).lt_of_ne hb0, fun hh => (h'.2 hh.le).lt_of_ne ha0⟩

/-- If every edge of a zigzag changes colour, the near side of an outer leaf holds nothing of the
placed sphere. -/
theorem IsZigzag.isCleanInside (h : IsPosition M φ) (hz : IsZigzag M φ)
    (hcol : ∀ σ τ A, IsEdge (radialHeight φ) σ τ A → ¬(RisesOutward φ σ ↔ RisesOutward φ τ))
    (hl : IsLeaf (directedHeight down φ) σ m D) (ho : IsOuter down φ σ D) :
    IsCleanInside down φ σ D := by
  set g := directedHeight down φ
  have hgc : Continuous g := (contDiff_directedHeight down φ).continuous
  have hne : ∀ {a}, IsJoin g a → fderiv ℝ g a a ≠ 0 := fun {a} ha =>
    fderiv_directedHeight_self_ne_zero (h.ne_zero a (norm_of_mem_sphereCritical ha.1)) ha.1
  -- the colour that rises at every join
  obtain ⟨o, ho', hj⟩ : ∃ o : ℝ, (o = 1 ∨ o = -1) ∧
      ∀ a, IsJoin g a → 0 < o * fderiv ℝ g a a := by
    rcases (hne hl.isJoin).lt_or_gt with hs | hs
    · refine ⟨-1, Or.inr rfl, fun a ha => ?_⟩
      have := mt (hz.pos_iff_pos h hcol hl.isJoin ha).2 hs.not_gt
      linarith [(hne ha).lt_of_le (not_lt.1 this)]
    · exact ⟨1, Or.inl rfl, fun a ha => by
        simpa using (hz.pos_iff_pos h hcol hl.isJoin ha).1 hs⟩
  set S := colour o ∩ {x | g σ < g x}
  have hS : IsPreconnected S := isPreconnected_colour_above h ho' hj (g σ)
  obtain ⟨y, hyD, hy1, hyg, -, hyp⟩ := ho
  set B := beyond down φ σ D
  have hopen : ∀ x, x ∉ D → g σ < g x → φ.toFun 1 x ∈ B := fun x hx hlt =>
    ⟨hlt, fun ⟨u, hu, e⟩ => hx (by rwa [← φ.left_inv 1 x, ← e, φ.left_inv])⟩
  have hSD : ∀ x ∈ S, x ∉ D := by
    intro x hxS hxD
    have hx : o < o * ‖x‖ ^ 2 := hxS.1
    rw [(hl.of_mem hxD).1] at hx
    simp at hx
  have hnear : ∀ x, ‖x‖ = 1 → x ∉ D → g σ < g x → φ.toFun 1 '' S ⊆
      connectedComponentIn B (φ.toFun 1 x) := by
    intro x hn hx hlt
    have hxS : x ∈ closure S := closure_mono
      (show {w | g σ < g w} ∩ colour o ⊆ S from fun w hw => ⟨hw.2, hw.1⟩)
      ((isOpen_lt continuous_const hgc).inter_closure ⟨hlt, mem_closure_colour ho' hn⟩)
    have hp : IsPreconnected (φ.toFun 1 '' insert x S) :=
      (hS.subset_closure (subset_insert _ _) (insert_subset hxS subset_closure)).image _
        (φ.smooth_at 1).continuous.continuousOn
    refine (image_mono (subset_insert x S)).trans
      (hp.subset_connectedComponentIn (mem_image_of_mem _ (mem_insert _ _)) ?_)
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with rfl | hw
    exacts [hopen _ hx hlt, hopen w (hSD w hw) hw.2]
  intro x hn hmem
  have hB : φ.toFun 1 x ∈ B := hmem.1
  have hx : x ∉ D := fun hxD => hB.2 (mem_image_of_mem _ hxD)
  have hxg : g σ < g x := hB.1
  obtain ⟨w, hw⟩ : S.Nonempty := by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (mem_closure_colour ho' hy1) _
      (isOpen_lt continuous_const hgc) hyg
    exact ⟨w, hw', hw⟩
  refine hmem.2 ?_
  rw [connectedComponentIn_eq (hnear x hn hx hxg (mem_image_of_mem _ hw)),
    ← connectedComponentIn_eq (hnear y hy1 hyD hyg (mem_image_of_mem _ hw))]
  exact hyp

end Canon.BridgeSphere

end
