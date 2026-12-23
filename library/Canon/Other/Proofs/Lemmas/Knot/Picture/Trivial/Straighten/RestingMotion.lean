import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Motion

/-!
# Motions inside a disc

A moving link moves a link inside a disc when it starts at the link, rests outside the disc and
moves nothing out of it.

## Main definitions

* `Canon.Link.IsRestingMotion`: such a motion;
* `Canon.Link.StraightensTo`: a code to which such a motion brings the link over the disc.

## Main results

* `Canon.Link.DescendingArcs.IsShapeMotion.isRestingMotion`: motions to shapes are such;
* `Canon.Link.IsRestingMotion.moveEquiv`: the codes before and after differ by moves.
-/

noncomputable section

open Set

namespace Canon.Link

/-- The moving link `F` moves `L` inside the open disc: it starts at `L`, at all times the points
over places outside rest, and those over the disc stay there. -/
structure IsRestingMotion (L : Link) (c : ℝ × ℝ) (r : ℝ) (F : CurveFamily)
    (e : Fin L.numComponents ≃ Fin F.numComponents) : Prop where
  start : ∀ i s, F.plane (e i) (0, s) = L.shadow i s ∧ F.height (e i) (0, s) = L.curve i s 2
  outside : ∀ τ i s, L.shadow i s ∉ openRoundDisc c r →
    F.plane (e i) (τ, s) = L.shadow i s ∧ F.height (e i) (τ, s) = L.curve i s 2
  inside : ∀ τ i s, L.shadow i s ∈ openRoundDisc c r →
    F.plane (e i) (τ, s) ∈ openRoundDisc c r

/-- A motion of arcs to shapes moves the link inside its smaller disc. -/
theorem DescendingArcs.IsShapeMotion.isRestingMotion {L : Link} {c : ℝ × ℝ} {r r₁ : ℝ} {m : ℕ}
    {A : L.DescendingArcs c r m} {a b : Fin m → ℝ} {q : Fin m → ℝ → ℝ × ℝ} {F : CurveFamily}
    {e : Fin L.numComponents ≃ Fin F.numComponents} (h : A.IsShapeMotion r₁ a b q F e) :
    L.IsRestingMotion c r₁ F e :=
  ⟨h.start, h.outside, h.inside⟩

variable {L L' : Link}

/-- A link in general position stays so when its components are renumbered. -/
private theorem IsGeneric.of_renumber (hL : L.IsGeneric)
    {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (h : ∀ i s, L'.curve (e i) s = L.curve i s) : L'.IsGeneric := by
  have hs : ∀ i, L'.shadow i = L.shadow (e.symm i) := fun i => funext fun s => by
    have := congrArg (fun P : EuclideanSpace ℝ (Fin 3) => (P 0, P 1)) (h (e.symm i) s)
    rwa [e.apply_symm_apply] at this
  refine ⟨fun i t => hs i ▸ hL.immersed _ t, fun p q r hp hq hr h₁ h₂ => ?_,
    fun p q hp hq hne h₁ => ?_⟩
  · rw [hs, hs] at h₁ h₂
    have hinj : Function.Injective (Prod.map e.symm (id : ℝ → ℝ)) :=
      e.symm.injective.prodMap Function.injective_id
    exact (hL.double (Prod.map e.symm id p) (Prod.map e.symm id q) (Prod.map e.symm id r)
      hp hq hr h₁ h₂).imp (fun h => hinj h) (Or.imp (fun h => hinj h) fun h => hinj h)
  · rw [hs, hs] at h₁ ⊢
    exact hL.transverse (e.symm p.1, p.2) (e.symm q.1, q.2) hp hq
      (fun h => hne (Prod.ext (e.symm.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :))) h₁

/-- A link agrees with itself with its components renumbered. -/
private theorem agreesOn_of_renumber {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (h : ∀ i s, L'.curve (e i) s = L.curve i s) : L.AgreesOn L' univ where
  mem_iff x _ := by
    simp only [image, mem_iUnion, mem_range]
    exact ⟨fun ⟨j, s, hs⟩ => ⟨e.symm j, s, by rw [← h, e.apply_symm_apply, hs]⟩,
      fun ⟨i, s, hs⟩ => ⟨e i, s, (h i s).trans hs⟩⟩
  exists_pos_smul i s _ j t ht := by
    obtain ⟨rfl, n, rfl⟩ := L'.eq_imp (e i) j s t ((h i s).trans ht.symm)
    have hper : (fun u => L'.curve (e i) (u + n)) = L.curve i := by
      simpa [← funext (h i)] using funext ((L'.periodic (e i)).int_mul n)
    exact ⟨1, one_pos, by rw [one_smul, ← hper, deriv_comp_add_const]⟩

/-- The codes over the disc at the two ends of a motion inside it differ by moves. -/
theorem IsRestingMotion.moveEquiv {L : Link} {c : ℝ × ℝ} {r r₁ : ℝ} {F : CurveFamily}
    {eF : Fin L.numComponents ≃ Fin F.numComponents} (h : L.IsRestingMotion c r₁ F eF)
    (hL : L.IsGeneric) (hr₁ : 0 ≤ r₁) (hlt : r₁ < r)
    (hgen : (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsGeneric) {k : ℕ} {e : Fin k → PictureEnd}
    {T T' : VirtualTangleDiagram k} {point ends circle}
    (hT : L.IsTangleIn c r T point ends e circle) {point' ends' circle'}
    (hT' : (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsTangleIn c r T' point' ends' e circle') :
    T.MoveEquiv T' := by
  have hrenum : ∀ i s, (F.link (τ := 0) ⟨le_rfl, zero_le_one⟩).curve (eF i) s = L.curve i s :=
    fun i s => by
    obtain ⟨hp, hz⟩ := h.start i s
    ext x
    fin_cases x
    exacts [congrArg Prod.fst hp, congrArg Prod.snd hp, hz]
  have hT₀ : (F.link (τ := 0) ⟨le_rfl, zero_le_one⟩).IsTangleIn c r T point ends e circle :=
    ⟨(agreesOn_of_renumber hrenum).isPiece hT.isPiece fun _ _ _ => mem_univ _, hT.isPositive_eq,
      hT.isInward_eq⟩
  refine F.moveEquiv_of_rest (c := c) (r := r) (r₁ := r₁) (hL.of_renumber hrenum) hgen hr₁ hlt
    (fun τ _ i s hs => ?_) (fun τ _ i s hs => ?_) hT₀ hT'
  · obtain ⟨i, rfl⟩ := eF.surjective i
    rw [(h.start i s).1] at hs
    obtain ⟨hp, hz⟩ := h.outside τ i s hs
    exact ⟨hp.trans (h.start i s).1.symm, hz.trans (h.start i s).2.symm⟩
  · obtain ⟨i, rfl⟩ := eF.surjective i
    rw [(h.start i s).1] at hs
    exact h.inside τ i s hs

/-- A motion inside the disc ends in a link in general position with the code `D` over it, the
numbering at the rim being `e`, and with no point over the middle. -/
def StraightensTo (L : Link) (c : ℝ × ℝ) (r : ℝ) {k : ℕ} (e : Fin k → PictureEnd)
    (D : VirtualTangleDiagram k) : Prop :=
  ∃ (r₁ δ : ℝ) (F : CurveFamily) (eF : Fin L.numComponents ≃ Fin F.numComponents)
    (point : Fin D.numCrossings → ℝ × ℝ) (ends : Fin D.numCrossings → Fin 4 → PictureEnd)
    (circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
    0 ≤ r₁ ∧ r₁ < r ∧ L.IsRestingMotion c r₁ F eF ∧
    (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsGeneric ∧
    (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsTangleIn c r D point ends e circle ∧
    0 < δ ∧ δ < r ∧ ∀ i s,
      (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).shadow i s ∉ openRoundDisc c δ

/-- A code to which the link straightens differs from its code over the disc by moves. -/
theorem StraightensTo.moveEquiv {L : Link} {c : ℝ × ℝ} {r : ℝ} {k : ℕ} {e : Fin k → PictureEnd}
    {D T : VirtualTangleDiagram k} (h : L.StraightensTo c r e D) (hL : L.IsGeneric)
    {point ends circle} (hT : L.IsTangleIn c r T point ends e circle) : T.MoveEquiv D :=
  let ⟨_, _, _, _, _, _, _, hr, hlt, hF, hgen, hD, _⟩ := h
  hF.moveEquiv hL hr hlt hgen hT hD

end Canon.Link

end
