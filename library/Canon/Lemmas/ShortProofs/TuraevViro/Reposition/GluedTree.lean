/-
Paths of the glued triangulations of the seamed trees are lower arcs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.GluedPaths
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeModel
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreePaths

/-!
# The paths of the trees

A triangulation of a seamed tree glued along a prism has paths through the seam over the marks.
When their parts lie in the closed lower halves of the pants or over the mark of the identity, the
curves of these paths are lower arcs of the model.

## Main results

* `isLowerArc_gluedPath_left`, `isLowerArc_gluedPath_right`: the two trees.
-/

open Set Function Manifold CategoryTheory BordismB Oriented Oriented.CobBicat DefectTQFT
open AbstractSimplicialComplex BordismPresentation.Model PlanarDomain ShortProofs.TuraevViro
open TriangulationB
open scoped ComplexConjugate unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}

/-- **The paths of the seamed left tree.**  The path of the outer pants leaves the mark and stays
in the closed lower half off the outgoing end, that of the other part does so in the inner pants
off the incoming ends or runs in the identity over the mark.  Through the seam over a mark they
make a lower arc. -/
theorem isLowerArc_gluedPath_left (hM : IsTreeModels m ι ιC ιL ιR) (hs : IsStandardPants m ι)
    {C : TriangulationB (seamedLeft m).carrier}
    {A : TriangulationB (homSum m (𝟙 (CobBicat.of circle))).carrier} {R : TriangulationB m.carrier}
    {T : TriangulationB (circle.sum circle).carrier} {a : Fin T.numVertices → Fin A.numVertices}
    {b : Fin T.numVertices → Fin R.numVertices}
    {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
    (h : IsPrismGlued (m := 1) C A R T a b
      (glueL _ m ∘ glueL (homSum m (𝟙 (CobBicat.of circle)))
        (cylinder (circle.sum circle))) (glueR _ m)
      (glueL _ m ∘ glueR (homSum m (𝟙 (CobBicat.of circle)))
        (cylinder (circle.sum circle))) gA gR)
    {mA mR : ℕ} {vA : Fin (mA + 1) → Fin A.numVertices} {vR : Fin (mR + 1) → Fin R.numVertices}
    (hvA : Function.Injective vA) (hvR : Function.Injective vR) {x : Fin T.numVertices}
    (hR₁ : vR (Fin.last mR) = b x) (hA₀ : vA 0 = a x) (hx : {x} ∈ T.faces)
    (hmark : ∀ hu : Pi.single x (1 : ℝ) ∈ T.complex.stdRealization,
      Sum.elim id id (T.toHomeomorph ⟨_, hu⟩) = (1 : Circle))
    (hAe : ∀ d : Fin mA, ({vA d.castSucc, vA d.succ} : Finset _) ∈ A.faces)
    (hRe : ∀ d : Fin mR, ({vR d.castSucc, vR d.succ} : Finset _) ∈ R.faces)
    (hR : ∀ d : Fin mR, ∀ u ∈ (closedFace {vR d.castSucc, vR d.succ} : Set (_ → ℝ)),
      ∀ hu : u ∈ R.complex.stdRealization, u ≠ Pi.single (vR 0) 1 →
        (∀ z, R.toHomeomorph ⟨u, hu⟩ ≠ m.outCollar (halfLineMk 0, z)) ∧
          (ι (R.toHomeomorph ⟨u, hu⟩)).im ≤ 0)
    (hA : ∀ d : Fin mA, ∀ u ∈ (closedFace {vA d.castSucc, vA d.succ} : Set (_ → ℝ)),
      ∀ hu : u ∈ A.complex.stdRealization, u ≠ Pi.single (vA (Fin.last mA)) 1 →
        (∃ w, A.toHomeomorph ⟨u, hu⟩ = Sum.inl w ∧
          (∀ z, w ≠ m.inCollar (halfLineMk 0, z)) ∧ (ι w).im ≤ 0) ∨
        ∃ c, A.toHomeomorph ⟨u, hu⟩ = Sum.inr c ∧
          (cylinderDiffeomorph circle c).2 = (1 : Circle) ∧
          c ≠ (cylinder circle).inCollar (halfLineMk 0, (1 : Circle)))
    {α : ℝ → (seamedLeft m).carrier}
    (hα : IsPathCurve (L := C.complex) C.toHomeomorph (gluedPath gA gR vA vR) α) :
    IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) (α 0) (α 1) α := by
  refine IsPathCurve.isLowerArc (L := C.complex) (Nat.succ_pos _)
    (h.gluedPath_injective hvA hvR) hα fun c y hy hyC h0 h1 => ?_
  rcases h.gluedPath_point hR₁ hA₀ hx hAe hRe c hy hyC with
    ⟨d, u, hu, hud, hyu, e⟩ | ⟨s, hu, e⟩ | ⟨d, u, hu, hud, hyu, e⟩
  · rw [e]
    have hne : (u : _ → ℝ) ≠ Pi.single (vR 0) 1 := fun e' => h0 <| by
      rw [← hyu, gluedPath_of_le (d := 0) rfl]
      show affineImage gR (u : _ → ℝ) = _
      rw [e', affineImage_single]
    obtain ⟨hne', him⟩ := hR d u hud hu hne
    exact seamedLeft_outer_lower hM hne' him
  · rw [e]
    obtain ⟨e₁, e₂⟩ := seamedLeft_seam hM hs
      (c := toPrismSpace 1 _ (s, T.toHomeomorph ⟨_, hu⟩)) (hmark hu)
    exact ⟨e₂, e₁.le⟩
  · rw [e]
    have hne : (u : _ → ℝ) ≠ Pi.single (vA (Fin.last mA)) 1 := fun e' => h1 <| by
      rw [← hyu, gluedPath_of_lt (d := Fin.last mA) (by simp; omega)]
      show affineImage gA (u : _ → ℝ) = _
      rw [e', affineImage_single]
    rcases hA d u hud hu hne with ⟨w, hw, hne', him⟩ | ⟨c', hc', hc1, hc0⟩
    · simp only [Function.comp_apply, hw]
      exact seamedLeft_pants_lower hM hs hne' him
    · simp only [Function.comp_apply, hc']
      obtain ⟨e₁, e₂⟩ := seamedLeft_cylinder hM hc1
      exact ⟨fun hr => hc0 (e₂ hr), e₁.le⟩

/-- **The paths of the seamed right tree.**  The path of the outer pants leaves the mark and stays
in the closed lower half off the outgoing end, that of the other part does so in the inner pants
off the incoming ends or runs in the identity over the mark.  Through the seam over a mark they
make a lower arc. -/
theorem isLowerArc_gluedPath_right (hM : IsTreeModels m ι ιC ιL ιR) (hs : IsStandardPants m ι)
    {C : TriangulationB (seamedRight m).carrier}
    {A : TriangulationB (homSum (𝟙 (CobBicat.of circle)) m).carrier} {R : TriangulationB m.carrier}
    {T : TriangulationB (circle.sum circle).carrier} {a : Fin T.numVertices → Fin A.numVertices}
    {b : Fin T.numVertices → Fin R.numVertices}
    {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
    (h : IsPrismGlued (m := 1) C A R T a b
      (glueL _ m ∘ glueL (homSum (𝟙 (CobBicat.of circle)) m)
        (cylinder (circle.sum circle))) (glueR _ m)
      (glueL _ m ∘ glueR (homSum (𝟙 (CobBicat.of circle)) m)
        (cylinder (circle.sum circle))) gA gR)
    {mA mR : ℕ} {vA : Fin (mA + 1) → Fin A.numVertices} {vR : Fin (mR + 1) → Fin R.numVertices}
    (hvA : Function.Injective vA) (hvR : Function.Injective vR) {x : Fin T.numVertices}
    (hR₁ : vR (Fin.last mR) = b x) (hA₀ : vA 0 = a x) (hx : {x} ∈ T.faces)
    (hmark : ∀ hu : Pi.single x (1 : ℝ) ∈ T.complex.stdRealization,
      Sum.elim id id (T.toHomeomorph ⟨_, hu⟩) = (1 : Circle))
    (hAe : ∀ d : Fin mA, ({vA d.castSucc, vA d.succ} : Finset _) ∈ A.faces)
    (hRe : ∀ d : Fin mR, ({vR d.castSucc, vR d.succ} : Finset _) ∈ R.faces)
    (hR : ∀ d : Fin mR, ∀ u ∈ (closedFace {vR d.castSucc, vR d.succ} : Set (_ → ℝ)),
      ∀ hu : u ∈ R.complex.stdRealization, u ≠ Pi.single (vR 0) 1 →
        (∀ z, R.toHomeomorph ⟨u, hu⟩ ≠ m.outCollar (halfLineMk 0, z)) ∧
          (ι (R.toHomeomorph ⟨u, hu⟩)).im ≤ 0)
    (hA : ∀ d : Fin mA, ∀ u ∈ (closedFace {vA d.castSucc, vA d.succ} : Set (_ → ℝ)),
      ∀ hu : u ∈ A.complex.stdRealization, u ≠ Pi.single (vA (Fin.last mA)) 1 →
        (∃ w, A.toHomeomorph ⟨u, hu⟩ = Sum.inr w ∧
          (∀ z, w ≠ m.inCollar (halfLineMk 0, z)) ∧ (ι w).im ≤ 0) ∨
        ∃ c, A.toHomeomorph ⟨u, hu⟩ = Sum.inl c ∧
          (cylinderDiffeomorph circle c).2 = (1 : Circle) ∧
          c ≠ (cylinder circle).inCollar (halfLineMk 0, (1 : Circle)))
    {α : ℝ → (seamedRight m).carrier}
    (hα : IsPathCurve (L := C.complex) C.toHomeomorph (gluedPath gA gR vA vR) α) :
    IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) (α 0) (α 1) α := by
  refine IsPathCurve.isLowerArc (L := C.complex) (Nat.succ_pos _)
    (h.gluedPath_injective hvA hvR) hα fun c y hy hyC h0 h1 => ?_
  rcases h.gluedPath_point hR₁ hA₀ hx hAe hRe c hy hyC with
    ⟨d, u, hu, hud, hyu, e⟩ | ⟨s, hu, e⟩ | ⟨d, u, hu, hud, hyu, e⟩
  · rw [e]
    have hne : (u : _ → ℝ) ≠ Pi.single (vR 0) 1 := fun e' => h0 <| by
      rw [← hyu, gluedPath_of_le (d := 0) rfl]
      show affineImage gR (u : _ → ℝ) = _
      rw [e', affineImage_single]
    obtain ⟨hne', him⟩ := hR d u hud hu hne
    exact seamedRight_outer_lower hM hne' him
  · rw [e]
    obtain ⟨e₁, e₂⟩ := seamedRight_seam hM hs
      (c := toPrismSpace 1 _ (s, T.toHomeomorph ⟨_, hu⟩)) (hmark hu)
    exact ⟨e₂, e₁.le⟩
  · rw [e]
    have hne : (u : _ → ℝ) ≠ Pi.single (vA (Fin.last mA)) 1 := fun e' => h1 <| by
      rw [← hyu, gluedPath_of_lt (d := Fin.last mA) (by simp; omega)]
      show affineImage gA (u : _ → ℝ) = _
      rw [e', affineImage_single]
    rcases hA d u hud hu hne with ⟨w, hw, hne', him⟩ | ⟨c', hc', hc1, hc0⟩
    · simp only [hw]
      exact seamedRight_pants_lower hM hs hne' him
    · simp only [hc']
      obtain ⟨e₁, e₂⟩ := seamedRight_cylinder hM hc1
      exact ⟨fun hr => hc0 (e₂ hr), e₁.le⟩

end ShortProofs.TuraevViroExtended

end
