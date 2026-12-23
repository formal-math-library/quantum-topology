/-
Triangulations glued along prisms, with renamed parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedSum

/-!
# Renamed parts of a prism

When the vertices of two parts and of the curve between them are renamed, the new order agreeing
with the old one on every simplex of the curve, the triangulations glued along the prisms differ
by the names of the vertices.

## Main results

* `ShortProofs.TuraevViro.IsPrismGlued.exists_equiv`: the renaming of the glued triangulation.
-/

open Set Function TriangulationB DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open _root_.TuraevViro

variable {m : ℕ} {X XA XR Y X₁ XA₁ XR₁ Y₁ : Type*} [TopologicalSpace X] [TopologicalSpace XA]
  [TopologicalSpace XR] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [TopologicalSpace X₁] [TopologicalSpace XA₁] [TopologicalSpace XR₁] [TopologicalSpace Y₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₁]
  {C : TriangulationB X} {A : TriangulationB XA} {R : TriangulationB XR}
  {T : TriangulationB Y} {a : Fin T.numVertices → Fin A.numVertices}
  {b : Fin T.numVertices → Fin R.numVertices} {jA : XA → X} {jR : XR → X}
  {jT : PrismSpace m Y → X} {gA : Fin A.numVertices → Fin C.numVertices}
  {gR : Fin R.numVertices → Fin C.numVertices}
  {C₁ : TriangulationB X₁} {A₁ : TriangulationB XA₁} {R₁ : TriangulationB XR₁}
  {T₁ : TriangulationB Y₁} {a₁ : Fin T₁.numVertices → Fin A₁.numVertices}
  {b₁ : Fin T₁.numVertices → Fin R₁.numVertices} {jA₁ : XA₁ → X₁} {jR₁ : XR₁ → X₁}
  {jT₁ : PrismSpace m Y₁ → X₁} {gA₁ : Fin A₁.numVertices → Fin C₁.numVertices}
  {gR₁ : Fin R₁.numVertices → Fin C₁.numVertices}

/-- A bijection increasing on every simplex has an inverse increasing on every simplex. -/
theorem monotoneOn_symm {pT : Fin T₁.numVertices ≃ Fin T.numVertices}
    (hT : ∀ s, s.image pT ∈ T.faces ↔ s ∈ T₁.faces)
    (hmono : ∀ s ∈ T₁.faces, MonotoneOn pT (s : Set (Fin T₁.numVertices))) :
    ∀ s ∈ T.faces, MonotoneOn pT.symm (s : Set (Fin T.numVertices)) := by
  classical
  intro s hs x hx y hy hxy
  have hs₁ : s.image pT.symm ∈ T₁.faces := (hT _).1 (by simpa [Finset.image_image] using hs)
  by_contra hlt
  have h := hmono _ hs₁ (Finset.mem_image_of_mem _ hy) (Finset.mem_image_of_mem _ hx)
    (le_of_not_ge hlt)
  rw [pT.apply_symm_apply, pT.apply_symm_apply] at h
  exact hlt (le_of_eq (congrArg pT.symm (le_antisymm hxy h)))

/-- **Renamed parts give a renamed glued triangulation.** -/
theorem IsPrismGlued.exists_equiv (h : IsPrismGlued C A R T a b jA jR jT gA gR)
    (h₁ : IsPrismGlued C₁ A₁ R₁ T₁ a₁ b₁ jA₁ jR₁ jT₁ gA₁ gR₁)
    (pA : Fin A₁.numVertices ≃ Fin A.numVertices) (pR : Fin R₁.numVertices ≃ Fin R.numVertices)
    (pT : Fin T₁.numVertices ≃ Fin T.numVertices) (hpa : ∀ u, a (pT u) = pA (a₁ u))
    (hpb : ∀ u, b (pT u) = pR (b₁ u)) (hA : ∀ s, s.image pA ∈ A.faces ↔ s ∈ A₁.faces)
    (hR : ∀ s, s.image pR ∈ R.faces ↔ s ∈ R₁.faces)
    (hT : ∀ s, s.image pT ∈ T.faces ↔ s ∈ T₁.faces)
    (hmono : ∀ s ∈ T₁.faces, MonotoneOn pT (s : Set (Fin T₁.numVertices)))
    {φA : XA₁ → XA} {φR : XR₁ → XR} {φT : Y₁ → Y} {Φ : X₁ → X}
    (hAp : ∀ (x : stdSimplex ℝ (Fin A₁.numVertices))
      (hx : (x : Fin A₁.numVertices → ℝ) ∈ A₁.complex.stdRealization)
      (hy : (stdSimplex.map pA x : Fin A.numVertices → ℝ) ∈ A.complex.stdRealization),
      A.toHomeomorph ⟨_, hy⟩ = φA (A₁.toHomeomorph ⟨_, hx⟩))
    (hRp : ∀ (x : stdSimplex ℝ (Fin R₁.numVertices))
      (hx : (x : Fin R₁.numVertices → ℝ) ∈ R₁.complex.stdRealization)
      (hy : (stdSimplex.map pR x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization),
      R.toHomeomorph ⟨_, hy⟩ = φR (R₁.toHomeomorph ⟨_, hx⟩))
    (hTp : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
      (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
      (hy : (stdSimplex.map pT x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      T.toHomeomorph ⟨_, hy⟩ = φT (T₁.toHomeomorph ⟨_, hx⟩))
    (hΦA : ∀ p, Φ (jA₁ p) = jA (φA p)) (hΦR : ∀ p, Φ (jR₁ p) = jR (φR p))
    (hΦT : ∀ t y, Φ (jT₁ (toPrismSpace m Y₁ (t, y))) = jT (toPrismSpace m Y (t, φT y))) :
    ∃ ρ : Fin C₁.numVertices ≃ Fin C.numVertices, (∀ x, ρ (gA₁ x) = gA (pA x)) ∧
      (∀ y, ρ (gR₁ y) = gR (pR y)) ∧ (∀ s, s.image ρ ∈ C.faces ↔ s ∈ C₁.faces) ∧
      ∀ (x : stdSimplex ℝ (Fin C₁.numVertices))
        (hx : (x : Fin C₁.numVertices → ℝ) ∈ C₁.complex.stdRealization)
        (hy : (stdSimplex.map ρ x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization),
        C.toHomeomorph ⟨_, hy⟩ = Φ (C₁.toHomeomorph ⟨_, hx⟩) := by
  classical
  obtain ⟨f, hfA, hfR⟩ := h₁.exists_vertexMap (gA := gA) (gR := gR) (pA := pA) (pR := pR)
  obtain ⟨f', hfA', hfR'⟩ :=
    h.exists_vertexMap (gA := gA₁) (gR := gR₁) (pA := pA.symm) (pR := pR.symm)
  let ρ : Fin C₁.numVertices ≃ Fin C.numVertices :=
    { toFun := f
      invFun := f'
      left_inv := fun v => by
        rcases h₁.cover v with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · rw [hfA, hfA', pA.symm_apply_apply]
        · rw [hfR, hfR', pR.symm_apply_apply]
      right_inv := fun v => by
        rcases h.cover v with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · rw [hfA', hfA, pA.apply_symm_apply]
        · rw [hfR', hfR, pR.apply_symm_apply] }
  have hback : ∀ {n n' : ℕ} {K : Set (Finset (Fin n))} {K' : Set (Finset (Fin n'))}
      (p : Fin n ≃ Fin n'), (∀ s, s.image p ∈ K' ↔ s ∈ K) → ∀ s ∈ K', s.image p.symm ∈ K :=
    fun p hp s hs => (hp _).1 (by simpa [Finset.image_image] using hs)
  refine ⟨ρ, hfA, hfR, fun s => ⟨fun hs => ?_, fun hs => ?_⟩, fun x hx hy => ?_⟩
  · have := h₁.image_vertexMap_mem h (pT := pT.symm) hfA' hfR'
      (fun u => (pA.symm_apply_eq.2 ((congrArg a (pT.apply_symm_apply u)).symm.trans (hpa _))).symm)
      (fun u => (pR.symm_apply_eq.2 ((congrArg b (pT.apply_symm_apply u)).symm.trans (hpb _))).symm)
      (hback pA hA) (hback pR hR) (hback pT hT) (monotoneOn_symm hT hmono) hs
    rwa [Finset.image_image, show f' ∘ ρ = id from funext ρ.left_inv, Finset.image_id] at this
  · exact h.image_vertexMap_mem h₁ hfA hfR hpa hpb (fun t => (hA t).2) (fun t => (hR t).2)
      (fun t => (hT t).2) hmono hs
  · exact h.point_vertexMap h₁ hfA hfR hpa hpb pA.injective pR.injective pT.injective hmono
      (fun t => (hA t).2) (fun t => (hR t).2) (fun t => (hT t).2) hAp hRp hTp hΦA hΦR hΦT x hx hy

end ShortProofs.TuraevViro

end
