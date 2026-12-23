/-
Two successive colours of a trisection diagram in the boundary of the model.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Kuperberg.NodeOfCircles
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Halves
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Trisection.Proofs.Move.Colour

/-!
# Two successive colours of a diagram in the boundary of the model

The colours `c` and `c + 1` of a trisection diagram are a Heegaard diagram of the boundary of
`Trisection.model (k c)`.  The surface is made smooth there, with a collar and the curves bounding
discs on its two sides.

## Main result

* `Trisection.exists_isLevel`
-/

open Set Function Metric Topology Manifold3 HandleCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Trisection

/-- The curves `γ` on the surface with the collar `C` bound embedded discs in `H`. -/
def BoundDiscs {S Y : Type*} [TopologicalSpace Y] {g : ℕ} (C : S × ℝ → Y) (H : Set Y)
    (γ : Fin g → Circle → S) : Prop :=
  ∀ i, ∃ D : closedBall (0 : ℂ) 1 → Y, IsEmbedding D ∧ range D ⊆ H ∧
    (∀ z : closedBall (0 : ℂ) 1, D z ∈ range (fun x => C (x, 0)) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = C (γ i u, 0)

/-- The surface of the diagram with its collar `C` splits the boundary of the model in the side `V`,
in which the curves of the colour `c + 1` bound discs, and the other one, where those of the colour
`c` do. -/
structure IsLevel (T : Diagram) (c : Fin 3)
    (C : T.surface.carrier × ℝ → (PieceSplitting.boundary (T.k c)).carrier)
    (V : Set (PieceSplitting.boundary (T.k c)).carrier) : Prop where
  /-- The surface has a collar and bounds the side. -/
  isSideCollar : Canon.IsSideCollar C V
  /-- The side is a handlebody. -/
  isSmoothHandlebody_closure : IsSmoothHandlebody T.genus (closure V)
  /-- The other side is a handlebody. -/
  isSmoothHandlebody_compl : IsSmoothHandlebody T.genus Vᶜ
  /-- The curves of the colour `c + 1` bound discs in the side. -/
  boundDiscs_closure : BoundDiscs C (closure V) (T.curve (c + 1))
  /-- The curves of the colour `c` bound discs in the other side. -/
  boundDiscs_compl : BoundDiscs C Vᶜ (T.curve c)

/-- **Two successive colours of a diagram** are the curves of a smooth surface in the boundary of
the model. -/
theorem exists_isLevel (T : Diagram) (c : Fin 3) : ∃ C V, IsLevel T c C V := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := T.isTrisectionDiagram c
  have := compactSpace_diagramSurface T
  have := DiagramModels.connectedSpace_surface T
  let S : Canon.ClosedOrientedManifold 2 :=
    { carrier := T.surface.carrier, orientation := T.surface.orientation.toOther }
  have : ConnectedSpace S.carrier := DiagramModels.connectedSpace_surface T
  obtain ⟨a, ha⟩ := exists_cutVertex_colour T (c + 1)
  obtain ⟨b, hb⟩ := exists_cutVertex_colour T c
  let B := PieceSplitting.boundary (T.k c)
  let e := (PieceSplitting.frontierHomeomorph (T.k c)).symm
  have hd' := hd.image e
  have hdisc : ∀ {U : Set B.carrier} {γ : Circle → B.carrier} {V : Set B.carrier},
      (∃ D : closedBall (0 : ℂ) 1 → B.carrier, IsEmbedding D ∧ range D ⊆ U ∧
        (∀ z : closedBall (0 : ℂ) 1, D z ∈ V ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = γ u) →
      ∃ D : C(closedBall (0 : ℂ) 1, U),
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : B.carrier) = γ u :=
    fun ⟨D, hD, hDU, _, hDγ⟩ => ⟨⟨fun z => ⟨D z, hDU (mem_range_self z)⟩,
      hD.continuous.subtype_mk _⟩, hDγ⟩
  have hrange : ∀ d i, (Standard.colourCurve T d i).range = range (T.curve d i) := fun d i =>
    Canon.SimpleClosedCurve.range_ofCircle _
  have hrι : range (e ∘ j) = e '' H₂ ∩ e '' H₁ := by
    rw [range_comp, hr, image_inter e.injective, inter_comm]
  obtain ⟨M, N, φ, ε, -, Ψ, -, -, -, -, -, -, hΨ, hΨU, hΨV⟩ :=
    Canon.CutVertex.exists_node_zeros_of_boundingCircles (S := S) (T := B) a b
      (ι := e ∘ j) (e.isEmbedding.comp hj)
      (Bridge.isHeegaardSplitting_toOther hd'.isHeegaardSplitting.symm) hrι
      (fun i => by
        obtain ⟨D, hD⟩ := hdisc (hd'.upper_bounds i)
        exact ⟨_, D, hd'.upper_isEmbedding i, by rw [ha, hrange, ← range_comp]; rfl, hD⟩)
      (fun i => by
        obtain ⟨D, hD⟩ := hdisc (hd'.lower_bounds i)
        exact ⟨_, D, hd'.lower_isEmbedding i, by rw [hb, hrange, ← range_comp]; rfl, hD⟩)
  have : ConnectedSpace B.carrier := PieceSplitting.connectedSpace_boundary
  have : ConnectedSpace M.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  obtain ⟨Φ⟩ := Canon.nonempty_diffeomorph_of_homeomorph M.orientation B.orientation Ψ
  have hC := (N.middle.isSideCollar_comp φ).image Φ
  set C := Φ ∘ N.middle.collar ∘ φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  have hC0 (x : T.surface.carrier) : C (x, 0) = Φ (Ψ.symm (e (j x))) :=
    congrArg Φ (Ψ.eq_symm_apply.2 (hΨ x))
  have hg : N.genus = T.genus :=
    (by simpa using (Fintype.card_congr ε).symm : (N.flow.zeros 1).card = T.genus)
  have hs : IsSmoothHeegaardSplitting T.genus _ _ :=
    hg ▸ (Bridge.isSmoothHeegaardSplitting_node N).image Φ
  have hcl : Φ '' closure N.middle.lowSide = closure (Φ '' N.middle.lowSide) :=
    Φ.toHomeomorph.image_closure _
  have hco : Φ '' N.middle.lowSideᶜ = (Φ '' N.middle.lowSide)ᶜ := image_compl_eq Φ.bijective
  have key {A : Set M.carrier} {W W' : Set B.carrier} {γ : Fin T.genus → Circle → T.surface.carrier}
      (hA : Ψ '' A = W) (hW : range (e ∘ j) = W ∩ W')
      (h : ∀ i, ∃ D : closedBall (0 : ℂ) 1 → B.carrier, IsEmbedding D ∧ range D ⊆ W ∧
        (∀ z : closedBall (0 : ℂ) 1, D z ∈ W' ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = e (j (γ i u))) :
      BoundDiscs C (Φ '' A) γ := by
    intro i
    obtain ⟨D, h1, h2, h3, h4⟩ := h i
    refine ⟨fun z => Φ (Ψ.symm (D z)), Φ.toHomeomorph.isEmbedding.comp (Ψ.symm.isEmbedding.comp h1),
      ?_, fun z => ?_, fun z u hz =>
        (congrArg (fun y => Φ (Ψ.symm y)) (h4 z u hz)).trans (hC0 _).symm⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨y, hy, hy'⟩ := hA.ge (h2 (mem_range_self z))
      exact ⟨y, hy, congrArg Φ (Ψ.eq_symm_apply.2 hy')⟩
    · rw [← h3 z]
      have h5 : D z ∈ W' ↔ D z ∈ range (e ∘ j) := by
        rw [hW, mem_inter_iff, and_iff_right (h2 (mem_range_self z))]
      rw [h5]
      constructor
      · rintro ⟨x, hx⟩
        have hx : C (x, 0) = Φ (Ψ.symm (D z)) := hx
        rw [hC0] at hx
        exact ⟨x, Ψ.symm.injective (Φ.injective hx)⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (hC0 x).trans (congrArg (fun y => Φ (Ψ.symm y)) hx)⟩
  refine ⟨C, _, hC, hcl ▸ hs.isSmoothHandlebody_fst, hco ▸ hs.isSmoothHandlebody_snd,
    hcl ▸ key hΨU hrι hd'.upper_bounds, hco ▸ key hΨV (hrι.trans (inter_comm _ _)) hd'.lower_bounds⟩

end Trisection
