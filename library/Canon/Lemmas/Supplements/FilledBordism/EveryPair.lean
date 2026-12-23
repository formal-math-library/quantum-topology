/-
Every bordism between filled surfaces with a bounding 4-manifold is a filled cobordism.
-/
import Canon.Lemmas.Supplements.FilledBordism.FilledGluing
import Canon.Lemmas.Supplements.FilledBordism.PlacedBounding

/-!
# Every bordism with a bounding 4-manifold is a filled cobordism

A filled cobordism is a bordism `M` between two filled surfaces with a 4-manifold `W` that bounds it
together with the fillings.  `FurtherNotions.FilledCobordism` asks for a place of `W` among the bordisms
with coloured boundary as well.  Every pair `(M, W)` has such a place.

## Main definitions

* `Supplements.IsRounding F W e`: the 4-manifold `W` is that of the filled cobordism `F` with its
  corners rounded off.

## Main results

* `Supplements.exists_filledCobordism_of_pair`: every pair `(M, W)` is a filled cobordism.
-/

open Bundle Set BordismB FurtherNotions
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- The bordism of a filled cobordism, with a 4-manifold that bounds it and the two fillings. -/
def withBounding {A₀ A₁ : FurtherNotions.FilledSurface hφ} {f : A₀ ⟶ A₁}
    (F : FurtherNotions.FilledCobordism f)
    (W : Bounding (𝓡∂ 3) (glue (glue A₀.filling F.bordism) A₁.filling.reverse).carrier
      (glue (glue A₀.filling F.bordism) A₁.filling.reverse).orientation) :
    FilledCobordism ⟨A₀.surface, A₀.filling⟩ ⟨A₁.surface, A₁.filling⟩ := ⟨F.bordism, W⟩

/-- The 4-manifold `W`, which has a smooth boundary, is the bounding 4-manifold of the filled
cobordism `F` with its corners rounded off.  The homeomorphism `e` between them is an oriented
diffeomorphism away from the corners, which lie at the ends of the bordism.  It identifies the three
parts of the boundary of `W`, the two fillings and the bordism, with those of `F`. -/
structure IsRounding {A₀ A₁ : FurtherNotions.FilledSurface hφ} {f : A₀ ⟶ A₁}
    (F : FurtherNotions.FilledCobordism f)
    (W : Bounding (𝓡∂ 3) (glue (glue A₀.filling F.bordism) A₁.filling.reverse).carrier
      (glue (glue A₀.filling F.bordism) A₁.filling.reverse).orientation)
    (e : W.carrier ≃ₜ F.bounding.carrier) : Prop where
  inFilling_eq x : FurtherNotions.extend (F.boundingEmbedding (e (inFilling (withBounding F W) x))) =
    FurtherNotions.extend (A₀.embedding x)
  side_eq x : FurtherNotions.extend (F.boundingEmbedding (e (side (withBounding F W) x))) =
    FurtherNotions.extend (F.embedding x)
  outFilling_eq x : FurtherNotions.extend (F.boundingEmbedding (e (outFilling (withBounding F W) x))) =
    FurtherNotions.extend (A₁.embedding x)
  smooth x : x ∉ side (withBounding F W) '' (range F.bordism.inEnd ∪ range F.bordism.outEnd) →
    ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 3)) F.bounding.modelWithCorners ∞ e x ∧
    ContMDiffAt F.bounding.modelWithCorners ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ e.symm (e x) ∧
    W.orientation.PreservesAt F.bounding.orientation e x

variable (hφ)

/-- **Every bordism `M` between filled surfaces with a 4-manifold `W` that bounds it together with
the fillings is a filled cobordism.**  The two fillings have places among the bordisms with coloured
boundary, and there is a filled cobordism between them with the bordism `M` whose 4-manifold, with
its corners rounded off, is `W`. -/
theorem exists_filledCobordism_of_pair {N₀ N₁ : FilledSurface} (W : FilledCobordism N₀ N₁) :
    ∃ (A₀ A₁ : FurtherNotions.FilledSurface hφ) (f : A₀ ⟶ A₁) (F : FurtherNotions.FilledCobordism f)
      (Z : Bounding (𝓡∂ 3) (glue (glue A₀.filling F.bordism) A₁.filling.reverse).carrier
        (glue (glue A₀.filling F.bordism) A₁.filling.reverse).orientation)
      (e : Z.carrier ≃ₜ F.bounding.carrier),
      (⟨_, _, withBounding F Z⟩ : Σ N₀ N₁, FilledCobordism N₀ N₁) = ⟨N₀, N₁, W⟩ ∧
        IsRounding F Z e := by
  let H₀ := N₀.filling
  let M := W.bordism
  let H₁ := N₁.filling
  let D := glue H₀ M
  let K := glue D H₁.reverse
  have hK : BoundarylessManifold (𝓡∂ 3) K.carrier := by
    refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
    rw [BordismB.boundary_eq]
    exact union_empty_iff.2 ⟨eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => isEmptyElim p.2,
      eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => isEmptyElim p.2⟩
  -- the three parts of the boundary
  let i₀ : H₀.carrier → D.carrier := glueInl H₀ M
  let i : M.carrier → D.carrier := glueInr H₀ M
  let l : D.carrier → K.carrier := glueInl D H₁.reverse
  let ι₁ : H₁.carrier → K.carrier := glueInr D H₁.reverse
  have g : IsGluing H₀ M D i₀ i := isGluing_glue H₀ M
  have g' : IsGluing D H₁.reverse K l ι₁ := isGluing_glue D H₁.reverse
  have hl := g'.contMDiff_left
  obtain ⟨w₀, w₁, hw, hr₀, hrm, hr₁⟩ := exists_isSidePair g (fun _ => rfl) g'
  have h₀ : IsPart K.orientation {p | w₀ p ≤ 0} H₀.orientation (l ∘ i₀) :=
    ⟨hl.comp g.contMDiff_left, g'.injective_left.comp g.injective_left, hr₀, fun x =>
      Manifold.Orientation.PreservesAt.comp (M' := D.carrier) (g'.preserves_left _)
        (g.preserves_left x) (hl.mdifferentiableAt (by simp))
        (g.contMDiff_left.mdifferentiableAt (by simp))⟩
  have h : IsPart K.orientation {p | 0 ≤ w₀ p ∧ 0 ≤ w₁ p} M.orientation (l ∘ i) :=
    ⟨hl.comp g.contMDiff_right, g'.injective_left.comp g.injective_right, hrm, fun x =>
      Manifold.Orientation.PreservesAt.comp (M' := D.carrier) (g'.preserves_left _)
        (g.preserves_right x) (hl.mdifferentiableAt (by simp))
        (g.contMDiff_right.mdifferentiableAt (by simp))⟩
  have h₁ : IsPart (-K.orientation) {p | w₁ p ≤ 0} H₁.orientation ι₁ :=
    ⟨g'.contMDiff_right, g'.injective_right, hr₁,
      Manifold.Orientation.neg_preserves_iff.1 g'.preserves_right⟩
  obtain ⟨p, hp, B, r, j, e, hB, face₀, face, face₁, hsign, hs⟩ :=
    exists_placed_bounding hφ W.bounding hw h₀ h h₁
  obtain ⟨s, hsW, -⟩ := W.existsUnique_isSignature
  let A₀ : FurtherNotions.FilledSurface hφ := ⟨N₀.surface, H₀, _, r, _, face₀⟩
  let A₁ : FurtherNotions.FilledSurface hφ := ⟨N₁.surface, H₁, _, r, _, face₁⟩
  have hin : ∀ x, i (M.inEnd x) = i₀ (H₀.outEnd x) := fun x => ((g.eq_iff _ _).2 ⟨x, rfl, rfl⟩).symm
  have hout : ∀ x, l (i (M.outEnd x)) = ι₁ (H₁.outEnd x) := fun x =>
    (g'.eq_iff _ _).2 ⟨x, rfl, rfl⟩
  let J : K.carrier → Ambient := fun y =>
    FurtherNotions.extend (j (e (W.bounding.collar (halfLineMk 0, y))))
  have hcorner : ∀ x : W.bounding.carrier, x ∉ side W '' (range M.inEnd ∪ range M.outEnd) →
      ∀ p, w₀ p = 0 ∨ w₁ p = 0 → W.bounding.collar (halfLineMk 0, p) ≠ x := by
    rintro _ hx p hp rfl
    refine hx ?_
    rcases hp with hp | hp
    · obtain ⟨b, rfl⟩ := h.range_eq.ge (show 0 ≤ w₀ p ∧ 0 ≤ w₁ p from
        ⟨hp.ge, ((hw.eq_two p).resolve_left (by rw [hp]; norm_num)).ge.trans' zero_le_two⟩)
      obtain ⟨a, ha⟩ := h₀.range_eq.ge hp.le
      obtain ⟨y, -, hy⟩ := (g.eq_iff a b).1 (g'.injective_left ha)
      exact ⟨b, .inl ⟨y, hy.symm⟩, rfl⟩
    · obtain ⟨b, rfl⟩ := h.range_eq.ge (show 0 ≤ w₀ p ∧ 0 ≤ w₁ p from
        ⟨((hw.eq_two p).resolve_right (by rw [hp]; norm_num)).ge.trans' zero_le_two, hp.ge⟩)
      obtain ⟨a, ha⟩ := h₁.range_eq.ge hp.le
      obtain ⟨y, hy, -⟩ := (g'.eq_iff (i b) a).1 ha.symm
      exact ⟨b, .inr ⟨y, (g.injective_right hy).symm⟩, rfl⟩
  exact ⟨A₀, A₁, _,
    { bordism := M
      bounding := B
      signature := s
      isSignature := hsign s hsW
      cell := ClosedCells.cell hp
      source := ClosedCells.map_const_cell hp (vertexMap fun _ => 0)
      target := ClosedCells.map_const_cell hp (vertexMap Fin.last)
      homOfEdge_eq := rfl
      dim := r
      boundingEmbedding := j
      isWhole := hB
      embedding := _
      isFace := face
      embedding_inEnd := fun x => congrArg J (congrArg l (hin x))
      embedding_outEnd := fun x => congrArg J (hout x) },
    W.bounding, e, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun x hx => hs x (hcorner x hx)⟩

end Supplements

end
