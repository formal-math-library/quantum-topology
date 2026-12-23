/-
The interior of the handlebody inside a manifold presented by a Kirby diagram.
-/
import Canon.Models.Published5.OpenHandlebody.Basic

/-!
# The interior of the handlebody in a presented manifold

* `Published5.exists_isHandlebodyEmbedding_of_presents`: a manifold presented by a diagram contains
  the interior of its handlebody; this is the whole interior of a manifold with boundary, and in a
  manifold without boundary it leaves out a compact hollow ball.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5

namespace StandardDiagram

variable (X : StandardDiagram)

/-- The handlebody of a diagram in standard position, with its boundary. -/
abbrev handlebody : Set (Kirby.Trace X.attachingMap) :=
  Kirby.Trace.hollow X.attachingMap (range X.centre) X.radius

/-- The boundary of the handlebody of a diagram in standard position. -/
abbrev handlebodyBoundary : Set (Kirby.Trace X.attachingMap) :=
  Kirby.Trace.hollowBoundary X.attachingMap (range X.centre) X.radius

/-- Maps that exhibit the interior of the handlebody fill the image of the whole map. -/
theorem handlebodyImage_eq_range {W : Type*} {g : EuclideanSpace ℝ (Fin 4) → W}
    {η : Fin X.numHandles → ℂ × ℂ → W} {φ : X.openHandlebody → W}
    (hg : ∀ (x : X.openHandlebody) (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Kirby.Trace.ball X.attachingMap p = x → g p = φ x)
    (hη : ∀ (x : X.openHandlebody) (j : Fin X.numHandles)
      (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      Kirby.Trace.handle X.attachingMap j q = x → η j (q.1, q.2) = φ x) :
    X.handlebodyImage g η = range φ := by
  ext y
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨j, q, hq, rfl⟩)
    · exact ⟨⟨_, hp⟩, (hg ⟨_, hp⟩ p rfl).symm⟩
    · exact ⟨⟨_, hq⟩, (hη ⟨_, hq⟩ j q rfl).symm⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    rcases Kirby.Trace.exists_ball_or_handle _ x with ⟨p, rfl⟩ | ⟨j, q, rfl⟩
    · exact Or.inl ⟨p, hx, hg ⟨_, hx⟩ p rfl⟩
    · exact Or.inr ⟨j, q, hx, hη ⟨_, hx⟩ j q rfl⟩

/-- An embedding of the handlebody with its boundary, restricted to the interior. -/
theorem range_restrict {W : Type*} {φ : X.handlebody → W} (hφ : Function.Injective φ) :
    range (fun x : X.openHandlebody => φ ⟨x.1, x.2.1⟩) =
      range φ \ φ '' {x | x.1 ∈ X.handlebodyBoundary} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨mem_range_self _, fun ⟨z, hz, hzx⟩ => x.2.2 ?_⟩
    rw [hφ hzx] at hz
    exact hz
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x.1, x.2, fun hb => hx ⟨x, hb, rfl⟩⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- An embedding of the handlebody with its boundary that takes the interior onto an open set of
interior points, near which it is smooth, exhibits the interior of the handlebody. -/
theorem isHandlebodyEmbedding_of_isEmbedding {φ : X.handlebody → W}
    {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin X.numHandles → ℂ × ℂ → W} (hφ : IsEmbedding φ)
    (hopen : IsOpen (range φ \ φ '' {x | x.1 ∈ X.handlebodyBoundary}))
    (hint : range φ \ φ '' {x | x.1 ∈ X.handlebodyBoundary} ⊆ I.interior W)
    (hg : ∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : X.handlebody),
      x.1 = Kirby.Trace.ball X.attachingMap p → g p = φ x)
    (hη : ∀ (j : Fin X.numHandles) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
      (x : X.handlebody), x.1 = Kirby.Trace.handle X.attachingMap j q → η j (q.1, q.2) = φ x)
    (hsm : ∀ p ∈ Kirby.hollowBall (range X.centre) X.radius, I.IsInteriorPoint (g p) →
      ContMDiffAt (𝓡 4) I ∞ g p)
    (hor : ∀ p ∈ Kirby.hollowBall (range X.centre) X.radius, I.IsInteriorPoint (g p) →
      (Manifold.Orientation.euclidean 4).PreservesAt o g p)
    (hηs : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, I.IsInteriorPoint (η j q) →
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) I ∞ (η j) q)
    (hηb : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, I.IsInteriorPoint (η j q) →
      Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) I (η j) q)) :
    X.IsHandlebodyEmbedding o g η ∧
      X.handlebodyImage g η = range φ \ φ '' {x | x.1 ∈ X.handlebodyBoundary} := by
  set φ' : X.openHandlebody → W := fun x => φ ⟨x.1, x.2.1⟩
  have hr : range φ' = _ := X.range_restrict hφ.injective
  have hg' : ∀ (x : X.openHandlebody) (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Kirby.Trace.ball X.attachingMap p = x → g p = φ' x := fun x p hx => hg p ⟨x.1, x.2.1⟩ hx.symm
  have hη' : ∀ (x : X.openHandlebody) (j : Fin X.numHandles)
      (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      Kirby.Trace.handle X.attachingMap j q = x → η j (q.1, q.2) = φ' x :=
    fun x j q hx => hη j q ⟨x.1, x.2.1⟩ hx.symm
  have hin : ∀ x, I.IsInteriorPoint (φ' x) := fun x => hint (hr ▸ mem_range_self x)
  refine ⟨⟨⟨φ', ⟨hφ.comp (IsEmbedding.inclusion sdiff_subset), hr ▸ hopen⟩, hg', hη'⟩,
    fun p hp => ?_, fun j q hq => ?_, fun p _ hp => ?_⟩, (X.handlebodyImage_eq_range hg' hη').trans hr⟩
  · have hp' := (X.ball_mem_hollow_iff p).1 hp.1
    have hi : I.IsInteriorPoint (g p) := hg' ⟨_, hp⟩ p rfl ▸ hin _
    obtain ⟨A, hA, -⟩ := hor p hp' hi
    have hs := hsm p hp' hi
    exact ⟨hs.contMDiffWithinAt, _, (hs.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
      (funext hA : ⇑A = _) ▸ A.bijective⟩
  · have hi : I.IsInteriorPoint (η j (q.1, q.2)) := hη' ⟨_, hq⟩ j q rfl ▸ hin _
    have hs := hηs j (q.1, q.2) ⟨q.1.2, q.2.2⟩ hi
    exact ⟨hs.contMDiffWithinAt, _, (hs.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
      hηb j (q.1, q.2) ⟨q.1.2, q.2.2⟩ hi⟩
  · exact hor p ((X.ball_mem_hollow_iff p).1 hp.1) (hg' ⟨_, hp⟩ p rfl ▸ hin _)

end StandardDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- A manifold presented by a Kirby diagram contains the interior of the handlebody of an isotopic
diagram in standard position.  For a manifold with boundary it is the interior of the manifold, for
a manifold without boundary its complement is a hollow ball. -/
theorem exists_isHandlebodyEmbedding_of_presents {D : HandleCalculus.KirbyDiagram}
    (h : D.Presents W o) :
    ∃ X : StandardDiagram, D.IsIsotopic X.toKirbyDiagram ∧
      ∃ (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin X.numHandles → ℂ × ℂ → W),
        X.IsHandlebodyEmbedding o g η ∧
        (X.handlebodyImage g η = I.interior W ∨
          I.boundary W = ∅ ∧ ∃ (S : Set ℂ) (ε : ℝ) (ψ : Kirby.hollowBall S ε → W),
            Kirby.IsDotConfiguration S ε ∧ IsClosedEmbedding ψ ∧
              range ψ = (X.handlebodyImage g η)ᶜ) := by
  obtain ⟨D', hD', -, T, c, ε, m, f, hS, hf, hd1, hd2, h⟩ := h
  rw [image_eq_range] at hS h
  obtain ⟨φ, g, η, hφ, hg, hsm, hor, hη, hηs, hηb, hW⟩ := h
  let X : StandardDiagram :=
    ⟨D', T, fun i => c i, ε, hS, fun i => (hd1 i i.2).2, hd2, m, f, hf⟩
  let φ₀ : X.handlebody → W := φ
  have hcases : range φ₀ \ φ₀ '' {x | x.1 ∈ X.handlebodyBoundary} = I.interior W ∨
      I.boundary W = ∅ ∧ ∃ (S : Set ℂ) (ε : ℝ) (ψ : Kirby.hollowBall S ε → W),
        Kirby.IsDotConfiguration S ε ∧ IsClosedEmbedding ψ ∧
          range ψ = (range φ₀ \ φ₀ '' {x | x.1 ∈ X.handlebodyBoundary})ᶜ := by
    rcases hW with ⟨hun, hbd, -⟩ | ⟨hbd, S', ε', ψ, hS', hψ, hun, hin, -⟩
    · left
      have hun' : range φ₀ = univ := hun
      have hbd' : I.boundary W = φ₀ '' {x | x.1 ∈ X.handlebodyBoundary} := hbd
      rw [hun', ← I.compl_boundary, hbd', compl_eq_univ_sdiff]
    · refine Or.inr ⟨hbd, S', ε', ψ, hS', hψ, ?_⟩
      have hin' : range φ₀ ∩ range ψ = φ₀ '' {x | x.1 ∈ X.handlebodyBoundary} := hin
      rw [← hin']
      ext y
      have hy : y ∈ range φ₀ ∪ range ψ := (show range φ₀ ∪ range ψ = univ from hun) ▸ mem_univ y
      simp only [mem_compl_iff, mem_sdiff, mem_inter_iff, mem_union] at hy ⊢
      tauto
  have hopen : IsOpen (range φ₀ \ φ₀ '' {x | x.1 ∈ X.handlebodyBoundary}) := by
    rcases hcases with h | ⟨-, S', ε', ψ, -, hψ, h⟩
    · exact h ▸ I.isOpen_interior (n := ∞) (by simp)
    · exact isClosed_compl_iff.1 (h ▸ hψ.isClosed_range)
  have hint : range φ₀ \ φ₀ '' {x | x.1 ∈ X.handlebodyBoundary} ⊆ I.interior W := by
    rcases hcases with h | ⟨h, -⟩
    · exact h.le
    · rw [← I.compl_boundary, h, compl_empty]
      exact subset_univ _
  obtain ⟨h1, h2⟩ := X.isHandlebodyEmbedding_of_isEmbedding (φ := φ₀) (g := g) (η := η) (o := o)
    hφ.isEmbedding hopen hint hg hη (fun p hp h => hsm p hp (Or.inr h))
    (fun p hp h => hor p hp (Or.inr h)) (fun j q hq h => hηs j q hq (Or.inr h))
    fun j q hq h => hηb j q hq (Or.inr h)
  exact ⟨X, hD', g, η, h1, h2 ▸ hcases⟩

end Published5

end
