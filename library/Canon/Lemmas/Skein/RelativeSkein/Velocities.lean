/-
Oriented relative links without framing, seen through their positive velocities.
-/
import Canon.Skein.Module.RelativeSkein

/-!
# Positive velocities of oriented relative links

For links that are oriented and not framed the second vectors of a figure are arbitrary, so a
figure is determined by the set of positive velocities of its curves.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelativeLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {inputs outputs : Finset M}
  {ν : ∀ x : M, TangentSpace I x}

/-- The positive velocities of an oriented relative link. -/
def velocities (T : RelativeLink I M LinkStructure.orientedOnly inputs outputs ν) :
    Set (TangentBundle I M) :=
  {w | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ),
    w = ⟨T.arc i t, c • mfderivWithin 𝓘(ℝ, ℝ) I (T.arc i) (Icc 0 1) t (1 : ℝ)⟩} ∪
  {w | ∃ j t, ∃ c > (0 : ℝ),
    w = ⟨T.loops j t, c • mfderiv 𝓘(ℝ, ℝ) I (T.loops j) t (1 : ℝ)⟩}

/-- The positive velocities of a family of curves in `ℝ³`. -/
def pictureVelocities {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  {w | ∃ i t, ∃ c > (0 : ℝ), w = ⟨γ i t, c • deriv (γ i) t⟩}

omit [IsManifold I ∞ M] in
/-- An oriented unframed point figure consists of the positive velocities with any second vector. -/
theorem mem_pointFigure_orientedOnly {x : M} {v : TangentSpace I x}
    {f : LinkStructure.orientedOnly.framed → TangentSpace I x}
    {z : Σ y : M, TangentSpace I y × TangentSpace I y} :
    z ∈ pointFigure LinkStructure.orientedOnly x v f ↔
      ∃ c > (0 : ℝ), (⟨z.1, z.2.1⟩ : TangentBundle I M) = ⟨x, c • v⟩ := by
  constructor
  · rintro ⟨c, u, -, hc, -, rfl⟩
    exact ⟨c, hc rfl, rfl⟩
  · obtain ⟨y, a, b⟩ := z
    rintro ⟨c, hc, h⟩
    dsimp only at h
    obtain ⟨rfl, h'⟩ := Bundle.TotalSpace.mk.inj h
    obtain rfl := eq_of_heq h'
    exact ⟨c, b, hc.ne', fun _ => hc, fun h => absurd h Bool.false_ne_true, rfl⟩

/-- The figure of an oriented unframed link is given by its positive velocities. -/
theorem mem_figure_iff {T : RelativeLink I M LinkStructure.orientedOnly inputs outputs ν}
    {z : Σ y : M, TangentSpace I y × TangentSpace I y} :
    z ∈ T.figure ↔ (⟨z.1, z.2.1⟩ : TangentBundle I M) ∈ T.velocities := by
  simp only [figure, mem_union, mem_iUnion, mem_pointFigure_orientedOnly, velocities,
    mem_ofPred_eq, exists_prop]

/-- An oriented picture is given by its positive velocities. -/
theorem mem_orientedPicture_iff {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {z : Σ y : EuclideanSpace ℝ (Fin 3),
      TangentSpace (𝓡 3) y × TangentSpace (𝓡 3) y} :
    z ∈ orientedPicture γ ↔
      (⟨z.1, z.2.1⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∈ pictureVelocities γ := by
  simp only [orientedPicture, pictureFigure, mem_iUnion]
  exact exists_congr fun i => exists_congr fun t => mem_pointFigure_orientedOnly

/-- A picture is read off the velocities. -/
theorem hasPicture_of_velocities {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ∀ p, Function.Surjective (mfderiv (𝓡 3) I φ p))
    {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {T : RelativeLink I M LinkStructure.orientedOnly inputs outputs ν}
    (h : {w ∈ T.velocities | w.1 ∈ φ '' standardBall} =
      tangentMap (𝓡 3) I φ '' {w ∈ pictureVelocities γ | w.1 ∈ standardBall}) :
    T.HasPicture φ (orientedPicture γ) := by
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    obtain ⟨⟨p, v⟩, ⟨hp, hpb⟩, he⟩ :=
      (Set.ext_iff.1 h ⟨z.1, z.2.1⟩).1 ⟨mem_figure_iff.1 hz, hb⟩
    obtain ⟨y, a, b⟩ := z
    obtain ⟨rfl, h'⟩ := Bundle.TotalSpace.mk.inj he
    obtain ⟨u, rfl⟩ := hφ p b
    refine ⟨⟨p, v, u⟩, ⟨mem_orientedPicture_iff.2 hp, hpb⟩, ?_⟩
    cases h'
    rfl
  · rintro ⟨⟨p, v, u⟩, ⟨hp, hpb⟩, rfl⟩
    have h' := (Set.ext_iff.1 h (tangentMap (𝓡 3) I φ ⟨p, v⟩)).2
      ⟨⟨p, v⟩, ⟨mem_orientedPicture_iff.1 hp, hpb⟩, rfl⟩
    exact ⟨mem_figure_iff.2 h'.1, h'.2⟩

/-- An empty picture: the link misses the ball. -/
theorem hasPicture_empty {φ : EuclideanSpace ℝ (Fin 3) → M}
    {T : RelativeLink I M LinkStructure.orientedOnly inputs outputs ν}
    (h : ∀ w ∈ T.velocities, w.1 ∉ φ '' standardBall) :
    T.HasPicture φ ∅ := by
  simp only [HasPicture, mem_empty_iff_false, false_and, ofPred_false, image_empty]
  exact eq_empty_of_forall_notMem fun z hz => h _ (mem_figure_iff.1 hz.1) hz.2

/-- Two links coincide outside a ball when their velocities do. -/
theorem coincideOutside_of_velocities {φ : EuclideanSpace ℝ (Fin 3) → M}
    {T T' : RelativeLink I M LinkStructure.orientedOnly inputs outputs ν}
    (h : {w ∈ T.velocities | w.1 ∉ φ '' standardBall} =
      {w ∈ T'.velocities | w.1 ∉ φ '' standardBall}) :
    CoincideOutside φ T T' := by
  ext z
  have hz := Set.ext_iff.1 h ⟨z.1, z.2.1⟩
  simp only [mem_ofPred_eq, mem_figure_iff] at hz ⊢
  exact hz

end Skein.RelativeLink

end
