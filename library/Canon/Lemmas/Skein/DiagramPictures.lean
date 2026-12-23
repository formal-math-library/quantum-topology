/-
The rewriting rules of stated diagrams hold in the stated skein module.
-/
import Canon.Skein.DiagramRewriting
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.TangleSkeinStack

/-!
# The pictures of the rewriting rules are pictures of the defining relations

A rewriting rule of the diamond lemma for the stated skein module is applied over a disc of the
surface: the picture fills the cylinder over the disc.  Such a picture is in particular a
picture of the corresponding defining relation of the stated skein module, which only asks for
the picture in a coordinate ball.  Hence every rule holds in the stated skein module.

## Main statements

* `Skein.standardDisc_eq`: the standard disc by the absolute values of the coordinates.
* `Skein.IsOrientedDisc.isOrientedBall_diagramChart`: the product chart of a chart of the
  surface and a change of heights is an oriented coordinate ball.
* `Skein.StatedTangle.IsDiagramCrossing.isSkeinTriple`,
  `Skein.StatedTangle.IsDiagramArcUnion.isTrivialArcUnion`,
  `Skein.StatedTangle.IsDiagramExchange.isStateExchange`: the pictures over a disc are pictures
  in a ball.
* `Skein.PositiveDiagram.Isotopic.isotopicB`: isotopic diagrams have isotopic tangles.
* `Skein.PositiveDiagram.toSkein`: the linear map from the free module on the classes of
  diagrams to the stated skein module.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Pictures over a disc and pictures in a ball -/

section Sets

variable {α β : Type*} {T T' C A : Set α} {P : Set β} {φ : β → α}

/-- If a set is a picture over a cylinder and the picture lies in a part of the cylinder, then
the set is that picture inside this part. -/
theorem inter_eq_image_of_inter_cylinder (hAC : A ⊆ C) (hPA : φ '' P ⊆ A)
    (h : T ∩ C = φ '' P) : T ∩ A = φ '' P := by
  refine Subset.antisymm (fun x hx => h ▸ ⟨hx.1, hAC hx.2⟩) fun x hx => ⟨?_, hPA hx⟩
  rw [← h] at hx
  exact hx.1

/-- Two sets that coincide away from a cylinder, and lie in a part of the cylinder where they
meet it, coincide away from this part. -/
theorem diff_eq_diff_of_diff_cylinder (hT : T ∩ C ⊆ A) (hT' : T' ∩ C ⊆ A)
    (h : T \ C = T' \ C) : T \ A = T' \ A := by
  ext x
  constructor
  · rintro ⟨hx, hxA⟩
    have hxC : x ∉ C := fun hxC => hxA (hT ⟨hx, hxC⟩)
    have : x ∈ T' \ C := h ▸ ⟨hx, hxC⟩
    exact ⟨this.1, hxA⟩
  · rintro ⟨hx, hxA⟩
    have hxC : x ∉ C := fun hxC => hxA (hT' ⟨hx, hxC⟩)
    have : x ∈ T \ C := h.symm ▸ ⟨hx, hxC⟩
    exact ⟨this.1, hxA⟩

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- The standard disc is the square of the points both of whose coordinates have absolute value
at most `3`. -/
theorem standardDisc_eq : standardDisc = {x | ∀ k, |x k| ≤ 3} := by
  ext x
  exact forall_congr' fun k => abs_le.symm

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The product chart sends the standard ball into the cylinder over the image of the standard
disc. -/
theorem diagramChart_image_standardBall_subset (ψ : EuclideanSpace ℝ (Fin 2) → S) (f : ℝ → ℝ) :
    diagramChart ψ f '' standardBall ⊆ Prod.fst ⁻¹' (ψ '' standardDisc) := by
  rintro _ ⟨p, hp, rfl⟩
  rw [standardDisc_eq]
  refine ⟨_, fun k => ?_, rfl⟩
  fin_cases k
  · exact hp 0
  · exact hp 1

omit [FiniteDimensional ℝ E] [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The product of a chart at the boundary and a change of heights sends the standard half-ball
into the cylinder over the image of the standard half-disc. -/
theorem prodMap_image_standardHalfBall_subset (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    Prod.map ψ f '' standardHalfBall ⊆ Prod.fst ⁻¹' (ψ '' standardHalfDisc) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.1, hp.1, rfl⟩

/-- The product chart of an orientation-preserving chart of the surface and a change of heights
is an oriented coordinate ball of the thickened surface. -/
theorem IsOrientedDisc.isOrientedBall_diagramChart {ψ : EuclideanSpace ℝ (Fin 2) → S}
    (hψ : IsOrientedDisc o ψ) {f : ℝ → ℝ} (hf : IsHeightChange f) :
    IsOrientedBall (thickenedOrientation o) (diagramChart ψ f) :=
  TangleStack.isOrientedBall_push
    (isOrientedBall_surfaceChart hψ.1 hψ.2.1 (standardDisc_eq ▸ hψ.2.2)) hf.1 hf.2

namespace StatedTangle

variable {Tp TA TB T T' T₁ T₂ T₃ : StatedSurfaceTangle I S} {μ ν : ℤˣ}

/-- A crossing over a disc of the surface, with its two smoothings, is a skein triple. -/
theorem IsDiagramCrossing.isSkeinTriple (h : IsDiagramCrossing o Tp TA TB) :
    IsSkeinTriple o Tp TA TB := by
  obtain ⟨ψ, f, hψ, hf, hstrip, hp, hA, hB, hpA, hpB, eA, eB⟩ := h
  have hsub := diagramChart_image_standardBall_subset ψ f
  have hP : ∀ P : Set (EuclideanSpace ℝ (Fin 3)),
      diagramChart ψ f '' (P ∩ standardBall) ⊆ diagramChart ψ f '' standardBall :=
    fun P => image_mono inter_subset_right
  refine ⟨diagramChart ψ f, hψ.isOrientedBall_diagramChart hf, hstrip,
    inter_eq_image_of_inter_cylinder hsub (hP _) hp,
    inter_eq_image_of_inter_cylinder hsub (hP _) hA,
    inter_eq_image_of_inter_cylinder hsub (hP _) hB,
    diff_eq_diff_of_diff_cylinder (hp ▸ hP _) (hA ▸ hP _) hpA,
    diff_eq_diff_of_diff_cylinder (hp ▸ hP _) (hB ▸ hP _) hpB, eA, eB⟩

omit [FiniteDimensional ℝ E] in
/-- A trivial arc in a half-disc of the surface is a trivial arc at the boundary. -/
theorem IsDiagramArcUnion.isTrivialArcUnion (h : IsDiagramArcUnion o μ ν T T') :
    IsTrivialArcUnion o μ ν T T' := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hbands, hends⟩ := h
  exact ⟨ψ, f, hψ, hf, hdisj.mono_left (prodMap_image_standardHalfBall_subset ψ f), hno, hbands,
    hends⟩

omit [FiniteDimensional ℝ E] in
/-- An exchange of states in a half-disc of the surface is an exchange of states at the
boundary. -/
theorem IsDiagramExchange.isStateExchange (h : IsDiagramExchange o μ ν T₁ T₂ T₃) :
    IsStateExchange o μ ν T₁ T₂ T₃ := by
  obtain ⟨ψ, f, hψ, hf, h1, h3, h13, h2, hno, e1, e2⟩ := h
  have hsub := prodMap_image_standardHalfBall_subset ψ f
  have hP : ∀ P : Set (EuclideanHalfSpace 2 × ℝ),
      Prod.map ψ f '' (P ∩ standardHalfBall) ⊆ Prod.map ψ f '' standardHalfBall :=
    fun P => image_mono inter_subset_right
  exact ⟨ψ, f, hψ, hf, inter_eq_image_of_inter_cylinder hsub (hP _) h1,
    inter_eq_image_of_inter_cylinder hsub (hP _) h3,
    diff_eq_diff_of_diff_cylinder (h1 ▸ hP _) (h3 ▸ hP _) h13, h2, hno, e1, e2⟩

end StatedTangle

namespace PositiveDiagram

variable {D D' : PositiveDiagram o}

omit [FiniteDimensional ℝ E] in
/-- Isotopic diagrams have isotopic tangles. -/
theorem Isotopic.isotopicB (h : Isotopic D D') : D.1.IsotopicB D'.1 := by
  obtain ⟨n, m, c, a, σ, T, hsm, hT, rfl, rfl⟩ := h
  exact ⟨n, m, c, a, σ, hsm, fun u hu => (hT u hu).1.1,
    (hT 0 (left_mem_Icc.2 zero_le_one)).2, (hT 1 (right_mem_Icc.2 zero_le_one)).2⟩

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The element of the stated skein module that an isotopy class of positively ordered stated
diagrams represents: the class of the tangle of any of its diagrams. -/
def Class.skein (D : Class o) : StatedSkein o R r :=
  Quot.lift (fun D : PositiveDiagram o => StatedSkein.mk o R r D.1)
    (fun _ _ h => StatedSkein.mk_eq_of_isotopic h.isotopicB) D

/-- The linear map from the free module on the isotopy classes of positively ordered stated
diagrams to the stated skein module, which sends a class of diagrams to the class of the
tangle of any of its diagrams. -/
def toSkein : (Class o →₀ R) →ₗ[R] StatedSkein o R r :=
  Finsupp.linearCombination R (Class.skein R r)

/-- The value of the map to the stated skein module on a multiple of the class of a
diagram. -/
theorem toSkein_single (D : PositiveDiagram o) (c : R) :
    toSkein R r (Finsupp.single (Class.mk D) c) = c • StatedSkein.mk o R r D.1 :=
  Finsupp.linearCombination_single R c _

variable {R r}

/-- The crossing rule holds in the stated skein module. -/
theorem toSkein_crossing {Dp DA DB : PositiveDiagram o}
    (h : StatedTangle.IsDiagramCrossing o Dp.1 DA.1 DB.1) :
    StatedSkein.mk o R r Dp.1 = toSkein R r (Finsupp.single (Class.mk DA) ((r : R) ^ 2) +
      Finsupp.single (Class.mk DB) (((r⁻¹ : Rˣ) : R) ^ 2)) := by
  rw [map_add, toSkein_single, toSkein_single, StatedSkein.mk_skein h.isSkeinTriple, ← inv_pow]
  simp only [Units.val_pow_eq_pow_val]

/-- The trivial arc rule for the states `+`, `-` holds in the stated skein module. -/
theorem toSkein_arc {D D' : PositiveDiagram o}
    (h : StatedTangle.IsDiagramArcUnion o 1 (-1) D.1 D'.1) :
    StatedSkein.mk o R r D'.1 =
      toSkein R r (Finsupp.single (Class.mk D) ((r⁻¹ : Rˣ) : R)) := by
  rw [toSkein_single, StatedSkein.mk_trivialArc h.isTrivialArcUnion]

/-- The trivial arc rule for two equal states holds in the stated skein module. -/
theorem mk_eq_zero_of_arcSame {D D' : PositiveDiagram o} (μ : ℤˣ)
    (h : StatedTangle.IsDiagramArcUnion o μ μ D.1 D'.1) : StatedSkein.mk o R r D'.1 = 0 := by
  rcases Int.units_eq_one_or μ with rfl | rfl
  · exact StatedSkein.mk_trivialArc_eq_zero (Or.inl h.isTrivialArcUnion)
  · exact StatedSkein.mk_trivialArc_eq_zero (Or.inr h.isTrivialArcUnion)

/-- The rule that exchanges two states holds in the stated skein module. -/
theorem toSkein_exchange {D₁ D₂ D₃ : PositiveDiagram o}
    (h : StatedTangle.IsDiagramExchange o (-1) 1 D₁.1 D₂.1 D₃.1) :
    StatedSkein.mk o R r D₁.1 = toSkein R r (Finsupp.single (Class.mk D₂) ((r : R) ^ 4) +
      Finsupp.single (Class.mk D₃) ((r⁻¹ : Rˣ) : R)) := by
  rw [map_add, toSkein_single, toSkein_single, StatedSkein.mk_stateExchange h.isStateExchange]
  simp only [Units.val_pow_eq_pow_val]

end PositiveDiagram

end Skein
