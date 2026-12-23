/-
A Lie group over a model with corners, charted over its model vector space.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.OverVectorSpace
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Lie groups over a model with corners

A real Lie group over any model with corners `I : ModelWithCorners ℝ E H` has no boundary: its
interior is dense and translations are diffeomorphisms.  Following every chart with `I` therefore
makes it a Lie group over `𝓘(ℝ, E)`, with the same smooth maps, the same derivatives, the same
bracket on `E` and the same adjoint action.  Results for Lie groups modelled on a vector space
apply in this way to Lie groups over any model.

## Main definitions and results

* `LieGroup.boundarylessManifold`: a real Lie group has no boundary.
* `LieGroup.modelChartedSpace I G`: the charts of `G` followed by `I`.
* `LieGroup.lieGroup_model`: with these charts `G` is a Lie group over `𝓘(ℝ, E)`.
* `LieGroup.contMDiff_model_iff`, `LieGroup.contMDiff_comp_model_iff`: the smooth maps into and
  out of `G` are the same.
* `LieGroup.mfderiv_model`, `LieGroup.bracket_model`, `LieGroup.adjoint_model`: so are the
  derivatives, the bracket and the adjoint action.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The left translation by `a` is a diffeomorphism. -/
def leftTranslation (a : G) : G ≃ₘ⟮I, I⟯ G where
  toEquiv := Equiv.mulLeft a
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left

/-- A real Lie group has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold I G := by
  refine ⟨fun g => ?_⟩
  obtain ⟨p, hp⟩ := (I.dense_interior (M := G)).nonempty
  have hmem : leftTranslation I G (g * p⁻¹) p ∈
      leftTranslation I G (g * p⁻¹) '' I.interior G := mem_image_of_mem _ hp
  rw [(leftTranslation I G (g * p⁻¹)).image_interior (by simp)] at hmem
  have hg : leftTranslation I G (g * p⁻¹) p = g := inv_mul_cancel_right g p
  exact hg ▸ hmem

/-- The charts of a Lie group over the model `I`, each followed by `I`: an atlas over the model
vector space. -/
@[reducible] def modelChartedSpace : ChartedSpace E G :=
  haveI := boundarylessManifold I G
  inferInstanceAs (ChartedSpace E (Manifold.OverVectorSpace I G))

/-- A Lie group over `I`, with its charts followed by `I`, is a manifold over `𝓘(ℝ, E)`. -/
theorem isManifold_model :
    letI := modelChartedSpace I G
    IsManifold 𝓘(ℝ, E) ∞ G :=
  haveI := boundarylessManifold I G
  inferInstanceAs (IsManifold 𝓘(ℝ, E) ∞ (Manifold.OverVectorSpace I G))

/-- The identity is smooth from the given charts to the charts followed by `I`. -/
theorem contMDiff_id_model :
    letI := modelChartedSpace I G
    ContMDiff I 𝓘(ℝ, E) ∞ (id : G → G) :=
  haveI := boundarylessManifold I G
  (Manifold.OverVectorSpace.diffeomorph I G ∞).contMDiff

/-- The identity is smooth from the charts followed by `I` to the given charts. -/
theorem contMDiff_id_model_symm :
    letI := modelChartedSpace I G
    ContMDiff 𝓘(ℝ, E) I ∞ (id : G → G) :=
  haveI := boundarylessManifold I G
  (Manifold.OverVectorSpace.diffeomorph I G ∞).symm.contMDiff

/-- A Lie group over `I`, with its charts followed by `I`, is a Lie group over `𝓘(ℝ, E)`. -/
theorem lieGroup_model :
    letI := modelChartedSpace I G
    LieGroup 𝓘(ℝ, E) ∞ G := by
  let := modelChartedSpace I G
  have := isManifold_model I G
  have h₁ := contMDiff_id_model I G
  have h₂ := contMDiff_id_model_symm I G
  exact
    { contMDiff_mul := (h₁.comp (contMDiff_mul I ∞)).comp (h₂.prodMap h₂)
      contMDiff_inv := (h₁.comp (LieGroup.contMDiff_inv (I := I) (n := ∞))).comp h₂ }

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {n : WithTop ℕ∞} [ENat.LEInfty n]

/-- A map into `G` is smooth within a set at a point for the charts followed by `I` exactly when
it is for the given charts. -/
theorem contMDiffWithinAt_model_iff {f : M → G} {s : Set M} {x : M} :
    letI := modelChartedSpace I G
    ContMDiffWithinAt J 𝓘(ℝ, E) n f s x ↔ ContMDiffWithinAt J I n f s x := by
  let := modelChartedSpace I G
  exact ⟨fun h => ((contMDiff_id_model_symm I G).of_le ENat.LEInfty.out).contMDiffAt
      |>.comp_contMDiffWithinAt x h,
    fun h => ((contMDiff_id_model I G).of_le ENat.LEInfty.out).contMDiffAt
      |>.comp_contMDiffWithinAt x h⟩

/-- A map into `G` is smooth at a point for the charts followed by `I` exactly when it is for the
given charts. -/
theorem contMDiffAt_model_iff {f : M → G} {x : M} :
    letI := modelChartedSpace I G
    ContMDiffAt J 𝓘(ℝ, E) n f x ↔ ContMDiffAt J I n f x :=
  contMDiffWithinAt_model_iff I G

/-- A map into `G` is smooth on a set for the charts followed by `I` exactly when it is for the
given charts. -/
theorem contMDiffOn_model_iff {f : M → G} {s : Set M} :
    letI := modelChartedSpace I G
    ContMDiffOn J 𝓘(ℝ, E) n f s ↔ ContMDiffOn J I n f s :=
  forall₂_congr fun _ _ => contMDiffWithinAt_model_iff I G

/-- A map into `G` is smooth for the charts followed by `I` exactly when it is for the given
charts. -/
theorem contMDiff_model_iff {f : M → G} :
    letI := modelChartedSpace I G
    ContMDiff J 𝓘(ℝ, E) n f ↔ ContMDiff J I n f :=
  forall_congr' fun _ => contMDiffAt_model_iff I G

/-- A map out of `G` is smooth for the charts followed by `I` exactly when it is for the given
charts. -/
theorem contMDiff_comp_model_iff {f : G → M} :
    letI := modelChartedSpace I G
    ContMDiff 𝓘(ℝ, E) J n f ↔ ContMDiff I J n f := by
  let := modelChartedSpace I G
  exact ⟨fun h => h.comp ((contMDiff_id_model I G).of_le ENat.LEInfty.out),
    fun h => h.comp ((contMDiff_id_model_symm I G).of_le ENat.LEInfty.out)⟩

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H'' N]

/-- The derivative of the identity from the given charts to the charts followed by `I` is the
identity of `E`. -/
theorem mfderiv_id_model (g : G) :
    letI := modelChartedSpace I G
    mfderiv I 𝓘(ℝ, E) (id : G → G) g = ContinuousLinearMap.id ℝ E := by
  let := modelChartedSpace I G
  rw [((contMDiff_id_model I G).mdifferentiableAt (by simp)).mfderiv]
  have h : fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, E) g (id : G → G)) (range I)
      (extChartAt I g g) = fderivWithin ℝ id (range I) (extChartAt I g g) := by
    refine Filter.EventuallyEq.fderivWithin_eq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) g] with z hz
      exact (extChartAt I g).right_inv hz
    · exact (extChartAt I g).right_inv (mem_extChartAt_target g)
  exact h.trans (fderivWithin_id (I.uniqueDiffOn _ (mem_range_self _)))

/-- The derivative of the identity from the charts followed by `I` to the given charts is the
identity of `E`. -/
theorem mfderiv_id_model_symm (g : G) :
    letI := modelChartedSpace I G
    mfderiv 𝓘(ℝ, E) I (id : G → G) g = ContinuousLinearMap.id ℝ E := by
  let := modelChartedSpace I G
  have h := mfderiv_comp g ((contMDiff_id_model_symm I G).mdifferentiableAt (by simp))
    ((contMDiff_id_model I G).mdifferentiableAt (x := g) (by simp))
  rw [mfderiv_id_model, Function.comp_id, mfderiv_id] at h
  exact h.symm

/-- The derivative of a map into `G` is the same for both sets of charts. -/
theorem mfderiv_model (f : M → G) (x : M) :
    letI := modelChartedSpace I G
    (mfderiv J 𝓘(ℝ, E) f x : TangentSpace J x →L[ℝ] E) = mfderiv J I f x := by
  let := modelChartedSpace I G
  have h₁ := (contMDiff_id_model I G).mdifferentiableAt (x := f x) (by simp)
  have h₂ := (contMDiff_id_model_symm I G).mdifferentiableAt (x := f x) (by simp)
  by_cases hf : MDifferentiableAt J I f x
  · have h := mfderiv_comp x h₁ hf
    rw [mfderiv_id_model] at h
    exact h
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt fun hf' => hf (h₂.comp x hf')]
    rfl

/-- The derivative of a map out of `G` is the same for both sets of charts. -/
theorem mfderiv_comp_model (f : G → M) (g : G) :
    letI := modelChartedSpace I G
    (mfderiv 𝓘(ℝ, E) J f g : E →L[ℝ] TangentSpace J (f g)) = mfderiv I J f g := by
  let := modelChartedSpace I G
  have h₁ := (contMDiff_id_model I G).mdifferentiableAt (x := g) (by simp)
  have h₂ := (contMDiff_id_model_symm I G).mdifferentiableAt (x := g) (by simp)
  by_cases hf : MDifferentiableAt I J f g
  · have h := mfderiv_comp g hf h₂
    rw [mfderiv_id_model_symm] at h
    exact h
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt fun hf' => hf (hf'.comp g h₁)]
    rfl

/-- The derivative of a map of `G` to itself is the same for both sets of charts. -/
theorem mfderiv_model_model (f : G → G) (g : G) :
    letI := modelChartedSpace I G
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f g : E →L[ℝ] E) = mfderiv I I f g := by
  let := modelChartedSpace I G
  exact (mfderiv_model I G (J := 𝓘(ℝ, E)) f g).trans (mfderiv_comp_model I G (J := I) f g)

/-- The left invariant vector fields are the same for both sets of charts. -/
theorem mulInvariantVectorField_model (v : E) (g : G) :
    letI := modelChartedSpace I G
    (mulInvariantVectorField (I := 𝓘(ℝ, E)) (v : GroupLieAlgebra 𝓘(ℝ, E) G) g : E) =
      mulInvariantVectorField (I := I) (v : GroupLieAlgebra I G) g :=
  congrArg (fun T : E →L[ℝ] E => T v) (mfderiv_model_model I G (fun h => g * h) 1)

/-- The bracket of the Lie algebra is the same for both sets of charts. -/
theorem bracket_model [CompleteSpace E] (v w : E) :
    letI := modelChartedSpace I G
    (Bracket.bracket (L := GroupLieAlgebra 𝓘(ℝ, E) G) (M := GroupLieAlgebra 𝓘(ℝ, E) G) v w : E) =
      Bracket.bracket (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) v w := by
  let := modelChartedSpace I G
  have := isManifold_model I G
  have := lieGroup_model I G
  have h3 : minSmoothness ℝ 3 ≤ ∞ := by simpa using ENat.LEInfty.out (m := 3)
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by simpa using ENat.LEInfty.out (m := 2)
  have hI : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le h3
  have hE : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le h3
  have hI₂ : IsManifold I (minSmoothness ℝ 2) G := IsManifold.of_le h2
  have hE₂ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) G := IsManifold.of_le h2
  have hd : ∀ (g : G) (u : E), (mfderiv I 𝓘(ℝ, E) (id : G → G) g).inverse u = u := fun g u =>
    (congrArg (fun T : E →L[ℝ] E => T.inverse u) (mfderiv_id_model I G g)).trans (by simp)
  have hinv : ∀ u : E, VectorField.mpullback I 𝓘(ℝ, E) (id : G → G)
      (mulInvariantVectorField (I := 𝓘(ℝ, E)) (u : GroupLieAlgebra 𝓘(ℝ, E) G)) =
        mulInvariantVectorField (I := I) (u : GroupLieAlgebra I G) := fun u =>
    funext fun g => (hd g _).trans (mulInvariantVectorField_model I G u g)
  have h := VectorField.mpullback_mlieBracket (I := I) (I' := 𝓘(ℝ, E)) (n := ∞) (x₀ := (1 : G))
    (f := (id : G → G))
    (mdifferentiableAt_mulInvariantVectorField (I := 𝓘(ℝ, E)) (v : GroupLieAlgebra 𝓘(ℝ, E) G))
    (mdifferentiableAt_mulInvariantVectorField (I := 𝓘(ℝ, E)) (w : GroupLieAlgebra 𝓘(ℝ, E) G))
    (contMDiff_id_model I G).contMDiffAt h2
  rw [hinv, hinv] at h
  exact (hd 1 _).symm.trans h

/-- The adjoint action is the same for both sets of charts. -/
theorem adjoint_model (g : G) :
    letI := modelChartedSpace I G
    haveI := lieGroup_model I G
    (adjoint 𝓘(ℝ, E) G g : E →L[ℝ] E) = adjoint I G g :=
  mfderiv_model_model I G (fun h => g * h * g⁻¹) 1

end LieGroup
