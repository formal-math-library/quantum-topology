import Canon.Tangle.Higher.Framing
import Canon.Lemmas.Topology.GrassmannianPath
import Mathlib.Topology.Homotopy.Basic

/-!
# The base plane of a framing may be changed

A framing in the sense of `HigherTangle.Framing` is a homotopy from the Gauss map of a
submanifold to the constant map at a prescribed plane `P₀`, the base plane.  The Grassmannian is
path connected (`RealGrassmannian.joined`), and a framing followed by a path of planes from `P₀`
to another plane is a framing with that plane as base plane
(`HigherTangle.Framing.changeBasePlane`).  So whether a subset has a framing does not depend on
the base plane, among the planes of dimension the codimension
(`HigherTangle.Framing.nonempty_congr`), and a subset has a framing with a given base plane of
that dimension as soon as its Gauss map is homotopic to some constant map
(`HigherTangle.Framing.exists_nonempty_iff`).
-/

open scoped Manifold ContDiff

namespace HigherTangle

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {τ : StableFraming I X W V} {c : ℕ} {M₀ : Set X} {P₀ : Submodule ℝ V}

/-- A framing followed by a path of planes.  Let `F` be a framing of `M₀` with base plane `P₀`,
and let `γ` be a path in the Grassmannian from the plane `P₀` to a plane `Q₁`.  The homotopy of
`F`, run at double speed, followed by the path `γ` at all points of `M₀` at once, is a framing of
`M₀` with base plane `Q₁`. -/
noncomputable def Framing.changeBasePlane (F : Framing τ c M₀ P₀) {Q₀ Q₁ : RealGrassmannian c V}
    (h₀ : Q₀.toSubmodule = P₀) (γ : Path Q₀ Q₁) : Framing τ c M₀ Q₁.toSubmodule :=
  let f₀ : C(M₀, RealGrassmannian c V) :=
    ⟨fun x => F.toFun x 0, F.continuous_toFun.comp (continuous_id.prodMk continuous_const)⟩
  let H₁ : ContinuousMap.Homotopy f₀ (ContinuousMap.const M₀ Q₀) :=
    { toFun := fun p => F.toFun p.2 p.1
      continuous_toFun := F.continuous_toFun.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun _ => rfl
      map_one_left := fun x => Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
        (F.toFun x 1).2.1 Q₀.2.1).mpr ((F.map_one x).trans h₀.symm)) }
  let H₂ : ContinuousMap.Homotopy (ContinuousMap.const M₀ Q₀) (ContinuousMap.const M₀ Q₁) :=
    { toFun := fun p => γ p.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ => γ.source
      map_one_left := fun _ => γ.target }
  { isSubmanifold := F.isSubmanifold
    toFun := fun x t => (H₁.trans H₂) (t, x)
    continuous_toFun := (H₁.trans H₂).continuous.comp (continuous_snd.prodMk continuous_fst)
    map_zero := fun x => by
      rw [ContinuousMap.Homotopy.apply_zero]
      exact F.map_zero x
    map_one := fun x => by
      rw [ContinuousMap.Homotopy.apply_one]
      rfl }

/-- The base plane of a framing may be changed: a subset that is framed with a base plane of
dimension `c` is framed with every other base plane of dimension `c`. -/
theorem Framing.nonempty_of_finrank_eq (F : Framing τ c M₀ P₀) (h₀ : finrank ℝ P₀ = c)
    {P₁ : Submodule ℝ V} (h₁ : finrank ℝ P₁ = c) : Nonempty (Framing τ c M₀ P₁) := by
  let Q₀ : RealGrassmannian c V := ⟨P₀.starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]; exact h₀⟩
  let Q₁ : RealGrassmannian c V := ⟨P₁.starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]; exact h₁⟩
  have hQ₀ : Q₀.toSubmodule = P₀ := Submodule.range_starProjection P₀
  have hQ₁ : Q₁.toSubmodule = P₁ := Submodule.range_starProjection P₁
  exact ⟨hQ₁ ▸ F.changeBasePlane hQ₀ (RealGrassmannian.joined Q₀ Q₁).somePath⟩

/-- Whether a subset is framed does not depend on the base plane, among the planes of dimension
the codimension. -/
theorem Framing.nonempty_congr {P₁ : Submodule ℝ V} (h₀ : finrank ℝ P₀ = c)
    (h₁ : finrank ℝ P₁ = c) : Nonempty (Framing τ c M₀ P₀) ↔ Nonempty (Framing τ c M₀ P₁) :=
  ⟨fun ⟨F⟩ => F.nonempty_of_finrank_eq h₀ h₁, fun ⟨F⟩ => F.nonempty_of_finrank_eq h₁ h₀⟩

/-- A subset is framed with some base plane exactly when it is framed with a given plane `P₁` of
dimension the codimension as base plane: a nullhomotopy of the Gauss map may be taken to end at
any plane. -/
theorem Framing.exists_nonempty_iff {P₁ : Submodule ℝ V} (h₁ : finrank ℝ P₁ = c) :
    (∃ P : Submodule ℝ V, Nonempty (Framing τ c M₀ P)) ↔ Nonempty (Framing τ c M₀ P₁) := by
  refine ⟨?_, fun h => ⟨P₁, h⟩⟩
  rintro ⟨P, ⟨F⟩⟩
  rcases M₀.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨{ isSubmanifold := fun _ h => h.elim
             toFun := fun x => x.2.elim
             continuous_toFun := continuous_of_const fun p => p.1.2.elim
             map_zero := fun x => x.2.elim
             map_one := fun x => x.2.elim }⟩
  · refine F.nonempty_of_finrank_eq ?_ h₁
    rw [← F.map_one ⟨x, hx⟩]
    exact (F.toFun ⟨x, hx⟩ 1).2.2

end HigherTangle
