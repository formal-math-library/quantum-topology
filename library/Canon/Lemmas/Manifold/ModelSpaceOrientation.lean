/-
Orientations of the tangent spaces of a model space, read without charts.
-/
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import Canon.Lemmas.Manifold.ModelSpace

/-!
# Fields of orientations on a model space

On the model space `H` of a model with corners, viewed as a manifold over itself, all preferred
charts are the identity.  A field of orientations of its tangent spaces that is locally constant
when read in charts is therefore locally constant, and constant when `H` is connected
(`Manifold.eq_of_eventually_map_tangentCoordChange_modelSpace`).

For a map `f` of a finite-dimensional normed space `E` to itself, the differential of `f` at a
point, read as a map of tangent spaces, carries an orientation `o` of `E` to `o` or to `-o`
according to the sign of the determinant of the derivative
(`Manifold.exists_linearEquiv_mfderiv_map_eq_iff`).  For `E = ℝ` the determinant is the
derivative (`Manifold.det_fderiv_real`).

These statements do not mention orientations of manifolds, so they can be used with any
definition of that notion.
-/

open scoped Manifold Topology
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- Every real vector space `V` has an orientation indexed by `Fin (finrank ℝ V)`; when `V` is
not finite-dimensional the index type is empty and an orientation is a sign. -/
theorem nonempty_orientation_fin_finrank (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Nonempty (Orientation ℝ V (Fin (finrank ℝ V))) := by
  by_cases h : FiniteDimensional ℝ V
  · exact ⟨(Module.finBasis ℝ V).orientation⟩
  · have h0 : finrank ℝ V = 0 := finrank_of_infinite_dimensional h
    have : IsEmpty (Fin (finrank ℝ V)) := by rw [h0]; infer_instance
    exact ⟨positiveOrientation⟩

/-- Reindexing an orientation along the identification of `Fin n` with itself given by a proof
of `n = n` does nothing. -/
theorem orientation_reindex_finCongr_self {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (h : n = n) (w : Orientation ℝ V (Fin n)) : Orientation.reindex ℝ V (finCongr h) w = w := by
  simp

/-- On a connected model space, a field of orientations of the tangent spaces that is locally
constant when read in charts is constant. -/
theorem eq_of_eventually_map_tangentCoordChange_modelSpace [PreconnectedSpace H]
    (f : ∀ x : H, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (hf : ∀ x₀ : H, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (f x) = f x₀)
    (x y : H) : f x = f y := by
  let g : H → Orientation ℝ E (Fin (finrank ℝ E)) := fun x => f x
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    filter_upwards [hf x₀] with x hx
    obtain ⟨A, hA, h⟩ := hx
    have hA' : A = LinearEquiv.refl ℝ E :=
      LinearEquiv.ext fun v => (hA v).trans (tangentCoordChange_modelSpace I x x₀ v)
    rw [hA'] at h
    exact (DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E)))
      (f x)).symm.trans h
  exact hg.apply_eq_of_preconnectedSpace x y

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Two fields of orientations of the tangent spaces of a manifold that are locally constant
when read in charts and agree at a point agree near that point. -/
theorem eventually_eq_of_eventually_map_tangentCoordChange
    (f g : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (hf : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (f x) = f x₀)
    (hg : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (g x) = g x₀)
    {x₀ : M} (h : f x₀ = g x₀) : ∀ᶠ x in 𝓝 x₀, f x = g x := by
  filter_upwards [hf x₀, hg x₀] with x hx hx'
  obtain ⟨A, hA, hAf⟩ := hx
  obtain ⟨B, hB, hBg⟩ := hx'
  have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  subst hAB
  exact (Orientation.map (Fin (finrank ℝ E)) A).injective (hAf.trans (h.trans hBg.symm))

/-- On a connected manifold of finite dimension, two fields of orientations of the tangent
spaces that are locally constant when read in charts are equal or opposite. -/
theorem eq_or_eq_neg_of_eventually_map_tangentCoordChange [FiniteDimensional ℝ E]
    [PreconnectedSpace M]
    (f g : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (hf : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (f x) = f x₀)
    (hg : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (g x) = g x₀) :
    (∀ x, f x = g x) ∨ ∀ x, f x = -g x := by
  have hneg : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (-g x) = -g x₀ := by
    intro x₀
    filter_upwards [hg x₀] with x hx
    obtain ⟨A, hA, h⟩ := hx
    exact ⟨A, hA, (Orientation.map_neg A (g x)).trans (congrArg (fun w => -w) h)⟩
  have h1 : IsOpen {x | f x = g x} := isOpen_iff_mem_nhds.2 fun x hx =>
    eventually_eq_of_eventually_map_tangentCoordChange I f g hf hg hx
  have h2 : IsOpen {x | f x = -g x} := isOpen_iff_mem_nhds.2 fun x hx =>
    eventually_eq_of_eventually_map_tangentCoordChange I f (fun x => -g x) hf hneg hx
  have hall : ∀ c c' : Orientation ℝ E (Fin (finrank ℝ E)), c = c' ∨ c = -c' :=
    fun c c' => Orientation.eq_or_eq_neg c c' (Fintype.card_fin _)
  have hcompl : {x | f x = g x}ᶜ = {x | f x = -g x} := by
    ext x
    constructor
    · intro hx
      exact (hall (f x) (g x)).resolve_left hx
    · intro hx hx'
      exact Module.Ray.ne_neg_self (g x) (hx'.symm.trans hx)
  have hclopen : IsClopen {x | f x = g x} := ⟨isOpen_compl_iff.1 (hcompl ▸ h2), h1⟩
  rcases isClopen_iff.1 hclopen with h | h
  · right
    intro x
    have hx : x ∈ {x | f x = g x}ᶜ := by rw [h]; simp
    rw [hcompl] at hx
    exact hx
  · left
    intro x
    have hx : x ∈ {x | f x = g x} := by rw [h]; exact Set.mem_univ x
    exact hx

end Manifold

/-- For a map `f` of a finite-dimensional normed space `E` to itself and orientations `o`, `o'`
of `E`: the differential of `f` at `x`, as a map of tangent spaces, is a linear isomorphism
carrying `o` to `o'` exactly when the determinant of the derivative of `f` at `x` is positive
and `o' = o`, or negative and `o' = -o`. -/
theorem exists_linearEquiv_mfderiv_map_eq_iff [FiniteDimensional ℝ E] (f : E → E) (x : E)
    (o o' : Orientation ℝ E (Fin (finrank ℝ E))) :
    (∃ A : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (f x),
      (∀ v, A v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) ∧
        Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, E) (f x)) (finCongr A.finrank_eq)
          (Orientation.map (Fin (finrank ℝ E)) A o) = o') ↔
      (0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ∧ o' = o) ∨
        (LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) < 0 ∧ o' = -o) := by
  have hc : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  constructor
  · rintro ⟨A, hA, h⟩
    let B : E ≃ₗ[ℝ] E := A
    have hB : (fderiv ℝ f x : E →ₗ[ℝ] E) = (B : E →ₗ[ℝ] E) := by
      ext v
      have := hA v
      rw [mfderiv_eq_fderiv] at this
      exact this.symm
    have h2 : Orientation.map (Fin (finrank ℝ E)) B o = o' :=
      (orientation_reindex_finCongr_self _ _).symm.trans h
    rw [hB]
    rcases Orientation.eq_or_eq_neg (Orientation.map (Fin (finrank ℝ E)) B o) o hc with h1 | h1
    · left
      exact ⟨(Orientation.map_eq_iff_det_pos o B hc).1 h1, h2.symm.trans h1⟩
    · right
      exact ⟨(Orientation.map_eq_neg_iff_det_neg o B hc).1 h1, h2.symm.trans h1⟩
  · have key : ∀ hd : LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0,
        ∃ B : E ≃ₗ[ℝ] E, (∀ v, B v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v) ∧
          (B : E →ₗ[ℝ] E) = (fderiv ℝ f x : E →ₗ[ℝ] E) := by
      intro hd
      refine ⟨LinearMap.equivOfDetNeZero _ hd, fun v => ?_, ?_⟩
      · rw [mfderiv_eq_fderiv]; rfl
      · ext v; rfl
    rintro (⟨hd, h⟩ | ⟨hd, h⟩)
    · obtain ⟨B, hB, hB'⟩ := key hd.ne'
      exact ⟨B, hB, ((orientation_reindex_finCongr_self _ _).trans
        ((Orientation.map_eq_iff_det_pos o B hc).2 (hB' ▸ hd))).trans h.symm⟩
    · obtain ⟨B, hB, hB'⟩ := key hd.ne
      exact ⟨B, hB, ((orientation_reindex_finCongr_self _ _).trans
        ((Orientation.map_eq_neg_iff_det_neg o B hc).2 (hB' ▸ hd))).trans h.symm⟩

/-- The determinant of the derivative of a real function of one real variable is its
derivative. -/
theorem det_fderiv_real (f : ℝ → ℝ) (x : ℝ) :
    LinearMap.det (fderiv ℝ f x : ℝ →ₗ[ℝ] ℝ) = deriv f x := by
  rw [LinearMap.det_ring]
  exact fderiv_apply_one_eq_deriv

end Manifold
