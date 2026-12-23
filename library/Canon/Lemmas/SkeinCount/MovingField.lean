/-
Transversality of moving vector fields.
-/
import Canon.Lemmas.SkeinCount.MovingTransverse
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Transversality of moving vector fields

* `SkeinsOnBranes.surjective_sumDeriv_field`: a moving vector field that has transverse zeros at one
  time is transverse there to the zero section as a moving field.
* `SkeinsOnBranes.transverse_zeroSection_of_track`: the converse over a point.
-/

open scoped Manifold ContDiff

namespace SkeinsOnBranes

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F HM M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {ξ : P → ∀ m : M, TangentSpace IM m} {s : P}

/-- The zero section does not move. -/
theorem mdifferentiable_zeroField :
    MDifferentiable (𝓘(ℝ, P).prod IM) IM.tangent
      fun q : P × M => (⟨q.2, 0⟩ : TangentBundle IM M) :=
  ((Bundle.contMDiff_zeroSection (n := ∞) ℝ (TangentSpace IM : M → Type _)).comp
    contMDiff_snd).mdifferentiable (by simp)

/-- A vector field with **transverse zeros at one time** is transverse there to the zero section as a
moving field. -/
theorem surjective_sumDeriv_field (hξ : ContMDiff (𝓘(ℝ, P).prod IM) IM.tangent ∞ fun p : P × M =>
      (⟨p.2, ξ p.1 p.2⟩ : TangentBundle IM M))
    (h : Manifold.Transverse IM IM IM.tangent (fun m => (⟨m, ξ s m⟩ : TangentBundle IM M))
      fun m => ⟨m, 0⟩) (m : M) (hm : ξ s m = 0) :
    Function.Surjective (Manifold.sumDeriv (𝓘(ℝ, P).prod IM) (𝓘(ℝ, P).prod IM)
      (𝓘(ℝ, P).prod IM.tangent)
      (fun q : P × M => (q.1, (⟨q.2, ξ q.1 q.2⟩ : TangentBundle IM M)))
      (fun q : P × M => (q.1, (⟨q.2, 0⟩ : TangentBundle IM M))) (s, m) (s, m)) :=
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  surjective_sumDeriv_track (f := fun s m => (⟨m, ξ s m⟩ : TangentBundle IM M))
    (g := fun _ m => (⟨m, 0⟩ : TangentBundle IM M)) (hξ.mdifferentiable (by simp) _)
    (mdifferentiable_zeroField _) (h m m (congrArg (Bundle.TotalSpace.mk m) hm))

/-- **Over a point**, the zeros of the field are transverse. -/
theorem transverse_zeroSection_of_track [Subsingleton P]
    (hξ : ContMDiff (𝓘(ℝ, P).prod IM) IM.tangent ∞ fun p : P × M =>
      (⟨p.2, ξ p.1 p.2⟩ : TangentBundle IM M))
    (h : ∀ m, ξ s m = 0 → Function.Surjective (Manifold.sumDeriv (𝓘(ℝ, P).prod IM)
      (𝓘(ℝ, P).prod IM) (𝓘(ℝ, P).prod IM.tangent)
      (fun q : P × M => (q.1, (⟨q.2, ξ q.1 q.2⟩ : TangentBundle IM M)))
      (fun q : P × M => (q.1, (⟨q.2, 0⟩ : TangentBundle IM M))) (s, m) (s, m))) :
    Manifold.Transverse IM IM IM.tangent (fun m => (⟨m, ξ s m⟩ : TangentBundle IM M))
      fun m => ⟨m, 0⟩ := by
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  intro a b hab
  obtain ⟨rfl, hab⟩ := Bundle.TotalSpace.mk.inj hab
  exact surjective_sumDeriv_of_track (f := fun s m => (⟨m, ξ s m⟩ : TangentBundle IM M))
    (g := fun _ m => (⟨m, 0⟩ : TangentBundle IM M)) (hξ.mdifferentiable (by simp) _)
    (mdifferentiable_zeroField _) (h a (eq_of_heq hab))

end SkeinsOnBranes
