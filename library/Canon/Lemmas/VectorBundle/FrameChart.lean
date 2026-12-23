/-
Reading frames of a vector bundle through the charts of its frame bundle.
-/
import Canon.Topology.VectorBundle.Framing

/-!
# Frames with a prescribed chart value

A trivialisation `t` of a vector bundle gives a chart of the frame bundle, in which a frame over
a point of the base set of `t` becomes an invertible matrix. Three facts about these readings
are proved here:

* the matrix attached to a linear automorphism of `ℝᵐ` sends a column vector to its image under
  the automorphism;
* each invertible matrix occurs as the reading of a frame;
* passing from one chart to another multiplies the reading by the matrix of the transition of
  the vector bundle.
-/

open Bundle
open scoped Matrix

namespace Bundle.FrameBundle

/-- The matrix `toGL m T` of a linear automorphism `T` of `ℝᵐ` acts on column vectors as `T`
does. -/
theorem toGL_mulVec {m : ℕ}
    (T : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (y : Fin m → ℝ) :
    ((toGL m T : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *ᵥ y = T y := by
  rw [coe_toGL]; exact LinearMap.toMatrix'_mulVec T.toLinearMap y

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (θ : V ≃ₗ[ℝ] (Fin m → ℝ))

variable (W : X → Type*) [TopologicalSpace (TotalSpace V W)]
  [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)] [∀ p, TopologicalSpace (W p)]
  [FiberBundle V W] [VectorBundle ℝ V W]

/-- Given a point `x` in the base set of a trivialisation `t` and an invertible matrix `a`, some
frame over `x` has reading `a` in the chart of the frame bundle that `t` defines. -/
theorem exists_frame_triv_eq
    (t : Trivialization V (π V W)) [MemTrivializationAtlas t]
    {x : X} (hx : x ∈ t.baseSet) (a : GL (Fin m) ℝ) :
    ∃ s : Frame m W x, (triv θ W t ⟨x, s⟩).2 = a := by
  -- The matrix `a` comes from an automorphism `T`, which the chart at `x` pulls back to a frame.
  rcases (toGL m).surjective a with ⟨T, rfl⟩
  refine ⟨T.trans ((t.linearEquivAt ℝ x hx).trans θ).symm, ?_⟩
  refine (congrArg Prod.snd (pretriv_apply θ W t hx _)).trans ?_
  rw [chart, LinearEquiv.trans_assoc,
    LinearEquiv.symm_trans_self, LinearEquiv.trans_refl]

/-- How readings change between charts of the frame bundle: if `x` lies in the base sets of both
`t` and `t'`, then the reading over `t` of a frame at `x` is the product of the matrix of the
vector bundle's transition from `t'` to `t` with the reading over `t'`, in this order. -/
theorem triv_eq_mul_triv
    (t t' : Trivialization V (π V W))
    [MemTrivializationAtlas t] [MemTrivializationAtlas t']
    {x : X} (hx : x ∈ t.baseSet) (hx' : x ∈ t'.baseSet) (s : Frame m W x) :
    (triv θ W t ⟨x, s⟩).2 =
      toGL m ((θ.symm.trans (t'.coordChangeL ℝ t x).toLinearEquiv).trans θ)
        * (triv θ W t' ⟨x, s⟩).2 := by
  -- Each reading is given by the formula for the chart.
  have r₀ := congrArg Prod.snd (pretriv_apply θ W t hx s)
  have r₀' := congrArg Prod.snd (pretriv_apply θ W t' hx' s)
  have r : (triv θ W t ⟨x, s⟩).2 = _ := r₀
  have r' : (triv θ W t' ⟨x, s⟩).2 = _ := r₀'
  rw [r, r', chart, chart, ← map_mul,
    LinearEquiv.mul_eq_trans, t'.coe_coordChangeL' t ⟨hx', hx⟩]
  -- Both sides are now matrices of automorphisms, which agree on every vector.
  refine congrArg (toGL m) ?_
  apply LinearEquiv.ext
  intro y
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]

end Bundle.FrameBundle
