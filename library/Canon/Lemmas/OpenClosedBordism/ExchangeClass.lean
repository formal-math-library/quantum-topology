/-
The class of the exchange of two circles.
-/
import Canon.Bordism.OpenClosed.DiffeomorphismClass
import Canon.Bordism.OpenClosed.DisjointUnion

/-!
# The exchange of two circles is not the identity

In the open-closed cobordism category the class of the exchange of two circles differs from the
identity: the cylinder joins the two copies of a point, the exchange does not.
-/

noncomputable section

namespace OpenClosedBordism

open scoped Manifold ContDiff
open Set CompactOrientedCurve

/-- No path in a disjoint union of one-manifolds joins the two summands. -/
theorem not_joined_inl_inr (X Y : CompactOrientedCurve) (x : X.carrier) (y : Y.carrier) :
    ¬ Joined (Sum.inl x : (X.sum Y).carrier) (Sum.inr y) := by
  intro j
  have hc : IsClopen (range (Sum.inl : X.carrier → X.carrier ⊕ Y.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  have hp : IsPreconnected (range (j.somePath : unitInterval → X.carrier ⊕ Y.carrier)) :=
    isPreconnected_range j.somePath.continuous
  have h := hp.subset_isClopen hc ⟨Sum.inl x, ⟨0, j.somePath.source⟩, ⟨x, rfl⟩⟩
    ⟨1, j.somePath.target⟩
  obtain ⟨z, hz⟩ := h
  exact absurd hz (by simp)

/-- The class of the exchange of two circles is not that of the cylinder. -/
theorem Hom.ofDiffeo_sumComm_circle_ne_id (c : circle.carrier) :
    Hom.ofDiffeo (sumComm circle circle) (preserves_sumComm circle circle) ≠
      Hom.id (circle.sum circle) := by
  intro h
  obtain ⟨ψ, -, hi, ho⟩ := Hom.mk_eq_mk_iff.1 h
  set X := circle.sum circle
  have e₀ := hi (Sum.inl c)
  have e₁ := ho (Sum.inl c)
  have ej : Joined ((cylinder X).inEnd (Sum.inl c)) ((cylinder X).outEnd (Sum.inl c)) := by
    have h1 : ∀ t : Icc (0 : ℝ) 1, Joined (⟨0, by simp⟩ : Icc (0 : ℝ) 1) t := by
      have : PathConnectedSpace (Icc (0 : ℝ) 1) :=
        isPathConnected_iff_pathConnectedSpace.1
          ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
      exact fun t => ⟨PathConnectedSpace.somePath _ _⟩
    have hin : (cylinder X).inEnd (Sum.inl c) = ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), Sum.inl c) :=
      Prod.ext (Subtype.ext ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp))) rfl
    rw [hin]
    exact ⟨(h1 _).somePath.prod (Path.refl (Sum.inl c : X.carrier))⟩
  have j' : Joined (ψ.symm ((cylinder X).inEnd (Sum.inl c)))
      (ψ.symm ((cylinder X).outEnd (Sum.inl c))) :=
    ⟨ej.somePath.map ψ.symm.continuous⟩
  change ψ ((cylinder X).inEnd (Sum.inl c)) = (cylinder X).inEnd (Sum.inl c) at e₀
  change ψ ((cylinder X).outEnd (Sum.inr c)) = (cylinder X).outEnd (Sum.inl c) at e₁
  have a₀ : ψ.symm ((cylinder X).inEnd (Sum.inl c)) = (cylinder X).inEnd (Sum.inl c) :=
    (congrArg ψ.symm e₀).symm.trans (ψ.symm_apply_apply _)
  have a₁ : ψ.symm ((cylinder X).outEnd (Sum.inl c)) = (cylinder X).outEnd (Sum.inr c) :=
    (congrArg ψ.symm e₁).symm.trans (ψ.symm_apply_apply _)
  rw [a₀, a₁] at j'
  exact not_joined_inl_inr circle circle c c ⟨j'.somePath.map continuous_snd⟩

end OpenClosedBordism

end
