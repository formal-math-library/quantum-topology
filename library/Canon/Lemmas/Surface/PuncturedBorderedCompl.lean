/-
Removing finitely many points from a punctured bordered surface.
-/
import Canon.Surface.PuncturedBordered
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Punctured bordered surfaces minus finitely many points

A punctured bordered surface is a compact oriented surface minus a finite non-empty set of
points that meets every component of the boundary.  Removing finitely many further points gives
a surface of the same kind: the compact surface stays and the set of punctures grows.  So the
bigon, the closed half-plane minus the origin, is a punctured bordered surface because the
closed half-plane, the monogon, is one.

## Main statements

* `Surface.IsPuncturedBordered.restrictOpens`: the complement of a finite set in a punctured
  bordered surface is a punctured bordered surface, for the restricted orientation.
-/

open scoped Manifold ContDiff
open Set Manifold

universe u

namespace Surface

/-- **Removing points.**  The complement `V` of a finite set `F` of points in a punctured
bordered surface is a punctured bordered surface, for the restricted orientation: if the
surface is the compact surface `K` minus the finite set `P`, then `V` is `K` minus `P` and the
points of `F`. -/
theorem IsPuncturedBordered.restrictOpens {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : IsPuncturedBordered o) {F : Set S} (hF : F.Finite)
    (V : TopologicalSpace.Opens S) (hV : (V : Set S) = Fᶜ) :
    IsPuncturedBordered (o.restrictOpens V) := by
  obtain ⟨K, tK, cK, mK, oK, P, U, e, hK, hK2, hP, hP', hb, hU, ho⟩ := h
  let j : S → K := fun x => (e x : K)
  have hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j := contMDiff_subtype_val.comp e.contMDiff
  have hjinj : Function.Injective j := Subtype.val_injective.comp e.injective
  have hfin : (P ∪ j '' F).Finite := hP.union (hF.image j)
  let U' : TopologicalSpace.Opens K := ⟨(P ∪ j '' F)ᶜ, hfin.isClosed.isOpen_compl⟩
  have hnF : ∀ x : V, (x : S) ∉ F := fun x hx => by
    have h1 : (x : S) ∈ (V : Set S) := x.2
    rw [hV] at h1
    exact h1 hx
  have hto : ∀ x : V, j x ∈ U' := fun x => by
    rintro (hx | ⟨y, hy, hyx⟩)
    · have h1 : j x ∈ (U : Set K) := (e x).2
      rw [hU] at h1
      exact h1 hx
    · exact hnF x (hjinj hyx ▸ hy)
  have hUU : ∀ y : U', (y : K) ∈ U := fun y => by
    show (y : K) ∈ (U : Set K)
    rw [hU]
    exact fun hy => y.2 (Or.inl hy)
  have hinv : ∀ y : U', e.symm ⟨y, hUU y⟩ ∈ V := fun y => by
    show e.symm ⟨y, hUU y⟩ ∈ (V : Set S)
    rw [hV]
    exact fun hy => y.2 (Or.inr ⟨_, hy, by simp [j]⟩)
  have hincl : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun y : U' => (⟨y, hUU y⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 contMDiff_subtype_val
  let e' : V ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U' :=
    { toFun := fun x => ⟨j x, hto x⟩
      invFun := fun y => ⟨e.symm ⟨y, hUU y⟩, hinv y⟩
      left_inv := fun x => Subtype.ext (by simp [j])
      right_inv := fun y => Subtype.ext (by simp [j])
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U' _).1 (hj.comp contMDiff_subtype_val)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff V _).1 (e.symm.contMDiff.comp hincl) }
  refine ⟨K, tK, cK, mK, oK, P ∪ j '' F, U', e', hK, hK2, hfin, hP'.mono subset_union_left,
    fun y hy => (hb y hy).mono (inter_subset_inter_right _ subset_union_left), rfl, ?_⟩
  show (o.restrictOpens V).Preserves oK (j ∘ Subtype.val)
  exact Orientation.Preserves.comp ho (Orientation.restrictOpens_preserves o V)
    (hj.mdifferentiable (by simp)) (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))

end Surface
