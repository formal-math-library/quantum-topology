import Canon.Lemmas.Subfactor.InnerProductBimodule
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Inner products on finite direct sums of bimodules

Let `A` be a complex algebra with an involution. If a bimodule `X` is the direct sum of finitely
many bimodules `Xs j`, each with an inner product with values in `A` and a finite frame, then `X`
has such an inner product too: the orthogonal sum `⟨x, y⟩ = ∑ ⟨π j x, π j y⟩` of the inner
products of the components, with the union of the images of the frames as a frame
(`Subfactor.BimodPairing.nonempty_of_sum`). In particular the vertex of a limit cone over a finite
discrete diagram of bimodules with inner products has an inner product
(`Subfactor.BimodPairing.nonempty_of_isLimit`): the bimodules that admit an inner product with a
finite frame are closed under finite products.
-/

open CategoryTheory TensorProduct MulOpposite

universe u

namespace Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

namespace BimodPairing

/-- The orthogonal sum of inner products: if `X` is the direct sum of the bimodules `Xs j`, with
projections `π j` and inclusions `ι j`, and every `Xs j` has an inner product with a finite
frame, then so has `X`. -/
theorem nonempty_of_sum {J : Type} [Fintype J] {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
    {Xs : J → ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ : ∀ j, BimodPairing (Xs j)) (π : ∀ j, X ⟶ Xs j)
    (ι : ∀ j, Xs j ⟶ X) (hself : ∀ j, ι j ≫ π j = 𝟙 (Xs j))
    (hne : ∀ j j', j ≠ j' → ι j ≫ π j' = 0) (htot : ∑ j, π j ≫ ι j = 𝟙 X) :
    Nonempty (BimodPairing X) := by
  classical
  have hπι : ∀ (j j' : J) (v : Xs j),
      (π j').hom ((ι j).hom v) = if j = j' then (π j').hom ((ι j).hom v) else 0 := by
    intro j j' v
    split_ifs with hjj'
    · rfl
    · have h1 := congrArg (fun f : Xs j ⟶ Xs j' => f.hom v) (hne j j' hjj')
      exact h1
  have hself' : ∀ (j : J) (v : Xs j), (π j).hom ((ι j).hom v) = v := fun j v =>
    congrArg (fun f : Xs j ⟶ Xs j => f.hom v) (hself j)
  have htot' : ∀ x : X, ∑ j, (ι j).hom ((π j).hom x) = x := by
    intro x
    have h1 := congrArg (fun f : X ⟶ X => f.hom x) htot
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h1
    exact h1
  refine ⟨.mk (toFun := fun x y => ∑ j, φ j ((π j).hom x) ((π j).hom y))
    (map_add_right' := fun x y z => ?_) (map_rsmul_right' := fun x y a => ?_)
    (star_apply' := fun x y => ?_) (map_lsmul_left' := fun a x y => ?_)
    (exists_frame' := ⟨Σ j, Fin (φ j).frame.n, inferInstance,
      fun p => (ι p.1).hom ((φ p.1).frame.u p.2), fun x => ?_⟩)⟩
  · simp only [map_add, (φ _).map_add_right, Finset.sum_add_distrib]
  · simp only [map_smul, (φ _).map_rsmul_right, Finset.sum_mul]
  · rw [star_sum]
    exact Finset.sum_congr rfl fun j _ => (φ j).star_apply _ _
  · simp only [map_smul, (φ _).map_lsmul_left]
  · rw [Fintype.sum_sigma]
    conv_rhs => rw [← htot' x]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ k : Fin (φ j).frame.n,
        ∑ j', φ j' ((π j').hom ((ι j).hom ((φ j).frame.u k))) ((π j').hom x) =
          φ j ((φ j).frame.u k) ((π j).hom x) := by
      intro k
      rw [Finset.sum_eq_single j]
      · rw [hself']
      · intro j' _ hj'
        rw [hπι j j', if_neg (Ne.symm hj'), (φ j').map_zero_left]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp only [h1]
    conv_rhs => rw [← (φ j).frame.sum_eq ((π j).hom x), map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul (ι j).hom _ _).symm

/-- The bimodules with an inner product with a finite frame are closed under finite products: the
vertex of a limit cone over a finite discrete diagram of such bimodules has an inner product
with a finite frame. -/
theorem nonempty_of_isLimit {J : Type} [Finite J]
    {F : Discrete J ⥤ ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} {c : Limits.Cone F} (hc : Limits.IsLimit c)
    (h : ∀ j, Nonempty (BimodPairing (F.obj j))) : Nonempty (BimodPairing c.pt) := by
  classical
  cases nonempty_fintype J
  let s : ∀ j : J, Limits.Cone F := fun j =>
    { pt := F.obj ⟨j⟩
      π := Discrete.natTrans fun j' =>
        if hj : j = j'.as then eqToHom (congrArg F.obj (Discrete.ext hj)) else 0 }
  have hs : ∀ j j' : J, (s j).π.app ⟨j'⟩ =
      if hj : j = j' then eqToHom (by subst hj; rfl) else 0 := fun j j' => rfl
  refine nonempty_of_sum (fun j : J => (h ⟨j⟩).some) (fun j => c.π.app ⟨j⟩)
    (fun j => hc.lift (s j)) (fun j => ?_) (fun j j' hjj' => ?_) ?_
  · rw [hc.fac, hs, dif_pos rfl, eqToHom_refl]
    rfl
  · rw [hc.fac, hs, dif_neg hjj']
  · refine hc.hom_ext ?_
    rintro ⟨j'⟩
    rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single j']
    · rw [Category.assoc, hc.fac, hs, dif_pos rfl, eqToHom_refl]
      exact Category.comp_id _
    · intro j _ hj
      rw [Category.assoc, hc.fac, hs, dif_neg hj, Limits.comp_zero]
    · intro hj
      exact absurd (Finset.mem_univ j') hj

end BimodPairing

end Subfactor
