import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocalisedSheaves
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Complexes without maps to the complexes with cohomology in a class

Let `P` be a class of objects of an abelian category, and let `K` be a complex without maps to the
complexes with cohomology in `P`.

## Main results

* `Supplements.WebsterWilliamson.bijective_comp_of_isLE`: the maps from the top cohomology of `K`.
* `Supplements.WebsterWilliamson.isLE_of_trW`: the degrees of `K`.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {P : ObjectProperty A}
  [IsClosedUnderExact P] [P.ContainsZero] {K : Plus A}
  (hK : (cohomologyProperty P).leftOrthogonal K)

include hK

/-- The maps from `K` to an object do not change along a map of objects with kernel and cokernel in
`P`. -/
theorem bijective_comp_map {V W : A} {f : V ⟶ W} (h : P (kernel f)) (h' : P (cokernel f)) :
    Function.Bijective fun g : K ⟶ (Plus.singleFunctor A 0).obj V ↦
      g ≫ (Plus.singleFunctor A 0).map f := by
  let L := (cohomologyProperty P).trW.Q
  have := isIso_map_of_prop L h h'
  have hV := ObjectProperty.leftOrthogonal.map_bijective_of_isTriangulated hK L
    ((Plus.singleFunctor A 0).obj V)
  have hW := ObjectProperty.leftOrthogonal.map_bijective_of_isTriangulated hK L
    ((Plus.singleFunctor A 0).obj W)
  refine ⟨fun g g' e ↦ hV.1 ((cancel_mono (L.map ((Plus.singleFunctor A 0).map f))).1 ?_),
    fun k ↦ ?_⟩
  · rw [← L.map_comp, ← L.map_comp]
    exact congrArg L.map e
  · obtain ⟨g, hg⟩ := hV.2 (L.map k ≫ inv (L.map ((Plus.singleFunctor A 0).map f)))
    exact ⟨g, hW.1 (by rw [L.map_comp, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩

omit hK in
/-- The maps from the top cohomology of a complex to an object are the maps from the complex. -/
theorem bijective_comp_of_distTriang {K' : Plus A} {H : A} {i : K' ⟶ K}
    {p : K ⟶ (Plus.singleFunctor A 0).obj H} {δ} (hT : Triangle.mk i p δ ∈ distTriang _)
    (h : K'.IsLE (-1)) (V : A) :
    Function.Bijective fun g : H ⟶ V ↦ p ≫ (Plus.singleFunctor A 0).map g := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.mk' (fun g : H ⟶ V ↦
    p ≫ (Plus.singleFunctor A 0).map g) fun g g' ↦ by rw [Functor.map_add, Preadditive.comp_add])).2
      fun g hg ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ hT _ hg
    have : t.IsLE ((Triangle.mk i p δ).obj₁⟦(1 : ℤ)⟧) (-2) := t.isLE_shift K' (-1) 1 (-2)
    have h₂ : (Plus.singleFunctor A 0).map g = 0 :=
      hk.trans ((congrArg (_ ≫ ·) (t.zero k (-2) 0)).trans comp_zero)
    exact (singleFunctor A 0).map_injective (congr(Plus.ι.map $h₂).trans
      ((Plus.ι.map_zero _ _).trans ((singleFunctor A 0).map_zero _ _).symm))
  · have h₁ : i ≫ k = 0 := t.zero _ (-1) 0
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT k h₁
    obtain ⟨g', hg'⟩ := (singleFunctor A 0).map_surjective (Plus.ι.map g)
    obtain rfl : (Plus.singleFunctor A 0).map g' = g := Plus.ι.map_injective hg'
    exact ⟨g', hg.symm⟩

/-- The maps from the top cohomology of `K` to an object do not change along a map of objects with
kernel and cokernel in `P`. -/
theorem bijective_comp_of_isLE {K' : Plus A} {H V W : A} {i : K' ⟶ K}
    {p : K ⟶ (Plus.singleFunctor A 0).obj H} {δ} (hT : Triangle.mk i p δ ∈ distTriang _)
    (hK' : K'.IsLE (-1)) {f : V ⟶ W} (h : P (kernel f)) (h' : P (cokernel f)) :
    Function.Bijective fun g : H ⟶ V ↦ g ≫ f := by
  refine ((bijective_comp_of_distTriang hT hK' W).of_comp_iff' _).1 ?_
  convert (bijective_comp_map hK h h').comp (bijective_comp_of_distTriang hT hK' V) using 1
  ext g
  simp

omit [IsClosedUnderExact P] in
/-- If the cone of a map from `K` to a complex in degrees up to `n` has cohomology in `P`, then `K`
lies in degrees up to `n`. -/
theorem isLE_of_trW [P.IsClosedUnderQuotients] {L : Plus A} {u : K ⟶ L}
    (hu : (cohomologyProperty P).trW u) {n : ℤ} (hL : L.IsLE n) : K.IsLE n := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  obtain ⟨N, v, w, hT, hN⟩ := (ObjectProperty.trW_iff _ _).1 hu
  have hT₁ := Plus.ι.map_distinguished _ hT
  have hT₂ := Plus.ι.map_distinguished _ (t.triangleLEGT_distinguished n K)
  have h : cohomologyProperty P ((t.truncGT n).obj K) := fun j ↦ by
    obtain hj | hj := lt_or_ge n j
    · have : Plus.IsLE ((t.truncLE n).obj K) n := inferInstanceAs (t.IsLE _ _)
      let δ : (Plus.homologyFunctor A (j - 1)).obj N ⟶ (Plus.homologyFunctor A j).obj K :=
        HomologySequence.δ (Plus.ι.mapTriangle.obj (Triangle.mk u v w)) (j - 1) j
      have h₁ : Epi δ := (HomologySequence.exact₁ _ hT₁ (j - 1) j).epi_f
        ((Plus.isZero_homology_of_isLE L n j hj).eq_of_tgt _ _)
      have h₂ : Epi ((Plus.homologyFunctor A j).map ((t.truncGTπ n).app K)) :=
        (HomologySequence.epi_homologyMap_mor₂_iff _ hT₂ j (j + 1)).2
          ((Plus.isZero_homology_of_isLE ((t.truncLE n).obj K) n (j + 1) (by lia)).eq_of_tgt _ _)
      exact P.prop_of_epi ((Plus.homologyFunctor A j).map ((t.truncGTπ n).app K))
        (P.prop_of_epi δ (hN (j - 1)))
    · have : Plus.IsGE ((t.truncGT n).obj K) (n + 1) := inferInstanceAs (t.IsGE _ _)
      exact P.prop_of_isZero (Plus.isZero_homology_of_isGE _ (n + 1) j (by lia))
  refine (t.isLE_iff_isZero_truncGT_obj n K).2 ((IsZero.iff_id_eq_zero _).2
    (t.from_truncGE_obj_ext ?_))
  exact (Category.comp_id _).trans ((hK _ h).trans comp_zero.symm)

end Supplements.WebsterWilliamson
