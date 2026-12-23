import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Cube
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# The complex of a cube of modules

The cohomology of the complex of a cube of modules is the kernel of the alternating sum of the edges
modulo its image.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.cubeD_π`: the differential at a vertex of its target.
* `StatementNotions.WebsterWilliamson.Edge.nonempty_homology_equiv_cubeHomology`: the cohomology.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

section Target

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A] {m : ℕ}
  (G : Finset (Fin m) ⥤ A)

theorem card_erase_layer {c c' : ℤ} (h : c + 1 = c') (T : Layer m c') {a : Fin m} (ha : a ∈ T.1) :
    ((T.1.erase a).card : ℤ) = c := by
  have := Finset.card_erase_add_one ha
  have := T.2
  omega

theorem edgeSign_erase (a : Fin m) (T : Finset (Fin m)) :
    edgeSign a (T.erase a) = edgeSign a T := by
  rw [edgeSign, edgeSign, Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

theorem toLayer_π {T S S' : Finset (Fin m)} (h : T ≤ S) {c : ℤ} (hS : (S.card : ℤ) = c)
    (hS' : (S'.card : ℤ) = c) (e : S = S') :
    toLayer G h hS ≫ biproduct.π (fun T : Layer m c ↦ G.obj T.1) ⟨S', hS'⟩ =
      G.map (homOfLE (h.trans e.le)) := by
  subst e
  rw [toLayer, Category.assoc, biproduct.ι_π_self, Category.comp_id]

theorem toLayer_π_ne {T S : Finset (Fin m)} (h : T ≤ S) {c : ℤ} (hS : (S.card : ℤ) = c)
    (U : Layer m c) (e : S ≠ U.1) :
    toLayer G h hS ≫ biproduct.π (fun T : Layer m c ↦ G.obj T.1) U = 0 := by
  rw [toLayer, Category.assoc, biproduct.ι_π_ne _ fun h ↦ e (congrArg Subtype.val h), comp_zero]

/-- The differential of the complex of a cube at a vertex of its target. -/
theorem cubeD_π {c c' : ℤ} (h : c + 1 = c') (T : Layer m c') :
    cubeD G c c' ≫ biproduct.π (fun T : Layer m c' ↦ G.obj T.1) T =
      ∑ a : {a // a ∈ T.1}, edgeSign a.1 T.1 •
        (biproduct.π (fun T : Layer m c ↦ G.obj T.1) ⟨T.1.erase a.1, card_erase_layer h T a.2⟩ ≫
          G.map (homOfLE (Finset.erase_subset a.1 T.1))) := by
  refine biproduct.hom_ext' _ _ fun S ↦ ?_
  rw [← Category.assoc, ← toLayer_le_refl, toLayer_cubeD _ _ _ h, Preadditive.sum_comp,
    Preadditive.comp_sum]
  rw [← Finset.sum_subset (Finset.subset_univ T.1), ← Finset.sum_coe_sort]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Preadditive.comp_zsmul, ← Category.assoc]
    by_cases ha : S.1 = T.1.erase a.1
    · have ha' : a.1 ∉ S.1 := ha ▸ Finset.notMem_erase _ _
      rw [dif_pos ha', Preadditive.zsmul_comp, toLayer_π G _ _ _ ha, toLayer_π G _ _ T.2
        (ha ▸ Finset.insert_erase a.2), ← Functor.map_comp, show edgeSign a.1 S.1 = edgeSign a.1 T.1
          by rw [ha, edgeSign_erase]]
      rfl
    · rw [toLayer_π_ne G _ _ _ ha, zero_comp, smul_zero]
      by_cases ha' : a.1 ∉ S.1
      · rw [dif_pos ha', Preadditive.zsmul_comp, toLayer_π_ne, smul_zero]
        exact fun h ↦ ha ((Finset.erase_insert ha').symm.trans (congrArg (Finset.erase · a.1) h))
      · rw [dif_neg ha', zero_comp]
  · intro a _ ha
    by_cases ha' : a ∉ S.1
    · rw [dif_pos ha', Preadditive.zsmul_comp, toLayer_π_ne, smul_zero]
      exact fun h ↦ ha (h ▸ Finset.mem_insert_self _ _)
    · rw [dif_neg ha', zero_comp]

end Target

variable {K : Type u} [CommRing K] {m : ℕ} (G : Finset (Fin m) ⥤ ModuleCat.{v} K)

/-- The map of an edge of a cube of modules. -/
abbrev edgeMap (T : Finset (Fin m)) (a : Fin m) (_ : a ∈ T) : G.obj (T.erase a) →ₗ[K] G.obj T :=
  (G.map (homOfLE (Finset.erase_subset a T))).hom

theorem biproductIsoPi_inv_cubeD {c c' : ℤ} (h : c + 1 = c') :
    (ModuleCat.biproductIsoPi fun T : Layer m c ↦ G.obj T.1).inv ≫ cubeD G c c' =
      ModuleCat.ofHom (cubeDiff (G := fun T ↦ G.obj T) (edgeMap G) h) ≫
        (ModuleCat.biproductIsoPi fun T : Layer m c' ↦ G.obj T.1).inv := by
  refine biproduct.hom_ext _ _ fun T ↦ ?_
  rw [Category.assoc, Category.assoc, cubeD_π _ h, ModuleCat.biproductIsoPi_inv_comp_π,
    Preadditive.comp_sum]
  simp_rw [Preadditive.comp_zsmul, ← Category.assoc, ModuleCat.biproductIsoPi_inv_comp_π]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp [cubeDiff, edgeSign, ModuleCat.hom_sum]

/-- The cohomology of the complex of a cube of modules. -/
theorem nonempty_homology_equiv_cubeHomology (c : ℤ) :
    Nonempty ((cubeComplex.obj G).homology c ≃ₗ[K]
      CubeHomology (G := fun T ↦ G.obj T) (edgeMap G) c) := by
  let f := cubeDiff (G := fun T ↦ G.obj T) (edgeMap G) (sub_add_cancel c 1)
  let g := cubeDiff (G := fun T ↦ G.obj T) (edgeMap G) (c := c) rfl
  have hf := biproductIsoPi_inv_cubeD G (sub_add_cancel c 1)
  have hg := biproductIsoPi_inv_cubeD G (c := c) rfl
  have hfg : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0 := by
    rw [← cancel_mono (ModuleCat.biproductIsoPi _).inv, Category.assoc, ← hg, ← Category.assoc,
      ← hf, Category.assoc, cubeD_comp_cubeD G (sub_add_cancel c 1) rfl, comp_zero, zero_comp]
  let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) hfg
  let e : S ≅ (cubeComplex.obj G).sc' (c - 1) c (c + 1) :=
    ShortComplex.isoMk (ModuleCat.biproductIsoPi _).symm (ModuleCat.biproductIsoPi _).symm
      (ModuleCat.biproductIsoPi _).symm hf hg
  let i := (cubeComplex.obj G).homologyIsoSc' (c - 1) c (c + 1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso e.symm ≪≫ S.moduleCatHomologyIso
  exact ⟨i.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _))⟩

end StatementNotions.WebsterWilliamson.Edge
