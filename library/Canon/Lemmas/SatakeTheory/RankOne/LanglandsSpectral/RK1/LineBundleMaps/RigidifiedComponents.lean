import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.RigidifiedSplitting

/-!
# Rigidified families are determined by their families

In the splitting of a mapping object by the families rigidified at a section, two rigidified
families in one fibre whose families are in one component are in one component: their products
with a third have the same image, and the operation has bijective shears.

## Main results

* `LanglandsSpectral.LineBundleMaps.injective_mapπ₀_fst`
-/

universe u

open CategoryTheory Limits Simplicial
open InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.mappingFibration
  SatakeTheory.RankOne.InfinityCat.mappingFibration
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

variable {S : SSet.{u}} [SSet.Quasicategory S] {N W : Over S}

/-- **Components of rigidified families are told apart by their families.** -/
theorem injective_mapπ₀_fst (hN : leftFibrations N.hom) (hW : leftFibrations W.hom)
    (σ : Over.mk (𝟙 S) ⟶ N) (e : Over.mk (𝟙 S) ⟶ W) (m : baseProd W W ⟶ W)
    (hm : IsEquivalenceOver (baseProd W W).hom (baseProd W W).hom
      (pathFibreProduct.shearMap m).left)
    (he : AreNaturallyEquivalentOver W.hom (pathFibreProduct.translation m e).left (𝟙 W.left))
    (hc : AreNaturallyEquivalentOver W.hom (baseProd.swap W W ≫ m).left m.left) (v : S _⦋0⦌) :
    Function.Injective
      (SSet.mapπ₀ (overFibreMap (pathFibreProduct.fst (evalSection σ W) e) v)) := by
  obtain ⟨Φ, μ, ⟨-, G₀, hG₀, hG₁, -⟩, -, -, hright, huniv⟩ :=
    exists_rigidified_product hN hW σ e m hm he hc
  let R := pathFibreProduct (evalSection σ W) e
  let L := mappingFibration N W
  let ι : R ⟶ L := pathFibreProduct.fst (evalSection σ W) e
  have hL : leftFibrations L.hom := leftFibrations_hom hW
  have hR : leftFibrations R.hom := pathFibreProduct.leftFibrations_hom _ _ hL
    (MorphismProperty.id_mem SSet.leftHornInclusions.{u}.rlp _) hW
  have hP := baseProd.leftFibrations_hom (baseProd.leftFibrations_hom hR hR) hW
  obtain ⟨A, hA⟩ := exists_uncurry_eq (N := N)
    (baseProd.leftFibrations_hom (baseProd.leftFibrations_hom hL hL) hW)
    (baseProd.lift
      (baseProd.lift (uncurry (baseProd.fst (baseProd L L) W ≫ baseProd.fst L L))
        (uncurry (baseProd.fst (baseProd L L) W ≫ baseProd.snd L L)) ≫ m)
      (baseProd.fst (baseProd (baseProd L L) W) N ≫ baseProd.snd (baseProd L L) W) ≫ m)
  let pr := baseProd.fst (baseProd R R) W
  let j : baseProd (baseProd R R) W ⟶ baseProd (baseProd L L) W :=
    baseProd.lift (pr ≫ baseProd.lift (baseProd.fst R R ≫ ι) (baseProd.snd R R ≫ ι))
      (baseProd.snd (baseProd R R) W)
  have key : AreNaturallyEquivalentOver L.hom
      (baseProd.lift (pr ≫ translated μ (𝟙 R) (𝟙 R)) (baseProd.snd (baseProd R R) W) ≫ Φ).left
      (j ≫ A).left := by
    refine areNaturallyEquivalentOver_of_uncurry hP hW ?_
    have h := huniv (𝟙 R) (𝟙 R)
    have e₁ : uncurry (j ≫ A) = baseProd.lift
        (baseProd.lift (uncurry (pr ≫ baseProd.fst R R ≫ ι))
          (uncurry (pr ≫ baseProd.snd R R ≫ ι)) ≫ m)
        (baseProd.fst (baseProd (baseProd R R) W) N ≫ baseProd.snd (baseProd R R) W) ≫ m := by
      rw [uncurry_comp, hA, ← Category.assoc, baseProd.comp_lift, ← Category.assoc,
        baseProd.comp_lift, ← uncurry_comp, ← uncurry_comp]
      have hj₁ : j ≫ baseProd.fst (baseProd L L) W =
          pr ≫ baseProd.lift (baseProd.fst R R ≫ ι) (baseProd.snd R R ≫ ι) := baseProd.lift_fst _ _
      have hj₂ : j ≫ baseProd.snd (baseProd L L) W = baseProd.snd (baseProd R R) W :=
        baseProd.lift_snd _ _
      have hpo : pairsOver j ≫ baseProd.fst (baseProd (baseProd L L) W) N =
          baseProd.fst (baseProd (baseProd R R) W) N ≫ j :=
        Over.OverMorphism.ext (pullback.lift_fst _ _ _)
      rw [← Category.assoc (pairsOver _), hpo, Category.assoc, hj₂, ← Category.assoc j,
        ← Category.assoc j, hj₁, Category.assoc pr, Category.assoc pr, baseProd.lift_fst,
        baseProd.lift_snd]
    rw [e₁]
    simpa only [Category.id_comp] using h
  intro c c' h
  let w₀ := SSet.mapπ₀ (overFibreMap (pathFibreProduct.toBase R ≫ e) v) c
  obtain ⟨d, hd⟩ := (baseProd.componentsEquiv (J := R) (O := R) v).surjective (c, c)
  obtain ⟨d', hd'⟩ := (baseProd.componentsEquiv (J := R) (O := R) v).surjective (c', c)
  obtain ⟨x, hx⟩ := (baseProd.componentsEquiv (J := baseProd R R) (O := W) v).surjective (d, w₀)
  obtain ⟨x', hx'⟩ :=
    (baseProd.componentsEquiv (J := baseProd R R) (O := W) v).surjective (d', w₀)
  have hj : SSet.mapπ₀ (overFibreMap j v) x = SSet.mapπ₀ (overFibreMap j v) x' := by
    refine (baseProd.componentsEquiv v).injective ?_
    rw [componentsEquiv_mapπ₀_lift, componentsEquiv_mapπ₀_lift]
    refine Prod.ext ?_ ((congrArg Prod.snd hx).trans (congrArg Prod.snd hx').symm)
    refine (overFibreMap_comp_apply _ _ v x).trans
      (Eq.trans ?_ (overFibreMap_comp_apply _ _ v x').symm)
    rw [show SSet.mapπ₀ (overFibreMap pr v) x = d from congrArg Prod.fst hx,
      show SSet.mapπ₀ (overFibreMap pr v) x' = d' from congrArg Prod.fst hx']
    refine (baseProd.componentsEquiv v).injective ?_
    rw [componentsEquiv_mapπ₀_lift, componentsEquiv_mapπ₀_lift, overFibreMap_comp_apply,
      overFibreMap_comp_apply, overFibreMap_comp_apply, overFibreMap_comp_apply,
      show SSet.mapπ₀ (overFibreMap (baseProd.fst R R) v) d = c from congrArg Prod.fst hd,
      show SSet.mapπ₀ (overFibreMap (baseProd.fst R R) v) d' = c' from congrArg Prod.fst hd',
      show SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) d = c from congrArg Prod.snd hd,
      show SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) d' = c from congrArg Prod.snd hd']
    exact Prod.ext h rfl
  let τ := baseProd.lift (pr ≫ translated μ (𝟙 R) (𝟙 R)) (baseProd.snd (baseProd R R) W)
  have hτ : SSet.mapπ₀ (overFibreMap (τ ≫ Φ) v) x = SSet.mapπ₀ (overFibreMap (τ ≫ Φ) v) x' := by
    rw [mapπ₀_overFibreMap_eq key, overFibreMap_comp_apply, overFibreMap_comp_apply, hj]
  let G : L ⟶ baseProd R W := Over.homMk G₀ hG₀
  have hG : ∀ y, SSet.mapπ₀ (overFibreMap G v) (SSet.mapπ₀ (overFibreMap Φ v) y) = y := fun y =>
    ((overFibreMap_comp_apply Φ G v y).symm.trans
      (congrFun (mapπ₀_overFibreMap_eq (f := 𝟙 _) (g := Φ ≫ G) hG₁ v).symm y)).trans
      (mapπ₀_overFibreMap_id _ v y)
  have hτ' := congrArg (SSet.mapπ₀ (overFibreMap G v)) hτ
  rw [overFibreMap_comp_apply, overFibreMap_comp_apply, hG, hG] at hτ'
  have hμ := congrArg (fun y => (baseProd.componentsEquiv v y).1) hτ'
  simp only [τ, componentsEquiv_mapπ₀_lift] at hμ
  have ht : translated μ (𝟙 R) (𝟙 R) = μ := by
    refine (congrArg (· ≫ μ) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_) :
      baseProd.lift (baseProd.fst R R ≫ 𝟙 R) (baseProd.snd R R ≫ 𝟙 R) = 𝟙 _)).trans
        (Category.id_comp μ)
    · exact (pullback.lift_fst _ _ _).trans (by simp)
    · exact (pullback.lift_snd _ _ _).trans (by simp)
  rw [ht] at hμ
  rw [overFibreMap_comp_apply, overFibreMap_comp_apply,
    show SSet.mapπ₀ (overFibreMap pr v) x = d from congrArg Prod.fst hx,
    show SSet.mapπ₀ (overFibreMap pr v) x' = d' from congrArg Prod.fst hx'] at hμ
  have hdd : d = d' := (hright v).1 (Prod.ext hμ
    ((congrArg Prod.snd hd).trans (congrArg Prod.snd hd').symm))
  exact (congrArg Prod.fst hd).symm.trans
    ((congrArg (fun y => (baseProd.componentsEquiv v y).1) hdd).trans (congrArg Prod.fst hd'))

end SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

end
