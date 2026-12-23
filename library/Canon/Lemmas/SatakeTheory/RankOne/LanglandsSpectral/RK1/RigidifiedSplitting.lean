import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.RigidifiedFamilies

/-!
# Rigidified families form a group up to homotopy

Let `m` be a commutative operation of `W` with homotopy invertible shear and neutral point `e`.
Its pointwise operation on the mapping object has homotopy invertible shear, and the product of
two rigidified families is again rigidified up to homotopy, as is their quotient.  So the product
gives the rigidified families an operation whose shears are homotopy equivalences, and in the
splitting of the mapping object the universal family is a product under `m`.

## Main results

* `LanglandsSpectral.exists_pointwiseOperation`: the operation on the mapping object.
* `LanglandsSpectral.exists_rigidified_product`: the splitting with the universal family.
-/

universe u

open CategoryTheory Limits Simplicial
open InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.mappingFibration
  SatakeTheory.RankOne.InfinityCat.mappingFibration
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {S : SSet.{u}} {T T' J O N W L R : Over S}

/-- The family of a pointwise operation on two maps is the operation on their families. -/
theorem uncurry_lift_comp
    {A : baseProd (mappingFibration N W) (mappingFibration N W) ⟶ mappingFibration N W}
    {n : baseProd W W ⟶ W}
    (hA : uncurry A = baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ n)
    (s t : T ⟶ mappingFibration N W) :
    uncurry (baseProd.lift s t ≫ A) = baseProd.lift (uncurry s) (uncurry t) ≫ n := by
  rw [uncurry_comp, hA, ← Category.assoc, baseProd.comp_lift, ← uncurry_comp, ← uncurry_comp,
    baseProd.lift_fst, baseProd.lift_snd]

/-- Evaluation at a section carries a pointwise operation to the operation. -/
theorem pointwise_comp_evalSection (σ : Over.mk (𝟙 S) ⟶ N)
    {A : baseProd (mappingFibration N W) (mappingFibration N W) ⟶ mappingFibration N W}
    {n : baseProd W W ⟶ W}
    (hA : uncurry A = baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ n) :
    A ≫ evalSection σ W = baseProd.lift (baseProd.fst _ _ ≫ evalSection σ W)
      (baseProd.snd _ _ ≫ evalSection σ W) ≫ n := by
  rw [comp_evalSection, hA, ← Category.assoc (pairsSection σ _), baseProd.comp_lift,
    ← comp_evalSection, ← comp_evalSection]

/-- Mutually inverse maps up to homotopy are inverse on the components of every fibre. -/
theorem bijective_mapπ₀_of_homotopyInverse [SSet.Quasicategory S] {f : T ⟶ T'} {g : T' ⟶ T}
    (h₁ : AreNaturallyEquivalentOver T.hom (f ≫ g).left (𝟙 T.left))
    (h₂ : AreNaturallyEquivalentOver T'.hom (g ≫ f).left (𝟙 T'.left)) (v : S _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (overFibreMap f v)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨SSet.mapπ₀ (overFibreMap g v), fun c => ?_, fun c => ?_⟩
  · exact (overFibreMap_comp_apply f g v c).symm.trans
      ((congrFun (mapπ₀_overFibreMap_eq (f := f ≫ g) (g := 𝟙 T) h₁ v) c).trans
        (mapπ₀_overFibreMap_id T v c))
  · exact (overFibreMap_comp_apply g f v c).symm.trans
      ((congrFun (mapπ₀_overFibreMap_eq (f := g ≫ f) (g := 𝟙 T') h₂ v) c).trans
        (mapπ₀_overFibreMap_id T' v c))

variable [SSet.Quasicategory S]

/-- **The pointwise operation** and its inverse. -/
theorem exists_pointwiseOperation (hW : leftFibrations W.hom) (m : baseProd W W ⟶ W)
    (hm : IsEquivalenceOver (baseProd W W).hom (baseProd W W).hom
      (pathFibreProduct.shearMap m).left) :
    ∃ (M M' : baseProd (mappingFibration N W) (mappingFibration N W) ⟶ mappingFibration N W)
      (m' : baseProd W W ⟶ W),
      uncurry M = baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ m ∧
      uncurry M' = baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ m' ∧
      AreNaturallyEquivalentOver W.hom (baseProd.lift m (baseProd.snd W W) ≫ m').left
        (baseProd.fst W W).left ∧
      AreNaturallyEquivalentOver W.hom (baseProd.lift m' (baseProd.snd W W) ≫ m).left
        (baseProd.fst W W).left ∧
      AreNaturallyEquivalentOver (mappingFibration N W).hom
        (baseProd.lift M (baseProd.snd _ _) ≫ M').left (baseProd.fst _ _).left ∧
      AreNaturallyEquivalentOver (mappingFibration N W).hom
        (baseProd.lift M' (baseProd.snd _ _) ≫ M).left (baseProd.fst _ _).left := by
  have hL : leftFibrations (mappingFibration N W).hom := leftFibrations_hom hW
  have hP := baseProd.leftFibrations_hom hL hL
  have hq := SSet.leftFibrations.isCoCartesianFibration hW
  have := hW.innerFibration
  have := (baseProd.leftFibrations_hom hW hW).innerFibration
  obtain ⟨-, g, hg, hg₁, hg₂⟩ := hm
  let g' : baseProd W W ⟶ baseProd W W := Over.homMk g hg
  let m' : baseProd W W ⟶ W := g' ≫ baseProd.fst W W
  have hshear : (pathFibreProduct.shearMap m).left =
      (baseProd.lift m (baseProd.snd W W)).left :=
    pullback.hom_ext ((pathFibreProduct.shearMap_left_fst m).trans (pullback.lift_fst _ _ _).symm)
      ((pathFibreProduct.shearMap_left_snd m).trans (pullback.lift_snd _ _ _).symm)
  have h₁ : AreNaturallyEquivalentOver W.hom (baseProd.lift m (baseProd.snd W W) ≫ m').left
      (baseProd.fst W W).left := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
      (baseProd.fst W W).left (Over.w _) hg₁
    rw [Category.id_comp, Category.assoc, hshear] at h
    exact CatTransfer.areNaturallyEquivalentOver_symm hq h
  have hg' : AreNaturallyEquivalentOver W.hom (g' ≫ baseProd.snd W W).left
      (baseProd.snd W W).left := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
      (baseProd.snd W W).left (Over.w _) hg₂
    rw [Category.id_comp, Category.assoc, hshear,
      show (baseProd.lift m (baseProd.snd W W)).left ≫ (baseProd.snd W W).left =
        (baseProd.snd W W).left from pullback.lift_snd _ _ _] at h
    exact h
  have h₂ : AreNaturallyEquivalentOver W.hom (baseProd.lift m' (baseProd.snd W W) ≫ m).left
      (baseProd.fst W W).left := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
      (baseProd.fst W W).left (Over.w _) hg₂
    rw [Category.id_comp, Category.assoc, hshear,
      show (baseProd.lift m (baseProd.snd W W)).left ≫ (baseProd.fst W W).left = m.left
        from pullback.lift_fst _ _ _] at h
    refine CatTransfer.areNaturallyEquivalentOver_trans hq ?_ h
    have h' := areNaturallyEquivalentOver_lift_comp hW hW hW m
      (f := m') (f' := g' ≫ baseProd.fst W W) (CatTransfer.areNaturallyEquivalentOver_rfl _)
      (CatTransfer.areNaturallyEquivalentOver_symm hq hg')
    rwa [← baseProd.comp_lift, show baseProd.lift (baseProd.fst W W) (baseProd.snd W W) =
      𝟙 (baseProd W W) from Over.OverMorphism.ext (pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
        ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)), Category.comp_id] at h'
  obtain ⟨M, hM⟩ := exists_uncurry_eq (N := N) hP
    (baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ m)
  obtain ⟨M', hM'⟩ := exists_uncurry_eq (N := N) hP
    (baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ m')
  have key : ∀ {A B : baseProd (mappingFibration N W) (mappingFibration N W) ⟶ mappingFibration N W}
      {n n' : baseProd W W ⟶ W},
      uncurry A = baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ n →
      uncurry B = baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ n' →
      AreNaturallyEquivalentOver W.hom (baseProd.lift n (baseProd.snd W W) ≫ n').left
        (baseProd.fst W W).left →
      AreNaturallyEquivalentOver (mappingFibration N W).hom
        (baseProd.lift A (baseProd.snd _ _) ≫ B).left (baseProd.fst _ _).left :=
    fun {A B n n'} hA hB h => by
    refine areNaturallyEquivalentOver_of_uncurry hP hW ?_
    have h' := CatTransfer.areNaturallyEquivalentOver_comp_left (baseProd.lift (uncurry
      (baseProd.fst (mappingFibration N W) (mappingFibration N W))) (uncurry
        (baseProd.snd (mappingFibration N W) (mappingFibration N W)))).left h
    rw [← Over.comp_left, ← Over.comp_left, baseProd.lift_fst, ← Category.assoc,
      baseProd.comp_lift, baseProd.lift_snd, ← hA] at h'
    rw [uncurry_lift_comp hB]
    exact h'
  exact ⟨M, M', m', hM, hM', h₁, h₂, key hM hM' h₁, key hM' hM h₂⟩

/-- A point of a split object with value at the neutral point comes from the complement. -/
theorem areNaturallyEquivalentOver_rigidify (hR : leftFibrations R.hom) (hW : leftFibrations W.hom)
    (hL : leftFibrations L.hom) {e : Over.mk (𝟙 S) ⟶ W} {ev : L ⟶ W} {Φ : baseProd R W ⟶ L}
    {G : L ⟶ baseProd R W}
    (hG : AreNaturallyEquivalentOver L.hom (G ≫ Φ).left (𝟙 L.left))
    (hp : AreNaturallyEquivalentOver W.hom (Φ ≫ ev).left (baseProd.snd R W).left)
    {X : T ⟶ L}
    (hX : AreNaturallyEquivalentOver W.hom (X ≫ ev).left
      (pathFibreProduct.toBase T ≫ e).left) :
    AreNaturallyEquivalentOver L.hom ((X ≫ G ≫ baseProd.fst R W) ≫
      baseProd.lift (𝟙 R) (pathFibreProduct.toBase R ≫ e) ≫ Φ).left X.left := by
  have hq := SSet.leftFibrations.isCoCartesianFibration hL
  have hqW := SSet.leftFibrations.isCoCartesianFibration hW
  have := hW.innerFibration
  have := hR.innerFibration
  have hXG : AreNaturallyEquivalentOver L.hom ((X ≫ G) ≫ Φ).left X.left := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left X.left hG
    rw [Category.comp_id] at h
    rw [Category.assoc]
    exact h
  have hsnd : AreNaturallyEquivalentOver W.hom (X ≫ G ≫ baseProd.snd R W).left
      (pathFibreProduct.toBase T ≫ e).left := by
    refine CatTransfer.areNaturallyEquivalentOver_trans hqW
      (CatTransfer.areNaturallyEquivalentOver_symm hqW ?_) hX
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (X ≫ G).left hp
    rw [← Over.comp_left, ← Over.comp_left, ← Category.assoc] at h₁
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom) ev.left (Over.w ev)
      hXG
    rw [← Over.comp_left, ← Over.comp_left] at h₂
    exact CatTransfer.areNaturallyEquivalentOver_trans hqW
      (CatTransfer.areNaturallyEquivalentOver_symm hqW h₂) (by rwa [Category.assoc X G] at h₁)
  refine CatTransfer.areNaturallyEquivalentOver_trans hq ?_ hXG
  have h := areNaturallyEquivalentOver_lift_comp hR hW hL Φ (f := X ≫ G ≫ baseProd.fst R W)
    (CatTransfer.areNaturallyEquivalentOver_rfl _)
    (CatTransfer.areNaturallyEquivalentOver_symm hqW hsnd)
  rw [← baseProd.comp_lift X, ← baseProd.comp_lift G,
    show baseProd.lift (baseProd.fst R W) (baseProd.snd R W) = 𝟙 (baseProd R W) from
      Over.OverMorphism.ext (pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
        ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)), Category.comp_id] at h
  rw [← Category.assoc _ _ Φ, baseProd.comp_lift, Category.comp_id,
    ← Category.assoc _ _ e, show (X ≫ G ≫ baseProd.fst R W) ≫ pathFibreProduct.toBase R =
      pathFibreProduct.toBase T from Over.OverMorphism.ext (Over.w _)]
  exact h

/-- **The splitting by rigidified families.**  They carry an operation with both shears bijective
on components, and the family of a product of two of them and a point is the product. -/
theorem exists_rigidified_product (hN : leftFibrations N.hom) (hW : leftFibrations W.hom)
    (σ : Over.mk (𝟙 S) ⟶ N) (e : Over.mk (𝟙 S) ⟶ W) (m : baseProd W W ⟶ W)
    (hm : IsEquivalenceOver (baseProd W W).hom (baseProd W W).hom
      (pathFibreProduct.shearMap m).left)
    (he : AreNaturallyEquivalentOver W.hom (pathFibreProduct.translation m e).left (𝟙 W.left))
    (hc : AreNaturallyEquivalentOver W.hom (baseProd.swap W W ≫ m).left m.left) :
    ∃ (Φ : baseProd (pathFibreProduct (evalSection σ W) e) W ⟶ mappingFibration N W)
      (μ : baseProd (pathFibreProduct (evalSection σ W) e) (pathFibreProduct (evalSection σ W) e) ⟶
        pathFibreProduct (evalSection σ W) e),
      IsEquivalenceOver (baseProd (pathFibreProduct (evalSection σ W) e) W).hom
          (mappingFibration N W).hom Φ.left ∧
        AreNaturallyEquivalentOver W.hom (Φ ≫ evalSection σ W).left (baseProd.snd _ W).left ∧
        (∀ v, Function.Bijective fun c => (SSet.mapπ₀ (overFibreMap (baseProd.fst _ _) v) c,
          SSet.mapπ₀ (overFibreMap μ v) c)) ∧
        (∀ v, Function.Bijective fun c => (SSet.mapπ₀ (overFibreMap μ v) c,
          SSet.mapπ₀ (overFibreMap (baseProd.snd _ _) v) c)) ∧
        ∀ {J O : Over S} (f : J ⟶ pathFibreProduct (evalSection σ W) e)
          (g : O ⟶ pathFibreProduct (evalSection σ W) e),
          AreNaturallyEquivalentOver W.hom
            (uncurry (baseProd.lift (baseProd.fst (baseProd J O) W ≫ translated μ f g)
              (baseProd.snd (baseProd J O) W) ≫ Φ)).left
            (baseProd.lift
              (baseProd.lift
                (uncurry (baseProd.fst (baseProd J O) W ≫ baseProd.fst J O ≫ f ≫
                  pathFibreProduct.fst (evalSection σ W) e))
                (uncurry (baseProd.fst (baseProd J O) W ≫ baseProd.snd J O ≫ g ≫
                  pathFibreProduct.fst (evalSection σ W) e)) ≫ m)
              (baseProd.fst (baseProd (baseProd J O) W) N ≫ baseProd.snd (baseProd J O) W) ≫
                m).left := by
  let L := mappingFibration N W
  let ev := evalSection σ W
  have hL : leftFibrations L.hom := leftFibrations_hom hW
  have hS : leftFibrations (Over.mk (𝟙 S)).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u}.rlp _
  have hR := pathFibreProduct.leftFibrations_hom ev e hL hS hW
  have hRR := baseProd.leftFibrations_hom hR hR
  have hLL := baseProd.leftFibrations_hom hL hL
  have := hW.innerFibration
  have := hL.innerFibration
  have := hR.innerFibration
  have := hRR.innerFibration
  have hq := SSet.leftFibrations.isCoCartesianFibration hL
  have hqW := SSet.leftFibrations.isCoCartesianFibration hW
  have hqR := SSet.leftFibrations.isCoCartesianFibration hR
  obtain ⟨M, M', m', hM, hM', hm₁, hm₂, hM₁, hM₂⟩ := exists_pointwiseOperation (N := N) hW m hm
  -- the action on pairs of a family and a point
  obtain ⟨act, hact⟩ := exists_pointwise (N := N) hW m
  obtain ⟨act', hact'⟩ := exists_pointwise (N := N) hW m'
  have hshear : ∀ {n n' : baseProd W W ⟶ W},
      AreNaturallyEquivalentOver W.hom (baseProd.lift n (baseProd.snd W W) ≫ n').left
        (baseProd.fst W W).left →
      AreNaturallyEquivalentOver W.hom ((pathFibreProduct.shearMap n).left ≫ n'.left)
        (pullback.fst W.hom W.hom) := fun {n n'} h => by
    refine (congrArg (fun t => AreNaturallyEquivalentOver W.hom (t ≫ n'.left) _) ?_).mpr h
    exact pullback.hom_ext ((pathFibreProduct.shearMap_left_fst n).trans
      (pullback.lift_fst _ _ _).symm)
      ((pathFibreProduct.shearMap_left_snd n).trans (pullback.lift_snd _ _ _).symm)
  have hLW : leftFibrations (pathFibreProduct.overSource L W).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hL
  have hLW' : leftFibrations ((pathFibreProduct.overSource L W).hom ≫ W.hom) :=
    SSet.leftHornInclusions.{u}.rlp.comp_mem _ _ hLW hW
  have hactEq : IsEquivalenceOver ((pathFibreProduct.overSource L W).hom ≫ W.hom)
      ((pathFibreProduct.overSource L W).hom ≫ W.hom) (pathFibreProduct.shearMap act).left :=
    IsEquivalenceOver.compBase hLW' hLW'
      ⟨Over.w (pathFibreProduct.shearMap act), (pathFibreProduct.shearMap act').left,
        Over.w (pathFibreProduct.shearMap act'),
        CatTransfer.areNaturallyEquivalentOver_symm
          (SSet.leftFibrations.isCoCartesianFibration hLW)
          (areNaturallyEquivalentOver_shearMap_comp hW (hshear hm₁) hact hact'),
        areNaturallyEquivalentOver_shearMap_comp hW (hshear hm₂) hact' hact⟩
  have hactEv : act.left ≫ ev.left =
      (pathFibreProduct.overSourceMap ev W).left ≫ m.left := by
    refine (comp_evalSection_left σ act).trans ((congrArg (_ ≫ ·) hact).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_))))
    · rw [Category.assoc, pairValue_fst, pathFibreProduct.overSourceMap_left_fst]
      exact (comp_evalSection_left σ (pairFamily N W)).symm
    · rw [Category.assoc, pairValue_snd, pathFibreProduct.overSourceMap_left_snd]
      exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)
  obtain ⟨Φ, hΦ, hp, hΦa⟩ := pathFibreProduct.exists_isEquivalenceOver_unitFibre_prod_action
    ev e act m hL hW hactEq hm (hactEv.symm ▸ CatTransfer.areNaturallyEquivalentOver_rfl _) he
  refine ⟨Φ, ?_⟩
  obtain ⟨hΦ₀, G₀, hG₀, hG₁, hG₂⟩ := hΦ
  let G : L ⟶ baseProd (pathFibreProduct ev e) W := Over.homMk G₀ hG₀
  let i : pathFibreProduct ev e ⟶ L :=
    baseProd.lift (𝟙 _) (pathFibreProduct.toBase _ ≫ e) ≫ Φ
  let q : L ⟶ pathFibreProduct ev e := G ≫ baseProd.fst _ W
  let E : ∀ T : Over S, T ⟶ W := fun T => pathFibreProduct.toBase T ≫ e
  have hE : ∀ {T T' : Over S} (f : T ⟶ T'), f ≫ E T' = E T := fun f => by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ e) (Over.OverMorphism.ext (Over.w f))
  have hiq : AreNaturallyEquivalentOver (pathFibreProduct ev e).hom (i ≫ q).left
      (𝟙 (pathFibreProduct ev e).left) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (baseProd.lift (𝟙 _) (E (pathFibreProduct ev e))).left
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := (pathFibreProduct ev e).hom)
        (baseProd.fst (pathFibreProduct ev e) W).left (Over.w _) hG₁)
    refine CatTransfer.areNaturallyEquivalentOver_symm hqR
      ((congrArg₂ (AreNaturallyEquivalentOver (pathFibreProduct ev e).hom) ?_ ?_).mp h)
    · exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (pullback.lift_fst _ _ _)
    · change _ = (_ ≫ _) ≫ (_ ≫ _)
      exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
  -- maps are determined by their composites with `i`
  have cancel : ∀ {T : Over S} {a b : T ⟶ pathFibreProduct ev e},
      AreNaturallyEquivalentOver L.hom (a ≫ i).left (b ≫ i).left →
      AreNaturallyEquivalentOver (pathFibreProduct ev e).hom a.left b.left := fun {T a b} h => by
    have key : ∀ c : T ⟶ pathFibreProduct ev e, AreNaturallyEquivalentOver
        (pathFibreProduct ev e).hom ((c ≫ i).left ≫ q.left) c.left := fun c => by
      have h' := CatTransfer.areNaturallyEquivalentOver_comp_left c.left hiq
      rw [Category.comp_id, Over.comp_left, ← Category.assoc] at h'
      exact h'
    exact CatTransfer.areNaturallyEquivalentOver_trans hqR
      (CatTransfer.areNaturallyEquivalentOver_symm hqR (key a))
      (CatTransfer.areNaturallyEquivalentOver_trans hqR
        (CatTransfer.areNaturallyEquivalentOver_comp_right q.left (Over.w q) h) (key b))
  have hie : AreNaturallyEquivalentOver W.hom (i ≫ ev).left (E (pathFibreProduct ev e)).left := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (baseProd.lift (𝟙 _) (E (pathFibreProduct ev e))).left hp
    rw [show (baseProd.lift (𝟙 _) (E (pathFibreProduct ev e))).left ≫
      pullback.snd _ W.hom = (E _).left from pullback.lift_snd _ _ _] at h
    rw [Category.assoc]
    exact h
  -- both pointwise operations keep the rigidified families
  let P := baseProd.lift (baseProd.fst (pathFibreProduct ev e) (pathFibreProduct ev e) ≫ i)
    (baseProd.snd _ _ ≫ i)
  have hkeep : ∀ {A : baseProd L L ⟶ L} {n : baseProd W W ⟶ W},
      uncurry A = baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ n →
      AreNaturallyEquivalentOver W.hom (baseProd.lift (E _) (E _) ≫ n).left
        (E (baseProd (pathFibreProduct ev e) (pathFibreProduct ev e))).left →
      AreNaturallyEquivalentOver L.hom (((P ≫ A) ≫ q) ≫ i).left (P ≫ A).left :=
    fun {A n} hA hn => by
    refine areNaturallyEquivalentOver_rigidify hR hW hL hG₂ hp ?_
    refine CatTransfer.areNaturallyEquivalentOver_trans hqW ?_ hn
    have hpr : ∀ p : baseProd (pathFibreProduct ev e) (pathFibreProduct ev e) ⟶
        pathFibreProduct ev e, AreNaturallyEquivalentOver W.hom ((p ≫ i) ≫ ev).left
          (E _).left := fun p => by
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left p.left hie
      rw [← Over.comp_left, ← Over.comp_left, hE p] at h
      rw [Category.assoc]
      exact h
    have h := areNaturallyEquivalentOver_lift_comp hW hW hW n (hpr (baseProd.fst _ _))
      (hpr (baseProd.snd _ _))
    rw [show (P ≫ A) ≫ ev = baseProd.lift ((baseProd.fst _ _ ≫ i) ≫ ev)
        ((baseProd.snd _ _ ≫ i) ≫ ev) ≫ n by
      rw [Category.assoc, pointwise_comp_evalSection σ hA, ← Category.assoc P, baseProd.comp_lift,
        ← Category.assoc P (baseProd.fst L L), baseProd.lift_fst,
        ← Category.assoc P (baseProd.snd L L), baseProd.lift_snd]]
    exact h
  have hne : ∀ T : Over S, AreNaturallyEquivalentOver W.hom
      (baseProd.lift (E T) (E T) ≫ m).left (E T).left := fun T =>
    areNaturallyEquivalentOver_lift_neutral hW he hc (E T)
  have hne' : ∀ T : Over S, AreNaturallyEquivalentOver W.hom
      (baseProd.lift (E T) (E T) ≫ m').left (E T).left := fun T => by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (baseProd.lift (E T) (E T)).left hm₁
    rw [← Over.comp_left, ← Over.comp_left, baseProd.lift_fst, ← Category.assoc,
      baseProd.comp_lift, baseProd.lift_snd] at h
    exact CatTransfer.areNaturallyEquivalentOver_trans hqW (areNaturallyEquivalentOver_lift_comp
      hW hW hW m' (CatTransfer.areNaturallyEquivalentOver_symm hqW (hne T))
      (CatTransfer.areNaturallyEquivalentOver_rfl _)) h
  let μ := (P ≫ M) ≫ q
  let ν := (P ≫ M') ≫ q
  have hμ := hkeep hM (hne _)
  have hν := hkeep hM' (hne' _)
  refine ⟨μ, ⟨hΦ₀, G₀, hG₀, hG₁, hG₂⟩, hp, ?_⟩
  -- the shears are inverse up to homotopy
  have hinv : ∀ {A B : baseProd L L ⟶ L},
      AreNaturallyEquivalentOver L.hom (((P ≫ A) ≫ q) ≫ i).left (P ≫ A).left →
      AreNaturallyEquivalentOver L.hom (((P ≫ B) ≫ q) ≫ i).left (P ≫ B).left →
      AreNaturallyEquivalentOver L.hom (baseProd.lift A (baseProd.snd L L) ≫ B).left
        (baseProd.fst L L).left →
      AreNaturallyEquivalentOver (baseProd (pathFibreProduct ev e) (pathFibreProduct ev e)).hom
        (baseProd.lift ((P ≫ A) ≫ q) (baseProd.snd _ _) ≫
          baseProd.lift ((P ≫ B) ≫ q) (baseProd.snd _ _)).left (𝟙 _) := fun {A B} hA hB h => by
    have h₁ : AreNaturallyEquivalentOver (pathFibreProduct ev e).hom
        (baseProd.lift ((P ≫ A) ≫ q) (baseProd.snd _ _) ≫ (P ≫ B) ≫ q).left
        (baseProd.fst _ _).left := by
      refine cancel (CatTransfer.areNaturallyEquivalentOver_trans hq ?_
        ((congrArg (AreNaturallyEquivalentOver L.hom _) ?_).mp
          (CatTransfer.areNaturallyEquivalentOver_comp_left P.left h)))
      · have hB' := CatTransfer.areNaturallyEquivalentOver_comp_left
          (baseProd.lift ((P ≫ A) ≫ q) (baseProd.snd _ _)).left hB
        rw [← Over.comp_left, ← Over.comp_left] at hB'
        rw [Category.assoc]
        refine CatTransfer.areNaturallyEquivalentOver_trans hq hB' ?_
        rw [← Category.assoc _ P B,
          show baseProd.lift ((P ≫ A) ≫ q) (baseProd.snd _ _) ≫ P =
              baseProd.lift (((P ≫ A) ≫ q) ≫ i) (baseProd.snd _ _ ≫ i) by
            rw [baseProd.comp_lift, ← Category.assoc _ (baseProd.fst _ _) i, baseProd.lift_fst,
              ← Category.assoc _ (baseProd.snd _ _) i, baseProd.lift_snd],
          ← Over.comp_left, ← Category.assoc P,
          show P ≫ baseProd.lift A (baseProd.snd L L) = baseProd.lift (P ≫ A)
              (baseProd.snd _ _ ≫ i) by rw [baseProd.comp_lift, baseProd.lift_snd]]
        exact areNaturallyEquivalentOver_lift_comp hL hL hL B hA
          (CatTransfer.areNaturallyEquivalentOver_rfl _)
      · exact congrArg CommaMorphism.left (baseProd.lift_fst _ _)
    rw [baseProd.comp_lift, baseProd.lift_snd,
      show 𝟙 (baseProd (pathFibreProduct ev e) (pathFibreProduct ev e)).left =
        (baseProd.lift (baseProd.fst _ _) (baseProd.snd _ _)).left from
          (pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
            ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)).symm]
    have := areNaturallyEquivalentOver_lift_comp hR hR hRR (𝟙 _) h₁
      (g := baseProd.snd _ _) (CatTransfer.areNaturallyEquivalentOver_rfl _)
    rwa [Category.comp_id, Category.comp_id] at this
  have hcM : AreNaturallyEquivalentOver L.hom (baseProd.swap L L ≫ M).left M.left := by
    refine areNaturallyEquivalentOver_of_uncurry hLL hW ?_
    rw [uncurry_lift_comp hM, hM]
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (baseProd.lift (uncurry
      (baseProd.fst L L)) (uncurry (baseProd.snd L L))).left hc
    rw [← Over.comp_left, ← Over.comp_left, ← Category.assoc, baseProd.comp_lift,
      baseProd.lift_fst, baseProd.lift_snd] at h
    exact h
  have hcμ : AreNaturallyEquivalentOver (pathFibreProduct ev e).hom
      (baseProd.swap _ _ ≫ μ).left μ.left := by
    refine cancel (CatTransfer.areNaturallyEquivalentOver_trans hq ?_
      (CatTransfer.areNaturallyEquivalentOver_trans hq
        (CatTransfer.areNaturallyEquivalentOver_comp_left P.left hcM)
        (CatTransfer.areNaturallyEquivalentOver_symm hq hμ)))
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (baseProd.swap (pathFibreProduct ev e) (pathFibreProduct ev e)).left hμ
    rw [← Over.comp_left, ← Over.comp_left] at h
    rw [Category.assoc]
    refine (congrArg (AreNaturallyEquivalentOver L.hom _) ?_).mp h
    rw [← Over.comp_left, ← Category.assoc, ← Category.assoc]
    refine congrArg (fun t => (t ≫ M).left) ?_
    rw [baseProd.comp_lift, baseProd.comp_lift, ← Category.assoc _ (baseProd.fst _ _) i,
      baseProd.lift_fst, ← Category.assoc _ (baseProd.snd _ _) i, baseProd.lift_snd,
      baseProd.lift_snd, baseProd.lift_fst]
  have hright : ∀ v, Function.Bijective fun c => (SSet.mapπ₀ (overFibreMap μ v) c,
      SSet.mapπ₀ (overFibreMap (baseProd.snd _ _) v) c) := fun v => by
    have h := (baseProd.componentsEquiv v).bijective.comp
      (bijective_mapπ₀_of_homotopyInverse (hinv hμ hν hM₁) (hinv hν hμ hM₂) v)
    exact (funext fun c => componentsEquiv_mapπ₀_lift _ _ v c) ▸ h
  refine ⟨fun v => ?_, hright, fun f g => areNaturallyEquivalentOver_uncurry_rigidified_prod
    hN hW he hc hM _ hact hΦa hμ f g⟩
  have hswap : AreNaturallyEquivalentOver
      (baseProd (pathFibreProduct ev e) (pathFibreProduct ev e)).hom
      (baseProd.swap _ _ ≫ baseProd.swap _ _).left
      (𝟙 (baseProd (pathFibreProduct ev e) (pathFibreProduct ev e)).left) := by
    rw [baseProd.comp_lift, baseProd.lift_snd, baseProd.lift_fst,
      show (baseProd.lift (baseProd.fst (pathFibreProduct ev e) (pathFibreProduct ev e))
        (baseProd.snd _ _)).left = 𝟙 _ from
          pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
            ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have h := Prod.swap_bijective.comp
    ((hright v).comp (bijective_mapπ₀_of_homotopyInverse hswap hswap v))
  refine Eq.mp (congrArg Function.Bijective (funext fun c => ?_)) h
  refine Prod.ext ?_ ?_
  · exact (overFibreMap_comp_apply _ _ v c).symm.trans
      (congrArg (fun φ => SSet.mapπ₀ (overFibreMap φ v) c) (baseProd.lift_snd _ _))
  · exact (overFibreMap_comp_apply _ _ v c).symm.trans
      (congrFun (mapπ₀_overFibreMap_eq hcμ v) c)

end SatakeTheory.RankOne.LanglandsSpectral

end
