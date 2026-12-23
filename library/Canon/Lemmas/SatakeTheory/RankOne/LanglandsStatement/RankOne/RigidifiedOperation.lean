import Canon.Lemmas.InfinityCat.BaseProductFibres
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.LocalSystemsSplit

/-!
# The operation on rigidified maps into a group stack

A commutative operation `m` of `W` whose shear is an equivalence induces one on the mapping object
of `N` and `W`, carried to `m` by evaluation at a section.  When translation at a point `e` is
homotopic to the identity and the mapping object is the product of a left fibration `R` with `W`,
evaluation being the projection, `R` inherits an operation: on components it is the subgroup of the
maps whose value is in the component of `e`, so both its shears are bijective on components.

## Main results

* `InfinityCat.mappingFibration.exists_operation`: the operation on the mapping object.
* `InfinityCat.exists_bijective_shear_of_split`: the operation on a complement of `W`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

variable {S : SSet.{u}} {T J O L W R : Over S}

theorem overFibreMap_comp_apply {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) (v : S _⦋0⦌)
    (c : SSet.π₀ (pullback X.hom (SSet.const (X := Δ[0]) v))) :
    SSet.mapπ₀ (overFibreMap (f ≫ g) v) c =
      SSet.mapπ₀ (overFibreMap g v) (SSet.mapπ₀ (overFibreMap f v) c) := by
  rw [pathFibreProduct.overFibreMap_comp_eq, SSet.mapπ₀_comp_apply]

theorem mapπ₀_overFibreMap_id (X : Over S) (v : S _⦋0⦌)
    (c : SSet.π₀ (pullback X.hom (SSet.const (X := Δ[0]) v))) :
    SSet.mapπ₀ (overFibreMap (𝟙 X) v) c = c := by
  rw [show overFibreMap (𝟙 X) v = 𝟙 _ from pullback.hom_ext (by simp [overFibreMap, pullback.map])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), SSet.mapπ₀_id_apply]

/-- A pair of maps on components. -/
theorem componentsEquiv_mapπ₀_lift (f : T ⟶ J) (g : T ⟶ O) (v : S _⦋0⦌)
    (c : SSet.π₀ (pullback T.hom (SSet.const (X := Δ[0]) v))) :
    baseProd.componentsEquiv v (SSet.mapπ₀ (overFibreMap (baseProd.lift f g) v) c) =
      (SSet.mapπ₀ (overFibreMap f v) c, SSet.mapπ₀ (overFibreMap g v) c) :=
  Prod.ext
    ((overFibreMap_comp_apply _ _ v c).symm.trans
      (congrArg (fun φ => SSet.mapπ₀ (overFibreMap φ v) c) (baseProd.lift_fst f g)))
    ((overFibreMap_comp_apply _ _ v c).symm.trans
      (congrArg (fun φ => SSet.mapπ₀ (overFibreMap φ v) c) (baseProd.lift_snd f g)))

namespace mappingFibration

open _root_.InfinityCat.mappingFibration
open pathFibreProduct SSet.ArrowRetraction

variable {N : Over S}

/-- The pairs with a point of the source, along a map of families. -/
abbrev pairsOver (g : T ⟶ J) :
    Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ Over.mk (pullback.snd J.hom N.hom ≫ N.hom) :=
  Over.homMk (pairsMap g.left (Over.w g) N.hom) (pullback.lift_snd_assoc _ _ _ _)

theorem uncurry_comp (g : T ⟶ J) (f : J ⟶ mappingFibration N W) :
    uncurry (g ≫ f) = pairsOver g ≫ uncurry f :=
  Over.OverMorphism.ext (uncurry_comp_left g f)

/-- The value at a section, of the pairs with a point of the source. -/
abbrev pairsSection (σ : Over.mk (𝟙 S) ⟶ N) (T : Over S) :
    T ⟶ Over.mk (pullback.snd T.hom N.hom ≫ N.hom) :=
  Over.homMk (pullback.lift (𝟙 _) (T.hom ≫ σ.left) (by
      rw [Category.id_comp, Category.assoc, Over.w σ]
      exact (Category.comp_id _).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (T.hom ≫ ·) (Over.w σ)).trans (Category.comp_id _))))

theorem comp_evalSection (σ : Over.mk (𝟙 S) ⟶ N) (f : T ⟶ mappingFibration N W) :
    f ≫ evalSection σ W = pairsSection σ T ≫ uncurry f :=
  Over.OverMorphism.ext (comp_evalSection_left σ f)

/-- **The pointwise operation.** A commutative operation whose shear is an equivalence gives one
on the mapping object with values the operation, whose second shear is bijective on components. -/
theorem exists_operation [SSet.Quasicategory S] (hW : leftFibrations W.hom)
    (σ : Over.mk (𝟙 S) ⟶ N) (m : baseProd W W ⟶ W)
    (hm : IsEquivalenceOver (baseProd W W).hom (baseProd W W).hom (shearMap m).left)
    (hc : AreNaturallyEquivalentOver W.hom (baseProd.swap W W ≫ m).left m.left) :
    ∃ M : baseProd (mappingFibration N W) (mappingFibration N W) ⟶ mappingFibration N W,
      M ≫ evalSection σ W = baseProd.lift (baseProd.fst _ _ ≫ evalSection σ W)
          (baseProd.snd _ _ ≫ evalSection σ W) ≫ m ∧
        AreNaturallyEquivalentOver (mappingFibration N W).hom (baseProd.swap _ _ ≫ M).left M.left ∧
        ∀ v, Function.Bijective fun c =>
          (SSet.mapπ₀ (overFibreMap M v) c,
            SSet.mapπ₀ (overFibreMap (baseProd.snd _ _) v) c) := by
  have hL : leftFibrations (mappingFibration N W).hom := mappingFibration.leftFibrations_hom hW
  have hP := baseProd.leftFibrations_hom hL hL
  have hq := SSet.leftFibrations.isCoCartesianFibration hW
  have := hW.innerFibration
  let P := baseProd (mappingFibration N W) (mappingFibration N W)
  let x : P ⟶ mappingFibration N W := baseProd.fst _ _
  let y : P ⟶ mappingFibration N W := baseProd.snd _ _
  let V := baseProd.lift (uncurry x) (uncurry y)
  -- the inverse of the shear
  obtain ⟨-, g, hg, hg₁, hg₂⟩ := hm
  let g' : baseProd W W ⟶ baseProd W W := Over.homMk g hg
  let m' : baseProd W W ⟶ W := g' ≫ baseProd.fst W W
  obtain ⟨M, hM⟩ := exists_uncurry_eq (N := N) hP (V ≫ m)
  obtain ⟨M', hM'⟩ := exists_uncurry_eq (N := N) hP (V ≫ m')
  -- values of an operation after a pair
  have pair : ∀ (a b : P ⟶ mappingFibration N W) (n : baseProd W W ⟶ W)
      (A : P ⟶ mappingFibration N W), uncurry A = V ≫ n →
      uncurry (baseProd.lift a b ≫ A) = baseProd.lift (uncurry a) (uncurry b) ≫ n :=
    fun a b n A hA => by
      rw [uncurry_comp, hA, ← Category.assoc, baseProd.comp_lift, ← uncurry_comp, ← uncurry_comp,
        baseProd.lift_fst, baseProd.lift_snd]
  -- homotopic operations give homotopic pointwise ones
  have homotopic : ∀ {A B : P ⟶ mappingFibration N W} {n n' : baseProd W W ⟶ W},
      uncurry A = V ≫ n → uncurry B = V ≫ n' → AreNaturallyEquivalentOver W.hom n.left n'.left →
      AreNaturallyEquivalentOver (mappingFibration N W).hom A.left B.left :=
    fun {A B n n'} hA hB h => areNaturallyEquivalentOver_of_uncurry hP hW (by
      rw [hA, hB]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left V.left h)
  refine ⟨M, ?_, ?_, fun v => ?_⟩
  · rw [comp_evalSection, hM, ← Category.assoc (pairsSection σ _), baseProd.comp_lift,
      ← comp_evalSection, ← comp_evalSection]
  · refine homotopic (n := baseProd.swap W W ≫ m) ?_ hM hc
    rw [pair y x m M hM, ← Category.assoc V, baseProd.comp_lift, baseProd.lift_snd,
      baseProd.lift_fst]
  have h₁ : AreNaturallyEquivalentOver (mappingFibration N W).hom
      (baseProd.lift M y ≫ M').left x.left := by
    refine homotopic (n := baseProd.lift m (baseProd.snd W W) ≫ m') (n' := baseProd.fst W W)
      ?_ (baseProd.lift_fst _ _).symm ?_
    · rw [pair M y m' M' hM', hM, ← Category.assoc V, baseProd.comp_lift, baseProd.lift_snd]
    · have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
        (baseProd.fst W W).left (Over.w _) hg₁
      rw [Category.id_comp, Category.assoc] at h
      exact CatTransfer.areNaturallyEquivalentOver_symm hq h
  have h₂ : AreNaturallyEquivalentOver (mappingFibration N W).hom
      (baseProd.lift M' y ≫ M).left x.left := by
    refine homotopic (n := baseProd.lift m' (baseProd.snd W W) ≫ m) (n' := baseProd.fst W W)
      ?_ (baseProd.lift_fst _ _).symm ?_
    · rw [pair M' y m M hM, hM', ← Category.assoc V (baseProd.lift m' _), baseProd.comp_lift,
        baseProd.lift_snd]
    · have hsnd : AreNaturallyEquivalentOver W.hom (g ≫ (baseProd.snd W W).left)
          (baseProd.snd W W).left := by
        have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
          (baseProd.snd W W).left (Over.w _) hg₂
        rw [Category.id_comp, Category.assoc] at h
        rw [show (shearMap m).left ≫ (baseProd.snd W W).left = (baseProd.snd W W).left from
          shearMap_left_snd m] at h
        exact h
      have hW' := InfinityCat.areNaturallyEquivalentOver_pairs hW hW
        (F := (baseProd.lift m' (baseProd.snd W W)).left) (G := g)
        (by
          rw [show (baseProd.lift m' (baseProd.snd W W)).left ≫ pullback.fst W.hom W.hom =
            g ≫ pullback.fst W.hom W.hom from pullback.lift_fst _ _ _]
          exact CatTransfer.areNaturallyEquivalentOver_rfl _)
        (by
          rw [show (baseProd.lift m' (baseProd.snd W W)).left ≫ pullback.snd W.hom W.hom =
            pullback.snd W.hom W.hom from pullback.lift_snd _ _ _]
          exact CatTransfer.areNaturallyEquivalentOver_symm hq hsnd)
      have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
        m.left (Over.w m) hW'
      have h' := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
        (baseProd.fst W W).left (Over.w _) hg₂
      rw [Category.id_comp, Category.assoc, show (shearMap m).left ≫ (baseProd.fst W W).left =
        m.left
        from shearMap_left_fst m] at h'
      exact CatTransfer.areNaturallyEquivalentOver_trans hq h h'
  -- the two pointwise shears are inverse on components
  let e : SSet.π₀ _ ≃ _ := baseProd.componentsEquiv (J := mappingFibration N W)
    (O := mappingFibration N W) v
  refine Function.bijective_iff_has_inverse.2
    ⟨fun p => (e.symm (SSet.mapπ₀ (overFibreMap M' v) (e.symm p), p.2)), fun c => ?_, fun p => ?_⟩
  · refine e.injective (Prod.ext ?_ ?_)
    · rw [Equiv.apply_symm_apply]
      refine (congrArg (SSet.mapπ₀ (overFibreMap M' v)) (e.symm_apply_eq.2
        (componentsEquiv_mapπ₀_lift M y v c).symm)).trans ?_
      rw [← overFibreMap_comp_apply, mapπ₀_overFibreMap_eq h₁ v]
      rfl
    · rw [Equiv.apply_symm_apply]
      rfl
  · refine Prod.ext ?_ (congrArg Prod.snd
      (e.apply_symm_apply (SSet.mapπ₀ (overFibreMap M' v) (e.symm p), p.2)) :)
    obtain ⟨c, rfl⟩ := e.surjective p
    dsimp only
    rw [Equiv.symm_apply_apply]
    refine (congrArg (SSet.mapπ₀ (overFibreMap M v)) (e.symm_apply_eq.2
      (componentsEquiv_mapπ₀_lift M' y v c).symm)).trans ?_
    rw [← overFibreMap_comp_apply, mapπ₀_overFibreMap_eq h₂ v]
    rfl

end mappingFibration

/-- The components of a fibre of the base are one point. -/
theorem nonempty_unique_π₀_fibre_base (v : S _⦋0⦌) :
    Nonempty (Unique (SSet.π₀ (pullback (Over.mk (𝟙 S)).hom (SSet.const (X := Δ[0]) v)))) := by
  obtain ⟨x, -⟩ := exists_fibre_point (W := Over.mk (𝟙 S)) v rfl
  refine ⟨{ default := SSet.π₀.mk x, uniq := fun d => ?_ }⟩
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective d
  exact congrArg SSet.π₀.mk (fibre_point_ext ((hom_app_fst y).trans (hom_app_fst x).symm))

/-- **The operation on a complement.** If a commutative operation of `L` with bijective shear is
carried by `ev` to one of `W` with unit `e` and `L` is the product of `R` with `W`, `ev` being the
projection, then `R` has an operation with both shears bijective on components. -/
theorem exists_bijective_shear_of_split (e : Over.mk (𝟙 S) ⟶ W) (m : baseProd W W ⟶ W)
    (he : AreNaturallyEquivalentOver W.hom (pathFibreProduct.translation m e).left (𝟙 W.left))
    {ev : L ⟶ W} (M : baseProd L L ⟶ L)
    (hev : M ≫ ev = baseProd.lift (baseProd.fst L L ≫ ev) (baseProd.snd L L ≫ ev) ≫ m)
    (hc : AreNaturallyEquivalentOver L.hom (baseProd.swap L L ≫ M).left M.left)
    (hM : ∀ v, Function.Bijective fun c =>
      (SSet.mapπ₀ (overFibreMap M v) c, SSet.mapπ₀ (overFibreMap (baseProd.snd L L) v) c))
    (Φ : baseProd R W ⟶ L) (hΦ : IsEquivalenceOver (baseProd R W).hom L.hom Φ.left)
    (hp : AreNaturallyEquivalentOver W.hom (Φ ≫ ev).left (baseProd.snd R W).left) :
    ∃ μ : baseProd R R ⟶ R,
      (∀ v, Function.Bijective fun c =>
        (SSet.mapπ₀ (overFibreMap (baseProd.fst R R) v) c, SSet.mapπ₀ (overFibreMap μ v) c)) ∧
      ∀ v, Function.Bijective fun c =>
        (SSet.mapπ₀ (overFibreMap μ v) c, SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) c) := by
  obtain ⟨-, g, hg, hg₁, hg₂⟩ := hΦ
  let G : L ⟶ baseProd R W := Over.homMk g hg
  let toPoint : ∀ X : Over S, X ⟶ Over.mk (𝟙 S) := fun X => Over.homMk X.hom (Category.comp_id _)
  let i : R ⟶ L := baseProd.lift (𝟙 R) (toPoint R ≫ e) ≫ Φ
  let q : L ⟶ R := G ≫ baseProd.fst R W
  let μ : baseProd R R ⟶ R :=
    baseProd.lift (baseProd.fst R R ≫ i) (baseProd.snd R R ≫ i) ≫ M ≫ q
  refine ⟨μ, ?_⟩
  suffices key : ∀ v, (∀ a b : SSet.π₀ (pullback R.hom (SSet.const (X := Δ[0]) v)),
      SSet.mapπ₀ (overFibreMap μ v) ((baseProd.componentsEquiv v).symm (a, b)) =
        SSet.mapπ₀ (overFibreMap μ v) ((baseProd.componentsEquiv v).symm (b, a))) ∧
      Function.Bijective fun c =>
        (SSet.mapπ₀ (overFibreMap μ v) c, SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) c) by
    refine ⟨fun v => ?_, fun v => (key v).2⟩
    let E := baseProd.componentsEquiv (J := R) (O := R) v
    have hs : ∀ c, (SSet.mapπ₀ (overFibreMap (baseProd.fst R R) v) c,
        SSet.mapπ₀ (overFibreMap μ v) c) =
          Prod.swap (SSet.mapπ₀ (overFibreMap μ v) (E.symm (E c).swap),
            SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) (E.symm (E c).swap)) := fun c =>
      Prod.ext (congrArg Prod.snd (E.apply_symm_apply (E c).swap)).symm
        ((congrArg _ (E.symm_apply_apply c).symm).trans ((key v).1 _ _))
    rw [funext hs]
    exact Prod.swap_bijective.comp ((key v).2.comp (E.symm.bijective.comp
      (Prod.swap_bijective.comp E.bijective)))
  intro v
  let p := (nonempty_unique_π₀_fibre_base (S := S) v).some.default
  let ε := SSet.mapπ₀ (overFibreMap e v) p
  let EL := baseProd.componentsEquiv (J := L) (O := L) v
  let EW := baseProd.componentsEquiv (J := W) (O := W) v
  let EΦ := baseProd.componentsEquiv (J := R) (O := W) v
  let E := baseProd.componentsEquiv (J := R) (O := R) v
  let op a b := SSet.mapπ₀ (overFibreMap M v) (EL.symm (a, b))
  let φ := SSet.mapπ₀ (overFibreMap Φ v)
  let val := SSet.mapπ₀ (overFibreMap ev v)
  have hpoint : ∀ {X : Over S} c, SSet.mapπ₀ (overFibreMap (toPoint X ≫ e) v) c = ε := fun c =>
    (overFibreMap_comp_apply _ _ v c).trans (congrArg _
      ((nonempty_unique_π₀_fibre_base (S := S) v).some.uniq _))
  have hunit : ∀ z, SSet.mapπ₀ (overFibreMap m v) (EW.symm (ε, z)) = z := fun z => by
    have h := congrFun (mapπ₀_overFibreMap_eq (f := pathFibreProduct.translation m e) (g := 𝟙 W)
      he v) z
    have ht : pathFibreProduct.translation m e = baseProd.lift (toPoint W ≫ e) (𝟙 W) ≫ m :=
      Over.OverMorphism.ext rfl
    rw [ht, overFibreMap_comp_apply] at h
    have hl := componentsEquiv_mapπ₀_lift (toPoint W ≫ e) (𝟙 W) v z
    rw [mapπ₀_overFibreMap_id] at h hl
    rw [hpoint] at hl
    exact (congrArg _ (EW.symm_apply_eq.2 hl.symm)).trans h
  have hval : ∀ a b, val (op a b) = SSet.mapπ₀ (overFibreMap m v) (EW.symm (val a, val b)) :=
    fun a b => by
    refine (overFibreMap_comp_apply M ev v _).symm.trans ?_
    rw [hev, overFibreMap_comp_apply]
    refine congrArg _ (EW.eq_symm_apply.2 ((componentsEquiv_mapπ₀_lift _ _ v _).trans ?_))
    rw [overFibreMap_comp_apply, overFibreMap_comp_apply]
    exact Prod.ext (congrArg val (congrArg Prod.fst (EL.apply_symm_apply (a, b))))
      (congrArg val (congrArg Prod.snd (EL.apply_symm_apply (a, b))))
  have hcomm : ∀ a b, op a b = op b a := fun a b => by
    have h := congrFun (mapπ₀_overFibreMap_eq hc v) (EL.symm (a, b))
    rw [overFibreMap_comp_apply] at h
    refine h.symm.trans (congrArg _ (EL.eq_symm_apply.2
      ((componentsEquiv_mapπ₀_lift _ _ v _).trans ?_)))
    exact Prod.ext (congrArg Prod.snd (EL.apply_symm_apply (a, b)))
      (congrArg Prod.fst (EL.apply_symm_apply (a, b)))
  have hφp : ∀ c, val (φ c) = (EΦ c).2 := fun c =>
    (overFibreMap_comp_apply Φ ev v c).symm.trans (congrFun (mapπ₀_overFibreMap_eq hp v) c)
  have hφ₁ : ∀ c, SSet.mapπ₀ (overFibreMap G v) (φ c) = c := fun c => by
    refine (overFibreMap_comp_apply Φ G v c).symm.trans
      ((congrFun (mapπ₀_overFibreMap_eq (f := 𝟙 _) (g := Φ ≫ G) hg₁ v) c).symm.trans
        (mapπ₀_overFibreMap_id _ v c))
  have hφ₂ : ∀ l, φ (SSet.mapπ₀ (overFibreMap G v) l) = l := fun l => by
    refine (overFibreMap_comp_apply G Φ v l).symm.trans
      ((congrFun (mapπ₀_overFibreMap_eq (f := G ≫ Φ) (g := 𝟙 _) hg₂ v) l).trans ?_)
    rw [mapπ₀_overFibreMap_id]
  let ι := SSet.mapπ₀ (overFibreMap i v)
  have hι : ∀ r, ι r = φ (EΦ.symm (r, ε)) := fun r => by
    refine (overFibreMap_comp_apply _ _ v r).trans (congrArg φ (EΦ.eq_symm_apply.2
      ((componentsEquiv_mapπ₀_lift _ _ v r).trans ?_)))
    rw [mapπ₀_overFibreMap_id, hpoint]
  have hιval : ∀ r, val (ι r) = ε := fun r => by
    rw [hι, hφp, Equiv.apply_symm_apply]
  have hqι : ∀ r, SSet.mapπ₀ (overFibreMap q v) (ι r) = r := fun r => by
    rw [hι]
    refine (overFibreMap_comp_apply G _ v _).trans ((congrArg _ (hφ₁ _)).trans ?_)
    exact congrArg Prod.fst (EΦ.apply_symm_apply (r, ε))
  have hrange : ∀ l, val l = ε → ι (SSet.mapπ₀ (overFibreMap q v) l) = l := fun l hl => by
    rw [hι]
    refine (congrArg φ (EΦ.symm_apply_eq.2 (Prod.ext ?_ ?_))).trans (hφ₂ l)
    · exact overFibreMap_comp_apply G (baseProd.fst R W) v l
    · exact (hl.symm.trans (congrArg val (hφ₂ l).symm)).trans (hφp _)
  -- the operation is that of the mapping object on the maps with value `ε`
  have hμ : ∀ a b, ι (SSet.mapπ₀ (overFibreMap μ v) (E.symm (a, b))) = op (ι a) (ι b) :=
    fun a b => by
    refine (congrArg ι ((overFibreMap_comp_apply _ _ v _).trans
      ((congrArg _ (EL.eq_symm_apply.2 ?_)).trans (overFibreMap_comp_apply M q v _)))).trans
        (hrange _ ((hval _ _).trans (by rw [hιval, hιval]; exact hunit ε)))
    exact (componentsEquiv_mapπ₀_lift _ _ v _).trans (Prod.ext
      ((overFibreMap_comp_apply (baseProd.fst R R) i v _).trans
        (congrArg ι (congrArg Prod.fst (E.apply_symm_apply (a, b)))))
      ((overFibreMap_comp_apply (baseProd.snd R R) i v _).trans
        (congrArg ι (congrArg Prod.snd (E.apply_symm_apply (a, b))))))
  have hinj : Function.Injective ι := Function.LeftInverse.injective hqι
  refine ⟨fun a b => hinj (by rw [hμ, hμ, hcomm]), fun c c' h => ?_, fun t => ?_⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := E.symm.surjective c
    obtain ⟨⟨a', b'⟩, rfl⟩ := E.symm.surjective c'
    obtain rfl : b = b' := (congrArg Prod.snd (E.apply_symm_apply (a, b))).symm.trans
      ((congrArg Prod.snd h).trans (congrArg Prod.snd (E.apply_symm_apply (a', b'))))
    have h' : op (ι a) (ι b) = op (ι a') (ι b) :=
      (hμ a b).symm.trans ((congrArg ι (congrArg Prod.fst h)).trans (hμ a' b))
    have := (hM v).1 (a₁ := EL.symm (ι a, ι b)) (a₂ := EL.symm (ι a', ι b))
      (Prod.ext h' ((congrArg Prod.snd (EL.apply_symm_apply (ι a, ι b))).trans
        (congrArg Prod.snd (EL.apply_symm_apply (ι a', ι b))).symm))
    rw [hinj (congrArg Prod.fst (EL.symm.injective this))]
  · obtain ⟨r, b⟩ := t
    obtain ⟨d, hd⟩ := (hM v).2 (ι r, ι b)
    obtain ⟨⟨l, l'⟩, rfl⟩ := EL.symm.surjective d
    obtain rfl : l' = ι b :=
      (congrArg Prod.snd (EL.apply_symm_apply (l, l'))).symm.trans (congrArg Prod.snd hd)
    have hl : val l = ε := by
      have h : op (ι b) l = ι r := (hcomm _ _).trans (congrArg Prod.fst hd)
      have h' := (hval _ _).symm.trans (congrArg val h)
      rw [hιval, hιval, hunit] at h'
      exact h'
    refine ⟨E.symm (SSet.mapπ₀ (overFibreMap q v) l, b), Prod.ext (hinj ?_)
      (congrArg Prod.snd (E.apply_symm_apply (SSet.mapπ₀ (overFibreMap q v) l, b)) :)⟩
    rw [hμ, hrange l hl]
    exact congrArg Prod.fst hd

end SatakeTheory.RankOne.InfinityCat

end
