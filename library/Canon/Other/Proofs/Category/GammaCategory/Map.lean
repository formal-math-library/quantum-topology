import Canon.Other.Proofs.Category.GammaCategory

/-!
# Braided functors from maps of categories over Segal's category

A natural map of diagrams of categories over finite pointed sets gives at `⟨1⟩` a braided monoidal
functor.
-/

open CategoryTheory MonoidalCategory

namespace Canon

namespace GammaCategory

open SegalGamma

variable {P Q : GammaCategory} (τ : P.diagram ⟶ Q.diagram) {m k : ℕ}
  {a b c : SegalGamma.mk m ⟶ SegalGamma.mk 1}

/-- The component of a map of diagrams at `⟨m⟩`. -/
abbrev levelMap (m : ℕ) : P.Level m ⥤ Q.Level m :=
  (τ.app (SegalGamma.mk m)).toFunctor

/-- The functor of underlying categories induced by a map of diagrams: its component at `⟨1⟩`. -/
def underlyingMap : P.Underlying ⥤ Q.Underlying :=
  (τ.app (SegalGamma.mk 1)).toFunctor

/-- The naturality of a map of diagrams at a map to `⟨1⟩`. -/
theorem levelMap_comp_pr (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) :
    levelMap τ m ⋙ Q.pr a = P.pr a ⋙ underlyingMap τ :=
  (congrArg Cat.Hom.toFunctor (τ.naturality a)).symm

/-- The naturality of a map of diagrams at a map to `⟨1⟩`, as an isomorphism. -/
def mapCmp (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) (W : P.Level m) :
    (Q.pr a).obj ((levelMap τ m).obj W) ≅ (underlyingMap τ).obj ((P.pr a).obj W) :=
  eqToIso (Functor.congr_obj (levelMap_comp_pr τ a) W)

theorem mapCmp_naturality (a : SegalGamma.mk m ⟶ SegalGamma.mk 1) {W W' : P.Level m}
    (φ : W ⟶ W') :
    (Q.pr a).map ((levelMap τ m).map φ) ≫ (mapCmp τ a W').hom =
      (mapCmp τ a W).hom ≫ (underlyingMap τ).map ((P.pr a).map φ) :=
  (eqToIso (levelMap_comp_pr τ a)).hom.naturality φ |> fun h ↦ by
    simpa [mapCmp, eqToHom_app] using h

theorem levelMap_levelFunctor (h : SegalGamma.mk m ⟶ SegalGamma.mk k) (W : P.Level m) :
    (levelMap τ k).obj ((P.levelFunctor h).obj W) =
      (Q.levelFunctor h).obj ((levelMap τ m).obj W) :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (τ.naturality h)) W

theorem mapCmp_levelFunctor (h : SegalGamma.mk m ⟶ SegalGamma.mk k)
    (a' : SegalGamma.mk k ⟶ SegalGamma.mk 1) (ha : h ≫ a' = a) (W : P.Level m) :
    (mapCmp τ a' ((P.levelFunctor h).obj W)).hom ≫
        (underlyingMap τ).map ((cmp h a' ha).hom.app W) =
      (Q.pr a').map (eqToHom (levelMap_levelFunctor τ h W)) ≫
        (cmp h a' ha).hom.app ((levelMap τ m).obj W) ≫ (mapCmp τ a W).hom := by
  simp [mapCmp, cmp, eqToHom_app, eqToHom_map]

/-- The comparison `F(aW) ⊗ F(bW) ≅ F(cW)` of an object with a decomposition `c = a + b`. -/
noncomputable def mapSumIso (e : IsSum a b c) (W : P.Level m) :
    tensor ((underlyingMap τ).obj ((P.pr a).obj W)) ((underlyingMap τ).obj ((P.pr b).obj W)) ≅
      (underlyingMap τ).obj ((P.pr c).obj W) :=
  tensorIso' (mapCmp τ a W).symm (mapCmp τ b W).symm ≪≫ sumIso e ((levelMap τ m).obj W) ≪≫
    mapCmp τ c W

theorem mapSumIso_naturality (e : IsSum a b c) {W W' : P.Level m} (φ : W ⟶ W') :
    tensorMap ((underlyingMap τ).map ((P.pr a).map φ))
        ((underlyingMap τ).map ((P.pr b).map φ)) ≫ (mapSumIso τ e W').hom =
      (mapSumIso τ e W).hom ≫ (underlyingMap τ).map ((P.pr c).map φ) := by
  have inv_nat : ∀ a : SegalGamma.mk m ⟶ SegalGamma.mk 1,
      (underlyingMap τ).map ((P.pr a).map φ) ≫ (mapCmp τ a W').inv =
        (mapCmp τ a W).inv ≫ (Q.pr a).map ((levelMap τ m).map φ) := fun a ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← mapCmp_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [mapSumIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, tensorMap_comp, inv_nat, inv_nat, ← tensorMap_comp, Category.assoc,
    ← Category.assoc (tensorMap ((Q.pr a).map _) _), sumIso_naturality, Category.assoc,
    mapCmp_naturality]

theorem mapSumIso_levelFunctor {a' b' c' : SegalGamma.mk k ⟶ SegalGamma.mk 1}
    (e : IsSum a' b' c') (h : SegalGamma.mk m ⟶ SegalGamma.mk k) (ha : h ≫ a' = a)
    (hb : h ≫ b' = b) (hc : h ≫ c' = c) (e' : IsSum a b c) (W : P.Level m) :
    tensorMap ((underlyingMap τ).map ((cmp h a' ha).hom.app W))
        ((underlyingMap τ).map ((cmp h b' hb).hom.app W)) ≫ (mapSumIso τ e' W).hom =
      (mapSumIso τ e ((P.levelFunctor h).obj W)).hom ≫
        (underlyingMap τ).map ((cmp h c' hc).hom.app W) := by
  have inv_cmp : ∀ {a a'} (ha : h ≫ a' = a),
      (underlyingMap τ).map ((cmp h a' ha).hom.app W) ≫ (mapCmp τ a W).inv =
        (mapCmp τ a' ((P.levelFunctor h).obj W)).inv ≫
          (Q.pr a').map (eqToHom (levelMap_levelFunctor τ h W)) ≫
            (cmp h a' ha).hom.app ((levelMap τ m).obj W) := fun {a a'} ha ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, mapCmp_levelFunctor, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [mapSumIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, tensorMap_comp, inv_cmp ha, inv_cmp hb, ← tensorMap_comp, ← tensorMap_comp,
    Category.assoc, Category.assoc, ← Category.assoc (tensorMap ((cmp h a' ha).hom.app _) _),
    sumIso_levelFunctor e h ha hb hc e', Category.assoc,
    ← Category.assoc (tensorMap ((Q.pr a').map _) _), sumIso_naturality, Category.assoc,
    mapCmp_levelFunctor]

/-- The tensorator: the comparison at a lift to `⟨2⟩`. -/
noncomputable def mapTensorIso (x y : P.Underlying) :
    tensor ((underlyingMap τ).obj x) ((underlyingMap τ).obj y) ≅
      (underlyingMap τ).obj (tensor x y) :=
  tensorIso' ((underlyingMap τ).mapIso (fstIso x y).symm)
      ((underlyingMap τ).mapIso (sndIso x y).symm) ≪≫
    mapSumIso τ isSum_two (lift ![x, y]) ≪≫
      (underlyingMap τ).mapIso ((sumIso isSum_two (lift ![x, y])).symm ≪≫
        tensorIso' (fstIso x y) (sndIso x y))

theorem mapTensorIso_naturality {x x' y y' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y') :
    tensorMap ((underlyingMap τ).map f) ((underlyingMap τ).map g) ≫ (mapTensorIso τ x' y').hom =
      (mapTensorIso τ x y).hom ≫ (underlyingMap τ).map (tensorMap f g) := by
  let u := (fstIso x y).hom ≫ f ≫ (fstIso x' y').inv
  let v := (sndIso x y).hom ≫ g ≫ (sndIso x' y').inv
  have h := mapSumIso_naturality τ isSum_two (liftHom₂ u v)
  have h' := sumIso_naturality isSum_two (liftHom₂ u v)
  rw [pr_liftHom₂_zero, pr_liftHom₂_one] at h h'
  have h'' : (P.pr (sumMap 2)).map (liftHom₂ u v) ≫ (sumIso isSum_two (lift ![x', y'])).inv =
      (sumIso isSum_two (lift ![x, y])).inv ≫ tensorMap u v := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [mapTensorIso, Iso.trans_hom, tensorIso'_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  calc _ = tensorMap ((underlyingMap τ).map (fstIso x y).inv)
          ((underlyingMap τ).map (sndIso x y).inv) ≫
        (tensorMap ((underlyingMap τ).map u) ((underlyingMap τ).map v) ≫
          (mapSumIso τ isSum_two (lift ![x', y'])).hom) ≫
        (underlyingMap τ).map ((sumIso isSum_two (lift ![x', y'])).inv ≫
          tensorMap (fstIso x' y').hom (sndIso x' y').hom) := by
        simp only [← Category.assoc, tensorMap_comp, ← Functor.map_comp]
        simp [u, v]
    _ = _ := by
        rw [h]
        simp only [Category.assoc, ← Functor.map_comp]
        rw [← Category.assoc ((P.pr (sumMap 2)).map _), h'', Category.assoc, tensorMap_comp,
          tensorMap_comp]
        simp [u, v]

/-- The tensorator at the images of one object is the comparison there. -/
theorem mapTensorIso_eq (e : IsSum a b c) (W : P.Level m) :
    (mapTensorIso τ ((P.pr a).obj W) ((P.pr b).obj W)).hom ≫
        (underlyingMap τ).map (sumIso e W).hom = (mapSumIso τ e W).hom := by
  let V := (P.levelFunctor (pair a b)).obj W
  let A : (P.pr (proj 2 0)).obj V ≅ (P.pr a).obj W := (cmp (P := P) _ _ e.pair_proj_zero).app W
  let B : (P.pr (proj 2 1)).obj V ≅ (P.pr b).obj W := (cmp (P := P) _ _ e.pair_proj_one).app W
  have hV : (mapTensorIso τ ((P.pr (proj 2 0)).obj V) ((P.pr (proj 2 1)).obj V)).hom ≫
      (underlyingMap τ).map (sumIso isSum_two V).hom = (mapSumIso τ isSum_two V).hom := by
    let φ := liftHom₂ (W := lift ![(P.pr (proj 2 0)).obj V, (P.pr (proj 2 1)).obj V]) (W' := V)
      (fstIso _ _).hom (sndIso _ _).hom
    have h := mapSumIso_naturality τ isSum_two φ
    have h' := sumIso_naturality isSum_two φ
    rw [pr_liftHom₂_zero, pr_liftHom₂_one] at h h'
    simp only [mapTensorIso, Iso.trans_hom, tensorIso'_hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc, ← Functor.map_comp]
    rw [h', Iso.inv_hom_id_assoc, ← h, ← Category.assoc, tensorMap_comp, ← Functor.map_comp,
      ← Functor.map_comp, Iso.inv_hom_id, Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      tensorMap_id, Category.id_comp]
  have s := mapSumIso_levelFunctor τ isSum_two _ e.pair_proj_zero e.pair_proj_one e.pair_fold e W
  have s' := sumIso_levelFunctor isSum_two _ e.pair_proj_zero e.pair_proj_one e.pair_fold e W
  rw [← cancel_epi (tensorIso' ((underlyingMap τ).mapIso A) ((underlyingMap τ).mapIso B)).hom,
    tensorIso'_hom, Functor.mapIso_hom, Functor.mapIso_hom, ← Category.assoc,
    mapTensorIso_naturality, Category.assoc, ← Functor.map_comp]
  simp only [A, B, Iso.app_hom]
  rw [s, s', Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ _) hV

/-- The comparison of units at one object. -/
noncomputable def mapBaseIso (W : P.Level m) :
    Q.unitObj ≅ (underlyingMap τ).obj ((P.pr (base m)).obj W) :=
  baseIso ((levelMap τ m).obj W) ≪≫ mapCmp τ (base m) W

/-- The comparison of units. -/
noncomputable def mapUnitIso : Q.unitObj ≅ (underlyingMap τ).obj P.unitObj :=
  mapBaseIso τ (lift fun i : Fin 0 ↦ i.elim0) ≪≫
    (underlyingMap τ).mapIso (baseIso (lift fun i : Fin 0 ↦ i.elim0)).symm

theorem mapBaseIso_naturality {W W' : P.Level m} (φ : W ⟶ W') :
    (mapBaseIso τ W).hom ≫ (underlyingMap τ).map ((P.pr (base m)).map φ) =
      (mapBaseIso τ W').hom := by
  simp only [mapBaseIso, Iso.trans_hom, Category.assoc]
  rw [← mapCmp_naturality, ← Category.assoc, baseIso_naturality]

/-- The unit comparison at any object is the comparison there. -/
theorem mapUnitIso_eq (W : P.Level m) :
    (mapUnitIso τ).hom ≫ (underlyingMap τ).map (baseIso W).hom = (mapBaseIso τ W).hom := by
  let V := (P.levelFunctor (toZero m)).obj W
  let φ : lift (fun i : Fin 0 ↦ i.elim0) ⟶ V := liftHom fun i ↦ i.elim0
  have hV : (mapUnitIso τ).hom ≫ (underlyingMap τ).map (baseIso V).hom =
      (mapBaseIso τ V).hom := by
    simp only [mapUnitIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      ← Functor.map_comp]
    rw [← baseIso_naturality φ, Iso.inv_hom_id_assoc, mapBaseIso_naturality]
  rw [← baseIso_levelFunctor (toZero m) W, Functor.map_comp, ← Category.assoc, hV]
  simp only [mapBaseIso, Iso.trans_hom, Category.assoc]
  rw [mapCmp_levelFunctor, ← Category.assoc (baseIso _).hom, baseIso_naturality,
    ← Category.assoc, baseIso_levelFunctor]

theorem associativity_pr (W : P.Level 3) :
    tensorMap (mapTensorIso τ ((P.pr (proj 3 0)).obj W) ((P.pr (proj 3 1)).obj W)).hom
          (𝟙 ((underlyingMap τ).obj ((P.pr (proj 3 2)).obj W))) ≫
        (mapTensorIso τ (tensor ((P.pr (proj 3 0)).obj W) ((P.pr (proj 3 1)).obj W))
          ((P.pr (proj 3 2)).obj W)).hom ≫
          (underlyingMap τ).map (assocIso _ _ _).hom =
      (assocIso _ _ _).hom ≫
        tensorMap (𝟙 ((underlyingMap τ).obj ((P.pr (proj 3 0)).obj W)))
            (mapTensorIso τ ((P.pr (proj 3 1)).obj W) ((P.pr (proj 3 2)).obj W)).hom ≫
          (mapTensorIso τ ((P.pr (proj 3 0)).obj W)
            (tensor ((P.pr (proj 3 1)).obj W) ((P.pr (proj 3 2)).obj W))).hom := by
  rw [← cancel_mono ((underlyingMap τ).mapIso
    (tensorIso' (Iso.refl _) (sumIso isSum_last₂ W) ≪≫ sumIso isSum_first_last₂ W)).hom]
  simp only [Functor.mapIso_hom, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Category.assoc,
    ← Functor.map_comp]
  rw [assocIso_eq isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂ W]
  simp only [Functor.map_comp]
  rw [← Category.assoc (mapTensorIso τ _ _).hom ((underlyingMap τ).map (tensorMap (sumIso _ _).hom _)),
    ← mapTensorIso_naturality, Category.assoc, mapTensorIso_eq, CategoryTheory.Functor.map_id,
    ← Category.assoc, tensorMap_comp, mapTensorIso_eq, Category.id_comp,
    ← Category.assoc (mapTensorIso τ _ _).hom ((underlyingMap τ).map (tensorMap _ (sumIso _ _).hom)),
    ← mapTensorIso_naturality, Category.assoc, mapTensorIso_eq, CategoryTheory.Functor.map_id,
    ← Category.assoc (tensorMap (𝟙 _) (mapTensorIso τ _ _).hom), tensorMap_comp, mapTensorIso_eq,
    Category.id_comp]
  let T := (levelMap τ 3).obj W
  let A := mapCmp τ (proj 3 0) W
  let B := mapCmp τ (proj 3 1) W
  let C := mapCmp τ (proj 3 2) W
  have key := assocIso_eq isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂ T
  rw [← cancel_epi (tensorIso' (tensorIso' A B) C).hom]
  simp only [tensorIso'_hom]
  conv_rhs => rw [← Category.assoc, assocIso_naturality, Category.assoc]
  simp only [mapSumIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, A, B, C, ← Category.assoc,
    tensorMap_comp, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  simp only [Iso.hom_inv_id, Category.comp_id, tensorMap_id, Category.id_comp]
  simpa only [Category.assoc, T] using (congrArg (· ≫ (mapCmp τ (sumMap 3) W).hom) key).symm

theorem associativity_mapTensorIso (x y z : P.Underlying) :
    tensorMap (mapTensorIso τ x y).hom (𝟙 _) ≫ (mapTensorIso τ (tensor x y) z).hom ≫
        (underlyingMap τ).map (assocIso x y z).hom =
      (assocIso _ _ _).hom ≫ tensorMap (𝟙 _) (mapTensorIso τ y z).hom ≫
        (mapTensorIso τ x (tensor y z)).hom := by
  let A := tripleIso₀ x y z
  let B := tripleIso₁ x y z
  let C := tripleIso₂ x y z
  let F := underlyingMap τ
  have h := associativity_pr τ (lift ![x, y, z])
  rw [← cancel_epi (tensorIso' (tensorIso' (F.mapIso A) (F.mapIso B)) (F.mapIso C)).hom]
  simp only [tensorIso'_hom, Functor.mapIso_hom, F]
  conv_lhs =>
    rw [← Category.assoc, tensorMap_comp, mapTensorIso_naturality, Category.comp_id,
      ← Category.id_comp ((underlyingMap τ).map C.hom), ← tensorMap_comp, Category.assoc,
      ← Category.assoc (tensorMap ((underlyingMap τ).map (tensorMap A.hom B.hom)) _),
      mapTensorIso_naturality, Category.assoc, ← Functor.map_comp, assocIso_naturality,
      Functor.map_comp]
  conv_rhs =>
    rw [← Category.assoc, assocIso_naturality, Category.assoc,
      ← Category.assoc (tensorMap ((underlyingMap τ).map A.hom) _), tensorMap_comp,
      mapTensorIso_naturality, Category.comp_id, ← Category.id_comp ((underlyingMap τ).map A.hom),
      ← tensorMap_comp, Category.assoc, mapTensorIso_naturality]
  simpa only [Category.assoc] using
    congrArg (· ≫ (underlyingMap τ).map (tensorMap A.hom (tensorMap B.hom C.hom))) h

theorem left_unitality_mapTensorIso (x : P.Underlying) :
    (leftIso ((underlyingMap τ).obj x)).hom =
      tensorMap (mapUnitIso τ).hom (𝟙 _) ≫ (mapTensorIso τ P.unitObj x).hom ≫
        (underlyingMap τ).map (leftIso x).hom := by
  have key : ∀ W : P.Level 1, (leftIso ((underlyingMap τ).obj ((P.pr (proj 1 0)).obj W))).hom =
      tensorMap (mapUnitIso τ).hom (𝟙 _) ≫
        (mapTensorIso τ P.unitObj ((P.pr (proj 1 0)).obj W)).hom ≫
          (underlyingMap τ).map (leftIso ((P.pr (proj 1 0)).obj W)).hom := fun W ↦ by
    rw [leftIso_eq]
    simp only [leftAt, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Functor.map_comp]
    rw [← Category.assoc (mapTensorIso τ _ _).hom, ← mapTensorIso_naturality, Category.assoc,
      mapTensorIso_eq, CategoryTheory.Functor.map_id, ← Category.assoc, tensorMap_comp,
      mapUnitIso_eq, Category.id_comp, ← cancel_epi (tensorIso' (Iso.refl Q.unitObj)
        (mapCmp τ (proj 1 0) W)).hom, tensorIso'_hom, Iso.refl_hom, leftIso_naturality, leftIso_eq]
    simp only [leftAt, mapBaseIso, mapSumIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom,
      Iso.refl_hom, Category.assoc]
    simp only [← Category.assoc, tensorMap_comp]
    simp
  let A := singleIso x
  rw [← cancel_epi (tensorIso' (Iso.refl Q.unitObj) ((underlyingMap τ).mapIso A)).hom,
    tensorIso'_hom, Iso.refl_hom, Functor.mapIso_hom, leftIso_naturality, key, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← leftIso_naturality, Functor.map_comp]
  rw [← Category.assoc (mapTensorIso τ _ _).hom, ← mapTensorIso_naturality, Category.assoc,
    CategoryTheory.Functor.map_id, ← Category.assoc, ← Category.assoc, tensorMap_comp,
    ← Category.assoc, ← Category.assoc, tensorMap_comp]
  simp

theorem right_unitality_mapTensorIso (x : P.Underlying) :
    (rightIso ((underlyingMap τ).obj x)).hom =
      tensorMap (𝟙 _) (mapUnitIso τ).hom ≫ (mapTensorIso τ x P.unitObj).hom ≫
        (underlyingMap τ).map (rightIso x).hom := by
  have key : ∀ W : P.Level 1, (rightIso ((underlyingMap τ).obj ((P.pr (proj 1 0)).obj W))).hom =
      tensorMap (𝟙 _) (mapUnitIso τ).hom ≫
        (mapTensorIso τ ((P.pr (proj 1 0)).obj W) P.unitObj).hom ≫
          (underlyingMap τ).map (rightIso ((P.pr (proj 1 0)).obj W)).hom := fun W ↦ by
    rw [rightIso_eq]
    simp only [rightAt, Iso.trans_hom, tensorIso'_hom, Iso.refl_hom, Functor.map_comp]
    rw [← Category.assoc (mapTensorIso τ _ _).hom, ← mapTensorIso_naturality, Category.assoc,
      mapTensorIso_eq, CategoryTheory.Functor.map_id, ← Category.assoc, tensorMap_comp,
      mapUnitIso_eq, Category.id_comp, ← cancel_epi (tensorIso' (mapCmp τ (proj 1 0) W)
        (Iso.refl Q.unitObj)).hom, tensorIso'_hom, Iso.refl_hom, rightIso_naturality, rightIso_eq]
    simp only [rightAt, mapBaseIso, mapSumIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom,
      Iso.refl_hom, Category.assoc]
    simp only [← Category.assoc, tensorMap_comp]
    simp
  let A := singleIso x
  rw [← cancel_epi (tensorIso' ((underlyingMap τ).mapIso A) (Iso.refl Q.unitObj)).hom,
    tensorIso'_hom, Iso.refl_hom, Functor.mapIso_hom, rightIso_naturality, key, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← rightIso_naturality, Functor.map_comp]
  rw [← Category.assoc (mapTensorIso τ _ _).hom, ← mapTensorIso_naturality, Category.assoc,
    CategoryTheory.Functor.map_id, ← Category.assoc, ← Category.assoc, tensorMap_comp,
    ← Category.assoc, ← Category.assoc, tensorMap_comp]
  simp

theorem braided_mapTensorIso (x y : P.Underlying) :
    (mapTensorIso τ x y).hom ≫ (underlyingMap τ).map (braidIso x y).hom =
      (braidIso _ _).hom ≫ (mapTensorIso τ y x).hom := by
  let W := lift ![x, y]
  let A := fstIso x y
  let B := sndIso x y
  have key : (mapTensorIso τ ((P.pr (proj 2 0)).obj W) ((P.pr (proj 2 1)).obj W)).hom ≫
      (underlyingMap τ).map (braidIso _ _).hom = (braidIso _ _).hom ≫ (mapTensorIso τ _ _).hom := by
    rw [← cancel_mono ((underlyingMap τ).mapIso (sumIso isSum_two.symm W)).hom, Functor.mapIso_hom,
      Category.assoc, Category.assoc, ← Functor.map_comp, braidIso_eq isSum_two W,
      mapTensorIso_eq τ isSum_two W,
      mapTensorIso_eq, ← cancel_epi (tensorIso' (mapCmp τ (proj 2 0) W)
        (mapCmp τ (proj 2 1) W)).hom, tensorIso'_hom, ← Category.assoc (tensorMap _ _) (braidIso _ _).hom,
      braidIso_naturality]
    simp only [mapSumIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Category.assoc]
    rw [← braidIso_eq isSum_two ((levelMap τ 2).obj W), Category.assoc]
    simp only [← Category.assoc, tensorMap_comp]
    simp [tensorMap_comp, tensorMap_id]
  rw [← cancel_epi (tensorIso' ((underlyingMap τ).mapIso A) ((underlyingMap τ).mapIso B)).hom,
    tensorIso'_hom, Functor.mapIso_hom, Functor.mapIso_hom, ← Category.assoc,
    mapTensorIso_naturality, Category.assoc, ← Functor.map_comp, braidIso_naturality,
    Functor.map_comp, ← Category.assoc, key, Category.assoc, ← mapTensorIso_naturality,
    ← Category.assoc, ← braidIso_naturality, Category.assoc]

/-- The monoidal structure of the functor induced by a map of diagrams. -/
noncomputable def coreMonoidal : (underlyingMap τ).CoreMonoidal where
  εIso := mapUnitIso τ
  μIso := mapTensorIso τ
  μIso_hom_natural_left f x' := by
    have h := mapTensorIso_naturality τ f (𝟙 x')
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  μIso_hom_natural_right x' f := by
    have h := mapTensorIso_naturality τ (𝟙 x') f
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  associativity := associativity_mapTensorIso τ
  left_unitality := left_unitality_mapTensorIso τ
  right_unitality := right_unitality_mapTensorIso τ

/-- A map of categories over finite pointed sets induces a braided monoidal functor of the
underlying categories: its tensorator is its naturality at a lift to `⟨2⟩`. -/
noncomputable instance : (underlyingMap τ).Braided where
  toMonoidal := (coreMonoidal τ).toMonoidal
  braided := braided_mapTensorIso τ

end GammaCategory

end Canon
