/-
The lift cell as a modification of module transformations.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellLaw
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftLaw
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftLegs
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftNatural

/-!
# The lift cell as a modification

For a module endofunctor of augmented objects the lift cell, with units inserted, is an
invertible module modification from joining alpha induction at `x` and `y` and passing the
tensor product to passing the two and joining.

* `FarTopology.Fusion.liftModIso`: the modification.
* `FarTopology.Fusion.liftModIso_app`: its component.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

/-- A square with one end split, read after the associator. -/
theorem core_conjSquare_split {D : Type*} [Bicategory D] {a a' b b' o : D} {u : a ⟶ a'}
    {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {p : a ⟶ o} {q : o ⟶ b} (n : u ≫ x' ≅ x ≫ v)
    (e : x ≅ p ≫ q) {P : a ⟶ b'} {Q : a ⟶ b'} {M₁ : u ≫ x' ⟶ P} {M₂ : P ⟶ Q} {M₃ : Q ⟶ x ≫ v}
    (h : M₁ ≫ M₂ ≫ M₃ = n.hom) :
    (Bicategory.conjSquare n e (Iso.refl x')).hom ≫ (α_ p q v).hom =
      M₁ ≫ M₂ ≫ M₃ ≫ e.hom ▷ v ≫ (α_ p q v).hom := by
  rw [reassoc_of% h]
  simp [Bicategory.conjSquare]

/-- An inserted unit moves past a cell. -/
theorem core_insertUnit_exchange {D : Type*} [Bicategory D] {a b : D} {P Q R : a ⟶ b}
    {j : a ⟶ a} {W : a ⟶ b} (E : P ⟶ Q) (i : 𝟙 a ⟶ j) (r : Q ⟶ R) (t : j ≫ R ⟶ W) :
    E ≫ (λ_ Q).inv ≫ i ▷ Q ≫ j ◁ r ≫ t = (λ_ P).inv ≫ i ▷ P ≫ j ◁ (E ≫ r) ≫ t := by
  rw [Bicategory.whiskerLeft_comp, Category.assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]

/-- Mapping a cell with units inserted, over plain cells. -/
theorem core_mapInsertUnits {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (G : C ⥤ᵖ D)
    {a b c d e : C} {p : a ⟶ e} {q : e ⟶ d} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (κ : p ≫ q ≅ (f ≫ g) ≫ h) {M' : G.map (p ≫ q) ⟶ G.map p ≫ G.map q}
    (hM : M' = (G.mapComp p q).hom)
    (μ : ∀ {i j l : C} (u : i ⟶ j) (v : j ⟶ l), G.map u ≫ G.map v ⟶ G.map (u ≫ v))
    (hμ : ∀ {i j l : C} (u : i ⟶ j) (v : j ⟶ l), μ u v = (G.mapComp u v).inv)
    (ι : ∀ i : C, 𝟙 (G.obj i) ⟶ G.map (𝟙 i)) (hι : ∀ i : C, ι i = (G.mapId i).inv)
    {K : G.map p ≫ G.map q ⟶ G.map f ≫ G.map g ≫ G.map h}
    (hK : K = (G.mapComp p q).inv ≫ G.map₂ κ.hom ≫ (G.mapComp (f ≫ g) h).hom ≫
      (G.mapComp f g).hom ▷ G.map h ≫ (α_ _ _ _).hom) :
    G.map₂ (κ ≪≫ insertUnits f g h).hom =
      M' ≫ K ≫
          ((λ_ (G.map f ≫ G.map g ≫ G.map h)).inv ≫ ι a ▷ _ ≫
            G.map (𝟙 a) ◁ G.map f ◁ ((λ_ (G.map g ≫ G.map h)).inv ≫ ι b ▷ _ ≫
              G.map (𝟙 b) ◁ G.map g ◁ ((λ_ (G.map h)).inv ≫ ι c ▷ G.map h))) ≫
          G.map (𝟙 a) ◁ (G.map f ◁ (G.map (𝟙 b) ◁ (G.map g ◁ μ (𝟙 c) h ≫
            μ g (𝟙 c ≫ h)) ≫ μ (𝟙 b) (g ≫ 𝟙 c ≫ h)) ≫
              μ f (𝟙 b ≫ g ≫ 𝟙 c ≫ h)) ≫
            μ (𝟙 a) (f ≫ 𝟙 b ≫ g ≫ 𝟙 c ≫ h) := by
  subst hM hK
  simp only [hμ, hι]
  have hl {i j : C} (k : i ⟶ j) : G.map₂ (λ_ k).inv =
      (λ_ (G.map k)).inv ≫ (G.mapId i).inv ▷ G.map k ≫ (G.mapComp (𝟙 i) k).inv := by
    rw [← cancel_epi (G.map₂ (λ_ k).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
      G.map₂_left_unitor]
    simp
  simp only [insertUnits, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator, hl, Pseudofunctor.map₂_whisker_left]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, core_insertUnit_exchange]

section Six

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  {N : Type*} [Bicategory N] {A : ModuleTwoCategory MC M} {P : ModuleTwoCategory MC N}

/-- Two composed transformations, from the pasting. -/
theorem legsComm_sqVPaste_compSquare {F G K : ModuleTwoFunctor A P} (θ : F ⟶ G) (φ : G ⟶ K)
    (c : C) (m : M) {u : P.actObj c (G.obj m) ⟶ P.actObj c (K.obj m)}
    {σ : u ≫ K.χApp c m ≅ G.χApp c m ≫ φ.trans.app (A.actObj c m)}
    {s : u ⟶ P.actHom (𝟙 c) (φ.trans.app m)}
    (h : LegsComm σ (comparisonSquare φ c m) s (𝟙 _)) :
    LegsComm (sqVPaste (comparisonSquare θ c m) σ) (comparisonSquare (θ ≫ φ) c m)
      (P.actHom (𝟙 c) (θ.trans.app m) ◁ s ≫ (P.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom)
      (𝟙 (θ.trans.app (A.actObj c m) ≫ φ.trans.app (A.actObj c m))) := by
  have h₁ := LegsComm.inv (P.mergeRight c (θ.trans.app m) (φ.trans.app m)).symm
    (Iso.refl _) (legsComm_compSquare θ φ c m)
  refine LegsComm.of_eq (((LegsComm.refl (comparisonSquare θ c m)).sqVPaste h).comp h₁) ?_ ?_
  · simp
  · exact (Category.comp_id _).trans (by simp)

/-- Six composed transformations, from the pasting. -/
theorem legsComm_sqVPaste_compSquare₆ {F₀ F₁ F₂ F₃ F₄ F₅ F₆ : ModuleTwoFunctor A P}
    (θ₁ : F₀ ⟶ F₁) (θ₂ : F₁ ⟶ F₂) (θ₃ : F₂ ⟶ F₃) (θ₄ : F₃ ⟶ F₄) (θ₅ : F₄ ⟶ F₅) (θ₆ : F₅ ⟶ F₆)
    (c : C) (m : M) :
    LegsComm
      (sqVPaste (comparisonSquare θ₁ c m) (sqVPaste (comparisonSquare θ₂ c m)
        (sqVPaste (comparisonSquare θ₃ c m) (sqVPaste (comparisonSquare θ₄ c m)
          (sqVPaste (comparisonSquare θ₅ c m) (comparisonSquare θ₆ c m))))))
      (comparisonSquare (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆) c m)
      (_ ◁ (_ ◁ (_ ◁ (_ ◁ (P.mergeRight c (θ₅.trans.app m) (θ₆.trans.app m)).hom ≫
        (P.mergeRight c (θ₄.trans.app m) _).hom) ≫ (P.mergeRight c (θ₃.trans.app m) _).hom) ≫
          (P.mergeRight c (θ₂.trans.app m) _).hom) ≫ (P.mergeRight c (θ₁.trans.app m) _).hom)
      (𝟙 _) := by
  have h := LegsComm.of_eq (legsComm_sqVPaste_compSquare θ₅ θ₆ c m (LegsComm.refl _))
    (t' := (P.mergeRight c (θ₅.trans.app m) (θ₆.trans.app m)).hom)
    ((congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans (Category.id_comp _)) rfl
  have h₄ := legsComm_sqVPaste_compSquare θ₄ (θ₅ ≫ θ₆) c m h
  have h₃ := legsComm_sqVPaste_compSquare θ₃ (θ₄ ≫ θ₅ ≫ θ₆) c m h₄
  have h₂ := legsComm_sqVPaste_compSquare θ₂ (θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆) c m h₃
  exact legsComm_sqVPaste_compSquare θ₁ (θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆) c m h₂

end Six

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (X : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η)) {x y : B}

/-- The first passing with the ends of the associativities changed. -/
theorem conjSquare_assocχIso_firstPassing (c : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    conjSquare
        (pasteNat ((algActFunctor (μ := μ) (η := η) H x).χNat (𝟙 c) (X.χApp y m))
          ((algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.mapSquare
            (passComparison X β y c m).symm))
        (assocχIso X (algActFunctor H y) (algActFunctor H x) c m)
        (assocχIso (algActFunctor H y) X (algActFunctor H x) c m) =
      firstPassing X β c x y m := by
  exact rfl

/-- The image of the comparison of the join with the end of an associativity changed. -/
theorem conjSquare_assocχIso_joinedPassing (c : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    conjSquare
        (pasteNat (X.χNat (𝟙 c) ((algModule MB μ η).assoc.inv.app ((x, y), m)))
          (X.toPseudofunctor.mapSquare (pairComparison (algModule MB μ η) H c x y m).symm))
        (assocχIso (algActFunctor H y) (algActFunctor H x) X c m) (Iso.refl _) =
      joinedPassing X β c x y m H := by
  exact rfl

/-- Passing twice and joining against the six squares. -/
theorem legsComm_passTwiceSquares (c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let αx := algActFunctor (μ := μ) (η := η) H x
    let αy := algActFunctor (μ := μ) (η := η) H y
    LegsComm
      (sqVPaste (firstPassing X β c x y m)
        (sqVPaste (secondPassing X β c x y m) (joinedPassing X β c x y m H)))
      (sqVPaste (comparisonSquare (assocTransformationInv X αy αx : X.comp (αy.comp αx) ⟶ _) c m)
        (sqVPaste (pasteNat (αx.χNat (𝟙 c) (X.χApp y m))
            (αx.toPseudofunctor.mapSquare (passComparison X β y c m).symm))
          (sqVPaste (comparisonSquare
              (assocTransformation αy X αx : (αy.comp X).comp αx ⟶ _) c m)
            (sqVPaste (secondPassing X β c x y m)
              (sqVPaste (comparisonSquare
                  (assocTransformationInv αy αx X : αy.comp (αx.comp X) ⟶ _) c m)
                (pasteNat (X.χNat (𝟙 c) (A.assoc.inv.app ((x, y), m)))
                  (X.toPseudofunctor.mapSquare (pairComparison A H c x y m).symm)))))))
      ((λ_ _).inv ≫ (A.actIdIso c _).inv ▷ _ ≫ _ ◁ _ ◁ ((λ_ _).inv ≫ (A.actIdIso c _).inv ▷ _ ≫
        _ ◁ _ ◁ ((λ_ _).inv ≫ (A.actIdIso c _).inv ▷ _)))
      ((λ_ _).inv ≫ _ ◁ _ ◁ ((λ_ _).inv ≫ _ ◁ _ ◁ (λ_ _).inv)) := by
  intro A αx αy
  exact legsComm_of_eq_squares
    (legsComm_interleave _ (secondPassing X β c x y m) _ (assocχIso X αy αx c m)
      (assocχIso αy X αx c m) (assocχIso αy αx X c m) _ _ _
      (legsComm_assocInvSquare X αy αx c m) (legsComm_assocSquare αy X αx c m)
      (legsComm_assocInvSquare αy αx X c m))
    (congrArg₂ sqVPaste (conjSquare_assocχIso_firstPassing H X c m)
      (congrArg (sqVPaste _) (conjSquare_assocχIso_joinedPassing H X c m))) rfl

/-- Joining the two actions of alpha induction. -/
abbrev algPairing (x y : B) :=
  (algActFunctor (μ := μ) (η := η) H y).comp (algActFunctor H x) ⟶
    algActFunctor H (MB.tensorObj x y)

/-- Passing `y` and `x` and joining. -/
abbrev passTwiceJoin (θy : X.comp (algActFunctor H y) ⟶ (algActFunctor H y).comp X)
    (θx : X.comp (algActFunctor H x) ⟶ (algActFunctor H x).comp X)
    (χ : algPairing (μ := μ) (η := η) H x y) :
    X.comp ((algActFunctor H y).comp (algActFunctor H x)) ⟶
      (algActFunctor H (MB.tensorObj x y)).comp X :=
  (assocTransformationInv X (algActFunctor H y) (algActFunctor H x) :
      X.comp ((algActFunctor H y).comp (algActFunctor H x)) ⟶ _) ≫
    postTransformation θy (algActFunctor H x) ≫
      (assocTransformation (algActFunctor H y) X (algActFunctor H x) :
          ((algActFunctor H y).comp X).comp (algActFunctor H x) ⟶ _) ≫
        preTransformation (algActFunctor H y) θx ≫
          (assocTransformationInv (algActFunctor H y) (algActFunctor H x) X :
              (algActFunctor H y).comp ((algActFunctor H x).comp X) ⟶ _) ≫
            postTransformation χ X

-- The six squares are compared with the cube cell by cell.
set_option maxHeartbeats 400000 in
/-- **The lift cell as a modification.** -/
def liftModIso (θx : X.comp (algActFunctor H x) ⟶ (algActFunctor H x).comp X)
    (θy : X.comp (algActFunctor H y) ⟶ (algActFunctor H y).comp X)
    (θp : X.comp (algActFunctor H (MB.tensorObj x y)) ⟶
      (algActFunctor H (MB.tensorObj x y)).comp X)
    (χ : algPairing (μ := μ) (η := η) H x y)
    (hx : θx.trans = passTrans X x) (hy : θy.trans = passTrans X y)
    (hp : θp.trans = passTrans X (MB.tensorObj x y))
    (hχ : χ.trans = pairTrans (algModule MB μ η) x y)
    (cx : ∀ c m, (θx.comparison c m).hom ≍ (passComparison X β x c m).hom)
    (cy : ∀ c m, (θy.comparison c m).hom ≍ (passComparison X β y c m).hom)
    (cp : ∀ c m, (θp.comparison c m).hom ≍ (passComparison X β (MB.tensorObj x y) c m).hom)
    (cχ : ∀ c m, (χ.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c x y m).hom) :
    preTransformation X χ ≫ θp ≅ passTwiceJoin H X θy θx χ := by
  obtain ⟨tx, κx, nx, ax, ux⟩ := θx
  obtain ⟨ty, κy, ny, ay, uy⟩ := θy
  obtain ⟨tp, κp, np, ap, up⟩ := θp
  obtain ⟨t, κ, nκ, aκ, uκ⟩ := χ
  change tx = passTrans X x at hx
  change ty = passTrans X y at hy
  change tp = passTrans X (MB.tensorObj x y) at hp
  change t = pairTrans (algModule MB μ η) x y at hχ
  subst hx hy hp hχ
  replace cx : ∀ c m, κx c m = passComparison X β x c m := fun c m => Iso.ext (eq_of_heq (cx c m))
  replace cy : ∀ c m, κy c m = passComparison X β y c m := fun c m => Iso.ext (eq_of_heq (cy c m))
  replace cp : ∀ c m, κp c m = passComparison X β (MB.tensorObj x y) c m :=
    fun c m => Iso.ext (eq_of_heq (cp c m))
  replace cχ : ∀ c m, κ c m = pairComparison (algModule MB μ η) H c x y m :=
    fun c m => Iso.ext (eq_of_heq (cχ c m))
  refine ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m => liftComponent X x y m) fun {m m'} g => ?_)
    (isModuleModification_of_legsComm _ fun c m => ?_)
  · simp only [comp_trans, naturality_comp_eq_pasteNat]
    exact squareComm_liftComponent X x y g
  · let A := algModule MB μ η
    let αx := algActFunctor (μ := μ) (η := η) H x
    let αy := algActFunctor (μ := μ) (η := η) H y
    let θy' : X.comp αy ⟶ αy.comp X := ⟨passTrans X y, κy, ny, ay, uy⟩
    let θx' : X.comp αx ⟶ αx.comp X := ⟨passTrans X x, κx, nx, ax, ux⟩
    let χ' : algPairing (μ := μ) (η := η) H x y := ⟨pairTrans A x y, κ, nκ, aκ, uκ⟩
    let θp' : X.comp (algActFunctor (μ := μ) (η := η) H (MB.tensorObj x y)) ⟶
        (algActFunctor (μ := μ) (η := η) H (MB.tensorObj x y)).comp X :=
      ⟨passTrans X (MB.tensorObj x y), κp, np, ap, up⟩
    have hS := legsComm_of_eq_squares
      (legsComm_compSquare (preTransformation X χ') θp' c m) rfl
      (congrArg₂ sqVPaste
        ((preSquare_eq X χ' c m).trans (congrArg₂ pasteNat (congrArg Iso.symm (cχ c _)) rfl))
        (congrArg Iso.symm (cp c m)))
    have e₂ : comparisonSquare (postTransformation θy' αx) c m =
        pasteNat (αx.χNat (𝟙 c) (θy'.trans.app m))
          (αx.toPseudofunctor.mapSquare (passComparison X β y c m).symm) :=
      (postSquare_eq θy' αx c m).trans
        (congrArg (fun t => pasteNat (αx.χNat (𝟙 c) (θy'.trans.app m))
          (αx.toPseudofunctor.mapSquare (Iso.symm t))) (cy c m))
    have e₄ : comparisonSquare (preTransformation αy θx') c m = secondPassing X β c x y m :=
      (preSquare_eq αy θx' c m).trans (congrArg₂ pasteNat (congrArg Iso.symm (cx c _)) rfl)
    have e₆ : comparisonSquare (postTransformation χ' X) c m =
        pasteNat (X.χNat (𝟙 c) (χ'.trans.app m))
          (X.toPseudofunctor.mapSquare (pairComparison A H c x y m).symm) :=
      (postSquare_eq χ' X c m).trans
        (congrArg (fun t => pasteNat (X.χNat (𝟙 c) (χ'.trans.app m))
          (X.toPseudofunctor.mapSquare (Iso.symm t))) (cχ c m))
    have hT := legsComm_sqVPaste_compSquare₆
      (assocTransformationInv X αy αx : X.comp (αy.comp αx) ⟶ _) (postTransformation θy' αx)
      (assocTransformation αy X αx : (αy.comp X).comp αx ⟶ _) (preTransformation αy θx')
      (assocTransformationInv αy αx X : αy.comp (αx.comp X) ⟶ _) (postTransformation χ' X) c m
    rw [e₂, e₄, e₆] at hT
    have h := hS.comp ((legsComm_liftLaw X β c x y m H).comp
      ((legsComm_passTwiceSquares H X c m).comp hT))
    refine LegsComm.of_eq h ?_ ?_
    · refine ((core_mapInsertUnits (actLeft A c) (liftCell X x y m)
        (actLeft_mapComp_hom A c _ _).symm (fun u v => (A.mergeRight c u v).hom)
        (fun u v => (actLeft_mapComp_inv A c u v).symm) (fun o => (A.actIdIso c o).inv) ?_
        (K := (actLiftCell X c x y m).hom ≫ (α_ _ _ _).hom) ?_).trans ?_).symm
      · exact fun o => congrArg Iso.inv (Iso.ext (actLeft_mapId_hom A c o).symm :
          A.actIdIso c o = (actLeft A c).mapId o)
      · exact core_conjSquare_split _ _ (actLeft_actNat A c (liftCell X x y m))
      · rfl
    · exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (Category.assoc _ _ _))

/-- The component of the modification is the lift cell with units inserted. -/
theorem liftModIso_app (θx : X.comp (algActFunctor H x) ⟶ (algActFunctor H x).comp X)
    (θy : X.comp (algActFunctor H y) ⟶ (algActFunctor H y).comp X)
    (θp : X.comp (algActFunctor H (MB.tensorObj x y)) ⟶
      (algActFunctor H (MB.tensorObj x y)).comp X)
    (χ : algPairing (μ := μ) (η := η) H x y)
    (hx : θx.trans = passTrans X x) (hy : θy.trans = passTrans X y)
    (hp : θp.trans = passTrans X (MB.tensorObj x y))
    (hχ : χ.trans = pairTrans (algModule MB μ η) x y)
    (cx : ∀ c m, (θx.comparison c m).hom ≍ (passComparison X β x c m).hom)
    (cy : ∀ c m, (θy.comparison c m).hom ≍ (passComparison X β y c m).hom)
    (cp : ∀ c m, (θp.comparison c m).hom ≍ (passComparison X β (MB.tensorObj x y) c m).hom)
    (cχ : ∀ c m, (χ.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c x y m).hom)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (liftModIso H X θx θy θp χ hx hy hp hχ cx cy cp cχ).hom.1.as.app m ≍
      (liftComponent X x y m).hom := by
  obtain ⟨tx, κx, nx, ax, ux⟩ := θx
  obtain ⟨ty, κy, ny, ay, uy⟩ := θy
  obtain ⟨tp, κp, np, ap, up⟩ := θp
  obtain ⟨t, κ, nκ, aκ, uκ⟩ := χ
  change tx = passTrans X x at hx
  change ty = passTrans X y at hy
  change tp = passTrans X (MB.tensorObj x y) at hp
  change t = pairTrans (algModule MB μ η) x y at hχ
  subst hx hy hp hχ
  rfl

end FarTopology.Fusion

end
