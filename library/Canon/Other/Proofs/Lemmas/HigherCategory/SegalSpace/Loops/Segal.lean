import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Peel
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# Loops at the unit of a symmetric monoidal Segal space

The loops in `k` directions at an object of an injectively fibrant `(k + 1)`-uple Segal space form
a Segal space, and a levelwise weak equivalence of such spaces induces one on loops: both pass
from a space to its endomorphisms of an object. As loops commute with products, the loops at the
unit of a symmetric monoidal Segal space are again symmetric monoidal.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplicialSpace

/-- With no direction to loop, the index of a line among the loops is one of a line. -/
def lineIndexIso (j : MultiSimplex 1) :
    directionFunctor (0 : Fin (0 + 1)) ((MultiSimplex.innerIncl fun _ : Fin 0 ↦ ⦋1⦌).obj j) ≅
      directionFunctor (0 : Fin 1) j ⋙ MultiSimplex.innerIncl fun _ : Fin 0 ↦ ⦋1⦌ :=
  NatIso.ofComponents (fun a ↦ Pi.isoMk fun l ↦ eqToIso (by
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl)) fun {a b} f ↦ funext fun l ↦ by
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (Category.comp_id f).trans (Category.id_comp f).symm

/-- The loops in `k` directions of an injectively fibrant `(k + 1)`-uple Segal space form a Segal
space. -/
theorem isNUpleSegalSpace_loops : ∀ {k : ℕ} {X : MultiSimplicialSpace.{u} (k + 1)}
    (_ : IsInjectivelyFibrant X) (_ : X.IsNUpleSegalSpace) (c : X.Object),
    (loops (k := k) (n := 1) X c).IsNUpleSegalSpace := by
  intro k
  induction k with
  | zero =>
    intro X hX h c
    let e := loopsZeroIso X c
    refine IsNUpleSegalSpace.of_levelwise (F := e.inv) ⟨fun j ↦ h.isKan _, fun i j ↦ ?_⟩
      (fun j ↦ @IsWeakEquivalence.of_isIso _ _ _ (e.app j).isIso_inv)
      fun j ↦ @kanComplex_of_iso _ _ (e.app j).symm (h.isKan _)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    let φ := Functor.whiskerRight (NatTrans.op (lineIndexIso j).inv) X
    exact (h.isSegal (0 : Fin (0 + 1)) _).of_levelwise (F := φ)
      (Y := (X.innerPart fun _ : Fin 0 ↦ ⦋1⦌).direction 0 j)
      (fun a ↦ @IsWeakEquivalence.of_isIso _ _ _
        (X.mapIso ((lineIndexIso j).app a.unop).op.symm).isIso_hom) fun a ↦ h.isKan _
  | succ k ih =>
    intro X hX h c
    have hH : IsInjectivelyFibrant (Hom c c) := isInjectivelyFibrant_hom c c hX
    have := ih hH ⟨fun j ↦ IsInjectivelyFibrant.kanComplex_obj hH j,
      fun i j ↦ isSegalSpace_direction_hom hX (h.isSegal _ _) (h.isSegal _ _) c c⟩ (identity c)
    have hi := isIso_loopsOfHom X c
    exact this.of_levelwise (F := loopsOfHom X c) (fun j ↦ IsWeakEquivalence.of_isIso _)
      fun j ↦ @kanComplex_of_iso _ _ ((asIso (loopsOfHom X c)).app j) (this.isKan j)

/-- A levelwise weak equivalence of injectively fibrant spaces induces one on loops. -/
theorem isLevelwiseWeakEquivalence_loopsMapTo : ∀ {k : ℕ} {X Y : MultiSimplicialSpace.{u} (k + 1)}
    {F : X ⟶ Y} (_ : IsInjectivelyFibrant X) (_ : IsInjectivelyFibrant Y)
    (_ : IsLevelwiseWeakEquivalence F) {c : X.Object} {c' : Y.Object} (h : Object.map F c = c'),
    IsLevelwiseWeakEquivalence (loopsMapTo (k := k) (n := 1) F h) := by
  intro k
  induction k with
  | zero =>
    intro X Y F _ _ hF c c' h j
    refine (IsWeakEquivalence.comp_iff_left (@IsWeakEquivalence.of_isIso _ _ _
      ((loopsZeroIso Y c').app j).isIso_hom)).1 ?_
    exact (@IsWeakEquivalence.of_isIso _ _ _ ((loopsZeroIso X c).app j).isIso_hom).comp
      (g := F.app _) (hF _)
  | succ k ih =>
    intro X Y F hX hY hF c c' h j
    subst h
    have hh : IsLevelwiseWeakEquivalence (mapHom F c c) :=
      isLevelwiseWeakEquivalence_mapHom hF (IsInjectivelyFibrant.kanComplex_obj hX)
        (IsInjectivelyFibrant.kanComplex_obj hY) (fun i ↦ fibration_source_target hX i.unop)
        (fun i ↦ fibration_source_target hY i.unop) c c
    have hi := isIso_loopsOfHom X c
    have hi' := isIso_loopsOfHom Y (Object.map F c)
    have hnat := NatTrans.congr_app (loopsOfHom_naturality (c := c) F) j
    simp only [NatTrans.comp_app] at hnat
    refine (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso ((loopsOfHom X c).app j))).1 ?_
    rw [hnat]
    exact (ih (isInjectivelyFibrant_hom c c hX) (isInjectivelyFibrant_hom _ _ hY) hh
      (Subtype.ext (map_degenerate F c _) :
        Object.map (mapHom F c c) (identity c) = identity (Object.map F c)) j).comp
      (IsWeakEquivalence.of_isIso _)

/-- Changing the name of the base object is an isomorphism of loops. -/
theorem isIso_loopsMapTo_id {k n : ℕ} {X : MultiSimplicialSpace.{u} (k + n)} {c c' : X.Object}
    (h : Object.map (𝟙 X) c = c') : IsIso (loopsMapTo (𝟙 X) h) := by
  subst h
  refine (loopsMapTo_id (X := X) (k := k) (n := n) (c := c) rfl).symm ▸ ?_
  exact ⟨⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩⟩

end MultiSimplicialSpace

namespace GammaSpace

open MultiSimplicialSpace

variable {n : ℕ}

/-- A levelwise weak equivalence of diagrams with Kan levels carries weak equivalences among
Segal maps to weak equivalences. -/
theorem isWeakEquivalence_segalMap_of_levelwise {A B : GammaSpace.{u} n} {F : A ⟶ B}
    (hF : IsLevelwiseWeakEquivalence F) (hA : ∀ p, SSet.KanComplex (A.obj p))
    (hB : ∀ p, SSet.KanComplex (B.obj p)) (m : ℕ) (k : (MultiSimplex n)ᵒᵖ)
    (h : IsWeakEquivalence (A.segalMap m k)) : IsWeakEquivalence (B.segalMap m k) := by
  have := hA (SegalGamma.mk 1, k)
  have := hB (SegalGamma.mk 1, k)
  have e : F.app (SegalGamma.mk m, k) ≫ B.segalMap m k =
      A.segalMap m k ≫ Limits.Pi.map fun _ : Fin m ↦ F.app (SegalGamma.mk 1, k) :=
    Pi.hom_ext _ _ fun β ↦ by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (congrArg (fun x ↦ F.app (SegalGamma.mk m, k) ≫ x) (Pi.lift_π
        (fun β ↦ (B.levelMap (SegalGamma.proj m β)).app k) β)).trans ?_
      refine Eq.trans ?_ (congrArg (fun x ↦ A.segalMap m k ≫ x)
        (Limits.Pi.map_π (fun _ : Fin m ↦ F.app (SegalGamma.mk 1, k)) β)).symm
      refine Eq.trans ?_ ((congrArg (fun x ↦ x ≫ F.app (SegalGamma.mk 1, k)) (Pi.lift_π
        (fun β ↦ (A.levelMap (SegalGamma.proj m β)).app k) β)).symm.trans (Category.assoc _ _ _))
      exact (F.naturality _).symm
  refine (IsWeakEquivalence.comp_iff_right (hF (SegalGamma.mk m, k))).1 ?_
  rw [e]
  exact h.comp (isWeakEquivalence_piMap _ fun _ ↦ hF _)

/-- A diagram with Kan levels receiving a levelwise weak equivalence from a symmetric monoidal
`n`-fold Segal space is one. -/
theorem IsSymmetricMonoidalNFoldSegalSpace.of_levelwise {A B : GammaSpace.{u} n} {F : A ⟶ B}
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) (hF : IsLevelwiseWeakEquivalence F)
    (hB : ∀ p, SSet.KanComplex (B.obj p)) : B.IsSymmetricMonoidalNFoldSegalSpace where
  isNFold m := (hA.isNFold m).of_levelwise (F := (Functor.curry.map F).app (SegalGamma.mk m))
    (fun k ↦ hF (SegalGamma.mk m, k)) fun _ ↦ hB _
  segal m k := isWeakEquivalence_segalMap_of_levelwise hF
    (fun p ↦ (hA.isNFold p.1.card).isKan p.2) hB m k (hA.segal m k)

variable {k : ℕ}

/-- The strict loops at the unit of an injectively fibrant symmetric monoidal Segal space form a
symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_strictLoops {Y : GammaSpace.{u} (k + 1)} (hf : IsInjectivelyFibrant Y)
    (hY : Y.IsSymmetricMonoidalNFoldSegalSpace)
    (e : (Y.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    (strictLoops (k := k) (n := 1) Y e).IsSymmetricMonoidalNFoldSegalSpace where
  isNFold m := by
    let L := loops (k := k) (n := 1) (Y.levels.obj (SegalGamma.mk m))
      (Y.levelUnit (k := k) (n := 1) e (SegalGamma.mk m))
    have hL : L.IsNUpleSegalSpace := isNUpleSegalSpace_loops (hf.gammaLevel _)
      (hY.isNFold m).toIsNUpleSegalSpace _
    let φ : L ⟶ (strictLoops (k := k) (n := 1) Y e).level m :=
      { app := fun _ ↦ 𝟙 _
        naturality := fun a b g ↦ by
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
          exact congrArg (((Y.levels.obj (SegalGamma.mk m)).map
            ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g.unop).op).app l)
              (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (Y.levels.map_id (SegalGamma.mk m)) _) l) σ.1).symm }
    have hL' : ((strictLoops (k := k) (n := 1) Y e).level m).IsNUpleSegalSpace :=
      hL.of_levelwise (F := φ) (fun j ↦ IsWeakEquivalence.id _) fun j ↦ hL.isKan j
    refine ⟨hL', fun i j hj ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have : IsIso (toZeroAbove (0 : Fin 1) j) := (isIso_pi_iff _).2 fun l ↦ by
      rw [toZeroAbove, dif_neg (by rw [Subsingleton.elim l 0]; exact lt_irrefl _)]
      exact Iso.isIso_hom (eqToIso (if_neg (by rw [Subsingleton.elim l 0]; exact lt_irrefl _)).symm)
    exact IsWeakEquivalence.of_isIso _
  segal m j := by
    let u := fun γ : SegalGamma ↦ Y.levelUnit (k := k) (n := 1) e γ
    let Y₁ := Y.levels.obj (SegalGamma.mk 1)
    let P := ∏ᶜ fun _ : Fin m ↦ Y₁
    let G : Y.levels.obj (SegalGamma.mk m) ⟶ P :=
      Pi.lift fun β ↦ Y.levels.map (SegalGamma.proj m β)
    let d := Object.map G (u (SegalGamma.mk m))
    have hd : ∀ β : Fin m, Object.map (Pi.π (fun _ : Fin m ↦ Y₁) β) d = u (SegalGamma.mk 1) :=
      fun β ↦ (congrArg (fun H ↦ Object.map H (u (SegalGamma.mk m))) (Pi.lift_π _ β)).trans
        (levelUnit_map e (SegalGamma.proj m β))
    have hP : IsInjectivelyFibrant P := isInjectivelyFibrant_pi fun _ ↦ hf.gammaLevel _
    have hG : IsLevelwiseWeakEquivalence G := fun i ↦ by
      refine (IsWeakEquivalence.comp_iff_left
        (IsWeakEquivalence.of_isIso (piObjIso (fun _ : Fin m ↦ Y₁) i).hom)).1 ?_
      have he : G.app i ≫ (piObjIso (fun _ : Fin m ↦ Y₁) i).hom = Y.segalMap m i :=
        Pi.hom_ext _ _ fun β ↦ (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (piObjIso_hom_comp_π _ i β)).trans
            ((NatTrans.congr_app (Pi.lift_π _ β) i).trans
              (Pi.lift_π (fun β ↦ (Y.levelMap (SegalGamma.proj m β)).app i) β).symm))
      exact he ▸ hY.segal m i
    have h₁ : IsWeakEquivalence ((loopsMapTo (k := k) (n := 1) G
        (rfl : Object.map G (u (SegalGamma.mk m)) = d)).app j) :=
      isLevelwiseWeakEquivalence_loopsMapTo (hf.gammaLevel _) hP hG _ j
    have := isIso_loopsPiComparison (k := k) (n := 1) (fun _ : Fin m ↦ Y₁) d
    let κ := fun β : Fin m ↦ (loopsMapTo (k := k) (n := 1) (𝟙 Y₁) (hd β :
      Object.map (𝟙 Y₁) (Object.map (Pi.π (fun _ : Fin m ↦ Y₁) β) d) = _)).app j
    have : ∀ β, IsIso (κ β) := fun β ↦
      have := isIso_loopsMapTo_id (k := k) (n := 1) (hd β :
        Object.map (𝟙 Y₁) (Object.map (Pi.π (fun _ : Fin m ↦ Y₁) β) d) = _)
      inferInstanceAs (IsIso (NatTrans.app _ _))
    have h₂ := (((h₁.comp (IsWeakEquivalence.of_isIso
      ((loopsPiComparison (k := k) (n := 1) (fun _ : Fin m ↦ Y₁) d).app j))).comp
        (IsWeakEquivalence.of_isIso (piObjIso _ j).hom)).comp
          (isWeakEquivalence_piMap κ fun β ↦ IsWeakEquivalence.of_isIso _))
    refine Eq.mp (congrArg IsWeakEquivalence (Pi.hom_ext _ _ fun β ↦ ?_)) h₂
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Limits.Pi.map_π κ β))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ κ β) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (piObjIso_hom_comp_π _ j β)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (NatTrans.congr_app (Pi.lift_π _ β) j))))))).trans ?_
    refine Eq.trans ?_ (Pi.lift_π
      (fun β ↦ ((strictLoops (k := k) (n := 1) Y e).levelMap (SegalGamma.proj m β)).app j) β).symm
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
    let a := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).op.obj j
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (Pi.lift_π (fun β ↦ Y.levels.map (SegalGamma.proj m β)) β) a) l) σ.1).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg Y₁.map ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).op.map_id j)).trans
        (Y₁.map_id a)) l) _).symm

/-- The loops at the unit of a symmetric monoidal Segal space form a symmetric monoidal Segal
space. -/
theorem isSymmetricMonoidal_symmetricMonoidalLoops {A : GammaSpace.{u} (k + 1)}
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace)
    (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    (symmetricMonoidalLoops (k := k) (n := 1) A e).IsSymmetricMonoidalNFoldSegalSpace :=
  have hK : ∀ p, SSet.KanComplex (A.obj p) := fun p ↦ (hA.isNFold p.1.card).isKan p.2
  have hf := InjectiveReplacement.isInjectivelyFibrant hK
  isSymmetricMonoidal_strictLoops hf
    (hA.of_levelwise (InjectiveReplacement.isLevelwiseWeakEquivalence_unit A)
      (IsInjectivelyFibrant.kanComplex_obj hf)) _

end GammaSpace

end Canon
