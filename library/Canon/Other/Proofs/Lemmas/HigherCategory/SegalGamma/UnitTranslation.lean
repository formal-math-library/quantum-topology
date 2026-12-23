import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.Endomorphisms.Iterated
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# Translations by the unit in a symmetric monoidal diagram

In an injectively fibrant diagram satisfying the Segal conditions over finite pointed sets, maps
into the level at `⟨0⟩` are homotopic to each other, the first level has a multiplication that is
homotopic to that of pairs, and multiplication by a unit on either side is homotopic to the
identity.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

namespace mapSpace

variable {J : Type} [SmallCategory J] {X Y Z : J ⥤ SSet.{u}}

/-- Along a levelwise weak equivalence every map into an injectively fibrant diagram is restricted
up to homotopy. -/
theorem exists_comp_eq_of_levelwise (hZ : IsInjectivelyFibrant Z) {w : X ⟶ Y}
    (hw : IsLevelwiseWeakEquivalence w) (f : X ⟶ Z) :
    ∃ g : Y ⟶ Z, SSet.π₀.mk (ofHom (w ≫ g)) = SSet.π₀.mk (ofHom f) := by
  have := kanComplex (X := Y) hZ
  have := kanComplex (X := X) hZ
  obtain ⟨c, hc⟩ := (isWeakEquivalence_precomp_of_levelwise hw hZ).bijective_mapπ₀.2
    (SSet.π₀.mk (ofHom f))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := ofHom_surjective φ
  exact ⟨g, by simpa [precomp_ofHom] using hc⟩

end mapSpace

namespace GammaSpace

open MultiSimplicialSpace MultiSimplex

variable {n : ℕ} (A : GammaSpace.{u} n)

/-- The map of `⟨0⟩` into `⟨1⟩` between levels: the unit. -/
abbrev unitMap : A.level 0 ⟶ A.level 1 :=
  A.levelMap (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ SegalGamma.mk 1)

/-- The map of `⟨2⟩` to `⟨1⟩` between levels that keeps both points: the product. -/
abbrev mulMap : A.level 2 ⟶ A.level 1 :=
  A.levelMap (⟨fun _ : Fin 2 ↦ some (0 : Fin 1)⟩ : SegalGamma.mk 2 ⟶ SegalGamma.mk 1)

/-- The map of `⟨1⟩` to `⟨0⟩` between levels. -/
abbrev forgetMap : A.level 1 ⟶ A.level 0 :=
  A.levelMap (⟨fun _ : Fin 1 ↦ none⟩ : SegalGamma.mk 1 ⟶ SegalGamma.mk 0)

/-- Pairs of cells of two diagrams. -/
def prodSpace (X Y : MultiSimplicialSpace.{u} n) : MultiSimplicialSpace.{u} n where
  obj k := X.obj k ⊗ Y.obj k
  map φ := X.map φ ⊗ₘ Y.map φ

variable {A} {W X Y Z : MultiSimplicialSpace.{u} n}

/-- The map into pairs with two given components. -/
def pairMap (a : W ⟶ X) (b : W ⟶ Y) : W ⟶ prodSpace X Y where
  app k := CartesianMonoidalCategory.lift (a.app k) (b.app k)
  naturality i j φ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [prodSpace]

/-- A map followed by a pair is the pair of the composites. -/
theorem comp_pairMap (w : Z ⟶ W) (a : W ⟶ X) (b : W ⟶ Y) :
    w ≫ pairMap a b = pairMap (w ≫ a) (w ≫ b) :=
  NatTrans.ext (funext fun _ ↦ CartesianMonoidalCategory.comp_lift _ _ _)

variable (A) in
/-- The two components of a pair of the second level. -/
abbrev pairComponents : A.level 2 ⟶ prodSpace (A.level 1) (A.level 1) := pairMap
    (A.levelMap (SegalGamma.proj 2 0)) (A.levelMap (SegalGamma.proj 2 1))

/-- The constant map on an object. -/
def constMap (x : (A.level 0).Object) : W ⟶ A.level 0 where
  app k := SSet.const (degenerate x k.unop)
  naturality i j φ := by
    rw [SSet.comp_const, SSet.const_comp]
    exact congrArg SSet.const (map_degenerate_self x φ.unop).symm

variable (hf : IsInjectivelyFibrant A) (hA : A.IsSymmetricMonoidalNFoldSegalSpace)
include hA

/-- In a diagram with contractible level at `⟨0⟩` every level there is weakly a point. -/
theorem isWeakEquivalence_levelZero 
    (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((A.level 0).obj k)) := by
  let t : (∏ᶜ fun _ : Fin 0 ↦ (A.level 1).obj k) ⟶ (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.from _
  have : IsIso t := ⟨⟨Pi.lift fun i ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
    (A.segalMap 0 k ≫ t)]
  exact (hA.segal 0 k).comp (IsWeakEquivalence.of_isIso t)

/-- The components are a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_pairComponents :
    IsLevelwiseWeakEquivalence A.pairComponents := fun k ↦ by
  let e : (∏ᶜ fun _ : Fin 2 ↦ (A.level 1).obj k) ≅ (A.level 1).obj k ⊗ (A.level 1).obj k :=
    { hom := CartesianMonoidalCategory.lift (Pi.π _ 0) (Pi.π _ 1)
      inv := Pi.lift fun i ↦ if i = 0 then CartesianMonoidalCategory.fst _ _
        else CartesianMonoidalCategory.snd _ _
      hom_inv_id := Pi.hom_ext _ _ fun i ↦ by fin_cases i <;> simp
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) }
  have : A.pairComponents.app k = A.segalMap 2 k ≫ e.hom :=
    CartesianMonoidalCategory.hom_ext _ _
      (by simp [pairMap, e, segalMap]) (by simp [pairMap, e, segalMap])
  rw [this]
  exact (hA.segal 2 k).comp (@IsWeakEquivalence.of_isIso _ _ e.hom e.isIso_hom)

include hf

/-- Any two maps into the level at `⟨0⟩` are homotopic. -/
theorem mk_ofHom_eq_levelZero
    (f g : W ⟶ A.level 0) :
    SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom g) := by
  let t : ∀ V : MultiSimplicialSpace.{u} n,
      V ⟶ (Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{u}) := fun V ↦
    { app := fun k ↦ SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  obtain ⟨q, hq⟩ := mapSpace.exists_comp_eq_of_levelwise (hf.gammaLevel (SegalGamma.mk 0))
    (w := t (A.level 0)) (fun k ↦ isWeakEquivalence_levelZero hA k) (𝟙 _)
  have key : ∀ h : W ⟶ A.level 0,
      SSet.π₀.mk (mapSpace.ofHom h) = SSet.π₀.mk (mapSpace.ofHom (t W ≫ q)) := fun h ↦ by
    have e := mapSpace.π₀_mk_ofHom_comp_left h hq
    refine ((congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v)) (Category.comp_id h)).symm.trans
      e.symm).trans (congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v)) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q)
      (NatTrans.ext (funext fun k ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  exact (key f).trans (key g).symm

variable (A) in
/-- A multiplication on the first level that is homotopic to that of pairs. -/
theorem exists_mul : ∃ m : prodSpace (A.level 1) (A.level 1) ⟶ A.level 1,
    SSet.π₀.mk (mapSpace.ofHom (A.pairComponents ≫ m)) = SSet.π₀.mk (mapSpace.ofHom A.mulMap) := by
  obtain ⟨g, hg⟩ := mapSpace.exists_comp_eq_of_levelwise (hf.gammaLevel (SegalGamma.mk 2))
    (isLevelwiseWeakEquivalence_pairComponents hA) (𝟙 _)
  refine ⟨g ≫ A.mulMap, ?_⟩
  have := mapSpace.π₀_mk_ofHom_comp_right hg A.mulMap
  exact ((congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v)) (Category.assoc _ _ _)).symm.trans
    this).trans (congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v)) (Category.id_comp A.mulMap))

variable (u : (A.level 0).Object) {m : prodSpace (A.level 1) (A.level 1) ⟶ A.level 1}
  (hm : SSet.π₀.mk (mapSpace.ofHom (A.pairComponents ≫ m)) = SSet.π₀.mk (mapSpace.ofHom A.mulMap))

omit hf hA in
/-- Levels compose. -/
theorem levelMap_comp {a b c : ℕ} (f : SegalGamma.mk a ⟶ SegalGamma.mk b)
    (g : SegalGamma.mk b ⟶ SegalGamma.mk c) :
    A.levelMap f ≫ A.levelMap g = A.levelMap (f ≫ g) :=
  (A.levels.map_comp f g).symm

/-- Two maps into a pair that differ in the level at `⟨0⟩` have homotopic composites. -/
theorem mk_pairMap_eq (K : prodSpace (A.level 1) (A.level 0) ⟶ A.level 1)
    (f g : A.level 1 ⟶ A.level 0) :
    SSet.π₀.mk (mapSpace.ofHom (pairMap (𝟙 _) f ≫ K)) =
      SSet.π₀.mk (mapSpace.ofHom (pairMap (𝟙 _) g ≫ K)) := by
  let π : prodSpace (A.level 1) (A.level 0) ⟶ A.level 1 :=
    { app := fun k ↦ CartesianMonoidalCategory.fst _ _
      naturality := fun i j φ ↦ by simp [prodSpace] }
  obtain ⟨K', hK⟩ := mapSpace.exists_comp_eq_of_levelwise (hf.gammaLevel (SegalGamma.mk 1))
    (w := π) (fun k ↦ by
      have e : π.app k = (A.level 1).obj k ◁ SSet.stdSimplex.isTerminalObj₀.from _ ≫
          CartesianMonoidalCategory.fst _ (Δ[0] : SSet.{u}) :=
        (CartesianMonoidalCategory.whiskerLeft_fst _ _).symm
      have : IsIso (CartesianMonoidalCategory.fst ((A.level 1).obj k) (Δ[0] : SSet.{u})) :=
        ⟨⟨CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
          CartesianMonoidalCategory.hom_ext _ _ (by simp)
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩⟩
      rw [e]
      exact ((isWeakEquivalence_levelZero hA k).whiskerLeft _).comp (IsWeakEquivalence.of_isIso _))
    K
  have key : ∀ h : A.level 1 ⟶ A.level 0,
      SSet.π₀.mk (mapSpace.ofHom (pairMap (𝟙 _) h ≫ K)) = SSet.π₀.mk (mapSpace.ofHom K') := by
    intro h
    refine (mapSpace.π₀_mk_ofHom_comp_left (pairMap (𝟙 _) h) hK).symm.trans
      (congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v)) ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ K') ?_) (Category.id_comp K'))
    ext k : 2
    exact CartesianMonoidalCategory.lift_fst _ _
  exact (key f).trans (key g).symm

include hm

/-- Multiplication by a unit on either side is homotopic to the identity. -/
theorem mk_mul_unit (i : Fin 2) :
    SSet.π₀.mk (mapSpace.ofHom ((if i = 0 then pairMap (𝟙 _) (constMap u ≫ A.unitMap)
      else pairMap (constMap u ≫ A.unitMap) (𝟙 _)) ≫ m)) =
      SSet.π₀.mk (mapSpace.ofHom (𝟙 (A.level 1))) := by
  let w : prodSpace (A.level 1) (A.level 0) ⟶ prodSpace (A.level 1) (A.level 1) :=
    { app := fun k ↦ if i = 0 then (A.level 1).obj k ◁ A.unitMap.app k
        else CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.snd _ _ ≫ A.unitMap.app k) (CartesianMonoidalCategory.fst _ _)
      naturality := fun _ _ φ ↦ by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> fin_cases i <;> simp [prodSpace] }
  let p : (A.level 1 ⟶ A.level 0) → (A.level 1 ⟶ prodSpace (A.level 1) (A.level 1)) := fun h ↦
    if i = 0 then pairMap (𝟙 _) (h ≫ A.unitMap) else pairMap (h ≫ A.unitMap) (𝟙 _)
  have hK : ∀ h : A.level 1 ⟶ A.level 0, pairMap (𝟙 _) h ≫ w ≫ m = p h ≫ m := fun h ↦ by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) ?_)
    fin_cases i <;>
      exact NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦
        ConcreteCategory.hom_ext _ _ fun x ↦ rfl)
  have e := mk_pairMap_eq hf hA (w ≫ m) (constMap u) A.forgetMap
  rw [hK, hK] at e
  let ins : A.level 1 ⟶ A.level 2 :=
    A.levelMap (⟨fun _ : Fin 1 ↦ some i⟩ : SegalGamma.mk 1 ⟶ SegalGamma.mk 2)
  have hid : ∀ g : SegalGamma.mk 1 ⟶ SegalGamma.mk 1, g.toFun 0 = some 0 →
      A.levelMap g = 𝟙 _ := fun g hg ↦ (congrArg A.levelMap (SegalGamma.Hom.ext (funext
        fun l ↦ (congrArg g.toFun (Subsingleton.elim l (0 : Fin 1))).trans
          (hg.trans (congrArg some (Subsingleton.elim (0 : Fin 1) l)))))).trans (A.levels.map_id _)
  have hins : ins ≫ A.pairComponents = p A.forgetMap := by
    rw [comp_pairMap]
    fin_cases i
    · refine congrArg₂ pairMap ((levelMap_comp _ _).trans (hid _ rfl))
        ((levelMap_comp _ _).trans (Eq.trans (congrArg A.levelMap ?_) (levelMap_comp _ _).symm))
      exact SegalGamma.Hom.ext (funext fun _ ↦ rfl)
    · refine congrArg₂ pairMap ((levelMap_comp _ _).trans
        (Eq.trans (congrArg A.levelMap ?_) (levelMap_comp _ _).symm))
        ((levelMap_comp _ _).trans (hid _ rfl))
      exact SegalGamma.Hom.ext (funext fun _ ↦ rfl)
  have e' := mapSpace.π₀_mk_ofHom_comp_left ins hm
  rw [← Category.assoc, hins] at e'
  exact e.trans (e'.trans (congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v))
    ((levelMap_comp _ _).trans (hid _ rfl))))

end GammaSpace

end Canon
