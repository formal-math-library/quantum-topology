import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.LiftedChain
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Finality of the bar index

For `g : k' → k` and `φ' : ([1], …, [1]) → k'`, composition with `g` carries the bar index of `φ'`
to the category of maps into `k` under `φ' ≫ g` from a class `P`. The comma categories of this
functor are products over the directions of categories of lifted chains, so it is final when
each of those contracts: for injective `g` with the maps skipping none of its values and for
elementary degeneracies.
-/

open CategoryTheory Opposite Simplicial Limits

namespace Canon.MultiSimplex

variable {n : ℕ} {k' k : MultiSimplex n}

/-- Composition with `g` from the bar index of `φ'` to the maps from a class `P` under
`φ' ≫ g`. -/
def barPush (g : k' ⟶ k) (φ' : one n ⟶ k') (P : ObjectProperty (Over k))
    (hP : ∀ β : BarIndex φ', P (Over.mk (β.obj.obj.hom ≫ g))) :
    (BarIndex φ')ᵒᵖ ⥤ CostructuredArrow P.ι.op (op (Over.mk (φ' ≫ g))) where
  obj β := CostructuredArrow.mk (Y := op (⟨Over.mk (β.unop.obj.obj.hom ≫ g),
      hP β.unop⟩ : P.FullSubcategory))
    ((Over.homMk (endsMap β.unop.obj.obj.left)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) β.unop.property.2)) :
        Over.mk (φ' ≫ g) ⟶ Over.mk (β.unop.obj.obj.hom ≫ g))).op
  map {β β'} f :=
    let q : (⟨Over.mk (β'.unop.obj.obj.hom ≫ g), hP β'.unop⟩ : P.FullSubcategory) ⟶
        ⟨Over.mk (β.unop.obj.obj.hom ≫ g), hP β.unop⟩ :=
      ObjectProperty.homMk (Over.homMk f.unop.hom.1.left
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (Over.w f.unop.hom.1))))
    CostructuredArrow.homMk q.op
      (Quiver.Hom.unop_inj (Over.OverMorphism.ext
        (endsMap_comp (g := f.unop.hom.1.left) f.unop.hom.2)))

variable {g : k' ⟶ k} {φ' : one n ⟶ k'} {P : ObjectProperty (Over k)}
  {hP : ∀ β : BarIndex φ', P (Over.mk (β.obj.obj.hom ≫ g))}
  (l : CostructuredArrow P.ι.op (op (Over.mk (φ' ≫ g))))

/-- The lifted chains in the `i`-th direction of the comma category at `l`. -/
abbrev CommaChain (i : Fin n) : Type :=
  LiftedChain (g i).toOrderHom (l.left.unop.obj.hom i).toOrderHom
    ((φ' i).toOrderHom 0) ((φ' i).toOrderHom 1)
    ((l.hom.unop.left i).toOrderHom 0) ((l.hom.unop.left i).toOrderHom 1)

/-- An object of the comma category, direction by direction. -/
def toCommaChain (X : StructuredArrow l (barPush g φ' P hP)) (i : Fin n) :
    CommaChain (g := g) (φ' := φ') l i where
  len := (X.right.unop.obj.obj.left i).len
  fst := (X.right.unop.obj.obj.hom i).toOrderHom
  snd := (X.hom.left.unop.hom.left i).toOrderHom
  step := X.right.unop.property.1 i
  fst_zero := congrArg (fun f : one n ⟶ k' ↦ (f i).toOrderHom 0) X.right.unop.property.2
  fst_last := congrArg (fun f : one n ⟶ k' ↦ (f i).toOrderHom 1) X.right.unop.property.2
  snd_zero := congrArg (fun f : Over.mk (φ' ≫ g) ⟶ l.left.unop.obj ↦ (f.left i).toOrderHom 0)
    (congrArg Quiver.Hom.unop (CostructuredArrow.w X.hom))
  snd_last := congrArg (fun f : Over.mk (φ' ≫ g) ⟶ l.left.unop.obj ↦ (f.left i).toOrderHom 1)
    (congrArg Quiver.Hom.unop (CostructuredArrow.w X.hom))
  comm t := (congrArg (fun f : X.right.unop.obj.obj.left ⟶ k ↦ (f i).toOrderHom t)
    (Over.w X.hom.left.unop.hom)).symm

/-- The comma category at `l` as the opposite of the product of the categories of lifted
chains. -/
def toCommaChains :
    StructuredArrow l (barPush g φ' P hP) ⥤ (∀ i, CommaChain (g := g) (φ' := φ') l i)ᵒᵖ where
  obj X := op fun i ↦ toCommaChain l X i
  map {X Y} f := Quiver.Hom.op fun i ↦
    { toOrderHom := (f.right.unop.hom.1.left i).toOrderHom
      map_zero := (f.right.unop.hom.2 i).1
      map_last := (f.right.unop.hom.2 i).2
      fst_comp := fun t ↦ congrArg (fun h : Y.right.unop.obj.obj.left ⟶ k' ↦ (h i).toOrderHom t)
        (Over.w f.right.unop.hom.1)
      snd_comp := fun t ↦ congrArg
        (fun h : Y.right.unop.obj.obj.left ⟶ l.left.unop.obj.left ↦ (h i).toOrderHom t)
        (congrArg (fun h : l ⟶ (barPush g φ' P hP).obj Y.right ↦ h.left.unop.hom.left)
          (StructuredArrow.w f)) }

instance : (toCommaChains (hP := hP) l).Faithful where
  map_injective {X Y} f f' h := by
    refine StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (InducedWideCategory.Hom.ext (Over.OverMorphism.ext (funext fun i ↦ ?_)))))
    exact SimplexCategory.Hom.ext _ _
      (congrArg LiftedChain.Hom.toOrderHom (congrFun (congrArg Quiver.Hom.unop h) i))

instance : (toCommaChains (hP := hP) l).Full where
  map_surjective {X Y} s := by
    let u : Y.right.unop.obj.obj.left ⟶ X.right.unop.obj.obj.left :=
      fun i ↦ SimplexCategory.Hom.mk (s.unop i).toOrderHom
    have hu : u ≫ X.right.unop.obj.obj.hom = Y.right.unop.obj.obj.hom := funext fun i ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (s.unop i).fst_comp))
    let v : Y.right.unop ⟶ X.right.unop :=
      ObjectProperty.homMk ⟨Over.homMk u hu, fun i ↦ ⟨(s.unop i).map_zero, (s.unop i).map_last⟩⟩
    refine ⟨StructuredArrow.homMk v.op ?_, rfl⟩
    refine CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _ ?_))))
    exact OrderHom.ext _ _ (funext (s.unop i).snd_comp)

instance : (toCommaChains (hP := hP) l).EssSurj where
  mem_essImage c := by
    let L : MultiSimplex n := fun i ↦ ⦋(c.unop i).len⦌
    let x : L ⟶ k' := fun i ↦ SimplexCategory.Hom.mk (c.unop i).fst
    let y : L ⟶ l.left.unop.obj.left := fun i ↦ SimplexCategory.Hom.mk (c.unop i).snd
    have hx : endsMap L ≫ x = φ' := funext fun i ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ match t with
        | 0 => (c.unop i).fst_zero
        | 1 => (c.unop i).fst_last))
    let β : BarIndex φ' := ⟨⟨Over.mk x⟩, fun i ↦ (c.unop i).step, hx⟩
    have hy : y ≫ l.left.unop.obj.hom = x ≫ g := funext fun i ↦
      SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun t ↦ ((c.unop i).comm t).symm))
    let q : (⟨Over.mk (x ≫ g), hP β⟩ : P.FullSubcategory) ⟶ l.left.unop :=
      ObjectProperty.homMk (Over.homMk y hy)
    let X : StructuredArrow l (barPush g φ' P hP) := StructuredArrow.mk (Y := op β)
      (CostructuredArrow.homMk q.op
        (Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i ↦
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ match t with
            | 0 => (c.unop i).snd_zero
            | 1 => (c.unop i).snd_last))))))
    exact ⟨X, ⟨Iso.refl _⟩⟩

instance : (toCommaChains (hP := hP) l).IsEquivalence where

/-- Where all categories of lifted chains contract, composition with `g` is final at `l`. -/
theorem isWeakEquivalence_nerve_structuredArrow_barPush
    (H : ∀ i, ∃ (G : CommaChain (g := g) (φ' := φ') l i ⥤ CommaChain (g := g) (φ' := φ') l i)
      (c : CommaChain (g := g) (φ' := φ') l i),
      Nonempty (𝟭 _ ⟶ G) ∧ Nonempty ((Functor.const _).obj c ⟶ G)) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (barPush g φ' P hP)))) := by
  choose G c hη hε using H
  let η : 𝟭 (∀ i, CommaChain (g := g) (φ' := φ') l i) ⟶ Functor.pi G :=
    { app := fun X i ↦ (hη i).some.app (X i)
      naturality := fun X Y f ↦ funext fun i ↦ (hη i).some.naturality (f i) }
  let ε : (Functor.const (∀ i, CommaChain (g := g) (φ' := φ') l i)).obj c ⟶ Functor.pi G :=
    { app := fun X i ↦ (hε i).some.app (X i)
      naturality := fun X Y f ↦ funext fun i ↦ (hε i).some.naturality (f i) }
  refine isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (toCommaChains l)
    (isWeakEquivalence_terminalFrom_nerve_of_natTrans (Functor.pi G).op (op c) ?_ ?_)
  · exact { app := fun X ↦ (η.app X.unop).op
            naturality := fun X Y f ↦ Quiver.Hom.unop_inj (η.naturality f.unop).symm }
  · exact { app := fun X ↦ (ε.app X.unop).op
            naturality := fun X Y f ↦ Quiver.Hom.unop_inj (ε.naturality f.unop).symm }

/-- The end points of `φ'` in order. -/
theorem apply_zero_le_apply_one (f : one n ⟶ k') (i : Fin n) :
    (f i).toOrderHom 0 ≤ (f i).toOrderHom 1 :=
  (f i).toOrderHom.monotone (Fin.zero_le _)

/-- Lifted chains contract where `g` is injective and the maps in `P` skip none of its values. -/
theorem exists_contraction_of_injOn (i : Fin n)
    (hg : Set.InjOn (g i).toOrderHom
      (Set.Icc ((φ' i).toOrderHom 0) ((φ' i).toOrderHom 1)))
    (hl : ∀ (t : Fin (l.left.unop.obj.left i).len),
      ∀ x ∈ Set.Icc ((φ' i).toOrderHom 0) ((φ' i).toOrderHom 1),
        ¬ ((l.left.unop.obj.hom i).toOrderHom t.castSucc < (g i).toOrderHom x ∧
          (g i).toOrderHom x < (l.left.unop.obj.hom i).toOrderHom t.succ)) :
    ∃ (G : CommaChain (g := g) (φ' := φ') l i ⥤ CommaChain (g := g) (φ' := φ') l i)
      (c : CommaChain (g := g) (φ' := φ') l i),
      Nonempty (𝟭 _ ⟶ G) ∧ Nonempty ((Functor.const _).obj c ⟶ G) := by
  have w := fun t ↦ congrArg (fun f : one n ⟶ k ↦ (f i).toOrderHom t) (Over.w l.hom.unop)
  obtain ⟨c, ⟨hc⟩⟩ := LiftedChain.exists_terminal hg (apply_zero_le_apply_one φ' i)
    ((l.hom.unop.left i).toOrderHom.monotone (Fin.zero_le _)) (w 0).symm (w 1).symm hl
  exact ⟨(Functor.const _).obj c, c,
    ⟨{ app := fun X ↦ hc.from X, naturality := fun _ _ _ ↦ hc.hom_ext _ _ }⟩, ⟨𝟙 _⟩⟩

/-- A cellular map skips nothing. -/
theorem not_skip_of_isCellular {m : MultiSimplex n} {ξ : m ⟶ k} (hξ : IsCellular ξ) (i : Fin n)
    (t : Fin (m i).len) (v : Fin ((k i).len + 1)) :
    ¬ ((ξ i).toOrderHom t.castSucc < v ∧ v < (ξ i).toOrderHom t.succ) := fun ⟨h, h'⟩ ↦ by
  have := hξ i t
  rw [Fin.lt_def] at h h'
  omega

/-- The maps into `k` skipping no value of `g`. -/
def noSkipOver (g : k' ⟶ k) : ObjectProperty (Over k) :=
  fun ξ ↦ ∀ i (t : Fin (ξ.left i).len) x, ¬ ((ξ.hom i).toOrderHom t.castSucc < (g i).toOrderHom x ∧
    (g i).toOrderHom x < (ξ.hom i).toOrderHom t.succ)

/-- Cellular maps skip no value. -/
theorem cellularOver_le_noSkipOver (g : k' ⟶ k) : cellularOver k ≤ noSkipOver g :=
  fun _ hξ i t _ ↦ not_skip_of_isCellular hξ i t _

/-- A cellular map composed with an injective one skips no value of it. -/
theorem noSkipOver_comp {g : k' ⟶ k} (hg : ∀ i, Function.Injective (g i).toOrderHom)
    {m : MultiSimplex n} {χ : m ⟶ k'} (hχ : IsCellular χ) : noSkipOver g (Over.mk (χ ≫ g)) := by
  intro i t x ⟨h, h'⟩
  have hm := (g i).toOrderHom.monotone.strictMono_of_injective (hg i)
  exact not_skip_of_isCellular hχ i t x ⟨hm.lt_iff_lt.1 h, hm.lt_iff_lt.1 h'⟩

/-- For injective `g`, composition with `g` from the bar index of `φ'` is final among the maps
under `φ' ≫ g` skipping no value of `g`. -/
theorem isWeakEquivalence_nerve_barPush_of_injective (hg : ∀ i, Function.Injective (g i).toOrderHom)
    (l : CostructuredArrow (noSkipOver g).ι.op (op (Over.mk (φ' ≫ g)))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l
      (barPush g φ' (noSkipOver g) fun β ↦ noSkipOver_comp hg β.property.1)))) :=
  isWeakEquivalence_nerve_structuredArrow_barPush l fun i ↦
    exists_contraction_of_injOn l i (hg i).injOn fun t x _ ↦ l.left.unop.property i t x

/-- A map is an elementary degeneracy or injective in each direction. -/
def IsElementaryCollapse (g : k' ⟶ k) : Prop :=
  ∀ i, Function.Injective (g i).toOrderHom ∨
    ∃ m : ℕ, ∀ x, ((g i).toOrderHom x : ℕ) = if (x : ℕ) ≤ m then (x : ℕ) else (x : ℕ) - 1

/-- For a cellular elementary degeneracy `g`, composition with `g` from the bar index of `φ'` is
final among the cellular maps under `φ' ≫ g`. -/
theorem isWeakEquivalence_nerve_barPush_of_collapse (hg : IsElementaryCollapse g)
    (hP : ∀ β : BarIndex φ', cellularOver k (Over.mk (β.obj.obj.hom ≫ g)))
    (l : CostructuredArrow (cellularOver k).ι.op (op (Over.mk (φ' ≫ g)))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (barPush g φ' _ hP)))) :=
  isWeakEquivalence_nerve_structuredArrow_barPush l fun i ↦ by
    have hl := fun t x (_ : x ∈ Set.Icc ((φ' i).toOrderHom 0) ((φ' i).toOrderHom 1)) ↦
      not_skip_of_isCellular (ξ := l.left.unop.obj.hom) l.left.unop.property i t
        ((g i).toOrderHom x)
    rcases hg i with h | ⟨m, hm⟩
    · exact exists_contraction_of_injOn l i h.injOn hl
    by_cases hblock : ((φ' i).toOrderHom 0 : ℕ) ≤ m ∧ m < ((φ' i).toOrderHom 1 : ℕ)
    · have w := fun t ↦ congrArg (fun f : one n ⟶ k ↦ (f i).toOrderHom t) (Over.w l.hom.unop)
      exact LiftedChain.exists_zigzag
        ⟨hm, hblock.1, hblock.2, l.left.unop.property i, (w 0).symm, (w 1).symm⟩
        ((l.hom.unop.left i).toOrderHom.monotone (Fin.zero_le _))
    · refine exists_contraction_of_injOn l i (fun x hx y hy hxy ↦ Fin.ext ?_) hl
      have := congrArg Fin.val hxy
      rw [hm, hm] at this
      have := Fin.le_def.1 hx.1
      have := Fin.le_def.1 hx.2
      have := Fin.le_def.1 hy.1
      have := Fin.le_def.1 hy.2
      split_ifs at * <;> omega

end Canon.MultiSimplex
