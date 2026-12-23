import Canon.InfinityCat.Models.MonoidLittleCubes
import Canon.Models.FurtherNotions.EckmannHilton

/-!
# Commutative monoids as algebras with several multiplications in sets

A commutative monoid is an algebra with `n` compatible multiplications in sets with the cartesian
product, for every `n`; each of the multiplications is that of the monoid.

## Main definitions and results

* `FurtherNotions.EckmannHilton.cutIso`: on an axis of `Δⁿ` the cut functor is that of `Δ`.
* `FurtherNotions.EckmannHilton.commMonoidMap`: the algebra of a commutative monoid.
* `FurtherNotions.EckmannHilton.hasMultiplication_commMonoidMap`: its multiplications.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat FoundationalLemmas

namespace FurtherNotions.EckmannHilton

universe u

variable {n : ℕ}

/-- The coordinate on the axis of a cell of an object of the axis. -/
def axisCell (k : Fin n) (X : DeltaN.{u} 1) (c : DeltaN.Cell ((DeltaN.incl k).obj X).shape) :
    DeltaN.Cell X.shape :=
  fun i => ⟨c k, by
    have h : (c k : ℕ) < ((DeltaN.inclFactor k k).obj (X.shape 0)).len := (c k).isLt
    rw [DeltaN.inclFactor, if_pos rfl] at h
    rwa [Subsingleton.elim i 0]⟩

/-- A cell on an axis is given by its coordinate on the axis. -/
theorem bijective_axisCell (k : Fin n) (X : DeltaN.{u} 1) :
    Function.Bijective (axisCell k X) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun c c' h => funext fun j => ?_, ?_⟩
  · rcases eq_or_ne j k with rfl | hj
    · have h₀ : (c j : ℕ) = c' j := congrArg (fun d : DeltaN.Cell X.shape => (d 0 : ℕ)) h
      exact Fin.ext h₀
    · have key : ∀ P : SimplexCategory ⥤ SimplexCategory, P = (Functor.const _).obj ⦋1⦌ →
          ∀ a b : Fin (P.obj (X.shape 0)).len, a = b := by
        rintro _ rfl a b
        exact Subsingleton.elim (α := Fin 1) a b
      exact key _ (if_neg hj) _ _
  · rw [Fintype.card_congr (DeltaN.cellEquiv _), Fintype.card_congr (DeltaN.cellEquiv _),
      Fintype.card_fin, Fintype.card_fin]
    refine (Finset.prod_eq_single k (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ k) h).trans
      ?_
    · change ((DeltaN.inclFactor k j).obj (X.shape 0)).len = 1
      rw [DeltaN.inclFactor, if_neg hj]
      rfl
    · change ((DeltaN.inclFactor k k).obj (X.shape 0)).len = ∏ i : Fin 1, (X.shape i).len
      rw [DeltaN.inclFactor, if_pos rfl, Fin.prod_univ_one]
      rfl

/-- On an axis a cell covers another one if this holds in the coordinate of the axis. -/
theorem covers_axisCell_iff (k : Fin n) {X Y : DeltaN.{u} 1} (f : X ⟶ Y)
    (c : DeltaN.Cell ((DeltaN.incl k).obj Y).shape)
    (d : DeltaN.Cell ((DeltaN.incl k).obj X).shape) :
    (∀ i, (f i).toOrderHom (axisCell k X d i).castSucc ≤ (axisCell k Y c i).castSucc ∧
        (axisCell k Y c i).succ ≤ (f i).toOrderHom (axisCell k X d i).succ) ↔
      ∀ j, (((DeltaN.incl k).map f) j).toOrderHom (d j).castSucc ≤ (c j).castSucc ∧
        (c j).succ ≤ (((DeltaN.incl k).map f) j).toOrderHom (d j).succ := by
  have key : ∀ P : SimplexCategory ⥤ SimplexCategory, P = 𝟭 _ →
      ∀ (a : Fin (P.obj (X.shape 0)).len) (b : Fin (P.obj (Y.shape 0)).len) (ha hb),
        ((f 0).toOrderHom (Fin.castSucc ⟨a, ha⟩) ≤ Fin.castSucc ⟨b, hb⟩ ∧
          Fin.succ ⟨b, hb⟩ ≤ (f 0).toOrderHom (Fin.succ ⟨a, ha⟩) ↔
            (P.map (f 0)).toOrderHom a.castSucc ≤ b.castSucc ∧
              b.succ ≤ (P.map (f 0)).toOrderHom a.succ) := by
    rintro _ rfl a b ha hb
    rfl
  have key' : ∀ P : SimplexCategory ⥤ SimplexCategory, P = (Functor.const _).obj ⦋1⦌ →
      ∀ (a : Fin (P.obj (X.shape 0)).len) (b : Fin (P.obj (Y.shape 0)).len),
        (P.map (f 0)).toOrderHom a.castSucc ≤ b.castSucc ∧
          b.succ ≤ (P.map (f 0)).toOrderHom a.succ := by
    rintro _ rfl a b
    obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
    exact ⟨le_rfl, le_rfl⟩
  constructor
  · intro h j
    rcases eq_or_ne j k with rfl | hj
    · exact (key _ (if_pos rfl) _ _ _ _).1 (h 0)
    · exact key' _ (if_neg hj) _ _
  · intro h i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (key _ (if_pos rfl) _ _ _ _).2 (h k)

/-- The numbers of the cells on an axis. -/
noncomputable def axisEquiv (k : Fin n) (X : DeltaN.{u} 1) :
    Fin (DeltaN.numCells ((DeltaN.incl k).obj X).shape) ≃ Fin (DeltaN.numCells X.shape) :=
  (DeltaN.cellEquiv _).symm.trans
    ((Equiv.ofBijective _ (bijective_axisCell k X)).trans (DeltaN.cellEquiv _))

/-- The number of the coordinate of a cell. -/
theorem axisEquiv_cellEquiv (k : Fin n) (X : DeltaN.{u} 1)
    (c : DeltaN.Cell ((DeltaN.incl k).obj X).shape) :
    axisEquiv k X (DeltaN.cellEquiv _ c) = DeltaN.cellEquiv _ (axisCell k X c) :=
  congrArg (fun c => DeltaN.cellEquiv _ (axisCell k X c))
    ((DeltaN.cellEquiv _).symm_apply_apply c)

/-- On an axis the cut functor is that of `Δ`. -/
noncomputable def cutIso (k : Fin n) : (DeltaN.incl.{u} k).op ⋙ DeltaN.cut n ≅ DeltaN.cut 1 :=
  NatIso.ofComponents (fun X => {
    hom := fun i => some (axisEquiv k X.unop i)
    inv := fun i => some ((axisEquiv k X.unop).symm i)
    hom_inv_id := funext fun i => congrArg some ((axisEquiv k X.unop).symm_apply_apply i)
    inv_hom_id := funext fun i => congrArg some ((axisEquiv k X.unop).apply_symm_apply i) })
    fun {X Y} f => by
      funext i
      obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective i
      change ((DeltaN.cut n).map ((DeltaN.incl k).map f.unop).op (DeltaN.cellEquiv _ c)).bind
        (fun i => some (axisEquiv k Y.unop i)) =
          (DeltaN.cut 1).map f (axisEquiv k X.unop (DeltaN.cellEquiv _ c))
      rw [axisEquiv_cellEquiv]
      cases h : (DeltaN.cut n).map ((DeltaN.incl k).map f.unop).op (DeltaN.cellEquiv _ c) with
      | none =>
        refine ((DeltaN.cut_map_eq_none_iff f.unop (axisCell k X.unop c)).2 fun d hd => ?_).symm
        obtain ⟨d, rfl⟩ := (bijective_axisCell k _).2 d
        exact (DeltaN.cut_map_eq_none_iff _ c).1 h d ((covers_axisCell_iff k f.unop c d).1 hd)
      | some j =>
        obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv _).surjective j
        refine (congrArg some (axisEquiv_cellEquiv k Y.unop d)).trans
          ((DeltaN.cut_map_eq_some_iff f.unop (axisCell k X.unop c) _).2 ?_).symm
        exact (covers_axisCell_iff k f.unop c d).2 ((DeltaN.cut_map_eq_some_iff _ c d).1 h)

variable (M : Type) [CommMonoid M]

/-- In a commutative monoid the order in a product over a fibre plays no role. -/
theorem fibreMul_eq_fibreProd {m k : ℕ} (α : Fin m → Option (Fin k)) (j : Fin k)
    (x : ∀ i, α i = some j → M) : fibreMul α j x = TypeProd.fibreProd M α j x := by
  have key : ∀ L : List (Fin m), (((L.filter fun i => decide (α i = some j)).map fun i =>
      if h : α i = some j then x i h else 1).prod) =
        (L.map fun i => if h : α i = some j then x i h else 1).prod := fun L => by
    induction L with
    | nil => rfl
    | cons i L ih =>
      by_cases h : α i = some j
      · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons,
          List.prod_cons, List.prod_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using h), List.map_cons, List.prod_cons, dif_neg h,
          one_mul, ih]
  exact (key _).trans (Fin.prod_univ_def _).symm

/-- A commutative monoid as an algebra with `n` compatible multiplications in sets. -/
noncomputable def commMonoidMap (n : ℕ) :
    NDelta.{1} n ⟶ pullback TypeProd.proj (NDelta.cut.{1} n) :=
  pullback.lift (nerveMap (DeltaN.cut.{1} n ⋙ TypeProd.commMonoidFunctor M)) (𝟙 _) rfl

/-- The algebra of a commutative monoid over the families. -/
theorem commMonoidMap_fst (n : ℕ) : commMonoidMap M n ≫ pullback.fst _ _ =
    nerveMap (DeltaN.cut.{1} n ⋙ TypeProd.commMonoidFunctor M) :=
  pullback.lift_fst _ _ _

/-- A commutative monoid is an algebra with `n` compatible multiplications. -/
theorem isDeltaAlg_commMonoidMap (n : ℕ) :
    IsDeltaAlg (𝟙 _) (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) (commMonoidMap M n) := by
  refine ⟨pullback.lift_snd _ _ _, fun e _ he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [show (pullback.fst TypeProd.proj (NDelta.cut.{1} n)).app (op ⦋1⦌)
      ((commMonoidMap M n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = _ from
    (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (commMonoidMap_fst M n)).trans
      (nerveMap_app_mk₁ _ f)]
  refine TypeProd.isCoCartesianEdge_of_bijective _ fun j => ?_
  have h := bijective_fibreMul (M := M)
    (DeltaN.existsUnique_cut_map_eq_some_of_isInert (f := f.unop) he j)
  exact (congrArg Function.Bijective
    (funext fun x => fibreMul_eq_fibreProd M ((DeltaN.cut n).map f) j x)).mp h

/-- Each multiplication of the algebra of a commutative monoid is that of the monoid. -/
theorem hasMultiplication_commMonoidMap (k : Fin n) :
    HasMultiplication (commMonoidMap M n) k M :=
  ⟨Functor.isoWhiskerLeft _ (eqToIso (NerveCone.nerveMap_injective
    ((nerveMap_functorOfNerveMap _).trans (commMonoidMap_fst M n)))) ≪≫
    Functor.isoWhiskerRight (cutIso k) (TypeProd.commMonoidFunctor M) ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Category.comp_id _).trans
        ((TypeProd.hom_ext (f := (DeltaN.cut 1 ⋙ TypeProd.commMonoidFunctor M).map f)
          (g := (monoidFamily M).map f) rfl fun j x =>
            (fibreMul_eq_fibreProd M _ j x).symm).trans (Category.id_comp _).symm)⟩

end FurtherNotions.EckmannHilton
