import Canon.Models.FoundationalLemmas.RegularBimoduleMonoid
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Doubling
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.End

/-!
# The algebra of a monoid as a bimodule over itself is the monoid times its opposite

In sets with the cartesian product, every bimodule of a monoid `M` over itself is a module over
an algebra isomorphic to the algebra of the monoid `M × Mᵐᵒᵖ`.  For a monoid that is not
isomorphic to its opposite this is not the algebra of `M × M`.

## Main results

* `FoundationalLemmas.exists_iso_monoidFamily_prod_op`: the algebra is `M × Mᵐᵒᵖ`.
* `FoundationalLemmas.nonempty_mulEquiv_of_iso`: isomorphic monoid algebras have isomorphic
  monoids.
* `FoundationalLemmas.not_iso_monoidFamily_prod`: for the maps of a type with two elements to
  itself the algebra is not `M × M`.
-/

namespace FoundationalLemmas

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

attribute [local instance] TypeProd.isSymmetricMonoidal_proj isDeltaMonoidal_prodTypes

/-! ### Cells by their numbers -/

/-- An interval of length `n` has `n` cells. -/
theorem card_cut (x : (DeltaN.{1} 1)ᵒᵖ) :
    ((DeltaN.cut.{1} 1).obj x).card = (x.unop.shape 0).len :=
  Fin.prod_univ_one (fun k => (x.unop.shape k).len)

/-- A cell of the double covered by a cell of the first half. -/
theorem covers_left_iff {a b : SimplexCategory} (g : a ⟶ b) {j : ℕ} (hj : j < a.len) (c : ℕ) :
    DeltaN.valFn (DeltaN.doubleMap g) j ≤ c ∧ c + 1 ≤ DeltaN.valFn (DeltaN.doubleMap g) (j + 1) ↔
      DeltaN.valFn g j ≤ c ∧ c + 1 ≤ DeltaN.valFn g (j + 1) := by
  rw [RegularBimodule.valFn_doubleMap g (by omega), RegularBimodule.valFn_doubleMap g (by omega),
      if_pos (by omega),
    if_pos (by omega)]

/-- A cell of the double covered by a mirrored cell of the second half. -/
theorem covers_right_iff {a b : SimplexCategory} (g : a ⟶ b) {j : ℕ} (hj : j < a.len) {c : ℕ}
    (hc : c < 2 * b.len + 1) :
    DeltaN.valFn (DeltaN.doubleMap g) (2 * a.len - j) ≤ c ∧
        c + 1 ≤ DeltaN.valFn (DeltaN.doubleMap g) (2 * a.len - j + 1) ↔
      DeltaN.valFn g j ≤ 2 * b.len - c ∧ 2 * b.len - c + 1 ≤ DeltaN.valFn g (j + 1) := by
  have := DeltaN.valFn_le g j
  have := DeltaN.valFn_le g (j + 1)
  rw [RegularBimodule.valFn_doubleMap g (by omega), RegularBimodule.valFn_doubleMap g (by omega),
      if_neg (by omega),
    if_neg (by omega), show 2 * a.len + 1 - (2 * a.len - j) = j + 1 by omega,
    show 2 * a.len + 1 - (2 * a.len - j + 1) = j by omega]
  omega

/-- The pairing without the marked cell keeps exactly a cell and its mirror image over a cell. -/
theorem pairing_withoutMarked_eq_some_iff (x : (DeltaN.{1} 1)ᵒᵖ)
    (c : Fin (doubledCells.obj x).card) (j : Fin ((DeltaN.cut.{1} 1).obj x).card) :
    (DeltaN.pairing.{1} ≫ withoutMarked).app x c = some j ↔
      min (c : ℕ) (2 * (x.unop.shape 0).len - c) = j := by
  have hj : (j : ℕ) < (x.unop.shape 0).len := j.2.trans_eq (card_cut x)
  have hp := RegularBimodule.pairing_app_val x c
  obtain ⟨i, hi, hival⟩ := Option.map_eq_some_iff.1 hp
  have e : (DeltaN.pairing.{1} ≫ withoutMarked).app x c = withoutMarked.app x i :=
    (congrArg (Option.bind · (withoutMarked.app x)) hi).trans rfl
  have hs : ∀ t : ℕ, t ≤ (x.unop.shape 0).len →
      DeltaN.valFn (DeltaN.skipMarked.{1}.app x.unop 0) t = t := fun t ht => by
    refine (DeltaN.valFn_eq _ ⟨t, Nat.lt_succ_of_le ht⟩).trans ?_
    change ((Fin.last ((x.unop.shape 0).len + 1)).succAbove ⟨t, Nat.lt_succ_of_le ht⟩ : ℕ) = t
    rw [Fin.succAbove_last_apply, Fin.val_castSucc]
  rw [e]
  refine (RegularBimodule.cut_one_map_iff (DeltaN.skipMarked.{1}.app x.unop).op i j).trans ?_
  rw [show ((DeltaN.skipMarked.{1}.app x.unop).op.unop) = DeltaN.skipMarked.{1}.app x.unop from rfl,
    hs j hj.le, hs (j + 1) hj, hival]
  omega

/-! ### The pairs as the monoid times its opposite -/

variable (M : Type) [Monoid M]

/-- A cell, as a cell of the first half of the double. -/
def leftCell {x : (DeltaN.{1} 1)ᵒᵖ} (j : Fin ((DeltaN.cut.{1} 1).obj x).card) :
    Fin (doubledCells.obj x).card :=
  ⟨j, by
    have := j.2
    have h₁ := card_cut x
    have h₂ : (doubledCells.obj x).card = 2 * (x.unop.shape 0).len + 1 :=
      card_cut (op (DeltaN.double.obj x.unop))
    omega⟩

/-- The mirror image of a cell in the second half of the double. -/
def rightCell {x : (DeltaN.{1} 1)ᵒᵖ} (j : Fin ((DeltaN.cut.{1} 1).obj x).card) :
    Fin (doubledCells.obj x).card :=
  ⟨2 * (x.unop.shape 0).len - j, by
    have h₂ : (doubledCells.obj x).card = 2 * (x.unop.shape 0).len + 1 :=
      card_cut (op (DeltaN.double.obj x.unop))
    omega⟩

/-- A cell of the first half lies over its cell. -/
theorem pairing_leftCell {x : (DeltaN.{1} 1)ᵒᵖ} (j : Fin ((DeltaN.cut.{1} 1).obj x).card) :
    (DeltaN.pairing.{1} ≫ withoutMarked).app x (leftCell j) = some j := by
  refine (pairing_withoutMarked_eq_some_iff x _ j).2 ?_
  have hj : (j : ℕ) < (x.unop.shape 0).len := j.2.trans_eq (card_cut x)
  change min (j : ℕ) (2 * (x.unop.shape 0).len - (j : ℕ)) = (j : ℕ)
  omega

/-- A mirrored cell lies over its cell. -/
theorem pairing_rightCell {x : (DeltaN.{1} 1)ᵒᵖ} (j : Fin ((DeltaN.cut.{1} 1).obj x).card) :
    (DeltaN.pairing.{1} ≫ withoutMarked).app x (rightCell j) = some j := by
  refine (pairing_withoutMarked_eq_some_iff x _ j).2 ?_
  have hj : (j : ℕ) < (x.unop.shape 0).len := j.2.trans_eq (card_cut x)
  change min (2 * (x.unop.shape 0).len - (j : ℕ))
    (2 * (x.unop.shape 0).len - (2 * (x.unop.shape 0).len - (j : ℕ))) = (j : ℕ)
  omega

/-- The cells over a cell in the first half of the double are those over it, in their order. -/
theorem fibreList_leftCell {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (j : Fin ((DeltaN.cut.{1} 1).obj y).card) :
    fibreList (doubledCells.map f) (leftCell j) =
      (fibreList ((DeltaN.cut.{1} 1).map f) j).map leftCell := by
  have hj : (j : ℕ) < (y.unop.shape 0).len := j.2.trans_eq (card_cut y)
  refine fibreList_eq _ _ _ (fun c => ?_) ((pairwise_fibreList _ j).map _ fun _ _ h => h)
  have hle : DeltaN.valFn (f.unop 0) ((j : ℕ) + 1) ≤ (x.unop.shape 0).len := DeltaN.valFn_le _ _
  have hd : doubledCells.map f c = some (leftCell j) ↔
      DeltaN.valFn (f.unop 0) j ≤ c ∧ (c : ℕ) + 1 ≤ DeltaN.valFn (f.unop 0) (j + 1) := by
    exact (RegularBimodule.cut_one_map_iff (DeltaN.double.map f.unop).op c _).trans
      (covers_left_iff (f.unop 0) hj c)
  rw [hd, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (RegularBimodule.cut_one_map_iff f i j).1 (mem_fibreList.1 hi)
  · intro h
    exact ⟨⟨c, by rw [card_cut]; omega⟩,
      mem_fibreList.2 ((RegularBimodule.cut_one_map_iff f _ j).2 h), Fin.ext rfl⟩

/-- The cells over a mirrored cell of the double are the mirror images of those over the cell,
in the opposite order. -/
theorem fibreList_rightCell {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (j : Fin ((DeltaN.cut.{1} 1).obj y).card) :
    fibreList (doubledCells.map f) (rightCell j) =
      ((fibreList ((DeltaN.cut.{1} 1).map f) j).map rightCell).reverse := by
  have hj : (j : ℕ) < (y.unop.shape 0).len := j.2.trans_eq (card_cut y)
  refine fibreList_eq _ _ _ (fun c => ?_) (List.pairwise_reverse.2
    ((pairwise_fibreList _ j).map _ fun i i' h => ?_))
  · have hle : DeltaN.valFn (f.unop 0) ((j : ℕ) + 1) ≤ (x.unop.shape 0).len := DeltaN.valFn_le _ _
    have hc : (c : ℕ) < 2 * (x.unop.shape 0).len + 1 :=
      c.2.trans_eq (card_cut (op (DeltaN.double.obj x.unop)))
    have hd : doubledCells.map f c = some (rightCell j) ↔
        DeltaN.valFn (f.unop 0) j ≤ 2 * (x.unop.shape 0).len - c ∧
          2 * (x.unop.shape 0).len - c + 1 ≤ DeltaN.valFn (f.unop 0) (j + 1) := by
      exact (RegularBimodule.cut_one_map_iff (DeltaN.double.map f.unop).op c _).trans
        (covers_right_iff (f.unop 0) hj hc)
    rw [hd, List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h := (RegularBimodule.cut_one_map_iff f i j).1 (mem_fibreList.1 hi)
      have hi' : (i : ℕ) < (x.unop.shape 0).len := i.2.trans_eq (card_cut x)
      change _ ≤ 2 * (x.unop.shape 0).len - (2 * (x.unop.shape 0).len - (i : ℕ)) ∧
        2 * (x.unop.shape 0).len - (2 * (x.unop.shape 0).len - (i : ℕ)) + 1 ≤ _
      omega
    · intro h
      refine ⟨⟨2 * (x.unop.shape 0).len - c, by rw [card_cut]; omega⟩,
        mem_fibreList.2 ((RegularBimodule.cut_one_map_iff f _ j).2 h), Fin.ext ?_⟩
      change 2 * (x.unop.shape 0).len - (2 * (x.unop.shape 0).len - (c : ℕ)) = c
      omega
  · have hi' : (i' : ℕ) < (x.unop.shape 0).len := i'.2.trans_eq (card_cut x)
    have h' : (i : ℕ) < i' := h
    change 2 * (x.unop.shape 0).len - (i' : ℕ) < 2 * (x.unop.shape 0).len - (i : ℕ)
    omega

/-- A product over a fibre, by values given for all points. -/
theorem fibreMul_eq_map_prod {m k : ℕ} {N : Type*} [Monoid N] (α : Fin m → Option (Fin k))
    (j : Fin k) (u : ∀ i, α i = some j → N) (v : Fin m → N) (h : ∀ i hi, u i hi = v i) :
    fibreMul α j u = ((fibreList α j).map v).prod :=
  congrArg List.prod (List.map_congr_left fun i hi =>
    (dif_pos (mem_fibreList.1 hi)).trans (h i _))

/-- A product of pairs in `M × Mᵐᵒᵖ` multiplies the second entries in the opposite order. -/
theorem prod_map_pair_op {ι N : Type*} [Monoid N] (L : List ι) (l r : ι → N) :
    (L.map fun i => (l i, MulOpposite.op (r i))).prod =
      ((L.map l).prod, MulOpposite.op (L.map r).reverse.prod) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.reverse_cons, List.prod_append,
      List.prod_nil, mul_one, Prod.mk_mul_mk, ← MulOpposite.op_mul]

/-- At every interval the pairs of a cell and its mirror image, as elements of `M × Mᵐᵒᵖ`. -/
noncomputable def toProdOpAt (x : (DeltaN.{1} 1)ᵒᵖ) :
    (doubledFamily M).obj x ⟶ (monoidFamily (M × Mᵐᵒᵖ)).obj x :=
  ⟨(DeltaN.pairing.{1} ≫ withoutMarked).app x, fun j w =>
    (w (leftCell j) (pairing_leftCell j), MulOpposite.op (w (rightCell j) (pairing_rightCell j)))⟩

/-- The pairs of mirrored cells, as elements of `M × Mᵐᵒᵖ`, are natural. -/
noncomputable def toProdOp : doubledFamily M ⟶ monoidFamily (M × Mᵐᵒᵖ) where
  app := toProdOpAt M
  naturality x y f := by
    refine TypeProd.hom_ext ((DeltaN.pairing.{1} ≫ withoutMarked).naturality f) fun j w => ?_
    change (fibreMul (doubledCells.map f) (leftCell j) _,
        MulOpposite.op (fibreMul (doubledCells.map f) (rightCell j) _)) =
      fibreMul ((DeltaN.cut.{1} 1).map f) j _
    let v : Fin (doubledCells.obj x).card → M := fun c =>
      if h : (((doubledFamily M).map f ≫ toProdOpAt M y).index c = some j) then w c h else 1
    have hv : ∀ c h, w c h = v c := fun c h => (dif_pos (c := _ = some j) h).symm
    have hl : ∀ u, (∀ i h, u i h = v i) → fibreMul (doubledCells.map f) (leftCell j) u =
        (((fibreList ((DeltaN.cut.{1} 1).map f) j).map leftCell).map v).prod :=
      fun u hu => (fibreMul_eq_map_prod _ _ u v hu).trans
        (congrArg (fun L => (L.map v).prod) (fibreList_leftCell f j))
    have hr : ∀ u, (∀ i h, u i h = v i) → fibreMul (doubledCells.map f) (rightCell j) u =
        (((fibreList ((DeltaN.cut.{1} 1).map f) j).map rightCell).reverse.map v).prod :=
      fun u hu => (fibreMul_eq_map_prod _ _ u v hu).trans
        (congrArg (fun L => (L.map v).prod) (fibreList_rightCell f j))
    have hp : ∀ u, (∀ i h, u i h = (v (leftCell i), MulOpposite.op (v (rightCell i)))) →
        fibreMul ((DeltaN.cut.{1} 1).map f) j u = ((fibreList ((DeltaN.cut.{1} 1).map f) j).map
        fun i => (v (leftCell i), MulOpposite.op (v (rightCell i)))).prod :=
      fun u hu => fibreMul_eq_map_prod _ _ u _ hu
    refine ((congrArg₂ (fun a b => (a, MulOpposite.op b)) (hl _ fun i _ => hv i _)
      (hr _ fun i _ => hv i _)).trans ?_).trans
      (hp _ fun i _ => Prod.ext (hv _ _) (congrArg MulOpposite.op (hv _ _))).symm
    refine Eq.trans ?_ (prod_map_pair_op _ (fun i => v (leftCell i)) fun i => v (rightCell i)).symm
    simp only [List.map_map, List.map_reverse, Function.comp_def]

/-- The pairs are bijective with `M × Mᵐᵒᵖ`. -/
theorem bijective_toProdOp (x : (DeltaN.{1} 1)ᵒᵖ) (j : Fin ((DeltaN.cut.{1} 1).obj x).card) :
    Function.Bijective (((toProdOp M).app x).map j) := by
  have hne : leftCell j ≠ rightCell j := fun h => by
    have hj : (j : ℕ) < (x.unop.shape 0).len := j.2.trans_eq (card_cut x)
    have := congrArg Fin.val h
    change (j : ℕ) = 2 * (x.unop.shape 0).len - (j : ℕ) at this
    omega
  have hcase : ∀ c, (DeltaN.pairing.{1} ≫ withoutMarked).app x c = some j →
      c = leftCell j ∨ c = rightCell j := fun c hc => by
    have h := (pairing_withoutMarked_eq_some_iff x c j).1 hc
    have hj : (j : ℕ) < (x.unop.shape 0).len := j.2.trans_eq (card_cut x)
    have hc : (c : ℕ) < 2 * (x.unop.shape 0).len + 1 :=
      c.2.trans_eq (card_cut (op (DeltaN.double.obj x.unop)))
    by_cases hcl : (c : ℕ) = j
    · exact Or.inl (Fin.ext hcl)
    · exact Or.inr (Fin.ext (show (c : ℕ) = 2 * (x.unop.shape 0).len - j by omega))
  refine ⟨fun w w' h => funext fun c => funext fun hc => ?_, fun p => ?_⟩
  · rcases hcase c hc with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg (fun q : M × Mᵐᵒᵖ => q.2.unop) h
  · refine ⟨fun c _ => if c.val = j.val then p.1 else p.2.unop, ?_⟩
    change ((if (leftCell j).val = j.val then p.1 else p.2.unop),
      MulOpposite.op (if (rightCell j).val = j.val then p.1 else p.2.unop)) = p
    exact Prod.ext (if_pos rfl) ((congrArg MulOpposite.op
      (if_neg fun h => hne (Fin.ext h.symm))).trans (MulOpposite.op_unop _))

/-! ### Every bimodule of a monoid over itself -/

/-- Two componentwise bijective transformations out of one functor, with the same maps of pointed
sets up to an identification of the targets, have isomorphic targets. -/
theorem nonempty_iso_of_bijective {J : Type 1} [Category.{0} J] {D S T : J ⥤ TypeProd}
    (α : D ⟶ S) (β : D ⟶ T) (hα : ∀ x j, Function.Bijective ((α.app x).map j))
    (hβ : ∀ x j, Function.Bijective ((β.app x).map j))
    (e : S ⋙ TypeProd.index ≅ T ⋙ TypeProd.index)
    (he : Functor.whiskerRight α TypeProd.index ≫ e.hom =
      Functor.whiskerRight β TypeProd.index) :
    Nonempty (S ≅ T) := by
  have he' := fun x => NatTrans.congr_app he x
  have he'' : ∀ x, TypeProd.index.map (β.app x) ≫ e.inv.app x = TypeProd.index.map (α.app x) :=
    fun x => (Iso.eq_comp_inv (e.app x)).2 (he' x) |>.symm
  choose a ha _ using fun x =>
    TypeProd.existsUnique_of_bijective (α.app x) (hα x) (β.app x) (e.hom.app x) (he' x)
  choose b hb _ using fun x =>
    TypeProd.existsUnique_of_bijective (β.app x) (hβ x) (α.app x) (e.inv.app x) (he'' x)
  refine ⟨NatIso.ofComponents (fun x => ⟨a x, b x, ?_, ?_⟩) fun {x y} f => ?_⟩
  · exact hom_ext_of_bijective (α.app x) (hα x)
      ((TypeProd.index.map_comp (a x) (b x)).trans ((congrArg₂ (· ≫ ·) (ha x).1 (hb x).1).trans
        ((e.hom_inv_id_app x).trans (TypeProd.index.map_id (S.obj x)).symm)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b x) (ha x).2).trans
        ((hb x).2.trans (Category.comp_id _).symm)))
  · exact hom_ext_of_bijective (β.app x) (hβ x)
      ((TypeProd.index.map_comp (b x) (a x)).trans ((congrArg₂ (· ≫ ·) (hb x).1 (ha x).1).trans
        ((e.inv_hom_id_app x).trans (TypeProd.index.map_id (T.obj x)).symm)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a x) (hb x).2).trans
        ((ha x).2.trans (Category.comp_id _).symm)))
  · exact hom_ext_of_bijective (α.app x) (hα x)
      ((TypeProd.index.map_comp (S.map f) (a y)).trans
        ((congrArg (TypeProd.index.map (S.map f) ≫ ·) (ha y).1).trans
          ((e.hom.naturality f).trans ((congrArg (· ≫ TypeProd.index.map (T.map f))
              (ha x).1).symm.trans
            (TypeProd.index.map_comp (a x) (T.map f)).symm))))
      ((α.naturality_assoc f (a y)).symm.trans ((congrArg (D.map f ≫ ·) (ha y).2).trans
        ((β.naturality f).trans ((congrArg (· ≫ T.map f) (ha x).2).symm.trans
          (Category.assoc _ _ _)))))

variable {M}

/-- In every bimodule of a monoid over itself the values at the doubles go, by bijective maps
over the pairing without the marked cell, to the algebra of the bimodule. -/
theorem exists_algebraTransformation {B}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) :
    ∃ (T : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd) (θ : doubledFamily M ⟶ T)
      (e : T ⋙ TypeProd.index = DeltaN.cut.{1} 1),
      nerveMap T = B.1 ≫ selfTensored.toOperad _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
        Functor.whiskerRight θ TypeProd.index ≫ eqToHom e =
          monoidPairing M ≫ withoutMarked ∧
        ∀ x j, Function.Bijective ((θ.app x).map j) := by
  obtain ⟨S, η, hS, hI, hi, hb⟩ := exists_pairingTransformation M h
  let σ : DeltaN.addMarked.{1}.op ⟶ 𝟭 _ := NatTrans.op DeltaN.skipMarked.{1}
  let H : NDelta.{1} 1 ⊗ Δ[1] ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) :=
    lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (B.1 ≫ (selfTensored prodTypes).ι)
  have hbase : B.1 ≫ selfTensored.toBase prodTypes = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans B.2.isAlgebra.1
  have hsnd : H ≫ prodTypes = nerveHomotopy σ := by
    change (_ ≫ _) ≫ prodTypes = _
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc,
      selfTensored.ι_map, ← Category.assoc, hbase, Category.id_comp, NDelta.markedArrow,
      MonoidalClosed.uncurry_curry]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst, lift_fst_snd]
    exact Category.id_comp _
  have h₀ : ι₀ ≫ H = B.1 ≫ selfTensored.source prodTypes := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, selfTensored.source, ← Category.assoc B.1, ← InfinityCat.lift_const_uncurry]
    rfl
  have h₁ : ι₁ ≫ H = B.1 ≫ selfTensored.toOperad prodTypes := by
    refine (Category.assoc _ _ _).symm.trans ?_
    change _ = B.1 ≫ (selfTensored prodTypes).ι ≫ arrowEnd _ 1
    rw [comp_lift, ← Category.assoc B.1, ← InfinityCat.lift_const_uncurry]
    rfl
  obtain ⟨F, T, θ', hθ'⟩ := exists_eq_nerveHomotopy
    (H ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1))
  obtain rfl : F = S := InfinityCat.NerveCone.nerveMap_injective ((ι₀_nerveHomotopy θ').symm.trans
    ((congrArg (ι₀ ≫ ·) hθ'.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1)) h₀).trans
        ((Category.assoc _ _ _).trans hS.symm)))))
  have hidx : nerveHomotopy (Functor.whiskerRight θ' TypeProd.index) =
      nerveHomotopy withoutMarked := by
    refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight θ' TypeProd.index).symm.trans ?_
    rw [← hθ']
    refine (Category.assoc _ _ _).trans ((congrArg (H ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    rw [hsnd]
    exact nerveHomotopy_comp_nerveMap_eq_whiskerRight σ (DeltaN.cut 1)
  have eT : T ⋙ TypeProd.index = DeltaN.cut.{1} 1 := InfinityCat.NerveCone.nerveMap_injective
    ((ι₁_nerveHomotopy _).symm.trans ((congrArg (ι₁ ≫ ·) hidx).trans (ι₁_nerveHomotopy _)))
  have hθ : Functor.whiskerRight θ' TypeProd.index =
      eqToHom hI ≫ withoutMarked ≫ eqToHom eT.symm :=
    nerveHomotopy_injective (hidx.trans (nerveHomotopy_congr hI.symm eT.symm fun x => by
      simp only [NatTrans.comp_app, eqToHom_app]
      exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm))
  have hη : Functor.whiskerRight η TypeProd.index = monoidPairing M ≫ eqToHom hI.symm := by
    ext x : 2
    simp only [NatTrans.comp_app, eqToHom_app]
    exact eq_of_heq ((hi x).trans (comp_eqToHom_heq _ _).symm)
  refine ⟨T, η ≫ θ', eT, ?_, ?_, fun x j => ?_⟩
  · refine (ι₁_nerveHomotopy θ').symm.trans ((congrArg (ι₁ ≫ ·) hθ'.symm).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1)) h₁).trans
      (Category.assoc _ _ _)
  · rw [Functor.whiskerRight_comp, hθ, hη]
    simp
  · refine (bijective_comp_map_iff (η.app x) (θ'.app x) j fun i _ => hb x i).2 ?_
    refine (TypeProd.isCoCartesianEdge_mk₁_iff (θ'.app x)).1 ?_ j
    let v : (NDelta.{1} 1) _⦋0⦌ := nerveEquiv.symm x
    have hv := selfTensored.isCoCartesianEdge_vertex (B.1.app _ v)
    have hc := InfinityCat.isCoCartesianEdge_app_of_isPullback TypeProd.index
      (IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1))
      TypeProd.isCoCartesianFibration_proj hv
    have e₁ : ihomEdge ((B.1 ≫ (selfTensored prodTypes).ι).app _ v) =
        SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ H) := by
      refine (ihomEdge_app _ _).trans (congrArg SSet.yonedaEquiv ?_)
      change _ = _ ≫ _ ≫ _
      rw [comp_lift_assoc, lift_snd, lift_fst]
    rw [show (B.1 ≫ (selfTensored prodTypes).ι).app _ v = (B.1.app _ v).1 from rfl] at e₁
    have e₂ : (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ H) ≫
        pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
        lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ InfinityCat.nerveHomotopy θ' :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hθ')
    rw [e₁, ← SSet.yonedaEquiv_comp, e₂, component_nerveHomotopy] at hc
    exact hc

/-- **The bimodule of a monoid over itself is a module over `M × Mᵐᵒᵖ`.** -/
theorem exists_iso_monoidFamily_prod_op {B}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) :
    ∃ T : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd,
      nerveMap T = B.1 ≫ selfTensored.toOperad _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
        Nonempty (T ≅ monoidFamily (M × Mᵐᵒᵖ)) := by
  obtain ⟨T, θ, e, hT, hθ, hb⟩ := exists_algebraTransformation h
  refine ⟨T, hT, nonempty_iso_of_bijective θ (toProdOp M) hb (bijective_toProdOp M)
    (eqToIso e) ?_⟩
  exact hθ.trans (NatTrans.ext (funext fun _ => rfl))

/-- The inclusion of `[1]` at the cell `i` of `[2]`. -/
def cellArrow (i : Fin 2) :
    op (DeltaN.of.{1} fun _ : Fin 1 => ⦋2⦌) ⟶ op (DeltaN.of fun _ => ⦋1⦌) :=
  Quiver.Hom.op (X := DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌)
    (fun _ => SimplexCategory.δ (if i = 0 then 2 else 0))

/-- The cut of the inclusion at a cell of `[2]` keeps exactly that cell. -/
theorem cut_cellArrow : ∀ i c : Fin 2,
    (show Fin 2 → Option (Fin 1) from (DeltaN.cut.{1} 1).map (cellArrow i)) c = some 0 ↔ c = i := by
  decide +kernel

/-- The cut of the multiplication puts both cells of `[2]` together. -/
theorem cut_mulArrow : ∀ c : Fin 2,
    (show Fin 2 → Option (Fin 1) from (DeltaN.cut.{1} 1).map mulArrow) c = some 0 := by
  decide +kernel

/-- The product over two points in one fibre. -/
theorem fibreMul_pair {R : Type*} [Monoid R] (α : Fin 2 → Option (Fin 1))
    (h : ∀ c, α c = some 0) (v : ∀ i, α i = some 0 → R) :
    fibreMul α 0 v = v 0 (h 0) * v 1 (h 1) := by
  unfold fibreMul
  rw [fibreList_eq α 0 [0, 1] (fun i => ⟨fun _ => h i, fun _ => by fin_cases i <;> simp⟩)
    (by simp)]
  simp [h]

/-- The map of elements that a transformation of monoid algebras gives. -/
def componentMap {P Q : Type} [Monoid P] [Monoid Q] (α : monoidFamily P ⟶ monoidFamily Q)
    (a : P) : Q :=
  (α.app (op (DeltaN.of fun _ => ⦋1⦌))).map (0 : Fin 1) fun _ _ => a

/-- Isomorphic monoid algebras come from isomorphic monoids. -/
theorem nonempty_mulEquiv_of_iso {P Q : Type} [Monoid P] [Monoid Q]
    (e : monoidFamily P ≅ monoidFamily Q) : Nonempty (P ≃* Q) := by
  let x₁ : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋1⦌)
  have hinv : ∀ {P Q : Type} [Monoid P] [Monoid Q] (e : monoidFamily P ≅ monoidFamily Q) (a : P),
      componentMap e.inv (componentMap e.hom a) = a := by
    intro P Q _ _ e a
    refine Eq.trans ?_ (TypeProd.map_eq_of_eq (e.hom_inv_id_app x₁) (0 : Fin 1) (fun _ _ => a))
    refine congrArg _ (funext fun c => funext fun _ => ?_)
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  refine ⟨{ toFun := componentMap e.hom
            invFun := componentMap e.inv
            left_inv := hinv e
            right_inv := hinv e.symm
            map_mul' := fun a b => ?_ }⟩
  let x₂ : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋2⦌)
  let g : x₂ ⟶ x₁ := mulArrow
  let w : Fin 2 → P := fun i => if i = 0 then a else b
  have hmul : ∀ {R : Type} [Monoid R] (v : ∀ i, (DeltaN.cut.{1} 1).map g i = some (0 : Fin 1) → R),
      fibreMul ((DeltaN.cut.{1} 1).map g) (0 : Fin 1) v =
        v (0 : Fin 2) (cut_mulArrow 0) * v (1 : Fin 2) (cut_mulArrow 1) := by
    intro R _ v
    exact fibreMul_pair (show Fin 2 → Option (Fin 1) from (DeltaN.cut.{1} 1).map g) cut_mulArrow v
  have hcell : ∀ i : Fin 2, ∀ v : Fin 2 → P,
      ((e.hom.app x₂).map i fun c _ => v c) = componentMap e.hom (v i) := by
    intro i v
    have hf : ∀ {R : Type} [Monoid R]
        (u : ∀ c, (DeltaN.cut.{1} 1).map (cellArrow i) c = some (0 : Fin 1) → R),
        fibreMul ((DeltaN.cut.{1} 1).map (cellArrow i)) (0 : Fin 1) u =
          u i ((cut_cellArrow i i).2 rfl) := fun u =>
      fibreMul_eq_of_unique u _ fun c hc => (cut_cellArrow i c).1 hc
    have hn := TypeProd.map_eq_of_eq (e.hom.naturality (cellArrow i)) (0 : Fin 1)
      (fun c _ => v c)
    refine (hf (R := Q) _).symm.trans (hn.symm.trans (congrArg
      ((e.hom.app (op (DeltaN.of fun _ => ⦋1⦌))).map (0 : Fin 1))
      (funext fun c => funext fun hc => ?_)))
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hf (R := P) _
  have hn := TypeProd.map_eq_of_eq (e.hom.naturality g) (0 : Fin 1) (fun c _ => w c)
  refine Eq.trans ?_ (hn.trans ((hmul (R := Q) _).trans (congrArg₂ (fun p q : Q => p * q)
      (hcell 0 w) (hcell 1 w))))
  refine congrArg ((e.hom.app x₁).map (0 : Fin 1)) (funext fun c => funext fun hc => ?_)
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact Eq.symm ((hmul (R := P) fun i _ => w i).trans (congrArg₂ (fun p q : P => p * q)
    (show w 0 = a from if_pos rfl) (show w 1 = b from if_neg (by decide))))

/-- **The second factor really is opposite.**  For the maps of a type with two elements to itself,
which have two left zeros and no right zero, the algebra of a bimodule over itself is not the
algebra of `M × M`. -/
theorem not_iso_monoidFamily_prod {B}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg (Function.End Bool)) B) :
    ¬ ∃ T : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd,
      nerveMap T = B.1 ≫ selfTensored.toOperad _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
        Nonempty (T ≅ monoidFamily (Function.End Bool × Function.End Bool)) := by
  rintro ⟨T, hT, ⟨e⟩⟩
  obtain ⟨T', hT', ⟨e'⟩⟩ := exists_iso_monoidFamily_prod_op h
  obtain rfl : T' = T := InfinityCat.NerveCone.nerveMap_injective (hT'.trans hT.symm)
  obtain ⟨φ⟩ := nonempty_mulEquiv_of_iso (e'.symm ≪≫ e)
  let z : Function.End Bool := fun _ => false
  have hz : ∀ p, φ.symm (z, z) * p = φ.symm (z, z) := fun p => φ.injective (by
    rw [map_mul, MulEquiv.apply_symm_apply]
    rfl)
  have h2 := congrArg (fun q => q.2.unop) (hz (1, MulOpposite.op (Bool.not : Function.End Bool)))
  have h3 : Bool.not ((φ.symm (z, z)).2.unop true) = (φ.symm (z, z)).2.unop true := congrFun h2 true
  exact Bool.not_ne_self _ h3

end FoundationalLemmas
