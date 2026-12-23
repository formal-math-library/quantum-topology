import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.InfinityCat.RegularBimodule
import Canon.Models.FoundationalLemmas.MonoidDeltaAlgebra
import Canon.Models.FoundationalLemmas.RegularBimodule.PairsSection
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Doubling
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# The bimodule of a monoid over itself

In sets with the cartesian product a monoid `M`, commutative or not, is a bimodule over itself.
In every such bimodule the pairs multiply by `(a, b) * (a', b') = (a * a', b' * b)` and the pair
`(a, b)` sends `x` to `a * x * b`.

## Main results

* `FoundationalLemmas.exists_regularBimodule_monoid`: the bimodule exists.
* `FoundationalLemmas.exists_pairingTransformation`: the componentwise coCartesian transformation
  of every bimodule of a monoid over itself.
* `FoundationalLemmas.exists_act_mul`: the action and the multiplication of the pairs.
* `FoundationalLemmas.exists_act_ne`: for elements that do not commute the two sides differ.
-/

namespace FoundationalLemmas

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

attribute [local instance] TypeProd.isSymmetricMonoidal_proj isDeltaMonoidal_prodTypes

/-- Along an inert map of intervals a cell of the smaller double other than the middle one
covers exactly one cell of the larger one. -/
theorem existsUnique_covered_double {a b : SimplexCategory} {g : a ⟶ b} (hg : IsInertMap g)
    (d : Fin (2 * a.len + 1)) (hd : (d : ℕ) ≠ a.len) :
    ∃! c : Fin (2 * b.len + 1), ((DeltaN.doubleMap g).toOrderHom d.castSucc : ℕ) ≤ c ∧
      (c : ℕ) + 1 ≤ ((DeltaN.doubleMap g).toOrderHom d.succ : ℕ) := by
  have hdy := d.2
  have := DeltaN.valFn_le g a.len
  have := RegularBimodule.valFn_interval hg _ le_rfl
  simp only [DeltaN.doubleMap_val, Fin.val_castSucc, Fin.val_succ]
  rcases Nat.lt_or_ge (d : ℕ) a.len with hlt | hge
  · have := RegularBimodule.valFn_interval hg (d : ℕ) (by omega)
    have := RegularBimodule.valFn_interval hg ((d : ℕ) + 1) (by omega)
    rw [if_pos (by omega), if_pos (by omega)]
    exact ⟨⟨DeltaN.valFn g d, by omega⟩, ⟨le_rfl, le_of_eq (by dsimp only; omega)⟩,
      fun c hc => Fin.ext (show (c : ℕ) = DeltaN.valFn g d by omega)⟩
  · have := RegularBimodule.valFn_interval hg (2 * a.len + 1 - (d : ℕ)) (by omega)
    have := RegularBimodule.valFn_interval hg (2 * a.len + 1 - ((d : ℕ) + 1)) (by omega)
    rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨⟨2 * b.len + 1 - DeltaN.valFn g (2 * a.len + 1 - d), by omega⟩,
      ⟨le_rfl, le_of_eq (by dsimp only; omega)⟩,
      fun c hc => Fin.ext (show (c : ℕ) = _ by dsimp only; omega)⟩

/-- The cells of the doubles. -/
abbrev doubledCells : (DeltaN.{1} 1)ᵒᵖ ⥤ FinPtd.{1} :=
  DeltaN.double.op ⋙ DeltaN.cut 1

/-- Along a last vertex inclusion every cell of the smaller double comes from exactly one cell of
the larger one. -/
theorem existsUnique_double_of_lastVertex {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (he : NDelta.IsLastVertexEdge (ComposableArrows.mk₁ f))
    (j : Fin (doubledCells.obj y).card) : ∃! i, doubledCells.map f i = some j :=
  DeltaN.existsUnique_cut_map_eq_some_of_isInert (f := DeltaN.double.map f.unop) (fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact RegularBimodule.isInertMap_doubleMap (he.1 0) he.2) j

/-- The middle cell is left out by the pairing followed by the removal of the marked cell. -/
theorem pairing_withoutMarked_middle {y : (DeltaN.{1} 1)ᵒᵖ}
    (d : DeltaN.Cell (DeltaN.double.obj y.unop).shape)
    (hd : (d 0 : ℕ) = (y.unop.shape 0).len) :
    (DeltaN.pairing.{1} ≫ withoutMarked).app y
      (DeltaN.cellEquiv (DeltaN.double.obj y.unop).shape d) = none := by
  let c : DeltaN.Cell (DeltaN.addMarked.obj y.unop).shape := fun k => DeltaN.pairCell
    (y.unop.shape k).len ((DeltaN.cellEquiv (DeltaN.double.obj y.unop).shape).symm
      (DeltaN.cellEquiv (DeltaN.double.obj y.unop).shape d) k)
  change (DeltaN.cut 1).map _ (DeltaN.cellEquiv _ c) = none
  refine (DeltaN.cut_map_eq_none_iff (DeltaN.skipMarked.{1}.app y.unop) c).2 fun e h => ?_
  have hc : (c 0 : ℕ) = (y.unop.shape 0).len := by
    change (DeltaN.pairCell _ (((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ d)) 0) : ℕ) = _
    erw [Equiv.symm_apply_apply]
    change min (d 0 : ℕ) (2 * (y.unop.shape 0).len - (d 0 : ℕ)) = _
    omega
  have h2 : (c 0 : ℕ) + 1 ≤ (e 0 : ℕ) + 1 :=
    (show ((c 0).succ : ℕ) ≤ ((Fin.last ((y.unop.shape 0).len + 1)).succAbove (e 0).succ : ℕ)
      from (h 0).2).trans_eq (by rw [Fin.succAbove_last_apply, Fin.val_castSucc, Fin.val_succ])
  have h3 : (e 0 : ℕ) < (y.unop.shape 0).len := (e 0).2
  omega

/-- Along an inert map every cell of the smaller double that is kept comes from exactly one cell
of the larger one. -/
theorem existsUnique_double_of_inert {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (he : NDelta.IsInertEdge (ComposableArrows.mk₁ f)) (j : Fin (doubledCells.obj y).card)
    (hj : (DeltaN.pairing.{1} ≫ withoutMarked).app y j ≠ none) :
    ∃! i, doubledCells.map f i = some j := by
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv (DeltaN.double.obj y.unop).shape).surjective j
  obtain ⟨v, hv, hu⟩ := existsUnique_covered_double (he 0) (d 0)
    fun hd => hj (pairing_withoutMarked_middle d hd)
  let c : DeltaN.Cell (DeltaN.double.obj x.unop).shape := fun k =>
    ⟨v, v.2.trans_eq (congrArg (fun l => 2 * (x.unop.shape l).len + 1) (Subsingleton.elim 0 k))⟩
  have hiff : ∀ c : DeltaN.Cell (DeltaN.double.obj x.unop).shape,
      doubledCells.map f (DeltaN.cellEquiv (DeltaN.double.obj x.unop).shape c) =
        some (DeltaN.cellEquiv (DeltaN.double.obj y.unop).shape d) ↔ _ := fun c =>
    DeltaN.cut_map_eq_some_iff (DeltaN.double.map f.unop) c d
  refine ⟨DeltaN.cellEquiv _ c, (hiff c).2 fun k => ?_, fun i hi => ?_⟩
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact hv
  · obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv (DeltaN.double.obj x.unop).shape).surjective i
    refine congrArg _ (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact Fin.ext (congrArg Fin.val (hu (c' 0) ((hiff c').1 hi 0)))

variable (M : Type) [Monoid M]

/-- The values of a monoid at the doubles. -/
abbrev doubledFamily : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd :=
  DeltaN.double.op ⋙ monoidFamily M

/-- The pairing of mirrored cells, under the values of a monoid at the doubles. -/
def monoidPairing : doubledFamily M ⋙ TypeProd.index ⟶ DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1 where
  app x := DeltaN.pairing.{1}.app x
  naturality _ _ f := DeltaN.pairing.{1}.naturality f

/-- A monoid has a bimodule over itself whose families with and without the marked entry are the
pushforwards of its values at the doubles along the pairing. -/
theorem exists_regularBimodule_monoid_families :
    ∃ B, IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B ∧
      (B.1 ≫ selfTensored.toOperad prodTypes) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
        nerveMap (pushFamily (doubledFamily M) (monoidPairing M ≫ withoutMarked)) ∧
      (B.1 ≫ selfTensored.source prodTypes) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
        nerveMap (pushFamily (doubledFamily M) (monoidPairing M)) := by
  obtain ⟨S, hmod, hBf, hSf⟩ := RegularBimodule.exists_pairsModule (doubledFamily M)
    (monoidPairing M)
    (fun f he j hj => bijective_fibreMul (M := M) (existsUnique_double_of_inert f he j hj))
    (fun f he j _ => bijective_fibreMul (M := M) (existsUnique_double_of_lastVertex f he j))
  refine ⟨⟨S, hmod⟩, ⟨nerveHomotopy (toPushFamily (doubledFamily M) (monoidPairing M)),
    ?_, ?_, ?_, fun x => ?_⟩, hBf, hSf⟩
  · exact (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ TypeProd.index).trans
      (nerveHomotopy_congr rfl (pushFamily_comp_index _ _) fun _ => HEq.rfl)
  · refine (ι₀_nerveHomotopy _).trans ?_
    exact (congrArg (nerveMap DeltaN.double.{1}.op ≫ ·) (monoidDeltaMap_fst M)).symm
  · exact (ι₁_nerveHomotopy _).trans (hSf.symm.trans (Category.assoc _ _ _))
  · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact Eq.mpr (congrArg (IsCoCartesianEdge TypeProd.proj)
      (component_nerveHomotopy (toPushFamily (doubledFamily M) (monoidPairing M)) x))
      (isCoCartesianEdge_toPushFamily _ _ x)

/-- **Every monoid is a bimodule over itself**, in sets with the cartesian product. -/
theorem exists_regularBimodule_monoid :
    ∃ B, IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B :=
  let ⟨B, h, _⟩ := exists_regularBimodule_monoid_families M
  ⟨B, h⟩

/-- The componentwise coCartesian transformation that a bimodule of a monoid over itself carries:
from the values of the monoid at the doubles to the values of the module, over the pairing. -/
theorem exists_pairingTransformation {B}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) :
    ∃ (S : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd) (η : doubledFamily M ⟶ S),
      nerveMap S = B.1 ≫ selfTensored.source _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
        S ⋙ TypeProd.index = DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1 ∧
        (∀ x, HEq (TypeProd.index.map (η.app x)) (DeltaN.pairing.{1}.app x)) ∧
        ∀ x j, Function.Bijective ((η.app x).map j) := by
  obtain ⟨k, hkq, hk₀, hk₁, hk⟩ := h
  obtain ⟨F, S, η, rfl⟩ := exists_eq_nerveHomotopy k
  obtain rfl : F = doubledFamily M := InfinityCat.NerveCone.nerveMap_injective
    ((ι₀_nerveHomotopy η).symm.trans
    (hk₀.trans (congrArg (nerveMap DeltaN.double.{1}.op ≫ ·) (monoidDeltaMap_fst M))))
  refine ⟨S, η, (ι₁_nerveHomotopy η).symm.trans hk₁, InfinityCat.NerveCone.nerveMap_injective ?_,
    fun x => ?_, fun x => ?_⟩
  · exact ((congrArg (· ≫ TypeProd.proj) (ι₁_nerveHomotopy η)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hkq).trans
        (ι₁_nerveHomotopy DeltaN.pairing.{1}))))
  · have e : nerveHomotopy (Functor.whiskerRight η TypeProd.index) =
        nerveHomotopy DeltaN.pairing.{1} :=
      (nerveHomotopy_comp_nerveMap_eq_whiskerRight η TypeProd.index).symm.trans hkq
    have hx : ComposableArrows.mk₁ ((Functor.whiskerRight η TypeProd.index).app x) =
        ComposableArrows.mk₁ (DeltaN.pairing.{1}.app x) := by
      rw [← component_nerveHomotopy (Functor.whiskerRight η TypeProd.index) x, e,
        component_nerveHomotopy]
    exact Functor.hcongr_hom hx (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  · refine (TypeProd.isCoCartesianEdge_mk₁_iff (η.app x)).1 ?_
    exact Eq.mp (congrArg (IsCoCartesianEdge TypeProd.proj) (component_nerveHomotopy η x))
      (hk (nerveEquiv.symm x))

/-- The inclusion of `[0]` at the first vertex of `[1]`: the action. -/
def actionArrow : op (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌) ⟶ op (DeltaN.of fun _ => ⦋0⦌) :=
  Quiver.Hom.op (X := DeltaN.of.{1} fun _ : Fin 1 => ⦋0⦌) (fun _ => SimplexCategory.δ 1)

/-- The inclusion of `[1]` into `[2]` at the outer vertices: the multiplication of the pairs. -/
def mulArrow : op (DeltaN.of.{1} fun _ : Fin 1 => ⦋2⦌) ⟶ op (DeltaN.of fun _ => ⦋1⦌) :=
  Quiver.Hom.op (X := DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌) (fun _ => SimplexCategory.δ 1)

/-- The double of the action multiplies all three cells. -/
theorem fibreMul_double_actionArrow (w : ℕ → M)
    (c : Fin (doubledCells.obj (op (DeltaN.of fun _ => ⦋0⦌))).card) :
    fibreMul (doubledCells.map actionArrow) c (fun i _ => w i) = w 0 * w 1 * w 2 := by
  have h : ∀ c, (fibreList (doubledCells.map actionArrow) c).map Fin.val = [0, 1, 2] := by
    decide +kernel
  rw [fibreMul, List.map_congr_left (g := fun i => w i.val) fun i hi => dif_pos
    (mem_fibreList.1 hi)]
  rw [show (fun i : Fin _ => w i.val) = w ∘ Fin.val from rfl, ← List.map_map, h c]
  simp [mul_assoc]

/-- The double of the multiplication puts the first two and the last two cells together, each in
their order, and keeps the middle one. -/
theorem fibreMul_double_mulArrow (w : ℕ → M)
    (c : Fin (doubledCells.obj (op (DeltaN.of fun _ => ⦋1⦌))).card) :
    fibreMul (doubledCells.map mulArrow) c (fun i _ => w i) =
      [w 0 * w 1, w 2, w 3 * w 4].getD c 1 := by
  have h : ∀ c, (fibreList (doubledCells.map mulArrow) c).map Fin.val =
      [[0, 1], [2], [3, 4]].getD c [] := by
    decide +kernel
  rw [fibreMul, List.map_congr_left (g := fun i => w i.val) fun i hi => dif_pos
    (mem_fibreList.1 hi)]
  rw [show (fun i : Fin _ => w i.val) = w ∘ Fin.val from rfl, ← List.map_map, h c]
  obtain ⟨n, hn⟩ := c
  change n < 3 at hn
  match n, hn with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp

/-- **The action and the multiplication of the pairs.**  In a bimodule of a monoid over itself
the values `w 0`, `w 2` of the mirrored cells at `[1]` act on the middle one `w 1` by
`w 0 * w 1 * w 2`, and at `[2]` the pairs `(w 0, w 4)` and `(w 1, w 3)` multiply to
`(w 0 * w 1, w 3 * w 4)`: forwards in the first factor and backwards in the second. -/
theorem exists_act_mul {B} (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) :
    ∃ (S : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd) (η : doubledFamily M ⟶ S),
      nerveMap S = B.1 ≫ selfTensored.source _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
        S ⋙ TypeProd.index = DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1 ∧
        (∀ x, HEq (TypeProd.index.map (η.app x)) (DeltaN.pairing.{1}.app x)) ∧
        (∀ x j, Function.Bijective ((η.app x).map j)) ∧
        (∀ (w : ℕ → M) j, (η.app _ ≫ S.map actionArrow).map j (fun i _ => w i) =
          (η.app _).map j fun _ _ => w 0 * w 1 * w 2) ∧
        ∀ (w : ℕ → M) j, (η.app _ ≫ S.map mulArrow).map j (fun i _ => w i) =
          (η.app _).map j fun c _ => [w 0 * w 1, w 2, w 3 * w 4].getD c 1 := by
  obtain ⟨S, η, hS, hI, hi, hb⟩ := exists_pairingTransformation M h
  refine ⟨S, η, hS, hI, hi, hb, fun w j => ?_, fun w j => ?_⟩
  · refine (TypeProd.map_eq_of_eq (η.naturality actionArrow).symm j _).trans ?_
    exact congrArg _ (funext fun c => funext fun _ => fibreMul_double_actionArrow M w c)
  · refine (TypeProd.map_eq_of_eq (η.naturality mulArrow).symm j _).trans ?_
    exact congrArg _ (funext fun c => funext fun _ => fibreMul_double_mulArrow M w c)

/-- A cell that the pairing keeps is kept by a pointed map equal to it up to the identification
of the targets. -/
theorem exists_eq_some_of_heq {a b b' : FinPtd.{1}} (e : b = b') {f : a ⟶ b} {g : a ⟶ b'}
    (h : HEq f g) (c : Fin a.card) (hc : g c ≠ none) : ∃ j, f c = some j := by
  subst e
  cases h
  exact Option.ne_none_iff_exists'.1 hc

/-- **The actions from the two sides differ, and the second factor is opposite.**  In a bimodule
of a monoid over itself the pair `(a, b)` does not send `1` to `b * a`, and the pairs `(1, b)` and
`(1, a)` do not multiply to `(1, b * a)`, when `a * b ≠ b * a`. -/
theorem exists_act_ne {B} (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) {a b : M}
    (hab : a * b ≠ b * a) :
    ∃ (S : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd) (η : doubledFamily M ⟶ S),
      nerveMap S = B.1 ≫ selfTensored.source _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
        (∃ j, (η.app _ ≫ S.map actionArrow).map j (fun i _ => [a, 1, b].getD i 1) ≠
          (η.app _).map j fun _ _ => b * a) ∧
        ∃ j, (η.app _ ≫ S.map mulArrow).map j (fun i _ => [1, 1, 1, a, b].getD i 1) ≠
          (η.app _).map j fun c _ => [1, 1, b * a].getD c 1 := by
  obtain ⟨S, η, hS, hI, hi, hb, hact, hmul⟩ := exists_act_mul M h
  obtain ⟨j₀, hj₀⟩ := exists_eq_some_of_heq
    (CategoryTheory.Functor.congr_obj hI (op (DeltaN.of fun _ => ⦋0⦌))) (hi _) (0 : Fin 1)
    (by exact fun h => Option.some_ne_none _ h)
  obtain ⟨j₁, hj₁⟩ := exists_eq_some_of_heq
    (CategoryTheory.Functor.congr_obj hI (op (DeltaN.of fun _ => ⦋1⦌))) (hi _) (2 : Fin 3)
    (by exact fun h => Option.some_ne_none _ h)
  refine ⟨S, η, hS, ⟨j₀, fun e => hab ?_⟩, ⟨j₁, fun e => hab ?_⟩⟩
  · have e' := congrFun (congrFun ((hb _ j₀).1
      ((hact (fun i => [a, 1, b].getD i 1) j₀).symm.trans e)) (0 : Fin 1)) hj₀
    simpa using e'
  · have e' := congrFun (congrFun ((hb _ j₁).1
      ((hmul (fun i => [1, 1, 1, a, b].getD i 1) j₁).symm.trans e)) (2 : Fin 3)) hj₁
    change a * b = b * a at e'
    exact e'

end FoundationalLemmas
