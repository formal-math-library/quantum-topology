/-
The degree of the value of a ribbon diagram in a graded ribbon category.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutOrder
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.Tangle.Coloured.ValueGrading

/-!
# The degree of the value of a ribbon diagram

In a graded ribbon category the value of a diagram has as degree the sum of the degrees of the
colours of its coupons: the cut diagram has a value of degree zero, the plug of a coupon has the
degree of its colour, and the marks of a presentation are coloured by identities.

## Main results

* `RibbonGraphB.Diagram.presentedVal_mem`: the degree of the value of a diagram.
-/

open CategoryTheory MonoidalCategory Set Autonomous Relation

universe w v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {M : Type w} [AddCommMonoid M] {P : M → MorphismProperty V} (h : IsRibbonGrading θ P)

include h

omit [MonoidalPreadditive V] in
/-- The comparisons of list tensor products have degree zero. -/
theorem appIso_mem {L : Type*} (o : L → V) : ∀ a r : List L,
    P 0 (appIso o a r).hom ∧ P 0 (appIso o a r).inv
  | [], _ => ⟨(h.leftUnitor _).2, (h.leftUnitor _).1⟩
  | _ :: a, r => ⟨h.comp_zero_left (h.whiskerLeft_mem _ (appIso_mem o a r).1)
        (h.associator _ _ _).2,
      h.comp_zero_left (h.associator _ _ _).1 (h.whiskerLeft_mem _ (appIso_mem o a r).2)⟩

omit [MonoidalPreadditive V] in
/-- The comparisons of the two products of a list have degree zero. -/
theorem tensorListIso_mem {L : Type*} (o : L → V) : ∀ l : List L,
    P 0 (tensorListIso o l).hom ∧ P 0 (tensorListIso o l).inv
  | [] => ⟨h.id_mem _, h.id_mem _⟩
  | x :: l => by
    have hc : P 0 (tensorListCons (o x) (l.map o)).hom ∧ P 0 (tensorListCons (o x) (l.map o)).inv := by
      cases l with
      | nil => exact ⟨(h.rightUnitor _).2, (h.rightUnitor _).1⟩
      | cons y l => exact ⟨h.id_mem _, h.id_mem _⟩
    exact ⟨h.comp_zero_left hc.1 (h.whiskerLeft_mem _ (tensorListIso_mem o l).1),
      h.comp_zero_left (h.whiskerLeft_mem _ (tensorListIso_mem o l).2) hc.2⟩

omit [MonoidalPreadditive V] in
/-- Transports along equalities of lists have degree zero. -/
theorem castIso_mem {L : Type*} (o : L → V) {a b : List L} (e : a = b) :
    P 0 (castIso o e).hom ∧ P 0 (castIso o e).inv :=
  ⟨h.eqToHom_mem (congrArg (listObj o) e), h.eqToHom_mem (congrArg (listObj o) e).symm⟩

omit [MonoidalPreadditive V] in
/-- The comparisons of the evaluation of a boundary with its word have degree zero. -/
theorem evalObjIso_mem (A : Boundary V) :
    P 0 A.evalObjIso.hom ∧ P 0 A.evalObjIso.inv :=
  ⟨h.comp_zero_left (h.eqToHom_mem (congrArg tensorList A.map_ptObj_pointList))
      (tensorListIso_mem h _ _).1,
    h.comp_zero_left (tensorListIso_mem h _ _).2
      (h.eqToHom_mem (congrArg tensorList A.map_ptObj_pointList).symm)⟩

omit [MonoidalPreadditive V] in
/-- The pairing of a reversed word with the opposite word has degree zero. -/
theorem wordPairing_mem : ∀ w : List (V × Bool), P 0 (wordPairing θ w).coevaluation'
  | [] => by
    change P 0 (ρ_ (𝟙_ V)).inv
    exact (h.rightUnitor _).2
  | x :: w => by
    have hx : P 0 (listObjReverseCons x w).inv :=
      h.comp_zero_left (h.comp_zero_left (h.whiskerLeft_mem _ (h.rightUnitor _).2)
        (appIso_mem h _ _ _).2) (castIso_mem h _ List.reverse_cons).2
    let p := wordPairing θ w
    let q := letterPairing θ x
    change P 0 (@ExactPairing.coevaluation V _ _ _ _
      (@ExactPairing.tensor V _ _ (listObj signedObj w.reverse) (signedObj x)
        (listObj signedObj (flipWord w)) (signedObj (x.1, !x.2)) p q) ≫
      (listObjReverseCons x w).inv ▷ _)
    rw [@ExactPairing.tensor_coevaluation V _ _ _ _ _ _ p q]
    have hp : P 0 p.coevaluation' := wordPairing_mem w
    have hq : P 0 q.coevaluation' := (h.valuation_pairing_mem x.1 x.2).1
    refine h.comp_zero_left ?_ (h.whiskerRight_mem hx _)
    simp [monoidalComp]
    exact h.comp_zero_left hp (h.comp_zero_left (h.whiskerLeft_mem _ (h.leftUnitor _).2)
      (h.comp_zero_left (h.whiskerLeft_mem _ (h.whiskerRight_mem hq _))
        (h.comp_zero_left (h.whiskerLeft_mem _ (h.associator _ _ _).1)
          (h.associator _ _ _).2)))

namespace Diagram

variable {A B : Boundary V}

omit h in
omit [Preadditive V] [MonoidalCategory V] [MonoidalPreadditive V] [BraidedCategory V]
  [RightRigidCategory V] in
/-- A class of morphisms is a class of arrows. -/
theorem mem_of_arrow_eq {Q : MorphismProperty V} {X Y X' Y' : V} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : Arrow.mk f = Arrow.mk g) (hg : Q g) : Q f := by
  obtain ⟨rfl, rfl, rfl⟩ := (Arrow.mk_eq_mk_iff _ _).1 e
  simpa using hg

omit [MonoidalPreadditive V] in
/-- The plug of a coupon has the degree of its colour. -/
theorem plug_mem (D : Diagram A B) (c : Fin D.graph.coupons) {a : M}
    (hc : P a (D.colouring.coupon c)) : P a (D.plug θ c) :=
  h.comp_zero_left (wordPairing_mem h _) (h.comp_zero_right (h.whiskerLeft_mem _
    (h.comp_zero_left (tensorListIso_mem h _ _).2 (h.comp_zero_left (h.eqToHom_mem _)
      (h.comp_zero_right hc (h.comp_zero_left (h.eqToHom_mem _) (tensorListIso_mem h _ _).1)))))
    (appIso_mem h _ _ _).2)

omit [MonoidalPreadditive V] in
/-- The tensor product of the plugs of a list of coupons has the sum of their degrees. -/
theorem plugs_mem (D : Diagram A B) {k : Fin D.graph.coupons → M}
    {p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)} (hp : ∀ c, P (k c) (p c)) :
    ∀ σ : List (Fin D.graph.coupons), P (σ.map k).sum (D.plugs p σ)
  | [] => h.id_mem _
  | c :: σ => h.comp_zero_left (h.leftUnitor _).2
      (h.comp_zero_right (h.tensor (hp c) (plugs_mem D hp σ)) (appIso_mem h _ _ _).2)

/-- **The degree of the value of a diagram cut along tails.** -/
theorem val_mem (hθ : TensorCat.IsRibbon θ) (D : Diagram A B) (hA : A.IsCentred)
    (hB : B.IsCentred) (k : Fin D.graph.coupons → M)
    (hk : ∀ c, P (k c) (D.colouring.coupon c)) : P (∑ c, k c) (D.val hθ hA hB) := by
  classical
  unfold Diagram.val
  split_ifs with hX
  swap
  · exact h.zero _ _ _
  generalize Classical.choice hX = X
  have hsum : (X.order.map k).sum = ∑ c, k c := by
    rw [← List.sum_toFinset k X.order_nodup]
    exact Finset.sum_congr (Finset.eq_univ_iff_forall.2 fun c =>
      List.mem_toFinset.2 (X.isFootOrder.1 c)) fun _ _ => rfl
  refine h.comp_zero_right ?_ (h.comp_zero_left (evalObjIso_mem h _).1
    (h.comp_zero_left (h.cval_mem hθ _ _ _) (evalObjIso_mem h _).2))
  refine h.comp_zero_left (evalObjIso_mem h _).1 (h.comp_zero_left (h.rightUnitor _).2 ?_)
  rw [← hsum]
  exact h.comp_zero_right (h.whiskerLeft_mem _ (plugs_mem h D (fun c => plug_mem h D c (hk c)) _))
    (h.comp_zero_left (appIso_mem h _ _ _).2 (h.comp_zero_left
      (castIso_mem h _ X.colWord_bottom.symm).1 (evalObjIso_mem h _).2))

/-- **The degree of the value of a diagram with closed ribbons.**  For a degree `k` of arrows
that vanishes on identities, the value has the sum of the degrees of the colours of the coupons,
provided each colour has its degree. -/
theorem presentedVal_mem (hθ : TensorCat.IsRibbon θ) (k : Arrow V → M)
    (hk0 : ∀ Z : V, k (Arrow.mk (𝟙 Z)) = 0) (D : Diagram A B) (hA : A.IsCentred)
    (hB : B.IsCentred) (hD : ∀ c, P (k (Arrow.mk (D.colouring.coupon c))) (D.colouring.coupon c)) :
    P (∑ c, k (Arrow.mk (D.colouring.coupon c))) (D.presentedVal hθ hA hB) := by
  classical
  unfold Diagram.presentedVal
  obtain ⟨-, hW⟩ := Classical.choose_spec D.exists_presents
  generalize Classical.choose D.exists_presents = W at hW ⊢
  have hfin : ∀ E : Diagram A B, E.couponFigure.Finite := fun E => finite_range _
  have htot : ∀ E : Diagram A B,
      ∑ c, k (Arrow.mk (E.colouring.coupon c)) = ∑ x ∈ (hfin E).toFinset, k x.2 := by
    intro E
    refine Finset.sum_bij (fun c _ => (unitSquare.domRestrict (E.plaque c),
      Arrow.mk (E.colouring.coupon c))) (fun c _ => (hfin E).mem_toFinset.2 ⟨c, rfl⟩)
      (fun c _ c' _ e => ?_) (fun x hx => ?_) fun _ _ => rfl
    · have hq : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
      exact (E.plaque_injective c c' _ _ hq hq (congrFun (congrArg Prod.fst e) ⟨_, hq⟩)).1
    · obtain ⟨c, rfl⟩ := (hfin E).mem_toFinset.1 hx
      exact ⟨c, Finset.mem_univ _, rfl⟩
  suffices key : ∀ {E : Diagram A B}, ReflTransGen (ErasesIn univ) W E →
      (∀ c, P (k (Arrow.mk (E.colouring.coupon c))) (E.colouring.coupon c)) →
      P (∑ c, k (Arrow.mk (E.colouring.coupon c))) (W.val hθ hA hB) from key hW hD
  intro E hE
  induction hE with
  | refl => exact fun hW' => val_mem h hθ W hA hB _ hW'
  | @tail Y Z hWY hYZ ih =>
    intro hZ
    obtain ⟨c, x₀, x₁, hm, -⟩ := hYZ
    obtain ⟨Z₀, hc⟩ := hm.mark.identity
    set x := (unitSquare.domRestrict (Y.plaque c), Arrow.mk (Y.colouring.coupon c)) with hx
    have hZY : Z.couponFigure = Y.couponFigure \ {x} := hm.coupons
    have hY : ∀ c', P (k (Arrow.mk (Y.colouring.coupon c'))) (Y.colouring.coupon c') := by
      intro c'
      by_cases he : (unitSquare.domRestrict (Y.plaque c'), Arrow.mk (Y.colouring.coupon c')) = x
      · rw [show k (Arrow.mk (Y.colouring.coupon c')) = 0 by
          rw [show Arrow.mk (Y.colouring.coupon c') = _ from congrArg Prod.snd he, hx, hc, hk0]]
        exact mem_of_arrow_eq ((congrArg Prod.snd he).trans hc) (h.id_mem Z₀)
      · obtain ⟨d, hd⟩ : (unitSquare.domRestrict (Y.plaque c'),
            Arrow.mk (Y.colouring.coupon c')) ∈ Z.couponFigure := hZY ▸ ⟨⟨c', rfl⟩, he⟩
        have e : Arrow.mk (Z.colouring.coupon d) = Arrow.mk (Y.colouring.coupon c') :=
          congrArg Prod.snd hd
        exact mem_of_arrow_eq e.symm (e ▸ hZ d)
    have hsum : ∑ c', k (Arrow.mk (Y.colouring.coupon c')) =
        ∑ d, k (Arrow.mk (Z.colouring.coupon d)) := by
      have hins : (hfin Y).toFinset = insert x (hfin Z).toFinset := by
        ext y
        simp only [Finset.mem_insert, Set.Finite.mem_toFinset, hZY, mem_sdiff, mem_singleton_iff]
        refine ⟨fun hy => (em (y = x)).imp_right fun hne => ⟨hy, hne⟩, ?_⟩
        rintro (rfl | ⟨hy, -⟩)
        · exact ⟨c, rfl⟩
        · exact hy
      rw [htot, htot, hins, Finset.sum_insert (by simp [hZY])]
      rw [hx, hc, hk0, zero_add]
    exact hsum ▸ ih hY

end Diagram

end RibbonGraphB
