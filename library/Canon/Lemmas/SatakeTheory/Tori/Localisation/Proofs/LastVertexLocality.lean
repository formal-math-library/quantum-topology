import Canon.Lemmas.InfinityCat.Replacement.Basic
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FirstVertexLocality

/-!
# Locality along the replacement of a contravariant diagram of discrete left fibrations

Let `P` be a contravariant diagram over `K` whose values have unique lifts from the first vertex,
and suppose that for each vertex `y` of `K` the category of the points over `y` has a universal
object.  Then left fibrations are local along the map to `K` from the replacement of `P`: `K` is the
homotopy colimit of `P`.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.

## Main results

* `SatakeTheory.isLocalAlong_desc`: the locality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat InfinityCat.replacement LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {J : Type u} [SmallCategory J]

section Elements

variable {Q : Jᵒᵖ ⥤ Type u} {n m : ℕ}

/-- A chain with compatible elements, as a chain of elements. -/
def elementChain (c : ComposableArrows J n) (x : ∀ i, Q.obj (op (c.obj i)))
    (hx : ∀ {i j} (f : i ⟶ j), Q.map (c.map f).op (x j) = x i) :
    ComposableArrows Q.Elementsᵒᵖ n where
  obj i := op ⟨op (c.obj i), x i⟩
  map f := Quiver.Hom.op ⟨(c.map f).op, hx f⟩
  map_id i := Quiver.Hom.unop_inj
    (CategoryOfElements.ext _ _ _ (congrArg Quiver.Hom.op (c.map_id i)))
  map_comp f g := Quiver.Hom.unop_inj
    (CategoryOfElements.ext _ _ _ (congrArg Quiver.Hom.op (c.map_comp f g)))

/-- The restrictions of an element over the last object are compatible. -/
theorem map_lastElement (c : ComposableArrows J n) (v : Q.obj (op (c.obj (Fin.last n))))
    {i j : Fin (n + 1)} (f : i ⟶ j) : Q.map (c.map f).op
        (Q.map (c.map (homOfLE (Fin.le_last j))).op v) =
      Q.map (c.map (homOfLE (Fin.le_last i))).op v := by
  rw [← Functor.map_comp_apply, ← op_comp, ← c.map_comp]
  rfl

/-- The chain of the restrictions of an element over the last object. -/
def lastElementChain (c : ComposableArrows J n) (v : Q.obj (op (c.obj (Fin.last n)))) :
    ComposableArrows Q.Elementsᵒᵖ n :=
  elementChain c _ (map_lastElement c v)

/-- The chain of a restricted chain is restricted. -/
theorem lastElementChain_whiskerLeft (c : ComposableArrows J n)
    (v : Q.obj (op (c.obj (Fin.last n)))) (θ : Fin (m + 1) →o Fin (n + 1)) :
    lastElementChain (c.whiskerLeft θ.monotone.functor)
        (Q.map (c.map (homOfLE (Fin.le_last (θ (Fin.last m))))).op v) =
      (lastElementChain c v).whiskerLeft θ.monotone.functor := by
  have key : ∀ {d : ComposableArrows J m} {x y : ∀ i, Q.obj (op (d.obj i))}
      (hx : ∀ {i j} (f : i ⟶ j), Q.map (d.map f).op (x j) = x i)
      (hy : ∀ {i j} (f : i ⟶ j), Q.map (d.map f).op (y j) = y i) (_ : x = y),
      elementChain d x hx = elementChain d y hy := by
    rintro d x y hx hy rfl
    rfl
  exact key (map_lastElement _ _) (fun f => map_lastElement c v (θ.monotone.functor.map f))
    (funext fun i => map_lastElement c v _)

end Elements

variable {P : Jᵒᵖ ⥤ SSet.{u}} {K R : SSet.{u}} (ε : P ⟶ (Functor.const Jᵒᵖ).obj K)

section

variable (hd : ∀ i, IsDiscreteLeftFibration (ε.app i))
  (hI : ∀ y : K _⦋0⦌, ∃ i : (fibrePoints ε y).Elements, Nonempty (IsInitial i))
  (ω : R ⟶ K) (H : R ⊗ Δ[1] ⟶ R) (r₀ : R _⦋0⦌) (hH₀ : SSet.ι₀ ≫ H = 𝟙 R)
  (hH₁ : SSet.ι₁ ≫ H = SSet.const r₀)

include hd hI hH₀ hH₁ in
/-- The base change of the replacement along a contracted simplicial set is contractible. -/
theorem isWeakEquivalence_toPoint_baseChange_desc :
    HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (SSet.baseChange.complex ω (desc ε) : SSet.{u})) := by
  let W : SSet.{u} := (SSet.baseChange.complex ω (desc ε) : SSet.{u})
  let L₀ : ∀ {d : SimplexCategoryᵒᵖ} (_ : W.obj d), J := fun {d} w =>
    (show ReplacementSimplex P d.unop from w.1.1).chain.obj (Fin.last d.unop.len)
  let val : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d), (P.obj (op (L₀ w))).obj d := fun {d} w =>
    (show ReplacementSimplex P d.unop from w.1.1).value
  -- the lifts of the paths of the contraction
  have hlift : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d),
      ∃ L : (SSet.stdSimplex.obj d.unop : SSet.{u}) ⊗ Δ[1] ⟶ P.obj (op (L₀ w)),
        SSet.ι₀ ≫ L = SSet.yonedaEquiv.symm (val w) ∧
        L ≫ ε.app _ = SSet.yonedaEquiv.symm w.1.2 ▷ Δ[1] ≫ H ≫ ω := fun {d} w => by
    have h0 : SSet.ι₀ ≫ SSet.yonedaEquiv.symm w.1.2 ▷ Δ[1] ≫ H ≫ ω =
        SSet.yonedaEquiv.symm (val w) ≫ ε.app (op (L₀ w)) := by
      rw [SSet.ι₀_comp_assoc, reassoc_of% hH₀]
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact w.2.symm
    obtain ⟨L, hL, -, hL₀⟩ := (hd (op (L₀ w))).leftFibrations.exists_homotopy_lift
      (⊥ : (SSet.stdSimplex.obj d.unop : SSet.{u}).Subcomplex).ι _
      (fst _ _ ≫ (⊥ : (SSet.stdSimplex.obj d.unop : SSet.{u}).Subcomplex).ι ≫
        SSet.yonedaEquiv.symm (val w)) _
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) h0.symm
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
    exact ⟨L, hL₀, hL⟩
  choose L hL₀ hLa using @hlift
  let z : ∀ d : SimplexCategoryᵒᵖ, (SSet.stdSimplex.obj d.unop : SSet.{u}).obj d := fun d =>
    SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let zp : ∀ (d : SimplexCategoryᵒᵖ), (Δ[1] : SSet.{u}).obj d →
      ((SSet.stdSimplex.obj d.unop : SSet.{u}) ⊗ Δ[1]).obj d := fun d φ => ⟨z d, φ⟩
  let tr : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : W.obj d),
      P.obj (op (L₀ w)) ⟶ P.obj (op (L₀ (W.map θ w))) := fun θ w => P.map
    ((show ReplacementSimplex P _ from w.1.1).chain.map
      (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))).op
  have htr : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : W.obj d),
      tr θ w ≫ ε.app _ = ε.app _ := fun θ w => (ε.naturality _).trans (Category.comp_id _)
  have hnat : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : W.obj d),
      L (W.map θ w) = SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ L w ≫ tr θ w := by
    intro d d' θ w
    refine homotopy_ext (hd _) ?_ ?_
    · exact (hL₀ _).trans (((SSet.ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hL₀ w)))).trans
          (map_yonedaEquiv_symm_comp θ.unop (val w) _))).symm)
    · have hr : SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm w.1.2 =
          SSet.yonedaEquiv.symm (R.map θ w.1.2) :=
        (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans
          (map_yonedaEquiv_symm_comp θ.unop w.1.2 (𝟙 R))
      refine (hLa _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ ·)
        ((Category.assoc _ _ _).trans
          ((congrArg (L w ≫ ·) (htr θ w)).trans (hLa w)))).trans ?_)
      exact (comp_whiskerRight_assoc _ _ _ _).symm.trans
        (congrArg (fun q => q ▷ Δ[1] ≫ H ≫ ω) hr)
  -- the homotopy
  let M : W ⊗ Δ[1] ⟶ W :=
    { app := fun d => ↾fun p => ⟨(({ chain := (show ReplacementSimplex P d.unop from p.1.1.1).chain
                                     value := (L p.1).app d (zp d p.2) } :
          ReplacementSimplex P d.unop), H.app d (p.1.1.2, p.2)), by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hLa p.1) d) (zp d p.2)).trans ?_
        exact congrArg (fun r => ω.app d (H.app d (r, p.2)))
          (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _ |>.trans (R.map_id_apply _ _))⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
        · refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
          change (L (W.map θ p.1)).app d' (zp d' _) = (tr θ p.1).app d'
            ((P.obj _).map θ ((L p.1).app d _))
          rw [hnat θ p.1]
          refine congrArg ((tr θ p.1).app d') ?_
          refine Eq.trans ?_ (NatTrans.naturality_apply (L p.1) θ (zp d p.2))
          refine congrArg ((L p.1).app d') (Prod.ext ?_ rfl)
          exact SSet.stdSimplex.objEquiv.injective
            (show 𝟙 d'.unop ≫ θ.unop = θ.unop ≫ 𝟙 d.unop by simp)
        · exact NatTrans.naturality_apply H θ (⟨p.1.1.2, p.2⟩ : (R ⊗ Δ[1] : SSet.{u}).obj d) }
  have hM₀ : SSet.ι₀ ≫ M = 𝟙 W := by
    ext d w
    refine Subtype.ext (Prod.ext (ReplacementSimplex.ext rfl (heq_of_eq ?_)) ?_)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hL₀ w) d) (z d)).trans ?_
      exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (Functor.map_id_apply _ _ _)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) w.1.2
  -- its end lies over one vertex and factors through the points over it
  let y₀ := ω.app _ r₀
  let Q := fibrePoints ε y₀
  let e : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d), (P.obj (op (L₀ w))).obj d :=
    fun {d} w => (SSet.ι₁ ≫ L w).app d (z d)
  have hea : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d),
      (ε.app _).app d (e w) = K.map (d.unop.const ⦋0⦌ 0).op y₀ := fun {d} w => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hLa w) d) _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply ω (d.unop.const ⦋0⦌ 0).op r₀)
    exact congrArg (ω.app d) ((ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) _).trans rfl)
  let v : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d), Q.obj (op (L₀ w)) := fun {d} w =>
    ⟨vertexOf (e w) 0, by
      rw [← vertexOf_app, hea]
      exact vertexOf_map_const d.unop y₀ 0⟩
  have hev : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d),
      e w = (P.obj _).map (d.unop.const ⦋0⦌ 0).op (v w).1 := fun {d} w => by
    refine (hd _).simplex_ext ?_ ?_
    · rw [NatTrans.naturality_apply, (v w).2, hea]
      rfl
    · exact (vertexOf_map_const d.unop (v w).1 0).symm
  let ψ : nerve Q.Elementsᵒᵖ ⟶ W :=
    { app := fun d => ↾fun c => ⟨(({ chain := c ⋙ (CategoryOfElements.π Q).leftOp
                                     value := (P.obj _).map (d.unop.const ⦋0⦌ 0).op
                                       (c.obj (Fin.last d.unop.len)).unop.2.1 } :
          ReplacementSimplex P d.unop), R.map (d.unop.const ⦋0⦌ 0).op r₀), by
        refine (NatTrans.naturality_apply (ε.app _) _ _).trans ?_
        exact (congrArg (K.map (d.unop.const ⦋0⦌ 0).op)
          (c.obj (Fin.last d.unop.len)).unop.2.2).trans (NatTrans.naturality_apply ω _ r₀).symm⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun c => Subtype.ext (Prod.ext ?_ ?_)
        · refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
          let f := c.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last d'.unop.len))))
          change (P.obj _).map _ (c.obj (θ.unop.toOrderHom (Fin.last d'.unop.len))).unop.2.1 =
            (P.map f.unop.1).app d' ((P.obj _).map θ ((P.obj _).map _
              (c.obj (Fin.last d.unop.len)).unop.2.1))
          rw [← Functor.map_comp_apply, NatTrans.naturality_apply]
          exact congrArg₂ (fun g x => (P.obj _).map g x) (Quiver.Hom.unop_inj rfl)
            (congrArg Subtype.val f.unop.2).symm
        · change R.map _ r₀ = R.map θ (R.map _ r₀)
          rw [← Functor.map_comp_apply]
          rfl }
  let ρ : W ⟶ nerve Q.Elementsᵒᵖ :=
    { app := fun d => ↾fun w =>
        lastElementChain (show ReplacementSimplex P d.unop from w.1.1).chain (v w)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        refine Eq.trans (congrArg (lastElementChain _) (Subtype.ext ?_))
          (lastElementChain_whiskerLeft _ (v w) θ.unop.toOrderHom)
        have hz : (SSet.stdSimplex.map θ.unop).app d' (z d') =
            (SSet.stdSimplex.obj d.unop : SSet.{u}).map θ (z d) :=
          SSet.stdSimplex.objEquiv.injective
            (show 𝟙 d'.unop ≫ θ.unop = θ.unop ≫ 𝟙 d.unop by simp)
        have hA : e (W.map θ w) = (tr θ w).app d' ((P.obj _).map θ (e w)) := by
          refine (congrArg (fun G => (SSet.ι₁ ≫ G).app d' (z d')) (hnat θ w)).trans ?_
          refine congrArg ((tr θ w).app d') ?_
          exact (congrArg (fun t => (SSet.ι₁ ≫ L w).app d' t) hz).trans
            (NatTrans.naturality_apply (SSet.ι₁ ≫ L w) θ (z d))
        change vertexOf (e (W.map θ w)) 0 = (tr θ w).app _ (v w).1
        refine (congrArg (vertexOf · 0) hA).trans ((vertexOf_app _ _ _).trans ?_)
        refine congrArg ((tr θ w).app (op ⦋0⦌)) ?_
        refine (congrArg (fun t => vertexOf ((P.obj _).map θ t) 0) (hev w)).trans ?_
        refine Eq.trans (congrArg (vertexOf · 0) ((Functor.map_comp_apply _ _ _ _).symm.trans ?_))
          (vertexOf_map_const d'.unop (v w).1 0)
        exact congrArg (fun g => (P.obj _).map g (v w).1)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
  have hM₁ : SSet.ι₁ ≫ M = ρ ≫ ψ := by
    ext d w
    refine Subtype.ext (Prod.ext (ReplacementSimplex.ext rfl (heq_of_eq ?_)) ?_)
    · refine (hev w).trans ?_
      exact congrArg (fun t : Q.obj (op (L₀ w)) => (P.obj _).map (d.unop.const ⦋0⦌ 0).op t.1)
        ((congrArg (fun g => Q.map (Quiver.Hom.op g) (v w)) ((show ReplacementSimplex P d.unop from
          w.1.1).chain.map_id _)).trans (Functor.map_id_apply Q (op (L₀ w)) (v w))).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) w.1.2).trans rfl
  obtain ⟨i, ⟨hi⟩⟩ := hI y₀
  let α : 𝟭 Q.Elementsᵒᵖ ⟶ (Functor.const Q.Elementsᵒᵖ).obj (op i) :=
    { app := fun j => (hi.to j.unop).op
      naturality := fun _ _ _ => Quiver.Hom.unop_inj (hi.hom_ext _ _) }
  refine isWeakEquivalence_toPoint_of_mk_eq (ψ.app _ (nerveEquiv.symm (op i))) ?_
  have hN : HigherCat.HomotopyClass.mk (ρ ≫ ψ) =
      HigherCat.HomotopyClass.mk (SSet.const (ψ.app _ (nerveEquiv.symm (op i))) : W ⟶ W) := by
    refine mk_eq_of_cylinder (ρ ▷ Δ[1] ≫ HigherCat.nerveHomotopyMap α ≫ ψ) ?_ ?_
    · rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, HigherCat.nerveHomotopyMap_ι₀]
      rfl
    · rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, HigherCat.nerveHomotopyMap_ι₁]
      have : nerveMap ((Functor.const Q.Elementsᵒᵖ).obj (op i)) =
          SSet.const (nerveEquiv.symm (op i) : (nerve Q.Elementsᵒᵖ) _⦋0⦌) := by
        ext d c
        rfl
      refine (congrArg (fun m => ρ ≫ m ≫ ψ) this).trans ?_
      exact (congrArg (ρ ≫ ·) (SSet.const_comp _ _)).trans (SSet.comp_const _ _)
  exact hN.symm.trans (mk_eq_of_cylinder M hM₀ hM₁).symm

end

/-- The base change of the identity along a contracted simplicial set is contractible. -/
theorem isWeakEquivalence_toPoint_baseChange_id (ω : R ⟶ K) (H : R ⊗ Δ[1] ⟶ R) (r₀ : R _⦋0⦌)
    (hH₀ : SSet.ι₀ ≫ H = 𝟙 R) (hH₁ : SSet.ι₁ ≫ H = SSet.const r₀) :
    HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (SSet.baseChange.complex ω (𝟙 K) : SSet.{u})) := by
  let V : SSet.{u} := (SSet.baseChange.complex ω (𝟙 K) : SSet.{u})
  let M : V ⊗ Δ[1] ⟶ V := SSet.Subcomplex.lift
    (lift ((SSet.baseChange.complex ω (𝟙 K)).ι ▷ Δ[1] ≫ (snd K _) ▷ Δ[1] ≫ H ≫ ω)
      ((SSet.baseChange.complex ω (𝟙 K)).ι ▷ Δ[1] ≫ (snd K _) ▷ Δ[1] ≫ H))
    (by rintro d _ ⟨x, rfl⟩; rfl)
  refine isWeakEquivalence_toPoint_of_mk_eq ⟨(ω.app _ r₀, r₀), rfl⟩
    (mk_eq_of_cylinder M ?_ ?_).symm
  · ext d x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (ω.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) x.1.2)).trans x.2.symm
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) x.1.2
  · ext d x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (ω.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) x.1.2)).trans
          (NatTrans.naturality_apply ω _ _)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) x.1.2

/-- **Left fibrations are local along the replacement of a diagram of discrete left fibrations**
whose points over each vertex have a universal object. -/
theorem isLocalAlong_desc [SSet.Quasicategory K] (hd : ∀ i, IsDiscreteLeftFibration (ε.app i))
    (hI : ∀ y : K _⦋0⦌, ∃ i : (fibrePoints ε y).Elements, Nonempty (IsInitial i))
    {B : SSet.{u}} (w : K ⟶ B) {W : Over B} (hW : SSet.leftFibrations W.hom) :
    SSet.IsLocalAlong (Over.homMk (desc ε) rfl : Over.mk (desc ε ≫ w) ⟶ Over.mk w) W := by
  refine isLocalAlong_of_isWeakEquivalence_baseChange _ (q := 𝟙 K)
    (show SSet.leftFibrations (𝟙 K) from MorphismProperty.rlp_of_isIso _ (𝟙 K)) (fun y => ?_) hW
  have h₀ : SSet.ι₀ ≫ SSet.overVertex.collapse y = 𝟙 _ := altSliceOver.ι₀_collapse y
  have h₁ : SSet.ι₁ ≫ SSet.overVertex.collapse y = SSet.const (SSet.overVertex.idVertex y) :=
    altSliceOver.ι₁_collapse y
  refine (isWeakEquivalence_toPoint_baseChange_id (SSet.overVertex.forget y) _ _ h₀
    h₁).of_comp_right ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.stdSimplex.isTerminalObj₀.from _)]
  exact isWeakEquivalence_toPoint_baseChange_desc ε hd hI (SSet.overVertex.forget y) _ _ h₀ h₁

end SatakeTheory

end
