import Canon.Lemmas.InfinityCat.Monadicity.MonadUnit
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.LastVertexEdges
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Proofs.BarTermsFree

/-!
# The underlying objects of bar terms

A term of the bar resolution of a module `m` over a monad `T` is the push of a value of `m` along
an inclusion of the first vertex, so its underlying object is a composite of the endofunctors of
`T` at an interval, each equivalent to `T`, applied to an object equivalent to that of `m`.  Hence
a class of objects closed under equivalences and under `T` that contains the object of `m`
contains those of all terms (compare Lurie, *Higher algebra*, Example 4.7.2.7).

## Main results

* `InfinityCat.Monadicity.monadModulesForget_barTerm_mem`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.Monadicity

open _root_.InfinityCat _root_.InfinityCat.Monadicity
open BarWedge
open Export (RelativeNerveSimplex relativeNerve)

variable {C : SSet.{u}} {Y : Set (C _⦋0⦌)}

/-- A product of endofunctors preserves a class that its factors preserve. -/
theorem eval_prod_mem (L : List (EndofunctorSimplex C (op ⦋0⦌)))
    (hL : ∀ U ∈ L, ∀ x ∈ Y, U.eval x ∈ Y) {x : C _⦋0⦌} (hx : x ∈ Y) : L.prod.eval x ∈ Y := by
  induction L with
  | nil => exact hx
  | cons U L ih =>
    rw [List.prod_cons]
    exact hL U List.mem_cons_self _ (ih fun V hV => hL V (List.mem_cons_of_mem _ hV))

/-- An ordered product over an interval preserves a class that the entries preserve. -/
theorem eval_segProd_mem {n : ℕ} (U : Fin n → EndofunctorSimplex C (op ⦋0⦌))
    (hU : ∀ i, ∀ x ∈ Y, (U i).eval x ∈ Y) (a b : ℕ) {x : C _⦋0⦌} (hx : x ∈ Y) :
    (MonoidNerve.segProd U a b).eval x ∈ Y := by
  refine eval_prod_mem _ (fun V hV => ?_) hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hV
  split
  · exact hU _
  · exact fun x hx => hx

variable (hiso : ∀ {a b : C _⦋0⦌} (e : Edge a b), C.IsInvertibleEdge e.edge → (a ∈ Y ↔ b ∈ Y))

include hiso

/-- An edge of the action with invertible marked entry moves a class preserved by the endofunctors
at its source to itself. -/
theorem markedEntry_target_mem (s : (evaluationTotal C) _⦋1⦌)
    (hs : C.IsInvertibleEdge (markedEntry (k := op ⦋1⦌) s))
    (hU : ∀ i, ∀ x ∈ Y, ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from
      (evaluationAction C).app _ ((evaluationTotal C).δ 1 s)).family ⦋0⦌ (𝟙 _) i).eval x ∈ Y)
    (hsrc : markedEntry (k := op ⦋0⦌) ((evaluationTotal C).δ 1 s) ∈ Y) :
    markedEntry (k := op ⦋0⦌) ((evaluationTotal C).δ 0 s) ∈ Y := by
  let t : RelativeNerveSimplex (evaluationDiagram C) ⦋1⦌ := s
  have key : ∀ θ : ⦋0⦌ ⟶ ⦋1⦌, θ = SimplexCategory.δ 1 →
      (∀ i, ∀ x ∈ Y, ((t.family ⦋0⦌ θ).1 i).eval x ∈ Y) →
      ∀ i, ∀ x ∈ Y, ((t.family ⦋0⦌ (SimplexCategory.δ 1)).1 i).eval x ∈ Y := by
    rintro θ rfl h
    exact h
  have h₁ : C.δ 1 (markedEntry (k := op ⦋1⦌) s) ∈ Y := by
    have key₂ : ∀ θ : ⦋0⦌ ⟶ ⦋1⦌, θ = SimplexCategory.δ 1 →
        ∀ le : θ.toOrderHom (Fin.last 0) ≤ Fin.last 1,
        ((endofunctorMarkedMap C (SmallDeltaOp.vertexMap (t.chain.map (homOfLE le)))).app (op ⦋0⦌)
          (t.family ⦋0⦌ θ)).2 ∈ Y := by
      rintro θ rfl le
      refine eval_segProd_mem _ ?_ _ _ ?_
      · exact key _ (Category.id_comp _) hU
      · exact (markedEntry_map (SimplexCategory.δ 1) t) ▸ hsrc
    have h := congrArg Prod.snd (t.compat ⦋1⦌ ⦋0⦌ (SimplexCategory.δ (1 : Fin 2)) (𝟙 _))
    exact Eq.mp (congrArg (· ∈ Y) h) (key₂ _ (Category.comp_id _) _)
  have h₀ : C.δ 0 (markedEntry (k := op ⦋1⦌) s) =
      markedEntry (k := op ⦋0⦌) ((evaluationTotal C).δ 0 s) :=
    (map_markedEntry_of_full (SimplexCategory.δ (0 : Fin 2)) t
      (congrArg (fun g => (SmallDeltaOp.vertexMap g (Fin.last _) : ℕ))
        (t.chain.map_id (Fin.last 1)))).trans (markedEntry_map _ _).symm
  exact Eq.mp (congrArg (· ∈ Y) h₀) ((hiso (Edge.mk' _) hs).1 h₁)

variable [Quasicategory C] {T : (monads C) _⦋0⦌}
  (hT : ∀ x ∈ Y, (monadEndofunctor C T).app _ x ∈ Y)

include hT

/-- The endofunctors of a monad at an interval preserve a class closed under the monad. -/
theorem eval_monadSection_mem (v : (NDelta.{u} 1) _⦋0⦌)
    (i : Fin ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from
      (monadSection T).app _ v).chain.obj (Fin.last 0)).len) {x : C _⦋0⦌} (hx : x ∈ Y) :
    ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from
      (monadSection T).app _ v).family ⦋0⦌ (𝟙 _) i).eval x ∈ Y := by
  have hb : monadSection T ≫ Export.relativeNerve.proj (compositionDiagram C) = toSmallNerve :=
    (monadSection_proj T).trans rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Monadicity.Family toSmallNerve.{u} (compositionDiagram C),
      φ.toHom = monadSection T := ⟨_, Family.toHom_ofHom _ hb⟩
  have key : ∀ t : RelativeNerveSimplex (compositionDiagram C) ⦋0⦌, φ.simplex v = t →
      (∀ j, ((φ.simplex v).family ⦋0⦌ (𝟙 _) j).eval x ∈ Y) →
      ∀ j, (t.family ⦋0⦌ (𝟙 _) j).eval x ∈ Y := by
    rintro t rfl h
    exact h
  refine key _ (congrArg (fun G : NDelta.{u} 1 ⟶ compositionTotal C => G.app _ v) hφ)
    (fun j => ?_) i
  rw [φ.family_simplex v]
  -- the inclusion of the `j`-th interval
  obtain ⟨X, rfl⟩ := (nerveEquiv (C := (DeltaN.{u} 1)ᵒᵖ)).symm.surjective v
  let n := (X.unop.shape 0).len
  let cell : X ⟶ op (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :=
    (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ X.unop from fun l =>
      SimplexCategory.mkOfSucc (Fin.cast (congrArg (fun l => (X.unop.shape l).len)
        (Subsingleton.elim 0 l)) j)).op
  let a : (NDelta.{u} 1) _⦋1⦌ := ComposableArrows.mk₁ cell
  have ha : NDelta.IsInertEdge a := by
    intro l
    obtain rfl := Subsingleton.elim l 0
    intro p
    fin_cases p <;> rfl
  have a₁ : (NDelta.{u} 1).δ 1 a = nerveEquiv.symm X := ComposableArrows.ext₀ rfl
  have key₁ : ∀ v v' : (NDelta.{u} 1) _⦋0⦌, v = v' →
      ∀ (j : Fin (lastObj toSmallNerve.{u} v').len) (j' : Fin (lastObj toSmallNerve.{u} v).len),
        (j : ℕ) = j' → (φ.val ⦋0⦌ v j').eval x ∈ Y → (φ.val ⦋0⦌ v' j).eval x ∈ Y := by
    rintro v _ rfl j j' hj h
    rwa [Fin.ext hj]
  refine key₁ _ _ a₁ j j rfl ?_
  have a₀ : (NDelta.{u} 1).δ 0 a = NDelta.corolla 1 := ComposableArrows.ext₀ rfl
  -- the edge of endofunctors over it
  let E : EndofunctorSimplex C (op ⦋1⦌) := φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩
  have h₁ : EndofunctorSimplex.restrict (SimplexCategory.δ (1 : Fin 2)).op E =
      φ.val ⦋0⦌ ((NDelta.{u} 1).δ 1 a) j := by
    have h := congrFun (φ.compat (SimplexCategory.δ (1 : Fin 2)) a) ⟨0, Nat.one_pos⟩
    refine h.symm.trans ?_
    exact barMap_cell (φ.val ⦋0⦌ ((NDelta.{u} 1).δ 1 a)) j _
  have h₀ : EndofunctorSimplex.restrict (SimplexCategory.δ (0 : Fin 2)).op E =
      φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩ := by
    have h := congrFun (φ.compat (SimplexCategory.δ (0 : Fin 2)) a) ⟨0, Nat.one_pos⟩
    have e₀ : φ.val ⦋0⦌ ((NDelta.{u} 1).δ 0 a) ≍ φ.val ⦋0⦌ (NDelta.corolla 1) := by rw [a₀]
    refine h.symm.trans ?_
    exact congrFun ((map_eqToHom_heq (compositionDiagram C) rfl _).eq.trans (eq_of_heq e₀)) _
  -- read at `x`
  let ev : endofunctorPower C 1 ⟶ C :=
    { app := fun k => ↾fun U => (U 0).eval (C.map (SimplexCategory.const k.unop ⦋0⦌ 0).op x)
      naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun U => by
        refine Eq.trans ?_ (EndofunctorSimplex.map_eval θ (U 0) _).symm
        exact congrArg (EndofunctorSimplex.restrict θ (U 0)).eval
          ((congrArg (fun g => C.map g x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
            (C.map_comp_apply _ θ x)) }
  have hinv : C.IsInvertibleEdge (ev.app _ (fun _ => E)) := by
    have hc : (show RelativeNerveSimplex (compositionDiagram C) ⦋1⦌ from
        (monadSection T).app _ a).chain.obj (Fin.last 1) =
        AsSmall.up.obj (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) :=
      congrArg (fun G : NDelta.{u} 1 ⟶ compositionTotal C =>
        (show RelativeNerveSimplex (compositionDiagram C) ⦋1⦌ from G.app _ a).chain.obj
          (Fin.last 1)) hφ.symm
    have h := isInvertibleEdge_lastValue_monadSection (T := T) ha hc
    have e : lastValue (show RelativeNerveSimplex (compositionDiagram C) ⦋1⦌ from
        (monadSection T).app _ a) hc = fun _ => E := by
      refine (lastValue_eq_of_eq (congrArg (fun G : NDelta.{u} 1 ⟶ compositionTotal C =>
        G.app _ a) hφ.symm) hc).trans ?_
      refine (lastValue_rfl (φ.simplex a)).trans ?_
      rw [φ.family_simplex a]
      exact funext fun l => congrArg (φ.val ⦋1⦌ a) (Fin.ext (Nat.lt_one_iff.1 l.2))
    exact InfinityCat.LocalizationExistence.isInvertibleEdge_app ev (e ▸ h)
  have hsrc : C.δ 1 (ev.app _ (fun _ => E)) = (φ.val ⦋0⦌ ((NDelta.{u} 1).δ 1 a) j).eval x := by
    refine (δ_naturality_apply ev 1 _).symm.trans ?_
    exact congrArg₂ EndofunctorSimplex.eval h₁
      ((congrArg (fun g => C.map g x) (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 _)))).trans
        (C.map_id_apply (op ⦋0⦌) x))
  have htgt : C.δ 0 (ev.app _ (fun _ => E)) =
      (φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩).eval x := by
    refine (δ_naturality_apply ev 0 _).symm.trans ?_
    exact congrArg₂ EndofunctorSimplex.eval h₀
      ((congrArg (fun g => C.map g x) (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 _)))).trans
        (C.map_id_apply (op ⦋0⦌) x))
  have hend : (monadEndofunctor C T).app _ x =
      (φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩).eval x := by
    rw [monadEndofunctor_eq T φ.toHom (hφ.trans rfl) rfl]
    refine (homVertexEquiv_symm_app_vertex _ x).trans ?_
    exact congrArg (EndofunctorSimplex.eval · x)
      (congrFun (φ.family_simplex (NDelta.corolla 1)) _)
  exact (hiso (Edge.mk (ev.app _ fun _ => E) hsrc htgt) hinv).2 (hend ▸ hT x hx)

/-- **The underlying objects of bar terms.**  A class closed under equivalences and under the
monad that contains the object of a module contains those of the terms of its bar resolution. -/
theorem monadModulesForget_barTerm_mem
    {B : nerve AugBotDelta.{u}ᵒᵖ ⊗ monadModules C T ⟶ monadModules C T}
    {l : Δ[1] ⊗ Shape (monadModules C T) ⟶ evaluationTotal C}
    (hl : IsBarLift (evaluationAction C) (MonoidalClosed.uncurry (monadModulesι T)) l)
    (hB : B ≫ monadModulesι T = barFamily l) (m : (monadModules C T) _⦋0⦌)
    (hm : (monadModulesForget C T).app _ m ∈ Y) (y : (nerve AugBotDelta.{u}ᵒᵖ) _⦋0⦌) :
    (monadModulesForget C T).app _ (B.app _ (y, m)) ∈ Y := by
  have hE := isLeftTensored_evaluationAction C
  let M : NDelta.{u} 1 ⟶ monadAction T := lift (𝟙 _) (SSet.const m) ≫ modulesSection T
  have hMq : M ≫ pullback.snd _ _ = 𝟙 _ := by
    rw [Category.assoc, modulesSection_snd, lift_fst]
  have hMe : ∀ {n : ℕ} (v : (NDelta.{u} 1) _⦋n⦌), markedOf (M.app _ v) =
      markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1).app _ v) :=
    fun v => congrArg (fun φ : NDelta.{u} 1 ⟶ evaluationTotal C => markedEntry (φ.app _ v))
      (modulesSection_app m)
  -- every value of the module has its object
  have hval : ∀ v : (NDelta.{u} 1) _⦋0⦌, markedOf (M.app _ v) ∈ Y := by
    intro v
    obtain ⟨X, rfl⟩ := (nerveEquiv (C := (DeltaN.{u} 1)ᵒᵖ)).symm.surjective v
    have hv : (nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌) =
        NDelta.pt fun _ => ⦋(X.unop.shape 0).len⦌ := by
      refine congrArg nerveEquiv.symm (congrArg op ?_)
      exact congrArg DeltaN.of (funext fun l => congrArg X.unop.shape (Subsingleton.elim l 0))
    rw [hv]
    let e := NDelta.lastVertexEdge.{u} (X.unop.shape 0).len
    have he := isLastVertexEdge_lastVertexEdge.{u} (X.unop.shape 0).len
    have hk : KeepsLast ((pullback.snd (evaluationAction C) (monadSection T)).app _
        (M.app _ e.edge)) := by
      rw [← NatTrans.comp_app_apply, hMq]
      exact congrArg Fin.val he.2 |> fun h => Fin.ext h
    refine (hiso (Edge.mk (markedOf (M.app _ e.edge))
      ((δ_one_markedOf _ hk).trans (congrArg markedOf (e.map M).src_eq))
      ((δ_zero_markedOf _).trans ((congrArg markedOf (e.map M).tgt_eq).trans (hMe _))))
      (isInvertibleEdge_markedOf_modulesSection m e.edge he)).2 ?_
    refine Eq.mp (congrArg (· ∈ Y) ((monadModulesForget_app T m).trans (congrArg markedEntry ?_)))
      hm
    exact (congrArg _ ((homVertexEquiv _ _).apply_symm_apply m.1.1).symm).trans
      (evalVertex_homVertexEquiv _ _)
  -- the component at the term
  let c : (Shape (monadModules C T)) _⦋0⦌ := (NDelta.pt fun _ => ⦋0⦌, y, m)
  let s : (evaluationTotal C) _⦋1⦌ := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const c) ≫ l)
  have hcocart : IsCoCartesianEdge (evaluationAction C ≫ compositionMonoidal C) s := by
    refine (hE.isCoCartesianEdge_iff _).2 ⟨hl.isCoCartesianEdge c, ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hl.comp_map, uncurry_monadModulesι_comp]
    exact isCoCartesianEdge_inclusion T _
  have hinv : C.IsInvertibleEdge (markedEntry (k := op ⦋1⦌) s) := by
    have h : IsCoCartesianEdge (Export.relativeNerve.proj (evaluationDiagram C) ≫
        SmallDeltaOp.toNDelta) s := evaluationAction_comp C ▸ hcocart
    have h' := isCoCartesianEdge_comp_iso (inv SmallDeltaOp.toNDelta) h
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h'
    exact isInvertibleEdge_markedEntry h'
  let w : (NDelta.{u} 1) _⦋0⦌ := ((shift (monadModules C T)).app _ c).1
  have hsrc : (evaluationTotal C).δ 1 s =
      ((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1).app _ w := by
    refine (δ_yonedaEquiv_eq_app (lift (𝟙 Δ[1]) (SSet.const c) ≫ l) 1).trans ?_
    refine Eq.trans (congrArg (l.app (op ⦋0⦌)) (Prod.ext rfl
      (SSet.const_app_vertex (Z := (Δ[1] : SSet.{u})) c (stdSimplex.obj₀Equiv.symm 0)) :
      (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const c)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = (stdSimplex.obj₀Equiv.symm 0, c))) ?_
    refine Eq.trans (congrArg (l.app (op ⦋0⦌)) (Prod.ext (SSet.const_app_vertex _ c).symm rfl :
      (stdSimplex.obj₀Equiv.symm 0, c) = (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 (Shape (monadModules C T)))).app (op ⦋0⦌) c)) ?_
    refine (congrArg (fun φ : Shape (monadModules C T) ⟶ evaluationTotal C => φ.app (op ⦋0⦌) c)
      hl.at_zero).trans ?_
    rw [← modulesSection_app m, modulesSection, Category.assoc, pullback.lift_fst]
    refine congrArg ((MonoidalClosed.uncurry (monadModulesι T)).app (op ⦋0⦌)) ?_
    exact Prod.ext rfl (SSet.const_app_vertex (Z := NDelta.{u} 1) m w).symm
  have htgt : (monadModulesForget C T).app _ (B.app _ (y, m)) =
      markedEntry (k := op ⦋0⦌) ((evaluationTotal C).δ 0 s) := by
    let m' : (monadModules C T) _⦋0⦌ := B.app _ (y, m)
    have hm' : (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m'.1.1 =
        lift (𝟙 _) (SSet.const (y, m)) ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l := by
      refine ((congrArg (homVertexEquiv _ _).symm
        (congrArg (fun φ : _ ⟶ (ihom (NDelta.{u} 1)).obj (evaluationTotal C) => φ.app _ (y, m))
          hB))).trans ?_
      exact homVertexEquiv_symm_curry_app _ _
    refine (monadModulesForget_app T m').trans (congrArg markedEntry ?_)
    refine ((congrArg _ ((homVertexEquiv _ _).apply_symm_apply m'.1.1).symm).trans
      (evalVertex_homVertexEquiv _ _)).trans ?_
    rw [hm']
    refine Eq.trans ?_ (δ_yonedaEquiv_eq_app (lift (𝟙 Δ[1]) (SSet.const c) ≫ l) 0).symm
    refine congrArg (l.app (op ⦋0⦌)) (Prod.ext
      (SSet.const_app_vertex (Z := Shape (monadModules C T))
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) _) ?_)
    refine Eq.trans ?_ (SSet.const_app_vertex (Z := (Δ[1] : SSet.{u})) c
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).symm
    exact Prod.ext rfl (SSet.const_app_vertex (Z := NDelta.{u} 1)
      (Y := nerve AugBotDelta.{u}ᵒᵖ ⊗ monadModules C T) (y, m) (NDelta.pt fun _ => ⦋0⦌))
  rw [htgt]
  refine markedEntry_target_mem hiso s hinv ?_ ?_
  · rw [hsrc]
    have e : (evaluationAction C).app (op ⦋0⦌)
        (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1).app _ w) =
        (monadSection T).app _ w := by
      rw [← modulesSection_app m, ← NatTrans.comp_app_apply, Category.assoc, pullback.condition,
        ← Category.assoc, hMq, Category.id_comp]
    rw [e]
    exact fun i x hx => eval_monadSection_mem hiso hT w i hx
  · rw [hsrc, ← hMe]
    exact hval w

end SatakeTheory.RankOne.InfinityCat.Monadicity

end
