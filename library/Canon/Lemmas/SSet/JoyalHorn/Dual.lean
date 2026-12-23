import Canon.Lemmas.SSet.JoyalHorn.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Special horns of last index

Passing to opposite simplicial sets preserves inner fibrations and equivalences, so an inner
fibration of quasicategories also lifts horns of last index whose last edge is an equivalence.

See more: Lurie, *Higher topos theory*, Proposition 1.2.4.3.
-/

open CategoryTheory Simplicial Opposite Limits

namespace SSet.JoyalHorn

universe u

variable {S S' : SSet.{u}} {F : S ⟶ S'}

/-- The opposite of a subcomplex is the range of the opposite of its inclusion. -/
theorem range_opFunctor_map_ι {X : SSet.{u}} (A : X.Subcomplex) :
    Subcomplex.range (opFunctor.map A.ι) = A.op := by
  ext m x
  constructor
  · rintro ⟨y, rfl⟩
    exact (opObjEquiv y).2
  · exact fun hx ↦ ⟨opObjEquiv.symm ⟨opObjEquiv x, hx⟩, rfl⟩

/-- The range of a map followed by an isomorphism. -/
theorem range_comp_iso {X Y Z : SSet.{u}} (f : X ⟶ Y) (e : Y ≅ Z) :
    Subcomplex.range (f ≫ e.hom) = (Subcomplex.range f).preimage e.inv := by
  ext m z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id m) (f.app m x)).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hx]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) z

theorem range_op_horn {n : ℕ} (i : Fin (n + 1)) :
    Subcomplex.range (opFunctor.map (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
      (stdSimplex.opIso ⦋n⦌).hom) = Λ[n, i.rev] := by
  rw [range_comp_iso, range_opFunctor_map_ι, op_horn]

theorem mono_opFunctor_map_horn_ι {n : ℕ} (i : Fin (n + 1)) :
    Mono (opFunctor.map (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).ι) :=
  inferInstanceAs (Mono (opEquivalence.functor.map _))

/-- The opposite of a horn inclusion is the one of reversed index. -/
noncomputable def opHornArrowIso {n : ℕ} (i : Fin (n + 1)) :
    Arrow.mk (opFunctor.map (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).ι) ≅
      Arrow.mk (Λ[n, i.rev] : (Δ[n] : SSet.{u}).Subcomplex).ι :=
  have := mono_opFunctor_map_horn_ι.{u} i
  Arrow.isoMk
    (asIso (Subcomplex.toRange _) ≪≫ Subcomplex.toSSetFunctor.mapIso (eqToIso (range_op_horn i)))
    (stdSimplex.opIso ⦋n⦌) (by
      ext m x
      rfl)

/-- The opposite of an inner fibration is one. -/
theorem innerFibration_op [InnerFibration F] : InnerFibration (opFunctor.map F) where
  mem := by
    intro _ _ _ ⟨i, h0, hn⟩
    refine (opEquivalence.toAdjunction.hasLiftingProperty_iff _ F).1 ?_
    refine (HasLiftingProperty.iff_of_arrow_iso_left (opHornArrowIso i) F).2 ?_
    exact mem_innerFibrations F _ (horn_ι_mem_innerHornInclusions
      (by simpa [← Fin.rev_last] using Fin.rev_lt_rev.2 hn)
      (by simpa [← Fin.rev_zero] using Fin.rev_lt_rev.2 h0))

/-- The opposite of a quasicategory is one. -/
theorem quasicategory_op [Quasicategory S] : Quasicategory S.op := by
  have : InnerFibration (opFunctor.map (terminal.from S)) := innerFibration_op
  have : Quasicategory (⊤_ SSet.{u}).op := by
    have hT : IsTerminal (⊤_ SSet.{u}).op :=
      (terminalIsTerminal (C := SSet.{u})).isTerminalObj opEquivalence.{u}.functor
    rw [quasicategory_iff_of_isTerminal (𝟙 _) hT, innerFibration_iff]
    exact innerFibrations.id_mem _
  exact quasicategory_of_innerFibration (opFunctor.map (terminal.from S))

/-- Being invertible depends only on the underlying simplex of an edge. -/
theorem nonempty_invStruct_of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (h : e.edge = e'.edge) (he : Nonempty e.InvStruct) :
    Nonempty e'.InvStruct := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  exact he

/-- The reverse of an equivalence is one in the opposite simplicial set. -/
theorem isEquivalenceEdge_op {e : S _⦋1⦌} (he : Nonempty (Edge.InvStruct (Edge.mk' e))) :
    Nonempty (Edge.InvStruct (Edge.mk' (X := S.op) (opObjEquiv.symm e))) := by
  obtain ⟨ε⟩ := he
  refine ⟨{
    inv := Edge.mk (opObjEquiv.symm ε.inv.edge) ?_ ?_
    homInvId := Edge.CompStruct.mk (opObjEquiv.symm ε.invHomId.simplex) ?_ ?_ ?_
    invHomId := Edge.CompStruct.mk (opObjEquiv.symm ε.homInvId.simplex) ?_ ?_ ?_ }⟩
  all_goals simp [ε.inv.src_eq, ε.inv.tgt_eq, ε.invHomId.d₀, ε.invHomId.d₁, ε.invHomId.d₂,
    ε.homInvId.d₀, ε.homInvId.d₁, ε.homInvId.d₂]

/-- An inner fibration of quasicategories lifts horns of last index whose last edge is an
equivalence. -/
theorem exists_lift_horn_last_of_isEquivalenceEdge [InnerFibration F] [Quasicategory S'] {k : ℕ}
    (σ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ S) (v : (Δ[k + 2] : SSet.{u}) ⟶ S')
    (w : σ ≫ F = (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι ≫ v)
    (e : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) _⦋1⦌)
    (he₀ : (e.1 0).val = k + 1) (he₁ : (e.1 1).val = k + 2)
    (he : Nonempty (Edge.InvStruct (Edge.mk' (σ.app _ e)))) :
    ∃ τ : (Δ[k + 2] : SSet.{u}) ⟶ S,
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
        τ ≫ F = v := by
  have h : (0 : Fin (k + 3)).rev = Fin.last (k + 2) := Fin.rev_zero _
  revert σ v e
  rw [← h]
  intro σ v w e he₀ he₁ he
  have : InnerFibration (opFunctor.map F) := innerFibration_op
  have : Quasicategory S'.op := quasicategory_op
  let φ := opHornArrowIso.{u} (0 : Fin (k + 3))
  have sq : CommSq (φ.hom.left ≫ σ)
      (opFunctor.map (Λ[k + 2, 0] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι) F (φ.hom.right ≫ v) :=
    ⟨by
      rw [Category.assoc, w, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ v) φ.hom.w⟩
  let adj := opEquivalence.{u}.toAdjunction
  let e₀ : (Λ[k + 2, 0] : SSet.{u}) _⦋1⦌ := horn.edge (k + 2) 0 0 1 (Fin.zero_le _)
    ((Finset.card_le_two (a := (0 : Fin (k + 3))) (b := 1) |>.trans'
      (Finset.card_le_card (by simp))).trans (Nat.le_add_left 2 k))
  have he' : Nonempty (Edge.InvStruct (Edge.mk' ((adj.homEquiv _ _ (φ.hom.left ≫ σ)).app _ e₀))) := by
    refine nonempty_invStruct_of_edge_eq (e := Edge.mk' (X := S.op) (opObjEquiv.symm (σ.app _ e)))
      ?_ (isEquivalenceEdge_op he)
    refine congrArg (fun z ↦ opObjEquiv.symm (σ.app _ z)) (Subtype.ext ?_)
    ext i
    fin_cases i
    · exact he₀
    · exact he₁
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_lift_horn_zero_of_isEquivalenceEdge (F := opFunctor.map F) _ _
    (sq.right_adjoint adj).w e₀ rfl rfl he'
  have : sq.HasLift := (sq.right_adjoint_hasLift_iff adj).1 (.mk' ⟨τ, hτ₁, hτ₂⟩)
  have h₁ : φ.hom.left ≫ (Λ[k + 2, (0 : Fin (k + 3)).rev] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι =
      opFunctor.map (Λ[k + 2, 0] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι ≫ φ.hom.right := φ.hom.w
  have h₂ : φ.hom.right ≫ φ.inv.right = 𝟙 _ := Arrow.hom_inv_id_right φ
  have h₃ : φ.inv.right ≫ φ.hom.right = 𝟙 _ := Arrow.inv_hom_id_right φ
  refine ⟨φ.inv.right ≫ sq.lift, (cancel_epi φ.hom.left).1 ((?_ : _ = _).trans sq.fac_left), ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.inv.right ≫ sq.lift) h₁)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ sq.lift) h₂).trans (Category.id_comp _)))))
  · exact (Category.assoc _ _ _).trans ((congrArg (φ.inv.right ≫ ·) sq.fac_right).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) h₃).trans (Category.id_comp _))))

/-- A quasicategory fills horns of last index whose last edge is an equivalence. -/
theorem exists_filler_horn_last_of_isEquivalenceEdge [Quasicategory S] {k : ℕ}
    (σ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ S)
    (e : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) _⦋1⦌)
    (he₀ : (e.1 0).val = k + 1) (he₁ : (e.1 1).val = k + 2)
    (he : Nonempty (Edge.InvStruct (Edge.mk' (σ.app _ e)))) :
    ∃ τ : (Δ[k + 2] : SSet.{u}) ⟶ S,
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ :=
  have : Quasicategory (⊤_ SSet.{u}) := by
    rw [quasicategory_iff_innerFibration, innerFibration_iff,
      Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
    exact innerFibrations.id_mem _
  let ⟨τ, hτ, _⟩ := exists_lift_horn_last_of_isEquivalenceEdge (F := terminal.from S) σ
    (terminal.from _) (terminal.hom_ext _ _) e he₀ he₁ he
  ⟨τ, hτ⟩

end SSet.JoyalHorn
