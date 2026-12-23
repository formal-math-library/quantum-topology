/-
A stack of two ribbon diagrams with straight ends in which the two diagrams are seen unchanged
near their coupons.
-/
import Canon.Lemmas.RibbonGraph.AssemblyEnds
import Canon.Lemmas.RibbonGraph.EvalLaws.StackHalf
import Canon.Lemmas.RibbonGraph.Stacking

/-!
# A model of the stack of two diagrams with straight ends

Two composable ribbon diagrams with straight ends have a stack whose coupons are the coupons of
the two diagrams, retracted to the halves of the cube, and whose ribbons are, near every end
that is attached to a coupon, the retracted ribbons of the two diagrams with their own
parameters.

## Main results

* `RibbonGraphB.Boundary.isStraight_cylinderDiagram`: the diagram of vertical ribbons over a
  boundary has straight ends.
* `RibbonGraphB.Assembly.halfOf`: a diagram whose retracted ribbons and coupons are pieces and
  coupons of an assembly is a part of the diagram of the assembly, suitably parametrised.
* `RibbonGraphB.Diagram.exists_stackFrame`: two diagrams with straight ends have a stack with
  its two halves.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The diagram of vertical ribbons over a boundary has straight ends. -/
theorem Boundary.isStraight_cylinderDiagram (A : Boundary C) : A.cylinderDiagram.IsStraight := by
  rintro ⟨r, e⟩ -
  refine ⟨e, A.nthPoint r, by cases e <;> exact A.nthPoint_mem r, rfl, ?_, ?_⟩
  · show (A.nthPoint r).2.2.2 = ((e == (A.nthPoint r).2.2.2) == e)
    cases e <;> cases (A.nthPoint r).2.2.2 <;> rfl
  · refine Eventually.of_forall fun t => ⟨?_, rfl⟩
    show vsegment (A.nthPoint r).1 0 1 (fromEnd e t) = _
    simp only [vsegment, fromEnd, sub_zero, one_mul, zero_add]

/-- The base of a ribbon at a leg, read from a description of the list of the bases attached to
the coupon of the leg. -/
theorem legEnd_eq_getElem {Γ : RibbonGraphB} (ℓ : Γ.Leg) {l : List (Fin Γ.ribbons × Bool)}
    (h : Γ.legs ℓ.coupon ℓ.top = l) :
    Γ.legEnd ℓ = l[(ℓ.idx : ℕ)]'(by rw [← h]; exact ℓ.idx.isLt) := by
  subst h
  rfl

namespace Assembly

variable {A D A₁ B₁ : Boundary C} {P K : Type} [Finite P] [Finite K] (T : Assembly A D P K)

/-- A diagram `X` whose ribbons and coupons, retracted to a half of the cube, are pieces and
coupons of an assembly is a part of the diagram of the assembly, once the ribbons of that
diagram are parametrised as the pieces near the unmatched bases. -/
noncomputable def halfOf (Q : T.diagram.Reparam)
    (hQ : ∀ z, T.M.mate z = z → ∀ᶠ t in 𝓝 (0 : ℝ),
      Q.strand (T.endMap z).1 (fromEnd (T.endMap z).2 t) = T.curve z.1 (fromEnd z.2 t) ∧
        Q.framing (T.endMap z).1 (fromEnd (T.endMap z).2 t) = T.frame z.1 (fromEnd z.2 t))
    (X : Diagram A₁ B₁) (side : Bool) (ι : Fin X.graph.ribbons → P)
    (κ : Fin X.graph.coupons → K) (hκ : Function.Injective κ)
    (hcurve : ∀ r s, T.curve (ι r) s = squeeze side (X.strand r s))
    (hframe : ∀ r s, T.frame (ι r) s = squeezeL (X.framing r s))
    (hplaque : ∀ c q, T.plaque (κ c) q = squeeze side (X.plaque c q))
    (hlegs : ∀ c top, T.legs (κ c) top = (X.graph.legs c top).map (Prod.map ι id))
    (harrow : ∀ c, T.arrow (κ c) = Arrow.mk (X.colouring.coupon c))
    (hcol : ∀ r, T.col (ι r) = X.colouring.ribbon r)
    (hdir : ∀ r, T.dir (ι r) = X.graph.dir r) : X.HalfOf side Q.diagram :=
  have hlegs' : ∀ c top, Q.diagram.graph.legs (Finite.equivFin K (κ c)) top =
      (X.graph.legs c top).map fun b => T.endMap (ι b.1, b.2) := by
    intro c top
    show (T.legs ((Finite.equivFin K).symm (Finite.equivFin K (κ c))) top).map T.endMap = _
    rw [Equiv.symm_apply_apply, hlegs, List.map_map]
    rfl
  have hlen : ∀ c top, (Q.diagram.graph.legs (Finite.equivFin K (κ c)) top).length =
      (X.graph.legs c top).length := by
    intro c top
    exact (congrArg List.length (hlegs' c top)).trans (List.length_map _)
  have hend : ∀ ℓ : X.graph.Leg, Q.diagram.graph.legEnd
      ⟨Finite.equivFin K (κ ℓ.coupon), ℓ.top, Fin.cast (hlen ℓ.coupon ℓ.top).symm ℓ.idx⟩ =
        T.endMap (ι (X.graph.legEnd ℓ).1, (X.graph.legEnd ℓ).2) := by
    intro ℓ
    exact (legEnd_eq_getElem (Γ := Q.diagram.graph) _ (hlegs' ℓ.coupon ℓ.top)).trans
      (List.getElem_map _)
  have hmate : ∀ ℓ : X.graph.Leg,
      T.M.mate (ι (X.graph.legEnd ℓ).1, (X.graph.legEnd ℓ).2) =
        (ι (X.graph.legEnd ℓ).1, (X.graph.legEnd ℓ).2) := by
    intro ℓ
    refine T.legs_unmatched (κ ℓ.coupon) ℓ.top _ ?_
    rw [hlegs]
    exact List.mem_map_of_mem (f := Prod.map ι id) (List.get_mem _ _)
  { coupon := fun c => Finite.equivFin K (κ c)
    coupon_injective := (Finite.equivFin K).injective.comp hκ
    plaque_eq := fun c q => by
      show T.plaque ((Finite.equivFin K).symm (Finite.equivFin K (κ c))) q = _
      rw [Equiv.symm_apply_apply, hplaque]
    arrow_eq := fun c => by
      have h1 : Arrow.mk (Q.diagram.colouring.coupon (Finite.equivFin K (κ c))) =
          T.arrow ((Finite.equivFin K).symm (Finite.equivFin K (κ c))) :=
        arrow_mk_eqToHom _ _ _
      rw [h1, Equiv.symm_apply_apply, harrow]
    length_legs := hlen
    legPath_eq := fun ℓ => by
      filter_upwards [hQ _ (hmate ℓ)] with t ht
      unfold Diagram.legPath
      rw [hend]
      exact ht.1.trans (hcurve _ _)
    legFramePath_eq := fun ℓ => by
      filter_upwards [hQ _ (hmate ℓ)] with t ht
      unfold Diagram.legFramePath
      rw [hend]
      exact ht.2.trans (hframe _ _)
    colour_eq := fun ℓ => by
      rw [hend]
      exact (T.ribbonCol_endMap _).trans (hcol _)
    upward_eq := fun ℓ => by
      rw [hend]
      refine (T.upward_endMap (hmate ℓ) false).trans ?_
      rw [hdir]
      rfl }

end Assembly

/-- Two diagrams with straight ends have a stack with its two halves: the coupons of the stack
are the retracted coupons of the two diagrams for all parameters, and near the bases attached to
coupons its ribbons are the retracted ribbons of the two diagrams with their parametrisations. -/
theorem Diagram.exists_stackFrame {A B E : Boundary C} {F : Diagram A B} {G : Diagram B E}
    (hF : F.IsStraight) (hG : G.IsStraight) :
    ∃ H : Diagram A E, F.IsStack G H ∧ Nonempty (F.StackFrame G H) := by
  obtain ⟨Q, hQ⟩ := (Stack.assembly F G hF hG).exists_reparam
  refine ⟨Q.diagram, ?_, ⟨?_⟩⟩
  · have h := Stack.isStack_diagram hF hG
    unfold Diagram.IsStack at h ⊢
    rw [Q.figure_diagram]
    exact h
  · exact
      { lower := (Stack.assembly F G hF hG).halfOf Q hQ F false Sum.inl Sum.inl
          Sum.inl_injective (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        upper := (Stack.assembly F G hF hG).halfOf Q hQ G true Sum.inr Sum.inr
          Sum.inr_injective (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        coupon_ne := fun c c' h =>
          Sum.inl_ne_inr ((Finite.equivFin (Stack.Coupon F G)).injective h)
        exists_coupon := fun c' => by
          have key : ∀ x : Fin (Nat.card (Stack.Coupon F G)),
              (∃ c, Finite.equivFin (Stack.Coupon F G) (Sum.inl c) = x) ∨
                ∃ c, Finite.equivFin (Stack.Coupon F G) (Sum.inr c) = x := by
            intro x
            rcases h : (Finite.equivFin (Stack.Coupon F G)).symm x with c | c
            · exact Or.inl ⟨c, by rw [← h, Equiv.apply_symm_apply]⟩
            · exact Or.inr ⟨c, by rw [← h, Equiv.apply_symm_apply]⟩
          exact key c' }

end RibbonGraphB
