import Canon.Lemmas.SkeinStructure.LoopExpansion.PairingMatchings
import Canon.Lemmas.Jacobi.GaussianParts.SumGlue
import Canon.Lemmas.Jacobi.Wheeling.ContractAdjunction

/-!
# The pairing over the rings and products at the distinguished colour

A series placed at the distinguished colour is a factor of the pairing over the rings.

## Main results

* `SkeinStructure.LoopExpansion.pairRings_union`: the factor comes out.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.Diagram Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.GaussianParts

section sum

variable {L₀ L₁ : Type} [Fintype L₀] [DecidableEq L₀] [Fintype L₁] [DecidableEq L₁]
  {V₀ V₁ : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
  (G₀ : Diagram V₀ L₀) (G₁ : Diagram V₁ L₁) {p : LegPairs L₀} (hp : ∀ x, p.1 x = x)
  (q : LegPairs L₁)

include hp in
/-- With nothing glued on one side, circles arise on the other side. -/
theorem glueProper_sumPairs_of_fixed :
    (G₀.sum G₁).GlueProper (sumPairs p q).1 ↔ G₁.GlueProper q.1 := by
  rw [glueProper_iff_reach _ (sumPairs p q).2, glueProper_iff_reach _ q.2]
  have key : ∀ {u : HalfEdge V₁ L₁} {z}, (G₀.sum G₁).Reach (sumPairs p q).1
      (sumEquiv V₀ V₁ L₀ L₁ (Sum.inr u)) z →
      ∃ w, z = sumEquiv V₀ V₁ L₀ L₁ (Sum.inr w) ∧ G₁.Reach q.1 u w := by
    intro u z h
    induction h with
    | refl => exact ⟨u, rfl, Reach.refl _ _ _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨w, rfl, hw⟩ := ih
      rcases hbc with rfl | rfl
      · exact ⟨G₁.pair w, sum_pair_inr G₀ G₁ w, hw.trans (reach_pair _ _ _)⟩
      · refine ⟨legMap q.1 w, ?_, hw.trans (reach_legMap _ _ _)⟩
        rcases w with w | w <;> rfl
  have lift : ∀ {u v : HalfEdge V₁ L₁}, G₁.Reach q.1 u v → (G₀.sum G₁).Reach (sumPairs p q).1
      (sumEquiv V₀ V₁ L₀ L₁ (Sum.inr u)) (sumEquiv V₀ V₁ L₀ L₁ (Sum.inr v)) := by
    intro u v h
    induction h with
    | refl => exact Reach.refl _ _ _
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with rfl | rfl
      · rw [← sum_pair_inr G₀ G₁]
        exact reach_pair _ _ _
      · have e : legMap (sumPairs p q).1 (sumEquiv V₀ V₁ L₀ L₁ (Sum.inr b)) =
            sumEquiv V₀ V₁ L₀ L₁ (Sum.inr (legMap q.1 b)) := by
          rcases b with b | b <;> rfl
        rw [← e]
        exact reach_legMap _ _ _
  constructor
  · intro h l
    obtain ⟨z, hz, hr⟩ := h (Sum.inr l)
    obtain ⟨w, rfl, hw⟩ := key (u := Sum.inr l) hr
    refine ⟨w, ?_, hw⟩
    rcases w with w | w
    · rfl
    · exact congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective hz))
  · rintro h (x | l)
    · exact ⟨Sum.inr (Sum.inl x), congrArg Sum.inr (congrArg Sum.inl (hp x)), Reach.refl _ _ _⟩
    · obtain ⟨w, hw, hr⟩ := h l
      refine ⟨_, ?_, lift hr⟩
      rcases w with w | w
      · rfl
      · exact congrArg Sum.inr (congrArg Sum.inr (Sum.inr_injective hw))

variable {R : Type*} [CommRing R] {r : ℕ} (c₀ : L₀ → Colour r) (c₁ : L₁ → Colour r)

include hp in
/-- With nothing glued on one side, that side is a factor of the contraction. -/
theorem openClass_contract_sumPairs :
    openClass R (fun z : {z // (sumPairs p q).1 z = z} => Sum.elim c₀ c₁ z.1)
        (Space.contract R 0 (sumPairs p q).1 (sumPairs p q).2 ((G₀.sum G₁).cls R)) =
      openClass R c₀ (G₀.cls R) *
        openClass R (fun x : {x // q.1 x = x} => c₁ x.1)
          (Space.contract R 0 q.1 q.2 (G₁.cls R)) := by
  have h₀ : G₀.GlueProper p.1 :=
    (glueProper_iff_reach _ p.2).2 fun x => ⟨Sum.inr x, congrArg Sum.inr (hp x), Reach.refl _ _ _⟩
  by_cases h : G₁.GlueProper q.1
  swap
  · rw [contract_zero_eq_zero _ q.2 h, map_zero, mul_zero,
      contract_zero_eq_zero _ (sumPairs p q).2 (mt (glueProper_sumPairs_of_fixed G₀ G₁ hp q).1 h),
      map_zero]
  rw [← openClass_contract_of_fixed (R := R) G₀ c₀ p hp,
    contract_zero_of_glueProper _ p.2 h₀, contract_zero_of_glueProper _ q.2 h,
    contract_zero_of_glueProper _ (sumPairs p q).2
      ((glueProper_sumPairs_of_fixed G₀ G₁ hp q).2 h),
    ← openClass_union, Space.union_cls_cls, openClass_cls, openClass_cls, glue_sumPairs]
  refine openValue_map _ _ _ _ _ fun x => ?_
  rcases x with x | x <;> rfl

end sum

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

omit [CharZero k] in
/-- An open diagram is the class of its graph. -/
theorem toOpenLinear_openClass_graph (C : TangleDiagram Unit) :
    colouredOpenAlgebra.toOpenLinear k (openClass k (fun _ => (0 : Colour 1)) (C.graph.cls k)) =
      of k _ C := by
  conv_rhs => rw [← colouredOpenAlgebra.toOpenLinear_ofOpenLinear k (of k _ C),
    colouredOpenAlgebra.ofOpenLinear_of, of_eq_openClass]
  exact congrArg (fun c => colouredOpenAlgebra.toOpenLinear k (openClass k c (C.graph.cls k)))
    (funext fun _ => Subsingleton.elim _ _)

/-- The sites of the legs of a union at the distinguished colour. -/
theorem site_unionAt_none (C : TangleDiagram Unit) (D : TangleDiagram (Option (Fin m))) :
    (∀ x, (unionAt none C D).site (Sum.inl x) = none) ∧
      ∀ x, (unionAt none C D).site (Sum.inr x) = D.site x := by
  refine ⟨fun x => site_eq_of_mem _ ((inl_mem_unionAt_legs none C D x none).mpr rfl),
    fun x => site_eq_of_mem _ ?_⟩
  change Sum.inr x ∈ (if D.site x = none then (C.legs ()).map Sum.inl else []) ++
    (D.legs (D.site x)).map Sum.inr
  exact List.mem_append_right _ (List.mem_map_of_mem (D.mem_legs_site x))

/-- **A series at the distinguished colour is a factor of the pairing over the rings.** -/
theorem pairRings_union (n : Fin m → ℕ) (c : OpenSpace k)
    (f : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :
    pairRings SiteKind.asterisk (Or.inl rfl) n
        (TangleSpace.union k (ringKinds m SiteKind.asterisk SiteKind.asterisk) none (Or.inl rfl)
          c f) =
      c * pairRings SiteKind.asterisk (Or.inl rfl) n f := by
  induction c using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_mul]
  | hsmul r a ha =>
    rw [map_smul, LinearMap.smul_apply, map_smul, ha]
    exact (Algebra.smul_mul_assoc r (a : OpenSpace k) _).symm
  | hof C =>
    induction f using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
    | hsmul r a ha =>
      rw [map_smul, map_smul, ha, map_smul]
      exact (Algebra.mul_smul_comm r _ _).symm
    | hof D =>
      rw [TangleSpace.union_of_of]
      set U := unionAt none C D with hU
      obtain ⟨hinl, hinr⟩ := site_unionAt_none C D
      have hnum : ∀ i, U.numLegs (some i) = D.numLegs (some i) := fun i =>
        TangleDiagram.numLegs_unionAt_of_ne none C D (Option.some_ne_none i)
      by_cases h : ∀ i, D.numLegs (some i) = 2 * n i
      swap
      · rw [pairRings_of_eq_zero n D h, pairRings_of_eq_zero n U (by simpa only [hnum] using h),
          mul_zero]
      rw [pairRings_of_eq_sum n D h,
        pairRings_of_eq_sum n U (fun i => (hnum i).trans (h i)), mul_smul_comm, Finset.mul_sum]
      refine congrArg _ (Eq.symm ?_)
      let p₀ : LegPairs C.L := ⟨id, fun _ => rfl⟩
      refine Finset.sum_bij (fun q _ => sumPairs p₀ q) (fun q hq => ?_) (fun a _ b _ e => ?_)
        (fun u hu => ?_) fun q hq => ?_
      · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ?_, fun x => ?_⟩
        · rcases x with x | x
          · exact iff_of_true rfl (hinl x)
          · rw [hinr]
            exact Sum.inr_injective.eq_iff.trans (h1 x)
        · rcases x with x | x
          · rfl
          · exact (hinr (q.1 x)).trans ((h2 x).trans (hinr x).symm)
      · exact Subtype.ext (funext fun x =>
          Sum.inr_injective (congrFun (congrArg Subtype.val e) (Sum.inr x)))
      · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hu).2
        have hr : ∀ x, ∃ y, u.1 (Sum.inr x) = Sum.inr y := fun x => by
          rcases hy : u.1 (Sum.inr x) with z | z
          · have hfix := (h1 (Sum.inl z)).2 (hinl z)
            exact absurd ((u.2 (Sum.inr x)).symm.trans ((congrArg u.1 hy).trans hfix))
              Sum.inr_ne_inl
          · exact ⟨z, rfl⟩
        choose g hg using hr
        refine ⟨⟨g, fun x => Sum.inr_injective ((hg (g x)).symm.trans
            ((congrArg u.1 (hg x).symm).trans (u.2 (Sum.inr x))))⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ?_, fun x => ?_⟩,
          Subtype.ext (funext fun x => ?_)⟩
        · rw [← hinr x, ← h1 (Sum.inr x), hg]
          exact Sum.inr_injective.eq_iff.symm
        · exact (hinr (g x)).symm.trans ((congrArg U.site (hg x).symm).trans
            ((h2 (Sum.inr x)).trans (hinr x)))
        · rcases x with x | x
          · exact ((h1 (Sum.inl x)).2 (hinl x)).symm
          · exact (hg x).symm
      · have key := openClass_contract_sumPairs C.graph D.graph (p := p₀) (fun _ => rfl) q (R := k)
          (fun _ => (0 : Colour 1)) fun _ => 0
        rw [← toOpenLinear_openClass_graph C, ← colouredOpenAlgebra.toOpenLinear_mul, ← key]
        exact congrArg (fun col => colouredOpenAlgebra.toOpenLinear k (openClass k col
          (Space.contract k 0 (sumPairs p₀ q).1 (sumPairs p₀ q).2 ((C.graph.sum D.graph).cls k))))
          (funext fun z => Subsingleton.elim _ _)

end SkeinStructure.LoopExpansion

end
