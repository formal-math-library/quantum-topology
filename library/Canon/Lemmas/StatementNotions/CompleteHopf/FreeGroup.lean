import Canon.Lemmas.Associator.GroupLike
import Canon.Lemmas.GroupTheory.MagnusCompare
import Canon.Lemmas.RingTheory.FreeAlgebraGraded
import Canon.Lemmas.StatementNotions.CompleteHopf.GradedSquare
import Canon.Lemmas.StatementNotions.CompleteHopf.GroupAlgebra

/-!
# The completed group algebra of a free group

The series in non-commuting variables complete the group algebra of a free group, by every
expansion `x ↦ 1 + X_x + ⋯` of the group.  In characteristic zero the expansion `x ↦ exp X_x` gives
an isomorphism of complete Hopf algebras from the completed group algebra to the series, where the
variables are primitive.

## Main results

* `StatementNotions.isCompletion_expansionAlg`
* `StatementNotions.exists_isIso_freeGroup`
-/

open FreeGroup GradedCompletion GroupAlgebra GoldmanTuraev
open Group.GroupAlgebraCompletion hiding of map
open scoped TensorProduct

namespace StatementNotions

section Graded

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {𝒜 : ℕ → Submodule k A}
  {δ : A →ₐ[k] A ⊗[k] A}

/-- **Expansions with values in the completion of a graded algebra.**  If the completion of the
graded algebra `A` completes the group algebra, by a map whose values on generators are group-like
for a comultiplication of `A`, it is isomorphic to the completed group algebra. -/
theorem exists_isIso_of_graded [GradedAlgebra 𝒜]
    (hδ : ∀ d, ∀ a ∈ 𝒜 d, δ a ∈ tensorFiltration 𝒜 𝒜 d) {G : Type*} [Group G]
    {θ : MonoidAlgebra k G →ₐ[k] GradedCompletion 𝒜}
    (h : IsCompletion (augPow k G) (degreeGE 𝒜) θ.toLinearMap) {s : Set G}
    (hs : Subgroup.closure s = ⊤) (hθ : ∀ g ∈ s, map δ hδ (θ (.single g 1)) =
      gradedLeft 𝒜 (θ (.single g 1)) * gradedRight 𝒜 (θ (.single g 1)))
    (H : CompleteHopfAlgebra (filtration k G) (filtration k (G × G)) (includeLeft k G)
      (includeRight k G) (comul k G)) :
    ∃ (H' : CompleteHopfAlgebra (degreeGE 𝒜) (degreeGE (tensorFiltration 𝒜 𝒜)) (gradedLeft 𝒜)
        (gradedRight 𝒜) (map δ hδ))
      (φ : Group.GroupAlgebraCompletion k G →ₐ[k] GradedCompletion 𝒜),
      H.IsIso H' φ ∧ ∀ b, φ (Group.GroupAlgebraCompletion.of k G b) = θ b :=
  exists_isIso_of_groupLike h isCompletion_gradedSquare mul_mem_degreeGE mul_mem_degreeGE
    commute_gradedLeft_gradedRight gradedLeft_mem gradedRight_mem (fun m x hx =>
      mem_degreeGE.2 fun d hd => by
        rw [AlgHom.toLinearMap_apply, component_map, mem_degreeGE.1 hx d hd, map_zero]) hs hθ H

/-- The exponential of a primitive series is group-like. -/
theorem map_exp_of_primitive [SetLike.GradedMonoid 𝒜] [Algebra ℚ k]
    (hδ : ∀ d, ∀ a ∈ 𝒜 d, δ a ∈ tensorFiltration 𝒜 𝒜 d) {x : GradedCompletion 𝒜}
    (hx : component 𝒜 0 x = 0) (hδx : map δ hδ x = gradedLeft 𝒜 x + gradedRight 𝒜 x) :
    map δ hδ (exp x) = gradedLeft 𝒜 (exp x) * gradedRight 𝒜 (exp x) := by
  have hl : gradedLeft 𝒜 (exp x) = exp (gradedLeft 𝒜 x) := map_exp _ _ x
  have hr : gradedRight 𝒜 (exp x) = exp (gradedRight 𝒜 x) := map_exp _ _ x
  rw [map_exp, hδx, hl, hr]
  refine exp_add ?_ ?_ (commute_gradedLeft_gradedRight x x)
  · rw [component_gradedLeft, hx, TensorProduct.zero_tmul]
  · rw [component_gradedRight, hx, TensorProduct.tmul_zero]

end Graded

section Expansion

variable {k X : Type*} [CommRing k]

/-- The Magnus expansion of a polynomial in the elements `x - 1` is the polynomial in the
variables. -/
theorem magnusAlg_taylor {m : ℕ} {w : FreeAlgebra k X} (hw : w ∈ FreeAlgebra.gradedPart k X m) :
    magnusAlg k X (taylor k X w) = ofHomogeneous (FreeAlgebra.gradedPart k X) m ⟨w, hw⟩ := by
  refine GradedCompletion.ext fun d => (?_ : _ = if d = m then w else 0).trans
    (component_ofHomogeneous m d ⟨w, hw⟩).symm
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u, hu, rfl⟩ := hw
    have h : taylor k X (FreeAlgebra.basisFreeMonoid k X u) =
        (u.toList.map fun x => MonoidAlgebra.single (of x) (1 : k) - 1).prod := by
      rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun x _ => taylor_ι k X x)
    rw [h, magnusAlg_prod_of_sub_one, component_ofHomogeneous, FreeAlgebra.basisFreeMonoid_apply,
      FreeMonoid.lift_apply]
    exact if_congr (Eq.congr_right hu) rfl rfl
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
    split_ifs <;> simp
  | smul r a _ ha =>
    rw [map_smul, map_smul, map_smul, ha, smul_ite, smul_zero]

/-- **The series in non-commuting variables complete the group algebra of a free group**, by every
expansion `x ↦ 1 + X_x + ⋯`. -/
theorem isCompletion_expansionAlg
    {φ : FreeGroup X →* (GradedCompletion (FreeAlgebra.gradedPart k X))ˣ}
    (h0 : ∀ x, component (FreeAlgebra.gradedPart k X) 0
      (φ (of x) : GradedCompletion (FreeAlgebra.gradedPart k X)) = 1)
    (h1 : ∀ x, component (FreeAlgebra.gradedPart k X) 1
      (φ (of x) : GradedCompletion (FreeAlgebra.gradedPart k X)) = FreeAlgebra.ι k x) :
    IsCompletion (augPow k (FreeGroup X)) (degreeGE (FreeAlgebra.gradedPart k X))
      (expansionAlg φ).toLinearMap := by
  have h := isCompletion_degreeGE (𝒜 := FreeAlgebra.gradedPart k X)
  refine isCompletion_of_forall (augPow_antitone k _) (degreeGE_antitone _) (fun m a =>
    ⟨fun ha => ?_, fun ha => (expansionAlg_augPow h0 h1 ha).1⟩) (fun m z => ?_)
    (fun z hz => h.eq_zero hz) fun a ha => h.exists_limit (a := fun m => expansionAlg φ (a m))
      fun m m' hm => by
        rw [← map_sub]
        exact (expansionAlg_augPow h0 h1 (ha m m' hm)).1
  · induction m with
    | zero => exact Submodule.mem_top
    | succ m ih =>
      have h2 := ih (degreeGE_antitone _ (Nat.le_succ m) ha)
      have h3 := (expansionAlg_augPow h0 h1 h2).2
      rw [mem_augPow_iff_magnusAlg_mem_degreeGE] at h2 ⊢
      refine mem_degreeGE.2 fun d hd => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd' | rfl
      · exact mem_degreeGE.1 h2 d hd'
      · exact h3.symm.trans (mem_degreeGE.1 ha d hd)
  · induction m with
    | zero => exact ⟨0, by rw [degreeGE_zero]; exact Submodule.mem_top⟩
    | succ m ih =>
      obtain ⟨a, ha⟩ := ih
      let w := component (FreeAlgebra.gradedPart k X) m (z - expansionAlg φ a)
      have hw : w ∈ FreeAlgebra.gradedPart k X m := component_mem m _
      obtain ⟨h2, h3⟩ := expansionAlg_augPow h0 h1 (taylor_mem_augPow k X hw)
      rw [magnusAlg_taylor hw, component_ofHomogeneous_self] at h3
      refine ⟨a + taylor k X w, mem_degreeGE.2 fun d hd => ?_⟩
      rw [AlgHom.toLinearMap_apply, map_add, ← sub_sub, map_sub]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd' | rfl
      · rw [mem_degreeGE.1 h2 d hd', sub_zero]
        exact mem_degreeGE.1 ha d hd'
      · rw [h3]
        exact sub_self _

end Expansion

section FreeGroup

variable {k X : Type*} [Field k]

/-- The comultiplication of noncommutative polynomials for which the variables are primitive
respects the total degree. -/
theorem freeComul_mem : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart k X d, Associator.freeComul k X a ∈
    tensorFiltration (FreeAlgebra.gradedPart k X) (FreeAlgebra.gradedPart k X) d :=
  Associator.lift_mem_graded _ fun x => add_mem
    (tmul_mem_tensorFiltration (add_zero 1) (ι_mem_gradedPart_one k X x) SetLike.GradedOne.one_mem)
    (tmul_mem_tensorFiltration (zero_add 1) SetLike.GradedOne.one_mem (ι_mem_gradedPart_one k X x))

/-- The variables are primitive. -/
theorem map_freeComul_magnusVar (x : X) :
    map (Associator.freeComul k X) freeComul_mem (magnusVar k X x) =
      gradedLeft (FreeAlgebra.gradedPart k X) (magnusVar k X x) +
        gradedRight (FreeAlgebra.gradedPart k X) (magnusVar k X x) :=
  GradedCompletion.ext fun d => by
    rw [map_add, component_gradedLeft, component_gradedRight, component_map, magnusVar,
      component_ofHomogeneous]
    split_ifs <;> simp [Associator.freeComul]

/-- **The completed group algebra of a free group** is isomorphic, as a complete Hopf algebra, to
the series in non-commuting primitive variables, by `x ↦ exp X_x`. -/
theorem exists_isIso_freeGroup [CharZero k]
    (H : CompleteHopfAlgebra (filtration k (FreeGroup X)) (filtration k (FreeGroup X × FreeGroup X))
      (includeLeft k (FreeGroup X)) (includeRight k (FreeGroup X)) (comul k (FreeGroup X))) :
    ∃ (H' : CompleteHopfAlgebra (A₂ := GradedCompletion (tensorFiltration
          (FreeAlgebra.gradedPart k X) (FreeAlgebra.gradedPart k X)))
        (degreeGE (FreeAlgebra.gradedPart k X)) (degreeGE _) (gradedLeft _) (gradedRight _)
        (map (Associator.freeComul k X) freeComul_mem))
      (φ : Group.GroupAlgebraCompletion k (FreeGroup X) →ₐ[k]
        GradedCompletion (FreeAlgebra.gradedPart k X)), H.IsIso H' φ ∧
      ∀ x, φ (Group.GroupAlgebraCompletion.of k _ (.single (of x) 1)) = exp (magnusVar k X x) := by
  let φ : FreeGroup X →* (GradedCompletion (FreeAlgebra.gradedPart k X))ˣ := lift fun x =>
    (isUnit_of_component_zero_eq_one (exp (magnusVar k X x)) (component_zero_exp _)).unit
  have hφ : ∀ x, (φ (of x) : GradedCompletion (FreeAlgebra.gradedPart k X)) =
      exp (magnusVar k X x) := fun x => by
    rw [lift_apply_of]
    exact IsUnit.unit_spec _
  have hφ' : ∀ x, expansionAlg φ (.single (of x) 1) = exp (magnusVar k X x) := fun x => by
    rw [expansionAlg_single, one_smul, hφ]
  obtain ⟨H', θ, h1, h2⟩ := exists_isIso_of_graded freeComul_mem (isCompletion_expansionAlg (φ := φ)
    (fun x => by rw [hφ, component_zero_exp]) fun x => by
      rw [hφ, component_one_exp, magnusVar, component_ofHomogeneous_self]) (closure_range_of X) (by
        rintro _ ⟨x, rfl⟩
        rw [hφ']
        refine map_exp_of_primitive _ ?_ (map_freeComul_magnusVar x)
        rw [magnusVar, component_ofHomogeneous, if_neg zero_ne_one]) H
  exact ⟨H', θ, h1, fun x => (h2 _).trans (hφ' x)⟩

end FreeGroup

end StatementNotions
