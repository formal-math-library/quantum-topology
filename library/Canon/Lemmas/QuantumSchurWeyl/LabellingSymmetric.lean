/-
At the parameter one the seminormal modules are the Specht modules of the symmetric group.
-/
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.Hecke.Seminormal.YoungSupport
import Canon.Lemmas.QuantumSchurWeyl.LabellingPolytabloid
import Mathlib.RepresentationTheory.Character

/-!
# The seminormal module at the parameter one and the polytabloids

At `t = 1` the Hecke algebra is the group algebra of the symmetric group, and the seminormal
module of a Young diagram `μ` has the character of the span of the polytabloids of `μ`
(`HeckeAlgebraB.Seminormal.trace_yrep_eq_character`): the latter is irreducible, and an element
that absorbs the rows and the columns of reading tableaux of `μ` does not act by zero on it,
while it acts by zero on the seminormal modules of the other diagrams.
-/

open MonoidAlgebra Equiv

namespace YoungDiagram

variable (μ : YoungDiagram)

/-- A standard tableau of shape `μ` gives a numbering of the cells of `μ`. -/
theorem exists_numbering_of_std (P : Std μ.cells.card) (hP : P.shape = μ) :
    ∃ t : μ.cells ≃ Fin μ.cells.card, ∀ a, (t.symm a).1 = P.box a := by
  have hmem : ∀ a, P.box a ∈ μ.cells := fun a => by
    have h : P.box a ∈ P.shape := Std.mem_shape.2 ⟨a, rfl⟩
    rw [hP] at h
    exact (mem_cells _).2 h
  refine ⟨(Equiv.ofBijective (fun a => (⟨P.box a, hmem a⟩ : μ.cells)) ?_).symm, fun a => rfl⟩
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun a b h => P.isStdSeq.1 (congrArg Subtype.val h), by simp⟩

/-- An element of the group algebra that absorbs the rows of `t'` and the columns of `t` does not
act by zero on the polytabloid of `t`. -/
theorem rowSum_apply_ne_zero (t t' : μ.cells ≃ Fin μ.cells.card) :
    (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
      (fibreSum 1 (μ.tabloid t') * of ℚ _ (t.symm.trans t') *
        fibreSum (signRat _) (μ.entryCol t)) (μ.polytabloid ℚ t) ≠ 0 := by
  classical
  intro h
  have hb : (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
      (fibreSum (signRat _) (μ.entryCol t)) (μ.polytabloid ℚ t) =
      ((Finset.univ.filter fun π : Perm (Fin μ.cells.card) =>
        ∀ a, μ.entryCol t (π a) = μ.entryCol t a).card : ℚ) • μ.polytabloid ℚ t := by
    conv_lhs => rw [polytabloid_eq, ← Module.End.mul_apply, ← map_mul, fibreSum_mul_fibreSum,
      map_smul, LinearMap.smul_apply, ← polytabloid_eq]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, map_smul, map_smul,
    Representation.asAlgebraHom_of, placePermutationFun_polytabloid_eq_trans, ← Equiv.trans_assoc,
    Equiv.self_trans_symm, Equiv.refl_trans, smul_eq_zero] at h
  rcases h with h | h
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact h (Finset.mem_univ 1) fun _ => rfl
  · have h1 := congrArg (fun y : ℚ[Fin μ.cells.card → ℕ] => y.coeff (μ.tabloid t')) h
    simp only [coeff_fibreSum_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      MonoidHom.one_apply, one_mul] at h1
    have h2 : ∀ π ∈ Finset.univ.filter (fun π : Perm (Fin μ.cells.card) =>
        ∀ a, μ.tabloid t' (π a) = μ.tabloid t' a),
        (μ.polytabloid ℚ t').coeff (μ.tabloid t' ∘ π) = 1 := by
      intro π hπ
      rw [show μ.tabloid t' ∘ π = μ.tabloid t' from funext (Finset.mem_filter.1 hπ).2,
        coeff_polytabloid_self]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_one, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
    exact h1 (Finset.mem_univ 1) fun _ => rfl

/-- The action of the group algebra on the span of the polytabloids is its action on tabloids. -/
theorem coe_asAlgebraHom_spechtSubrep (z : ℚ[Perm (Fin μ.cells.card)])
    (w : (μ.spechtSubrep ℚ).toSubmodule) :
    ((μ.spechtSubrep ℚ).toRepresentation.asAlgebraHom z w : ℚ[Fin μ.cells.card → ℕ]) =
      (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom z w := by
  induction z using MonoidAlgebra.induction_on with
  | of σ =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    rfl
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Submodule.coe_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Submodule.coe_smul, ha]

end YoungDiagram

namespace HeckeAlgebraB

namespace Seminormal

variable {μ : YoungDiagram}

/-- At the parameter one the products of generators have on the seminormal module of `μ` the
traces of the corresponding permutations on the span of the polytabloids of `μ`. -/
theorem trace_yrep_eq_character_aux (t : ℚˣ) (ht : t = 1) (hq : IsGeneric (t : ℚ))
    (w : List (Fin (μ.cells.card - 1))) :
    LinearMap.trace ℚ _ (yrep hq (⟨μ, rfl⟩ : YD μ.cells.card)
        (w.map (T ((t : ℚ) - 1) (t : ℚ))).prod) =
      (μ.spechtSubrep ℚ).toRepresentation.character
        (w.map (finSwap μ.cells.card)).prod := by
  classical
  have h1 : (t : ℚ) = 1 := by simp [ht]
  let θ := permAlgEquiv (n := μ.cells.card) ((t : ℚ) - 1) (t : ℚ) (by rw [h1, sub_self]) h1
  let σW : HeckeAlgebraB ℚ ((t : ℚ) - 1) t μ.cells.card →ₐ[ℚ]
      Module.End ℚ (μ.spechtSubrep ℚ).toSubmodule :=
    (μ.spechtSubrep ℚ).toRepresentation.asAlgebraHom.comp θ.toAlgHom
  let _ : Module (HeckeAlgebraB ℚ ((t : ℚ) - 1) t μ.cells.card)
      (μ.spechtSubrep ℚ).toSubmodule :=
    Module.compHom _ σW.toRingHom
  have hsmul : ∀ x (y : (μ.spechtSubrep ℚ).toSubmodule),
      (x : HeckeAlgebraB ℚ ((t : ℚ) - 1) t μ.cells.card) • y = σW x y := fun _ _ => rfl
  have : IsScalarTower ℚ (HeckeAlgebraB ℚ ((t : ℚ) - 1) t μ.cells.card)
      (μ.spechtSubrep ℚ).toSubmodule :=
    ⟨fun c a x => by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  obtain ⟨P, hPs, hP⟩ := μ.exists_std_rowReading (rfl : μ.card = μ.cells.card)
  obtain ⟨Q, hQs, hQ⟩ := μ.exists_std_colReading (rfl : μ.card = μ.cells.card)
  obtain ⟨tP, htP⟩ := μ.exists_numbering_of_std P hPs
  obtain ⟨tQ, htQ⟩ := μ.exists_numbering_of_std Q hQs
  -- the span of the polytabloids is a simple module
  have hne : (⟨μ.polytabloid ℚ tQ, Submodule.subset_span ⟨tQ, rfl⟩⟩ :
      (μ.spechtSubrep ℚ).toSubmodule) ≠ 0 := fun h => by
    have := congrArg (fun y : ℚ[Fin μ.cells.card → ℕ] => y.coeff (μ.tabloid tQ))
      (congrArg Subtype.val h)
    simp [YoungDiagram.coeff_polytabloid_self] at this
  have : Nontrivial (μ.spechtSubrep ℚ).toSubmodule := ⟨⟨_, _, hne⟩⟩
  have : IsSimpleModule (HeckeAlgebraB ℚ ((t : ℚ) - 1) t μ.cells.card)
      (μ.spechtSubrep ℚ).toSubmodule := by
    refine @IsSimpleModule.mk _ _ _ _ _ ?_
    refine { exists_pair_ne := exists_pair_ne _, eq_bot_or_eq_top := fun W => ?_ }
    rcases μ.spechtSubrep_eq_bot_or_eq_top
      ((W.restrictScalars ℚ).map (μ.spechtSubrep ℚ).toSubmodule.subtype)
      (Submodule.map_subtype_le _ _) (fun σ u hu => by
        obtain ⟨x, hx, rfl⟩ := hu
        refine ⟨θ.symm (of ℚ _ σ) • x, W.smul_mem _ hx, ?_⟩
        rw [hsmul]
        change ((μ.spechtSubrep ℚ).toRepresentation.asAlgebraHom (θ (θ.symm (of ℚ _ σ))) x :
          ℚ[Fin μ.cells.card → ℕ]) = _
        rw [AlgEquiv.apply_symm_apply, Representation.asAlgebraHom_of]
        rfl) with h | h
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_)
      exact (Submodule.eq_bot_iff _).1 h _ ⟨x, hx, rfl⟩
    · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨y, hy, hyx⟩ := (show (x : ℚ[Fin μ.cells.card → ℕ]) ∈
        (W.restrictScalars ℚ).map (μ.spechtSubrep ℚ).toSubmodule.subtype from by
          rw [h]; exact x.2)
      rwa [Subtype.ext hyx] at hy
  obtain ⟨ν, ⟨e⟩⟩ := Specht.exists_linearEquiv_of_isSimpleModule (m := μ.cells.card) hq
    (μ.spechtSubrep ℚ).toSubmodule
  -- the label of that module is `μ`
  let Z := θ.symm (YoungDiagram.fibreSum 1 (μ.tabloid tP) * of ℚ _ (tQ.symm.trans tP) *
    YoungDiagram.fibreSum (YoungDiagram.signRat _) (μ.entryCol tQ))
  have hθT : ∀ i, θ (T ((t : ℚ) - 1) t i) = of ℚ _ (finSwap μ.cells.card i) :=
    toPermAlgebra_T _ _ _ _
  have hswap : ∀ {g : Fin μ.cells.card → ℕ} {i : Fin (μ.cells.card - 1)},
      g (TensorRep.posL i) = g (TensorRep.posR i) →
        ∀ x, g (finSwap μ.cells.card i x) = g x := by
    intro g i hg x
    change g (swap (TensorRep.posL i) (TensorRep.posR i) x) = g x
    rcases eq_or_ne x (TensorRep.posL i) with rfl | hxa
    · rw [swap_apply_left, hg]
    · rcases eq_or_ne x (TensorRep.posR i) with rfl | hxb
      · rw [swap_apply_right, hg]
      · rw [swap_apply_of_ne_of_ne hxa hxb]
  have hZ : ∀ U V : YoungDiagram.Std μ.cells.card,
      ContentRep.seminormalRep ((isGeneric_iff_admissible t).1 hq) μ.cells.card Z U V ≠ 0 →
        U = P ∧ V = Q := fun U V h => by
    refine ContentRep.eq_of_seminormalRep_ne_zero _ hP hQ (hPs.trans hQs.symm) (fun i hi => ?_)
      (fun i hi => ?_) h
    · apply θ.injective
      have hg : ∀ a, μ.tabloid tP (finSwap μ.cells.card i a) = μ.tabloid tP a :=
        hswap (by simpa [YoungDiagram.tabloid, htP] using hi)
      rw [map_mul, map_smul, AlgEquiv.apply_symm_apply, hθT, ← mul_assoc, ← mul_assoc,
        YoungDiagram.of_mul_fibreSum _ hg, MonoidHom.one_apply, one_smul, h1, one_smul]
    · apply θ.injective
      have hg : ∀ a, μ.entryCol tQ (finSwap μ.cells.card i a) = μ.entryCol tQ a :=
        hswap (by simpa [YoungDiagram.entryCol, htQ] using hi)
      have hs : YoungDiagram.signRat _ (finSwap μ.cells.card i)⁻¹ = -1 := by
        simp [YoungDiagram.signRat, finSwap]
      rw [map_neg, map_mul, AlgEquiv.apply_symm_apply, hθT, mul_assoc,
        YoungDiagram.fibreSum_mul_of _ hg, mul_smul_comm, hs, neg_one_smul]
  have hνμ : ν.1 = μ := by
    by_contra hνne
    have h0 := (Specht.forall_smul_eq_zero_iff_seminormalRep
      ((isGeneric_iff_admissible t).1 hq) hq ν Z).2 fun U V hU _ => by
        by_contra hnz
        exact hνne (hU.symm.trans ((hZ U V hnz).1 ▸ hPs))
    have h2 := congrArg Subtype.val
      (congrArg e (h0 (e.symm ⟨μ.polytabloid ℚ tQ, Submodule.subset_span ⟨tQ, rfl⟩⟩)))
    rw [e.map_smul, e.apply_symm_apply, map_zero, hsmul] at h2
    change ((μ.spechtSubrep ℚ).toRepresentation.asAlgebraHom (θ Z) _ :
      ℚ[Fin μ.cells.card → ℕ]) = 0 at h2
    rw [YoungDiagram.coe_asAlgebraHom_spechtSubrep, AlgEquiv.apply_symm_apply] at h2
    exact μ.rowSum_apply_ne_zero tQ tP h2
  obtain rfl : ν = ⟨μ, rfl⟩ := Subtype.ext hνμ
  -- compare the traces
  have hθw : θ (w.map (T ((t : ℚ) - 1) (t : ℚ))).prod =
      of ℚ _ (w.map (finSwap μ.cells.card)).prod := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => hθT i)
  set x := (w.map (T ((t : ℚ) - 1) (t : ℚ))).prod
  have hconj : (e.restrictScalars ℚ).conj (yrep hq (⟨μ, rfl⟩ : YD μ.cells.card) x) = σW x := by
    refine LinearMap.ext fun y => ?_
    have h2 : e (x • e.symm y) = σW x y := by rw [e.map_smul, e.apply_symm_apply, hsmul]
    exact h2
  have htr := LinearMap.trace_conj' (R := ℚ)
    (yrep hq (⟨μ, rfl⟩ : YD μ.cells.card) x : Module.End ℚ (Specht hq (⟨μ, rfl⟩ : YD μ.cells.card)))
    (e.restrictScalars ℚ)
  refine (htr.symm.trans (congrArg (LinearMap.trace ℚ _) hconj)).trans ?_
  change LinearMap.trace ℚ _ ((μ.spechtSubrep ℚ).toRepresentation.asAlgebraHom (θ x)) = _
  rw [hθw, Representation.asAlgebraHom_of]
  rfl

/-- **The seminormal module at the parameter one is the Specht module of the symmetric group.**
Products of generators have on the seminormal module of `μ` the traces of the corresponding
permutations on the span of the polytabloids of `μ`. -/
theorem trace_yrep_eq_character {n : ℕ} (t : ℚˣ) (ht : t = 1) (hq : IsGeneric (t : ℚ))
    (μ : YoungDiagram) (hμ : μ.card = n) (w : List (Fin (n - 1))) :
    LinearMap.trace ℚ _ (yrep hq (⟨μ, hμ⟩ : YD n) (w.map (T ((t : ℚ) - 1) (t : ℚ))).prod) =
      (μ.spechtSubrep ℚ).toRepresentation.character
        ((finCongr hμ.symm).permCongr (w.map (finSwap n)).prod) := by
  subst hμ
  rw [trace_yrep_eq_character_aux t ht hq w]
  rfl

end Seminormal

end HeckeAlgebraB
