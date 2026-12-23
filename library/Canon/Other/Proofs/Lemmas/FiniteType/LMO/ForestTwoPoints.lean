import Canon.Other.Proofs.Lemmas.FiniteType.LMO.AllPairings
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ForestPairing

/-!
# Forests on twice as many points as trees

`T^n_{2n}` is the sum over all divisions of `2n` points into pairs of the graphs of `n` edges that
join the pairs: each division comes up once for each of its pairs in the recursion.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open LeggedGraph

attribute [local instance] LeggedGraph.LegPairing.fintype

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- The graph of edges which join the points paired by `σ`. -/
def chordGraph {J : Type} (σ : LegPairing J) : LeggedGraph Empty J where
  mate := (Equiv.refl (Empty × Fin 3)).sumCongr σ.1
  mate_mate := by
    rintro (q | j)
    · exact q.1.elim
    · exact congrArg Sum.inr (σ.2.1 j)
  mate_ne := by
    rintro (q | j) h
    · exact q.1.elim
    · exact σ.2.2 j (Sum.inr_injective h)

/-- `T^n_{2n}` is the sum of all pairings. -/
theorem forest_two_mul : ∀ n : ℕ,
    forest R n (2 * n) = ∑ σ : LegPairing (Fin (2 * n)), cls R (chordGraph σ)
  | 0 => by
    have : Subsingleton (LegPairing (Fin (2 * 0))) :=
      ⟨fun σ τ => Subtype.ext (Equiv.ext fun i => i.elim0)⟩
    rw [Fintype.sum_subsingleton _ (⟨1, fun i => i.elim0, fun i => i.elim0⟩ :
      LegPairing (Fin (2 * 0)))]
    show forest R 0 0 = _
    rw [forest, mapLegsCls_cls]
    refine congrArg _ (eq_of_mate ?_)
    rintro (q | j)
    · exact q.1.elim
    · exact j.elim0
  | n + 1 => by
    classical
    set g : LegPairing (Fin (2 * (n + 1))) → LeggedSpace R (Fin (2 * (n + 1))) :=
      fun σ => cls R (chordGraph σ)
    have hterm : ∀ S : Finset (Fin (2 * (n + 1))), forestTerm R n S =
        if S.card = 2 then ∑ σ with ∀ a ∈ S, σ.1 a ∈ S, g σ else 0 := by
      intro S
      have hcard : S.card + Sᶜ.card = 2 * (n + 1) := by simp
      split_ifs with h2
      · have hc : Sᶜ.card = 2 * n := by omega
        set E := finSumEquivOfFinset (s := S) h2 hc
        have hmem := finSumEquivOfFinset_mem S h2 hc
        have hsw : ∀ j : Fin 2, Equiv.swap (0 : Fin 2) 1 j ≠ j := by decide
        let Φ : LegPairing (Fin (2 * n)) → LegPairing (Fin (2 * (n + 1))) := fun τ =>
          LegPairing.congr E ⟨(Equiv.swap 0 1).sumCongr τ.1,
            fun x => by
              rcases x with j | j
              · exact congrArg Sum.inl (Equiv.swap_apply_self (0 : Fin 2) 1 j)
              · exact congrArg Sum.inr (τ.2.1 j),
            fun x => by
              rcases x with j | j
              · exact fun h => hsw j (Sum.inl_injective h)
              · exact fun h => τ.2.2 j (Sum.inr_injective h)⟩
        rw [forestTerm_eq n S E (fun a b h => by simpa [E] using h)
          (fun a b h => by simpa [E] using h) hmem, treeOn_two, forest_two_mul n, map_sum, map_sum]
        refine Finset.sum_bij (fun τ _ => Φ τ) (fun τ _ => ?_) (fun τ _ τ' _ h => ?_)
          (fun σ hσ => ?_) fun τ _ => ?_
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha => ?_⟩
          obtain ⟨x | x, rfl⟩ := E.surjective a
          · rw [LegPairing.congr_apply]
            exact (hmem _).2 rfl
          · simpa using (hmem _).1 ha
        · have h₁ := (LegPairing.congr E).injective h
          refine Subtype.ext (Equiv.ext fun j => ?_)
          exact Sum.inr_injective
            (Equiv.congr_fun (Subtype.ext_iff.1 h₁) (Sum.inr j : Fin 2 ⊕ Fin (2 * n)))
        · have hS := (Finset.mem_filter.1 hσ).2
          set π := (LegPairing.congr E).symm σ
          have hπ : ∀ x, E (π.1 x) = σ.1 (E x) := fun x => by
            rw [← LegPairing.congr_apply E π x, Equiv.apply_symm_apply]
          have hinl : Set.MapsTo π.1 (Set.range Sum.inl) (Set.range Sum.inl) := by
            rintro _ ⟨j, rfl⟩
            have h := hS _ ((hmem (.inl j)).2 rfl)
            rw [← hπ] at h
            rcases hx : π.1 (.inl j) with i | i
            · exact ⟨i, rfl⟩
            · rw [hx] at h
              simpa using (hmem _).1 h
          obtain ⟨⟨π₁, π₂⟩, hπ₁₂⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hinl
          replace hπ₁₂ : π₁.sumCongr π₂ = π.1 := hπ₁₂
          have h₂ : ∀ j, π₂ (π₂ j) = j ∧ π₂ j ≠ j := fun j => by
            have e := π.2.1 (.inr j)
            have e' := π.2.2 (.inr j)
            rw [← hπ₁₂] at e e'
            simpa using And.intro e e'
          refine ⟨⟨π₂, fun j => (h₂ j).1, fun j => (h₂ j).2⟩, Finset.mem_univ _, ?_⟩
          refine ((LegPairing.congr E).eq_symm_apply).1 (Subtype.ext ?_)
          show (Equiv.swap (0 : Fin 2) 1).sumCongr π₂ = π.1
          have h₁ : π₁ = Equiv.swap 0 1 := by
            have e : ∀ j, π₁ j ≠ j := fun j he => π.2.2 (.inl j) (by
              rw [← hπ₁₂]
              simpa using he)
            exact (by decide : ∀ π : Equiv.Perm (Fin 2), (∀ j, π j ≠ j) → π = Equiv.swap 0 1) π₁ e
          rw [← hπ₁₂, h₁]
        · rw [unionCls_cls, mapLegsCls_cls,
            ← cls_mapVertices _ (Equiv.sumEmpty Empty Empty)]
          refine congrArg _ (eq_of_mate ?_)
          rintro (q | a)
          · exact q.1.elim
          · obtain ⟨x, rfl⟩ := E.surjective a
            refine Eq.trans ?_ (congrArg Sum.inr (LegPairing.congr_apply E _ x)).symm
            rw [mapVertices, rewire, map_mate_apply, mapLegs, map_mate_apply]
            simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_symm,
              Equiv.coe_refl, id_eq, Equiv.symm_apply_apply]
            rcases x with j | j
            · rw [show (Sum.inr (Sum.inl j) : LeggedPort (Empty ⊕ Empty) (Fin 2 ⊕ Fin (2 * n))) =
                unionPorts (.inl (.inr j)) from rfl, union_mate_inl]
              fin_cases j <;> rfl
            · rw [show (Sum.inr (Sum.inr j) : LeggedPort (Empty ⊕ Empty) (Fin 2 ⊕ Fin (2 * n))) =
                unionPorts (.inr (.inr j)) from rfl, union_mate_inr]
              rfl
      · rcases lt_or_gt_of_ne h2 with h | h
        · simp [forestTerm, blockTerm, treeOn_eq_zero (R := R) h]
        · simp [forestTerm, blockTerm, forest_eq_zero (R := R) (show Sᶜ.card < 2 * n by omega)]
    have hcount : ∀ σ : LegPairing (Fin (2 * (n + 1))),
        (Finset.univ.filter fun S : Finset (Fin (2 * (n + 1))) =>
          S.card = 2 ∧ ∀ a ∈ S, σ.1 a ∈ S).card = n + 1 := fun σ => by
      have h := (card_closedBlocks σ.1 σ.2.1 σ.2.2).2
      rw [Fintype.card_fin] at h
      have h' : 2 * (Finset.univ.filter fun S : Finset (Fin (2 * (n + 1))) =>
          S.card = 2 ∧ ∀ a ∈ S, σ.1 a ∈ S).card = 2 * (n + 1) := by convert h
      omega
    rw [forest_succ, Finset.sum_congr rfl fun S _ => hterm S, ← Finset.sum_filter,
      Finset.sum_comm' (t' := Finset.univ)
        (s' := fun σ => Finset.univ.filter fun S => S.card = 2 ∧ ∀ a ∈ S, σ.1 a ∈ S)
        (by intro S σ; simp), Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_const, hcount, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      ← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul,
      show (1 / ((n : ℚ) + 1)) * ((n + 1 : ℕ) : ℚ) = 1 by push_cast; field_simp, map_one, one_smul]

end Canon.FiniteType.LMO
