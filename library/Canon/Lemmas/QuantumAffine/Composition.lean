import Canon.Lemmas.QuantumAffine.Lowering
import Canon.Lemmas.QuantumAffine.Subquotient
import Canon.Lemmas.QuantumAffine.Node

/-!
# Induction over simple subquotients

A property of dimension functions of joint generalised eigenspaces that is closed under sums holds
for a finite-dimensional module as soon as it holds for its simple subquotients.
-/

open Module

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} {A : LoopAction C d q V} {N : Submodule K V}

/-- The zero subspace is stable. -/
theorem isStable_bot : A.IsStable (⊥ : Submodule K V) :=
  ⟨fun _ _ => bot_le, fun _ _ => bot_le, fun _ => bot_le⟩

/-- A stable subspace inside a stable subspace. -/
theorem IsStable.comap_subtype {M : Submodule K V} (hN : A.IsStable N) (hM : A.IsStable M) :
    (restrict hN).IsStable (M.comap N.subtype) :=
  ⟨fun i n _ hu => hM.xPlus i n hu, fun i n _ hu => hM.xMinus i n hu,
    fun x _ hu => hM.cartan x hu⟩

/-- The commutator at a node passes to stable subspaces. -/
theorem FullAt.restrict {i : I} (hN : A.IsStable N) (h : A.FullAt i) :
    (restrict hN).FullAt i := fun n m => LinearMap.ext fun w => Subtype.ext <| by
  have h1 := LinearMap.congr_fun (h n m) (w : V)
  simp only [cartanDifference] at h1 ⊢
  split_ifs at h1 ⊢ <;> exact h1

/-- The commutator at a node passes to quotients. -/
theorem FullAt.quotient {i : I} (hN : A.IsStable N) (h : A.FullAt i) :
    (quotient hN).FullAt i := fun n m => Submodule.linearMap_qext N <| LinearMap.ext fun w => by
  have h1 := congrArg N.mkQ (LinearMap.congr_fun (h n m) w)
  simp only [cartanDifference] at h1 ⊢
  split_ifs at h1 ⊢ <;> exact h1

/-- Currents at one node only, on a stable subspace. -/
theorem OnlyNode.restrict {i : I} (hN : A.IsStable N) (h : A.OnlyNode i) :
    (restrict hN).OnlyNode i := fun j hj n =>
  ⟨LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun (h j hj n).1 (w : V)),
    LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun (h j hj n).2 (w : V))⟩

/-- Currents at one node only, on a quotient. -/
theorem OnlyNode.quotient {i : I} (hN : A.IsStable N) (h : A.OnlyNode i) :
    (quotient hN).OnlyNode i := fun j hj n =>
  ⟨Submodule.linearMap_qext N <| LinearMap.ext fun w =>
      congrArg N.mkQ (LinearMap.congr_fun (h j hj n).1 w),
    Submodule.linearMap_qext N <| LinearMap.ext fun w =>
      congrArg N.mkQ (LinearMap.congr_fun (h j hj n).2 w)⟩

/-- **Induction over simple subquotients.** A property of functions of the eigenvalues that holds
for zero, is closed under sums and holds for the dimension functions of the simple subquotients
holds for that of the whole module. -/
theorem dimension_induction [IsAlgClosed K] [FiniteDimensional K V] (A : LoopAction C d q V)
    {P : ((CartanIndex I → K) → ℕ) → Prop} (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (simple : ∀ (N M : Submodule K V) (hN : A.IsStable N) (hM : A.IsStable M), M < N →
      (LoopAction.quotient (hN.comap_subtype hM)).IsSimple →
        P fun p => finrank K ((LoopAction.quotient (hN.comap_subtype hM)).lSpace p)) :
    P fun p => finrank K (A.lSpace p) := by
  suffices h : ∀ (k : ℕ) (N : Submodule K V) (hN : A.IsStable N), finrank K N = k →
      P fun p => finrank K ((LoopAction.restrict hN).lSpace p) by
    have htop := h _ ⊤ isStable_top rfl
    convert htop using 2 with p
    rw [finrank_lSpace_add (A := A) isStable_top p]
    have : Subsingleton (V ⧸ (⊤ : Submodule K V)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Module.finrank_zero_of_subsingleton (M := ((LoopAction.quotient _).lSpace p)), add_zero]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro N hN hk
    by_cases hb : N = ⊥
    · subst hb
      convert zero using 1
      funext p
      exact Module.finrank_zero_of_subsingleton
    · obtain ⟨M, ⟨hM, hMN⟩, hmax⟩ := (wellFounded_gt (α := Submodule K V)).has_min
        {M | A.IsStable M ∧ M < N} ⟨⊥, isStable_bot, bot_lt_iff_ne_bot.mpr hb⟩
      have hS := hN.comap_subtype hM
      have hq : (LoopAction.quotient hS).IsSimple := by
        intro W hp hm hc
        set W' := (W.comap (M.comap N.subtype).mkQ).map N.subtype with hW'
        have hW'st : A.IsStable W' := by
          refine ⟨fun i n => ?_, fun i n => ?_, fun x => ?_⟩ <;> rintro _ ⟨u, hu, rfl⟩
          · exact ⟨_, hp i n hu, rfl⟩
          · exact ⟨_, hm i n hu, rfl⟩
          · exact ⟨_, hc x hu, rfl⟩
        have hMW : M ≤ W' := fun u hu => ⟨⟨u, hMN.le hu⟩, by
          show (M.comap N.subtype).mkQ ⟨u, hMN.le hu⟩ ∈ W
          rw [show (M.comap N.subtype).mkQ ⟨u, hMN.le hu⟩ = 0 from
            (Submodule.Quotient.mk_eq_zero _).mpr hu]
          exact W.zero_mem, rfl⟩
        by_cases hWN : W' = N
        · refine Or.inr (eq_top_iff.mpr fun z _ => ?_)
          obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ z
          obtain ⟨u', hu', he⟩ := (hWN.symm ▸ u.2 : (u : V) ∈ W')
          exact Subtype.ext he ▸ hu'
        · have hle : W' ≤ N := Submodule.map_subtype_le _ _
          have hWM : W' = M := by
            by_contra hne
            exact hmax W' ⟨hW'st, lt_of_le_of_ne hle hWN⟩ (lt_of_le_of_ne hMW (Ne.symm hne))
          refine Or.inl (eq_bot_iff.mpr fun z hz => ?_)
          obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ z
          exact (Submodule.Quotient.mk_eq_zero _).mpr (hWM ▸ ⟨u, hz, rfl⟩ : (u : V) ∈ M)
      have hlt : finrank K M < k := hk ▸ Submodule.finrank_lt_finrank_of_lt hMN
      convert add _ _ (ih _ hlt M hM rfl) (simple N M hN hM hMN hq) using 1
      funext p
      rw [Pi.add_apply, finrank_lSpace_add (A := LoopAction.restrict hN) hS p]
      congr 1
      have h1 := Submodule.finrank_map_subtype_eq M ((LoopAction.restrict hM).lSpace p)
      have h2 := Submodule.finrank_map_subtype_eq (M.comap N.subtype)
        ((LoopAction.restrict hS).lSpace p)
      have h3 := Submodule.finrank_map_subtype_eq N
        (((LoopAction.restrict hS).lSpace p).map (M.comap N.subtype).subtype)
      have heq : (((LoopAction.restrict hS).lSpace p).map (M.comap N.subtype).subtype).map
          N.subtype = ((LoopAction.restrict hM).lSpace p).map M.subtype := by
        ext u
        simp only [Submodule.mem_map, mem_lSpace_restrict, Submodule.coe_subtype]
        constructor
        · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨⟨_, z.2⟩, hz, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨w, hMN.le w.2⟩, ⟨⟨⟨w, hMN.le w.2⟩, w.2⟩, hw, rfl⟩, rfl⟩
      rw [← h2, ← h3, ← h1, heq]

end LoopAction

end QuantumAffine
