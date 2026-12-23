import Canon.Lemmas.QuantumAffine.Composition
import Canon.Lemmas.QuantumAffine.NodeSimple

/-!
# The decomposition of a character at one node

The dimensions of the eigenspaces of a module for the currents at node `i` are a nonnegative
combination of lifted rank-one characters of `i`-dominant monomials.
-/

open Module

namespace QuantumAffine

universe w

variable {K I : Type*} {V : Type w} [Field K] [AddCommGroup V] [Module K V]

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

/-- The currents at node `i` of an action, with those at the other nodes replaced by zero. -/
noncomputable def onlyAt [DecidableEq I] (A : LoopAction C d q V) (i : I) : LoopAction C d q V where
  xPlus j n := if j = i then A.xPlus j n else 0
  xMinus j n := if j = i then A.xMinus j n else 0
  cartan := A.cartan
  cartan_comm := A.cartan_comm
  cartan_zero_mul := A.cartan_zero_mul
  lowering_exchange j := by
    by_cases h : j = i
    · simpa [h] using A.lowering_exchange i
    · refine ⟨?_, ?_, ?_⟩ <;> simp [h]
  raising_exchange j := by
    by_cases h : j = i
    · simpa [h] using A.raising_exchange i
    · refine ⟨?_, ?_, ?_⟩ <;> simp [h]
  commutator_ne j k n m h := by
    split_ifs
    · exact A.commutator_ne j k n m h
    all_goals first | exact Commute.zero_left _ | exact Commute.zero_right _
  commutator j := by
    by_cases h : j = i
    · simpa [h] using A.commutator i
    · exact Or.inl fun n => by simp [h]

/-- `onlyAt i` has currents at node `i` only. -/
theorem onlyNode_onlyAt [DecidableEq I] (A : LoopAction C d q V) (i : I) :
    (A.onlyAt i).OnlyNode i := fun j hj n => by simp [onlyAt, hj]

/-- `onlyAt i` keeps the commutator at node `i`. -/
theorem fullAt_onlyAt [DecidableEq I] {A : LoopAction C d q V} {i : I} (h : A.FullAt i) :
    (A.onlyAt i).FullAt i := fun n m => by simpa [onlyAt] using! h n m

variable [Fintype I] [DecidableEq I]

/-- **Decomposition at a node.** If every singular eigenvector modulo a stable subspace has
`i`-dominant monomial, and `L m` lifts the character of every simple rank-one module whose highest
monomial is the restriction of `m`, then the dimensions of the eigenspaces are a nonnegative
combination of the `L m` with `i`-dominant monomials `m` of the module. -/
theorem exists_node_decomposition [IsAlgClosed K] [FiniteDimensional K V]
    (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hd : ∀ i, 0 < d i)
    (hq : ¬ IsOfFinOrder q) (hsh : ShortStrings C d) (A : LoopAction C d q V) {i : I}
    (hA : A.OnlyNode i) (hf : A.FullAt i) {dom : (I × Kˣ →₀ ℤ) → Prop}
    (hhigh : ∀ N, A.IsStable N → ∀ (v : V) (p : CartanIndex I → K), v ∉ N →
      (∀ j n, A.xPlus j n v ∈ N) → (∀ x, A.cartan x v - p x • v ∈ N) →
        ∃ m, dom m ∧ p = monomialEigen d q m)
    {L : (I × Kˣ →₀ ℤ) → (I × Kˣ →₀ ℤ) → ℕ}
    (hLoff : ∀ m r, dom m → L m r ≠ 0 → ∃ n, r = m + nodeRoots C d q i n)
    (hL : ∀ m, dom m → ∀ (W : Type w) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (B : LoopAction (fun _ _ : Unit => (2 : ℤ)) (fun _ => 1) (q ^ d i) W) (u : W),
      B.IsFull → B.IsSimple → u ≠ 0 → (∀ j n, B.xPlus j n u = 0) →
      (∀ x, B.cartan x u = monomialEigen (fun _ => 1) (q ^ d i) (nodeExponent i m) x • u) →
      ∀ n, L m (m + nodeRoots C d q i n) =
        finrank K (B.lSpace (monomialEigen (fun _ => 1) (q ^ d i)
          (nodeExponent i (m + nodeRoots C d q i n))))) :
    ∃ coeff : (I × Kˣ →₀ ℤ) →₀ ℕ,
      (∀ m ∈ coeff.support, dom m ∧ A.lSpace (monomialEigen d q m) ≠ ⊥) ∧
      (∀ p, A.lSpace p ≠ ⊥ → ∃ r, p = monomialEigen d q r) ∧
      ∀ r, finrank K (A.lSpace (monomialEigen d q r)) = coeff.sum fun m k => k * L m r := by
  classical
  let P : ((CartanIndex I → K) → ℕ) → Prop := fun f =>
    ∃ coeff : (I × Kˣ →₀ ℤ) →₀ ℕ,
      (∀ m ∈ coeff.support, dom m ∧ f (monomialEigen d q m) ≠ 0) ∧
      (∀ p, f p ≠ 0 → ∃ r, p = monomialEigen d q r) ∧
      ∀ r, f (monomialEigen d q r) = coeff.sum fun m k => k * L m r
  suffices h : P fun p => finrank K (A.lSpace p) by
    simpa only [P, ne_eq, Submodule.finrank_eq_zero] using h
  refine A.dimension_induction ⟨0, by simp, by simp, by simp⟩ ?_ ?_
  · rintro f g ⟨cf, hf1, hf2, hf3⟩ ⟨cg, hg1, hg2, hg3⟩
    refine ⟨cf + cg, fun m hm => ?_, fun p hp => ?_, fun r => ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
      · exact ⟨(hf1 m h).1, by have := (hf1 m h).2; simp only [Pi.add_apply]; omega⟩
      · exact ⟨(hg1 m h).1, by have := (hg1 m h).2; simp only [Pi.add_apply]; omega⟩
    · by_cases h : f p = 0
      · exact hg2 p (by simpa [h] using hp)
      · exact hf2 p h
    · rw [Finsupp.sum_add_index' (h := fun m k => k * L m r) (fun m => Nat.zero_mul _) (fun m a b => Nat.add_mul a b _),
        Pi.add_apply, hf3, hg3]
  intro N M hN hM hMN hsimple
  set hS := hN.comap_subtype hM
  set Q := LoopAction.quotient hS
  have hQA : Q.OnlyNode i := (hA.restrict hN).quotient hS
  have hQf : Q.FullAt i := (hf.restrict hN).quotient hS
  have : Nontrivial (N ⧸ M.comap N.subtype) := Submodule.Quotient.nontrivial_iff.mpr fun h =>
    hMN.not_ge fun u hu => (h.symm ▸ Submodule.mem_top : (⟨u, hu⟩ : N) ∈ M.comap N.subtype)
  obtain ⟨v, p, hv0, hvp, hv⟩ := Q.exists_singular_eigenvector (hdiag i) (hd i) hq hQA
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ v
  obtain ⟨m, hdom, rfl⟩ := hhigh M hM (u : V) p (fun hu => hv0 ((Submodule.Quotient.mk_eq_zero _).mpr hu))
    (fun j n => (Submodule.Quotient.mk_eq_zero (M.comap N.subtype)
      (x := (LoopAction.restrict hN).xPlus j n u)).mp (hvp j n))
    (fun x => (Submodule.Quotient.eq (M.comap N.subtype)
      (x := (LoopAction.restrict hN).cartan x u) (y := p x • u)).mp (hv x))
  obtain ⟨hB, hcoset, hspace⟩ := Q.rankOne_of_simple hdiag hoff hd hq hsh hQA hQf hsimple hv0 hv hvp
  have hval : ∀ r, finrank K (Q.lSpace (monomialEigen d q r)) = L m r := by
    intro r
    by_cases hr : ∃ n, r = m + nodeRoots C d q i n
    · obtain ⟨n, rfl⟩ := hr
      rw [hL m hdom _ (Q.rankOne i (hdiag i) hQf) _ (Q.isFull_rankOne i (hdiag i) hQf) hB hv0
        (fun _ n => hvp i n) (fun x => ?_) n, hspace]
      rw [monomialEigen_nodeExponent]
      exact hv (nodeIndex i x)
    · rw [not_not.mp fun h => hr (hLoff m r hdom h),
        Submodule.finrank_eq_zero.mpr (not_not.mp fun h => hr (hcoset r h))]
  refine ⟨Finsupp.single m 1, fun r hr => ?_, fun p' hp' => ?_, fun r => ?_⟩
  · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hr)
    refine ⟨hdom, fun h0 => hv0 ((Submodule.mem_bot K).mp ?_)⟩
    rw [← Submodule.finrank_eq_zero.mp h0]
    exact (Submodule.mem_iInf _).mpr fun x =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr (hv x))
  · by_contra hne
    push Not at hne
    refine hp' (Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun w hw => ?_))
    refine Submodule.disjoint_def.mp (Q.iSupIndep_lSpace p') w hw ?_
    have hd' : ∀ j, (q : K) ^ d j - ((q : K) ^ d j)⁻¹ ≠ 0 := fun j => sub_inv_pow_ne_zero hq (hd j)
    refine (iSup_le fun k => (Q.layer_le_nodeCoset hdiag hoff hd hq hQA hv k).trans
      (iSup₂_le fun r _ => le_biSup Q.lSpace (fun he => hne r he.symm)) :
      (⨆ k, Q.layer _ k) ≤ Q.otherSpaces p') ((Q.iSup_layer_eq_top hd' hv hvp hv0 hsimple).symm ▸
        Submodule.mem_top)
  · rw [Finsupp.sum_single_index (h := fun m' k => k * L m' r) (Nat.zero_mul _), one_mul]
    exact hval r

end LoopAction

end QuantumAffine
