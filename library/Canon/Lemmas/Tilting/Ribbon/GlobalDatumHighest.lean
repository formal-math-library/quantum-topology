/-
A member of maximal weight of a global datum is a highest weight vector.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.IntegralFree.Free

/-!
# Highest weight vectors among the members of a global datum

Let `D` be a global datum on a module `M` of the generic quantum group of a Cartan datum of
finite type.

* `Tilting.GlobalDatum.eq_zero_of_mem_weightSpace`: a vector of `M` whose weight is not the
  weight of a member of the basis is `0`.
* `Tilting.GlobalDatum.exists_forall_wt_ne`: some member `G b` has a maximal weight: no member
  has the weight of `G b` raised by a simple root.
* `Tilting.GlobalDatum.exists_isHighestWeightVector`: a nonempty global datum has a member that
  is a highest weight vector of a dominant weight.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

namespace GlobalDatum

/-- The value at `μ` of a sum of simple roots is the sum of the values. -/
theorem sum_map_pairing_apply (w : List I) (μ : I →₀ ℤ) :
    (w.map (RootDatum.rootLattice C).pairing).sum μ =
      (w.map fun j => (RootDatum.rootLattice C).pairing j μ).sum := by
  induction w with
  | nil => simp
  | cons j w ih => rw [List.map_cons, List.sum_cons, AddMonoidHom.add_apply, ih, List.map_cons,
      List.sum_cons]

/-- A vector whose weight is not the weight of a member of the basis of a global datum is `0`:
the module is the sum of the weight spaces of the members, and the weight spaces of a module
over the generic quantum group are independent. -/
theorem eq_zero_of_mem_weightSpace (D : GlobalDatum C M) {μ : (I →₀ ℤ) →+ ℤ} {x : M}
    (hx : x ∈ weightSpace (genericParameter ℚ) (RootDatum.rootLattice C) M μ)
    (hμ : ∀ b, D.wt b ≠ μ) : x = 0 := by
  have hind := iSupIndep_weightSpace (q := genericParameter ℚ) (R := RootDatum.rootLattice C)
    (V := M) Uq.genericParameter_pow_ne_one
  have hle : (⊤ : Submodule (RatFunc ℚ) M) ≤ ⨆ ν, ⨆ (_ : ν ≠ μ),
      weightSpace (genericParameter ℚ) (RootDatum.rootLattice C) M ν := by
    rw [← D.span_eq_top, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact Submodule.mem_iSup_of_mem (D.wt b)
      (Submodule.mem_iSup_of_mem (hμ b) (D.mem_weightSpace b))
  exact Submodule.disjoint_def.1 (hind μ) x hx (hle Submodule.mem_top)

/-- A nonempty global datum for a Cartan datum of finite type has a member of maximal weight:
no member has the weight of this one raised by a simple root.  (Among the members, take one for
which the fewest members have a weight above its own; a sum of simple roots over a nonempty
word is not `0`.) -/
theorem exists_forall_wt_ne [Fintype I] (hC : C.IsFiniteType) (D : GlobalDatum C M)
    [Nonempty D.ι] :
    ∃ b : D.ι, ∀ (i : I) (b' : D.ι),
      D.wt b' ≠ D.wt b + (RootDatum.rootLattice C).pairing i := by
  classical
  have := D.fintype
  have hsep := LatticeDatum.separates_rootLattice C hC
  let S : D.ι → Finset D.ι := fun b => Finset.univ.filter fun b' =>
    ∃ w : List I, D.wt b' = D.wt b + (w.map (RootDatum.rootLattice C).pairing).sum
  have hS : ∀ b b', b' ∈ S b ↔
      ∃ w : List I, D.wt b' = D.wt b + (w.map (RootDatum.rootLattice C).pairing).sum := by
    intro b b'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ (fun b => (S b).card)
    Finset.univ_nonempty
  refine ⟨b, fun i b' h => ?_⟩
  have hsub : S b' ⊆ S b := by
    intro b'' hb''
    obtain ⟨w, hw⟩ := (hS b' b'').1 hb''
    refine (hS b b'').2 ⟨i :: w, ?_⟩
    rw [hw, h, List.map_cons, List.sum_cons, add_assoc]
  have hmem : b ∈ S b := (hS b b).2 ⟨[], by simp⟩
  have hnot : b ∉ S b' := by
    intro hbb
    obtain ⟨w, hw⟩ := (hS b' b).1 hbb
    rw [h, add_assoc] at hw
    have h0 : ((i :: w).map (RootDatum.rootLattice C).pairing).sum = 0 := by
      rw [List.map_cons, List.sum_cons]
      exact (add_eq_left.1 hw.symm)
    obtain ⟨μ, hμ⟩ := hsep (i :: w) (List.cons_ne_nil i w)
    rw [← sum_map_pairing_apply, h0] at hμ
    exact hμ rfl
  have hlt : (S b').card < (S b).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨b, hmem, hnot⟩)
  exact absurd (hb b' (Finset.mem_univ b')) (not_le.2 hlt)

/-- A nonempty global datum has a member that is a highest weight vector, of a dominant weight
with labels `n`.  A member `G b` of maximal weight is killed by every `E_i`, because `E_i (G b)`
has the weight of `G b` raised by the `i`-th simple root, which is not the weight of a member;
the labels of its weight are natural numbers because the module is finite-dimensional. -/
theorem exists_isHighestWeightVector [Fintype I] (hC : C.IsFiniteType) (D : GlobalDatum C M)
    [Nonempty D.ι] :
    ∃ (b : D.ι) (n : I → ℕ), IsHighestWeightVector (genericParameter ℚ) (RootDatum.rootLattice C)
      M (C.weight fun i => (n i : ℤ)) (D.G b) := by
  classical
  have hfd : FiniteDimensional (RatFunc ℚ) M := by
    have := D.fintype
    refine Module.finite_def.2 ?_
    rw [← D.span_eq_top]
    exact Submodule.fg_span (Set.finite_range D.G)
  have hq : ∀ n : ℕ, n ≠ 0 → genericParameter ℚ ^ n ≠ 1 := Uq.genericParameter_pow_ne_one
  obtain ⟨b, hb⟩ := D.exists_forall_wt_ne hC
  have hv0 : D.G b ≠ 0 := D.linearIndependent.ne_zero b
  have hE : ∀ i, Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • D.G b = 0 :=
    fun i => D.eq_zero_of_mem_weightSpace (E_smul_mem_weightSpace (D.mem_weightSpace b) i)
      fun b' => hb i b'
  have hint : ∀ i, (C.d i : ℤ) ∣ D.wt b (Finsupp.single i 1) := by
    intro i
    have h := D.dvd_wt b i
    rwa [LatticeDatum.rootLattice_root] at h
  obtain ⟨x, hx⟩ := CartanDatum.exists_weight_eq C hint
  have hpre := Uq.isPreRep_rep (genericParameter ℚ) (RootDatum.rootLattice C) M
  have hdom : ∀ i, 0 ≤ x i := by
    intro i
    have hK : Uq.rep (genericParameter ℚ) (RootDatum.rootLattice C) M
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          ((RootDatum.rootLattice C).root i)) (D.G b) =
        ((genericParameter ℚ ^ ((C.d i : ℤ) * x i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • D.G b := by
      rw [Uq.rep_apply, D.mem_weightSpace b ((RootDatum.rootLattice C).root i), hx,
        LatticeDatum.weight_rootLattice_root]
    obtain ⟨m, hm⟩ := (Words.isQuantumSl2Triple hpre i).eigenvalue_of_primitive
      (Words.pow_d_not_root hq i) hv0 (hE i) hK
    have hsq : ((genericParameter ℚ ^ ((C.d i : ℤ) * x i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 =
        (((genericParameter ℚ ^ C.d i) ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 := by
      rcases hm with hm | hm <;> rw [hm]
      rw [neg_sq]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul,
      ← zpow_natCast, ← zpow_mul, ← zpow_natCast (genericParameter ℚ)] at hsq
    have h2 := Words.zpow_injective_of_not_root hq (Units.ext hsq)
    have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    have h3 : (C.d i : ℤ) * x i = (C.d i : ℤ) * m := by
      push_cast at h2
      linarith
    rw [mul_left_cancel₀ hd.ne' h3]
    exact Int.natCast_nonneg m
  refine ⟨b, fun i => (x i).toNat, hv0, ?_, hE⟩
  have hfun : (fun i => ((x i).toNat : ℤ)) = x := funext fun i => Int.toNat_of_nonneg (hdom i)
  rw [hfun, ← hx]
  exact D.mem_weightSpace b

end GlobalDatum

end Tilting
