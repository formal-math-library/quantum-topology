/-
Principal parts of large degree on a curve field, in every characteristic.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# Principal parts in large degree

For a divisor `D` of large degree every principal part at one place is that of a function which is
bounded by `D` at all other places.  As the first cohomology of the rings is finite dimensional, one
divisor bounds representatives of a basis; by Riemann–Roch every divisor of large degree is larger
than this one up to a principal divisor.

## Main results

* `CurveField.Divisible.exists_forall_mem_principalPart`: one divisor bounds all adeles.
* `CurveField.Divisible.exists_forall_exists_sub_mem`: the principal parts.
-/

open AlgebraicSet CurveField Module

namespace StatementNotions.CurveField.Divisible

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The lattices of a divisor grow with it. -/
theorem divisorLattice_mono {D E : Place k K →₀ ℤ} {x : Place k K} (h : D x ≤ E x) :
    divisorLattice D x ≤ divisorLattice E x := fun _ =>
  Or.imp_right (neg_le_neg h).trans

/-- Every adele is bounded by an effective divisor. -/
theorem exists_mem_boundedAdeles {a : Place k K → K}
    (ha : a ∈ adeles (regular : Place k K → Submodule k K)) :
    ∃ D : Place k K →₀ ℤ, 0 ≤ D ∧ a ∈ boundedAdeles (divisorLattice D) := by
  classical
  refine ⟨Finsupp.ofSupportFinite (fun x => if a x ∈ x.ring then 0 else -ord x (a x))
    (ha.subset fun x hx h => hx (if_pos h)), fun x => ?_, mem_boundedAdeles.2 fun x => ?_⟩
  · rw [Finsupp.ofSupportFinite_coe]
    split_ifs with h
    · exact le_rfl
    · exact (neg_pos.2 (ord_neg_of_notMem x h)).le
  · rw [divisorLattice, Finsupp.ofSupportFinite_coe]
    split_ifs with h
    · rwa [neg_zero, ordGE_zero]
    · exact Or.inr (neg_neg _).le

variable [IsAlgClosed k] [IsCurveField k K]

variable (k K) in
/-- **One divisor bounds all adeles** up to functions. -/
theorem exists_forall_mem_principalPart : ∃ D : Place k K →₀ ℤ,
    adeles (regular : Place k K → Submodule k K) ≤ principalPart (divisorLattice D) := by
  have : Module.Finite k (H1 (regular : Place k K → Submodule k K)) := finiteDimensional_H1_regular
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := H1 (regular : Place k K → Submodule k K))
  choose r hr using fun s : H1 (regular : Place k K → Submodule k K) => Submodule.mkQ_surjective _ s
  choose E hE0 hE using fun s => exists_mem_boundedAdeles (r s).2
  refine ⟨∑ s ∈ S, E s, ?_⟩
  set D := ∑ s ∈ S, E s
  have hED : ∀ s ∈ S, E s ≤ D := fun s hs => Finset.single_le_sum (fun i _ => hE0 i) hs
  have h0 : (0 : Place k K →₀ ℤ) ≤ D := Finset.sum_nonneg fun i _ => hE0 i
  have hle : principalPart (regular : Place k K → Submodule k K) ≤
      principalPart (divisorLattice D) := sup_le_sup_right (fun a ha => mem_boundedAdeles.2 fun x =>
    divisorLattice_mono (D := 0) (h0 x) (by
      rw [divisorLattice, Finsupp.zero_apply, neg_zero, ordGE_zero]
      exact mem_boundedAdeles.1 ha x)) _
  intro a ha
  have h1 : (Submodule.mkQ _ ⟨a, ha⟩ : H1 (regular : Place k K → Submodule k K)) ∈
      Submodule.span k (S : Set (H1 (regular : Place k K → Submodule k K))) := hS ▸ trivial
  have h2 : Submodule.span k (S : Set (H1 (regular : Place k K → Submodule k K))) ≤
      ((principalPart (divisorLattice D)).comap (adeles regular).subtype).map
        (Submodule.mkQ _) := Submodule.span_le.2 fun s hs => ⟨r s, Submodule.mem_sup_left <|
    mem_boundedAdeles.2 fun x => divisorLattice_mono (hED s hs x) (mem_boundedAdeles.1 (hE s) x),
      hr s⟩
  obtain ⟨b, hb, hba⟩ := h2 h1
  have h3 := hle (Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 hba))
  have h4 := Submodule.sub_mem _ (Submodule.mem_comap.1 hb) h3
  simpa using h4

variable (k K) in
/-- **Principal parts in large degree.** -/
theorem exists_forall_exists_sub_mem : ∃ d : ℤ, ∀ D : Place k K →₀ ℤ, d ≤ degree D →
    ∀ (z : Place k K) (c : K), ∃ f : K, c - f ∈ divisorLattice D z ∧
      ∀ x, x ≠ z → f ∈ divisorLattice D x := by
  classical
  obtain ⟨E, hE⟩ := exists_forall_mem_principalPart k K
  refine ⟨degree E + genus k K, fun D hD z c => ?_⟩
  -- a function that makes `D` larger than `E`
  have h1 := chi_divisorLattice (D - E)
  rw [chi, show degree (D - E) = degree D - degree E from
    Finsupp.sum_sub_index fun _ _ _ => rfl] at h1
  have h2 : H0 (divisorLattice (D - E)) ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  have hgE : ∀ x (h : K), h ∈ divisorLattice E x → h * g ∈ divisorLattice D x := fun x h hh => by
    have h3 := mul_mem_ordGE hh (mem_H0.1 hg x)
    rwa [Finsupp.sub_apply, ← neg_add, add_sub_cancel] at h3
  have h3 : Pi.single z (c * g⁻¹) ∈ adeles (regular : Place k K → Submodule k K) :=
    (Set.finite_singleton z).subset fun x hx => by_contra fun hne => hx (by
      rw [Pi.single_eq_of_ne hne]
      exact zero_mem _)
  obtain ⟨β, hβ, _, ⟨f, rfl⟩, hf⟩ := Submodule.mem_sup.1 (hE h3)
  have hβ' := mem_boundedAdeles.1 hβ
  refine ⟨f * g, ?_, fun x hx => ?_⟩
  · have h4 : β z + f = c * g⁻¹ := (congrFun hf z).trans (Pi.single_eq_same z _)
    have h5 := hgE z _ (hβ' z)
    rwa [eq_sub_of_add_eq h4, sub_mul, inv_mul_cancel_right₀ hg0] at h5
  · have h4 : β x + f = 0 := (congrFun hf x).trans (Pi.single_eq_of_ne hx _)
    have h5 := hgE x _ (Submodule.neg_mem _ (hβ' x))
    rwa [neg_eq_of_add_eq_zero_right h4] at h5

end StatementNotions.CurveField.Divisible
