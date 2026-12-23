/-
Krull–Schmidt for decompositions by a family of summands with positively graded homomorphisms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Decomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Basic families

A family of summands is basic when its homomorphisms have degrees `≥ 0` and, in degree `0`, are
zero between different members and form a division algebra for each member.  The multiplicities
in a decomposition by a basic family are determined by the summand decomposed, and every summand
cut out of a decomposed one is decomposed as well.

* `QuantumGroup.PositivityRoute.IsBasicFamily`
* `QuantumGroup.PositivityRoute.IsBasicFamily.multiplicity_eq`: uniqueness.
* `QuantumGroup.PositivityRoute.IsBasicFamily.nonempty_decomposition_cut`: summands decompose.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

variable {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A} {J : Type}

/-- A family of summands with nothing in negative degrees and, in degree `0`, only isomorphisms
beside zero, none of them between different members. -/
structure IsBasicFamily (P : J → Summand H) : Prop where
  /-- There are no homomorphisms of negative degree. -/
  eq_zero_of_neg : ∀ i j N, N < 0 → ∀ f ∈ (P i).corner (P j) N, f = 0
  /-- Different members have no homomorphisms of degree `0`. -/
  eq_of_ne_zero : ∀ i j, ∀ f ∈ (P i).corner (P j) 0, f ≠ 0 → i = j
  /-- A non-zero endomorphism of degree `0` has an inverse. -/
  exists_left_inverse : ∀ i, ∀ f ∈ (P i).corner (P i) 0, f ≠ 0 →
    ∃ g ∈ (P i).corner (P i) 0, g * f = (P i).idem
  /-- The members are non-zero. -/
  idem_ne_zero : ∀ i, (P i).idem ≠ 0

namespace IsBasicFamily

variable {P : J → Summand H} (hP : IsBasicFamily P) {X : Summand H}
include hP

/-- A non-zero homomorphism of degree `0` between two members has a left inverse. -/
theorem exists_left_inverse' {i j : J} {f : Matrix (P j).Index (P i).Index A}
    (hf : f ∈ (P i).corner (P j) 0) (h : f ≠ 0) :
    ∃ g ∈ (P j).corner (P i) 0, g * f = (P i).idem := by
  obtain rfl := hP.eq_of_ne_zero i j f hf h
  exact hP.exists_left_inverse i f hf h

/-- The endomorphisms of degree `0` of a member are not zero. -/
theorem finrank_corner_self_pos (i : J) : 0 < Module.finrank ℝ ((P i).corner (P i) 0) :=
  Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨(P i).idem, (P i).idem_mem_corner⟩, fun h => hP.idem_ne_zero i (congrArg Subtype.val h)⟩

omit hP in
/-- The homomorphisms from a member into `X` that become zero after every map back of the
opposite degree. -/
def nullHoms (P : J → Summand H) (X : Summand H) (i : J) (m : ℤ) :
    Submodule ℝ ((P i).corner X m) where
  carrier := {a | ∀ b ∈ X.corner (P i) (-m), b * a.1 = 0}
  add_mem' {a a'} ha ha' b hb := by
    rw [Submodule.coe_add, Matrix.mul_add, ha b hb, ha' b hb, add_zero]
  zero_mem' b _ := by rw [Submodule.coe_zero, Matrix.mul_zero]
  smul_mem' c a ha b hb := by rw [Submodule.coe_smul, Matrix.mul_smul, ha b hb, smul_zero]

/-- The number of terms of a decomposition that are copies of a member with a shift is determined
by the homomorphisms of the decomposed summand. -/
theorem natCard_mul_finrank (d : Decomposition P X) (i : J) (m : ℤ) :
    Nat.card {k // d.index k = i ∧ d.shift k = m} * Module.finrank ℝ ((P i).corner (P i) 0) +
        Module.finrank ℝ (nullHoms P X i m) =
      Module.finrank ℝ ((P i).corner X m) := by
  classical
  let S := {k // d.index k = i ∧ d.shift k = m}
  let ψ : (P i).corner X m →ₗ[ℝ] ∀ k : S, (P i).corner (P (d.index k.1)) 0 :=
    { toFun := fun a k => ⟨d.proj k.1 * a.1, Summand.mem_corner_of_eq
        (Summand.mul_mem_corner a.2 (d.proj_mem k.1)) (by rw [k.2.2, add_neg_cancel])⟩
      map_add' := fun a a' => funext fun k => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun c a => funext fun k => Subtype.ext (Matrix.mul_smul _ _ _) }
  have hker : LinearMap.ker ψ = nullHoms P X i m := by
    ext a
    constructor
    · intro ha b hb
      rw [← Summand.idem_mul a.2, ← d.sum_incl_mul_proj, Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc]
      rcases lt_trichotomy (d.shift k) m with hk | hk | hk
      · rw [hP.eq_zero_of_neg _ _ _ (by omega) _ (Summand.mul_mem_corner (d.incl_mem k) hb),
          Matrix.zero_mul]
      · by_cases hki : d.index k = i
        · have h := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp ha) ⟨k, hki, hk⟩)
          rw [show d.proj k * a.1 = 0 from h, Matrix.mul_zero]
        · by_cases h0 : b * d.incl k = 0
          · rw [h0, Matrix.zero_mul]
          · exact absurd (hP.eq_of_ne_zero _ _ _ (Summand.mem_corner_of_eq
              (Summand.mul_mem_corner (d.incl_mem k) hb) (by omega)) h0) hki
      · rw [hP.eq_zero_of_neg _ _ _ (by omega) _ (Summand.mul_mem_corner a.2 (d.proj_mem k)),
          Matrix.mul_zero]
    · intro ha
      refine LinearMap.mem_ker.mpr (funext fun k => Subtype.ext ?_)
      have h : ∀ j, j = i → ∀ b ∈ X.corner (P j) (-m), b * a.1 = 0 := by
        rintro j rfl
        exact ha
      exact h _ k.2.1 _ (Summand.mem_corner_of_eq (d.proj_mem k.1) (by rw [k.2.2]))
  have hsurj : LinearMap.range ψ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun F => ⟨⟨∑ k : S, d.incl k.1 * (F k).1,
      sum_mem fun k _ => Summand.mem_corner_of_eq
        (Summand.mul_mem_corner (F k).2 (d.incl_mem k.1)) (by rw [zero_add, k.2.2])⟩,
      funext fun l => Subtype.ext ?_⟩
    change d.proj l.1 * ∑ k : S, d.incl k.1 * (F k).1 = _
    rw [Matrix.mul_sum, Finset.sum_eq_single l]
    · rw [← Matrix.mul_assoc, d.proj_mul_incl_self, Summand.idem_mul (F l).2]
    · intro k _ hk
      rw [← Matrix.mul_assoc, d.proj_mul_incl _ _ fun h => hk (Subtype.ext h.symm), Matrix.zero_mul]
    · simp
  have h := ψ.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_pi_fintype, hker] at h
  rw [← h, Nat.card_eq_fintype_card, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrank : ∀ j, j = i →
      Module.finrank ℝ ((P i).corner (P i) 0) = Module.finrank ℝ ((P i).corner (P j) 0) := by
    rintro j rfl
    rfl
  exact hrank _ k.2.1

/-- Two decompositions of a summand have the same terms, up to a bijection. -/
theorem exists_equiv (d d' : Decomposition P X) :
    ∃ σ : d.Index ≃ d'.Index, ∀ k, d'.index (σ k) = d.index k ∧ d'.shift (σ k) = d.shift k := by
  have e : ∀ p : J × ℤ, {k // (d.index k, d.shift k) = p} ≃
      {k // (d'.index k, d'.shift k) = p} := by
    intro p
    refine (Finite.card_eq.mp ?_).some
    have h := (hP.natCard_mul_finrank d p.1 p.2).trans (hP.natCard_mul_finrank d' p.1 p.2).symm
    simpa [Prod.ext_iff] using
      Nat.eq_of_mul_eq_mul_right (hP.finrank_corner_self_pos p.1) (Nat.add_right_cancel h)
  refine ⟨Equiv.ofFiberEquiv e, fun k => ?_⟩
  exact Prod.ext_iff.mp
    (Equiv.ofFiberEquiv_map (g := fun k => (d'.index k, d'.shift k)) e k)

/-- The multiplicities do not depend on the decomposition. -/
theorem multiplicity_eq (d d' : Decomposition P X) : d.multiplicity = d'.multiplicity := by
  obtain ⟨σ, hσ⟩ := hP.exists_equiv d d'
  exact Fintype.sum_equiv σ _ _ fun k => by rw [(hσ k).1, (hσ k).2]

/-- A non-zero summand of a decomposed one has a non-zero component between two terms of the
same shift. -/
theorem exists_component_ne_zero (d : Decomposition P X) {e : Matrix X.Index X.Index A}
    (he : e ∈ X.corner X 0) (hee : e * e = e) (h0 : e ≠ 0) :
    ∃ k l, d.shift k = d.shift l ∧ d.proj k * e * d.incl l ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  by_cases hall : ∀ k, d.proj k * e = 0
  · exact h0 (d.eq_of_proj_mul he (zero_mem _) fun k => by rw [hall k, Matrix.mul_zero])
  push Not at hall
  obtain ⟨k₀, hk₀⟩ := hall
  obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter fun k => d.proj k * e ≠ 0).exists_max_image d.shift
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
  refine (Finset.mem_filter.mp hk).2 ?_
  have h : d.proj k * e = ∑ l, (d.proj k * e * d.incl l) * (d.proj l * e) := by
    rw [show ∑ l, (d.proj k * e * d.incl l) * (d.proj l * e) =
        d.proj k * e * (∑ l, d.incl l * d.proj l) * e by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]]
    rw [d.sum_incl_mul_proj, Matrix.mul_assoc (d.proj k * e), Summand.idem_mul he,
      Matrix.mul_assoc, hee]
  rw [h]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : d.proj l * e = 0
  · rw [hl, Matrix.mul_zero]
  have hle := hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  rcases hle.lt_or_eq with hlt | heq
  · rw [hP.eq_zero_of_neg _ _ _ (show d.shift l + (0 + -d.shift k) < 0 by omega) _
      (Summand.mul_mem_corner (d.incl_mem l) (Summand.mul_mem_corner he (d.proj_mem k))),
      Matrix.zero_mul]
  · rw [hcon k l heq.symm, Matrix.zero_mul]

/-- A summand cut out of a decomposed one is decomposed by the same family. -/
theorem nonempty_decomposition_cut (d : Decomposition P X) {e : Matrix X.Index X.Index A}
    (he : e ∈ X.corner X 0) (hee : e * e = e) : Nonempty (Decomposition P (X.cut he hee)) := by
  induction hn : Module.finrank ℝ ((X.cut he hee).corner (X.cut he hee) 0)
    using Nat.strong_induction_on generalizing e with
  | _ n ih =>
  by_cases h0 : e = 0
  · exact ⟨{
      Index := Empty
      index := Empty.elim
      shift := Empty.elim
      incl := fun k => k.elim
      proj := fun k => k.elim
      incl_mem := fun k => k.elim
      proj_mem := fun k => k.elim
      proj_mul_incl_self := fun k => k.elim
      proj_mul_incl := fun k => k.elim
      sum_incl_mul_proj := by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact h0.symm }⟩
  obtain ⟨k, l, hkl, hne⟩ := hP.exists_component_ne_zero d he hee h0
  obtain ⟨g, hg, hgf⟩ := hP.exists_left_inverse' (Summand.mem_corner_of_eq
    (Summand.mul_mem_corner (d.incl_mem l) (Summand.mul_mem_corner he (d.proj_mem k)))
    (by rw [hkl]; ring)) hne
  set a := e * d.incl l with ha
  set b := g * (d.proj k * e) with hb
  have hae : e * a = a := by rw [ha, ← Matrix.mul_assoc, hee]
  have hbe : b * e = b := by rw [hb, Matrix.mul_assoc, Matrix.mul_assoc (d.proj k), hee]
  have ha_mem : a ∈ (P (d.index l)).corner X (d.shift l) :=
    Summand.mem_corner_of_eq (Summand.mul_mem_corner (d.incl_mem l) he) (add_zero _)
  have hb_mem : b ∈ X.corner (P (d.index l)) (-d.shift l) :=
    Summand.mem_corner_of_eq
      (Summand.mul_mem_corner (Summand.mul_mem_corner he (d.proj_mem k)) hg) (by rw [hkl]; ring)
  have hba : b * a = (P (d.index l)).idem := by
    rw [ha, hb, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc e e, hee,
      ← Matrix.mul_assoc (d.proj k), hgf]
  set p := a * b with hp
  have hp_mem : p ∈ X.corner X 0 :=
    Summand.mem_corner_of_eq (Summand.mul_mem_corner hb_mem ha_mem) (neg_add_cancel _)
  have hep : e * p = p := by rw [hp, ← Matrix.mul_assoc, hae]
  have hpe : p * e = p := by rw [hp, Matrix.mul_assoc, hbe]
  have hbp : b * p = b := by rw [hp, ← Matrix.mul_assoc, hba, Summand.idem_mul hb_mem]
  have hpa : p * a = a := by rw [hp, Matrix.mul_assoc, hba, Summand.mul_idem ha_mem]
  have hpp : p * p = p := by rw [hp, Matrix.mul_assoc, ← hp, hbp]
  have he' : e - p ∈ X.corner X 0 := sub_mem he hp_mem
  have heep : e * (e - p) = e - p := by rw [Matrix.mul_sub, hee, hep]
  have hepe : (e - p) * e = e - p := by rw [Matrix.sub_mul, hee, hpe]
  have hee' : (e - p) * (e - p) = e - p := by
    rw [Matrix.mul_sub, hepe, Matrix.sub_mul, hep, hpp, sub_self, sub_zero]
  have hlt : Module.finrank ℝ ((X.cut he' hee').corner (X.cut he' hee') 0) < n := by
    rw [← hn]
    have : FiniteDimensional ℝ ((X.cut he hee).corner (X.cut he hee) 0) :=
      Summand.finite_corner _ _ _
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun f hf => ?_) fun hW => ?_)
    · obtain ⟨hf1, hf2, hf3⟩ := hf
      change Matrix X.Index X.Index A at f
      refine ⟨hf1, ?_, ?_⟩
      · rw [← hf2, ← Matrix.mul_assoc, heep]
      · rw [← hf3, Matrix.mul_assoc, hepe]
    · have h : (X.cut he hee).idem ∈ (X.cut he' hee').corner (X.cut he' hee') 0 :=
        hW ▸ (X.cut he hee).idem_mem_corner
      have hpz : p = 0 := sub_eq_self.mp (hepe.symm.trans h.2.1)
      refine hP.idem_ne_zero (d.index l) ?_
      rw [← hba, ← hbp, hpz, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨d'⟩ := ih _ hlt he' hee' rfl
  have hbe' : b * (e - p) = 0 := by rw [Matrix.mul_sub, hbe, hbp, sub_self]
  have he'a : (e - p) * a = 0 := by rw [Matrix.sub_mul, hae, hpa, sub_self]
  exact ⟨{
    Index := Option d'.Index
    index := fun | none => d.index l | some j => d'.index j
    shift := fun | none => d.shift l | some j => d'.shift j
    incl := fun | none => a | some j => d'.incl j
    proj := fun | none => b | some j => d'.proj j
    incl_mem := fun
      | none => (Summand.mem_corner_cut_right he hee).mpr ⟨ha_mem, hae⟩
      | some j => by
        obtain ⟨h1, h2⟩ := (Summand.mem_corner_cut_right he' hee').mp (d'.incl_mem j)
        refine (Summand.mem_corner_cut_right he hee).mpr ⟨h1, ?_⟩
        change e * d'.incl j = d'.incl j
        rw [← h2, ← Matrix.mul_assoc, heep]
    proj_mem := fun
      | none => (Summand.mem_corner_cut_left he hee).mpr ⟨hb_mem, hbe⟩
      | some j => by
        obtain ⟨h1, h2⟩ := (Summand.mem_corner_cut_left he' hee').mp (d'.proj_mem j)
        refine (Summand.mem_corner_cut_left he hee).mpr ⟨h1, ?_⟩
        change d'.proj j * e = d'.proj j
        rw [← h2, Matrix.mul_assoc, hepe]
    proj_mul_incl_self := fun
      | none => hba
      | some j => d'.proj_mul_incl_self j
    proj_mul_incl := fun
      | none, none, h => absurd rfl h
      | none, some j, _ => by
        change b * d'.incl j = 0
        rw [← ((Summand.mem_corner_cut_right he' hee').mp (d'.incl_mem j)).2, ← Matrix.mul_assoc,
          hbe', Matrix.zero_mul]
      | some j, none, _ => by
        change d'.proj j * a = 0
        rw [← ((Summand.mem_corner_cut_left he' hee').mp (d'.proj_mem j)).2, Matrix.mul_assoc,
          he'a, Matrix.mul_zero]
      | some i, some j, h => d'.proj_mul_incl i j fun hij => h (congrArg some hij)
    sum_incl_mul_proj := by
      rw [Fintype.sum_option]
      exact (congrArg (p + ·) d'.sum_incl_mul_proj).trans (add_sub_cancel p e) }⟩

end IsBasicFamily

end PositivityRoute

end QuantumGroup
