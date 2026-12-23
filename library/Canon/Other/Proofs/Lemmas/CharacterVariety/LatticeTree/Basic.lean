import Canon.Other.Proofs.Lemmas.CharacterVariety.LatticeTree.NormalForm
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The graph of lattice classes of a discrete valuation ring is a tree

Vertices are sorted by the exponent of their normal form. Each neighbour of a vertex of exponent
`n` has exponent `n + 1`, except one of exponent `n - 1` when `n > 0`. The action of `SL₂` has
no inversions, and an element that fixes a vertex has its trace in the valuation ring.
-/

open Pointwise MatrixGroups

namespace Canon.BassSerreTree

variable {F : Type*} [Field F] {O : ValuationSubring F} [IsDiscreteValuationRing O]
  {π : O} (hπ : Irreducible π)

/-- The uniformiser as a non-zero element of the field. -/
def uniformiserUnit : Fˣ :=
  Units.mk0 (π : F) fun h => hπ.ne_zero (Subtype.ext h)

omit [IsDiscreteValuationRing O] in
@[simp] theorem coe_uniformiserUnit : (uniformiserUnit hπ : F) = π := rfl

theorem maximalIdeal_smul (L : Submodule O (Fin 2 → F)) :
    IsLocalRing.maximalIdeal O • L = uniformiserUnit hπ • L := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ,
    Submodule.ideal_span_singleton_smul]
  rfl

omit [IsDiscreteValuationRing O] in
theorem smul_lt_smul_units {A B : Submodule O (Fin 2 → F)} (a : Fˣ) (h : A < B) :
    a • A < a • B := by
  refine lt_of_le_of_ne ?_ fun he => h.ne ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem_pointwise_smul x a _ (h.le hx)
  · rw [← inv_smul_smul a A, he, inv_smul_smul]

/-- The vertex of a normal form. -/
def normalVertex {e : Fin 2 → F} (he : IsPrimitiveVec O e) (n : ℕ) : Vertex O :=
  Vertex.of ⟨detLattice e (π ^ n), isLattice_detLattice he (pow_ne_zero n hπ.ne_zero)⟩

/-- A vertex has exponent `n` when it is the class of a normal form of exponent `n`. -/
def HasExponent (v : Vertex O) (n : ℕ) : Prop :=
  ∃ (e : Fin 2 → F) (he : IsPrimitiveVec O e), normalVertex hπ he n = v

theorem exists_hasExponent (v : Vertex O) : ∃ n, HasExponent hπ v n := by
  obtain ⟨L, rfl⟩ := v.exists_of
  obtain ⟨a, e, n, he, h⟩ := exists_smul_eq_detLattice hπ L
  exact ⟨n, e, he, Vertex.of_eq_of.2 ⟨a⁻¹, by
    show a⁻¹ • detLattice e (π ^ n) = L.1
    rw [← h, inv_smul_smul]⟩⟩

theorem hasExponent_unique {v : Vertex O} {n m : ℕ} (hn : HasExponent hπ v n)
    (hm : HasExponent hπ v m) : n = m := by
  obtain ⟨e, he, h⟩ := hn
  obtain ⟨e', he', h'⟩ := hm
  obtain ⟨a, ha⟩ := Vertex.of_eq_of.1 (h.trans h'.symm)
  exact (detLattice_unique hπ he he' ha).1

omit [IsDiscreteValuationRing O] in
theorem mem_detLattice_one {e x : Fin 2 → F} (he : IsPrimitiveVec O e)
    (hx : IsIntegralVec O x) : x ∈ detLattice e (π ^ 0) :=
  ⟨hx, ⟨planeDet e x, he.1.planeDet_mem hx⟩, by simp⟩

theorem normalVertex_zero_eq {e e' : Fin 2 → F} (he : IsPrimitiveVec O e)
    (he' : IsPrimitiveVec O e') : normalVertex hπ he 0 = normalVertex hπ he' 0 :=
  congrArg Vertex.of (Subtype.ext (le_antisymm (fun _ hx => mem_detLattice_one he' hx.1)
    fun _ hx => mem_detLattice_one he hx.1))

omit [IsDiscreteValuationRing O] in
theorem detLattice_succ_le (e : Fin 2 → F) (n : ℕ) :
    detLattice e (π ^ (n + 1)) ≤ detLattice e (π ^ n) := by
  rintro x ⟨hx, r, hr⟩
  exact ⟨hx, π * r, by rw [hr]; push_cast; ring⟩

include hπ in
theorem isPrimitiveVec_or_eq_smul {x : Fin 2 → F} (hx : IsIntegralVec O x) :
    IsPrimitiveVec O x ∨ ∃ y, IsIntegralVec O y ∧ x = (π : F) • y := by
  by_cases h : ∃ i, IsUnit (⟨x i, hx i⟩ : O)
  · obtain ⟨i, hi⟩ := h
    have hval : O.valuation (x i) = 1 := (O.valuation_eq_one_iff ⟨x i, hx i⟩).1 hi
    refine Or.inl ⟨hx, i, ?_, fun h0 => by simp [h0] at hval⟩
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hval, inv_one]
  · push Not at h
    have h' : ∀ i, ∃ r : O, x i = (π : F) * r := by
      intro i
      have hm : (⟨x i, hx i⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
        (IsLocalRing.mem_maximalIdeal _).2 (h i)
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ,
        Ideal.mem_span_singleton] at hm
      obtain ⟨r, hr⟩ := hm
      exact ⟨r, congrArg Subtype.val hr⟩
    choose r hr using h'
    exact Or.inr ⟨fun i => r i, fun i => (r i).2, funext fun i => by simp [hr]⟩

theorem exists_adj_rep {v w : Vertex O} {N : PlaneLattice O} (hv : Vertex.of N = v)
    (h : (graph O).Adj v w) : ∃ L : PlaneLattice O, Vertex.of L = w ∧
      uniformiserUnit hπ • N.1 < L.1 ∧ L.1 < N.1 := by
  subst hv
  obtain ⟨-, ⟨A, A', hA, hA', h1, h2⟩ | ⟨A, A', hA, hA', h1, h2⟩⟩ := h
  · obtain ⟨c, hc⟩ := Vertex.of_eq_of.1 hA
    have : Submodule.IsLattice F A'.1 := A'.2
    refine ⟨⟨(uniformiserUnit hπ * c) • A'.1, inferInstance⟩, ?_, ?_, ?_⟩
    · rw [← hA']
      exact (Vertex.of_eq_of.2 ⟨uniformiserUnit hπ * c, rfl⟩).symm
    · show _ < (uniformiserUnit hπ * c) • A'.1
      rw [← hc, mul_smul]
      exact smul_lt_smul_units _ (smul_lt_smul_units c h2)
    · show (uniformiserUnit hπ * c) • A'.1 < N.1
      rw [← hc, mul_comm, mul_smul]
      exact smul_lt_smul_units c (maximalIdeal_smul hπ A'.1 ▸ h1)
  · obtain ⟨c, hc⟩ := Vertex.of_eq_of.1 hA'
    have : Submodule.IsLattice F A.1 := A.2
    refine ⟨⟨c • A.1, inferInstance⟩, ?_, ?_, ?_⟩
    · rw [← hA]
      exact (Vertex.of_eq_of.2 ⟨c, rfl⟩).symm
    · show _ < c • A.1
      rw [← hc, smul_comm]
      exact smul_lt_smul_units c (maximalIdeal_smul hπ A'.1 ▸ h1)
    · show c • A.1 < N.1
      rw [← hc]
      exact smul_lt_smul_units c h2

include hπ in
theorem exists_smul_of_not_isUnit {r : O} (h : ¬ IsUnit r) : ∃ s : O, r = π * s := by
  have hm : r ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 h
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ,
    Ideal.mem_span_singleton] at hm
  exact hm

omit [IsDiscreteValuationRing O] in
theorem detLattice_le_of_unit {e z : Fin 2 → F} {c r : O} {S : Submodule O (Fin 2 → F)}
    (he : IsPrimitiveVec O e) (heS : e ∈ S) (hzS : z ∈ S) (hz : IsIntegralVec O z)
    (hd : planeDet e z = (c : F) * r) (hr : IsUnit r) : detLattice e c ≤ S :=
  detLattice_le (u := hr.unit) he heS hzS hz hd

/-- A neighbour of a vertex of exponent `n` has exponent `n + 1`, or is the one vertex below it. -/
theorem adj_normalVertex {e : Fin 2 → F} (he : IsPrimitiveVec O e) {n : ℕ} {w : Vertex O}
    (h : (graph O).Adj (normalVertex hπ he n) w) :
    HasExponent hπ w (n + 1) ∨ ∃ m, n = m + 1 ∧ w = normalVertex hπ he m := by
  obtain ⟨L, rfl, hlo, hhi⟩ := exists_adj_rep hπ (v := normalVertex hπ he n) rfl h
  by_cases hprim : ∃ x ∈ L.1, IsPrimitiveVec O x
  · obtain ⟨x, hxL, hx⟩ := hprim
    have hN : detLattice x (π ^ n) = detLattice e (π ^ n) :=
      detLattice_eq_of_mem he hx (hhi.le hxL)
    refine Or.inl ⟨x, hx, congrArg Vertex.of (Subtype.ext (le_antisymm ?_ ?_))⟩
    · obtain ⟨z, hz, hzi, hdz⟩ := exists_partner_mem hx (π ^ n)
      rw [hN] at hz
      refine detLattice_le (u := 1) hx hxL
        (hlo.le (Submodule.smul_mem_pointwise_smul z (uniformiserUnit hπ) _ hz))
        (fun i => mul_mem π.2 (hzi i)) ?_
      rw [Units.smul_def, planeDet_smul_right, hdz, coe_uniformiserUnit]
      push_cast; ring
    · intro y hy
      have hyN : y ∈ detLattice x (π ^ n) := hN.symm ▸ hhi.le hy
      obtain ⟨hyi, r, hr⟩ := hyN
      by_cases hu : IsUnit r
      · exact absurd (le_antisymm hhi.le (hN.ge.trans (detLattice_le_of_unit hx hxL hy hyi hr hu)))
          hhi.ne
      · obtain ⟨s, rfl⟩ := exists_smul_of_not_isUnit hπ hu
        exact ⟨hyi, s, by rw [hr]; push_cast; ring⟩
  · push Not at hprim
    have hdiv : ∀ x ∈ L.1, ∃ y, IsIntegralVec O y ∧ x = (π : F) • y := fun x hx =>
      (isPrimitiveVec_or_eq_smul hπ (hhi.le hx).1).resolve_left (hprim x hx)
    cases n with
    | zero =>
      refine absurd (le_antisymm hlo.le ?_) hlo.ne
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hdiv x hx
      exact Submodule.smul_mem_pointwise_smul y (uniformiserUnit hπ) _ (mem_detLattice_one he hy)
    | succ m =>
      refine Or.inr ⟨m, rfl, (Vertex.of_eq_of.2 ⟨uniformiserUnit hπ, ?_⟩).symm⟩
      have hsub : ∀ y, IsIntegralVec O y → (π : F) • y ∈ L.1 → y ∈ detLattice e (π ^ m) := by
        intro y hy hyL
        obtain ⟨r, hr⟩ := (hhi.le hyL).2
        rw [planeDet_smul_right] at hr
        refine ⟨hy, r, mul_left_cancel₀ (uniformiserUnit hπ).ne_zero ?_⟩
        rw [coe_uniformiserUnit, hr]
        push_cast; ring
      apply le_antisymm
      · have hz : ∃ z, IsIntegralVec O z ∧ (π : F) • z ∈ L.1 ∧
            z ∉ detLattice e (π ^ (m + 1)) := by
          by_contra hcon
          push Not at hcon
          refine absurd (le_antisymm hlo.le ?_) hlo.ne
          intro x hx
          obtain ⟨y, hy, rfl⟩ := hdiv x hx
          exact Submodule.smul_mem_pointwise_smul y (uniformiserUnit hπ) _ (hcon y hy hx)
        obtain ⟨z, hzi, hzL, hzn⟩ := hz
        obtain ⟨r, hr⟩ := (hsub z hzi hzL).2
        have hu : IsUnit r := by
          by_contra hu
          obtain ⟨s, rfl⟩ := exists_smul_of_not_isUnit hπ hu
          exact hzn ⟨hzi, s, by rw [hr]; push_cast; ring⟩
        have hle : detLattice e (π ^ m) ≤ (uniformiserUnit hπ)⁻¹ • L.1 := by
          refine detLattice_le_of_unit he ?_ ?_ hzi hr hu
          · refine ⟨(π : F) • e, hlo.le (Submodule.smul_mem_pointwise_smul e (uniformiserUnit hπ) _
              (self_mem_detLattice he _)), ?_⟩
            simp [smul_smul, show (π : F) ≠ 0 from (uniformiserUnit hπ).ne_zero]
          · refine ⟨(π : F) • z, hzL, ?_⟩
            simp [smul_smul, show (π : F) ≠ 0 from (uniformiserUnit hπ).ne_zero]
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, hxy⟩ := hle hy
        have : (uniformiserUnit hπ) • y = x := by
          rw [← hxy]; exact smul_inv_smul _ x
        show uniformiserUnit hπ • y ∈ L.1
        rw [this]
        exact hx
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := hdiv x hx
        exact Submodule.smul_mem_pointwise_smul y (uniformiserUnit hπ) _ (hsub y hy hx)

theorem adj_normalVertex_succ {e : Fin 2 → F} (he : IsPrimitiveVec O e) (n : ℕ) :
    (graph O).Adj (normalVertex hπ he (n + 1)) (normalVertex hπ he n) := by
  refine ⟨fun hh => ?_, Or.inl ⟨_, _, rfl, rfl, ?_, ?_⟩⟩
  · have := hasExponent_unique hπ ⟨e, he, hh⟩ ⟨e, he, rfl⟩
    omega
  · rw [maximalIdeal_smul hπ]
    refine lt_of_le_of_ne ?_ fun hh => ?_
    · rintro _ ⟨x, ⟨hx, r, hr⟩, rfl⟩
      refine ⟨fun i => mul_mem π.2 (hx i), r, ?_⟩
      show planeDet e ((π : F) • x) = _
      rw [planeDet_smul_right, hr]; push_cast; ring
    · have he' := self_mem_detLattice he (π ^ (n + 1))
      obtain ⟨y, hy, hye⟩ : e ∈ uniformiserUnit hπ • detLattice e (π ^ n) := hh.ge he'
      obtain ⟨-, i, hi, hne⟩ := he
      have hmul : (π : F) * (y i * (e i)⁻¹) = 1 := by
        have h1 : (π : F) * y i = e i := congrFun hye i
        rw [← mul_assoc, h1, mul_inv_cancel₀ hne]
      exact hπ.not_isUnit
        (IsUnit.of_mul_eq_one (⟨_, mul_mem (hy.1 i) hi⟩ : O) (Subtype.ext hmul))
  · refine lt_of_le_of_ne (detLattice_succ_le e n) fun hh => ?_
    have hh' : (1 : Fˣ) • detLattice e (π ^ (n + 1)) = detLattice e (π ^ n) := by
      rw [one_smul]; exact hh
    have := (detLattice_unique hπ he he hh').1
    omega

include hπ in
theorem graph_isTree : (graph O).IsTree := by
  classical
  choose lev hlev using exists_hasExponent hπ
  have hroot : IsPrimitiveVec O ![(1 : F), 0] :=
    ⟨isIntegralVec_vec (one_mem O) (zero_mem O), 0, by simp, by simp⟩
  have hreach : ∀ (n : ℕ) (v : Vertex O), HasExponent hπ v n →
      (graph O).Reachable v (normalVertex hπ hroot 0) := by
    intro n
    induction n with
    | zero =>
      rintro v ⟨e, he, rfl⟩
      rw [normalVertex_zero_eq hπ he hroot]
    | succ n ih =>
      rintro v ⟨e, he, rfl⟩
      exact (adj_normalVertex_succ hπ he n).reachable.trans (ih _ ⟨e, he, rfl⟩)
  refine { connected := ?_, isAcyclic := ?_ }
  · have : Nonempty (Vertex O) := ⟨normalVertex hπ hroot 0⟩
    exact ⟨fun u v => (hreach _ u (hlev u)).trans (hreach _ v (hlev v)).symm⟩
  · intro v c hc
    obtain ⟨u, hu, hmax⟩ := c.support.toFinset.exists_max_image lev ⟨v, by simp⟩
    rw [List.mem_toFinset] at hu
    set d := c.rotate u hu
    have hd : d.IsCycle := hc.rotate hu
    obtain ⟨e, he, hev⟩ := hlev u
    have key : ∀ w, (graph O).Adj u w → w ∈ c.support →
        ∃ m, lev u = m + 1 ∧ w = normalVertex hπ he m := by
      intro w hw hwc
      rw [← hev] at hw
      rcases adj_normalVertex hπ he hw with h | h
      · have := hasExponent_unique hπ (hlev w) h
        have := hmax w (List.mem_toFinset.2 hwc)
        omega
      · exact h
    have hsupp : ∀ w, w ∈ d.support → w ∈ c.support := fun w hw => by
      simpa [d] using hw
    obtain ⟨m, hm, hsnd⟩ := key _ (d.adj_snd hd.not_nil) (hsupp _ (d.getVert_mem_support 1))
    obtain ⟨m', hm', hpen⟩ := key _ (d.adj_penultimate hd.not_nil).symm
      (hsupp _ (d.getVert_mem_support _))
    obtain rfl : m = m' := by omega
    exact hd.snd_ne_penultimate (hsnd.trans hpen.symm)

end Canon.BassSerreTree
