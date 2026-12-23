/-
Classes vanishing on a system of strata.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.StratumClass

/-!
# A system of strata

Finitely many strata are ordered by a rank: near a point of a stratum of rank `r` the space is a
chart with the stratum linear and the rest in strata of higher rank, and a stratum meets the
closure of another of at most its rank only if the two images are equal.  Adding the strata in
decreasing rank one at a time, a class which pulls back to zero on every stratum of a family
closed upwards vanishes on their union, and on the stratum below them it is a multiple of the
Euler class.

## Main definitions

* `StableMappingClass.Recon.IsStrataSystem π r e C d`: the system.

## Main results

* `StableMappingClass.Recon.IsStrataSystem.pullback_union_eq_zero`: the vanishing on the union.
* `StableMappingClass.Recon.IsStrataSystem.exists_mul`: the division below.
-/

open AlgebraicTopology Set Topology DirectSum ModuliIntersectionData StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X] {ι : Type*} {P : ι → Type u}
  [∀ i, TopologicalSpace (P i)]

/-- Strata `range (π i)` of rank `r i` and codimension `e i` in charts of dimension `d`, with
closed sets `C i` containing them. -/
structure IsStrataSystem (π : ∀ i, C(P i, X)) (r e : ι → ℕ) (C : ι → Set X) (d : ℕ) : Prop where
  /-- The closed set contains the stratum. -/
  range_subset : ∀ i, range (π i) ⊆ C i
  /-- Near a point the stratum is linear and the rest lies in higher strata. -/
  exists_chart : ∀ i, ∀ x ∈ range (π i), ∃ (c : OrbifoldChart d X)
    (ℓ : (Fin d → ℂ) →L[ℂ] (Fin (e i) → ℂ)), c.toFun 0 = x ∧ Function.Surjective ℓ ∧
      ∀ v ∈ c.source, (c.toFun v ∈ range (π i) ↔ ℓ v = 0) ∧
        (c.toFun v ∈ range (π i) ∨ ∃ j, r i < r j ∧ c.toFun v ∈ range (π j))
  /-- A stratum of higher or equal rank meeting the closed set is the stratum. -/
  range_eq : ∀ i j, r i ≤ r j → (C i ∩ range (π j)).Nonempty → range (π i) = range (π j)

namespace IsStrataSystem

variable {π : ∀ i, C(P i, X)} {r e : ι → ℕ} {C : ι → Set X} {d : ℕ}

/-- An upwards closed family has an open union. -/
theorem isOpen_biUnion (hS : IsStrataSystem π r e C d) {s : Finset ι}
    (hs : ∀ i ∈ s, ∀ j, r i < r j → j ∈ s) : IsOpen (⋃ i ∈ s, range (π i)) := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
  obtain ⟨c, ℓ, rfl, -, hv⟩ := hS.exists_chart i x hx
  refine ⟨c.target, ?_, c.isOpen_target, c.center_mem_target⟩
  rintro _ ⟨v, hvs, rfl⟩
  rcases (hv v hvs).2 with h | ⟨j, hj, h⟩
  exacts [mem_iUnion₂.2 ⟨i, hi, h⟩, mem_iUnion₂.2 ⟨j, hs i hi j hj, h⟩]

/-- A stratum below an upwards closed family is either among their images or a linear stratum on
top of their union, whose closed set misses the union. -/
theorem eq_or_isLinearStratum (hS : IsStrataSystem π r e C d) {s : Finset ι} {i : ι}
    (hs : ∀ j ∈ s, r i ≤ r j) (hup : ∀ j, r i < r j → j ∈ s) :
    (∃ j ∈ s, range (π i) = range (π j)) ∨
      IsLinearStratum (π i) (⋃ j ∈ s, range (π j)) d (e i) ∧
        Disjoint (⋃ j ∈ s, range (π j)) (C i) := by
  by_cases h : ∃ j ∈ s, range (π i) = range (π j)
  · exact Or.inl h
  have hdisj : Disjoint (⋃ j ∈ s, range (π j)) (C i) := disjoint_left.2 fun x hx hxC => by
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    exact h ⟨j, hj, hS.range_eq i j (hs j hj) ⟨x, hxC, hx⟩⟩
  refine Or.inr ⟨⟨(hdisj.mono_right (hS.range_subset i)).symm, fun x hx => ?_⟩, hdisj⟩
  obtain ⟨c, ℓ, hc, hℓ, hv⟩ := hS.exists_chart i x hx
  refine ⟨c, ℓ, hc, hℓ, ?_, fun v hvs => (hv v hvs).1⟩
  rintro _ ⟨v, hvs, rfl⟩
  rcases (hv v hvs).2 with h' | ⟨j, hj, h'⟩
  exacts [Or.inr h', Or.inl (mem_iUnion₂.2 ⟨j, hup j hj, h'⟩)]

variable [T2Space X] [Small.{0} X] [∀ i, T2Space (P i)]

/-- **Vanishing on the union.**  A class which pulls back to zero on the strata of an upwards
closed family vanishes on their union. -/
theorem pullback_union_eq_zero (hS : IsStrataSystem π r e C d)
    (hA : ∀ i, ∃ (A : Type) (_ : Group A) (_ : Fintype A) (_ : MulAction A (P i))
      (_ : ContinuousConstSMul A (P i)), (∀ (a : A) y, π i (a • y) = π i y) ∧
        ∀ y y', π i y = π i y' → ∃ a : A, a • y = y')
    (hproper : ∀ i, ∀ x ∈ range (π i), ∀ U : Set (P i), IsOpen U → π i ⁻¹' {x} ⊆ U →
      ∃ N, IsOpen N ∧ x ∈ N ∧ π i ⁻¹' N ⊆ U)
    (hP : ∀ i (y : P i), IsAcyclicAt y) {q : ℕ} {z : ComplexCohomology X} (hz : IsPureDegree q z)
    (s : Finset ι) : (∀ i ∈ s, ∀ j, r i < r j → j ∈ s) →
    (∀ i ∈ s, ∀ W, IsOpen W → Disjoint W (C i) → ∃ E, HasEulerClass (π i) W (e i) E ∧
      IsInjectiveMulAt E 0 ∧ ∀ j, 2 * e i + j = q → IsInjectiveMulAt E j) →
    (∀ i ∈ s, ComplexCohomology.pullback (π i) z = 0) →
    ∀ U, U = ⋃ i ∈ s, range (π i) →
      ComplexCohomology.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) z = 0 := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro hup hE hzero U hU
    rcases s.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨a, rfl⟩ := hz
      obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
      obtain rfl : U = ∅ := by simpa using hU
      exact pullback_subtype_eq_zero (killsRelCycles_empty _)
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image r hne
    have hup' : ∀ j, r i < r j → j ∈ s.erase i := fun j hj =>
      Finset.mem_erase.2 ⟨fun h => hj.ne' (congrArg r h), hup i hi j hj⟩
    have hs' : ∀ j ∈ s.erase i, ∀ l, r j < r l → l ∈ s.erase i := fun j hj l hl =>
      hup' l (lt_of_le_of_lt (hmin j (Finset.mem_of_mem_erase hj)) hl)
    have hW := ih _ (Finset.erase_ssubset hi) hs'
      (fun j hj => hE j (Finset.mem_of_mem_erase hj))
      (fun j hj => hzero j (Finset.mem_of_mem_erase hj))
    have hsplit : (⋃ j ∈ s, range (π j)) = (⋃ j ∈ s.erase i, range (π j)) ∪ range (π i) := by
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [Finset.set_biUnion_insert, union_comm]
    rcases hS.eq_or_isLinearStratum (fun j hj => hmin j (Finset.mem_of_mem_erase hj)) hup' with
      ⟨j, hj, hij⟩ | ⟨hL, hdisj⟩
    · refine hW U (hU.trans (hsplit.trans (union_eq_left.2 ?_)))
      rw [hij]
      exact subset_biUnion_of_mem (u := fun j => range (π j)) hj
    · obtain ⟨A, _, _, _, _, hπA, hfib⟩ := hA i
      obtain rfl := hU.trans hsplit
      obtain ⟨E, hEc, hE0, hEj⟩ := hE i hi _ (hS.isOpen_biUnion hs') hdisj
      exact eq_zero_of_stratum hL (hS.isOpen_biUnion hs') hEc hE0 hπA hfib (hproper i) (hP i) hEj
        hz (hW _ rfl) (hzero i hi)

/-- **Division below the family.**  A class which pulls back to zero on all strata of rank above
that of `i` pulls back to a multiple of the Euler class on the stratum `i`. -/
theorem exists_mul [Finite ι] (hS : IsStrataSystem π r e C d)
    (hA : ∀ i, ∃ (A : Type) (_ : Group A) (_ : Fintype A) (_ : MulAction A (P i))
      (_ : ContinuousConstSMul A (P i)), (∀ (a : A) y, π i (a • y) = π i y) ∧
        ∀ y y', π i y = π i y' → ∃ a : A, a • y = y')
    (hproper : ∀ i, ∀ x ∈ range (π i), ∀ U : Set (P i), IsOpen U → π i ⁻¹' {x} ⊆ U →
      ∃ N, IsOpen N ∧ x ∈ N ∧ π i ⁻¹' N ⊆ U)
    (hP : ∀ i (y : P i), IsAcyclicAt y) {q : ℕ} {z : ComplexCohomology X} (hz : IsPureDegree q z)
    (i : ι) {Q : ComplexCohomology (P i) → Prop}
    (hEi : ∀ W, IsOpen W → Disjoint W (C i) → ∃ E, HasEulerClass (π i) W (e i) E ∧
      IsInjectiveMulAt E 0 ∧ Q E)
    (hE : ∀ j, r i < r j → ∀ W, IsOpen W → Disjoint W (C j) → ∃ E, HasEulerClass (π j) W (e j) E ∧
      IsInjectiveMulAt E 0 ∧ ∀ l, 2 * e j + l = q → IsInjectiveMulAt E l)
    (hzero : ∀ j, r i < r j → ComplexCohomology.pullback (π j) z = 0) :
    ∃ E z', Q E ∧ IsPureDegree (q - 2 * e i) z' ∧
      ComplexCohomology.pullback (π i) z = E * z' := by
  classical
  have := Fintype.ofFinite ι
  set s := Finset.univ.filter fun j => r i < r j
  have hmem : ∀ j, j ∈ s ↔ r i < r j := fun j => by simp [s]
  have hup : ∀ j ∈ s, ∀ l, r j < r l → l ∈ s := fun j hj l hl =>
    (hmem l).2 (((hmem j).1 hj).trans hl)
  have hW : ComplexCohomology.pullback (⟨Subtype.val, continuous_subtype_val⟩ :
      C((⋃ j ∈ s, range (π j) : Set X), X)) z = 0 :=
    hS.pullback_union_eq_zero hA hproper hP hz s hup (fun j hj => hE j ((hmem j).1 hj))
      (fun j hj => hzero j ((hmem j).1 hj)) _ rfl
  rcases hS.eq_or_isLinearStratum (s := s) (i := i) (fun j hj => ((hmem j).1 hj).le)
    (fun j hj => (hmem j).2 hj) with ⟨j, hj, hij⟩ | ⟨hL, hdisj⟩
  · obtain ⟨E, -, -, hQ⟩ := hEi ∅ isOpen_empty (empty_disjoint _)
    refine ⟨E, 0, hQ, ⟨0, (map_zero _).symm⟩, ?_⟩
    have hrange : ∀ y, π i y ∈ ⋃ l ∈ s, range (π l) := fun y =>
      mem_iUnion₂.2 ⟨j, hj, hij ▸ mem_range_self y⟩
    have hfac : π i = (⟨Subtype.val, continuous_subtype_val⟩ :
        C((⋃ j ∈ s, range (π j) : Set X), X)).comp
          ⟨fun y => ⟨π i y, hrange y⟩, (π i).continuous.subtype_mk _⟩ :=
      ContinuousMap.ext fun _ => rfl
    rw [mul_zero, hfac, show ∀ (f : C(P i, _)) (g : C((⋃ l ∈ s, range (π l) : Set X), X)),
        ComplexCohomology.pullback (g.comp f) z =
          ComplexCohomology.pullback f (ComplexCohomology.pullback g z) from fun f g => by
      simp [ComplexCohomology.pullback, singularCohomologyRingMap_comp], hW, map_zero]
  · obtain ⟨E, hEc, hE0, hQ⟩ := hEi _ (hS.isOpen_biUnion hup) hdisj
    obtain ⟨z', hz', hmul⟩ := exists_mul_of_stratum hL (hS.isOpen_biUnion hup) hEc hE0 hz hW
    exact ⟨E, z', hQ, hz', hmul⟩

end IsStrataSystem

end StableMappingClass.Recon
