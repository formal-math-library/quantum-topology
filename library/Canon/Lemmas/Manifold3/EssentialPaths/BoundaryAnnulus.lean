/-
A surface with two homotopic boundary circles is an annulus.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold3.EssentialPaths.CircleWords
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece
import Canon.Lemmas.Surface.ClosedTypes.SmallGluings

/-!
# The boundary circles of a surface in its group

The boundary circles of a compact orientable surface that is neither a disc nor an annulus are
malnormal words of a free basis of its group no two of which are conjugate.  So a compact orientable
surface with two disjoint boundary circles that are freely homotopic is an annulus, and a loop that
commutes with a boundary circle is a power of the circle.

## Main results

* `Surface.IsOfType.exists_homeomorph_annulus`
* `Surface.IsOfType.mem_zpowers_circleClass`
-/

open Set Function Topology
open scoped unitInterval
open BordismPresentation.Markings

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g n : ℕ}

private theorem pairwise_disjoint_pair {X : Type*} {p q : Circle → X}
    (h : Disjoint (range p) (range q)) :
    Pairwise fun k l : Fin 2 => Disjoint (range (![p, q] k)) (range (![p, q] l)) := by
  intro k l hkl
  fin_cases k <;> fin_cases l
  exacts [absurd rfl hkl, h, h.symm, absurd rfl hkl]

/-- Two boundary circles, disjoint or equal, belong to a family of all boundary circles. -/
private theorem IsOfType.exists_circles (hS : IsOfType S g n 0) {c d : C(Circle, S)}
    (hc : Injective c) (hd : Injective d) (hcb : ∀ z, ¬ IsPlanarAt (c z))
    (hdb : ∀ z, ¬ IsPlanarAt (d z)) (hcd : c = d ∨ Disjoint (range c) (range d)) :
    ∃ (m : ℕ) (γ : Fin (m + 1) → C(Circle, S)), n = m + 1 ∧ (∀ k, Injective (γ k)) ∧
      (∀ k z, ¬ IsPlanarAt (γ k z)) ∧
      (Pairwise fun k l => Disjoint (range (γ k)) (range (γ l))) ∧ ∃ i j, γ i = c ∧ γ j = d := by
  have := hS.t2Space
  obtain ⟨δ, hδ, hδi, hδb, hδd, hδcov⟩ := exists_boundary_circles hS
  have hfind : ∀ {c : C(Circle, S)}, Injective c → (∀ z, ¬ IsPlanarAt (c z)) →
      ∃ i, range c = range (δ i) := fun {c} hc hcb =>
    exists_range_eq_of_subset_iUnion hδ hδi hδd c.continuous hc (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨i, w, hw⟩ := hδcov _ (hcb z)
      exact mem_iUnion.2 ⟨i, w, hw.symm⟩)
  obtain ⟨i, hi⟩ := hfind hc hcb
  obtain ⟨j, hj⟩ := hfind hd hdb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  let γ : Fin (m + 1) → C(Circle, S) := fun k =>
    if k = i then c else if k = j then d else ⟨δ k, hδ k⟩
  have hγ : ∀ k, range (γ k) = range (δ k) ∧ Injective (γ k) ∧ ∀ z, ¬ IsPlanarAt (γ k z) :=
    fun k => by
      simp only [γ]
      split_ifs with h₁ h₂
      · exact h₁ ▸ ⟨hi, hc, hcb⟩
      · exact h₂ ▸ ⟨hj, hd, hdb⟩
      · exact ⟨rfl, hδi k, hδb k⟩
  refine ⟨m, γ, rfl, fun k => (hγ k).2.1, fun k => (hγ k).2.2, fun k l hkl => ?_, i, j,
    if_pos rfl, ?_⟩
  · show Disjoint (range (γ k)) (range (γ l))
    rw [(hγ k).1, (hγ l).1]
    exact hδd hkl
  · by_cases hij : j = i
    · refine (if_pos hij).trans (hcd.resolve_right fun h => ?_)
      exact disjoint_left.1 h (mem_range_self 1) (hj ▸ hij ▸ hi ▸ mem_range_self 1)
    · exact (if_neg hij).trans (if_pos rfl)

/-- **Homotopic boundary circles.**  A compact connected orientable surface with two disjoint
boundary circles that are freely homotopic is an annulus between them. -/
theorem IsOfType.exists_homeomorph_annulus (hS : IsOfType S g n 0) {c d : C(Circle, S)}
    (hc : Injective c) (hd : Injective d) (hcb : ∀ z, ¬ IsPlanarAt (c z))
    (hdb : ∀ z, ¬ IsPlanarAt (d z)) (hcd : Disjoint (range c) (range d)) (h : c.Homotopic d) :
    ∃ e : Circle × I ≃ₜ S,
      (range fun z => e (z, 0)) = range c ∧ (range fun z => e (z, 1)) = range d := by
  obtain ⟨m, γ, rfl, hγi, hγb, hγd, i, j, rfl, rfl⟩ := hS.exists_circles hc hd hcb hdb (.inr hcd)
  have hij : i ≠ j := by
    rintro rfl
    exact disjoint_left.1 hcd (mem_range_self 1) (mem_range_self 1)
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles hS γ hγi hγb hγd (γ i 1)
  obtain ⟨a, y, hy, hya⟩ := hΦ i
  obtain ⟨b, z, hz, hzb⟩ := hΦ j
  obtain ⟨w, hw⟩ := isConj_iff.1 ((hy.of_homotopic h).isConj hz)
  have hw' := congrArg Φ hw
  rw [map_mul, map_mul, map_inv, hya, hzb] at hw'
  by_cases hgm : g ≠ 0 ∨ 1 < m
  · exact absurd (eq_and_mem_of_conj_peripheralWord hgm a.ne_zero hw').1 hij
  obtain rfl : g = 0 := by omega
  obtain rfl : m = 1 := by omega
  obtain ⟨H, ε, hH⟩ := isOfType_cylinder.exists_homeomorph_of_circles hS
    (γ := ![fun z => (z, 0), fun z => (z, 1)]) (δ := ![γ i, γ j])
    (fun k => by fin_cases k <;> exact continuous_id.prodMk continuous_const)
    (fun k => by fin_cases k <;> exact fun _ _ h => congrArg Prod.fst h)
    (fun k z => by
      fin_cases k
      exacts [not_isPlanarAt_cylinder_end z (.inl rfl), not_isPlanarAt_cylinder_end z (.inr rfl)])
    (pairwise_disjoint_pair (disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, h⟩
      exact one_ne_zero (congrArg Prod.snd h))))
    (fun k => by fin_cases k; exacts [(γ i).continuous, (γ j).continuous])
    (fun k => by fin_cases k <;> assumption) (fun k => by fin_cases k <;> assumption)
    (pairwise_disjoint_pair hcd)
  have hrange : ∀ {t : I} {f : Circle → S} {ε : ℤˣ}, (∀ z, H (z, t) = f (z ^ (ε : ℤ))) →
      (range fun z => H (z, t)) = range f := fun {t f ε} h => by
    refine Subset.antisymm (range_subset_iff.2 fun z => ⟨_, (h z).symm⟩)
      (range_subset_iff.2 fun z => ⟨z ^ (ε : ℤ), (h _).trans ?_⟩)
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  exact ⟨H, hrange (hH 0), hrange (hH 1)⟩

/-- A boundary circle of a disc or an annulus generates the group. -/
private theorem mem_zpowers_peripheralWord {m : ℕ} (hm : m ≤ 1) (k : Fin (m + 1))
    (w : FreeGroup ((Fin 0 ⊕ Fin 0) ⊕ Fin m)) : w ∈ Subgroup.zpowers (peripheralWord 0 m k) := by
  have h : ∀ j : Fin m, FreeGroup.of (Sum.inr j) ∈ Subgroup.zpowers (peripheralWord 0 m k) := by
    intro j
    obtain rfl : m = 1 := by have := j.2; omega
    obtain rfl : j = 0 := Subsingleton.elim _ _
    induction k using Fin.lastCases with
    | cast i =>
      rw [peripheralWord_castSucc, Subsingleton.elim i 0]
      exact Subgroup.mem_zpowers _
    | last =>
      rw [peripheralWord_last, Subgroup.zpowers_inv]
      exact ⟨1, by simp [surfaceRelator]⟩
  refine (Subgroup.closure_le _).2 ?_ ((FreeGroup.closure_range_of _).symm ▸ Subgroup.mem_top w)
  rintro _ ⟨(j | j) | j, rfl⟩
  exacts [j.elim0, j.elim0, h j]

/-- **Loops that commute with a boundary circle.**  In the group of a compact connected orientable
surface a loop that commutes with a boundary circle is a power of the circle. -/
theorem IsOfType.mem_zpowers_circleClass (hS : IsOfType S g n 0) {c : C(Circle, S)}
    (hc : Injective c) (hcb : ∀ z, ¬ IsPlanarAt (c z)) {l : FundamentalGroup S (c 1)}
    (h : Commute l (FundamentalGroup.circleClass c)) :
    l ∈ Subgroup.zpowers (FundamentalGroup.circleClass c) := by
  obtain ⟨m, γ, rfl, hγi, hγb, hγd, i, -, rfl, -⟩ := hS.exists_circles hc hc hcb hcb (.inl rfl)
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles hS γ hγi hγb hγd (γ i 1)
  obtain ⟨ε, y, hy, hyε⟩ := hΦ i
  obtain ⟨u, hu⟩ := isConj_iff.1 (hy.isConj (FundamentalGroup.representsLoop_circleClass (γ i)))
  obtain ⟨v, rfl⟩ := (MulAut.conj u).surjective l
  have hv : Commute v y := (Commute.conj_iff u).1 (by rwa [hu])
  obtain ⟨k, hk⟩ : Φ v ∈ Subgroup.zpowers (peripheralWord g m i) := by
    by_cases hgm : g ≠ 0 ∨ 1 < m
    · refine (eq_and_mem_of_conj_peripheralWord hgm ε.ne_zero (k := i) (q := ε) ?_).2
      rw [← hyε, ← map_mul, hv.eq, map_mul, mul_inv_cancel_right]
    · obtain rfl : g = 0 := by omega
      exact mem_zpowers_peripheralWord (by omega) i _
  refine ⟨ε * k, ?_⟩
  have hvy : y ^ ((ε : ℤ) * k) = v := Φ.injective (by
    rw [map_zpow, hyε, ← zpow_mul, ← mul_assoc, Int.units_coe_mul_self, one_mul]
    exact hk)
  rw [← hvy, map_zpow, MulAut.conj_apply, hu]

end Surface
