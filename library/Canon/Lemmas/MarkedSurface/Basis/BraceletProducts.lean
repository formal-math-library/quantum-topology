/-
Products of bracelets of disjoint curves are sums of bracelets.
-/
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.MarkedSurface.SkeinBasic

/-!
# Products of bracelets of disjoint curves

A finite family of weighted curves that meet one another at most in marked points need not be a
lamination, as some of them may be ambient isotopic. By `T_a T_b = T_(a+b) + T_|a-b|` and
`T_0 = 2` the product of their bracelets is still a sum of bracelets of laminations.

## Main definitions

* `MarkedSurface.braceletFactor M C a`: the bracelet of one weighted curve.

## Main results

* `MarkedSurface.prod_braceletFactor_mem_closure`: the product is a sum of bracelets.
-/

open Polynomial

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

open Classical in
/-- The factor of the curve `C` of weight `a` in a bracelet. -/
noncomputable def braceletFactor (M C : Set S) (a : ℕ) : SkeinAlgebra M :=
  if C ∩ M = ∅ then aeval (SkeinAlgebra.mk M C) (Chebyshev.C ℤ a)
  else SkeinAlgebra.mk M C ^ a

/-- The bracelet is the product of the factors of its curves. -/
theorem bracelet_eq_prod_braceletFactor (M : Set S) (μ : Set S →₀ ℕ) :
    bracelet M μ = μ.prod (braceletFactor M) :=
  rfl

/-- Ambient isotopic curves have equal factors. -/
theorem braceletFactor_eq_of_ambientIsotopic {C C' : Set S} (hC : IsCurveDiagram M C)
    (hC' : IsCurveDiagram M C') (h : AmbientIsotopic M C C') (a : ℕ) :
    braceletFactor M C a = braceletFactor M C' a := by
  unfold braceletFactor
  rw [SkeinAlgebra.mk_eq_of_ambientIsotopic hC hC' h, h.inter_marked_eq]

/-- The bracelets of the laminations with curves in a set `R`. -/
private def braceletsIn (M : Set S) (R : Set (Set S)) : Set (SkeinAlgebra M) :=
  bracelet M '' {μ | IsIntegerLamination M μ ∧ (μ.support : Set (Set S)) ⊆ R}

/-- A sum of bracelets with curves in `R`, times the factor of a curve of `R`, is again one. -/
private theorem mul_braceletFactor_mem_closure {R : Set (Set S)}
    (hR : ∀ C ∈ R, IsIrreducible M C ∧ IsConnected (C \ M))
    (hR' : ∀ C ∈ R, ∀ C' ∈ R, C ≠ C' → C ∩ C' ⊆ M ∧ ¬ AmbientIsotopic M C C')
    {C : Set S} (hC : C ∈ R) {a : ℕ} (ha : 0 < a) {x : SkeinAlgebra M}
    (hx : x ∈ AddSubmonoid.closure (braceletsIn M R)) :
    x * braceletFactor M C a ∈ AddSubmonoid.closure (braceletsIn M R) := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | mem x hx =>
    obtain ⟨μ, ⟨-, hμR⟩, rfl⟩ := hx
    have hlam : ∀ ν : Set S →₀ ℕ, (ν.support : Set (Set S)) ⊆ R →
        bracelet M ν ∈ AddSubmonoid.closure (braceletsIn M R) := fun ν hν =>
      AddSubmonoid.subset_closure ⟨ν, ⟨⟨fun D hD => hR D (hν hD),
        fun D hD D' hD' hne => hR' D (hν hD) D' (hν hD') hne⟩, hν⟩, rfl⟩
    set ρ := μ.erase C with hρ
    have hρR : (ρ.support : Set (Set S)) ⊆ R := by
      rw [hρ, Finsupp.support_erase]
      exact (Finset.coe_subset.2 (Finset.erase_subset _ _)).trans hμR
    have hins : ∀ b, 0 < b → bracelet M ρ * braceletFactor M C b ∈
        AddSubmonoid.closure (braceletsIn M R) := fun b hb => by
      have hdis : Disjoint ρ.support (Finsupp.single C b).support := by
        rw [Finsupp.support_single _ hb.ne', Finset.disjoint_singleton_right, hρ,
          Finsupp.support_erase]
        exact Finset.notMem_erase C _
      have he : bracelet M (ρ + Finsupp.single C b) = bracelet M ρ * braceletFactor M C b := by
        simp only [bracelet_eq_prod_braceletFactor]
        rw [Finsupp.prod_add_index_of_disjoint hdis]
        congr 1
        show ∏ D ∈ (Finsupp.single C b).support, braceletFactor M D (Finsupp.single C b D) = _
        rw [Finsupp.support_single _ hb.ne', Finset.prod_singleton, Finsupp.single_eq_same]
      rw [← he]
      refine hlam _ fun D hD => ?_
      rcases Finset.mem_union.1 (Finsupp.support_add hD) with h | h
      · exact hρR h
      · rw [Finsupp.support_single _ hb.ne', Finset.mem_singleton] at h
        exact h ▸ hC
    by_cases hCμ : C ∈ μ.support
    · have hb : 0 < μ C := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hCμ)
      have he : bracelet M μ = braceletFactor M C (μ C) * bracelet M ρ := by
        simp only [bracelet_eq_prod_braceletFactor]
        exact (Finsupp.mul_prod_erase μ C _ hCμ).symm
      rw [he, mul_comm (braceletFactor M C (μ C)), mul_assoc]
      set b := μ C
      by_cases hloop : C ∩ M = ∅
      · have hmul : braceletFactor M C b * braceletFactor M C a = braceletFactor M C (b + a) +
            aeval (SkeinAlgebra.mk M C) (Chebyshev.C ℤ ((b : ℤ) - a)) := by
          unfold braceletFactor
          rw [if_pos hloop, if_pos hloop, if_pos hloop, ← map_mul, ← map_add,
            Chebyshev.C_mul_C, Nat.cast_add]
        rw [hmul, mul_add]
        refine add_mem (hins _ (by omega)) ?_
        rcases lt_trichotomy b a with h | h | h
        · have := hins (a - b) (by omega)
          rw [braceletFactor, if_pos hloop, Nat.cast_sub h.le] at this
          rwa [show ((b : ℤ) - a) = -((a : ℤ) - b) by ring, Chebyshev.C_neg]
        · rw [h, sub_self, Chebyshev.C_zero, map_ofNat, mul_two]
          exact add_mem (hlam ρ hρR) (hlam ρ hρR)
        · have := hins (b - a) (by omega)
          rwa [braceletFactor, if_pos hloop, Nat.cast_sub h.le] at this
      · have hmul : braceletFactor M C b * braceletFactor M C a = braceletFactor M C (b + a) := by
          unfold braceletFactor
          rw [if_neg hloop, if_neg hloop, if_neg hloop, pow_add]
        rw [hmul]
        exact hins _ (by omega)
    · have he : μ = ρ := (Finsupp.erase_of_notMem_support hCμ).symm
      rw [he]
      exact hins a ha

/-- The product of the bracelets of finitely many weighted connected irreducible curves that
meet one another at most in marked points is a sum of bracelets of integer laminations. -/
theorem prod_braceletFactor_mem_closure {ι : Type*} (s : Finset ι) (C : ι → Set S) (w : ι → ℕ)
    (hC : ∀ i ∈ s, IsIrreducible M (C i) ∧ IsConnected (C i \ M))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → C i ∩ C j ⊆ M) (hw : ∀ i ∈ s, 0 < w i) :
    ∏ i ∈ s, braceletFactor M (C i) (w i) ∈
      AddSubmonoid.closure (bracelet M '' {μ | IsIntegerLamination M μ}) := by
  classical
  let cls : Set S → Finset (Set S) := fun D => (s.image C).filter fun E => AmbientIsotopic M D E
  let pick : Finset (Set S) → Set S := fun t => if h : t.Nonempty then h.choose else ∅
  have hpick : ∀ i ∈ s, (∃ j ∈ s, C j = pick (cls (C i))) ∧
      AmbientIsotopic M (C i) (pick (cls (C i))) := fun i hi => by
    have hne : (cls (C i)).Nonempty :=
      ⟨C i, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem C hi, exists_isotopy_refl M (C i)⟩⟩
    have h : pick (cls (C i)) ∈ cls (C i) := by
      simp only [pick, dif_pos hne]
      exact hne.choose_spec
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    exact ⟨Finset.mem_image.1 h1, h2⟩
  set R : Set (Set S) := (fun i => pick (cls (C i))) '' (s : Set ι)
  have hR : ∀ D ∈ R, IsIrreducible M D ∧ IsConnected (D \ M) := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨⟨j, hj, he⟩, -⟩ := hpick i hi
    show IsIrreducible M (pick (cls (C i))) ∧ IsConnected (pick (cls (C i)) \ M)
    rw [← he]
    exact hC j hj
  have hR' : ∀ D ∈ R, ∀ D' ∈ R, D ≠ D' → D ∩ D' ⊆ M ∧ ¬ AmbientIsotopic M D D' := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ hne
    obtain ⟨⟨j, hj, he⟩, hiso⟩ := hpick i hi
    obtain ⟨⟨j', hj', he'⟩, hiso'⟩ := hpick i' hi'
    refine ⟨?_, fun h => hne ?_⟩
    · show pick (cls (C i)) ∩ pick (cls (C i')) ⊆ M
      rw [← he, ← he']
      exact hd j hj j' hj' fun hjj => hne (he.symm.trans (hjj ▸ he'))
    · have hii : AmbientIsotopic M (C i) (C i') :=
        exists_isotopy_trans (exists_isotopy_trans hiso h) (exists_isotopy_symm hiso')
      have : cls (C i) = cls (C i') := Finset.filter_congr fun E _ =>
        ⟨fun hE => exists_isotopy_trans (exists_isotopy_symm hii) hE,
          fun hE => exists_isotopy_trans hii hE⟩
      show pick (cls (C i)) = pick (cls (C i'))
      rw [this]
  have key : ∀ t ⊆ s, ∏ i ∈ t, braceletFactor M (C i) (w i) ∈
      AddSubmonoid.closure (braceletsIn M R) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine AddSubmonoid.subset_closure ⟨0, ⟨⟨fun D hD => absurd hD (by simp),
        fun D hD => absurd hD (by simp)⟩, by simp⟩, ?_⟩
      simp [bracelet_eq_prod_braceletFactor]
    | insert i t hit ih =>
      intro hts
      have hi := hts (Finset.mem_insert_self i t)
      obtain ⟨⟨j, hj, he⟩, hiso⟩ := hpick i hi
      have hcd : IsCurveDiagram M (pick (cls (C i))) := (hR _ ⟨i, hi, rfl⟩).1.1
      rw [Finset.prod_insert hit, mul_comm,
        braceletFactor_eq_of_ambientIsotopic (hC i hi).1.1 hcd hiso]
      exact mul_braceletFactor_mem_closure hR hR' ⟨i, hi, rfl⟩ (hw i hi)
        (ih ((Finset.subset_insert i t).trans hts))
  exact AddSubmonoid.closure_mono (Set.image_mono fun μ hμ => hμ.1) (key s subset_rfl)

end MarkedSurface
