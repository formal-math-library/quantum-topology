import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Traversal
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Hypercube

/-!
# Skein functions of flat states

A skein function of level `n` gives a value to every pattern of a flat diagram with at most `n`
live crossings, satisfies the skein relation at each of them, and is `g c` on every pattern that
is ascending along some traversal, `c` being the number of components. It does not change when
crossings that are ascending in every smoothing of the others are replaced by markers.
-/

namespace Canon

namespace SkeinState

section Lists

variable {X : Type*} {S : Finset X} {o : X → Bool} {P Q l m : List (X × Bool)}

/-- Two adjacent stretches without common live crossings may be exchanged. -/
lemma IsAscending.swap_middle (h : IsAscending S o (P ++ (l ++ m) ++ Q))
    (hlm : ∀ a ∈ l, ∀ b ∈ m, a.1 = b.1 → a.1 ∉ S) :
    IsAscending S o (P ++ (m ++ l) ++ Q) := by
  simp only [isAscending_append, List.mem_append] at h ⊢
  obtain ⟨⟨hP, ⟨hl, hm, -⟩, hPlm⟩, hQ, hlQ⟩ := h
  refine ⟨⟨hP, ⟨hm, hl, fun b hb a ha he hbS => absurd (he ▸ hbS) (hlm a ha b hb he.symm)⟩,
    fun a ha b hb => hPlm a ha b hb.symm⟩, hQ, fun a ha b hb => ?_⟩
  exact hlQ a (ha.imp_right Or.symm) b hb

/-- Two patterns ascending along a list of all the visits agree at every live crossing. -/
lemma IsAscending.eqOn {o' : X → Bool} (h : IsAscending S o l) (h' : IsAscending S o' l)
    (hl : ∀ v, v ∈ l) : ∀ x ∈ (S : Set X), o x = o' x := fun _ hx =>
  h.eq_of_mem h' hx (hl _) (hl _)

end Lists

variable {X : Type*} [DecidableEq X] {R : Type*} [CommRing R]

/-- The right-hand side of the skein equation at a crossing: `z` times the smoothed value. -/
def smoothTerm (z : R) (F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R)
    (σ : Equiv.Perm (X × Bool)) (S : Finset X) (x : X) (o : X → Bool) : R :=
  z * F (smoothPerm σ x) (S.erase x) o

/-- A skein function of level `n`, with the value `g c` on ascending patterns of `c` components. -/
structure IsSkeinFunction (v : Rˣ) (z : R) (g : ℕ → R) (n : ℕ)
    (F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R) : Prop where
  skein : ∀ σ S, IsFlat σ S → S.card ≤ n → SolvesSkein v⁻¹ (-v) S (smoothTerm z F σ S) (F σ S)
  dependsOn : ∀ σ S, IsFlat σ S → S.card ≤ n → DependsOn (F σ S) (S : Set X)
  value : ∀ σ S ts o, IsFlat σ S → S.card ≤ n → IsTraversal σ ts →
    IsAscending S o ts.flatten → F σ S o = g (numCycles σ)

variable {v : Rˣ} {z : R} {g : ℕ → R} {n : ℕ}
  {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}

/-- A skein function solves the skein equations at any set of live crossings. -/
lemma IsSkeinFunction.solves_mono (hF : IsSkeinFunction v z g n F) {σ : Equiv.Perm (X × Bool)}
    {S M : Finset X} (hflat : IsFlat σ S) (hn : S.card ≤ n) (hM : M ⊆ S) :
    SolvesSkein v⁻¹ (-v) M (smoothTerm z F σ S) (F σ S) :=
  fun x hx => hF.skein σ S hflat hn x (hM hx)

/-- Crossings in `S` but not in `U` may be replaced by markers, if in every diagram that is
obtained by changing the successor only at crossings in `U` they are ascending along some
traversal. -/
lemma IsSkeinFunction.eq_deaden (hF : IsSkeinFunction v z g n F) {σ : Equiv.Perm (X × Bool)}
    {S U : Finset X} (hS : IsFlat σ S) (hU : IsFlat σ U) (hUS : U ⊆ S) (hn : S.card ≤ n)
    {o : X → Bool} (hT : ∀ σ' : Equiv.Perm (X × Bool), (∀ w, w.1 ∉ U → σ' w = σ w) →
      ∃ ts, IsTraversal σ' ts ∧ IsAscending (S \ U) o ts.flatten) :
    F σ S o = F σ U o := by
  induction hk : U.card using Nat.strong_induction_on generalizing σ S U o with
  | _ k ih =>
    obtain ⟨ts, hts, hasc⟩ := hT σ fun _ _ => rfl
    set a := ascendingPattern ts.flatten
    have haS : IsAscending S a ts.flatten := isAscending_ascendingPattern S hts.nodup
    have hcard : U.card ≤ n := (Finset.card_le_card hUS).trans hn
    refine eq_of_solvesSkein (U := S) (Finset.Subset.refl U) (hF.solves_mono hS hn hUS)
      (hF.skein σ U hU hcard) (hF.dependsOn σ S hS hn) (fun p q hpq => hF.dependsOn σ U hU hcard
        fun i hi => hpq i (hUS hi)) (o := a) ?_ ?_ ?_
    · intro x hx p hp _
      simp only [smoothTerm]
      congr 1
      have hsub : U.erase x ⊆ S.erase x := Finset.erase_subset_erase x hUS
      have hdiff : S.erase x \ U.erase x = S \ U := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        refine ⟨fun h => ⟨h.1.2, fun hy => h.2 ⟨h.1.1, hy⟩⟩, fun h =>
            ⟨⟨?_, h.1⟩, fun hy => h.2 hy.2⟩⟩
        rintro rfl
        exact h.2 hx
      refine ih _ (hk ▸ Finset.card_erase_lt_of_mem hx) (hS.smooth (hUS hx)) (hU.smooth hx) hsub
        (Finset.card_erase_le.trans hn) (fun σ' hσ' => ?_) rfl
      obtain ⟨ts', hts', hasc'⟩ := hT σ' fun w hw => by
        have hne : w.1 ≠ x := fun e => hw (e ▸ hx)
        rw [hσ' w (fun h => hw (Finset.mem_of_mem_erase h)), smoothPerm_apply_of_ne hne]
      refine ⟨ts', hts', hdiff ▸ hasc'.congr fun y hy => ?_⟩
      rw [Finset.mem_sdiff] at hy
      rw [hp y hy.1 hy.2]
      exact (haS.mono (Finset.sdiff_subset (t := U))).eqOn hasc hts.complete y
        (Finset.mem_sdiff.2 hy)
    · rw [hF.value σ S ts a hS hn hts haS, hF.value σ U ts a hU hcard hts (haS.mono hUS)]
    · intro y hy hyU
      exact ((haS.mono (Finset.sdiff_subset (t := U))).eqOn hasc hts.complete y
        (Finset.mem_sdiff.2 ⟨hy, hyU⟩)).symm

end SkeinState

end Canon
