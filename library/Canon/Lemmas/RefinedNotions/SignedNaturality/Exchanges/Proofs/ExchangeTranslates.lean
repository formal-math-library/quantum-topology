/-
Lemmas only: exchanges with one more small translate of the first upper circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.AddedTranslate
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.MarkedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelSystems

/-!
# Exchanges with one more translate

Let a lower family of circles be given with upper ones of two handlebodies, such that all periodic
domains are guarded.  With a small translate of the first upper circles these families are an
exchange as well.

## Main results

* `RefinedNotions.SignedNaturality.isExchangeSetting_addTranslate`.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FurtherTheory.FloerNaturality.HasBlockGuard (notMem_of_mem_w)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Singleton

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i : Fin N}

/-- One family has no periodic domains. -/
theorem blockDomains_singleton_le (i : Fin N) (B : AddSubgroup (D.Surface → ℤ)) :
    blockDomains D {i} ≤ B :=
  (AddSubgroup.closure_le _).2 <| by
    rintro P ⟨_, rfl, _, rfl, h, -⟩
    exact (h rfl).elim

/-- One family is related to itself. -/
theorem isSide_singleton (m : Fin D.k) (i : Fin N) : IsSide D m {i} where
  joined := by
    rintro _ rfl _ rfl
    exact .refl
  eq_zero P hP _ p _ := by
    rw [AddSubgroup.mem_bot.1 (blockDomains_singleton_le i ⊥ hP)]
    rfl

/-- One lower family and related upper ones, with the generators with one label when these have
guards. -/
theorem isSideSetting_singleton {T : Set (Fin N)} {κ : H1 D.Surface} (hk : D.k = 1) (hi : i ∉ T)
    (hT : IsSide D m T)
    (hg : ∀ b ∈ T, HasBlockGuard D T (range D.w) (labelGenerators D m κ i b)) :
    IsSideSetting D m .hat {i} T (labelGenerators D m κ) :=
  have ne {b} (hb : b ∈ T) : i ≠ b := fun h => hi (h ▸ hb)
  { one := hk
    ne := by
      rintro _ rfl b hb
      exact ne hb
    lower := isSide_singleton m i
    upper := hT
    closed := fun _ _ _ _ hab => isClassClosed_labelGenerators hab
    guard := by
      rintro _ rfl b hb
      exact HasDomainGuard.mono (hg b hb) (sup_le (blockDomains_singleton_le _ _) le_rfl)
        subset_rfl subset_rfl
    strong := fun h => absurd h (by simp [Flavour.hat])
    mem_lower := by
      rintro _ rfl _ rfl _ _ h
      exact (h rfl).elim
    mem_upper := by
      rintro _ rfl b hb b' hb' h y hy x v ⟨ψ⟩
      exact mem_labelGenerators_iff_upper (ne hb) h (ne hb') hy ψ (hT.isBlock b hb b' hb') }

end Singleton

variable {M : MultiDiagram 3} {m : Fin M.k} {κ κ' : H1 M.Surface}
  {S : ∀ a b : Fin 3, Set (M.Generator a b)} {G : Fin M.d → ℝ × ℝ → M.Surface} {u : ℝ × ℝ}

/-- **A small translate of the first upper circles** joins an exchange between generators with a
label for each handlebody. -/
theorem isExchangeSetting_addTranslate (H : IsExchangeSetting M m .hat {0} {1} {2} S)
    (hS : S 0 1 = labelGenerators M m κ 0 1) (hS' : S 0 2 = labelGenerators M m κ' 0 2)
    (h₁ : HasBlockGuard M {1, 2} (range M.w) (S 0 1))
    (hz : ∀ P ∈ blockDomains M {1, 2}, (∀ p ∉ ⋃ a, familySet M.curve a, 0 ≤ P p) →
      ∀ p ∉ ⋃ a, familySet M.curve a, P p = 0)
    {y : M.Generator 1 2} (hy : y ∈ torsionGenerators M m 1 2)
    (hM : IsMarkedTranslate M 1 G u) (h : M.IsFurtherFamily (bandCurve G u))
    (ht : IsWaveTranslate (M.addFamily h) G 0 u 0 1 3) {θ : (M.addFamily h).Generator 1 3}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G 0 u))
    (hθ' : θ ∈ torsionGenerators (M.addFamily h) m 1 3) :
    IsExchangeSetting (M.addFamily h) m .hat {0} {1, 3} {2} fun a b =>
      labelGenerators (M.addFamily h) m (![κ, κ, κ', κ] b) a b := by
  have hk : M.k = 1 := H.fst.one
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  -- the translate is related to the first upper circles
  have hjoin : AreEquivalentFamilies (M.w m) (M.curve 1) ((M.addFamily h).curve 3) ∧
      AreEquivalentFamilies (M.w m) ((M.addFamily h).curve 3) (M.curve 1) := by
    obtain ⟨hj, hu, -, Q, hw, hG, -⟩ := hM
    have hiso := Isotopy.isSmoothCircleIsotopy_mono (hG.isSmoothCircleIsotopy_bandCurve (v := 0)
      (v' := u) (by simp) hu) (singleton_subset_iff.2 (hw (mem_range_self m)))
    rw [← hj] at hiso
    exact ⟨.single (.inl hiso), .single (.inl (MOV.isSmoothCircleIsotopy_symm hiso))⟩
  have hspan : familySpan (M.addFamily h) 3 = familySpan (M.addFamily h) 1 :=
    FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies hjoin.2
  -- all periodic domains of the upper circles have both signs
  have hu : ({1, 3} ∪ {2} : Set (Fin 4)) = {1, 2, 3} := by
    ext a
    fin_cases a <;> simp
  have gy : HasBlockGuard (i := 1) (j := 2) (M.addFamily h) {1, 2, 3} ∅
      (torsionGenerators (M.addFamily h) m 1 2) :=
    (hasBlockGuard_torsionGenerators (m := m) hk h12 (by simp) (by simp) hz ∅).addTranslate h12 hM h
      (empty_subset _) fun x hx => ⟨x, hx, rfl⟩
  have hz' := eq_zero_of_hasBlockGuard (D := M.addFamily h) (m := m) hk (a := 1) (b := 2)
    (by decide) (by simp) (by simp) gy (x := y) hy hy
  have h3 : ({1, 3} : Set (Fin 4)) ⊆ {1, 2, 3} := by
    rintro a (rfl | rfl) <;> simp
  have hs : IsSide (M.addFamily h) m {1, 3} := ⟨by
    rintro a (rfl | rfl) b (rfl | rfl)
    exacts [.refl, hjoin.1, hjoin.2, .refl], fun P hP => hz' P (blockDomains_mono h3 hP)⟩
  -- guards
  have g₂ : HasBlockGuard (i := 0) (j := 2) (M.addFamily h) {1, 2, 3} (range M.w)
      (labelGenerators (M.addFamily h) m κ' 0 2) :=
    HasBlockGuard.addTranslate h12 (i := 0) (i' := 2) (S := S 0 2)
      ((H.guard 0 rfl 2 rfl).mono
        ((blockDomains_mono (by rintro a (rfl | rfl) <;> simp)).trans le_sup_right) subset_rfl
          subset_rfl) hM h subset_rfl fun x hx => ⟨x, hS' ▸ hx, rfl⟩
  have g₁ : HasBlockGuard (i := 0) (j := 1) (M.addFamily h) {1, 3} (range M.w)
      (labelGenerators (M.addFamily h) m κ 0 1) :=
    (HasBlockGuard.addTranslate h12 (i := 0) (i' := 1) h₁ hM h subset_rfl
      fun x hx => ⟨x, hS ▸ hx, rfl⟩).mono h3 subset_rfl subset_rfl
  have g₃ : HasBlockGuard (i := 0) (j := 3) (M.addFamily h) {1, 3} (range M.w)
      (labelGenerators (M.addFamily h) m κ 0 3) := by
    refine HasBlockGuard.of_triangles (D := M.addFamily h) hk m h01 h13 h03 hs.isBlock (by simp)
      (by simp) g₁ (notMem_of_mem_w (D := M.addFamily h)) fun v hv => ?_
    obtain ⟨Q, -, -, hG, hoff, -⟩ := ht.marks
    obtain ⟨ε, -, e, he⟩ := ht.copies
    obtain ⟨x, rfl⟩ := e.surjective v
    have hx := ht.nonempty_triangleClass h01 h13 h03 hG hoff (IsWaveTranslate.regions he) hθ x
    exact ⟨x, hx.elim fun ψ => (mem_labelGenerators_iff_upper (D := M.addFamily h) h01 h13 h03 hθ' ψ
      hspan.symm).2 hv, θ, hθ', hx⟩
  have hs' := isSide_singleton (D := M.addFamily h) m 2
  refine ⟨(isSideSetting_singleton (D := M.addFamily h) (i := 0) (κ := κ) hk (by simp) hs ?_).congr
    ?_, (isSideSetting_singleton (D := M.addFamily h) (i := 0) (κ := κ') hk (by decide) hs'
      ?_).congr ?_, isSideSetting_of_eq_zero hk (by simp) hs hs' (hu ▸ hz'), ?_, ?_, ?_,
        fun hf => absurd hf (by simp [Flavour.hat])⟩
  · rintro b (rfl | rfl)
    exacts [g₁, g₃]
  · rintro _ rfl b (rfl | rfl) <;> rfl
  · rintro _ rfl
    exact HasDomainGuard.mono g₂ (blockDomains_singleton_le _ _) subset_rfl subset_rfl
  · rintro _ rfl _ rfl
    rfl
  · rintro _ rfl b (rfl | rfl) _ rfl
    · exact H.span 0 rfl 1 rfl 2 rfl
    · rw [hspan]
      exact H.span 0 rfl 1 rfl 2 rfl
  · rintro b (rfl | rfl) _ rfl
    · exact H.pure 1 rfl 2 rfl
    · rw [hspan]
      exact H.pure 1 rfl 2 rfl
  · rintro _ rfl _ rfl
    exact HasDomainGuard.mono g₂ (sup_le (blockDomains_singleton_le _ _) (hu ▸ le_rfl)) subset_rfl
      subset_rfl

end RefinedNotions.SignedNaturality
