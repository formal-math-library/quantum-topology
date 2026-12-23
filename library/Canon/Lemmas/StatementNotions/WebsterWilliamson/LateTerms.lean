import Canon.Lemmas.StatementNotions.WebsterWilliamson.SpectralSequences
import Canon.StatementNotions.WebsterWilliamson.Convergence
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Limits of the terms of a spectral sequence

## Main results

* `Supplements.WebsterWilliamson.exists_limit_lateTerms_iff`: the limit does not depend on the
  page from which the terms are taken.
* `Supplements.WebsterWilliamson.convergesTo_of_finite`: convergence with finite filtrations.
-/

open CategoryTheory Limits Opposite WebsterWilliamson

namespace Supplements.WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] {r₀ : ℤ} {E : CohomologicalSpectralSequence A r₀}

section LateTerms

variable {i : ℤ × ℤ} {s : ℤ} (hs : r₀ ≤ s)
  (h : ∀ (r : ℤ) (hr : s ≤ r) (j : ℤ × ℤ), (E.page r).d j i = 0)

theorem lateTerms_map (n : ℕ) : (lateTerms E i hs h).map (homOfLE (n.le_add_right 1)).op =
    (E.pageXIsoOfEq i (s + (n + 1 : ℕ)) (s + n + 1)).hom ≫
      E.edgeMono (by lia) i (h (s + n) (by lia) _) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

omit hs h in
theorem pageXIsoOfEq_comp_edgeMono {r r' t t' : ℤ} (hr : r₀ ≤ r) (e : r = r') (et : t = r + 1)
    (et' : t' = r' + 1) (h : (E.page r).d _ i = 0) (h' : (E.page r').d _ i = 0) :
    ((E.pageXIsoOfEq i t (r + 1)).hom ≫ E.edgeMono hr i h) ≫ (E.pageXIsoOfEq i r r' e).hom =
      (E.pageXIsoOfEq i t t').hom ≫
        (E.pageXIsoOfEq i t' (r' + 1)).hom ≫ E.edgeMono (e ▸ hr) i h' := by
  subst e et et'
  simp [SpectralSequence.pageXIsoOfEq]

/-- The terms from a later page on are a final part of the sequence. -/
theorem nonempty_comp_lateTerms_iso (k : ℕ) (hs' : r₀ ≤ s + k)
    (h' : ∀ (r : ℤ) (hr : s + k ≤ r) (j), (E.page r).d j i = 0) :
    Nonempty ((monotone_id.const_add k).functor.op ⋙ lateTerms E i hs h ≅
      lateTerms E i hs' h') := by
  have e (n : ℕ) : s + (k + n : ℕ) = s + k + n := by push_cast; ring
  have e₀ (n : ℕ) : r₀ ≤ s + (k + n : ℕ) := hs.trans (le_add_of_nonneg_right (k + n).cast_nonneg)
  let α : (monotone_id.const_add k).functor.op ⋙ lateTerms E i hs h ⟶ lateTerms E i hs' h' :=
    NatTrans.ofOpSequence (fun n ↦ (E.pageXIsoOfEq i _ _ (e n) (e₀ n)).hom) fun n ↦ by
      refine (congrArg (· ≫ _) (lateTerms_map hs h (k + n))).trans ?_
      refine .trans ?_ (congrArg (_ ≫ ·) (lateTerms_map _ _ n).symm)
      exact pageXIsoOfEq_comp_edgeMono _ (e n) (by push_cast; ring) (by push_cast; ring) _ _
  have (n : ℕᵒᵖ) : IsIso (α.app n) :=
    inferInstanceAs (IsIso (E.pageXIsoOfEq i _ _ (e n.unop) (e₀ _)).hom)
  exact ⟨NatIso.ofComponents (fun n ↦ asIso (α.app n)) fun f ↦ α.naturality f⟩

/-- The limit does not depend on the page from which the terms are taken. -/
theorem exists_limit_lateTerms_iff {t : ℤ} (ht : r₀ ≤ t)
    (h' : ∀ (r : ℤ) (hr : t ≤ r) (j : ℤ × ℤ), (E.page r).d j i = 0) (L : A) :
    (∃ _ : HasLimit (lateTerms E i hs h), Nonempty (limit (lateTerms E i hs h) ≅ L)) ↔
      ∃ _ : HasLimit (lateTerms E i ht h'), Nonempty (limit (lateTerms E i ht h') ≅ L) := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht h' hs h (le_of_not_ge hst)).symm
  obtain ⟨k, rfl⟩ := Int.le.dest hst
  obtain ⟨e⟩ := nonempty_comp_lateTerms_iso hs h k ht h'
  let f := (monotone_id.const_add k).functor
  have : f.Final := (Monotone.final_functor_iff _).2 fun n ↦ ⟨n, n.le_add_left k⟩
  constructor
  · rintro ⟨_, ⟨i⟩⟩
    have := hasLimit_of_iso e
    exact ⟨this, ⟨(HasLimit.isoOfNatIso e).symm ≪≫ Functor.Initial.limitIso f.op _ ≪≫ i⟩⟩
  · rintro ⟨_, ⟨i⟩⟩
    have := hasLimit_of_iso e.symm
    have := Functor.Initial.hasLimit_of_comp f.op (G := lateTerms E _ hs h)
    exact ⟨this, ⟨(Functor.Initial.limitIso f.op _).symm ≪≫ HasLimit.isoOfNatIso e ≪≫ i⟩⟩

end LateTerms

/-- A spectral sequence converges if the terms on its late pages, where the differentials vanish,
are the graded pieces of finite filtrations. -/
theorem convergesTo_of_finite {X : ℤ → A} (h : ∀ n, ∃ (F : ℤ → Subobject (X n)) (hF : Antitone F)
    (s : ℤ) (hs : r₀ ≤ s), (∃ a b, F a = ⊤ ∧ F b = ⊥) ∧ ∀ p, (∀ (r : ℤ) (hr : s ≤ r) (i : ℤ × ℤ),
      (E.page r).d (p, n - p) i = 0 ∧ (E.page r).d i (p, n - p) = 0) ∧
        Nonempty ((E.page s).X (p, n - p) ≅
          cokernel ((F (p + 1)).ofLE (F p) (hF (lt_add_one p).le)))) : ConvergesTo E X := by
  intro n
  obtain ⟨F, hF, s, hs, ⟨a, b, ha, hb⟩, h⟩ := h n
  refine ⟨F, hF, ⟨fun _ _ ↦ le_top, fun _ hU ↦ ha ▸ hU ⟨a, rfl⟩⟩,
    ⟨fun _ _ ↦ bot_le, fun _ hU ↦ hb ▸ hU ⟨b, rfl⟩⟩, fun p ↦ ?_⟩
  exact ⟨s, hs, fun r hr i ↦ ((h p).1 r hr i).2, (SpectralSequence.exists_limit_iff hs
    (fun r hr i ↦ ((h p).1 r hr i).2) (fun r hr i ↦ ((h p).1 r hr i).1) rfl _).2 (h p).2⟩

end Supplements.WebsterWilliamson
