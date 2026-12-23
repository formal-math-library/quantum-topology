/-
Gauss data of closed space curves with generic vertical projection.
-/
import Canon.Lemmas.Reidemeister.ReadOffStability

/-!
# Gauss data of generic closed curves

Finitely many closed curves whose vertical projection is in general position, with different
heights at every double point, have finitely many crossings and signed Gauss data.

## Main result

* `Reidemeister.IsGeneric.exists_gaussReadOff`.
-/

open Diagram (planeDet vertProj)

namespace Reidemeister

variable {ι : Type*} {T : ℝ}

/-- A real number has a representative modulo a positive period in `[0, T)`. -/
theorem exists_samePoint_mem_Ico (hT : 0 < T) (x : ι × ℝ) :
    ∃ y : ι × ℝ, SamePoint (fun _ => T) y x ∧ y.2 ∈ Set.Ico 0 T := by
  refine ⟨(x.1, Int.fract (x.2 / T) * T), ⟨rfl, ⌊x.2 / T⌋, ?_⟩, ?_⟩
  · simp only
    rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hT.ne']
  · exact ⟨mul_nonneg (Int.fract_nonneg _) hT.le,
      mul_lt_of_lt_one_left hT (Int.fract_lt_one _)⟩

/-- Representatives in one period are unique. -/
theorem eq_of_samePoint_of_mem_Ico (hT : 0 < T) {x y : ι × ℝ}
    (h : SamePoint (fun _ => T) x y) (hx : x.2 ∈ Set.Ico 0 T) (hy : y.2 ∈ Set.Ico 0 T) :
    x = y := by
  obtain ⟨h1, k, hk⟩ := h
  refine Prod.ext h1 ?_
  have hk0 : k = 0 := by
    have e1 : -1 < (k : ℝ) := by nlinarith [hx.2, hy.1]
    have e2 : (k : ℝ) < 1 := by nlinarith [hx.1, hy.2]
    have e1' : (-1 : ℤ) < k := by exact_mod_cast e1
    have e2' : k < 1 := by exact_mod_cast e2
    omega
  rw [hk, hk0]
  simp

/-- **Gauss data of generic closed curves.**  Closed curves whose vertical projection is in
general position, with different heights at every double point, have signed Gauss data with
numbered crossings. -/
theorem IsGeneric.exists_gaussReadOff [Finite ι] {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hgen : IsGeneric T fun i t => vertProj (γ i t))
    (hγ : ∀ i, Differentiable ℝ (γ i)) (hper : ∀ i, Function.Periodic (γ i) T)
    (hne : ∀ i j s t, IsCrossing T (fun i t => vertProj (γ i t)) i j s t → γ i s 2 ≠ γ j t 2) :
    ∃ (n : ℕ) (pt : Fin n → Bool → ι × ℝ) (sgn : Fin n → Bool)
      (nxt : Fin n × Bool → Fin n × Bool) (loops : ℕ),
      GaussReadOff (fun _ => T) γ pt sgn nxt loops := by
  have hT := hgen.period_pos
  let S : Set ((ι × ℝ) × (ι × ℝ)) := {c | c.1.2 ∈ Set.Ico 0 T ∧ c.2.2 ∈ Set.Ico 0 T ∧
    IsCrossing T (fun i t => vertProj (γ i t)) c.1.1 c.2.1 c.1.2 c.2.2 ∧
    γ c.2.1 c.2.2 2 < γ c.1.1 c.1.2 2}
  obtain ⟨σ, hσ, hsep⟩ := hgen.exists_separation
  -- a passage determines the crossing
  have hdet : ∀ {a b b' : ι × ℝ}, b.2 ∈ Set.Ico 0 T → b'.2 ∈ Set.Ico 0 T →
      IsCrossing T (fun i t => vertProj (γ i t)) a.1 b.1 a.2 b.2 →
      IsCrossing T (fun i t => vertProj (γ i t)) a.1 b'.1 a.2 b'.2 → b = b' := by
    intro a b b' hb hb' h h'
    rcases hgen.no_triple b.1 a.1 b'.1 b.2 a.2 b'.2 h.1.symm h'.1 with e | e | e
    · exact absurd ⟨e.1.symm, (samePoint_iff.1 (samePoint_iff.2 e).symm).2⟩ h.2
    · exact absurd e h'.2
    · exact eq_of_samePoint_of_mem_Ico hT (samePoint_iff.2 e) hb hb'
  have hfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun c => (c.1.1, ⌊c.1.2 / σ⌋)) ?_ ?_
    · refine (Set.finite_univ.prod (Set.finite_Icc (0 : ℤ) ⌊T / σ⌋)).subset ?_
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨Set.mem_univ _, Int.floor_nonneg.2 (div_nonneg hc.1.1 hσ.le),
        Int.floor_mono (div_le_div_of_nonneg_right hc.1.2.le hσ.le)⟩
    · rintro ⟨⟨i, s⟩, b⟩ hc ⟨⟨i', s'⟩, b'⟩ hc' e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain rfl : s = s' := by
        refine hsep i b.1 b'.1 s b.2 s' b'.2 hc.2.2.1 hc'.2.2.1 ?_
        have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e
        rwa [← sub_div, abs_div, abs_of_pos hσ, div_lt_one hσ] at h1
      exact congrArg _ (hdet hc.2.1 hc'.2.1 hc.2.2.1 hc'.2.2.1)
  obtain ⟨n, ⟨e⟩⟩ := @Finite.exists_equiv_fin S hfin.to_subtype
  set pt : Fin n → Bool → ι × ℝ := fun c b => bif b then (e.symm c).1.1 else (e.symm c).1.2
    with hpt
  have hmem : ∀ c b, (pt c b).2 ∈ Set.Ico 0 T := fun c b => by
    cases b
    · exact (e.symm c).2.2.1
    · exact (e.symm c).2.1
  refine ⟨n, pt, GaussReadOff.exists_of_labelling (T := fun _ => T) (γ := γ) (pt := pt)
    (fun _ => hT) (fun c => sameShadowAt_iff.2 (e.symm c).2.2.2.1.1) (fun c => (e.symm c).2.2.2.2)
    (fun c b c' b' hs => ?_) (fun x y hxy hns => ?_) (fun c => ?_)⟩
  · have he := eq_of_samePoint_of_mem_Ico hT hs (hmem c b) (hmem c' b')
    obtain ⟨⟨⟨a1, b1⟩, hc⟩, rfl⟩ := e.surjective.exists.1 ⟨c, rfl⟩
    obtain ⟨⟨⟨a2, b2⟩, hc'⟩, rfl⟩ := e.surjective.exists.1 ⟨c', rfl⟩
    simp only [hpt, Equiv.symm_apply_apply] at he
    -- the crossing and the side are read off the passage
    have hsymm : ∀ {a b : ι × ℝ}, IsCrossing T (fun i t => vertProj (γ i t)) a.1 b.1 a.2 b.2 →
        IsCrossing T (fun i t => vertProj (γ i t)) b.1 a.1 b.2 a.2 := fun h =>
      ⟨h.1.symm, fun e => h.2 (samePoint_iff.1 (samePoint_iff.2 e).symm)⟩
    cases b <;> cases b' <;> simp only [cond_true, cond_false] at he <;> subst he
    · obtain rfl := hdet hc.1 hc'.1 (hsymm hc.2.2.1) (hsymm hc'.2.2.1)
      exact ⟨rfl, rfl⟩
    · obtain rfl := hdet hc.1 hc'.2.1 (hsymm hc.2.2.1) hc'.2.2.1
      exact absurd hc'.2.2.2 (not_lt.2 hc.2.2.2.le)
    · obtain rfl := hdet hc.2.1 hc'.1 hc.2.2.1 (hsymm hc'.2.2.1)
      exact absurd hc'.2.2.2 (not_lt.2 hc.2.2.2.le)
    · obtain rfl := hdet hc.2.1 hc'.2.1 hc.2.2.1 hc'.2.2.1
      exact ⟨rfl, rfl⟩
  · obtain ⟨x', hx, hxI⟩ := exists_samePoint_mem_Ico hT x
    obtain ⟨y', hy, hyI⟩ := exists_samePoint_mem_Ico hT y
    have hcr : IsCrossing T (fun i t => vertProj (γ i t)) x'.1 y'.1 x'.2 y'.2 := by
      refine ⟨?_, fun hs => hns ((hx.symm.trans (samePoint_iff.2 hs)).trans hy)⟩
      simp only [hx.apply_eq hper, hy.apply_eq hper]
      exact sameShadowAt_iff.1 hxy
    rcases lt_or_gt_of_ne (hne _ _ _ _ hcr) with hlt | hgt
    · exact ⟨e ⟨(y', x'), hyI, hxI,
        ⟨hcr.1.symm, fun hs => hcr.2 (samePoint_iff.1 (samePoint_iff.2 hs).symm)⟩, hlt⟩, false,
        by simpa [hpt] using hx, by simpa [hpt] using hy⟩
    · exact ⟨e ⟨(x', y'), hxI, hyI, hcr, hgt⟩, true,
        by simpa [hpt] using hx, by simpa [hpt] using hy⟩
  · have h := hgen.transversal _ _ _ _ (e.symm c).2.2.2.1
    rw [Diagram.deriv_vertProj_comp (hγ _ _), Diagram.deriv_vertProj_comp (hγ _ _)] at h
    rw [turn_eq_planeDet]
    exact h

end Reidemeister
