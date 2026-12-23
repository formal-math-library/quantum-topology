import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandBoundary

/-!
# Gluing the band back

Where the region cut open along a band is a square times a circle, with the tori and the faces of
the cut on its four sides, the region is the torus times an interval: the band fills in the angles
between `-π/2` and `π/2` and the square the others.

## Main results

* `Canon.CompanionTorus.IsTorusBand.exists_product`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Real

namespace Canon

namespace CompanionTorus

namespace IsTorusBand

variable {X : Set (Circle × ℂ)} {b : C((Circle × I) × ℝ, X)} {o i : C(Torus, X)}

/-- A region between two tori whose cut along a band is a square times a circle, the four sides
matching the two tori and the two faces of the cut, is the torus times an interval. -/
theorem exists_product (h : IsTorusBand b o i) (G : (I × I) × Circle ≃ₜ cutRegion b)
    (h0 : ∀ a ζ, (G ((a, 0), ζ) : X) = o (Circle.exp (π / 2 + π * a), ζ))
    (h1 : ∀ a ζ, (G ((a, 1), ζ) : X) ∈ range i)
    (hl : ∀ r ζ, (G ((0, r), ζ) : X) = b ((ζ, r), 1 / 4))
    (hr : ∀ r ζ, (G ((1, r), ζ) : X) = b ((ζ, r), -(1 / 4))) :
    ∃ H : Torus × I ≃ₜ X, (∀ x, H (x, 0) = o x) ∧ ∀ x, H (x, 1) ∈ range i := by
  have hπ := Real.pi_pos
  let u₀ : ℝ := -(π / 2)
  let u₁ : ℝ := 3 * π / 2
  let a : ℝ → I := fun u => projIcc 0 1 zero_le_one ((u - π / 2) / π)
  have ha : ∀ u, π / 2 ≤ u → u ≤ u₁ → π / 2 + π * (a u : ℝ) = u := fun u hu hu' => by
    rw [show (a u : ℝ) = (u - π / 2) / π from congrArg Subtype.val (projIcc_of_mem _
      ⟨div_nonneg (by linarith) hπ.le, by
        rw [div_le_one hπ]; simp only [u₁] at hu'; linarith⟩)]
    field_simp
    ring
  let φ : ↥(Icc u₀ u₁) × (Circle × I) → X := fun p =>
    if (p.1 : ℝ) ≤ π / 2 then b (p.2, 1 / (2 * π) * (p.1 : ℝ))
    else (G ((a p.1, p.2.2), p.2.1) : X)
  have hmid : ∀ (z : Circle) (r : I),
      b ((z, r), 1 / (2 * π) * (π / 2)) = (G ((a (π / 2), r), z) : X) := fun z r => by
    rw [show a (π / 2) = 0 by simp [a], hl]
    congr 2
    field_simp
    ring
  have hφhigh : ∀ p : ↥(Icc u₀ u₁) × (Circle × I), π / 2 ≤ (p.1 : ℝ) →
      φ p = (G ((a p.1, p.2.2), p.2.1) : X) := fun p hp => by
    simp only [φ]
    split_ifs with hp'
    · rw [le_antisymm hp' hp]; exact hmid _ _
    · rfl
  have hend : ∀ (z : Circle) (r : I),
      φ (⟨u₁, by constructor <;> simp only [u₀, u₁] <;> linarith⟩, (z, r)) =
        φ (⟨u₀, by constructor <;> simp only [u₀, u₁] <;> linarith⟩, (z, r)) := fun z r => by
    rw [hφhigh _ (by simp only [u₁]; linarith)]
    simp only [φ, u₀, if_pos (show -(π / 2) ≤ π / 2 by linarith)]
    rw [show a u₁ = 1 by
      refine Subtype.ext ?_
      show (projIcc 0 1 zero_le_one ((u₁ - π / 2) / π) : ℝ) = 1
      rw [show (u₁ - π / 2) / π = 1 by simp only [u₁]; field_simp; ring]
      simp, hr]
    congr 2
    field_simp
    ring
  have hφc : Continuous φ := by
    refine Continuous.if_le (b.continuous.comp (by fun_prop))
      (continuous_subtype_val.comp (G.continuous.comp ?_)) (by fun_prop) continuous_const ?_
    · exact ((continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)
    · intro p hp
      rw [hp]
      exact hmid _ _
  -- the parametrisation by the angle
  let q : ↥(Icc u₀ u₁) × (Circle × I) → Torus × I := fun p => ((Circle.exp p.1, p.2.1), p.2.2)
  have hqc : Continuous q := by fun_prop
  have hexp : ∀ u u' : Icc u₀ u₁, Circle.exp u = Circle.exp u' → u = u' ∨
      ((u : ℝ) = u₀ ∧ (u' : ℝ) = u₁) ∨ ((u : ℝ) = u₁ ∧ (u' : ℝ) = u₀) := fun u u' he => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have h1 := u.2; have h2 := u'.2
    simp only [u₀, u₁, mem_Icc] at h1 h2
    have hm1 : |(m : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have : m = -1 ∨ m = 0 ∨ m = 1 := by
      have : |m| ≤ 1 := by exact_mod_cast hm1
      rw [abs_le] at this
      omega
    rcases this with rfl | rfl | rfl <;> norm_num at hm
    · exact Or.inr (Or.inl ⟨by simp only [u₀]; linarith, by simp only [u₁]; linarith⟩)
    · exact Or.inl (Subtype.ext hm)
    · exact Or.inr (Or.inr ⟨by simp only [u₁]; linarith, by simp only [u₀]; linarith⟩)
  have hwd : ∀ p p' : ↥(Icc u₀ u₁) × (Circle × I), q p = q p' → φ p = φ p' := by
    rintro ⟨u, z, r⟩ ⟨u', z', r'⟩ he
    obtain ⟨he1, rfl⟩ := Prod.mk.inj he
    obtain ⟨he2, rfl⟩ := Prod.mk.inj he1
    rcases hexp u u' he2 with rfl | ⟨hu, hu'⟩ | ⟨hu, hu'⟩
    · rfl
    · rw [show u = ⟨u₀, _⟩ from Subtype.ext hu, show u' = ⟨u₁, _⟩ from Subtype.ext hu']
      exact (hend z r).symm
    · rw [show u = ⟨u₁, _⟩ from Subtype.ext hu, show u' = ⟨u₀, _⟩ from Subtype.ext hu']
      exact hend z r
  have hqs : Surjective q := by
    rintro ⟨⟨x, z⟩, r⟩
    obtain ⟨w, hw, hwe⟩ : ∃ w ∈ Icc u₀ u₁, Circle.exp w = x := by
      have h1 := Complex.neg_pi_lt_arg (x : ℂ)
      have h2 := Complex.arg_le_pi (x : ℂ)
      rcases le_or_gt u₀ (Complex.arg x) with hx | hx
      · exact ⟨_, ⟨hx, by simp only [u₁]; linarith⟩, Circle.exp_arg x⟩
      · exact ⟨Complex.arg x + 2 * π, ⟨by simp only [u₀]; linarith,
          by simp only [u₀, u₁] at hx ⊢; linarith⟩, by simp [Circle.exp_add, Circle.exp_arg]⟩
    exact ⟨(⟨w, hw⟩, (z, r)), by simp [q, hwe]⟩
  have hqq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hqs hqc
  choose sec hsec using hqs
  let Φ : Torus × I → X := fun x => φ (sec x)
  have hΦq : ∀ p, Φ (q p) = φ p := fun p => hwd _ _ (hsec _)
  have hΦc : Continuous Φ := hqq.continuous_iff.2 ((funext hΦq : Φ ∘ q = φ) ▸ hφc)
  -- the band meets the cut region only in its two faces
  have hface : ∀ p p' : ↥(Icc u₀ u₁) × (Circle × I), (p.1 : ℝ) ≤ π / 2 →
      π / 2 < (p'.1 : ℝ) → φ p = φ p' → q p = q p' := by
    rintro ⟨u, z, r⟩ ⟨u', z', r'⟩ hu hu' he
    simp only at hu hu'
    have hlo : u₀ ≤ (u : ℝ) := u.2.1
    simp only [u₀] at hlo
    have hhi : (u' : ℝ) ≤ u₁ := u'.2.2
    have hmem : b ((z, r), 1 / (2 * π) * (u : ℝ)) ∈ cutRegion b := by
      simp only [φ, if_pos hu, if_neg hu'.not_ge] at he
      rw [he]
      exact (G _).2
    have hw := (h.band_mem_cutRegion_iff _).1 hmem
    simp only at hw
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)), one_div_mul_eq_div,
      le_div_iff₀ (by positivity)] at hw
    rcases le_abs.1 hw with hw | hw
    · have : (u : ℝ) = π / 2 := by linarith
      rw [hφhigh _ this.ge, hφhigh _ hu'.le] at he
      have he' := congrArg (fun w : (I × I) × Circle => (w.1.1 : ℝ))
        (G.injective (Subtype.ext he))
      have e1 := ha u (by linarith) (by linarith)
      have e2 := ha u' hu'.le hhi
      simp only at he'
      rw [he', e2] at e1
      linarith
    · have hu0 : u = ⟨u₀, ⟨le_rfl, by simp only [u₀, u₁]; linarith⟩⟩ :=
        Subtype.ext (by simp only [u₀]; linarith)
      rw [hu0, ← hend z r] at he
      rw [hφhigh _ (by simp only [u₁]; linarith), hφhigh _ hu'.le] at he
      obtain ⟨he1, he2⟩ := Prod.mk.inj (G.injective (Subtype.ext he))
      obtain ⟨he3, he4⟩ := Prod.mk.inj he1
      have e1 := ha u₁ (by simp only [u₁]; linarith) le_rfl
      have e2 := ha u' hu'.le hhi
      simp only at he2 he3 he4
      rw [he3, e2] at e1
      rw [hu0, he2, he4]
      show ((Circle.exp u₀, z'), r') = ((Circle.exp (u' : ℝ), z'), r')
      rw [e1, show u₀ = u₁ - 2 * π by simp only [u₀, u₁]; ring, Circle.exp_sub_two_pi]
  have hinj : Injective Φ := by
    intro x x' he
    rw [← hsec x, ← hsec x'] at he ⊢
    rw [hΦq, hΦq] at he
    generalize sec x = p at he ⊢
    generalize sec x' = p' at he ⊢
    rcases le_or_gt (p.1 : ℝ) (π / 2) with hp | hp <;>
      rcases le_or_gt (p'.1 : ℝ) (π / 2) with hp' | hp'
    · simp only [φ, if_pos hp, if_pos hp'] at he
      obtain ⟨he1, he2⟩ := Prod.mk.inj (h.isOpenEmbedding.injective he)
      have hu : (p.1 : ℝ) = p'.1 := mul_left_cancel₀ (by positivity) he2
      simp only [q, hu, he1]
    · exact hface p p' hp hp' he
    · exact (hface p' p hp' hp he.symm).symm
    · rw [hφhigh _ hp.le, hφhigh _ hp'.le] at he
      obtain ⟨he1, he2⟩ := Prod.mk.inj (G.injective (Subtype.ext he))
      obtain ⟨he3, he4⟩ := Prod.mk.inj he1
      have e1 := ha p.1 hp.le p.1.2.2
      rw [he3, ha p'.1 hp'.le p'.1.2.2] at e1
      simp only [q, e1, he2, he4]
  have hsurj : Surjective Φ := by
    intro y
    by_cases hy : y ∈ cutRegion b
    · obtain ⟨⟨⟨a', r⟩, z⟩, hG⟩ := G.surjective ⟨y, hy⟩
      have h01 := a'.2
      let p : ↥(Icc u₀ u₁) × (Circle × I) := (⟨π / 2 + π * (a' : ℝ), by
        constructor <;> simp only [u₀, u₁] <;> nlinarith [h01.1, h01.2]⟩, (z, r))
      have hp : π / 2 ≤ (p.1 : ℝ) := by show π / 2 ≤ π / 2 + π * (a' : ℝ); nlinarith [h01.1]
      refine ⟨q p, ?_⟩
      rw [hΦq, hφhigh _ hp]
      have hap : a p.1 = a' := Subtype.ext (mul_left_cancel₀ hπ.ne'
        (add_left_cancel (ha _ hp p.1.2.2)))
      rw [hap]
      exact congrArg Subtype.val hG
    · obtain ⟨⟨⟨z, r⟩, t⟩, ht, rfl⟩ := not_not.1 hy
      obtain ⟨ht1, ht2⟩ := abs_lt.1 (show |t| < 1 / 4 from ht)
      let p : ↥(Icc u₀ u₁) × (Circle × I) := (⟨2 * π * t, by
        constructor <;> simp only [u₀, u₁] <;> nlinarith⟩, (z, r))
      refine ⟨q p, ?_⟩
      rw [hΦq]
      simp only [φ, p, if_pos (show 2 * π * t ≤ π / 2 by nlinarith)]
      congr 2
      field_simp
  refine ⟨hΦc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩), fun x => ?_,
    fun x => ?_⟩
  · show Φ (x, 0) = o x
    obtain ⟨⟨u, z, r⟩, hp⟩ := hqq.surjective (x, 0)
    rw [← hp, hΦq]
    obtain ⟨hp1, rfl⟩ := Prod.mk.inj hp
    rw [← hp1]
    rcases le_or_gt (u : ℝ) (π / 2) with hu | hu
    · simp only [φ, if_pos hu]
      have hlo : u₀ ≤ (u : ℝ) := u.2.1
      simp only [u₀] at hlo
      exact h.outer_eq z u (abs_le.2 ⟨hlo, hu⟩)
    · rw [hφhigh _ hu.le, h0, ha u hu.le u.2.2]
  · show Φ (x, 1) ∈ range i
    obtain ⟨⟨u, z, r⟩, hp⟩ := hqq.surjective (x, 1)
    rw [← hp, hΦq]
    obtain ⟨-, rfl⟩ := Prod.mk.inj hp
    simp only [φ]
    split_ifs
    · exact (h.inner_iff _ _ _).2 rfl
    · exact h1 _ _

end IsTorusBand

end CompanionTorus

end Canon

end
