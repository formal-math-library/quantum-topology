/-
The Euler characteristic of a set invariant under a torus of rank one.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexRational
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ChiProduct
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Regular
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fixed points of a torus of rank one

Let the non-zero complex numbers act on complex coordinates by weights.  A constructible
invariant set has the compactly supported Euler characteristic of its fixed part.  The proof
needs no localisation theorem: on the points with a given support of moved coordinates a
monomial has weight exactly the greatest common divisor of their weights, and it splits this
part as a product with the punctured plane, by maps rational in both directions.

## Main results

* `SkeinStructure.Constructible.chi_eq_chi_fixed`.
-/

open Set MvPolynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {ι : Type}

/-- Finitely many integers have a greatest common divisor which is a combination of them. -/
theorem exists_combination_eq_dvd (s : Finset ι) (w : ι → ℤ) :
    ∃ (a : ι → ℤ) (d : ℤ), ∑ i ∈ s, a i * w i = d ∧ ∀ i ∈ s, d ∣ w i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert j t hj ih =>
    obtain ⟨a, d, ha, hd⟩ := ih
    refine ⟨fun i => if i = j then Int.gcdB d (w j) else Int.gcdA d (w j) * a i,
      (Int.gcd d (w j) : ℤ), ?_, fun i hi => ?_⟩
    · rw [Finset.sum_insert hj]
      simp only [if_pos]
      rw [Int.gcd_eq_gcd_ab, ← ha, Finset.sum_mul,
        add_comm (∑ _ ∈ t, _) _, mul_comm (w j)]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        rw [if_neg (ne_of_mem_of_not_mem hi hj)]
        ring
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Int.gcd_dvd_right _ _
      · exact (Int.gcd_dvd_left _ _).trans (hd i hi)

/-- A product of powers of one number is the power of the sum. -/
theorem prod_zpow_eq_zpow_sum {t : ℂ} (ht : t ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, t ^ f i = t ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k r hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, zpow_add₀ ht, ih]

/-- A non-zero complex number has roots of every non-zero integral order. -/
theorem exists_zpow_eq {c : ℂ} (hc : c ≠ 0) {d : ℤ} (hd : d ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ t ^ d = c := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c (n := n) (by omega)
    exact ⟨t, fun h => hc (by rw [← ht, h, zero_pow (by omega)]), by simpa using ht⟩
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := n) (by omega)
    exact ⟨t, fun h => inv_ne_zero hc (by rw [← ht, h, zero_pow (by omega)]), by simp [ht]⟩

/-- The point `z` moved by `t` with the weights `w`. -/
def torusAct (w : ι → ℤ) (t : ℂ) (z : ι × Bool → ℝ) : ι × Bool → ℝ :=
  realCoord fun i => t ^ w i * complexCoord z i

/-- The punctured plane in real coordinates. -/
def puncturedPlane : Set (Unit × Bool → ℝ) :=
  {x | complexCoord x () ≠ 0}

/-- A complex coordinate vanishing is an algebraic condition. -/
theorem isAlgebraic_complexCoord_eq_zero {κ : Type} (i : κ) :
    IsAlgebraic {x : κ × Bool → ℝ | complexCoord x i = 0} :=
  ⟨X (i, false) ^ 2 + X (i, true) ^ 2, Set.ext fun x => by
    simp [complexCoord, Complex.ext_iff, add_eq_zero_iff_of_nonneg, sq_nonneg]⟩

/-- The punctured plane is constructible. -/
theorem isConstructible_puncturedPlane : IsConstructible puncturedPlane :=
  (isAlgebraic_complexCoord_eq_zero ()).isConstructible.compl

/-- The punctured plane has Euler characteristic zero. -/
theorem chi_puncturedPlane : chi puncturedPlane = 0 := by
  set O : Set (Unit × Bool → ℝ) := {x | complexCoord x () = 0} with hO
  have h0 : O = {0} := by
    ext x
    refine ⟨fun h => ?_, fun h => by subst h; simp [hO, complexCoord, Complex.ext_iff]⟩
    rw [mem_singleton_iff]
    funext ⟨u, b⟩
    cases u
    have h' := Complex.ext_iff.1 h
    cases b <;> [exact h'.1; exact h'.2]
  have hOc : IsConstructible O := (isAlgebraic_complexCoord_eq_zero ()).isConstructible
  have hpt : chi O = chi (univ : Set (Empty → ℝ)) := by
    refine chi_eq_of_bijOn hOc isConstructible_univ (fun _ e => e.elim) (fun _ _ => 0)
      (isRegularOn_of_polynomial (fun e => e.elim) fun _ _ e => e.elim)
      (isRegularOn_of_polynomial (fun _ => 0) fun _ _ _ => by simp)
      ⟨fun x hx => ?_, fun x _ => funext fun e => e.elim⟩ (fun _ _ => mem_univ _) fun _ _ => ?_
    · rw [h0] at hx
      exact (mem_singleton_iff.1 hx).symm
    · rw [h0]
      rfl
  have h := chi_union_add_inter isConstructible_puncturedPlane hOc
  rw [show puncturedPlane ∪ O = univ from compl_union_self O,
    show puncturedPlane ∩ O = ∅ from compl_inter_self O, hpt, chi_univ, chi_univ] at h
  simpa [chi_empty] using h

variable [Fintype ι]

open scoped Classical in
/-- The moved coordinates that are not zero. -/
def movedSupport (w : ι → ℤ) (z : ι × Bool → ℝ) : Finset ι :=
  Finset.univ.filter fun i => w i ≠ 0 ∧ complexCoord z i ≠ 0

/-- The points with one moved support form a constructible set. -/
theorem isConstructible_setOf_movedSupport_eq (w : ι → ℤ) (s : Finset ι) :
    IsConstructible {z : ι × Bool → ℝ | movedSupport w z = s} := by
  classical
  have h : {z : ι × Bool → ℝ | movedSupport w z = s} =
      (⋃ i ∈ (Finset.univ : Finset ι), {z | ¬(i ∈ movedSupport w z ↔ i ∈ s)})ᶜ := by
    ext z
    simp [Finset.ext_iff]
  rw [h]
  refine (IsConstructible.iUnion_finset _ fun i _ => ?_).compl
  have hz := (isAlgebraic_complexCoord_eq_zero (κ := ι) i).isConstructible
  by_cases hw : w i = 0 <;> by_cases hi : i ∈ s <;> simp [movedSupport, hw, hi]
  exacts [isConstructible_univ, isConstructible_empty, hz, hz.compl]

variable {w : ι → ℤ} {X : Set (ι × Bool → ℝ)}

/-- A piece of given non-empty support has Euler characteristic zero. -/
theorem chi_movedSupport_eq_zero (hX : IsConstructible X)
    (hinv : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, torusAct w t z ∈ X) {s : Finset ι} (hs : s.Nonempty) :
    chi (X ∩ {z | movedSupport w z = s}) = 0 := by
  classical
  set S := X ∩ {z : ι × Bool → ℝ | movedSupport w z = s} with hSdef
  have hSc : IsConstructible S := hX.inter (isConstructible_setOf_movedSupport_eq w s)
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · rw [hS, chi_empty]
  have hmem : ∀ i ∈ s, w i ≠ 0 := fun i hi => by
    have h : i ∈ movedSupport w z₀ := by rw [show movedSupport w z₀ = s from hz₀.2]; exact hi
    exact (Finset.mem_filter.1 h).2.1
  have hne : ∀ z ∈ S, ∀ i ∈ s, complexCoord z i ≠ 0 := fun z hz i hi => by
    have h : i ∈ movedSupport w z := by rw [show movedSupport w z = s from hz.2]; exact hi
    exact (Finset.mem_filter.1 h).2.2
  have hzero : ∀ z ∈ S, ∀ i, i ∉ s → w i ≠ 0 → complexCoord z i = 0 := fun z hz i hi hw => by
    by_contra h
    exact hi ((show movedSupport w z = s from hz.2) ▸
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hw, h⟩)
  obtain ⟨a, d, had, hdvd⟩ := exists_combination_eq_dvd s w
  obtain ⟨j, hj⟩ := hs
  have hd : d ≠ 0 := fun h => hmem j hj (zero_dvd_iff.1 (h ▸ hdvd j hj))
  let u : (ι × Bool → ℝ) → ℂ := fun z => ∏ i ∈ s, complexCoord z i ^ a i
  let scale : ℂ → (ι × Bool → ℝ) → ι × Bool → ℝ := fun c z => realCoord fun i =>
    if i ∈ s then c ^ (w i / d) * complexCoord z i else complexCoord z i
  -- the rational rescalings are the action of roots
  have hscale : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ S, scale c z ∈ S ∧ u (scale c z) = c * u z := by
    intro c hc z hz
    obtain ⟨t, ht, htd⟩ := exists_zpow_eq hc hd
    have hpow : ∀ i ∈ s, c ^ (w i / d) = t ^ w i := fun i hi => by
      rw [← htd, ← zpow_mul, Int.mul_ediv_cancel' (hdvd i hi)]
    have he : scale c z = torusAct w t z := by
      refine congrArg realCoord (funext fun i => ?_)
      by_cases hi : i ∈ s
      · rw [if_pos hi, hpow i hi]
      · rw [if_neg hi]
        by_cases hw : w i = 0
        · simp [hw]
        · simp [hzero z hz i hi hw]
    refine ⟨⟨he ▸ hinv t ht z hz.1, ?_⟩, ?_⟩
    · show movedSupport w (scale c z) = s
      rw [he, ← show movedSupport w z = s from hz.2]
      ext i
      simp [movedSupport, torusAct, zpow_ne_zero _ ht]
    · simp only [u, he, torusAct, complexCoord_realCoord, mul_zpow, Finset.prod_mul_distrib]
      congr 1
      rw [← htd, ← had]
      have : ∀ i ∈ s, (t ^ w i) ^ a i = t ^ (a i * w i) := fun i _ => by rw [← zpow_mul, mul_comm]
      rw [Finset.prod_congr rfl this, prod_zpow_eq_zpow_sum ht]
  have hu : IsRationalOn u S := IsRationalOn.prod s fun i hi =>
    (IsRationalOn.coord S (i, false) (i, true)).zpow (fun z hz => hne z hz i hi) (a i)
  have hu0 : ∀ z ∈ S, u z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.2 fun i hi => zpow_ne_zero _ (hne z hz i hi)
  obtain ⟨B, hB, hSB⟩ := ((hu.sub (IsRationalOn.const 1 S))).exists_isAlgebraic_zeros
  set Y := S ∩ {z | u z = 1} with hYdef
  have hY : IsConstructible Y := by
    rw [show Y = S ∩ B by rw [← hSB]; ext z; simp [Y, sub_eq_zero]]
    exact hSc.inter hB.isConstructible
  let F : (ι × Bool → ℝ) → (Unit × Bool) ⊕ (ι × Bool) → ℝ := fun z =>
    Sum.elim (realCoord fun _ => u z) (scale (u z)⁻¹ z)
  let G : ((Unit × Bool) ⊕ (ι × Bool) → ℝ) → ι × Bool → ℝ := fun p =>
    scale (complexCoord (p ∘ Sum.inl) ()) (p ∘ Sum.inr)
  have hreg : ∀ {σ : Type} [Fintype σ] {Z : Set (σ → ℝ)} {κ : Type} [Fintype κ]
      {f : (σ → ℝ) → κ → ℂ}, (∀ i, IsRationalOn (fun x => f x i) Z) →
      IsRegularOn (fun x => realCoord (f x)) Z := by
    intro σ _ Z κ _ f hf
    obtain ⟨P, Q, hQ, hP⟩ := exists_denominator hf
    exact isRegularOn_of_rational P Q hQ hP
  have hscaleRat : ∀ {σ : Type} {Z : Set (σ → ℝ)} {c : (σ → ℝ) → ℂ}
      {g : (σ → ℝ) → ι × Bool → ℝ}, IsRationalOn c Z → (∀ x ∈ Z, c x ≠ 0) →
      (∀ i, IsRationalOn (fun x => complexCoord (g x) i) Z) →
      ∀ i, IsRationalOn (fun x => complexCoord (scale (c x) (g x)) i) Z := by
    intro σ Z c g hc hc0 hg i
    by_cases hi : i ∈ s
    · simpa [scale, hi] using (hc.zpow hc0 (w i / d)).mul (hg i)
    · simpa [scale, hi] using hg i
  have hFm : MapsTo F S (coordProd puncturedPlane Y) := fun z hz => by
    obtain ⟨h1, h2⟩ := hscale _ (inv_ne_zero (hu0 z hz)) z hz
    exact ⟨by simpa [F, puncturedPlane] using hu0 z hz,
      by simpa [F, Y] using ⟨h1, h2.trans (inv_mul_cancel₀ (hu0 z hz))⟩⟩
  have hGm : MapsTo G (coordProd puncturedPlane Y) S := fun p hp => (hscale _ hp.1 _ hp.2.1).1
  have hF : IsRegularOn F S := by
    have he : F = fun z p => realCoord (fun k : Unit ⊕ ι =>
        Sum.elim (fun _ => u z) (complexCoord (scale (u z)⁻¹ z)) k)
        (p.elim (fun q => (Sum.inl q.1, q.2)) fun q => (Sum.inr q.1, q.2)) := by
      funext z p
      rcases p with ⟨q, b⟩ | ⟨q, b⟩ <;> cases b <;> simp [F, realCoord, scale, complexCoord]
    have hf : ∀ k : Unit ⊕ ι, IsRationalOn
        (fun z => Sum.elim (fun _ => u z) (complexCoord (scale (u z)⁻¹ z)) k) S := by
      rintro (_ | i)
      · exact hu
      · exact hscaleRat (hu.inv hu0) (fun z hz => inv_ne_zero (hu0 z hz))
          (fun i => IsRationalOn.coord S (i, false) (i, true)) i
    obtain ⟨P, Q, hQ, hP⟩ := exists_denominator hf
    rw [he]
    exact isRegularOn_of_rational _ Q hQ fun z hz p => hP z hz _
  have hG : IsRegularOn G (coordProd puncturedPlane Y) := by
    have h := hreg (f := fun p => complexCoord (G p))
      (hscaleRat (Z := coordProd puncturedPlane Y)
        (IsRationalOn.coord _ (Sum.inl ((), false)) (Sum.inl ((), true)))
        (fun p hp => hp.1)
        fun i => IsRationalOn.coord _ (Sum.inr (i, false)) (Sum.inr (i, true)))
    simpa using h
  have hinvG : InvOn G F S (coordProd puncturedPlane Y) := by
    refine ⟨fun z hz => ?_, fun p hp => ?_⟩
    · have h0 := hu0 z hz
      refine (congrArg realCoord (funext fun i => ?_)).trans (realCoord_complexCoord z)
      by_cases hi : i ∈ s
      · simp [F, scale, hi, zpow_ne_zero _ h0]
      · simp [F, scale, hi]
    · obtain ⟨-, h2⟩ := hscale _ hp.1 _ hp.2.1
      have hu' : u (G p) = complexCoord (p ∘ Sum.inl) () := by
        rw [show G p = scale _ _ from rfl, h2, show u (p ∘ Sum.inr) = 1 from hp.2.2, mul_one]
      funext k
      rcases k with ⟨q, b⟩ | ⟨q, b⟩
      · cases b <;> simp [F, hu', realCoord, complexCoord]
      · have h0 : complexCoord (p ∘ Sum.inl) () ≠ 0 := hp.1
        have hz : scale (u (G p))⁻¹ (G p) = p ∘ Sum.inr := by
          rw [hu']
          refine (congrArg realCoord (funext fun i => ?_)).trans (realCoord_complexCoord _)
          by_cases hi : i ∈ s
          · simp [G, scale, hi, zpow_ne_zero _ h0]
          · simp [G, scale, hi]
        exact congrFun hz (q, b)
  rw [chi_eq_of_bijOn hSc (isConstructible_puncturedPlane.coordProd hY) F G hF hG hinvG hFm hGm,
    chi_coordProd isConstructible_puncturedPlane hY, chi_puncturedPlane, zero_mul]

/-- **Fixed points of a torus of rank one.**  A constructible set invariant under the weights
`w` has the Euler characteristic of its fixed part. -/
theorem chi_eq_chi_fixed (hX : IsConstructible X)
    (hinv : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, torusAct w t z ∈ X) :
    chi X = chi (X ∩ {z | ∀ i, w i ≠ 0 → complexCoord z i = 0}) := by
  classical
  have hU : X = ⋃ s ∈ (Finset.univ : Finset (Finset ι)), X ∩ {z | movedSupport w z = s} := by
    ext z
    simp
  conv_lhs => rw [hU]
  rw [chi_iUnion_finset _ (fun s _ => hX.inter (isConstructible_setOf_movedSupport_eq w s))
      fun s _ r _ hsr => Set.disjoint_left.2 fun z h h' => hsr (h.2.symm.trans h'.2),
    Finset.sum_eq_single (∅ : Finset ι)
      (fun s _ h => chi_movedSupport_eq_zero hX hinv (Finset.nonempty_iff_ne_empty.2 h))
      fun h => absurd (Finset.mem_univ _) h]
  congr 1
  ext z
  simp [movedSupport, Finset.filter_eq_empty_iff]

end SkeinStructure.Constructible

end
