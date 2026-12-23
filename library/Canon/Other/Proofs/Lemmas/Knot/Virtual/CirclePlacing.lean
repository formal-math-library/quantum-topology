import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussOrder
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Gauss

/-!
# Placing the points of subdivided circles

The points that a permutation arranges on subdivided circles are placed on circles `ℝ/ℤ` in their
cyclic orders. A placing of some of the points that follows their first return extends to all of
them, and a placing of all the points restricts to one that follows the first return.

## Main definitions

* `Canon.FollowsCircles`: the places follow the permutation.

## Main results

* `Canon.IsFirstReturn.exists_followsCircles`;
* `Canon.FollowsCircles.followsParameters`;
* `Canon.FollowsCircles.exists_moved_pairs`: two pairs of neighbours gathered.
-/

noncomputable section

open Function

namespace Canon

variable {n : ℕ} {P X : Type} {τ : Equiv.Perm P}

/-- The points sit at different places on `n` circles, every circle holds one, and each is
followed by the first one forwards from it. -/
structure FollowsCircles (τ : Equiv.Perm P) (v : P → Fin n × ℝ) : Prop where
  eq_of_sameParam : ∀ p q, SameParam (v p) (v q) → p = q
  component_next : ∀ p, (v (τ p)).1 = (v p).1
  next_le : ∀ p q, (v q).1 = (v p).1 →
    circleGap (v p).2 (v (τ p)).2 ≤ circleGap (v p).2 (v q).2
  exists_mem : ∀ i, ∃ p, (v p).1 = i

namespace FollowsCircles

variable {v : P → Fin n × ℝ} (h : FollowsCircles τ v)

include h

lemma component_iterate (p : P) (k : ℕ) : (v (τ^[k] p)).1 = (v p).1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', h.component_next, ih]

/-- Every point on the circle of `p` is reached from `p`, past nearer ones alone. -/
lemma exists_iterate [Finite P] {p q : P} (hq : (v q).1 = (v p).1) :
    ∃ k, 0 < k ∧ τ^[k] p = q ∧ ∀ j, 0 < j → j < k →
      circleGap (v p).2 (v (τ^[j] p)).2 < circleGap (v p).2 (v q).2 := by
  classical
  have := Fintype.ofFinite P
  let B : P → Finset P := fun w => Finset.univ.filter fun u => (v u).1 = (v w).1 ∧
    circleGap (v w).2 (v u).2 < circleGap (v w).2 (v q).2
  suffices key : ∀ (m : ℕ) (w : P), (B w).card ≤ m → (v q).1 = (v w).1 →
      ∃ k, 0 < k ∧ τ^[k] w = q ∧ ∀ j, 0 < j → j < k →
        circleGap (v w).2 (v (τ^[j] w)).2 < circleGap (v w).2 (v q).2 from key _ p le_rfl hq
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm hw
    by_cases hu : τ w = q
    · exact ⟨1, one_pos, hu, fun j hj hj' => absurd hj (by omega)⟩
    set u := τ w
    have hlt : circleGap (v w).2 (v u).2 < circleGap (v w).2 (v q).2 :=
      (h.next_le w q hw).lt_of_ne fun he => hu (h.eq_of_sameParam _ _
        ⟨(h.component_next w).trans hw.symm, exists_eq_add_of_circleGap_eq he.symm⟩)
    have hadd : ∀ {r}, circleGap (v u).2 (v r).2 < circleGap (v u).2 (v q).2 →
        circleGap (v w).2 (v r).2 < circleGap (v w).2 (v q).2 := fun {r} hr => by
      rw [circleGap_sub hlt] at hr
      rw [circleGap_add (b := (v u).2)]
      · linarith
      · linarith [circleGap_le_one (v w).2 (v q).2]
    have hmem : u ∈ B w := Finset.mem_filter.2 ⟨Finset.mem_univ _, h.component_next w, hlt⟩
    have hsub : B u ⊆ (B w).erase u := fun r hr => by
      obtain ⟨hr₁, hr₂⟩ := (Finset.mem_filter.1 hr).2
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hr₁.trans (h.component_next w), hadd hr₂⟩⟩
      rintro rfl
      rw [circleGap_self] at hr₂
      exact (circleGap_le_one _ _).not_gt hr₂
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem] at hcard
    have := Finset.card_pos.2 ⟨u, hmem⟩
    obtain ⟨k, -, hkq, hkb⟩ := ih (m - 1) (by omega) u (by omega)
      (hw.trans (h.component_next w).symm)
    refine ⟨k + 1, by omega, hkq, fun j hj hjk => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [iterate_succ_apply]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hlt
    · exact hadd (hkb i hi (by omega))

/-- There are as many circles as orbits. -/
lemma numCircleOrbits_eq [Finite P] : numCircleOrbits τ = n := by
  let c : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n :=
    Quotient.lift (fun p => (v p).1) fun p q hpq => by
      obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hpq
      rw [Equiv.Perm.coe_pow, h.component_iterate]
  have hc : Bijective c := by
    refine ⟨fun a b hab => ?_, fun i => ?_⟩
    · induction a using Quotient.ind with
      | _ p => induction b using Quotient.ind with
        | _ q =>
          obtain ⟨k, -, hk, -⟩ := h.exists_iterate (p := p) (q := q) (Eq.symm hab)
          exact Quotient.sound ⟨k, by rwa [zpow_natCast, Equiv.Perm.coe_pow]⟩
    · obtain ⟨p, hp⟩ := h.exists_mem i
      exact ⟨Quotient.mk _ p, hp⟩
  rw [numCircleOrbits, Nat.card_congr (Equiv.ofBijective c hc), Nat.card_fin]

/-- The places of some of the points follow their first return. -/
theorem followsParameters [Finite P] {G : GaussDiagram} {f : Fin G.numArrows × Bool → P}
    (hf : IsFirstReturn τ f G.next) (hG : G.numCircles = numCircleOrbits τ) :
    G.FollowsParameters (v ∘ f) := by
  have hcomp : ∀ x, (v (f (G.next x))).1 = (v (f x)).1 := fun x => by
    obtain ⟨k, -, hk, -⟩ := hf.exists_iterate x
    rw [← hk, h.component_iterate]
  have hnext : ∀ x z, (v (f z)).1 = (v (f x)).1 →
      circleGap (v (f x)).2 (v (f (G.next x))).2 ≤ circleGap (v (f x)).2 (v (f z)).2 := by
    intro x z hz
    obtain ⟨k, hk, hkz, hnear⟩ := h.exists_iterate hz
    obtain ⟨l, hl, hlg, hfree⟩ := hf.exists_iterate x
    rcases lt_trichotomy l k with hlk | rfl | hlk
    · exact (hlg ▸ hnear l hl hlk).le
    · rw [← hlg, hkz]
    · exact absurd ⟨z, hkz.symm⟩ (hfree k hk hlk)
  refine ⟨fun x y e => hf.injective (h.eq_of_sameParam _ _ e), hcomp, hnext, ?_⟩
  set G₀ : GaussDiagram := { G with
    numEmptyCircles := Nat.card {i : Fin n // ∀ x, ((v ∘ f) x).1 ≠ i} }
  have h₀ : G₀.numCircles = G.numCircles := by
    rw [GaussDiagram.FollowsParameters.numCircles_eq (G := G₀) (v := v ∘ f)
      ⟨fun x y e => hf.injective (h.eq_of_sameParam _ _ e), hcomp, hnext, rfl⟩, hG,
      h.numCircleOrbits_eq]
  simp only [GaussDiagram.numCircles, G₀, comp_apply] at h₀ ⊢
  omega

/-- Moved places follow as well when the gap after each point stays positive. -/
theorem add [Finite P] {d : P → ℝ}
    (hd : ∀ p, 0 < circleGap (v p).2 (v (τ p)).2 + d (τ p) - d p) :
    FollowsCircles τ fun p => ((v p).1, (v p).2 + d p) := by
  have hlow : ∀ p q, (v q).1 = (v p).1 → circleGap (v p).2 (v (τ p)).2 + d (τ p) - d p ≤
      circleGap (v p).2 (v q).2 + d q - d p := fun p q hq => by
    obtain ⟨k, hk, rfl, hnear⟩ := h.exists_iterate hq
    suffices key : ∀ i, 0 < i → i ≤ k → circleGap (v p).2 (v (τ p)).2 + d (τ p) - d p ≤
        circleGap (v p).2 (v (τ^[i] p)).2 + d (τ^[i] p) - d p from key k hk le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih =>
      intro hik
      have hlt := hnear i hi hik
      have hne : ¬ ∃ l : ℤ, (v p).2 = (v (τ^[i] p)).2 + l := fun he => by
        rw [circleGap_eq_one he] at hlt
        exact (circleGap_le_one _ _).not_gt hlt
      have hs := h.next_le (τ^[i] p) p (h.component_iterate p i).symm
      rw [circleGap_swap hne] at hs
      rw [iterate_succ_apply', circleGap_add (a := (v p).2) (b := (v (τ^[i] p)).2)
        (c := (v (τ (τ^[i] p))).2) (by linarith)]
      linarith [ih (Nat.le_of_succ_le hik), hd (τ^[i] p)]
  have hup : ∀ p q, (v q).1 = (v p).1 → p ≠ q → circleGap (v p).2 (v q).2 + d q - d p < 1 :=
    fun p q hq hpq => by
      have hne : ¬ ∃ l : ℤ, (v p).2 = (v q).2 + l := fun he =>
        hpq (h.eq_of_sameParam _ _ ⟨hq, he⟩).symm
      have := hlow q p hq.symm
      rw [circleGap_swap hne] at this
      linarith [hd q]
  have hgap : ∀ p q, (v q).1 = (v p).1 → circleGap ((v p).2 + d p) ((v q).2 + d q) =
      circleGap (v p).2 (v q).2 + d q - d p := fun p q hq => by
    rcases eq_or_ne p q with rfl | hpq
    · simp
    obtain ⟨l, hl⟩ := exists_add_circleGap (v p).2 (v q).2
    exact circleGap_eq ((hd p).trans_le (hlow p q hq)) (hup p q hq hpq).le ⟨l, by linarith⟩
  refine ⟨fun p q ⟨hc, l, hl⟩ => by_contra fun hpq => ?_, h.component_next, fun p q hq => ?_,
    h.exists_mem⟩
  · have h₁ := hgap q p hc
    rw [circleGap_eq_one ⟨l, hl⟩] at h₁
    exact (hup q p hc (Ne.symm hpq)).ne h₁.symm
  · show circleGap ((v p).2 + d p) ((v (τ p)).2 + d (τ p)) ≤ _
    rw [hgap p _ (h.component_next p), hgap p q hq]
    exact hlow p q hq

/-- Two pairs of neighbours may be gathered near the second point of each, in either pair the
first one before the second. -/
theorem exists_moved_pairs [Finite P] {p₁ p₂ : P}
    (hne : [p₁, τ p₁, p₂, τ p₂].Nodup) :
    ∃ ε > 0, ∀ a₁ b₁ a₂ b₂ : ℝ, |a₁ - (v (τ p₁)).2| < ε → |b₁ - (v (τ p₁)).2| < ε → a₁ < b₁ →
      |a₂ - (v (τ p₂)).2| < ε → |b₂ - (v (τ p₂)).2| < ε → a₂ < b₂ →
      ∃ v' : P → Fin n × ℝ, FollowsCircles τ v' ∧
        SameParam (v' p₁) ((v (τ p₁)).1, a₁) ∧ SameParam (v' (τ p₁)) ((v (τ p₁)).1, b₁) ∧
        SameParam (v' p₂) ((v (τ p₂)).1, a₂) ∧ SameParam (v' (τ p₂)) ((v (τ p₂)).1, b₂) ∧
        ∀ q, q ∉ [p₁, τ p₁, p₂, τ p₂] → v' q = v q := by
  classical
  have := Fintype.ofFinite P
  have : Nonempty P := ⟨p₁⟩
  set g : P → ℝ := fun p => circleGap (v p).2 (v (τ p)).2 with hg
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min g
  refine ⟨g q₀ / 2, half_pos (circleGap_pos _ _), fun a₁ b₁ a₂ b₂ ha₁ hb₁ h₁ ha₂ hb₂ h₂ => ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨n₁, n₂, n₃⟩, ⟨n₄, n₅⟩, n₆⟩ := hne
  rw [abs_lt] at ha₁ hb₁ ha₂ hb₂
  set d : P → ℝ := fun q =>
    if q = p₁ then g p₁ + (a₁ - (v (τ p₁)).2) else if q = τ p₁ then b₁ - (v (τ p₁)).2
    else if q = p₂ then g p₂ + (a₂ - (v (τ p₂)).2) else if q = τ p₂ then b₂ - (v (τ p₂)).2
    else 0 with hd
  have hd₁ : d p₁ = g p₁ + (a₁ - (v (τ p₁)).2) := by simp [hd]
  have hd₂ : d (τ p₁) = b₁ - (v (τ p₁)).2 := by simp [hd, Ne.symm n₁]
  have hd₃ : d p₂ = g p₂ + (a₂ - (v (τ p₂)).2) := by simp [hd, Ne.symm n₂, Ne.symm n₄]
  have hd₄ : d (τ p₂) = b₂ - (v (τ p₂)).2 := by
    simp [hd, Ne.symm n₃, Ne.symm n₅, Ne.symm n₆]
  have hlo : ∀ q, -(g q₀ / 2) < d q := fun q => by
    simp only [hd]
    split_ifs <;> linarith [hq₀ p₁, hq₀ p₂, circleGap_pos (v q₀).2 (v (τ q₀)).2]
  have hhi : ∀ q, q ≠ p₁ → q ≠ p₂ → d q < g q₀ / 2 := fun q e₁ e₂ => by
    simp only [hd, e₁, e₂, if_false]
    split_ifs <;> linarith [circleGap_pos (v q₀).2 (v (τ q₀)).2]
  refine ⟨_, h.add (d := d) fun q => ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  · show 0 < g q + d (τ q) - d q
    by_cases e₁ : q = p₁
    · rw [e₁, hd₁, hd₂]; linarith
    by_cases e₂ : q = p₂
    · rw [e₂, hd₃, hd₄]; linarith
    linarith [hlo (τ q), hhi q e₁ e₂, hq₀ q]
  · obtain ⟨l, hl⟩ := exists_add_circleGap (v p₁).2 (v (τ p₁)).2
    refine ⟨(h.component_next p₁).symm, -l, ?_⟩
    show a₁ = (v p₁).2 + d p₁ + _
    rw [hd₁, hg]
    push_cast
    linarith
  · exact ⟨rfl, 0, by show b₁ = (v (τ p₁)).2 + d (τ p₁) + _; rw [hd₂]; simp⟩
  · obtain ⟨l, hl⟩ := exists_add_circleGap (v p₂).2 (v (τ p₂)).2
    refine ⟨(h.component_next p₂).symm, -l, ?_⟩
    show a₂ = (v p₂).2 + d p₂ + _
    rw [hd₃, hg]
    push_cast
    linarith
  · exact ⟨rfl, 0, by show b₂ = (v (τ p₂)).2 + d (τ p₂) + _; rw [hd₄]; simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true, and_true] at hq
    simp [hd, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]

end FollowsCircles

namespace IsFirstReturn

variable {f : X → P} {g : Equiv.Perm X}

/-- A point lies a number of steps less than the return time after one placed point alone. -/
lemma eq_of_iterate_eq (h : IsFirstReturn τ f g) {x x' : X} {j j' k' : ℕ}
    (hk' : τ^[k'] (f x') = f (g x') ∧ ∀ i, 0 < i → i < k' → τ^[i] (f x') ∉ Set.range f)
    (hle : j ≤ j') (hj' : j' < k') (he : τ^[j] (f x) = τ^[j'] (f x')) : x = x' ∧ j = j' := by
  have h₁ : τ^[j' - j] (f x') = f x := by
    refine (τ.injective.iterate j) ?_
    rw [← iterate_add_apply, Nat.add_sub_cancel' hle]
    exact he.symm
  rcases Nat.eq_zero_or_pos (j' - j) with h0 | h0
  · rw [h0] at h₁
    exact ⟨(h.injective h₁).symm, by omega⟩
  · exact absurd ⟨x, h₁.symm⟩ (hk'.2 _ h0 (by omega))

/-- Every point of a circle with a placed point is some steps less than the return time after
one of them. -/
lemma exists_iterate_lt [Finite P] {k : X → ℕ}
    (hk : ∀ x, 0 < k x ∧ τ^[k x] (f x) = f (g x)) {p : P} {x₀ : X} (hp : τ.SameCycle (f x₀) p) :
    ∃ x j, j < k x ∧ τ^[j] (f x) = p := by
  classical
  have hex : ∃ j, ∃ x, τ^[j] (f x) = p := by
    obtain ⟨m, hm⟩ := hp.exists_nat_pow_eq
    exact ⟨m, x₀, by rwa [← Equiv.Perm.coe_pow]⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  refine ⟨x, Nat.find hex, not_le.1 fun hle => ?_, hx⟩
  refine Nat.find_min hex (m := Nat.find hex - k x) (by have := (hk x).1; omega) ⟨g x, ?_⟩
  rw [← (hk x).2, ← iterate_add_apply, Nat.sub_add_cancel hle, hx]

/-- Places of some points, one at least on every subdivided circle, that follow their first
return extend to places of all the points. -/
theorem exists_followsCircles [Finite P] (h : IsFirstReturn τ f g) {w : X → Fin n × ℝ}
    (hsep : ∀ x y, SameParam (w x) (w y) → x = y) (hcomp : ∀ x, (w (g x)).1 = (w x).1)
    (hnext : ∀ x z, (w z).1 = (w x).1 →
      circleGap (w x).2 (w (g x)).2 ≤ circleGap (w x).2 (w z).2)
    (hall : ∀ p, ∃ x, τ.SameCycle (f x) p) (hsurj : ∀ i, ∃ x, (w x).1 = i) :
    ∃ v : P → Fin n × ℝ, FollowsCircles τ v ∧ ∀ x, v (f x) = w x := by
  choose k hk using fun x => h.exists_iterate x
  choose x₀ hx₀ using hall
  choose x j hj hxj using fun p => exists_iterate_lt (k := k) (g := g)
    (fun x => ⟨(hk x).1, (hk x).2.1⟩) (hx₀ p)
  -- the numbering of a point is the only one
  have huniq : ∀ {p} {y : X} {i : ℕ}, i < k y → τ^[i] (f y) = p → x p = y ∧ j p = i := by
    intro p y i hi hp
    rcases le_total (j p) i with hle | hle
    · exact h.eq_of_iterate_eq ⟨(hk y).2.1, (hk y).2.2⟩ hle hi ((hxj p).trans hp.symm)
    · obtain ⟨e₁, e₂⟩ := h.eq_of_iterate_eq ⟨(hk _).2.1, (hk _).2.2⟩ hle (hj p)
        (hp.trans (hxj p).symm)
      exact ⟨e₁.symm, e₂.symm⟩
  set G : X → ℝ := fun y => circleGap (w y).2 (w (g y)).2
  set v : P → Fin n × ℝ := fun p => ((w (x p)).1, (w (x p)).2 + j p / k (x p) * G (x p))
  have hk0 : ∀ y, (0 : ℝ) < k y := fun y => Nat.cast_pos.2 (hk y).1
  have hvf : ∀ y, v (f y) = w y := fun y => by
    obtain ⟨e₁, e₂⟩ := huniq (p := f y) (i := 0) (hk y).1 rfl
    simp [v, e₁, e₂]
  -- the place of a point seen from the placed point before `p`
  have hsmall : ∀ p, 0 ≤ (j p : ℝ) / k (x p) * G (x p) ∧
      (j p : ℝ) / k (x p) * G (x p) + G (x p) / k (x p) ≤ G (x p) := fun p => by
    have hG := circleGap_pos (w (x p)).2 (w (g (x p))).2
    have hjk : (j p : ℝ) + 1 ≤ k (x p) := by exact_mod_cast hj p
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ (hk0 _)]
    nlinarith
  have hgap : ∀ p q, (v q).1 = (v p).1 → p ≠ q →
      G (x p) / k (x p) ≤ circleGap (v p).2 (v q).2 ∧ circleGap (v p).2 (v q).2 < 1 := by
    intro p q hc hne
    have hGp : 0 < G (x p) / k (x p) := div_pos (circleGap_pos _ _) (hk0 _)
    have hGp1 := circleGap_le_one (w (x p)).2 (w (g (x p))).2
    obtain ⟨hp0, hp1⟩ := hsmall p
    obtain ⟨hq0, hq1⟩ := hsmall q
    have hGq : 0 < G (x q) / k (x q) := div_pos (circleGap_pos _ _) (hk0 _)
    rcases eq_or_ne (x q) (x p) with he | he
    · have hne' : j p ≠ j q := fun hj' => hne (by rw [← hxj p, ← hxj q, he, hj'])
      rw [he] at hq0 hq1
      have hstep : ∀ {a b : ℕ}, a < b →
          (a : ℝ) / k (x p) * G (x p) + G (x p) / k (x p) ≤ b / k (x p) * G (x p) := by
        intro a b hab
        have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          div_le_div_iff_of_pos_right (hk0 _)]
        nlinarith [circleGap_pos (w (x p)).2 (w (g (x p))).2]
      rcases hne'.lt_or_gt with hlt | hlt
      · have := hstep hlt
        rw [circleGap_eq (d := (j q : ℝ) / k (x p) * G (x p) - j p / k (x p) * G (x p))
          (by linarith) (by linarith) ⟨0, by simp [v, he]⟩]
        exact ⟨by linarith, by linarith⟩
      · have := hstep hlt
        rw [circleGap_eq (d := 1 + ((j q : ℝ) / k (x p) * G (x p) - j p / k (x p) * G (x p)))
          (by linarith) (by linarith) ⟨1, by simp [v, he]; ring⟩]
        exact ⟨by linarith, by linarith⟩
    · have hnk : ¬ ∃ l : ℤ, (w (x p)).2 = (w (x q)).2 + l := fun hl => he (hsep _ _ ⟨hc, hl⟩)
      obtain ⟨l, hl⟩ := exists_add_circleGap (w (x p)).2 (w (x q)).2
      have h₁ := hnext (x p) (x q) hc
      have h₂ := hnext (x q) (x p) hc.symm
      rw [circleGap_swap hnk] at h₂
      have h₁' : G (x p) ≤ circleGap (w (x p)).2 (w (x q)).2 := h₁
      have h₂' : G (x q) ≤ 1 - circleGap (w (x p)).2 (w (x q)).2 := h₂
      rw [circleGap_eq (d := circleGap (w (x p)).2 (w (x q)).2 +
          (j q : ℝ) / k (x q) * G (x q) - j p / k (x p) * G (x p))
        (by linarith) (by linarith) ⟨l, by simp [v]; linarith⟩]
      exact ⟨by linarith, by linarith⟩
  have hstepv : ∀ p, (v (τ p)).1 = (v p).1 ∧
      circleGap (v p).2 (v (τ p)).2 = G (x p) / k (x p) := fun p => by
    have hτ : τ p = τ^[j p + 1] (f (x p)) := by rw [iterate_succ_apply', hxj]
    have hG := circleGap_pos (w (x p)).2 (w (g (x p))).2
    have hle : G (x p) / k (x p) ≤ 1 :=
      (div_le_self hG.le (by exact_mod_cast (hk (x p)).1)).trans (circleGap_le_one _ _)
    by_cases hlast : j p + 1 < k (x p)
    · obtain ⟨e₁, e₂⟩ := huniq hlast hτ.symm
      refine ⟨by simp [v, e₁], circleGap_eq (div_pos hG (hk0 _)) hle ⟨0, ?_⟩⟩
      simp only [v, e₁, e₂]
      push_cast
      ring
    · have hlast' : j p + 1 = k (x p) := le_antisymm (hj p) (not_lt.1 hlast)
      have hfg : τ p = f (g (x p)) := by rw [hτ, hlast', (hk _).2.1]
      obtain ⟨l, hl⟩ := exists_add_circleGap (w (x p)).2 (w (g (x p))).2
      rw [hfg, hvf]
      refine ⟨hcomp _, circleGap_eq (div_pos hG (hk0 _)) hle ⟨l, ?_⟩⟩
      have hc : (j p : ℝ) + 1 = k (x p) := by exact_mod_cast hlast'
      show (w (x p)).2 + j p / k (x p) * G (x p) + G (x p) / k (x p) = _
      rw [← hl, div_mul_eq_mul_div, add_assoc, ← add_div, add_right_inj,
        show (j p : ℝ) * G (x p) + G (x p) = k (x p) * G (x p) by rw [← hc]; ring,
        mul_div_cancel_left₀ _ (hk0 _).ne']
  refine ⟨v, ⟨fun p q e => by_contra fun hne => ?_, fun p => (hstepv p).1, fun p q hc => ?_,
    fun i => ?_⟩, hvf⟩
  · obtain ⟨hc, m, hm⟩ := e
    obtain ⟨-, hlt⟩ := hgap p q hc.symm hne
    rw [circleGap_eq_one ⟨-m, by push_cast; linarith⟩] at hlt
    exact hlt.false
  · rw [(hstepv p).2]
    rcases eq_or_ne p q with rfl | hne
    · rw [circleGap_self]
      exact (div_le_self (circleGap_pos _ _).le (by exact_mod_cast (hk (x p)).1)).trans
        (circleGap_le_one _ _)
    · exact (hgap p q hc hne).1
  · obtain ⟨y, hy⟩ := hsurj i
    exact ⟨f y, by rw [hvf, hy]⟩

end IsFirstReturn

/-- Paired points that realise a diagram can be placed on as many circles as the places of its
ends, so that the ends sit at their places. -/
theorem PairedPoints.Realises.exists_followsCircles [Finite P] {A : PairedPoints P}
    {G : GaussDiagram} {f : Fin G.numArrows × Bool → P} (hA : A.Realises τ G f)
    {w : Fin G.numArrows × Bool → Fin n × ℝ} (hw : G.FollowsParameters w) :
    ∃ v : P → Fin n × ℝ, FollowsCircles τ v ∧ ∀ x, v (f x) = w x := by
  classical
  let E := {c : Quotient (Equiv.Perm.SameCycle.setoid τ) // ∀ x, Quotient.mk _ (f x) ≠ c}
  let I := {i : Fin n // ∀ x, (w x).1 ≠ i}
  have hn : numCircleOrbits τ = n := hA.numCircles_eq.symm.trans hw.numCircles_eq
  -- orbits with a placed point correspond to circles with a place
  have hcard : Nat.card E = Nat.card I := by
    let T := {c : Quotient (Equiv.Perm.SameCycle.setoid τ) // ∃ x, Quotient.mk _ (f x) = c}
    let U := {i : Fin n // ∃ x, (w x).1 = i}
    have hT : Nat.card T = Nat.card U := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun c : T => (⟨(w c.2.choose).1, _, rfl⟩ : U))
        ⟨fun c d hcd => ?_, fun ⟨i, x, hx⟩ => ?_⟩)
      · obtain ⟨l, -, hl, -⟩ := hw.exists_iterate (x := c.2.choose) (z := d.2.choose)
          (congrArg Subtype.val hcd).symm
        refine Subtype.ext (c.2.choose_spec.symm.trans (Eq.trans ?_ d.2.choose_spec))
        exact Quotient.sound (hA.follows.sameCycle_iff.2
          ⟨l, by rwa [zpow_natCast, Equiv.Perm.coe_pow]⟩)
      · refine ⟨⟨_, x, rfl⟩, Subtype.ext ?_⟩
        have hs := (show ∃ y, Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (f y) =
          Quotient.mk _ (f x) from ⟨x, rfl⟩).choose_spec
        obtain ⟨l, hl⟩ := (hA.follows.sameCycle_iff.1 (Quotient.exact hs.symm)).exists_nat_pow_eq
        show (w _).1 = i
        rw [← hl, Equiv.Perm.coe_pow, hw.component_iterate, hx]
    have h₁ : Nat.card T + Nat.card E = Nat.card I + Nat.card U := by
      rw [← Nat.card_sum, ← Nat.card_sum]
      refine ((Nat.card_congr ?_).trans (hn.trans (Nat.card_fin n).symm)).trans
        (Nat.card_congr ?_).symm
      · exact ((Equiv.refl T).sumCongr (Equiv.subtypeEquivRight fun c =>
          (not_exists (p := fun x => Quotient.mk _ (f x) = c)).symm)).trans
            (Equiv.sumCompl fun c => ∃ x, Quotient.mk _ (f x) = c)
      · exact (Equiv.sumComm I U).trans (((Equiv.refl U).sumCongr (Equiv.subtypeEquivRight
          fun i => (not_exists (p := fun x => (w x).1 = i)).symm)).trans
            (Equiv.sumCompl fun i => ∃ x, (w x).1 = i))
    omega
  obtain ⟨σ⟩ : Nonempty (E ≃ I) := Finite.card_eq.1 hcard
  -- one more placed point on each of the other orbits
  set f' : (Fin G.numArrows × Bool) ⊕ E → P := Sum.elim f fun c => c.1.out
  set w' : (Fin G.numArrows × Bool) ⊕ E → Fin n × ℝ := Sum.elim w fun c => ((σ c).1, 0)
  have hout : ∀ (c : E) (l : ℕ),
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (τ^[l] c.1.out) = c.1 := fun c l =>
    (Quotient.sound (⟨(l : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩ :
      τ.SameCycle c.1.out (τ^[l] c.1.out))).symm.trans c.1.out_eq
  have hsepE : ∀ (c : E) (x) (l : ℕ), τ^[l] c.1.out ≠ f x := fun c x l e =>
    c.2 x (e ▸ hout c l)
  have h' : IsFirstReturn τ f' (Equiv.sumCongr G.next (Equiv.refl E)) := by
    refine ⟨hA.follows.injective.sumElim
      (fun c d e => Subtype.ext (by rw [← c.1.out_eq, e, d.1.out_eq]))
      (fun x c e => hsepE c x 0 e.symm), ?_⟩
    rintro (x | c)
    · obtain ⟨l, hl, hlg, hfree⟩ := hA.follows.exists_iterate x
      refine ⟨l, hl, hlg, fun i hi hil => ?_⟩
      rintro ⟨y | d, hy⟩
      · exact hfree i hi hil ⟨y, hy⟩
      · refine d.2 x ?_
        rw [← d.1.out_eq, show d.1.out = τ^[i] (f x) from hy]
        exact Quotient.sound ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
    · have hex : ∃ l, 0 < l ∧ τ^[l] c.1.out = c.1.out :=
        ⟨orderOf τ, orderOf_pos τ, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
      refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi hil => ?_⟩
      rintro ⟨y | d, hy⟩
      · exact hsepE c y i hy.symm
      · have hdc : d = c := Subtype.ext (by
          rw [← d.1.out_eq, show d.1.out = τ^[i] c.1.out from hy]
          exact hout c i)
        subst hdc
        exact Nat.find_min hex hil ⟨hi, hy.symm⟩
  refine (h'.exists_followsCircles (w := w') ?_ ?_ ?_ ?_ ?_).imp
    fun v hv => ⟨hv.1, fun x => hv.2 (.inl x)⟩
  · rintro (x | c) (y | d) ⟨e₁, e₂⟩
    · rw [hw.eq_of_sameParam x y ⟨e₁, e₂⟩]
    · exact absurd e₁ ((σ d).2 x)
    · exact absurd e₁.symm ((σ c).2 y)
    · rw [σ.injective (Subtype.ext e₁)]
  · rintro (x | c)
    exacts [hw.next_component x, rfl]
  · rintro (x | c) (z | d) hz
    · exact hw.next_le x z hz
    · exact absurd hz.symm ((σ d).2 x)
    · exact absurd hz ((σ c).2 z)
    · simp [σ.injective (Subtype.ext hz : σ d = σ c)]
  · intro p
    by_cases hp : ∃ x, Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (f x) = Quotient.mk _ p
    · obtain ⟨x, hx⟩ := hp
      exact ⟨.inl x, Quotient.exact hx⟩
    · exact ⟨.inr ⟨_, not_exists.1 hp⟩,
        Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid τ) p))⟩
  · intro i
    by_cases hi : ∃ x, (w x).1 = i
    · obtain ⟨x, hx⟩ := hi
      exact ⟨.inl x, hx⟩
    · exact ⟨.inr (σ.symm ⟨i, not_exists.1 hi⟩), by simp [w']⟩

end Canon
