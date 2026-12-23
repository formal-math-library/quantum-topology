/-
Bosons in ribbon data with trivial Müger centre of dimension `p ^ a * q ^ b`.
-/
import Canon.Lemmas.ModularData.QuadraticGroup
import Canon.Lemmas.ModularData.RibbonDataFermion
import Canon.Lemmas.ModularData.RibbonRestrict

/-!
# Bosons in ribbon data of dimension `p ^ a * q ^ b`

`ModularData.IsRibbonData.exists_ne_one_natDim_eq_one_twist_eq_one`: ribbon data with natural
dimensions and trivial Müger centre, of dimension `p ^ a * q ^ b`, in which every set of labels
closed under the fusion rule, other than the set of the unit, has a label of dimension one
other than the unit, and in which not every label has dimension one, have a label `g` of
dimension one and twist one other than the unit.

The proof is an induction on the number of labels.  The twist is a quadratic function on the
group of labels of dimension one, with the `S`-matrix as its bicharacter.  If a subgroup other
than the trivial one has trivial radical, its centralizer is a smaller datum with trivial
Müger centre that is not pointed, and the induction applies to it.  Otherwise the group has
two elements, the unit and a label of twist `-1`, which is excluded by
`ModularData.IsRibbonData.false_of_forall_natDim_eq_one_eq_or_eq`.
-/

namespace ModularData

open Finset

/-- A divisor of `p ^ a * q ^ b`, for primes `p` and `q`, is of the same form. -/
theorem exists_eq_pow_mul_pow_of_dvd {p q a b d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p ^ a * q ^ b) : ∃ a' b', d = p ^ a' * q ^ b' := by
  obtain ⟨d₁, d₂, h1, h2, rfl⟩ := (Nat.dvd_mul).mp hd
  obtain ⟨a', -, rfl⟩ := (Nat.dvd_prime_pow hp).mp h1
  obtain ⟨b', -, rfl⟩ := (Nat.dvd_prime_pow hq).mp h2
  exact ⟨a', b', rfl⟩

namespace IsRibbonData

universe u

variable {I : Type u} [Fintype I] {N : I → I → I → ℕ} {dual : I → I} {one : I} {n : I → ℕ}
  {θ : I → ℂ} {S : Matrix I I ℂ}

/-- If the unit is the only label that centralizes all labels of dimension one, in data with
trivial Müger centre, then every label has dimension one. -/
theorem natDim_eq_one_of_cent_natDim_eq_one (h : IsRibbonData N dual one n θ S)
    (hnd : ∀ x, (∀ y, S x y = n x * n y) → x = one)
    (hc : ∀ z, Cent n S (fun x => n x = 1) z → z = one) (x : I) : n x = 1 := by
  classical
  have key := h.sum_sq_mul_sum_sq_cent hnd h.isFusionClosed_natDim_eq_one
  have h1 : univ.filter (Cent n S fun x => n x = 1) = {one} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hc z, fun hz => hz ▸ (h.isFusionClosed_cent _).one_mem⟩
  rw [h1, sum_singleton, h.hn1, one_pow, mul_one] at key
  have h2 := sum_filter_add_sum_filter_not univ (fun x => n x = 1) (fun x => n x ^ 2)
  rw [key] at h2
  have h3 : ∑ x with ¬ n x = 1, n x ^ 2 = 0 := by omega
  by_contra hx
  have h4 := (sum_eq_zero_iff.mp h3) x (mem_filter.mpr ⟨mem_univ x, hx⟩)
  exact (pow_pos (h.hnpos x) 2).ne' h4

/-- Let `P` be a set of labels of dimension one, closed under the fusion rule, that meets its
centralizer in the unit only. In data with trivial Müger centre that have a label of dimension
other than one, the centralizer of `P` has a label of dimension other than one. -/
theorem exists_cent_natDim_ne_one (h : IsRibbonData N dual one n θ S)
    (hnd : ∀ x, (∀ y, S x y = n x * n y) → x = one) {P : I → Prop}
    (hP : IsFusionClosed N dual one P) (hPc : ∀ x, P x → Cent n S P x → x = one)
    (hP1 : ∀ x, P x → n x = 1) (hnp : ∃ x, n x ≠ 1) : ∃ x, Cent n S P x ∧ n x ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := hnp
  refine hx (h.natDim_eq_one_of_cent_natDim_eq_one hnd (fun z hz => ?_) x)
  exact hPc z ((h.cent_cent hnd hP z).mp fun u hu => hz u (hcon u hu)) fun u hu => hz u (hP1 u hu)

private theorem exists_boson_aux (m : ℕ) : ∀ (I : Type u) [Fintype I] (N : I → I → I → ℕ)
    (dual : I → I) (one : I) (n : I → ℕ) (θ : I → ℂ) (S : Matrix I I ℂ),
    Fintype.card I = m → IsRibbonData N dual one n θ S →
    (∀ x, (∀ y, S x y = n x * n y) → x = one) →
    (∀ Q : I → Prop, IsFusionClosed N dual one Q → (∃ x, Q x ∧ x ≠ one) →
      ∃ x, Q x ∧ x ≠ one ∧ n x = 1) →
    (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ ∑ x, n x ^ 2 = p ^ a * q ^ b) →
    (∃ x, n x ≠ 1) → ∃ g, g ≠ one ∧ n g = 1 ∧ θ g = 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro I _ N dual one n θ S hcard h hnd hB hdim hnp
  classical
  by_contra hcon
  have hc : ∀ g, g ≠ one → n g = 1 → θ g ≠ 1 := fun g h1 h2 h3 => hcon ⟨g, h1, h2, h3⟩
  obtain ⟨p, q, a, b, hp, hq, hD⟩ := hdim
  let _ : CommGroup {x : I // n x = 1} := h.invGroup
  -- the group of labels of dimension one is not trivial
  have hG : ∃ a : {x : I // n x = 1}, a ≠ 1 := by
    obtain ⟨x, hx⟩ := hnp
    obtain ⟨y, -, hy1, hy2⟩ := hB (fun _ => True)
      ⟨trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
      ⟨x, trivial, fun hx1 => hx (hx1 ▸ h.hn1)⟩
    exact ⟨⟨y, hy2⟩, fun hy => hy1 (congrArg Subtype.val hy)⟩
  -- the `S`-matrix is a bicharacter of the group
  have hbmul : ∀ a a' c : {x : I // n x = 1},
      S (a * a' : {x : I // n x = 1}) c = S a c * S a' c := by
    intro a a' c
    have h1 := h.S_invMul a a' c
    rw [c.2, Nat.cast_one, one_mul] at h1
    rw [h.S_symm, h.S_symm a c, h.S_symm a' c]
    exact h1
  -- every subgroup other than the trivial one has a radical, by induction
  have hrad : ∀ H : Subgroup {x : I // n x = 1}, H ≠ ⊥ →
      ∃ u ∈ H, u ≠ 1 ∧ ∀ x ∈ H, S (u : I) x = 1 := by
    intro H hH
    by_contra hrad
    push Not at hrad
    have hP : IsFusionClosed N dual one fun x =>
        ∃ hx : n x = 1, (⟨x, hx⟩ : {x : I // n x = 1}) ∈ H := h.isFusionClosed_of_subgroup H
    have hPc : ∀ x, (∃ hx : n x = 1, (⟨x, hx⟩ : {x : I // n x = 1}) ∈ H) →
        Cent n S (fun x => ∃ hx : n x = 1, (⟨x, hx⟩ : {x : I // n x = 1}) ∈ H) x →
        x = one := by
      rintro x ⟨hx, hxH⟩ hxc
      by_contra hne
      obtain ⟨y, hyH, hy⟩ := hrad ⟨x, hx⟩ hxH fun h1 => hne (congrArg Subtype.val h1)
      refine hy ?_
      have h1 := hxc y ⟨y.2, hyH⟩
      rw [h1, hx, y.2, Nat.cast_one, one_mul]
    have hEc := h.isFusionClosed_cent fun x =>
      ∃ hx : n x = 1, (⟨x, hx⟩ : {x : I // n x = 1}) ∈ H
    have hE := h.restrict hEc
    obtain ⟨u, huH, hu1⟩ : ∃ u ∈ H, u ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hH ((Subgroup.eq_bot_iff_forall H).mpr hall)
    have huE : ¬ Cent n S (fun x => ∃ hx : n x = 1, (⟨x, hx⟩ : {x : I // n x = 1}) ∈ H) u :=
      fun huE => hu1 (Subtype.ext (hPc u ⟨u.2, huH⟩ huE))
    have hlt : Fintype.card
        {x // Cent n S (fun x => ∃ hx : n x = 1, (⟨x, hx⟩ : {x : I // n x = 1}) ∈ H) x} < m := by
      rw [← hcard]
      exact Fintype.card_subtype_lt huE
    obtain ⟨g, hg1, hg2, hg3⟩ := ih _ hlt _ _ _ _ _ _ _ rfl hE
      (fun x hx => Subtype.ext
        (hPc x ((h.cent_cent hnd hP x).mp fun y hy => hx ⟨y, hy⟩) x.2))
      (fun Q hQ ⟨x, hQx, hx1⟩ => by
        obtain ⟨y, ⟨hyE, hyQ⟩, hy1, hy2⟩ := hB _ (isFusionClosed_of_restrict hEc hQ)
          ⟨x, ⟨x.2, hQx⟩, fun h1 => hx1 (Subtype.ext h1)⟩
        exact ⟨⟨y, hyE⟩, hyQ, fun h1 => hy1 (congrArg Subtype.val h1), hy2⟩)
      (by
        obtain ⟨a', b', h2⟩ :=
          exists_eq_pow_mul_pow_of_dvd hp hq (hD ▸ h.sum_sq_dvd_sum_sq hnd hEc)
        refine ⟨p, q, a', b', hp, hq, Eq.trans ?_ h2⟩
        exact (sum_subtype (univ.filter _) (fun x => by simp) fun x => n x ^ 2).symm)
      (by
        obtain ⟨x, hxE, hx⟩ :=
          h.exists_cent_natDim_ne_one hnd hP hPc (fun x hx => hx.1) hnp
        exact ⟨⟨x, hxE⟩, hx⟩)
    exact hc g (fun h1 => hg1 (Subtype.ext h1)) hg2 hg3
  obtain ⟨δ, -, hδq, -, hδall⟩ := exists_forall_eq_one_or_eq_of_forall_subgroup
    (q := fun a : {x : I // n x = 1} => θ a) (b := fun a c : {x : I // n x = 1} => S a c)
    h.hθ1 (fun a => h.hθdual a) (fun a => h.twist_ne_zero a) (fun a c => h.twist_invMul a c)
    hbmul (fun a c => h.S_symm a c) (fun a ha => hc a (fun h1 => ha (Subtype.ext h1)) a.2)
    hrad hG
  refine h.false_of_forall_natDim_eq_one_eq_or_eq hnd hB hp hq hD hδq (fun x hx => ?_) hnp
  rcases hδall ⟨x, hx⟩ with h1 | h1
  · exact Or.inl (congrArg Subtype.val h1)
  · exact Or.inr (congrArg Subtype.val h1)

/-- **Bosons in ribbon data of dimension `p ^ a * q ^ b`.** Ribbon data with natural
dimensions and trivial Müger centre, of dimension `p ^ a * q ^ b` for primes `p` and `q`, in
which every set of labels closed under the fusion rule other than the set of the unit has a
label of dimension one other than the unit, and which have a label of dimension other than
one, have a label of dimension one and twist one other than the unit. -/
theorem exists_ne_one_natDim_eq_one_twist_eq_one (h : IsRibbonData N dual one n θ S)
    (hnd : ∀ x, (∀ y, S x y = n x * n y) → x = one)
    (hB : ∀ Q : I → Prop, IsFusionClosed N dual one Q → (∃ x, Q x ∧ x ≠ one) →
      ∃ x, Q x ∧ x ≠ one ∧ n x = 1)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hdim : ∑ x, n x ^ 2 = p ^ a * q ^ b)
    (hnp : ∃ x, n x ≠ 1) :
    ∃ g, g ≠ one ∧ n g = 1 ∧ θ g = 1 :=
  exists_boson_aux (Fintype.card I) I N dual one n θ S rfl h hnd hB ⟨p, q, a, b, hp, hq, hdim⟩
    hnp

end IsRibbonData

end ModularData
