/-
Counting cycles modulo a prime of a complex with an action of a group of prime power order.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.FiltrationLift

/-!
# Counting cycles along the filtration by the powers of `t - 1`

`CassonGordon.exists_finset_cycles_mod_lift` says that a complex with an automorphism of order
`p ^ a` has finitely many cycles modulo `p`, up to boundaries, if the complex of coinvariants has.
Here the number is counted: the step `i` of the filtration contributes at most as many classes as
there are coinvariant classes of chains `u` whose boundary is killed by `(t - 1) ^ i`.

## Main results

* `FarTopology.CG.exists_finset_cycles_mod_card`: the count, step by step.
* `FarTopology.CG.exists_finset_cycles_mod_card_pow`: `N ^ (p ^ a)` if the coinvariants have `N`.
* `FarTopology.CG.exists_finset_cycles_mod_card_le_prime`: only `p` in degree one, when one loop
  with an open lift spans the coinvariants.
-/

open Finset CassonGordon

namespace FarTopology.CG

variable {p a : ℕ} [Fact p.Prime]
  {A₂ A₁ A₀ B₂ B₁ B₀ : Type*} [AddCommGroup A₂] [AddCommGroup A₁] [AddCommGroup A₀]
  [AddCommGroup B₂] [AddCommGroup B₁] [AddCommGroup B₀]

/-- The value of a product of endomorphisms. -/
private theorem hmul {A : Type*} [AddCommGroup A] (f g : AddMonoid.End A) (x : A) :
    (f * g) x = f (g x) :=
  rfl

/-- **Counting cycles modulo `p`, step by step.**  For `i < p ^ a` let `S i` contain, up to
boundaries and multiples of `p`, the images in `B₁` of the chains `u` for which
`(t - 1) ^ i (d u)` is a multiple of `p`.  Then the cycles modulo `p` of `A₁` are, up to
boundaries and multiples of `p`, among at most `∏ i, #(S i)` chains. -/
theorem exists_finset_cycles_mod_card (dA' : A₂ →+ A₁) (dA : A₁ →+ A₀)
    (hdd : ∀ x, dA (dA' x) = 0) (dB' : B₂ →+ B₁) (π₂ : A₂ →+ B₂) (π₁ : A₁ →+ B₁)
    (hπ' : ∀ x, π₁ (dA' x) = dB' (π₂ x))
    (t₂ : AddMonoid.End A₂) (t₁ : AddMonoid.End A₁) (t₀ : AddMonoid.End A₀)
    (htd' : ∀ x, dA' (t₂ x) = t₁ (dA' x)) (htd : ∀ x, dA (t₁ x) = t₀ (dA x))
    (ht₁ : t₁ ^ p ^ a = 1)
    (hsurj₂ : Function.Surjective π₂) (hsurj₁ : Function.Surjective π₁)
    (hker₁ : ∀ x, π₁ x = 0 → ∃ u, x = (t₁ - 1) u)
    (S : ℕ → Finset B₁)
    (hS : ∀ i < p ^ a, ∀ (u : A₁) (w : A₀), ((t₀ - 1) ^ i) (dA u) = p • w →
      ∃ y ∈ S i, ∃ e f, π₁ u = y + dB' e + p • f) :
    ∃ s : Finset A₁, s.card ≤ ∏ i ∈ range (p ^ a), (S i).card ∧
      ∀ c b, dA c = p • b → ∃ y ∈ s, ∃ e f, c = y + dA' e + p • f := by
  classical
  have hS' : ∀ (i : ℕ) (x : A₂), dA' (((t₂ - 1) ^ i) x) = ((t₁ - 1) ^ i) (dA' x) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', hmul, hmul, ← ih]
      exact (map_sub dA' _ _).trans (congrArg (· - _) (htd' _))
  have hcomm : ∀ (i : ℕ) (x : A₁), dA (((t₁ - 1) ^ i) x) = ((t₀ - 1) ^ i) (dA x) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', hmul, hmul, ← ih]
      exact (map_sub dA _ _).trans (congrArg (· - _) (htd _))
  suffices H : ∀ j i : ℕ, i + j = p ^ a → ∃ s : Finset A₁,
      s.card ≤ ∏ l ∈ Ico i (p ^ a), (S l).card ∧ ∀ c b, dA c = p • b →
        (∃ u f, c = ((t₁ - 1) ^ i) u + p • f) → ∃ y ∈ s, ∃ e f, c = y + dA' e + p • f by
    obtain ⟨s, hcard, hs⟩ := H (p ^ a) 0 (Nat.zero_add _)
    exact ⟨s, by rwa [range_eq_Ico], fun c b h => hs c b h ⟨c, 0, by simp⟩⟩
  intro j
  induction j with
  | zero =>
    rintro i rfl
    refine ⟨{0}, by simp, fun c b _ ⟨u, f, hc⟩ => ?_⟩
    obtain ⟨y, hy⟩ := exists_sub_one_pow_apply_eq_nsmul t₁ ht₁ u
    exact ⟨0, Finset.mem_singleton_self _, 0, y + f, by rw [hc, hy, map_zero, smul_add]; abel⟩
  | succ j ih =>
    intro i hij
    have hi : i < p ^ a := by omega
    obtain ⟨s, hcard, hs⟩ := ih (i + 1) (by omega)
    -- one chain for each coinvariant class of this step
    let P : B₁ → A₁ → Prop := fun y c => ∃ b u f e g,
      dA c = p • b ∧ c = ((t₁ - 1) ^ i) u + p • f ∧ π₁ u = y + dB' e + p • g
    let rep : B₁ → A₁ := fun y => if h : ∃ c, P y c then h.choose else 0
    refine ⟨(S i ×ˢ s).image fun yz => rep yz.1 + yz.2, ?_, fun c b hc ⟨u, f, hcu⟩ => ?_⟩
    · refine (Finset.card_image_le).trans ?_
      rw [Finset.card_product, Finset.prod_eq_prod_Ico_succ_bot hi]
      exact Nat.mul_le_mul_left _ hcard
    obtain ⟨y, hy, e, g, hu⟩ := hS i hi u (b - dA f) (by
      rw [← hcomm, smul_sub, ← hc, hcu, map_add, map_nsmul, add_sub_cancel_right])
    have hP : ∃ c, P y c := ⟨c, b, u, f, e, g, hc, hcu, hu⟩
    have hrep : rep y = hP.choose := dif_pos hP
    obtain ⟨b', u', f', e', g', hc', hcu', hu'⟩ := hP.choose_spec
    rw [← hrep] at hc' hcu'
    obtain ⟨E, hE⟩ := hsurj₂ (e - e')
    obtain ⟨G, hG⟩ := hsurj₁ (g - g')
    obtain ⟨x', hx'⟩ := hker₁ (u - u' - dA' E - p • G) (by
      rw [map_sub, map_sub, map_sub, map_nsmul, hπ', hE, hG, hu, hu', map_sub, smul_sub]
      abel)
    let F : A₁ := ((t₁ - 1) ^ i) G + (f - f')
    let c' : A₁ := c - rep y - dA' (((t₂ - 1) ^ i) E) - p • F
    have hc'eq : c' = ((t₁ - 1) ^ (i + 1)) x' := by
      rw [pow_succ, hmul, ← hx', map_sub, map_sub, map_sub, map_nsmul, ← hS']
      simp only [c', F]
      rw [hcu, hcu', smul_add, smul_sub]
      abel
    obtain ⟨z, hz, e'', f'', hz'⟩ := hs c' (b - b' - dA F) (by
      simp only [c', map_sub, map_nsmul, hdd, hc, hc', smul_sub, sub_zero]) ⟨x', 0, by
      rw [hc'eq, smul_zero, add_zero]⟩
    refine ⟨rep y + z, Finset.mem_image.2 ⟨(y, z), Finset.mem_product.2 ⟨hy, hz⟩, rfl⟩,
      ((t₂ - 1) ^ i) E + e'', F + f'', ?_⟩
    rw [map_add, smul_add]
    simp only [c'] at hz'
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hz'
    rw [hz']
    abel

/-- **Counting cycles modulo `p` in the lift.**  If the coinvariants have at most `N` cycles modulo
`p`, up to boundaries, and the kernel of `(t - 1) ^ i` modulo `p` on `A₀` lies in the image of
`t - 1`, then `A₁` has at most `N ^ (p ^ a)`. -/
theorem exists_finset_cycles_mod_card_pow (dA' : A₂ →+ A₁) (dA : A₁ →+ A₀)
    (hdd : ∀ x, dA (dA' x) = 0) (dB' : B₂ →+ B₁) (dB : B₁ →+ B₀)
    (π₂ : A₂ →+ B₂) (π₁ : A₁ →+ B₁) (π₀ : A₀ →+ B₀)
    (hπ' : ∀ x, π₁ (dA' x) = dB' (π₂ x)) (hπ : ∀ x, π₀ (dA x) = dB (π₁ x))
    (t₂ : AddMonoid.End A₂) (t₁ : AddMonoid.End A₁) (t₀ : AddMonoid.End A₀)
    (htd' : ∀ x, dA' (t₂ x) = t₁ (dA' x)) (htd : ∀ x, dA (t₁ x) = t₀ (dA x))
    (hπt : ∀ x, π₀ (t₀ x) = π₀ x) (ht₁ : t₁ ^ p ^ a = 1)
    (hsurj₂ : Function.Surjective π₂) (hsurj₁ : Function.Surjective π₁)
    (hker₁ : ∀ x, π₁ x = 0 → ∃ u, x = (t₁ - 1) u)
    (hker₀ : ∀ {i : ℕ}, i < p ^ a → ∀ {x y : A₀}, ((t₀ - 1) ^ i) x = p • y →
      ∃ u v : A₀, x = (t₀ - 1) u + p • v)
    (sB : Finset B₁) {N : ℕ} (hN : sB.card ≤ N)
    (hB : ∀ c b, dB c = p • b → ∃ y ∈ sB, ∃ e f, c = y + dB' e + p • f) :
    ∃ s : Finset A₁, s.card ≤ N ^ p ^ a ∧
      ∀ c b, dA c = p • b → ∃ y ∈ s, ∃ e f, c = y + dA' e + p • f := by
  obtain ⟨s, hcard, hs⟩ := exists_finset_cycles_mod_card dA' dA hdd dB' π₂ π₁ hπ' t₂ t₁ t₀ htd'
    htd ht₁ hsurj₂ hsurj₁ hker₁ (fun _ => sB) fun i hi u w hu => by
      obtain ⟨x, v, hxv⟩ := hker₀ hi hu
      refine hB (π₁ u) (π₀ v) ?_
      rw [← hπ, hxv, map_add, map_nsmul]
      have : π₀ ((t₀ - 1) x) = 0 := by
        change π₀ (t₀ x - x) = 0
        rw [map_sub, hπt, sub_self]
      rw [this, zero_add]
  refine ⟨s, hcard.trans ?_, hs⟩
  rw [Finset.prod_const, Finset.card_range]
  exact Nat.pow_le_pow_left hN _

/-- **Only `p` cycles modulo `p` in degree one.**  Let `μ` have boundary `(t - 1) x₀`, where an
invariant augmentation killing boundaries is nonzero at `x₀`, and let the image of `μ` span the
cycles modulo `p` of the coinvariants.  Then every step but the last of the filtration adds
nothing, so there are at most `p` cycles modulo `p` in `A₁`. -/
theorem exists_finset_cycles_mod_card_le_prime (dA' : A₂ →+ A₁) (dA : A₁ →+ A₀)
    (hdd : ∀ x, dA (dA' x) = 0) (dB' : B₂ →+ B₁) (dB : B₁ →+ B₀)
    (π₂ : A₂ →+ B₂) (π₁ : A₁ →+ B₁) (π₀ : A₀ →+ B₀)
    (hπ' : ∀ x, π₁ (dA' x) = dB' (π₂ x)) (hπ : ∀ x, π₀ (dA x) = dB (π₁ x))
    (t₂ : AddMonoid.End A₂) (t₁ : AddMonoid.End A₁) (t₀ : AddMonoid.End A₀)
    (htd' : ∀ x, dA' (t₂ x) = t₁ (dA' x)) (htd : ∀ x, dA (t₁ x) = t₀ (dA x))
    (hπt : ∀ x, π₀ (t₀ x) = π₀ x) (ht₁ : t₁ ^ p ^ a = 1)
    (hsurj₂ : Function.Surjective π₂) (hsurj₁ : Function.Surjective π₁)
    (hker₁ : ∀ x, π₁ x = 0 → ∃ u, x = (t₁ - 1) u)
    (hker₀ : ∀ {i : ℕ}, i < p ^ a → ∀ {x y : A₀}, ((t₀ - 1) ^ i) x = p • y →
      ∃ u v : A₀, x = (t₀ - 1) u + p • v)
    (ε : A₀ →+ ZMod p) (hεt : ∀ x, ε (t₀ x) = ε x) (hεd : ∀ x, ε (dA x) = 0)
    {μ : A₁} {x₀ : A₀} (hμ : dA μ = (t₀ - 1) x₀) (hx₀ : ε x₀ ≠ 0)
    (hB : ∀ c b, dB c = p • b → ∃ (k : ℤ) (e : B₂) (f : B₁),
      c = k • π₁ μ + dB' e + p • f) :
    ∃ s : Finset A₁, s.card ≤ p ∧
      ∀ c b, dA c = p • b → ∃ y ∈ s, ∃ e f, c = y + dA' e + p • f := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcyc : ∀ i < p ^ a, ∀ (u : A₁) (w : A₀), ((t₀ - 1) ^ i) (dA u) = p • w →
      ∃ (k : ℤ) (e : B₂) (f : B₁), π₁ u = k • π₁ μ + dB' e + p • f := by
    intro i hi u w hu
    obtain ⟨x, v, hxv⟩ := hker₀ hi hu
    refine hB (π₁ u) (π₀ v) ?_
    rw [← hπ, hxv, map_add, map_nsmul]
    have : π₀ ((t₀ - 1) x) = 0 := by
      change π₀ (t₀ x - x) = 0
      rw [map_sub, hπt, sub_self]
    rw [this, zero_add]
  let S : ℕ → Finset B₁ := fun i =>
    if i + 1 < p ^ a then {0} else (Finset.range p).image fun k : ℕ => (k : ℤ) • π₁ μ
  have hS : ∀ i < p ^ a, ∀ (u : A₁) (w : A₀), ((t₀ - 1) ^ i) (dA u) = p • w →
      ∃ y ∈ S i, ∃ e f, π₁ u = y + dB' e + p • f := by
    intro i hi u w hu
    obtain ⟨k, e, f, hk⟩ := hcyc i hi u w hu
    by_cases h : i + 1 < p ^ a
    · obtain ⟨E, rfl⟩ := hsurj₂ e
      obtain ⟨F, rfl⟩ := hsurj₁ f
      obtain ⟨x', hx'⟩ := hker₁ (u - k • μ - dA' E - p • F) (by
        rw [map_sub, map_sub, map_sub, map_zsmul, map_nsmul, hπ', hk]
        abel)
      -- the boundary of `u` is `(t - 1) (k x₀ + d x')` modulo `p`
      have hdu : (t₀ - 1) (k • x₀ + dA x') = dA u - p • dA F := by
        have h1 := congrArg dA hx'
        rw [map_sub, map_sub, map_sub, map_zsmul, map_nsmul, hdd, sub_zero, hμ] at h1
        have h2 : dA ((t₁ - 1) x') = (t₀ - 1) (dA x') :=
          (map_sub dA _ _).trans (congrArg (· - _) (htd _))
        rw [h2, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h1
        rw [map_add, map_zsmul, h1]
        abel
      have h3 : ((t₀ - 1) ^ (i + 1)) (k • x₀ + dA x') = p • (w - ((t₀ - 1) ^ i) (dA F)) := by
        rw [pow_succ, hmul, hdu, map_sub, map_nsmul, hu, smul_sub]
      obtain ⟨z, v, hzv⟩ := hker₀ h h3
      have h4 := congrArg ε hzv
      have h5 : ε ((t₀ - 1) z) = 0 := by
        change ε (t₀ z - z) = 0
        rw [map_sub, hεt, sub_self]
      rw [map_add, map_add, map_zsmul, map_nsmul, hεd, h5, add_zero, zero_add, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, zsmul_eq_mul, mul_eq_zero] at h4
      obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 (h4.resolve_right hx₀)
      refine ⟨0, by simp [S, h], π₂ E, l • π₁ μ + π₁ F, ?_⟩
      rw [hk, smul_add, mul_zsmul, natCast_zsmul]
      abel
    · refine ⟨((k % (p : ℤ)).toNat : ℤ) • π₁ μ, ?_, e, (k / (p : ℤ)) • π₁ μ + f, ?_⟩
      · simp only [S, if_neg h]
        refine Finset.mem_image.2 ⟨_, Finset.mem_range.2 ?_, rfl⟩
        have := Int.emod_lt_of_pos k (show (0 : ℤ) < p by exact_mod_cast hp)
        have := Int.emod_nonneg k (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne')
        omega
      · rw [hk, Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hp.ne')), smul_add,
          ← natCast_zsmul (G := B₁) ((k / (p : ℤ)) • π₁ μ), smul_smul]
        conv_lhs => rw [← Int.emod_add_mul_ediv k p, add_smul]
        abel
  obtain ⟨s, hcard, hs⟩ := exists_finset_cycles_mod_card dA' dA hdd dB' π₂ π₁ hπ' t₂ t₁ t₀ htd'
    htd ht₁ hsurj₂ hsurj₁ hker₁ S hS
  refine ⟨s, hcard.trans ?_, hs⟩
  obtain ⟨q, hq⟩ : ∃ q, p ^ a = q + 1 := ⟨p ^ a - 1, (Nat.succ_pred (pow_ne_zero _ hp.ne')).symm⟩
  rw [hq, Finset.prod_range_succ, Finset.prod_eq_one fun i hi => by
    simp [S, hq, Finset.mem_range.1 hi], one_mul]
  simp only [S, hq, lt_irrefl, if_false]
  exact Finset.card_image_le.trans (Finset.card_range p).le

end FarTopology.CG
