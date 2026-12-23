/-
Spanning cycles modulo a prime of a complex with an action of a group of prime power order.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.FiltrationLift

/-!
# Spanning along the filtration by the powers of `t - 1`

Let a complex have an automorphism `T` of order `p ^ a` and let `g` commute with everything.  If
`g` moves the cycles modulo `p` of the coinvariants into the image of a subgroup `S` of cycles
modulo `p`, up to boundaries, then `g ^ (p ^ a)` moves those of the complex into `S`.  If `g`
kills the coinvariant cycles modulo `p` of one degree less up to boundaries, then `g ^ (p ^ a)`
makes every coinvariant cycle modulo `p` lift to one.  So the rank of the homology of a cover of
prime power degree is bounded by that of the base, up to a factor that does not vanish modulo
`p`.  No finiteness of the homology modulo `p` is needed.

## Main results

* `FarTopology.CG.exists_pow_eq_add_boundary_add_nsmul`: spanning.
* `FarTopology.CG.exists_lift_cycle_mod`: lifting.
-/

open CassonGordon

namespace FarTopology.CG

variable {p a : ℕ} [Fact p.Prime]
  {A₂ A₁ A₀ B₂ B₁ B₀ : Type*} [AddCommGroup A₂] [AddCommGroup A₁] [AddCommGroup A₀]
  [AddCommGroup B₂] [AddCommGroup B₁] [AddCommGroup B₀]
  (dA' : A₂ →+ A₁) (dA : A₁ →+ A₀) (hdd : ∀ x, dA (dA' x) = 0) (dB' : B₂ →+ B₁) (dB : B₁ →+ B₀)
  (π₂ : A₂ →+ B₂) (π₁ : A₁ →+ B₁) (π₀ : A₀ →+ B₀) (hπ' : ∀ x, π₁ (dA' x) = dB' (π₂ x))
  (hπ : ∀ x, π₀ (dA x) = dB (π₁ x))
  (t₂ : AddMonoid.End A₂) (t₁ : AddMonoid.End A₁) (t₀ : AddMonoid.End A₀)
  (htd' : ∀ x, dA' (t₂ x) = t₁ (dA' x)) (htd : ∀ x, dA (t₁ x) = t₀ (dA x))
  (hπt : ∀ x, π₀ (t₀ x) = π₀ x) (ht₁ : t₁ ^ p ^ a = 1)
  (hsurj₂ : Function.Surjective π₂) (hsurj₁ : Function.Surjective π₁)
  (hker₁ : ∀ x, π₁ x = 0 → ∃ u, x = (t₁ - 1) u)
  (hker₀ : ∀ {i : ℕ}, i < p ^ a → ∀ {x y : A₀}, ((t₀ - 1) ^ i) x = p • y →
    ∃ u v : A₀, x = (t₀ - 1) u + p • v)

/-- The value of a product of endomorphisms. -/
private theorem hmul {A : Type*} [AddCommGroup A] (f g : AddMonoid.End A) (x : A) :
    (f * g) x = f (g x) :=
  rfl

include hπ hπt hker₀ in
omit [Fact p.Prime] in
/-- The image of a chain killed modulo `p` by a power of `t - 1` is a cycle modulo `p`. -/
private theorem exists_boundary_eq_nsmul {i : ℕ} (hi : i < p ^ a) {u : A₁} {w : A₀}
    (h : ((t₀ - 1) ^ i) (dA u) = p • w) : ∃ v, dB (π₁ u) = p • v := by
  obtain ⟨x, v, hxv⟩ := hker₀ hi h
  refine ⟨π₀ v, ?_⟩
  rw [← hπ, hxv, map_add, map_nsmul, add_eq_right]
  change π₀ (t₀ x - x) = 0
  rw [map_sub, hπt, sub_self]

include hdd hπ' hπ htd' htd hπt ht₁ hsurj₂ hsurj₁ hker₁ hker₀ in
/-- **Spanning in the lift.**  If `g` moves the cycles modulo `p` of the coinvariants into the
image of an invariant subgroup `S` of cycles modulo `p`, up to boundaries and multiples of `p`,
then `g ^ (p ^ a)` moves those of the complex into `S`. -/
theorem exists_pow_eq_add_boundary_add_nsmul (g₂ : AddMonoid.End A₂) (g₁ : AddMonoid.End A₁)
    (g₀ : AddMonoid.End A₀) (gB : AddMonoid.End B₁) (hgd' : ∀ x, dA' (g₂ x) = g₁ (dA' x))
    (hgd : ∀ x, dA (g₁ x) = g₀ (dA x)) (hgπ : ∀ x, π₁ (g₁ x) = gB (π₁ x))
    (hgt : ∀ x, g₁ (t₁ x) = t₁ (g₁ x)) (S : AddSubgroup A₁) (hSt : ∀ s ∈ S, t₁ s ∈ S)
    (hSg : ∀ s ∈ S, g₁ s ∈ S) (hSd : ∀ s ∈ S, ∃ w, dA s = p • w)
    (hB : ∀ c b, dB c = p • b → ∃ s ∈ S, ∃ e f, gB c = π₁ s + dB' e + p • f)
    (c : A₁) (b : A₀) (hc : dA c = p • b) :
    ∃ s ∈ S, ∃ e f, (g₁ ^ p ^ a) c = s + dA' e + p • f := by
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
  have hgS : Commute g₁ ((t₁ - 1)) := AddMonoidHom.ext fun x =>
    (map_sub g₁ _ _).trans (congrArg (· - _) (hgt x))
  have hSi : ∀ (i : ℕ), ∀ s ∈ S, ((t₁ - 1) ^ i) s ∈ S := by
    intro i
    induction i with
    | zero => exact fun s hs => hs
    | succ i ih =>
      intro s hs
      rw [pow_succ', hmul]
      exact sub_mem (hSt _ (ih s hs)) (ih s hs)
  have hgd'' : ∀ (j : ℕ) (x : A₂), dA' ((g₂ ^ j) x) = (g₁ ^ j) (dA' x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ', pow_succ', hmul, hmul, hgd', ih]
  have hgS' : ∀ (j : ℕ), ∀ s ∈ S, (g₁ ^ j) s ∈ S := by
    intro j
    induction j with
    | zero => exact fun s hs => hs
    | succ j ih => intro s hs; rw [pow_succ', hmul]; exact hSg _ (ih s hs)
  suffices H : ∀ j i : ℕ, i + j = p ^ a → ∀ c b, dA c = p • b →
      (∃ u f, c = ((t₁ - 1) ^ i) u + p • f) → ∃ s ∈ S, ∃ e f, (g₁ ^ j) c = s + dA' e + p • f from
    H _ 0 (Nat.zero_add _) c b hc ⟨c, 0, by simp⟩
  intro j
  induction j with
  | zero =>
    rintro i rfl c b _ ⟨u, f, hc⟩
    obtain ⟨y, hy⟩ := exists_sub_one_pow_apply_eq_nsmul t₁ ht₁ u
    exact ⟨0, S.zero_mem, 0, y + f, by simp [hc, hy, smul_add]⟩
  | succ j ih =>
    intro i hij c b hc ⟨u, f, hcu⟩
    obtain ⟨v, hv⟩ := exists_boundary_eq_nsmul dA dB π₁ π₀ hπ t₀ hπt hker₀
      (show i < p ^ a by omega) (u := u) (w := b - dA f) (by
        rw [← hcomm, nsmul_sub, ← hc, hcu, map_add, map_nsmul, add_sub_cancel_right])
    obtain ⟨s, hs, e, f', hu⟩ := hB (π₁ u) v hv
    obtain ⟨E, hE⟩ := hsurj₂ e
    obtain ⟨F, hF⟩ := hsurj₁ f'
    obtain ⟨x, hx⟩ := hker₁ (g₁ u - s - dA' E - p • F) (by
      rw [map_sub, map_sub, map_sub, map_nsmul, hπ', hE, hF, hgπ, hu]
      abel)
    obtain ⟨w, hw⟩ := hSd _ (hSi i s hs)
    let F' : A₁ := g₁ f + ((t₁ - 1) ^ i) F
    have hgc : g₁ c = ((t₁ - 1) ^ i) s + dA' (((t₂ - 1) ^ i) E) + p • F' +
        ((t₁ - 1) ^ (i + 1)) x := by
      rw [hcu, map_add, map_nsmul, hS', pow_succ, hmul, ← hx,
        show g₁ (((t₁ - 1) ^ i) u) = ((t₁ - 1) ^ i) (g₁ u) from
          DFunLike.congr_fun (hgS.pow_right i).eq u, map_sub, map_sub, map_sub, map_nsmul,
        nsmul_add]
      abel
    obtain ⟨s', hs', e', f'', h⟩ := ih (i + 1) (by omega) (((t₁ - 1) ^ (i + 1)) x)
      (g₀ b - w - dA F') (by
        have h := congrArg dA hgc
        rw [map_add, map_add, map_add, map_nsmul, hdd, add_zero, hgd, hc, map_nsmul, hw] at h
        rw [nsmul_sub, nsmul_sub, h]
        abel)
      ⟨x, 0, by rw [nsmul_zero, add_zero]⟩
    refine ⟨(g₁ ^ j) (((t₁ - 1) ^ i) s) + s', add_mem (hgS' j _ (hSi i s hs)) hs',
      (g₂ ^ j) (((t₂ - 1) ^ i) E) + e', (g₁ ^ j) F' + f'', ?_⟩
    rw [pow_succ, hmul, hgc, map_add, map_add, map_add, map_add, map_nsmul, hgd'', h, nsmul_add]
    abel

include hdd hπ' hπ htd' htd hπt ht₁ hsurj₂ hsurj₁ hker₁ hker₀ in
/-- **Lifting.**  If `g` kills the coinvariant cycles modulo `p` of degree one, up to boundaries
and multiples of `p`, then a chain of degree two whose image is a cycle modulo `p` becomes, after
`g ^ (p ^ a)` and without change of its image, a cycle modulo `p`. -/
theorem exists_lift_cycle_mod (g₂ : AddMonoid.End A₂) (g₁ : AddMonoid.End A₁)
    (gB : AddMonoid.End B₁) (hgd' : ∀ x, dA' (g₂ x) = g₁ (dA' x))
    (hgπ : ∀ x, π₁ (g₁ x) = gB (π₁ x)) (hgt : ∀ x, g₁ (t₁ x) = t₁ (g₁ x))
    (hπt₂ : ∀ x, π₂ (t₂ x) = π₂ x) (hgπ₂ : ∀ x, π₂ x = 0 → π₂ (g₂ x) = 0)
    (hB : ∀ c b, dB c = p • b → ∃ e f, gB c = dB' e + p • f)
    (u : A₂) (w : B₁) (hu : dB' (π₂ u) = p • w) :
    ∃ (u' : A₂) (w' : A₁), dA' u' = p • w' ∧ π₂ u' = π₂ ((g₂ ^ p ^ a) u) := by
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
  have hgS : Commute g₁ ((t₁ - 1)) := AddMonoidHom.ext fun x =>
    (map_sub g₁ _ _).trans (congrArg (· - _) (hgt x))
  have hgd'' : ∀ (j : ℕ) (x : A₂), dA' ((g₂ ^ j) x) = (g₁ ^ j) (dA' x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ', pow_succ', hmul, hmul, hgd', ih]
  have hπ₂i : ∀ (i : ℕ) (x : A₂), π₂ (((t₂ - 1) ^ (i + 1)) x) = 0 := fun i x => by
    rw [pow_succ', hmul]
    exact (map_sub π₂ _ _).trans (sub_eq_zero.2 (hπt₂ _))
  have hπ₂pow : ∀ (j : ℕ) (x : A₂), π₂ x = 0 → π₂ ((g₂ ^ j) x) = 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => hx
    | succ j ih => intro x hx; rw [pow_succ', hmul]; exact hgπ₂ _ (ih x hx)
  suffices H : ∀ j i : ℕ, i + 1 + j = p ^ a → ∀ u : A₂,
      (∃ x v, dA' u = ((t₁ - 1) ^ (i + 1)) x + p • v) →
        ∃ u' w', dA' u' = p • w' ∧ π₂ u' = π₂ ((g₂ ^ j) u) by
    obtain ⟨W, hW⟩ := hsurj₁ w
    obtain ⟨x, hx⟩ := hker₁ (dA' u - p • W) (by
      rw [map_sub, map_nsmul, hπ', hu, hW, sub_self])
    obtain ⟨q, hq⟩ : ∃ q, p ^ a = q + 1 :=
      ⟨p ^ a - 1, (Nat.succ_pred (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).symm⟩
    obtain ⟨u', w', h, h'⟩ := H q 0 (by omega) u
      ⟨x, W, by rw [Nat.zero_add, pow_one, ← hx, sub_add_cancel]⟩
    refine ⟨g₂ u', g₁ w', by rw [hgd', h, map_nsmul], ?_⟩
    obtain ⟨x', hx'⟩ : ∃ x', u' = (g₂ ^ q) u + x' ∧ π₂ x' = 0 :=
      ⟨u' - (g₂ ^ q) u, (add_sub_cancel _ _).symm, by rw [map_sub, h', sub_self]⟩
    rw [hq, pow_succ', hmul, hx'.1, map_add, map_add, hgπ₂ x' hx'.2, add_zero]
  intro j
  induction j with
  | zero =>
    intro i hi u ⟨x, v, hu⟩
    obtain ⟨y, hy⟩ := exists_sub_one_pow_apply_eq_nsmul t₁ ht₁ x
    exact ⟨u, y + v, by rw [hu, show i + 1 = p ^ a by omega, hy, smul_add], rfl⟩
  | succ j ih =>
    intro i hij u ⟨x, v, hu⟩
    obtain ⟨b, hb⟩ := exists_boundary_eq_nsmul dA dB π₁ π₀ hπ t₀ hπt hker₀
      (show i + 1 < p ^ a by omega) (u := x) (w := -dA v) (by
        have h := congrArg dA hu
        rw [hdd, map_add, hcomm, map_nsmul] at h
        rw [smul_neg, eq_neg_iff_add_eq_zero, ← h])
    obtain ⟨e, f, he⟩ := hB (π₁ x) b hb
    obtain ⟨E, hE⟩ := hsurj₂ e
    obtain ⟨F, hF⟩ := hsurj₁ f
    obtain ⟨x', hx'⟩ := hker₁ (g₁ x - dA' E - p • F) (by
      rw [map_sub, map_sub, map_nsmul, hπ', hE, hF, hgπ, he]
      abel)
    obtain ⟨u', w', h, h'⟩ := ih (i + 1) (by omega) (g₂ u - ((t₂ - 1) ^ (i + 1)) E)
      ⟨x', g₁ v + ((t₁ - 1) ^ (i + 1)) F, by
        rw [map_sub, hgd', hu, map_add, map_nsmul, hS', pow_succ _ (i + 1), hmul, ← hx',
          show g₁ (((t₁ - 1) ^ (i + 1)) x) = ((t₁ - 1) ^ (i + 1)) (g₁ x) from
            DFunLike.congr_fun (hgS.pow_right (i + 1)).eq x, map_sub, map_sub, map_nsmul,
          nsmul_add]
        abel⟩
    refine ⟨u', w', h, ?_⟩
    rw [h', map_sub, map_sub, sub_eq_self.2 ?_, pow_succ, hmul]
    exact hπ₂pow j _ (hπ₂i i E)

end FarTopology.CG
