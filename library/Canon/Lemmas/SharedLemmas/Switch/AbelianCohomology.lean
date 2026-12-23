import Canon.Algebra.QuadraticForm.MulQuadraticForms
import Canon.GroupCohomology.AbelianCohomologyComap
import Canon.Lemmas.AbelianCocycle.Lift
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The theorem of Eilenberg and Mac Lane on abelian cohomology

For an abelian group and the units of an algebraically closed field, the third abelian cohomology
group is the group of quadratic forms.  The proof stays with the official group of abelian
3-cocycles and its coboundaries throughout.

An abelian 3-cocycle whose self-braidings are trivial comes, up to a coboundary, from the quotient
by any one element `g`. First the associator scalars with first entry `g` are removed, with roots
of their products over the cycles of `g`; then the braiding scalars are made to depend on classes
modulo `g` only. So such a cocycle is a coboundary on every finitely generated subgroup. As the
values form an injective abelian group and a relation between coboundary equations has finitely
many terms, it is a coboundary on the whole group.

## Main results

* `SharedLemmas.AbelianCohomology.exists_inflation`: the passage to the quotient by one element.
* `SharedLemmas.AbelianCohomology.mem_mulAbelianCoboundaries₃_iff`: the coboundaries are the cocycles
  with trivial self-braidings.
* `groupCohomology.exists_mulAbelianCohomology₃_mulEquiv_quadraticForms_switched`: the theorem.
-/

universe u w x

namespace SharedLemmas.AbelianCohomology

open groupCohomology Finset

variable {X M : Type*} [CommGroup X] [CommGroup M]

/-- A function that `g` does not change is not changed by the powers of `g`. -/
theorem map_mul_of_mem_zpowers {Y : Type*} {g : X} {f : X → Y} (hf : ∀ x, f (g * x) = f x)
    {h : X} (hh : h ∈ Subgroup.zpowers g) (x : X) : f (h * x) = f x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
  clear hh
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_assoc, ih, hf]
  | pred k ih => rw [zpow_sub_one, mul_assoc, ih, ← hf (g⁻¹ * x), mul_inv_cancel_left]

/-- A function `u` on an abelian group is a quotient `v (g * x) / v x` as soon as its product over
every cycle of `g` is trivial; there is no condition when `g` has infinite order. -/
theorem exists_map_mul_eq (g : X) (u : X → M)
    (hu : ∀ x, ∏ i ∈ range (orderOf g), u (g ^ i * x) = 1) :
    ∃ v : X → M, ∀ x, v (g * x) = v x * u x := by
  let τ : Equiv.Perm (X × M) :=
    ⟨fun p => (g * p.1, p.2 * u p.1), fun p => (g⁻¹ * p.1, p.2 * (u (g⁻¹ * p.1))⁻¹),
      fun p => by simp, fun p => by simp⟩
  have hpow : ∀ (n : ℕ) (p : X × M),
      (τ ^ n) p = (g ^ n * p.1, p.2 * ∏ i ∈ range n, u (g ^ i * p.1)) := fun n p => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, prod_range_succ, pow_succ', mul_assoc g,
        ← mul_assoc p.2]
      rfl
  have hone : τ ^ orderOf g = 1 := Equiv.ext fun p => by simp [hpow, hu, pow_orderOf_eq_one]
  have hτ : ∀ k : ℤ, g ^ k = 1 → τ ^ k = 1 := fun k hk => by
    obtain ⟨m, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.2 hk
    rw [zpow_mul, zpow_natCast, hone, one_zpow]
  have hfst : ∀ (k : ℤ) (p : X × M), ((τ ^ k) p).1 = g ^ k * p.1 := fun k p => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm, zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply, mul_assoc, ← ih]
      rfl
    | pred k ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        mul_assoc, ← ih]
      rfl
  have hrep : ∀ x : X, ∃ k : ℤ, g ^ k * (x : X ⧸ Subgroup.zpowers g).out = x := fun x => by
    obtain ⟨⟨h, k, rfl⟩, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers g) x
    exact ⟨-k, by simp [hh, mul_comm x]⟩
  choose k hk using hrep
  refine ⟨fun x => ((τ ^ k x) ((x : X ⧸ Subgroup.zpowers g).out, 1)).2, fun x => ?_⟩
  have hmk : ((g * x : X) : X ⧸ Subgroup.zpowers g) = x :=
    QuotientGroup.eq.2 ⟨-1, by simp⟩
  have hx := hk x
  have hgx := hk (g * x)
  rw [hmk] at hgx
  have h1 : τ ^ k (g * x) = τ * τ ^ k x := by
    rw [← zpow_one_add, ← mul_inv_eq_one, ← zpow_sub]
    refine hτ _ ?_
    rw [zpow_sub, zpow_one_add, mul_inv_eq_one]
    exact mul_right_cancel (hgx.trans (by rw [mul_assoc, hx]))
  simp only [hmk, h1, Equiv.Perm.mul_apply]
  change _ * u ((τ ^ k x) _).1 = _
  rw [hfst, hx]

variable {ω : X → X → X → M} {c : X → X → M}

/-- After a change by a coboundary the associator scalars with first entry `g` are trivial. -/
theorem exists_gauge_fst (hdiv : ∀ (x : M) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x)
    (h : IsAbelianMulCocycle₃ ω c) {g : X} (hg : c g g = 1) :
    ∃ κ : X → X → M, ∀ x y, ω g x y = κ x y / κ (g * x) y * κ g (x * y) / κ g x := by
  set n := orderOf g
  have hcyc : ∀ f : X → M, ∏ i ∈ range n, f (g ^ (i + 1)) = ∏ i ∈ range n, f (g ^ i) := fun f =>
    mul_right_cancel (b := f 1) <| by
      have h1 := prod_range_succ' (fun i => f (g ^ i)) n
      rw [prod_range_succ, pow_orderOf_eq_one, pow_zero] at h1
      exact h1.symm
  -- the product of the scalars over the cycle of `g`
  let Φ : X → M := fun x => ∏ i ∈ range n, ω g (g ^ i) x
  have hW : ∀ x y, Φ (x * y) = Φ x * ∏ i ∈ range n, ω g (g ^ i * x) y := fun x y => by
    have h1 := prod_congr rfl fun i (_ : i ∈ range n) => h.1 g (g ^ i) x y
    simp only [← pow_succ', prod_mul_distrib, hcyc fun t => ω t x y] at h1
    rw [mul_comm] at h1
    exact mul_right_cancel h1
  have hΦg : Φ g = 1 := by
    have h1 := prod_congr rfl fun i (_ : i ∈ range n) => h.2.1 g (g ^ i) g
    simp only [← pow_succ, prod_mul_distrib, hg, one_mul, hcyc fun t => c g t] at h1
    exact mul_eq_left.1 h1
  have hΦ : ∀ x, Φ (g * x) = Φ x := fun x => by
    rw [hW, hΦg, one_mul]
    simp only [← pow_succ]
    exact hcyc fun t => ω g t x
  -- its root
  obtain ⟨φ, hφ, hφg⟩ : ∃ φ : X → M, (∀ x, φ x ^ n = Φ x) ∧ ∀ x, φ (g * x) = φ x := by
    rcases eq_or_ne n 0 with hn | hn
    · exact ⟨1, fun x => by simp [Φ, hn], fun _ => rfl⟩
    · choose r hr using fun x => hdiv x n hn
      exact ⟨fun x => r (Φ x), fun x => hr _, fun x => congrArg r (hΦ x)⟩
  have hφpow : ∀ (i : ℕ) x, φ (g ^ i * x) = φ x := fun i =>
    map_mul_of_mem_zpowers hφg (Subgroup.npow_mem_zpowers g i)
  choose v hv using fun y => exists_map_mul_eq g (fun x => φ (x * y) / (φ x * ω g x y)) fun x => by
    simp only [mul_assoc, hφpow, prod_div_distrib, prod_mul_distrib, prod_const, card_range]
    rw [hφ, hφ, hW, div_self']
  refine ⟨fun x y => v y x * (φ y / v y g), fun x y => Additive.ofMul.injective ?_⟩
  simp only [hv, ofMul_mul, ofMul_div]
  abel

/-- The braiding scalars are skew when those of every element with itself are trivial. -/
theorem braid_mul_swap (h : IsAbelianMulCocycle₃ ω c) (hd : ∀ a, c a a = 1) (a b : X) :
    c a b * c b a = 1 := by
  simpa [hd] using (h.quad_mul a b).symm

/-- After a change by a coboundary that keeps the associator scalars with first entry `g`, the
braiding scalars do not change under `g` in the first place. -/
theorem exists_gauge_braid (h : IsAbelianMulCocycle₃ ω c) (hd : ∀ a, c a a = 1) {g : X}
    (hω : ∀ x y, ω g x y = 1) :
    ∃ κ : X → X → M, (∀ x y, κ x y / κ (g * x) y * κ g (x * y) / κ g x = 1) ∧
      ∀ x y, c (g * x) y / (κ y (g * x) / κ (g * x) y) = c x y / (κ y x / κ x y) := by
  have hs := braid_mul_swap h hd
  have w1 : ∀ x y z, ω (g * x) y z = ω x y z := fun x y z => by simpa [hω] using h.1 g x y z
  -- the scalars of the powers of `g`
  have wt : ∀ t ∈ Subgroup.zpowers g, ∀ x y, ω t x y = 1 := fun t ht x y => by
    have h1 := map_mul_of_mem_zpowers (f := fun t => ω t x y) (fun t => w1 t x y)
      (Subgroup.mul_mem _ ht (Subgroup.inv_mem _ (Subgroup.mem_zpowers g))) g
    simpa [hω] using h1
  have cg : ∀ t ∈ Subgroup.zpowers g, c t g = 1 := fun t ht => by
    have h1 := map_mul_of_mem_zpowers (f := c g) (fun x => by simpa [hω, hd] using h.2.1 g g x)
      (Subgroup.mul_mem _ ht (Subgroup.inv_mem _ (Subgroup.mem_zpowers g))) g
    rw [inv_mul_cancel_right, hd] at h1
    simpa [h1] using hs t g
  have ct : ∀ t ∈ Subgroup.zpowers g, ∀ x, c t (g * x) = c t x := fun t ht x => by
    simpa [wt t ht, hω, cg t ht] using h.2.1 t g x
  have cm : ∀ t ∈ Subgroup.zpowers g, ∀ x y, c (t * x) y = ω y t x * c t y * c x y :=
    fun t ht x y => by
      have h1 := h.2.2 t x y
      rwa [wt t ht, wt t ht, inv_one, mul_one, mul_one, inv_mul_eq_iff_eq_mul, ← mul_assoc] at h1
  -- representatives of the classes modulo `g`
  let r : X → X := fun x => (x : X ⧸ Subgroup.zpowers g).out
  have hr : ∀ x, r (g * x) = r x := fun x =>
    congrArg Quotient.out (QuotientGroup.eq.2 ⟨-1, by simp⟩ :
      ((g * x : X) : X ⧸ Subgroup.zpowers g) = x)
  have hp : ∀ x, x / r x ∈ Subgroup.zpowers g := fun x => by
    rw [div_eq_mul_inv, mul_comm]
    exact QuotientGroup.eq.1 (Quotient.out_eq _)
  refine ⟨fun x y => ω x (y / r y) (r y) * c (y / r y) x, fun x y => ?_, fun x y => ?_⟩
  · simp [w1, ct _ (hp _), hω, cg _ (hp _)]
  · have h1 := cm _ (hp x) (r x) y
    have h2 := cm _ (hp (g * x)) (r (g * x)) y
    simp only [div_mul_cancel] at h1 h2
    simp only [w1, ct _ (hp _), h1, h2, hr]
    simp

/-- An abelian 3-cocycle with trivial self-braidings comes from the quotient by `g` when its
associator scalars with first entry `g` are trivial and its braiding scalars do not change under
`g` in the first place. -/
theorem exists_comap_eq (ζ : mulAbelianCocycles₃ X M) (hd : ∀ a, ζ.1.2 a a = 1) {g : X}
    (hω : ∀ x y, ζ.1.1 g x y = 1) (hc : ∀ x y, ζ.1.2 (g * x) y = ζ.1.2 x y) :
    ∃ ζ' : mulAbelianCocycles₃ (X ⧸ Subgroup.zpowers g) M,
      mulAbelianCocycles₃.comap (QuotientGroup.mk' _) ζ' = ζ := by
  obtain ⟨⟨ω, c⟩, h⟩ := ζ
  change IsAbelianMulCocycle₃ ω c at h
  dsimp only at hd hω hc
  have hs := braid_mul_swap h hd
  have hc' : ∀ x y, c x (g * y) = c x y := fun x y =>
    mul_right_cancel ((hs _ _).trans (by rw [hc, hs]))
  have w1 : ∀ x y z, ω (g * x) y z = ω x y z := fun x y z => by
    simpa [hω] using h.1 g x y z
  have m1 : ∀ x y, ω x g y = c x g := fun x y => by
    simpa [hω, hc'] using h.2.1 x g y
  have w2 : ∀ x y z, ω x (g * y) z = ω x y z := fun x y z => by
    have h1 := h.1 x g y z
    rw [m1, m1, hω, mul_one, mul_comm x g, w1, mul_comm] at h1
    exact (mul_left_cancel h1).symm
  have w3 : ∀ x y z, ω x y (g * z) = ω x y z := fun x y z => by
    have h1 := h.1 x y g z
    have h2 := h.2.1 g x y
    rw [m1, m1, mul_comm y g, w2] at h1
    rw [m1, hω, mul_one, mul_assoc, hs, mul_one] at h2
    refine mul_left_cancel (h1.trans ?_)
    rw [← mul_one (ω x y g), ← hs g (x * y), ← mul_assoc, h2, mul_right_comm _ _ (ω x y z),
      mul_right_comm, mul_right_comm (c g y), hs, one_mul, mul_comm]
  let π := QuotientGroup.mk' (Subgroup.zpowers g)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have out : ∀ f : X → M, (∀ x, f (g * x) = f x) → ∀ x, f (π x).out = f x := fun f hf x => by
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers g) x
    exact (congrArg f (ht.trans (mul_comm _ _))).trans (map_mul_of_mem_zpowers hf t.2 x)
  have e3 : ∀ x y z, ω (π x).out (π y).out (π z).out = ω x y z := fun x y z =>
    (out (fun x => ω x _ _) (fun x => w1 x _ _) x).trans
      ((out (fun y => ω x y _) (fun y => w2 x y _) y).trans (out _ (w3 x y) z))
  have e2 : ∀ x y, c (π x).out (π y).out = c x y := fun x y =>
    (out (fun x => c x _) (fun x => hc x _) x).trans (out _ (hc' x) y)
  refine ⟨⟨(fun a b d => ω a.out b.out d.out, fun a b => c a.out b.out),
    hπ.forall.2 fun a => hπ.forall.2 fun b => hπ.forall.2 fun d => hπ.forall.2 fun e => ?_,
    hπ.forall.2 fun a => hπ.forall.2 fun b => hπ.forall.2 fun d => ?_,
    hπ.forall.2 fun a => hπ.forall.2 fun b => hπ.forall.2 fun d => ?_⟩,
    Subtype.ext (Prod.ext (funext fun x => funext fun y => funext (e3 x y))
      (funext fun x => funext (e2 x)))⟩
  · simpa only [← map_mul, e3] using h.1 a b d e
  · simpa only [← map_mul, e3, e2] using h.2.1 a b d
  · simpa only [← map_mul, e3, e2] using h.2.2 a b d

/-- A change by a coboundary does not change the braiding of an element with itself. -/
theorem diag_div_coboundary (ζ : mulAbelianCocycles₃ X M) (κ : X → X → M) (a : X) :
    (ζ / mulAbelianCoboundary₃ κ).1.2 a a = ζ.1.2 a a := by
  change ζ.1.2 a a / (κ a a / κ a a) = _
  rw [div_self', div_one]

/-- An abelian 3-cocycle with trivial self-braidings and divisible values comes, up to a
coboundary, from the quotient by any one element. -/
theorem exists_inflation (hdiv : ∀ (x : M) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x)
    (ζ : mulAbelianCocycles₃ X M) (hd : ∀ a, ζ.1.2 a a = 1) (g : X) :
    ∃ (κ : X → X → M) (ζ' : mulAbelianCocycles₃ (X ⧸ Subgroup.zpowers g) M),
      (∀ a, ζ'.1.2 a a = 1) ∧
        mulAbelianCocycles₃.comap (QuotientGroup.mk' _) ζ' = ζ / mulAbelianCoboundary₃ κ := by
  obtain ⟨κ₁, h₁⟩ := exists_gauge_fst hdiv ζ.2 (hd g)
  have w₁ : ∀ x y, (ζ / mulAbelianCoboundary₃ κ₁).1.1 g x y = 1 := fun x y => div_eq_one.2 (h₁ x y)
  have d₁ : ∀ a, (ζ / mulAbelianCoboundary₃ κ₁).1.2 a a = 1 := fun a => by
    rw [diag_div_coboundary, hd]
  obtain ⟨κ₂, h₂, h₂'⟩ := exists_gauge_braid (ζ / mulAbelianCoboundary₃ κ₁).2 d₁ w₁
  obtain ⟨ζ', h'⟩ := exists_comap_eq (ζ / mulAbelianCoboundary₃ κ₁ / mulAbelianCoboundary₃ κ₂)
    (fun a => by rw [diag_div_coboundary, d₁]) (g := g)
    (fun x y => (congrArg₂ (· / ·) (w₁ x y) (h₂ x y)).trans (div_one _)) h₂'
  refine ⟨κ₁ * κ₂, ζ', (QuotientGroup.mk'_surjective _).forall.2 fun a => ?_, ?_⟩
  · refine (congrArg (fun z => z.1.2 a a) h').trans ?_
    rw [diag_div_coboundary, d₁]
  · rw [h', map_mul, div_mul_eq_div_div]

/-- An abelian 3-cocycle with trivial self-braidings and divisible values is a coboundary on every
finitely generated subgroup. -/
theorem exists_coboundary_closure (hdiv : ∀ (x : M) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x) (n : ℕ) :
    ∀ {X : Type u} [CommGroup X] (s : Fin n → X) (ζ : mulAbelianCocycles₃ X M),
      (∀ a, ζ.1.2 a a = 1) → ∃ κ : X → X → M,
        ∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s),
          (∀ d ∈ Subgroup.closure (Set.range s), (ζ / mulAbelianCoboundary₃ κ).1.1 a b d = 1) ∧
            (ζ / mulAbelianCoboundary₃ κ).1.2 a b = 1 := by
  induction n with
  | zero =>
    intro X _ s ζ hd
    refine ⟨1, ?_⟩
    have h1 : ∀ a ∈ Subgroup.closure (Set.range s), a = 1 := fun a ha => by simpa using ha
    intro a ha b hb
    rw [map_one, div_one, h1 a ha, h1 b hb]
    exact ⟨fun d hd => by rw [h1 d hd]; exact ζ.2.1.map_one_one_one, hd 1⟩
  | succ n ih =>
    intro X _ s ζ hd
    obtain ⟨κ₁, ζ', hd', h'⟩ := exists_inflation hdiv ζ hd (s 0)
    let π := QuotientGroup.mk' (Subgroup.zpowers (s 0))
    obtain ⟨κ₂, h₂⟩ := ih (fun i => π (s i.succ)) ζ' hd'
    have hs : Subgroup.closure (Set.range s) ≤
        (Subgroup.closure (Set.range fun i : Fin n => π (s i.succ))).comap π := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => Subgroup.subset_closure ⟨i, rfl⟩) i
      have h0 : π (s 0) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
      exact Subgroup.mem_comap.2 (h0 ▸ one_mem _)
    refine ⟨κ₁ * fun a b => κ₂ (π a) (π b), fun a ha b hb => ?_⟩
    rw [map_mul, ← div_div, ← h']
    exact ⟨fun d hd => (h₂ _ (hs ha) _ (hs hb)).1 _ (hs hd), (h₂ _ (hs ha) _ (hs hb)).2⟩

/-- For divisible values a homomorphism that vanishes on the kernel of another one factors through
it. -/
theorem exists_comp_eq {A B N : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup N]
    [DivisibleBy N ℤ] (p : A →+ B) (f : A →+ N) (h : p.ker ≤ f.ker) :
    ∃ g : B →+ N, ∀ a, g (p a) = f a := by
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible N).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift p) (QuotientAddGroup.kerLift_injective p)
    (QuotientAddGroup.lift p.ker f h)
  exact ⟨g, fun a => DFunLike.congr_fun hg (QuotientAddGroup.mk a)⟩

/-- **Abelian 3-cocycles with trivial self-braidings and divisible values are coboundaries.** -/
theorem mem_mulAbelianCoboundaries₃_iff
    (hdiv : ∀ (x : M) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x) (ζ : mulAbelianCocycles₃ X M) :
    ζ ∈ mulAbelianCoboundaries₃ X M ↔ ∀ a, ζ.1.2 a a = 1 := by
  refine ⟨?_, fun hd => ?_⟩
  · rintro ⟨κ, rfl⟩ a
    exact div_self' _
  have hnat : ∀ {n : ℕ}, n ≠ 0 → Function.Surjective fun x : Additive M => n • x := fun hn x =>
    let ⟨y, hy⟩ := hdiv x.toMul _ hn
    ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  let : DivisibleBy (Additive M) ℕ := divisibleByOfSMulRightSurj _ _ hnat
  let : DivisibleBy (Additive M) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  -- the coboundary as a homomorphism of free abelian groups
  let e : X → X → (X × X →₀ ℤ) := fun a b => Finsupp.single (a, b) 1
  let b : (X × X × X) ⊕ (X × X) → (X × X →₀ ℤ) :=
    Sum.elim (fun t => e t.2.1 t.2.2 - e (t.1 * t.2.1) t.2.2 + e t.1 (t.2.1 * t.2.2) - e t.1 t.2.1)
      fun t => e t.2 t.1 - e t.1 t.2
  let v : (X × X × X) ⊕ (X × X) → Additive M :=
    Sum.elim (fun t => .ofMul (ζ.1.1 t.1 t.2.1 t.2.2)) fun t => .ofMul (ζ.1.2 t.1 t.2)
  obtain ⟨g, hg⟩ := exists_comp_eq (Finsupp.linearCombination ℤ b).toAddMonoidHom
    (Finsupp.linearCombination ℤ v).toAddMonoidHom fun t ht => by
      let co : (X × X × X) ⊕ (X × X) → Set X :=
        Sum.elim (fun t => {t.1, t.2.1, t.2.2}) fun t => {t.1, t.2}
      obtain ⟨n, s, -, hs⟩ := (t.support.finite_toSet.biUnion (t := co) fun i _ => by
        cases i <;> simp [co]).fin_param
      obtain ⟨κ, hκ⟩ := exists_coboundary_closure hdiv n s ζ hd
      let k : (X × X →₀ ℤ) →ₗ[ℤ] Additive M :=
        Finsupp.linearCombination ℤ fun t => .ofMul (κ t.1 t.2)
      have hk : ∀ i ∈ t.support, v i = k (b i) := fun i hi => by
        have hmem : ∀ x ∈ co i, x ∈ Subgroup.closure (Set.range s) := fun x hx =>
          Subgroup.subset_closure (hs ▸ Set.mem_biUnion hi hx)
        rcases i with ⟨a, d, f⟩ | ⟨a, d⟩
        · have h1 := (hκ a (hmem a (by simp [co])) d (hmem d (by simp [co]))).1 f
            (hmem f (by simp [co]))
          have h2 := congrArg Additive.ofMul (div_eq_one.1 h1)
          simpa [v, b, e, k, mulAbelianCoboundary₃] using h2
        · have h1 := (hκ a (hmem a (by simp [co])) d (hmem d (by simp [co]))).2
          have h2 := congrArg Additive.ofMul (div_eq_one.1 h1)
          simpa [v, b, e, k, mulAbelianCoboundary₃] using h2
      have h3 := congrArg k ht
      simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, map_zsmul, map_zero] at h3
      change Finsupp.linearCombination ℤ v t = 0
      rw [Finsupp.linearCombination_apply, Finsupp.sum, ← h3]
      exact sum_congr rfl fun i hi => by rw [hk i hi]
  refine ⟨fun a b => (g (e a b)).toMul, Subtype.ext (Prod.ext (funext fun a => funext fun d =>
    funext fun f => ?_) (funext fun a => funext fun d => ?_))⟩
  · have h1 : g (e d f) - g (e (a * d) f) + g (e a (d * f)) - g (e a d) =
        .ofMul (ζ.1.1 a d f) := by
      simpa [b, v] using hg (Finsupp.single (.inl (a, d, f)) 1)
    exact congrArg Additive.toMul h1
  · have h1 : g (e d a) - g (e a d) = .ofMul (ζ.1.2 a d) := by
      simpa [b, v] using hg (Finsupp.single (.inr (a, d)) 1)
    exact congrArg Additive.toMul h1

end SharedLemmas.AbelianCohomology

namespace groupCohomology

open SharedLemmas.AbelianCohomology

/-- Eilenberg–Mac Lane: for an abelian group `A` and an algebraically closed field `k`, the map
sending the class of an abelian 3-cocycle `(ω, c)` to the function `a ↦ c a a` is an isomorphism
from `H³_ab(A, kˣ)` onto the group of quadratic forms on `A` with values in `kˣ`. -/
theorem exists_mulAbelianCohomology₃_mulEquiv_quadraticForms_switched (k : Type w) [Field k]
    [IsAlgClosed k] (A : Type x) [CommGroup A] :
    ∃ e : mulAbelianCohomology₃ A kˣ ≃* mulQuadraticForms A kˣ,
      ∀ (ζ : mulAbelianCocycles₃ A kˣ) (a : A),
        (e (QuotientGroup.mk ζ)).1 a = ζ.1.2 a a := by
  have hdiv : ∀ (x : kˣ) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x := fun x n hn => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.pos_of_ne_zero hn)
    exact ⟨.mk0 y fun h => x.ne_zero (by rw [← hy, h, zero_pow hn]), Units.ext hy⟩
  let f : mulAbelianCocycles₃ A kˣ →* mulQuadraticForms A kˣ :=
    { toFun := fun ζ => ⟨fun a => ζ.1.2 a a, ζ.2.quad_inv, fun a b d => by
        have hq : ∀ x y, ζ.1.2 (x * y) (x * y) / (ζ.1.2 x x * ζ.1.2 y y) =
            ζ.1.2 x y * ζ.1.2 y x := fun x y => by
          rw [ζ.2.quad_mul, mul_assoc (ζ.1.2 x y * ζ.1.2 y x), mul_div_assoc, div_self', mul_one]
        rw [hq, hq, hq, ζ.2.pairing_mul_left]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker : f.ker = mulAbelianCoboundaries₃ A kˣ := Subgroup.ext fun ζ => by
    rw [MonoidHom.mem_ker, mem_mulAbelianCoboundaries₃_iff hdiv, Subtype.ext_iff, funext_iff]
    rfl
  have hsurj : Function.Surjective f := fun q => by
    obtain ⟨ω, c, h, hc⟩ := exists_isAbelianMulCocycle₃_diag_eq hdiv q.1 q.2.1 q.2.2
    exact ⟨⟨(ω, c), h⟩, Subtype.ext (funext hc)⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj), fun _ _ => rfl⟩

end groupCohomology
