import Canon.Lemmas.QHolonomic.Growth

/-!
# Summation lowers the growth exponent

Let `F` be a function on the lattice `Option ι → ℤ` whose spaces of shifts grow at most like
`(m + 1) ^ (d + 1)` (`HasGrowth v (d + 1) F`) and which has finite support in the variable
`none` for every value of the other variables. Then the sum of `F` over the variable `none`, a
function on `ι → ℤ`, has growth exponent `d`. Iterating over a block of variables gives the same
for sums over `κ → ℤ` of functions on `ι ⊕ κ → ℤ`.

The proof is a dimension count. Summation maps the span `U_m` of the shifts of `F` that do not
multiply by the summed variable onto the span `S_m` of the shifts of the sum. It kills
`(T - 1) U_m ≤ U_(m+1)`, where `T` is the shift of the summed variable, and `T - 1` is injective
on functions with finite support in that variable. Hence `dim S_(m+1) + dim U_m ≤ dim U_(m+1)`,
and since `S_m` increases with `m`, adding these inequalities from `m + 1` to `2 m` bounds
`m * dim S_(m+1)` by `dim U_(2m)`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset

noncomputable section

namespace QHolonomic

variable {K : Type*} [Field K] {ι : Type*}

/-- The lattice point of `Option ι → ℤ` with entry `k` at `none` and the entries of `x` at the
other places. -/
def consOpt (k : ℤ) (x : ι → ℤ) : Option ι → ℤ := fun o => o.elim k x

@[simp]
theorem consOpt_none (k : ℤ) (x : ι → ℤ) : consOpt k x none = k := rfl

@[simp]
theorem consOpt_some (k : ℤ) (x : ι → ℤ) (i : ι) : consOpt k x (some i) = x i := rfl

/-- Adding two extended lattice points adds the two parts. -/
theorem consOpt_add (k k' : ℤ) (x x' : ι → ℤ) :
    consOpt k x + consOpt k' x' = consOpt (k + k') (x + x') := by
  funext o
  cases o <;> rfl

/-- Every lattice point of `Option ι → ℤ` is the extension of its restriction by its entry at
`none`. -/
theorem consOpt_eta (y : Option ι → ℤ) : consOpt (y none) (fun i => y (some i)) = y := by
  funext o
  cases o <;> rfl

/-- The character of `Option ι → ℤ` with exponent `0` at `none` does not see the entry at
`none`. -/
theorem qchar_consOpt [Fintype ι] (v : Kˣ) (a x : ι → ℤ) (k : ℤ) :
    qchar v (consOpt 0 a) (consOpt k x) = qchar v a x := by
  simp [qchar, Fintype.sum_option]

/-- An extended lattice point lies in the box of size `N` when both parts do. -/
theorem consOpt_mem_box [Fintype ι] [DecidableEq ι] {N : ℕ} {k : ℤ} {x : ι → ℤ} :
    consOpt k x ∈ box (Option ι) N ↔ |k| ≤ N ∧ x ∈ box ι N := by
  simp [mem_box, Option.forall]

/-- The functions on `Option ι → ℤ` that have finite support in the variable `none` for every
value of the other variables, as a subspace. -/
def finSuppOpt (K : Type*) [Field K] (ι : Type*) : Submodule K ((Option ι → ℤ) → K) where
  carrier := {G | ∀ x : ι → ℤ, (Function.support fun k : ℤ => G (consOpt k x)).Finite}
  add_mem' := by
    intro G G' hG hG' x
    exact ((hG x).union (hG' x)).subset (Function.support_add _ _)
  zero_mem' := by
    intro x
    simp
  smul_mem' := by
    intro c G hG x
    refine (hG x).subset ?_
    intro k hk
    simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
      not_or] at hk ⊢
    exact hk.2

/-- Summation over the variable `none`, as a linear map on the functions with finite support in
that variable. -/
def sumOptL (K : Type*) [Field K] (ι : Type*) : finSuppOpt K ι →ₗ[K] ((ι → ℤ) → K) where
  toFun G x := ∑ᶠ k : ℤ, G.1 (consOpt k x)
  map_add' G G' := by
    funext x
    exact finsum_add_distrib (G.2 x) (G'.2 x)
  map_smul' c G := by
    funext x
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact (mul_finsum _ c).symm

theorem sumOptL_apply (G : finSuppOpt K ι) (x : ι → ℤ) :
    sumOptL K ι G x = ∑ᶠ k : ℤ, G.1 (consOpt k x) := rfl

/-- The difference operator in the variable `none`: `G ↦ G (· + e) - G` with `e` the unit vector
at `none`. -/
def diffOpt (K : Type*) [Field K] (ι : Type*) :
    ((Option ι → ℤ) → K) →ₗ[K] ((Option ι → ℤ) → K) where
  toFun G y := G (y + consOpt 1 0) - G y
  map_add' G G' := by
    funext y
    simp only [Pi.add_apply]
    ring
  map_smul' c G := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem diffOpt_apply (G : (Option ι → ℤ) → K) (y : Option ι → ℤ) :
    diffOpt K ι G y = G (y + consOpt 1 0) - G y := rfl

/-- The difference operator preserves finiteness of the support in the variable `none`. -/
theorem diffOpt_mem_finSuppOpt {G : (Option ι → ℤ) → K} (hG : G ∈ finSuppOpt K ι) :
    diffOpt K ι G ∈ finSuppOpt K ι := by
  intro x
  have h1 : (Function.support fun k : ℤ => G (consOpt (k + 1) x)).Finite := by
    have := (hG x).preimage (f := fun k : ℤ => k + 1) (fun a _ b _ h => by simpa using h)
    exact this
  refine (h1.union (hG x)).subset ?_
  intro k hk
  simp only [Function.mem_support, diffOpt_apply, consOpt_add, add_zero, ne_eq] at hk
  by_contra hcon
  simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hcon
  rw [hcon.1, hcon.2, sub_zero] at hk
  exact hk rfl

/-- The difference operator in the variable `none` is injective on the functions with finite
support in that variable. -/
theorem eq_zero_of_diffOpt_eq_zero {G : (Option ι → ℤ) → K} (hG : G ∈ finSuppOpt K ι)
    (h : diffOpt K ι G = 0) : G = 0 := by
  funext y
  rw [← consOpt_eta y]
  set x : ι → ℤ := fun i => y (some i)
  have hstep : ∀ k : ℤ, G (consOpt (k + 1) x) = G (consOpt k x) := by
    intro k
    have := congrFun h (consOpt k x)
    simp only [diffOpt_apply, consOpt_add, add_zero, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  have hconst : ∀ k : ℤ, G (consOpt k x) = G (consOpt 0 x) := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
    | pred n ih =>
      have := hstep (-(n : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  by_contra hne
  have hne' : G (consOpt 0 x) ≠ 0 := by
    rw [← hconst (y none)]
    exact hne
  have huniv : (Function.support fun k : ℤ => G (consOpt k x)) = Set.univ := by
    ext k
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    rw [hconst k]
    exact hne'
  have := hG x
  rw [huniv] at this
  exact Set.infinite_univ this

/-- Summation over the variable `none` kills the differences in that variable. -/
theorem sumOptL_diffOpt {G : (Option ι → ℤ) → K} (hG : G ∈ finSuppOpt K ι) :
    sumOptL K ι ⟨diffOpt K ι G, diffOpt_mem_finSuppOpt hG⟩ = 0 := by
  funext x
  have h1 : (Function.support fun k : ℤ => G (consOpt (k + 1) x)).Finite := by
    have := (hG x).preimage (f := fun k : ℤ => k + 1) (fun a _ b _ h => by simpa using h)
    exact this
  simp only [sumOptL_apply, diffOpt_apply, consOpt_add, add_zero, Pi.zero_apply]
  rw [finsum_sub_distrib h1 (hG x)]
  have h2 : (∑ᶠ k : ℤ, G (consOpt (k + 1) x)) = ∑ᶠ k : ℤ, G (consOpt k x) :=
    finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k : ℤ => G (consOpt k x))
  rw [h2, sub_self]

/-- An averaging bound: if `s` is monotone, `s (m + 1) + u m ≤ u (m + 1)` for all `m` and
`u m ≤ C * (m + 1) ^ (d + 1)`, then `s m ≤ C * 3 ^ (d + 1) * (m + 1) ^ d`. -/
theorem growth_of_telescope {s u : ℕ → ℕ} {C d : ℕ} (hs : Monotone s)
    (hsu : ∀ m, s (m + 1) + u m ≤ u (m + 1)) (hu : ∀ m, u m ≤ C * (m + 1) ^ (d + 1)) (m : ℕ) :
    s m ≤ C * 3 ^ (d + 1) * (m + 1) ^ d := by
  -- telescoping: `n * s (T + 1) + u T ≤ u (T + n)`
  have htel : ∀ T n : ℕ, n * s (T + 1) + u T ≤ u (T + n) := by
    intro T n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hsu (T + n)
      have h2 : s (T + 1) ≤ s (T + n + 1) := hs (by omega)
      have h3 : (n + 1) * s (T + 1) = n * s (T + 1) + s (T + 1) := by ring
      rw [h3, ← add_assoc T n 1]
      omega
  -- the bound at `T + 1` for `T ≥ 1`
  have hkey : ∀ T : ℕ, 1 ≤ T → s (T + 1) ≤ C * 3 ^ (d + 1) * T ^ d := by
    intro T hT
    have h1 := htel T T
    have h2 := hu (T + T)
    have h3 : T * s (T + 1) ≤ C * (T + T + 1) ^ (d + 1) := by omega
    have h4 : (T + T + 1) ^ (d + 1) ≤ (3 * T) ^ (d + 1) := Nat.pow_le_pow_left (by omega) _
    have h5 : T * s (T + 1) ≤ T * (C * 3 ^ (d + 1) * T ^ d) := by
      calc T * s (T + 1) ≤ C * (T + T + 1) ^ (d + 1) := h3
        _ ≤ C * (3 * T) ^ (d + 1) := Nat.mul_le_mul_left _ h4
        _ = T * (C * 3 ^ (d + 1) * T ^ d) := by rw [mul_pow, pow_succ T d]; ring
    exact Nat.le_of_mul_le_mul_left h5 hT
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h1 : s m ≤ s 2 := hs (by omega)
    have h2 := hkey 1 le_rfl
    have h3 : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    calc s m ≤ s 2 := h1
      _ ≤ C * 3 ^ (d + 1) * 1 ^ d := h2
      _ = C * 3 ^ (d + 1) * 1 := by rw [one_pow]
      _ ≤ C * 3 ^ (d + 1) * (m + 1) ^ d := Nat.mul_le_mul_left _ h3
  · obtain ⟨T, rfl⟩ : ∃ T, m = T + 1 := ⟨m - 1, by omega⟩
    have h2 := hkey T (by omega)
    have h3 : T ^ d ≤ (T + 1 + 1) ^ d := Nat.pow_le_pow_left (by omega) _
    exact h2.trans (Nat.mul_le_mul_left _ h3)

/-- A dimension count: let `L` be a linear map defined on a subspace `P`, and `D` an
endomorphism that maps a subspace `U` into a finite-dimensional subspace `U'` of `P`, is
injective on `U`, and whose values on `U` are killed by `L`. Then the dimension of the image of
`U'` under `L` plus the dimension of `U` is at most the dimension of `U'`. -/
theorem finrank_map_add_finrank_le {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (P : Submodule K V) (L : P →ₗ[K] W) (D : V →ₗ[K] V) {U U' : Submodule K V}
    [FiniteDimensional K U'] (hU' : U' ≤ P) (hD : ∀ g ∈ U, D g ∈ U')
    (hinj : ∀ g ∈ U, D g = 0 → g = 0)
    (hL : ∀ g (hg : g ∈ U), L ⟨D g, hU' (hD g hg)⟩ = 0) :
    Module.finrank K (Submodule.map L (Submodule.comap P.subtype U')) + Module.finrank K U ≤
      Module.finrank K U' := by
  -- the restriction of `L` to `U'`
  let Lr : U' →ₗ[K] W := L.comp (Submodule.inclusion hU')
  have hrange : LinearMap.range Lr = Submodule.map L (Submodule.comap P.subtype U') := by
    ext w
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨Submodule.inclusion hU' g, g.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.1, hp⟩, rfl⟩
  -- `D` maps `U` injectively into the kernel of the restriction
  let Dr : U →ₗ[K] LinearMap.ker Lr :=
    { toFun := fun g => ⟨⟨D g.1, hD g.1 g.2⟩, by
        rw [LinearMap.mem_ker]
        exact hL g.1 g.2⟩
      map_add' := by
        intro g g'
        ext
        simp
      map_smul' := by
        intro c g
        ext
        simp }
  have hDr : Function.Injective Dr := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have h1 : D g.1 = 0 := by
      have := congrArg (fun z : LinearMap.ker Lr => (z.1.1 : V)) hg
      exact this
    exact Subtype.ext (hinj g.1 g.2 h1)
  have h1 : Module.finrank K U ≤ Module.finrank K (LinearMap.ker Lr) :=
    LinearMap.finrank_le_finrank_of_injective hDr
  have h2 := LinearMap.finrank_range_add_finrank_ker Lr
  rw [hrange] at h2
  omega

section Fintype

variable [Fintype ι] [DecidableEq ι]

/-- The generators of the spaces of shifts of `F` that do not multiply by the variable `none`:
`y ↦ v ^ (a ⬝ x) * F (y + b)`, where `x` is `y` without its entry at `none`. -/
def partialShift (v : Kˣ) (F : (Option ι → ℤ) → K) (a : ι → ℤ) (b : Option ι → ℤ) :
    (Option ι → ℤ) → K :=
  fun y => qchar v a (fun i => y (some i)) * F (y + b)

/-- The span of the shifts of `F` by the box of size `m` that do not multiply by the variable
`none`. -/
def partialShiftSpan (v : Kˣ) (m : ℕ) (F : (Option ι → ℤ) → K) :
    Submodule K ((Option ι → ℤ) → K) :=
  Submodule.span K
    {g | ∃ (a : ι → ℤ) (b : Option ι → ℤ), a ∈ box ι m ∧ b ∈ box (Option ι) m ∧
      g = partialShift v F a b}

theorem partialShift_mem_partialShiftSpan (v : Kˣ) {m : ℕ} (F : (Option ι → ℤ) → K)
    {a : ι → ℤ} {b : Option ι → ℤ} (ha : a ∈ box ι m) (hb : b ∈ box (Option ι) m) :
    partialShift v F a b ∈ partialShiftSpan v m F :=
  Submodule.subset_span ⟨a, b, ha, hb, rfl⟩

/-- The spaces of shifts are finite-dimensional. -/
theorem finiteDimensional_shiftSpan {κ : Type*} [Fintype κ] [DecidableEq κ] (v : Kˣ) (m : ℕ)
    (F : (κ → ℤ) → K) : FiniteDimensional K (shiftSpan v m F) := by
  refine FiniteDimensional.span_of_finite K ?_
  refine ((box κ m ×ˢ box κ m : Finset _).finite_toSet.image
    (fun p : (κ → ℤ) × (κ → ℤ) => fun x => qchar v p.1 x * F (x + p.2))).subset ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨(a, b), by simp [ha, hb], rfl⟩

/-- The spaces of shifts increase with the size of the box. -/
theorem shiftSpan_mono {κ : Type*} [Fintype κ] [DecidableEq κ] (v : Kˣ) {m m' : ℕ} (h : m ≤ m')
    (F : (κ → ℤ) → K) : shiftSpan v m F ≤ shiftSpan v m' F := by
  refine Submodule.span_mono ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, box_mono h ha, box_mono h hb, rfl⟩

/-- The partial spaces of shifts lie in the full ones. -/
theorem partialShiftSpan_le_shiftSpan (v : Kˣ) (m : ℕ) (F : (Option ι → ℤ) → K) :
    partialShiftSpan v m F ≤ shiftSpan v m F := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  refine Submodule.subset_span ⟨consOpt 0 a, b, ?_, hb, ?_⟩
  · rw [consOpt_mem_box]
    exact ⟨by simp, ha⟩
  · funext y
    simp only [partialShift]
    congr 1
    conv_rhs => rw [← consOpt_eta y]
    rw [qchar_consOpt]

theorem finiteDimensional_partialShiftSpan (v : Kˣ) (m : ℕ) (F : (Option ι → ℤ) → K) :
    FiniteDimensional K (partialShiftSpan v m F) :=
  haveI := finiteDimensional_shiftSpan v m F
  Submodule.finiteDimensional_of_le (partialShiftSpan_le_shiftSpan v m F)

omit [DecidableEq ι] in
/-- A partial shift of a function with finite support in the variable `none` has finite support
in that variable. -/
theorem partialShift_mem_finSuppOpt (v : Kˣ) {F : (Option ι → ℤ) → K}
    (hF : F ∈ finSuppOpt K ι) (a : ι → ℤ) (b : Option ι → ℤ) :
    partialShift v F a b ∈ finSuppOpt K ι := by
  intro x
  have h1 := (hF (x + fun i => b (some i))).preimage (f := fun k : ℤ => k + b none)
    (fun a _ b _ h => by simpa using h)
  refine h1.subset ?_
  intro k hk
  simp only [Function.mem_support, partialShift, ne_eq, mul_eq_zero, not_or] at hk
  simp only [Set.mem_preimage, Function.mem_support, ne_eq]
  have h2 : consOpt k x + b = consOpt (k + b none) (x + fun i => b (some i)) := by
    conv_lhs => rw [← consOpt_eta b, consOpt_add]
  rw [← h2]
  exact hk.2

theorem partialShiftSpan_le_finSuppOpt (v : Kˣ) (m : ℕ) {F : (Option ι → ℤ) → K}
    (hF : F ∈ finSuppOpt K ι) : partialShiftSpan v m F ≤ finSuppOpt K ι := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, -, -, rfl⟩
  exact partialShift_mem_finSuppOpt v hF a b

/-- The sum of `F` over the variable `none`. -/
def sumOpt (F : (Option ι → ℤ) → K) : (ι → ℤ) → K :=
  fun x => ∑ᶠ k : ℤ, F (consOpt k x)

omit [Fintype ι] [DecidableEq ι] in
theorem sumOpt_apply (F : (Option ι → ℤ) → K) (x : ι → ℤ) :
    sumOpt F x = ∑ᶠ k : ℤ, F (consOpt k x) := rfl

omit [DecidableEq ι] in
/-- Summation over the variable `none` sends a partial shift of `F` to the corresponding shift
of the sum of `F`. -/
theorem sumOptL_partialShift (v : Kˣ) {F : (Option ι → ℤ) → K} (hF : F ∈ finSuppOpt K ι)
    (a : ι → ℤ) (b : Option ι → ℤ) :
    sumOptL K ι ⟨partialShift v F a b, partialShift_mem_finSuppOpt v hF a b⟩ =
      fun x => qchar v a x * sumOpt F (x + fun i => b (some i)) := by
  funext x
  simp only [sumOptL_apply, partialShift, consOpt_some, sumOpt_apply]
  rw [← mul_finsum]
  congr 1
  have h2 : ∀ k : ℤ, consOpt k x + b = consOpt (k + b none) (x + fun i => b (some i)) := by
    intro k
    conv_lhs => rw [← consOpt_eta b, consOpt_add]
  simp only [h2]
  exact finsum_comp_equiv (Equiv.addRight (b none))
    (f := fun k : ℤ => F (consOpt k (x + fun i => b (some i))))

/-- The shifts of the sum of `F` are sums of partial shifts of `F`. -/
theorem shiftSpan_sumOpt_le (v : Kˣ) (m : ℕ) {F : (Option ι → ℤ) → K}
    (hF : F ∈ finSuppOpt K ι) :
    shiftSpan v m (sumOpt F) ≤ Submodule.map (sumOptL K ι)
      (Submodule.comap (finSuppOpt K ι).subtype (partialShiftSpan v m F)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  refine ⟨⟨partialShift v F a (consOpt 0 b), partialShift_mem_finSuppOpt v hF a _⟩, ?_, ?_⟩
  · refine partialShift_mem_partialShiftSpan v F ha ?_
    rw [consOpt_mem_box]
    exact ⟨by simp, hb⟩
  · rw [sumOptL_partialShift v hF]
    rfl

/-- The difference operator in the variable `none` maps the partial shifts of size `m` to
partial shifts of size `m + 1`. -/
theorem diffOpt_mem_partialShiftSpan (v : Kˣ) (m : ℕ) (F : (Option ι → ℤ) → K)
    {g : (Option ι → ℤ) → K} (hg : g ∈ partialShiftSpan v m F) :
    diffOpt K ι g ∈ partialShiftSpan v (m + 1) F := by
  have hle : partialShiftSpan v m F ≤
      Submodule.comap (diffOpt K ι) (partialShiftSpan v (m + 1) F) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    have h1 : diffOpt K ι (partialShift v F a b) =
        partialShift v F a (consOpt 1 0 + b) - partialShift v F a b := by
      funext y
      simp only [diffOpt_apply, partialShift, Pi.sub_apply, Pi.add_apply, consOpt_some,
        Pi.zero_apply, add_zero, add_assoc]
    rw [h1]
    refine Submodule.sub_mem _ (partialShift_mem_partialShiftSpan v F (box_mono (by omega) ha) ?_)
      (partialShift_mem_partialShiftSpan v F (box_mono (by omega) ha) (box_mono (by omega) hb))
    have h2 : consOpt (1 : ℤ) (0 : ι → ℤ) ∈ box (Option ι) 1 := by
      rw [consOpt_mem_box]
      exact ⟨by simp, zero_mem_box 1⟩
    have := add_mem_box h2 hb
    rwa [add_comm 1 m] at this
  exact hle hg

/-- Summation over one variable lowers the growth exponent by one: if the spaces of shifts of
`F` grow at most like `(m + 1) ^ (d + 1)` and `F` has finite support in the variable `none`, then
the spaces of shifts of the sum of `F` over that variable grow at most like `(m + 1) ^ d`. -/
theorem HasGrowth.sumOpt {v : Kˣ} {d : ℕ} {F : (Option ι → ℤ) → K} (h : HasGrowth v (d + 1) F)
    (hF : F ∈ finSuppOpt K ι) : HasGrowth v d (sumOpt F) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C * 3 ^ (d + 1), fun m => ?_⟩
  refine growth_of_telescope (s := fun m => Module.finrank K (shiftSpan v m (QHolonomic.sumOpt F)))
    (u := fun m => Module.finrank K (partialShiftSpan v m F)) ?_ ?_ ?_ m
  · intro m m' hmm
    have := finiteDimensional_shiftSpan v m' (QHolonomic.sumOpt F)
    exact Submodule.finrank_mono (shiftSpan_mono v hmm _)
  · intro m
    have := finiteDimensional_partialShiftSpan v (m + 1) F
    have hU' := partialShiftSpan_le_finSuppOpt v (m + 1) hF
    have h1 := finrank_map_add_finrank_le (finSuppOpt K ι) (sumOptL K ι) (diffOpt K ι)
      (U := partialShiftSpan v m F) (U' := partialShiftSpan v (m + 1) F) hU'
      (fun g hg => diffOpt_mem_partialShiftSpan v m F hg)
      (fun g hg h0 => eq_zero_of_diffOpt_eq_zero (partialShiftSpan_le_finSuppOpt v m hF hg) h0)
      (fun g hg => sumOptL_diffOpt (partialShiftSpan_le_finSuppOpt v m hF hg))
    have : Module.Finite K (Submodule.comap (finSuppOpt K ι).subtype
        (partialShiftSpan v (m + 1) F)) :=
      Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hU').symm
    have h2 := Submodule.finrank_mono (shiftSpan_sumOpt_le v (m + 1) hF)
    exact (Nat.add_le_add_right h2 _).trans h1
  · intro m
    have := finiteDimensional_shiftSpan v m F
    exact (Submodule.finrank_mono (partialShiftSpan_le_shiftSpan v m F)).trans (hC m)

/-- Renaming the variables along a bijection does not change the growth exponent. -/
theorem HasGrowth.reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {v : Kˣ} {d : ℕ}
    {F : (ι → ℤ) → K} (h : HasGrowth v d F) (e : ι' ≃ ι) :
    HasGrowth v d (fun y : ι' → ℤ => F (y ∘ e.symm)) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun m => le_trans ?_ (hC m)⟩
  have hle : shiftSpan v m (fun y : ι' → ℤ => F (y ∘ e.symm)) ≤
      Submodule.map (LinearMap.funLeft K K fun y : ι' → ℤ => y ∘ e.symm) (shiftSpan v m F) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    refine ⟨fun x => qchar v (a ∘ e.symm) x * F (x + b ∘ e.symm), ?_, ?_⟩
    · refine Submodule.subset_span ⟨a ∘ e.symm, b ∘ e.symm, ?_, ?_, rfl⟩
      · rw [mem_box] at ha ⊢
        exact fun i => ha _
      · rw [mem_box] at hb ⊢
        exact fun i => hb _
    · funext y
      simp only [LinearMap.funLeft_apply]
      congr 1
      simp only [qchar, Function.comp_apply]
      rw [← Equiv.sum_comp e.symm]
  have := finiteDimensional_shiftSpan v m F
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

/-- The statement that summation over all values of the variables of the block `κ` lowers the
growth exponent by the number of these variables. -/
def SumLowersGrowth (v : Kˣ) (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] : Prop :=
  ∀ (d : ℕ) (F : (ι ⊕ κ → ℤ) → K), HasGrowth v (d + Fintype.card κ) F →
    (∀ n : ι → ℤ, (Function.support fun k : κ → ℤ => F (Sum.elim n k)).Finite) →
    HasGrowth v d fun n : ι → ℤ => ∑ᶠ k : κ → ℤ, F (Sum.elim n k)

/-- Summation over an empty block of variables. -/
theorem sumLowersGrowth_of_isEmpty (v : Kˣ) {κ : Type*} [Fintype κ] [DecidableEq κ] [IsEmpty κ] :
    SumLowersGrowth v ι κ := by
  intro d F h _
  rw [Fintype.card_eq_zero, add_zero] at h
  have h1 := h.reindex (Equiv.sumEmpty ι κ).symm
  have h2 : (fun n : ι → ℤ => ∑ᶠ k : κ → ℤ, F (Sum.elim n k)) =
      fun y : ι → ℤ => F (y ∘ (Equiv.sumEmpty ι κ).symm.symm) := by
    funext n
    rw [finsum_unique]
    congr 1
    funext x
    rcases x with i | j
    · rfl
    · exact isEmptyElim j
  rw [h2]
  exact h1

/-- The statement `SumLowersGrowth` is invariant under bijections of the block of summed
variables. -/
theorem SumLowersGrowth.of_equiv {v : Kˣ} {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (H : SumLowersGrowth v ι κ) (e : κ ≃ κ') : SumLowersGrowth v ι κ' := by
  intro d F h hF
  -- transport `F` to the block `κ`
  set E : ι ⊕ κ ≃ ι ⊕ κ' := Equiv.sumCongr (Equiv.refl ι) e with hE
  have hcard : Fintype.card κ' = Fintype.card κ := (Fintype.card_congr e).symm
  have key : ∀ (n : ι → ℤ) (k : κ → ℤ),
      (Sum.elim n k : ι ⊕ κ → ℤ) ∘ E.symm = Sum.elim n (k ∘ e.symm) := by
    intro n k
    funext x
    rcases x with i | j <;> rfl
  have h1 : HasGrowth v (d + Fintype.card κ) fun y : ι ⊕ κ → ℤ => F (y ∘ E.symm) := by
    rw [← hcard]
    exact h.reindex E
  have hsum : ∀ n : ι → ℤ, (∑ᶠ k : κ → ℤ, F (Sum.elim n k ∘ E.symm)) =
      ∑ᶠ k : κ' → ℤ, F (Sum.elim n k) := by
    intro n
    simp only [key]
    exact finsum_comp_equiv (Equiv.arrowCongr e (Equiv.refl ℤ))
      (f := fun k : κ' → ℤ => F (Sum.elim n k))
  have h2 := H d (fun y : ι ⊕ κ → ℤ => F (y ∘ E.symm)) h1 (fun n => by
    simp only [key]
    exact (hF n).preimage (f := fun k : κ → ℤ => k ∘ e.symm)
      (fun a _ b _ hab => (Equiv.arrowCongr e (Equiv.refl ℤ)).injective hab))
  simp only [hsum] at h2
  exact h2

/-- Moving the extra point of `Option (ι ⊕ κ)` into the second summand. -/
def optionSumEquiv (ι κ : Type*) : Option (ι ⊕ κ) ≃ ι ⊕ Option κ where
  toFun o := o.elim (Sum.inr none) (Sum.elim Sum.inl fun j => Sum.inr (some j))
  invFun s := Sum.elim (fun i => some (Sum.inl i)) (fun o => o.map Sum.inr) s
  left_inv := by rintro (_ | i | j) <;> rfl
  right_inv := by rintro (i | _ | j) <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem consOpt_comp_optionSumEquiv_symm {κ : Type*} (k₀ : ℤ) (n : ι → ℤ) (k : κ → ℤ) :
    consOpt k₀ (Sum.elim n k) ∘ (optionSumEquiv ι κ).symm = Sum.elim n (consOpt k₀ k) := by
  funext x
  rcases x with i | _ | j <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem injective_consOpt_left {κ : Type*} (k : κ → ℤ) :
    Function.Injective fun k₀ : ℤ => consOpt k₀ k := by
  intro a b hab
  exact congrFun hab none

/-- Summation over a block with one more variable: sum over the new variable first. -/
theorem SumLowersGrowth.option {v : Kˣ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : SumLowersGrowth v ι κ) : SumLowersGrowth v ι (Option κ) := by
  intro d F h hF
  set G : (Option (ι ⊕ κ) → ℤ) → K := fun y => F (y ∘ (optionSumEquiv ι κ).symm) with hG
  have hGval : ∀ (k₀ : ℤ) (n : ι → ℤ) (k : κ → ℤ),
      G (consOpt k₀ (Sum.elim n k)) = F (Sum.elim n (consOpt k₀ k)) := by
    intro k₀ n k
    rw [hG]
    simp only [consOpt_comp_optionSumEquiv_symm]
  have hsplit : ∀ x : ι ⊕ κ → ℤ, x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    intro x
    funext s
    rcases s with i | j <;> rfl
  have h1 : HasGrowth v (d + Fintype.card κ + 1) G := by
    have := h.reindex (optionSumEquiv ι κ)
    rwa [Fintype.card_option, ← add_assoc] at this
  have hGfin : G ∈ finSuppOpt K (ι ⊕ κ) := by
    intro x
    rw [hsplit x]
    simp only [hGval]
    exact (hF (x ∘ Sum.inl)).preimage (injective_consOpt_left (x ∘ Sum.inr)).injOn
  have h2 := h1.sumOpt hGfin
  have hval : ∀ (n : ι → ℤ) (k : κ → ℤ),
      sumOpt G (Sum.elim n k) = ∑ᶠ k₀ : ℤ, F (Sum.elim n (consOpt k₀ k)) := by
    intro n k
    simp only [sumOpt_apply, hGval]
  have hfin : ∀ n : ι → ℤ,
      (Function.support fun k : κ → ℤ => sumOpt G (Sum.elim n k)).Finite := by
    intro n
    refine ((hF n).image fun k : Option κ → ℤ => fun j => k (some j)).subset ?_
    intro k hk
    simp only [Function.mem_support, hval] at hk
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, F (Sum.elim n (consOpt k₀ k)) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hk (finsum_eq_zero_of_forall_eq_zero hcon)
    exact ⟨consOpt k₀ k, hk₀, rfl⟩
  have h3 := H d (sumOpt G) h2 hfin
  have hsum : ∀ n : ι → ℤ, (∑ᶠ k : κ → ℤ, sumOpt G (Sum.elim n k)) =
      ∑ᶠ k : Option κ → ℤ, F (Sum.elim n k) := by
    intro n
    simp only [hval]
    -- the bijection between pairs and extended lattice points
    let φ : (κ → ℤ) × ℤ ≃ (Option κ → ℤ) :=
      { toFun := fun p => consOpt p.2 p.1
        invFun := fun y => (fun j => y (some j), y none)
        left_inv := fun p => rfl
        right_inv := fun y => consOpt_eta y }
    have hsupp : (Function.support fun p : (κ → ℤ) × ℤ =>
        F (Sum.elim n (consOpt p.2 p.1))).Finite :=
      (hF n).preimage (f := φ) φ.injective.injOn
    rw [← finsum_curry (fun p : (κ → ℤ) × ℤ => F (Sum.elim n (consOpt p.2 p.1))) hsupp]
    exact finsum_comp_equiv φ (f := fun k : Option κ → ℤ => F (Sum.elim n k))
  simp only [hsum] at h3
  exact h3

/-- Summation over all values of a block `κ` of variables lowers the growth exponent by the
number of these variables. -/
theorem sumLowersGrowth (v : Kˣ) (ι : Type*) [Fintype ι] [DecidableEq ι] (κ : Type*) [Fintype κ]
    [DecidableEq κ] : SumLowersGrowth (K := K) v ι κ := by
  have hfin : ∀ N : ℕ, SumLowersGrowth (K := K) v ι (Fin N) := by
    intro N
    induction N with
    | zero => exact sumLowersGrowth_of_isEmpty v
    | succ N ih => exact ih.option.of_equiv (finSuccEquiv N).symm
  exact (hfin (Fintype.card κ)).of_equiv (Fintype.equivFin κ).symm

/-- Summation over a block of variables: if the spaces of shifts of a function `F` of the
variables in `ι ⊕ κ` grow at most like `(m + 1) ^ (d + card κ)` and `F` has finite support in the
variables of `κ` for every value of the others, then the spaces of shifts of the sum of `F` over
the variables of `κ` grow at most like `(m + 1) ^ d`. -/
theorem HasGrowth.finsum_sumElim {κ : Type*} [Fintype κ] [DecidableEq κ] {v : Kˣ} {d : ℕ}
    {F : (ι ⊕ κ → ℤ) → K} (h : HasGrowth v (d + Fintype.card κ) F)
    (hF : ∀ n : ι → ℤ, (Function.support fun k : κ → ℤ => F (Sum.elim n k)).Finite) :
    HasGrowth v d fun n : ι → ℤ => ∑ᶠ k : κ → ℤ, F (Sum.elim n k) :=
  sumLowersGrowth v ι κ d F h hF

end Fintype

end QHolonomic

end
