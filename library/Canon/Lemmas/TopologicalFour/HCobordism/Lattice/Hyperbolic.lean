/-
A unimodular form plus its negative is hyperbolic or diagonal with hyperbolic pairs.
-/
import Canon.Lemmas.TopologicalFour.HCobordism.Lattice.Generation
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Data.Int.Init
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The sum of a unimodular form with its negative

For a unimodular symmetric form `Q` of rank `n` the form `Q ⊕ -Q` is the sum of `n` hyperbolic
planes if `Q` is even, and of `⟨1⟩`, `⟨-1⟩` and `n - 1` hyperbolic planes if `Q` is odd.  Two
forms with such bases on the same indices are isometric by the map matching the bases.
-/

noncomputable section

namespace TopologicalFour

variable {L L' ι κ : Type*} [AddCommGroup L] [AddCommGroup L'] {B : LinearMap.BilinForm ℤ L}
  {B' : LinearMap.BilinForm ℤ L'} {e f : ι → L} {e' f' : ι → L'} {p : κ → L} {p' : κ → L'}
  {s : κ → ℤ} [Fintype ι] [Fintype κ]

namespace DiagonalHyperbolic

/-- The linear map that reads coordinates in one family and uses them in another. -/
private def transfer (B : LinearMap.BilinForm ℤ L) (e f : ι → L) (p : κ → L) (e' f' : ι → L')
    (p' : κ → L') (s : κ → ℤ) : L →ₗ[ℤ] L' :=
  ∑ l, ((B.flip (f l)).smulRight (e' l) + (B.flip (e l)).smulRight (f' l)) +
    ∑ k, (s k • B.flip (p k)).smulRight (p' k)

omit [AddCommGroup L'] in
/-- The value of the coordinate functionals on the vectors. -/
private theorem pairing_transfer (hB : B.IsSymm) (h : DiagonalHyperbolic B e f p s) (c d : ι → ℤ)
    (r : κ → ℤ) :
    (∀ l, B (∑ m, (c m • e m + d m • f m) + ∑ k, r k • p k) (e l) = d l) ∧
      (∀ l, B (∑ m, (c m • e m + d m • f m) + ∑ k, r k • p k) (f l) = c l) ∧
        ∀ k, B (∑ m, (c m • e m + d m • f m) + ∑ k, r k • p k) (p k) = r k * s k := by
  classical
  refine ⟨fun l => ?_, fun l => ?_, fun k => ?_⟩
  · simp [hB.eq (p _) (e l), (h.mixed l _).1, h.pairs.left]
    rw [Finset.sum_eq_single l]
    · simp [h.pairs.pair' hB]
    · intro m _ hm; simp [h.pairs.orth' hB hm.symm]
    · simp
  · simp [hB.eq (p _) (f l), (h.mixed l _).2, h.pairs.right]
    rw [Finset.sum_eq_single l]
    · simp [h.pairs.pair]
    · intro m _ hm; simp [h.pairs.orth m l hm]
    · simp
  · simp [(h.mixed _ k).1, (h.mixed _ k).2]
    rw [Finset.sum_eq_single k]
    · simp [h.square]
    · intro m _ hm; simp [h.single m k hm]
    · simp

/-- Every vector is the combination of the basis vectors given by its values on them. -/
theorem eq_sum (hB : B.IsSymm) (h : DiagonalHyperbolic B e f p s) (x : L) :
    x = ∑ l, (B x (f l) • e l + B x (e l) • f l) + ∑ k, (s k * B x (p k)) • p k := by
  obtain ⟨h₁, h₂, h₃⟩ :=
    pairing_transfer hB h (fun l => B x (f l)) (fun l => B x (e l)) fun k => s k * B x (p k)
  rw [← sub_eq_zero]
  refine h.complete _ (fun l => ?_) (fun l => ?_) fun k => ?_ <;>
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  · exact (h₁ l).symm
  · exact (h₂ l).symm
  · rw [h₃ k, mul_comm (s k), mul_assoc, Int.isUnit_mul_self (h.unit k), mul_one]

omit [Fintype ι] [Fintype κ] in
/-- Two vectors with equal values on the family are equal. -/
theorem eq_of_forall (h : DiagonalHyperbolic B e f p s) {x y : L}
    (he : ∀ l, B y (e l) = B x (e l)) (hf : ∀ l, B y (f l) = B x (f l))
    (hp : ∀ k, B y (p k) = B x (p k)) : x = y :=
  sub_eq_zero.1 (h.complete _ (fun l => by simp [he l]) (fun l => by simp [hf l])
    fun k => by simp [hp k])

/-- Two forms with bases of pairs and signed vectors on the same indices are isometric. -/
theorem exists_isometry (hB : B.IsSymm) (hB' : B'.IsSymm) (h : DiagonalHyperbolic B e f p s)
    (h' : DiagonalHyperbolic B' e' f' p' s) :
    ∃ φ : L ≃ₗ[ℤ] L', (∀ x y, B' (φ x) (φ y) = B x y) ∧
      (∀ l, φ (e l) = e' l ∧ φ (f l) = f' l) ∧ ∀ k, φ (p k) = p' k := by
  set T := transfer B e f p e' f' p' s
  set T' := transfer B' e' f' p' e f p s
  have hT : ∀ x, T x = ∑ l, (B x (f l) • e' l + B x (e l) • f' l) +
      ∑ k, (s k * B x (p k)) • p' k := fun x => by simp [T, transfer]
  have hT' : ∀ x, T' x = ∑ l, (B' x (f' l) • e l + B' x (e' l) • f l) +
      ∑ k, (s k * B' x (p' k)) • p k := fun x => by simp [T', transfer]
  have key : ∀ x, (∀ l, B' (T x) (e' l) = B x (e l)) ∧ (∀ l, B' (T x) (f' l) = B x (f l)) ∧
      ∀ k, B' (T x) (p' k) = B x (p k) := fun x => by
    obtain ⟨h₁, h₂, h₃⟩ :=
      pairing_transfer hB' h' (fun l => B x (f l)) (fun l => B x (e l)) fun k => s k * B x (p k)
    rw [← hT x] at h₁ h₂ h₃
    exact ⟨h₁, h₂, fun k => by
      rw [h₃ k, mul_comm (s k), mul_assoc, Int.isUnit_mul_self (h.unit k), mul_one]⟩
  have key' : ∀ x, (∀ l, B (T' x) (e l) = B' x (e' l)) ∧ (∀ l, B (T' x) (f l) = B' x (f' l)) ∧
      ∀ k, B (T' x) (p k) = B' x (p' k) := fun x => by
    obtain ⟨h₁, h₂, h₃⟩ := pairing_transfer hB h (fun l => B' x (f' l)) (fun l => B' x (e' l))
      fun k => s k * B' x (p' k)
    rw [← hT' x] at h₁ h₂ h₃
    exact ⟨h₁, h₂, fun k => by
      rw [h₃ k, mul_comm (s k), mul_assoc, Int.isUnit_mul_self (h.unit k), mul_one]⟩
  have l₁ : ∀ x, T' (T x) = x := fun x => by
    conv_rhs => rw [eq_sum hB h x]
    simp only [hT', (key x).1, (key x).2.1, (key x).2.2]
  have l₂ : ∀ x, T (T' x) = x := fun x => by
    conv_rhs => rw [eq_sum hB' h' x]
    simp only [hT, (key' x).1, (key' x).2.1, (key' x).2.2]
  refine ⟨LinearEquiv.ofLinearMap T T' (LinearMap.ext l₂) (LinearMap.ext l₁), fun x y => ?_,
    fun l => ⟨?_, ?_⟩, fun k => ?_⟩
  · change B' (T x) (T y) = B x y
    conv_rhs => rw [eq_sum hB h y]
    rw [hT y]
    simp [(key x).1, (key x).2.1, (key x).2.2]
  all_goals change T _ = _
  · rw [← l₂ (e' l)]; congr 1
    exact eq_of_forall h (fun m => by rw [(key' _).1]; simp [h.pairs.left, h'.pairs.left])
      (fun m => by
        rw [(key' _).2.1]
        rcases eq_or_ne l m with rfl | hm
        · rw [h.pairs.pair, h'.pairs.pair]
        · rw [h.pairs.orth l m hm, h'.pairs.orth l m hm])
      fun k => by rw [(key' _).2.2, (h.mixed l k).1, (h'.mixed l k).1]
  · rw [← l₂ (f' l)]; congr 1
    exact eq_of_forall h
      (fun m => by
        rw [(key' _).1]
        rcases eq_or_ne m l with rfl | hm
        · rw [h.pairs.pair' hB, h'.pairs.pair' hB']
        · rw [h.pairs.orth' hB hm, h'.pairs.orth' hB' hm])
      (fun m => by rw [(key' _).2.1]; simp [h.pairs.right, h'.pairs.right])
      fun k => by rw [(key' _).2.2, (h.mixed l k).2, (h'.mixed l k).2]
  · rw [← l₂ (p' k)]; congr 1
    refine eq_of_forall h (fun m => ?_) (fun m => ?_) fun m => ?_
    · rw [(key' _).1, hB.eq, hB'.eq, (h.mixed m k).1, (h'.mixed m k).1]
    · rw [(key' _).2.1, hB.eq, hB'.eq, (h.mixed m k).2, (h'.mixed m k).2]
    · rw [(key' _).2.2]
      rcases eq_or_ne k m with rfl | hm
      · rw [h.square, h'.square]
      · rw [h.single k m hm, h'.single k m hm]

end DiagonalHyperbolic

section Double

variable {M : Type*} [AddCommGroup M] {Q : LinearMap.BilinForm ℤ M}
  {D : LinearMap.BilinForm ℤ (M × M)}

/-- The form `Q ⊕ -Q` has an isotropic family with a dual family whose Gram matrix is diagonal
with entries the parities of the squares in the dual basis. -/
private theorem exists_lagrangian {ν : Type*} [Fintype ν] (b : Module.Basis ν ℤ M)
    (hQ : Q.IsSymm) (hu : Function.Bijective Q)
    (hD : ∀ x y, D x y = Q x.1 y.1 - Q x.2 y.2) :
    ∃ (d : Module.Basis ν ℤ M) (e f : ν → M × M),
      (∀ i j, D (e i) (e j) = 0) ∧ (∀ i, D (e i) (f i) = 1) ∧
      (∀ i j, i ≠ j → D (e i) (f j) = 0) ∧ (∀ i j, i ≠ j → D (f i) (f j) = 0) ∧
      (∀ i, D (f i) (f i) = Q (d i) (d i) % 2) ∧
      ∀ x, (∀ i, D x (e i) = 0) → (∀ i, D x (f i) = 0) → x = 0 := by
  classical
  let _ : LinearOrder ν := LinearOrder.lift' _ (Fintype.equivFin ν).injective
  set Φ := LinearEquiv.ofBijective Q hu
  set d := b.dualBasis.map Φ.symm with hd
  have hdb : ∀ i j, Q (d i) (b j) = if j = i then 1 else 0 := fun i j => by
    have := LinearMap.congr_fun (Φ.apply_symm_apply (b.dualBasis i)) (b j)
    rw [b.dualBasis_apply_self] at this
    simpa [hd, Φ, eq_comm] using this
  set T : ν → ν → ℤ := fun i j =>
    if i = j then Q (d i) (d i) / 2 else if i < j then Q (d i) (d j) else 0
  set e : ν → M × M := fun i => (b i, b i)
  set f : ν → M × M := fun i => (d i, 0) - ∑ k, T i k • e k
  have hee : ∀ i j, D (e i) (e j) = 0 := fun i j => by simp [e, hD]
  have hef₀ : ∀ i j, D (e i) (d j, 0) = if i = j then 1 else 0 := fun i j => by
    simp [e, hD, hQ.eq (b i) (d j), hdb]
  have hef : ∀ i j, D (e i) (f j) = if i = j then 1 else 0 := fun i j => by
    simp [f, hee, hef₀]
  have hff : ∀ i j, D (f i) (f j) = Q (d i) (d j) - T i j - T j i := fun i j => by
    have h1 : D (d i, 0) (∑ k, T j k • e k) = T j i := by
      simp [hD, e, hdb, Prod.fst_sum]
    calc D (f i) (f j) = D (d i, 0) (f j) - ∑ k, T i k * D (e k) (f j) := by
          rw [show f i = (d i, 0) - ∑ k, T i k • e k from rfl]
          simp
      _ = Q (d i) (d j) - T i j - T j i := by
          rw [show D (d i, 0) (f j) = D (d i, 0) (d j, 0) - T j i by rw [← h1, ← map_sub]]
          simp [hef, hD]
          ring
  refine ⟨d, e, f, hee, fun i => by simp [hef], fun i j h => by simp [hef, h], fun i j h => ?_,
    fun i => ?_, fun x he hf => ?_⟩
  · rw [hff]
    rcases lt_or_gt_of_ne h with h' | h'
    · simp [T, h, h.symm, h', not_lt.2 h'.le]
    · simp [T, h, h.symm, h', not_lt.2 h'.le, hQ.eq (d i) (d j)]
  · rw [hff, Int.emod_def]
    simp [T]
    ring
  · have h₁ : x.1 = 0 := by
      refine b.ext_elem fun i => ?_
      have h0 : D x (d i, 0) = 0 := by
        have := hf i
        simpa [f, he] using this
      have hr : Q (d i) x.1 = b.repr x.1 i := by
        conv_lhs => rw [← b.sum_repr x.1, map_sum]
        simp [hdb]
      rw [hD, hQ.eq x.1] at h0
      simpa [hr] using h0
    have h₂ : x.2 = 0 := by
      refine hu.1 (b.ext fun i => ?_)
      have := he i
      simp [hD, e, h₁] at this
      simpa using this
    exact Prod.ext h₁ h₂

/-- **The double of an even unimodular form is hyperbolic.** -/
theorem exists_diagonalHyperbolic_double_of_even {ν : Type*} [Fintype ν] (b : Module.Basis ν ℤ M)
    (hQ : Q.IsSymm) (hu : Function.Bijective Q) (heven : ∀ x, Even (Q x x))
    (hD : ∀ x y, D x y = Q x.1 y.1 - Q x.2 y.2) :
    ∃ e f : ν → M × M, DiagonalHyperbolic D e f Empty.elim Empty.elim := by
  obtain ⟨d, e, f, hee, hpair, horth, hff, hdiag, hc⟩ := exists_lagrangian b hQ hu hD
  refine ⟨e, f, ⟨hee, fun i j => ?_, hpair, horth⟩, nofun, nofun, nofun, fun _ k => k.elim,
    fun x he hf _ => hc x he hf⟩
  rcases eq_or_ne i j with rfl | h
  · rw [hdiag, Int.even_iff.1 (heven _)]
  · exact hff i j h

/-- **The double of an odd unimodular form.**  It has a basis of a vector of square `1`, one of
square `-1` and hyperbolic pairs, one fewer than the rank. -/
theorem exists_diagonalHyperbolic_double_of_odd {ν : Type*} [Fintype ν] (b : Module.Basis ν ℤ M)
    (hQ : Q.IsSymm) (hu : Function.Bijective Q) (hodd : ∃ x, ¬ Even (Q x x))
    (hD : ∀ x y, D x y = Q x.1 y.1 - Q x.2 y.2) :
    ∃ (i₀ : ν) (e f : {i // i ≠ i₀} → M × M) (p : Bool → M × M),
      DiagonalHyperbolic D e f p (fun k => if k then 1 else -1) := by
  classical
  let _ : LinearOrder ν := LinearOrder.lift' _ (Fintype.equivFin ν).injective
  obtain ⟨d, e, f, hee, hpair, horth, hff, hdiag, hc⟩ := exists_lagrangian b hQ hu hD
  have hDs : D.IsSymm := ⟨fun x y => by rw [hD, hD, hQ.eq x.1, hQ.eq x.2]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, Q (d i) (d i) % 2 = 1 := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hodd
    apply hx
    clear hx
    have hev : ∀ i, Even (Q (d i) (d i)) := fun i => by
      rw [Int.even_iff]
      have := h i
      omega
    induction d.mem_span x using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hev i
    | zero => simp
    | add y z _ _ hy hz => simp [hQ.eq z y, parity_simps, hy, hz]
    | smul c y _ hy => simp [parity_simps, hy]
  set ε : ν → ℤ := fun i => Q (d i) (d i) % 2
  have hε : ∀ i, ε i * ε i = ε i := fun i => by
    rcases Int.emod_two_eq_zero_or_one (Q (d i) (d i)) with h | h <;> simp [ε, h]
  have hfd : ∀ i j, D (f i) (f j) = if i = j then ε i else 0 := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · simp [hdiag, ε]
    · simp [hff i j h, h]
  have hef : ∀ i j, D (e i) (f j) = if i = j then 1 else 0 := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · simp [hpair]
    · simp [horth i j h, h]
  have hfe : ∀ i j, D (f i) (e j) = if j = i then 1 else 0 := fun i j => by rw [hDs.eq, hef]
  have hf₀ : D (f i₀) (f i₀) = 1 := by simp [hfd, ε, hi₀]
  -- the corrections
  set C : {i // i ≠ i₀} → {i // i ≠ i₀} → ℤ := fun j k =>
    if k.1 < j.1 then ε j * ε k else 0
  set e₀ : M × M := e i₀ - ∑ j : {i // i ≠ i₀}, ε j • e j.1
  set f' : {i // i ≠ i₀} → M × M := fun j =>
    f j.1 + ε j • (f i₀ - e i₀) + ∑ k : {i // i ≠ i₀}, C j k • e k.1
  set p : Bool → M × M := fun k => if k then f i₀ else f i₀ - e₀
  have hne : ∀ j : {i // i ≠ i₀}, i₀ ≠ j.1 := fun j => j.2.symm
  have e₀e : ∀ k, D e₀ (e k) = 0 := fun k => by simp [e₀, hee]
  have ee₀ : ∀ k, D (e k) e₀ = 0 := fun k => by rw [hDs.eq, e₀e]
  have e₀f₀ : D e₀ (f i₀) = 1 := by simp [e₀, hef, fun j : {i // i ≠ i₀} => j.2]
  have e₀f : ∀ k : {i // i ≠ i₀}, D e₀ (f k.1) = -ε k := fun k => by
    simp [e₀, hef, hne k, Subtype.val_inj]
  have e₀f' : ∀ k, D e₀ (f' k) = 0 := fun k => by
    simp [f', e₀e, e₀f, e₀f₀]
  have ef' : ∀ i k : {i // i ≠ i₀}, D (e i.1) (f' k) = if i = k then 1 else 0 := fun i k => by
    simp [f', hee, hef, i.2, Subtype.val_inj]
  have f₀f' : ∀ k, D (f i₀) (f' k) = 0 := fun k => by
    simp [f', hfe, hfd, hne k, fun j : {i // i ≠ i₀} => j.2, ε, hi₀]
  have f'f' : ∀ i k, D (f' i) (f' k) = 0 := fun i k => by
    have h1 : D (f i.1) (f' k) = (if i = k then ε i else 0) + C k i := by
      simp [f', hfe, hfd, hne i, i.2, Subtype.val_inj]
    have h2 : D (e i₀) (f' k) = ε k := by
      simp [f', hee, hef, hne k, ε]
    rw [show f' i = f i.1 + ε i • (f i₀ - e i₀) + ∑ l : {i // i ≠ i₀}, C i l • e l.1 from rfl]
    simp only [map_add, map_smul, map_sub, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.sum_apply, h1, h2, f₀f', ef', smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rcases lt_trichotomy i.1 k.1 with h | h | h
    · simp [C, show i ≠ k from fun a => h.ne (congrArg _ a), show i < k from h,
        not_lt.2 (show i ≤ k from h.le)]
      ring
    · obtain rfl : i = k := Subtype.ext h
      simp [C, hε]
    · simp [C, show i ≠ k from fun a => h.ne' (congrArg _ a), show k < i from h,
        not_lt.2 (show k ≤ i from h.le)]
  refine ⟨i₀, fun j => e j.1, f', p, ⟨fun i j => hee _ _, f'f', fun i => by simp [ef'],
    fun i j h => by simp [ef', h]⟩, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun l k => ?_,
    fun x he hf hp => ?_⟩
  · cases k <;> simp
  · cases k
    · simp [p, hf₀, e₀f₀, hDs.eq (f i₀) e₀, show D e₀ e₀ = 0 by
        conv_lhs => arg 2; rw [show e₀ = e i₀ - ∑ j : {i // i ≠ i₀}, ε j • e j.1 from rfl]
        simp [e₀e]]
    · simp [p, hf₀]
  · have h01 : D (p true) (p false) = 0 := by simp [p, hf₀, hDs.eq (f i₀) e₀, e₀f₀]
    cases k <;> cases k' <;>
      first | exact absurd rfl hk | exact h01 | exact (hDs.eq _ _).trans h01
  · cases k <;>
      simp [p, hef, l.2, ee₀, hDs.eq (f' l) (f i₀), hDs.eq (f' l) e₀, f₀f', e₀f']
  · have hf₀x : D x (f i₀) = 0 := by simpa [p] using hp true
    have he₀x : D x e₀ = 0 := by simpa [p, hf₀x] using hp false
    have hei : D x (e i₀) = 0 := by simpa [e₀, he] using he₀x
    have he' : ∀ i, D x (e i) = 0 := fun i => by
      rcases eq_or_ne i i₀ with rfl | h
      · exact hei
      · exact he ⟨i, h⟩
    refine hc x he' fun i => ?_
    rcases eq_or_ne i i₀ with rfl | h
    · exact hf₀x
    · simpa [f', he', hf₀x] using hf ⟨i, h⟩

end Double

end TopologicalFour
