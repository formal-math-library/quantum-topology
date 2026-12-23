/-
Decomposition of a Lefschetz algebra into centred modules over a span of classes of degree one.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.CentredPieces
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.GradedHR
import Mathlib.Algebra.DirectSum.Module

/-!
# Centred decompositions

If the graded space of the weight filtration of `c` has hard Lefschetz and Hodge–Riemann for
`c T ^ 2 + l` and the classes of a span `F ∋ c` raise weights by two, the algebra is a direct sum
of graded `F`-stable pieces, one for each member `(R, i)` of a string of length `R + 1`, on which
`c` is centred at `2 i - R` and polarised by an `F`-self-adjoint form.  The powers of `l` identify
the pieces of one string.

* `HodgeRiemann.StringIndex`, `HodgeRiemann.StringIndex.centre`: the index of a piece.
* `HodgeRiemann.CentredDecomposition`: the decomposition.
* `HodgeRiemann.exists_centredDecomposition`: its existence.
-/

namespace HodgeRiemann

open AddMonoidAlgebra (single)

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A length `R` of a string and a place `i ≤ R` on it. -/
abbrev StringIndex (d : ℕ) : Type := Σ R : Fin (d + 1), Fin ((R : ℕ) + 1)

/-- The centre of a place of a string. -/
def StringIndex.centre {d : ℕ} (k : StringIndex d) : ℤ := 2 * (k.2 : ℕ) - (k.1 : ℕ)

/-- A decomposition into `F`-stable pieces, centred for `c` and polarised, that come in strings
for the class `slot`. -/
structure CentredDecomposition (L : LefschetzAlgebra A) (F : Submodule ℝ A) (c : A) where
  /-- The pieces. -/
  piece : StringIndex L.dim → Submodule ℝ A
  isInternal : DirectSum.IsInternal piece
  homogeneous : ∀ k, piece k ≤ ⨆ n, piece k ⊓ L.gr n
  mul_mem : ∀ k, ∀ f ∈ F, ∀ x ∈ piece k, f * x ∈ piece k
  eq_bot_of_lt : ∀ k (n : ℕ), (L.dim : ℤ) + k.centre < n → piece k ⊓ L.gr n = ⊥
  bijOn : ∀ k (n p : ℕ), 2 * (n : ℤ) + p = (L.dim : ℤ) + k.centre →
    Set.BijOn (fun x => c ^ p * x) (piece k ⊓ L.gr n : Submodule ℝ A)
      (piece k ⊓ L.gr (p + n) : Submodule ℝ A)
  /-- The class joining the pieces of one string. -/
  slot : A
  slot_mem : slot ∈ L.gr 1
  eq_bot_of_lt_place : ∀ (k : StringIndex L.dim) (n : ℕ), n < k.2 → piece k ⊓ L.gr n = ⊥
  slot_bijOn : ∀ (R : Fin (L.dim + 1)) (i : Fin ((R : ℕ) + 1)) (n : ℕ),
    Set.BijOn (fun x => slot ^ (i : ℕ) * x)
    (piece ⟨R, 0⟩ ⊓ L.gr n : Submodule ℝ A) (piece ⟨R, i⟩ ⊓ L.gr (i + n) : Submodule ℝ A)
  /-- The forms of the pieces. -/
  form : StringIndex L.dim → A →ₗ[ℝ] A →ₗ[ℝ] ℝ
  form_symm : ∀ k x y, form k x y = form k y x
  form_mul : ∀ k, ∀ f ∈ F, ∀ x ∈ piece k, ∀ y ∈ piece k, form k (f * x) y = form k x (f * y)
  form_eq_zero : ∀ k (n n' : ℕ), (n : ℤ) + n' ≠ (L.dim : ℤ) + k.centre →
    ∀ x ∈ piece k ⊓ L.gr n, ∀ y ∈ piece k ⊓ L.gr n', form k x y = 0
  form_pos : ∀ k (n p : ℕ), 2 * (n : ℤ) + p = (L.dim : ℤ) + k.centre →
    ∀ x ∈ piece k ⊓ L.gr n, x ≠ 0 → c ^ (p + 1) * x = 0 →
      0 < (-1 : ℝ) ^ (p / 2) * form k (c ^ p * x) x

variable {L : LefschetzAlgebra A} {K : Set A} {c l x : A} {n : ℕ} {y : ℤ}

omit [Algebra ℝ A] in
/-- The monomials of a power of `c T ^ 2 + l` on one class. -/
theorem gradedOperator_pow_mul_single (q : ℕ) (y : ℤ) (x : A) :
    gradedOperator c l ^ q * single y x =
      ∑ a ∈ Finset.range (q + 1),
        q.choose a • single (y + 2 * a) (c ^ a * l ^ (q - a) * x) := by
  rw [gradedOperator, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
    ← nsmul_eq_mul' (_ : AddMonoidAlgebra A ℤ), smul_mul_assoc,
    AddMonoidAlgebra.single_mul_single]
  simp only [nsmul_eq_mul, smul_zero, add_zero]
  ring_nf

/-- A power of `c T ^ 2 + l` kills a class that the matching powers of `c` and `l` kill. -/
theorem gradedOperator_pow_mul_single_mem (hd : IsWeightDatum L 1 c L.dim) (hl : l ∈ L.gr 1)
    {p s q : ℕ} (hq : p + s ≤ q)
    (hc : c ^ (p + 1) * x ∈ weightPiece L 1 c (y + 2 * (p + 1) + 1) (p + 1 + n))
    (hs : l ^ s * x ∈ weightPiece L 1 c (y + 1) (s + n)) :
    gradedOperator c l ^ q * single y x ∈ negligibleClasses L 1 c (q + n) := by
  rw [gradedOperator_pow_mul_single]
  refine sum_mem fun a ha => nsmul_mem (single_mem_negligibleClasses ?_) _
  have hpow : ∀ k : ℕ, l ^ k ∈ L.gr k := fun k => by
    simpa using L.prod_mem (l := fun _ : Fin k => l) fun _ => hl
  rw [Finset.mem_range, Nat.lt_succ_iff] at ha
  rcases Nat.lt_or_ge p a with hp | hp
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hp)
    have := mul_mem_weightPiece (hpow (q - (p + 1 + b))) (hd.pow_mul_mem (k := b) hc)
    rw [show l ^ (q - (p + 1 + b)) * (c ^ b * (c ^ (p + 1) * x)) =
      c ^ (p + 1 + b) * l ^ (q - (p + 1 + b)) * x by ring,
      show q - (p + 1 + b) + (b + (p + 1 + n)) = q + n by omega] at this
    exact weightPiece_le (by push_cast; omega) this
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show s ≤ q - a by omega)
    have := hd.pow_mul_mem (k := a) (mul_mem_weightPiece (hpow b) hs)
    rw [show c ^ a * (l ^ b * (l ^ s * x)) = c ^ a * l ^ (s + b) * x by ring, ← hb,
      show a + (b + (s + n)) = q + n by omega] at this
    exact weightPiece_le (by omega) this

/-- Hard Lefschetz on the graded space makes the powers of `l` injective between opposite
slopes. -/
theorem isSplittingPair (hd : IsWeightDatum L 1 c L.dim) (hl1 : l ∈ L.gr 1) (hl : l ∈ K)
    (hHL : HasGradedHL L K 1 c L.dim) : IsSplittingPair L c l := by
  refine ⟨hd.class_mem, hl1, ?_⟩
  suffices key : ∀ (n s : ℕ) (y : ℤ), y = 2 * (n : ℤ) + s - L.dim →
      ∀ x ∈ weightPiece L 1 c y n, l ^ s * x ∈ weightPiece L 1 c (y + 1) (s + n) →
        x ∈ weightPiece L 1 c (y + 1) n from fun n s x hx hlx =>
    weightPiece_le (by omega) (key n s _ rfl x (weightPiece_le (by omega) hx)
      (weightPiece_le (by push_cast; omega) hlx))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s y hy x hx hlx
  have hpow : l ^ s ∈ L.gr s := by
    simpa using L.prod_mem (l := fun _ : Fin s => l) fun _ => hl1
  rcases le_or_gt y 0 with hy0 | hy0
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, y = -(p : ℤ) := ⟨y.natAbs, by omega⟩
    have hprim : c ^ (p + 1) * x ∈ weightPiece L 1 c (-(p : ℤ) + 2 * (p + 1) + 1) (p + 1 + n) := by
      have hcx : c ^ (p + 1) * x ∈ weightPiece L 1 c ((p + 2 : ℕ) : ℤ) (p + 1 + n) :=
        weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hx)
      rcases n with _ | m
      · have := hd.mul_eq_zero_of_lt hcx (by omega)
        rw [one_mul] at this
        rw [this]
        exact zero_mem _
      rw [show p + 1 + (m + 1) = p + 2 + m by omega] at hcx ⊢
      obtain ⟨u, hu, hcu⟩ := hd.exists_pow_mul_eq hcx
      rw [one_mul, one_mul] at hcu
      have hlu : l ^ s * u ∈ weightPiece L 1 c (1 - ((p + 2 : ℕ) : ℤ)) (s + m) := by
        refine mem_weightPiece_of_pow_mul_mem (k := p + 1 + (s + (m + 1)))
          (L.mul_mem hpow hu.1) ?_
        rw [mul_left_comm, hcu, mul_left_comm]
        exact weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hlx)
      have hu' := ih m (by omega) s (-((p + 2 : ℕ) : ℤ)) (by push_cast; omega) u hu
        (weightPiece_le (by push_cast; omega) hlu)
      rw [← hcu]
      exact weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hu')
    have hN := gradedOperator_pow_mul_single_mem hd hl1 (le_refl (p + s)) hprim hlx
    simpa using hHL l hl n (p + s) (by omega) _ (single_mem_gradedClasses hx) hN (-(p : ℤ))
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, y = m := ⟨y.toNat, by omega⟩
    rcases Nat.lt_or_ge n m with hnm | hnm
    · exact mem_weightPiece_of_mul_eq_zero hx.1 (hd.mul_eq_zero_of_lt hx hnm)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨u, hu, hcu⟩ := hd.exists_pow_mul_eq hx
    rw [one_mul, one_mul] at hcu
    have hlu : l ^ s * u ∈ weightPiece L 1 c (1 - (m : ℤ)) (s + i) := by
      refine mem_weightPiece_of_pow_mul_mem (k := s + (m + i)) (L.mul_mem hpow hu.1) ?_
      rw [mul_left_comm, hcu]
      exact hlx
    have hu' := ih i (by omega) s (-(m : ℤ)) (by push_cast at hy; omega) u hu
      (weightPiece_le (by omega) hlu)
    rw [← hcu]
    exact weightPiece_le (by omega) (hd.pow_mul_mem hu')

/-- Hodge–Riemann on the graded space gives the sign of the primitive classes of a lift. -/
theorem primitiveLift_pos (hd : IsWeightDatum L 1 c L.dim) (h : IsSplittingPair L c l) (hl : l ∈ K)
    (hHR : HasGradedHR L K 1 c L.dim) {R p : ℕ} (hn : 2 * n + p + R = L.dim)
    (hx : x ∈ primitiveLift L c l R n) (hne : x ≠ 0) (hprim : c ^ (p + 1) * x = 0) :
    0 < (-1 : ℝ) ^ n * L.deg (c ^ p * l ^ R * x * x) := by
  have hxw : x ∈ weightPiece L 1 c (-(p : ℤ)) n := weightPiece_le (by omega) hx.1
  have hN := gradedOperator_pow_mul_single_mem hd h.slot_mem (y := -(p : ℤ))
    (q := p + R + 1) (s := R + 1)
    (by omega) (hprim ▸ zero_mem _)
    (weightPiece_le (by push_cast; omega) (hx.2 (R + 1) (by omega)))
  have hdeg : gradedDeg L 1 (gradedOperator c l ^ (p + R) * single (-(p : ℤ)) x *
      single (-(p : ℤ)) x) = ((p + R).choose p : ℝ) * L.deg (c ^ p * l ^ R * x * x) := by
    rw [gradedOperator_pow_mul_single, Finset.sum_mul, map_sum,
      Finset.sum_eq_single p (fun a _ hap => ?_) fun hp =>
        absurd (Finset.mem_range.2 (by omega)) hp]
    · rw [smul_mul_assoc, AddMonoidAlgebra.single_mul_single, map_nsmul, gradedDeg_apply,
        AddMonoidAlgebra.coeff_single, show -(p : ℤ) + 2 * p + -p = 0 by ring,
        Finsupp.single_eq_same, one_mul, Nat.add_sub_cancel_left, nsmul_eq_mul]
    · rw [smul_mul_assoc, AddMonoidAlgebra.single_mul_single, map_nsmul, gradedDeg_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' (by omega)]
      simp
  obtain ⟨hle, heq⟩ := hHR l hl n (p + R) (by omega) _ (single_mem_gradedClasses hxw)
    (by simpa using hN)
  rw [hdeg] at hle heq
  have hpos : (0 : ℝ) < (p + R).choose p := by exact_mod_cast Nat.choose_pos (by omega)
  have hne0 : L.deg (c ^ p * l ^ R * x * x) ≠ 0 := fun h0 => hne (by
    have := heq (by rw [h0, mul_zero]) (-(p : ℤ))
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
    exact h.eq_zero_of_mem_primitiveLift hx (weightPiece_le (by omega) this))
  refine lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left hpos).1 ?_)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) hne0).symm
  rwa [mul_left_comm]

/-- The homogeneous components of a sum of multiples of lifts are multiples of lifts. -/
theorem decompose_mem_stringPart (h : IsSplittingPair L c l) {R i : ℕ}
    (hx : x ∈ (⨆ m, primitiveLift L c l R m).map (LinearMap.mulLeft ℝ (l ^ i))) (n : ℕ) :
    letI := L.graded
    (DirectSum.decompose L.gr x n : A) ∈ stringPart L c l R i n := by
  let := L.graded
  rw [Submodule.map_iSup] at hx
  refine Submodule.iSup_induction _ hx
    (motive := fun z => (DirectSum.decompose L.gr z n : A) ∈ stringPart L c l R i n)
    (fun m z hz => ?_) (by simp) fun a b ha hb => by simpa using add_mem ha hb
  obtain ⟨u, hu, rfl⟩ := hz
  have hzm : LinearMap.mulLeft ℝ (l ^ i) u ∈ L.gr (i + m) :=
    L.mul_mem (h.slot_pow_mem i) hu.1.1
  by_cases hnm : i + m = n
  · subst hnm
    rw [DirectSum.decompose_of_mem_same L.gr hzm, mem_stringPart_add]
    exact ⟨u, hu, rfl⟩
  · rw [DirectSum.decompose_of_mem_ne L.gr hzm hnm]
    exact zero_mem _

/-- If the graded space of the weight filtration of `c` has hard Lefschetz and Hodge–Riemann and
the classes of `F ∋ c` raise weights by two, there is a centred decomposition. -/
theorem exists_centredDecomposition (hK : IsOpenCone L K) {F : Submodule ℝ A} (hF : F ≤ L.gr 1)
    (hcF : c ∈ F) (hl : l ∈ K) (hHL : HasGradedHL L K 1 c L.dim)
    (hHR : HasGradedHR L K 1 c L.dim)
    (hface : ∀ f ∈ F, ∀ y n, ∀ x ∈ weightPiece L 1 c y n,
      f * x ∈ weightPiece L 1 c (y + 2) (1 + n)) :
    Nonempty (CentredDecomposition L F c) := by
  classical
  let := L.graded
  have hd : IsWeightDatum L 1 c L.dim := ⟨le_rfl, by simpa using L.one_mem, hF hcF⟩
  have h := isSplittingPair hd (hK.subset hl) hl hHL
  let U : ℕ → Submodule ℝ A := fun R => ⨆ m, primitiveLift L c l R m
  let P : StringIndex L.dim → Submodule ℝ A := fun k =>
    (U k.1).map (LinearMap.mulLeft ℝ (l ^ (k.2 : ℕ)))
  have hpart : ∀ k n, stringPart L c l (k.1 : ℕ) (k.2 : ℕ) n ≤ P k ⊓ L.gr n := fun k n z hz => by
    refine ⟨?_, (h.stringPart_le_slopePiece hz).1⟩
    rcases Nat.lt_or_ge n (k.2 : ℕ) with hn | hn
    · rw [stringPart_eq_bot hn, Submodule.mem_bot] at hz
      exact hz ▸ zero_mem _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨u, hu, rfl⟩ := mem_stringPart_add.1 hz
      exact ⟨u, Submodule.mem_iSup_of_mem m hu, rfl⟩
  have hinf : ∀ k n, P k ⊓ L.gr n = stringPart L c l (k.1 : ℕ) (k.2 : ℕ) n := fun k n =>
    le_antisymm (fun z hz => by
      simpa [DirectSum.decompose_of_mem_same L.gr hz.2] using decompose_mem_stringPart h hz.1 n)
      (hpart k n)
  have hcompU : ∀ R, ∀ u ∈ U R, ∀ m,
      (DirectSum.decompose L.gr u m : A) ∈ primitiveLift L c l R m := fun R u hu m => by
    have := decompose_mem_stringPart h (R := R) (i := 0) (x := u)
      (by simpa [Submodule.mem_map] using hu) m
    simpa [stringPart] using this
  have hinjU : ∀ R i : ℕ, i ≤ R → ∀ u ∈ U R, l ^ i * u = 0 → u = 0 := fun R i hi u hu h0 => by
    rw [← DirectSum.sum_support_decompose L.gr u]
    refine Finset.sum_eq_zero fun m _ => h.eq_zero_of_pow_mul_eq_zero (hcompU R u hu m) hi ?_
    rw [← DirectSum.coe_decompose_mul_add_of_left_mem L.gr (h.slot_pow_mem i), h0,
      DirectSum.decompose_zero]
    simp
  have hmulU : ∀ R, ∀ f ∈ F, ∀ u ∈ U R, f * u ∈ U R := fun R f hf u hu => by
    refine Submodule.iSup_induction _ hu (motive := fun z => f * z ∈ U R)
      (fun m z hz => Submodule.mem_iSup_of_mem (1 + m) (mul_mem_primitiveLift (hface f hf) hz))
      (by simp) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
  have hg : ∀ k : StringIndex L.dim, ∃ g : A →ₗ[ℝ] U k.1,
      ∀ u : U k.1, g (l ^ (k.2 : ℕ) * u) = u := fun k => by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      ((LinearMap.mulLeft ℝ (l ^ (k.2 : ℕ))).comp (U k.1).subtype)
      (LinearMap.ker_eq_bot'.2 fun u hu =>
        Subtype.ext (hinjU k.1 k.2 (Nat.lt_succ_iff.1 k.2.isLt) u u.2 hu))
    exact ⟨g, fun u => LinearMap.congr_fun hg u⟩
  choose g hg using hg
  let G : StringIndex L.dim → A →ₗ[ℝ] A := fun k => (U k.1).subtype.comp (g k)
  have hG : ∀ k, ∀ u ∈ U k.1, G k (l ^ (k.2 : ℕ) * u) = u := fun k u hu =>
    congrArg Subtype.val (hg k ⟨u, hu⟩)
  have hmem : ∀ (k : StringIndex L.dim) (n : ℕ), ∀ z ∈ P k ⊓ L.gr n, z = 0 ∨
      ∃ m, n = (k.2 : ℕ) + m ∧
        ∃ u ∈ primitiveLift L c l (k.1 : ℕ) m, l ^ (k.2 : ℕ) * u = z := fun k n z hz => by
    rw [hinf] at hz
    rcases Nat.lt_or_ge n (k.2 : ℕ) with hn | hn
    · rw [stringPart_eq_bot hn, Submodule.mem_bot] at hz
      exact Or.inl hz
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact Or.inr ⟨m, rfl, mem_stringPart_add.1 hz⟩
  refine ⟨{
    piece := P
    isInternal := ?_
    homogeneous := fun k => ?_
    mul_mem := fun k f hf z hz => ?_
    eq_bot_of_lt := fun k n hn => ?_
    bijOn := fun k n p hn => ?_
    slot := l
    slot_mem := h.slot_mem
    eq_bot_of_lt_place := fun k n hn => by rw [hinf, stringPart_eq_bot hn]
    slot_bijOn := fun R i n => ?_
    form := fun k => (-1 : ℝ) ^ ((L.dim - (k.1 : ℕ)) / 2) •
      ((LinearMap.mul ℝ A).compl₁₂ ((LinearMap.mulLeft ℝ (l ^ (k.1 : ℕ))).comp (G k))
        (G k)).compr₂ L.deg
    form_symm := fun k a b => ?_
    form_mul := fun k f hf a ha b hb => ?_
    form_eq_zero := fun k n n' hnn a ha b hb => ?_
    form_pos := fun k n p hn a ha hne hprim => ?_ }⟩
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (eq_top_iff.2 ?_)
    · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro σ v hv hsum k hk
      rw [← DirectSum.sum_support_decompose L.gr (v k)]
      refine Finset.sum_eq_zero fun n _ => ?_
      let e : StringIndex L.dim ↪ ℕ × ℕ := ⟨fun k => ((k.1 : ℕ), (k.2 : ℕ)), fun a b hab => by
        obtain ⟨a₁, a₂⟩ := a
        obtain ⟨b₁, b₂⟩ := b
        rw [Prod.mk.injEq] at hab
        obtain rfl := Fin.ext hab.1
        obtain rfl := Fin.ext hab.2
        rfl⟩
      let w : ℕ × ℕ → A := Function.extend e (fun k => (DirectSum.decompose L.gr (v k) n : A)) 0
      have hw : ∀ j, w (e j) = DirectSum.decompose L.gr (v j) n := fun j =>
        e.injective.extend_apply _ _ j
      rw [← hw]
      refine h.eq_zero_of_sum_eq_zero (σ := σ.map e) (n := n) ?_ ?_ ?_ _
        (Finset.mem_map_of_mem e hk)
      · simp only [Finset.forall_mem_map]
        exact fun j _ => Nat.lt_succ_iff.1 j.2.isLt
      · simp only [Finset.forall_mem_map, hw]
        exact fun j hj => decompose_mem_stringPart h (hv j hj) n
      · rw [Finset.sum_map]
        simp only [hw]
        have := congrArg (fun z => (DirectSum.decompose L.gr z n : A)) hsum
        simpa [DirectSum.decompose_sum, DFinsupp.finsetSum_apply] using this
    · intro z _
      rw [← DirectSum.sum_support_decompose L.gr z]
      refine sum_mem fun n _ => ?_
      have := h.slopePiece_le_stringSpan (2 * (n : ℤ)) n
        (h.mem_slopePiece_of_le (SetLike.coe_mem (DirectSum.decompose L.gr z n)) le_rfl)
      refine (show stringSpan L c l (2 * (n : ℤ)) n ≤ iSup P from ?_) this
      simp only [stringSpan, iSup_le_iff]
      intro R i hR hi _
      exact ((hpart ⟨⟨R, Nat.lt_succ_of_le hR⟩, ⟨i, Nat.lt_succ_of_le hi⟩⟩ n).trans
        inf_le_left).trans (le_iSup P _)
  · intro z hz
    rw [← DirectSum.sum_support_decompose L.gr z]
    exact sum_mem fun n _ => Submodule.mem_iSup_of_mem n
      (hpart k n (decompose_mem_stringPart h hz n))
  · obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨f * u, hmulU _ f hf u hu, mul_left_comm _ _ _⟩
  · rw [hinf, eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    exact h.eq_zero_of_lt (h.stringPart_le_slopePiece hz)
      (by simp [StringIndex.centre] at hn; omega)
  · simp only [StringIndex.centre] at hn
    have hcp : ∀ {m : ℕ} {u : A}, u ∈ primitiveLift L c l (k.1 : ℕ) m →
        c ^ p * u ∈ primitiveLift L c l (k.1 : ℕ) (p + m) := fun {m u} hu => by
      clear hn
      induction p with
      | zero => simpa using hu
      | succ p ih =>
        rw [pow_succ', mul_assoc, Nat.add_comm p 1, Nat.add_assoc]
        exact mul_mem_primitiveLift (hface c hcF) ih
    refine ⟨fun z hz => ?_, fun z hz z' hz' heq => ?_, fun z hz => ?_⟩
    · rcases hmem _ _ z hz with rfl | ⟨m, rfl, u, hu, rfl⟩
      · simp
      · rw [SetLike.mem_coe, hinf, Nat.add_left_comm, mem_stringPart_add]
        exact ⟨c ^ p * u, hcp hu, mul_left_comm _ _ _⟩
    · rw [← sub_eq_zero]
      have h0 : c ^ p * (z - z') = 0 := by rw [mul_sub]; exact sub_eq_zero.2 heq
      rcases hmem _ _ _ (sub_mem hz hz') with h1 | ⟨m, hm, u, hu, h1⟩
      · exact h1
      · rw [← h1, mul_left_comm] at h0
        have hcu := h.eq_zero_of_pow_mul_eq_zero (hcp hu) (Nat.lt_succ_iff.1 k.2.isLt) h0
        have hlow := mem_weightPiece_of_pow_mul_mem (k := p + m) (C := 1) (y := p) hu.1.1
          (by rw [hcu]; exact zero_mem _)
        rw [← h1, h.eq_zero_of_mem_primitiveLift hu (weightPiece_le (by omega) hlow), mul_zero]
    · rcases hmem _ _ z hz with rfl | ⟨j, hj, v, hv, rfl⟩
      · exact ⟨0, zero_mem _, by simp⟩
      by_cases hpj : p ≤ j
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpj
        obtain ⟨x, hx, hcx⟩ := hd.exists_pow_mul_eq (x := v) (y := p) (n := m)
          (weightPiece_le (by push_cast; omega) hv.1)
        rw [one_mul, one_mul] at hcx
        have hprim :
            l ^ ((k.1 : ℕ) + 1) * x ∈ slopePiece L c ((k.1 : ℕ) + 1) ((k.1 : ℕ) + 1 + m) := by
          refine weightPiece_le (by push_cast; omega)
            (mem_weightPiece_of_pow_mul_mem (k := (k.1 : ℕ) + 1 + (p + m)) (y := p)
              (L.mul_mem (h.slot_pow_mem _) hx.1) ?_)
          rw [mul_left_comm, hcx]
          exact weightPiece_le (by push_cast; omega) (hv.2 ((k.1 : ℕ) + 1) (by omega))
        obtain ⟨u, hu, hxu⟩ := h.exists_primitiveLift
          (weightPiece_le (by omega) hx) hprim
        have hv0 : v - c ^ p * u = 0 := by
          refine h.eq_zero_of_mem_primitiveLift (sub_mem hv (hcp hu)) ?_
          rw [← hcx, ← mul_sub]
          exact weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hxu)
        refine ⟨l ^ (k.2 : ℕ) * u, ?_, ?_⟩
        · rw [SetLike.mem_coe, hinf, show n = (k.2 : ℕ) + m by omega, mem_stringPart_add]
          exact ⟨u, hu, rfl⟩
        · simp only [mul_left_comm (c ^ p), ← sub_eq_zero.1 hv0]
      · obtain rfl : v = 0 := by
          simpa using hd.mul_eq_zero_of_lt (y := p) (weightPiece_le (by omega) hv.1) (by omega)
        exact ⟨0, zero_mem _, by simp⟩
  · refine ⟨fun z hz => ?_, fun z hz z' hz' heq => ?_, fun z hz => ?_⟩
    · rcases hmem _ _ z hz with rfl | ⟨m, hm, u, hu, rfl⟩
      · simp
      · obtain rfl : n = m := by simpa using hm
        rw [SetLike.mem_coe, hinf, mem_stringPart_add]
        exact ⟨u, hu, by simp⟩
    · rw [← sub_eq_zero]
      have h0 : l ^ (i : ℕ) * (z - z') = 0 := by rw [mul_sub]; exact sub_eq_zero.2 heq
      rcases hmem _ _ _ (sub_mem hz hz') with h1 | ⟨m, hm, u, hu, h1⟩
      · exact h1
      · simp only [Fin.val_zero, pow_zero, one_mul] at h1
        rw [← h1] at h0 ⊢
        exact h.eq_zero_of_pow_mul_eq_zero hu (Nat.lt_succ_iff.1 i.isLt) h0
    · rw [SetLike.mem_coe, hinf, mem_stringPart_add] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      refine ⟨u, ?_, rfl⟩
      rw [SetLike.mem_coe, hinf]
      simpa [stringPart] using hu
  · simp only [LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply', mul_right_comm _ (G k a)]
  · obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    simp only [LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply',
      mul_left_comm f, hG k _ hu, hG k _ hv, hG k _ (hmulU _ f hf u hu),
      hG k _ (hmulU _ f hf v hv)]
    ring_nf
  · rcases hmem k n a ha with rfl | ⟨m, rfl, u, hu, rfl⟩
    · simp
    rcases hmem k n' b hb with rfl | ⟨m', rfl, v, hv, rfl⟩
    · simp
    simp only [LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply',
      hG k _ (Submodule.mem_iSup_of_mem m hu), hG k _ (Submodule.mem_iSup_of_mem m' hv)]
    rw [L.deg_mul_eq_zero (L.mul_mem (h.slot_pow_mem _) hu.1.1) hv.1.1, smul_zero]
    simp only [StringIndex.centre, Nat.cast_add] at hnn
    omega
  · rcases hmem k n a ha with rfl | ⟨m, rfl, u, hu, rfl⟩
    · exact absurd rfl hne
    simp only [StringIndex.centre, Nat.cast_add] at hn
    have hu0 : u ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hcu : ∀ j : ℕ, c ^ j * u ∈ U k.1 := fun j => by
      induction j with
      | zero => simpa using Submodule.mem_iSup_of_mem m hu
      | succ j ih => rw [pow_succ', mul_assoc]; exact hmulU _ c hcF _ ih
    have hprim' : c ^ (p + 1) * u = 0 :=
      hinjU _ (k.2 : ℕ) (Nat.lt_succ_iff.1 k.2.isLt) _ (hcu _) (by rw [mul_left_comm]; exact hprim)
    have hpos := primitiveLift_pos hd h hl hHR (p := p) (R := (k.1 : ℕ)) (by omega) hu hu0 hprim'
    simp only [LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply', mul_left_comm (c ^ p),
      hG k _ (hcu p), hG k _ (Submodule.mem_iSup_of_mem m hu), smul_eq_mul]
    rw [show (L.dim - (k.1 : ℕ)) / 2 = m + p / 2 by omega, ← mul_assoc, ← pow_add,
      show p / 2 + (m + p / 2) = m + 2 * (p / 2) by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one, ← mul_assoc, mul_comm (l ^ (k.1 : ℕ))]
    exact hpos

end HodgeRiemann
