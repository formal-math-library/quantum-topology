/-
The tangles `E i` in a planar algebra and the Jones projections.
-/
import Canon.Lemmas.PlanarAlgebra.TracePositive

/-!
# The tangles `E i` in a planar algebra

The last tangle `E` on both sides of a tangle of the level below closes the last string of that
tangle, and the same holds for the images in a planar algebra, where the image of `E i` has
square the loop parameter times itself and the normalised trace has the Markov property.  In a
C*-planar algebra these images are self-adjoint, so in a spherical C*-planar algebra the image
of `E i` divided by the loop parameter is a projection, the Jones projection, of trace the
inverse square of the loop parameter: the loop parameter is at least one.

## Main definitions

* `PlanarAlgebraB.Presentation.jonesProj`: the Jones projection `e i`, the image of the tangle
  `E i` divided by the loop parameter.

## Main statements

* `PlanarAlgebraB.TangleB.jonesE_mul_addStrand_mul_jonesE`: the last `E` on both sides of a tangle
  closes the last string of the tangle.
* `PlanarAlgebraB.Presentation.IsPlanar.toFun_jonesE_mul_self`: the square of the image of `E i`.
* `PlanarAlgebraB.Presentation.trace_incl_mul_toFun_jonesE`: the Markov property of the normalised
  trace.
* `PlanarAlgebraB.Presentation.IsSpherical.jonesProj_mul_self`,
  `IsPlanar.trace_incl_mul_jonesProj`, `IsCStar.star_jonesProj`: the Jones projections are
  self-adjoint idempotents, and the Markov property for them.
* `PlanarAlgebraB.Presentation.IsCStar.exists_one_le_loopParameter`: the loop parameter of a
  spherical C*-planar algebra is a real number that is at least one.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u}

/-! ### The last tangle `E` and the closing of the last string -/

namespace TangleB

/-- The last `E` below a tangle with one more string, its last string closed around the right,
is the tangle: the closing string straightens. -/
theorem closeRight_addStrand_mul_jonesE {s : Bool} {k : ℕ} (T : TangleB L s (k + 1) (k + 1)) :
    (T.addStrand * jonesE (k + 2) (k + 1)).closeRight = T := by
  rw [closeRight_addStrand_mul, closeRight_jonesE, mul_one]

/-- The last `E` above and below a tangle with one more string closes the last string of the
tangle around the right: `E (k + 1) * T * E (k + 1)` is `E (k + 1)` below the tangle with its
last string closed. -/
theorem jonesE_mul_addStrand_mul_jonesE {s : Bool} {k : ℕ} (T : TangleB L s (k + 1) (k + 1)) :
    jonesE (k + 2) (k + 1) * T.addStrand * jonesE (k + 2) (k + 1) =
      T.closeRight.addStrand.addStrand * jonesE (k + 2) (k + 1) := by
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  have h₁ : Valid (L := L) s (k + 2) [Slice.cup k, Slice.cap k] (k + 2) :=
    valid_cup_cap s (Nat.le_refl _)
  rw [jonesE_succ (Nat.le_refl _) h₁]
  have hB : Valid s k (Slice.cap k :: (t ++ [Slice.cup k])) k :=
    ⟨Nat.le_refl k, (ht.add_right 1).append ⟨Nat.le_refl (k + 2), rfl⟩⟩
  have hR : Valid s (k + 2)
      (Slice.cap k :: (t ++ [Slice.cup k]) ++ [Slice.cup k, Slice.cap k]) (k + 2) :=
    (hB.add_right 2).append h₁
  have hL : Valid s (k + 2) ([Slice.cup k, Slice.cap k] ++ t ++ [Slice.cup k, Slice.cap k])
      (k + 2) :=
    (h₁.append (ht.add_right 1)).append h₁
  show ofWord _ hL = ofWord _ hR
  have e₁ : Slice.cap k :: (t ++ [Slice.cup k]) ++ [Slice.cup k, Slice.cap k] =
      [] ++ ((Slice.cap k :: (t ++ [Slice.cup k])).map (Slice.shift 0) ++
        [(Slice.cup 0 : Slice L)].map (Slice.shift k)) ++ [Slice.cap k] := by
    rw [map_shift_zero]
    simp [Slice.shift_cup]
  have e₂ : [] ++ ([(Slice.cup 0 : Slice L)].map (Slice.shift k) ++
      (Slice.cap k :: (t ++ [Slice.cup k])).map (Slice.shift 0)) ++ [Slice.cap k] =
      [Slice.cup k, Slice.cap k] ++ t ++ [Slice.cup k, Slice.cap k] := by
    rw [map_shift_zero]
    simp [Slice.shift_cup]
  have key := IsotopicB.interchange (s := s) (a := k + 2) (b := k + 2) _ hB [Slice.cup 0] 0 k k
    (Nat.zero_add k).symm (Nat.zero_add k).symm [] [Slice.cap k] (e₁ ▸ hR)
  rw [e₂] at key
  exact ((TangleB.ofWord_congr e₁ hR (e₁ ▸ hR)).trans (key.ofWord_eq (e₁ ▸ hR) hL)).symm

/-- The adjoint of `E i` is `E i`. -/
theorem star_jonesE [∀ k, Star (L k)] {s : Bool} (k i : ℕ) :
    (jonesE k i : TangleB L s k k).star = jonesE k i := by
  unfold jonesE
  split_ifs
  · rfl
  · rfl

end TangleB

/-! ### The images of the tangles `E i` -/

namespace Presentation

section CommRing

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The image of the last `E` on both sides of an element of the level below is the image of the
last `E` times the element with its last string closed around the right. -/
theorem toFun_jonesE_mul_incl_mul_toFun_jonesE (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false (k + 1) (k + 1))) :
    Φ.toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1))) *
        incl (k + 1) (Φ.toFun (k + 1) y) *
        Φ.toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1))) =
      incl (k + 1) (incl k (Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight y))) *
        Φ.toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1))) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg =>
    rw [map_add, map_add, mul_add, add_mul, hf, hg, MonoidAlgebra.mapDomain_add, map_add, map_add,
      map_add, add_mul]
  | single T c =>
    have e : ∀ (j : ℕ) (S : TangleB L false j j),
        MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L false j j) S := by
      intro j S
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, e, map_smul, map_smul, map_smul, map_smul, map_smul,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← Φ.map_addStrand, ← Φ.map_addStrand,
      ← Φ.map_addStrand, ← Φ.toFun_of_mul, ← Φ.toFun_of_mul, ← Φ.toFun_of_mul,
      TangleB.jonesE_mul_addStrand_mul_jonesE]

end CommRing

section Field

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In a planar algebra the square of the image of `E (j + 1)` is the image times the loop
parameter of the shading of the region between the strings `j` and `j + 1`. -/
theorem IsPlanar.toFun_jonesE_mul_self {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    {k j : ℕ} (hk : j + 2 ≤ k) :
    Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k (j + 1))) *
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k (j + 1))) =
      Φ.loopParameter (shade false j) •
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k (j + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h₁ : Valid (L := L) false (m + 2) [Slice.cup j, Slice.cap j] (m + 2) :=
    valid_cup_cap false hk
  have hu : Valid (L := L) false (m + 2) [Slice.cup j] m := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.top, Slice.bot]
    omega
  have hv : Valid (L := L) false m [Slice.cap j] (m + 2) := by
    simp only [Valid, Slice.Fits, Slice.cap, Slice.top, Slice.bot]
    omega
  rw [← Φ.toFun_of_mul, TangleB.jonesE_succ hk h₁]
  exact IsPlanar.toFun_ofWord_loop hΦ hu hv (by omega) (h₁.append h₁)

/-- In a spherical planar algebra the square of the image of `E i` is the loop parameter times
the image. -/
theorem IsSpherical.toFun_jonesE_mul_self {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) {k j : ℕ} (hk : j + 2 ≤ k) :
    Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k (j + 1))) *
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k (j + 1))) =
      Φ.loopParameter false • Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k (j + 1))) := by
  rw [IsPlanar.toFun_jonesE_mul_self hΦ hk, IsSpherical.loopParameter_eq_false hs]

/-- The closure of a combination of tangles with one more string above the last `E` is the
closure of the combination. -/
theorem mapDomain_closure_addStrand_mul_jonesE (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false (k + 1) (k + 1))) :
    MonoidAlgebra.mapDomain (TangleB.closure (k + 2))
        (MonoidAlgebra.mapDomain TangleB.addStrand y *
          MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1))) =
      MonoidAlgebra.mapDomain (TangleB.closure (k + 1)) y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, add_mul, MonoidAlgebra.mapDomain_add, hf, hg,
      MonoidAlgebra.mapDomain_add]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, mul_one]
    show MonoidAlgebra.single (TangleB.closure (k + 1)
      (T.addStrand * TangleB.jonesE (k + 2) (k + 1)).closeRight) c = _
    rw [TangleB.closeRight_addStrand_mul_jonesE]

/-- **The Markov property** of the normalised trace: the trace of an element of the level
`k + 1` times the image of the last `E` of the next level is its trace divided by the loop
parameter. -/
theorem trace_incl_mul_toFun_jonesE (Φ : Presentation K L P incl) (k : ℕ) (a : P (k + 1)) :
    Φ.trace (k + 2) (incl (k + 1) a *
        Φ.toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1)))) =
      (Φ.loopParameter false)⁻¹ * Φ.trace (k + 1) a := by
  obtain ⟨y, rfl⟩ := Φ.surjective (k + 1) a
  rw [← Φ.toFun_mapDomain_addStrand, ← map_mul, Φ.trace_toFun, Φ.trace_toFun,
    mapDomain_closure_addStrand_mul_jonesE, pow_succ' _ (k + 1), mul_assoc]

/-- In a spherical planar algebra the image of the last `E` has normalised trace the inverse of
the loop parameter. -/
theorem IsSpherical.trace_toFun_jonesE {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) (k : ℕ) :
    Φ.trace (k + 2) (Φ.toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1)))) =
      (Φ.loopParameter false)⁻¹ := by
  have h := Φ.trace_incl_mul_toFun_jonesE k 1
  rwa [map_one, one_mul, IsSpherical.trace_one hs hΦ, mul_one] at h

/-- The Jones projection `e i` of a presentation on `k` strings: the image of the tangle `E i`
divided by the loop parameter. -/
noncomputable def jonesProj (Φ : Presentation K L P incl) (k i : ℕ) : P k :=
  (Φ.loopParameter false)⁻¹ • Φ.toFun k (MonoidAlgebra.of K _ (TangleB.jonesE k i))

/-- In a spherical planar algebra the Jones projections are idempotents. -/
theorem IsSpherical.jonesProj_mul_self {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) {k j : ℕ} (hk : j + 2 ≤ k) :
    Φ.jonesProj k (j + 1) * Φ.jonesProj k (j + 1) = Φ.jonesProj k (j + 1) := by
  unfold jonesProj
  rw [smul_mul_smul_comm, IsSpherical.toFun_jonesE_mul_self hs hΦ hk, smul_smul, mul_assoc,
    inv_mul_cancel₀ (IsPlanar.loopParameter_ne_zero hΦ false), mul_one]

/-- The Markov property of the normalised trace of a planar algebra, for the Jones projection:
the trace of an element of the level `k + 1` times the last Jones projection of the next level
is its trace divided by the square of the loop parameter. -/
theorem IsPlanar.trace_incl_mul_jonesProj {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (k : ℕ) (a : P (k + 1)) :
    Φ.trace (k + 2) (incl (k + 1) a * Φ.jonesProj (k + 2) (k + 1)) =
      (Φ.loopParameter false)⁻¹ ^ 2 * Φ.trace (k + 1) a := by
  unfold jonesProj
  rw [mul_smul_comm, IsPlanar.trace_smul hΦ, Φ.trace_incl_mul_toFun_jonesE, ← mul_assoc, sq]

/-- In a spherical planar algebra the last Jones projection has normalised trace the inverse of
the square of the loop parameter. -/
theorem IsSpherical.trace_jonesProj {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) (k : ℕ) :
    Φ.trace (k + 2) (Φ.jonesProj (k + 2) (k + 1)) = (Φ.loopParameter false)⁻¹ ^ 2 := by
  have h := IsPlanar.trace_incl_mul_jonesProj hΦ k 1
  rwa [map_one, one_mul, IsSpherical.trace_one hs hΦ, mul_one] at h

end Field

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- In a C*-planar algebra the image of `E i` is self-adjoint. -/
theorem IsCStar.star_toFun_jonesE {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar) (k i : ℕ) :
    star (Φ.toFun k (MonoidAlgebra.of 𝕜 _ (TangleB.jonesE k i))) =
      Φ.toFun k (MonoidAlgebra.of 𝕜 _ (TangleB.jonesE k i)) := by
  rw [← hc.2.2.2.1 k, MonoidAlgebra.of_apply, TangleB.starCombination_single, map_one,
    TangleB.star_jonesE]

/-- In a C*-planar algebra the Jones projections are self-adjoint. -/
theorem IsCStar.star_jonesProj {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (k i : ℕ) : star (Φ.jonesProj k i) = Φ.jonesProj k i := by
  obtain ⟨δ, -, hδ⟩ := IsCStar.loopParameter_pos hc false
  unfold jonesProj
  rw [star_smul, IsCStar.star_toFun_jonesE hc, hδ, star_inv₀, RCLike.star_def,
    RCLike.conj_ofReal]

/-- **The loop parameter of a spherical C*-planar algebra is at least one**: the complement of
the first Jones projection is a projection, of trace one minus the inverse square of the loop
parameter, and the normalised trace is positive. -/
theorem IsCStar.one_le_of_loopParameter_eq {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) {δ : ℝ} (hδ : 0 < δ) (hloop : Φ.loopParameter false = (δ : 𝕜)) :
    1 ≤ δ := by
  have h1 : star (Φ.jonesProj 2 1) = Φ.jonesProj 2 1 := IsCStar.star_jonesProj hc 2 1
  have h2 : Φ.jonesProj 2 1 * Φ.jonesProj 2 1 = Φ.jonesProj 2 1 :=
    IsSpherical.jonesProj_mul_self hs hc.1 (k := 2) (j := 0) (Nat.le_refl 2)
  have h3 : star (1 - Φ.jonesProj 2 1) * (1 - Φ.jonesProj 2 1) = 1 - Φ.jonesProj 2 1 := by
    rw [star_sub, star_one, h1, mul_sub, mul_one, sub_mul, one_mul, h2, sub_self, sub_zero]
  have h4 : Φ.trace 2 (Φ.jonesProj 2 1) = (Φ.loopParameter false)⁻¹ ^ 2 :=
    IsSpherical.trace_jonesProj hs hc.1 0
  have h5 : Φ.trace 2 (1 - Φ.jonesProj 2 1) = ((1 - δ⁻¹ ^ 2 : ℝ) : 𝕜) := by
    rw [sub_eq_add_neg, IsPlanar.trace_add hc.1, ← neg_one_smul 𝕜 (Φ.jonesProj 2 1),
      IsPlanar.trace_smul hc.1, IsSpherical.trace_one hs hc.1, h4, hloop]
    push_cast
    ring
  obtain ⟨r, hr, hre⟩ := IsCStar.trace_star_mul_self hc 2 (1 - Φ.jonesProj 2 1)
  rw [h3, h5] at hre
  have h6 : 1 - δ⁻¹ ^ 2 = r := RCLike.ofReal_injective hre
  have h7 : δ⁻¹ ≤ 1 := by
    have h8 : 0 < δ⁻¹ := inv_pos.mpr hδ
    nlinarith
  exact (inv_le_one₀ hδ).mp h7

/-- The loop parameter of a spherical C*-planar algebra is a real number that is at least
one. -/
theorem IsCStar.exists_one_le_loopParameter {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) : ∃ δ : ℝ, 1 ≤ δ ∧ Φ.loopParameter false = (δ : 𝕜) := by
  obtain ⟨δ, hδ, hloop⟩ := IsCStar.loopParameter_pos hc false
  exact ⟨δ, IsCStar.one_le_of_loopParameter_eq hc hs hδ hloop, hloop⟩

end CStar

end Presentation

end PlanarAlgebraB
