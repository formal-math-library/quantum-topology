/-
Two families with the bracket of the specialised elliptic Hall algebra on the half plane.
-/
import Canon.Lemmas.EllipticHall.Bracket
import Canon.Lemmas.SkeinStructure.EllipticHall.Generation
import Canon.Lemmas.SkeinStructure.TorusSkein.Relations

/-!
# Families with the bracket are fixed by two lines

Let `B` satisfy `[B_x, B_y] = {det x y} B_(x+y)` and let `W` satisfy it on the empty triangles of
the half plane with a primitive side.  If a linear map `ι` carries `W_(1,0)` to a multiple `l` of
`B_(1,0)` and every `W_(0,k)` to the multiple `m^k` of `B_(0,k)` up to a constant, then it carries
`W_z` to `l^a m^b` times `B_z` for `z = (a, b)` with `a > 0`, as constants drop out of commutators.

## Main results

* `SkeinStructure.satisfiesBracket_of_triangle`: the bracket of the rescaled generators from the
  relation of an empty triangle.
* `SkeinStructure.intertwines_of_bracket`: the comparison.
-/

noncomputable section

namespace SkeinStructure

open EllipticHall

variable {K : Type*} [Field K]

/-- From `[U_y, U_x] = sign (det x y) [d(x+y)]² U_(x+y)` on an empty triangle to the bracket of
`W_z = (s^(-d) - s^d) U_z`. -/
theorem satisfiesBracket_of_triangle {A : Type*} [Ring A] [Algebra K A] (s : Kˣ)
    {U : ℤ × ℤ → A} {x y : ℤ × ℤ} (hx : deg x = 1) (he : IsEmptyTriangle x y)
    (h : U y * U x - U x * U y = ((Int.sign (EllipticHall.det x y) : K) *
      QuantumGroup.qInt s (deg (x + y) : ℤ) ^ 2) • U (x + y)) :
    SatisfiesBracket s (fun z => qDiff s (-(deg z : ℤ)) • U z) x y := by
  unfold SatisfiesBracket
  dsimp only
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, DiagonalAlgebra.triangle_coeff s hx he,
    mul_comm (qDiff s (-(deg y : ℤ))), ← smul_sub, ← neg_sub (U y * U x), h, smul_neg, smul_smul,
    neg_smul]

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable {s l m : Kˣ} {B : ℤ × ℤ → Module.End K N} {W : ℤ × ℤ → Module.End K M}

/-- A family with the bracket is carried by `ι` to another one on the half plane as soon as it is
on `(1, 0)` and, up to constants, on the vertical line. -/
theorem intertwines_of_bracket (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (ι : M →ₗ[K] N)
    (hB : ∀ x y, SatisfiesBracket s B x y)
    (hW : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 → SatisfiesBracket s W x y)
    (h10 : ∀ a, B (1, 0) (ι a) = (l : K) • ι (W (1, 0) a))
    (h0 : ∀ k : ℤ, k ≠ 0 → ∃ e : K, ∀ a,
      B (0, k) (ι a) = ((m ^ k : Kˣ) : K) • ι (W (0, k) a) + e • ι a)
    {z : ℤ × ℤ} (hz : 0 < z.1) (a : M) :
    B z (ι a) = ((l ^ z.1 * m ^ z.2 : Kˣ) : K) • ι (W z a) := by
  suffices h : ∀ z : Index, 0 ≤ (z : ℤ × ℤ).1 → ∃ e : K, (0 < (z : ℤ × ℤ).1 → e = 0) ∧
      ∀ a, B z (ι a) = ((l ^ (z : ℤ × ℤ).1 * m ^ (z : ℤ × ℤ).2 : Kˣ) : K) • ι (W z a) + e • ι a by
    obtain ⟨e, he, h⟩ := h ⟨z, fun h => hz.ne' (congrArg Prod.fst h)⟩ hz.le
    rw [h a, he hz, zero_smul, add_zero]
  intro z hz
  refine halfPlane_induction (P := fun z : Index => ∃ e : K, (0 < (z : ℤ × ℤ).1 → e = 0) ∧
      ∀ a, B z (ι a) = ((l ^ (z : ℤ × ℤ).1 * m ^ (z : ℤ × ℤ).2 : Kˣ) : K) • ι (W z a) + e • ι a)
    ?_ ?_ ?_ z hz
  · intro z h
    have hk : (z : ℤ × ℤ).2 ≠ 0 := fun hk => z.2 (Prod.ext h hk)
    obtain ⟨e, he⟩ := h0 _ hk
    refine ⟨e, fun h' => absurd h h'.ne', fun a => ?_⟩
    rw [show (z : ℤ × ℤ) = (0, (z : ℤ × ℤ).2) from Prod.ext h rfl, he a]
    simp
  · intro z h
    refine ⟨0, fun _ => rfl, fun a => ?_⟩
    rw [h, h10]
    simp
  · intro x y z hx he hxy hx0 hy0 hxP hyP _
    refine ⟨0, fun _ => rfl, fun a => ?_⟩
    obtain ⟨e, -, hxB⟩ := hxP
    obtain ⟨f, -, hyB⟩ := hyP
    have hq : qDiff s (EllipticHall.det (x : ℤ × ℤ) y) ≠ 0 := qDiff_ne_zero s hs he.1
    have e1 := LinearMap.congr_fun (hB (x : ℤ × ℤ) y) (ι a)
    have e2 := congrArg ι (LinearMap.congr_fun (hW _ _ hx he hx0 hy0) a)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sub,
      map_smul] at e1 e2
    rw [zero_smul, add_zero]
    refine smul_right_injective N hq ?_
    show qDiff s _ • _ = qDiff s _ • _
    rw [smul_comm, hxy, ← e1, ← e2]
    simp only [hxB, hyB, map_add, map_smul, Prod.fst_add, Prod.snd_add, zpow_add,
      Units.val_mul]
    module

end SkeinStructure

end
