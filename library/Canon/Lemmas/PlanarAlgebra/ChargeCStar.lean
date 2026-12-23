/-
The presentation by charges as a C*-planar algebra that need not be spherical.
-/
import Canon.Lemmas.PlanarAlgebra.ChargeValues
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.TracePositive
import Mathlib.Analysis.RCLike.Basic

/-!
# The presentation by charges as a C*-planar algebra

Reflection preserves the charge of a tangle with as many end points below as above, so for a
positive real unit the presentation by charges is a C*-planar algebra.

## Main results

* `PlanarAlgebraB.Presentation.ofCharge_isCStar`: the C*-planar algebras given by charges.
-/

universe u

namespace PlanarAlgebraB

section ChargeStar

variable {L : ℕ → Type u} [∀ k, Star (L k)]

/-- Reflecting a slice adds one to the charge of a cup and removes one from that of a cap, read
twice. -/
theorem Slice.two_mul_charge_star (s : Bool) (g : Slice L) :
    2 * g.star.charge s = 2 * g.charge s + g.top - g.bot := by
  rcases g with ⟨i, (_ | _) | x⟩
  · show 2 * (if shade s (i + 1) then (1 : ℤ) else 0) =
      2 * (if shade s (i + 1) then (0 : ℤ) else -1) + ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)
    cases shade s (i + 1) <;> simp
  · show 2 * (if shade s (i + 1) then (0 : ℤ) else -1) =
      2 * (if shade s (i + 1) then (1 : ℤ) else 0) + ((0 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)
    cases shade s (i + 1) <;> simp
  · show 2 * (0 : ℤ) = 2 * 0 + (x.1 : ℤ) - x.1
    ring

/-- Twice the charge of a reflected list of slices. -/
theorem two_mul_charge_starWord {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    2 * charge s (starWord w) = 2 * charge s w + a - b := by
  induction w generalizing a with
  | nil =>
    have h' : a = b := h
    subst h'
    show 2 * (0 : ℤ) = 2 * 0 + (a : ℤ) - a
    ring
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have htop := hg.pos_add_top_le
    have e : ((a - g.top + g.bot : ℕ) : ℤ) = (a : ℤ) - g.top + g.bot := by
      have : g.top ≤ a := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [starWord_cons, charge_append, charge_cons, charge_cons, charge_nil, mul_add, ih hw, e,
      add_zero, Slice.two_mul_charge_star]
    ring

/-- A tangle with as many end points below as above and its adjoint have the same charge. -/
theorem charge_tangle_star {s : Bool} {k : ℕ} (T : TangleB L s k k) :
    T.star.charge = T.charge := by
  obtain ⟨w, hw⟩ := T
  have h := two_mul_charge_starWord hw
  show charge s (starWord w) = charge s w
  omega

end ChargeStar

variable {𝕜 : Type*} [RCLike 𝕜] (L : ℕ → Type u) [∀ k, InvolutiveStar (L k)] (c : 𝕜ˣ)

/-- With a real unit the presentation by charges respects adjoints. -/
theorem Presentation.ofCharge_toFun_starCombination (hc : star (c : 𝕜) = c) (k : ℕ)
    (y : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    (Presentation.ofCharge L c).toFun k (TangleB.starCombination y) =
      star ((Presentation.ofCharge L c).toFun k y) := by
  simp only [Presentation.ofCharge_toFun]
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [TangleB.starCombination_zero, map_zero, star_zero]
  | add f g hf hg => rw [TangleB.starCombination_add, map_add, map_add, hf, hg, star_add]
  | single T a =>
    rw [TangleB.starCombination_single, chargeFun_single, chargeFun_single, charge_tangle_star,
      star_mul', Units.val_zpow_eq_zpow_val, star_zpow₀, hc]
    rfl

omit [∀ k, InvolutiveStar (L k)] in
/-- Closing all strings multiplies by a unit, so the presentation by charges is non-degenerate. -/
theorem Presentation.ofCharge_isNondegenerate : (Presentation.ofCharge L c).IsNondegenerate := by
  intro k x hx
  obtain ⟨A, -⟩ := AnnularTangle.exists_act_eq_closure_mul (1 : TangleB L false k k)
  obtain ⟨n, hn⟩ := A.exists_charge_act
  have key : ∀ y : MonoidAlgebra 𝕜 (TangleB L false k k),
      chargeFun c 0 (MonoidAlgebra.mapDomain A.act y) = ((c ^ n : 𝕜ˣ) : 𝕜) * chargeFun c k y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg, mul_add]
    | single T a =>
      rw [MonoidAlgebra.mapDomain_single, chargeFun_single, chargeFun_single, hn, zpow_add,
        Units.val_mul]
      ring
  have h1 : chargeFun c 0 (MonoidAlgebra.mapDomain A.act x) = 0 := hx A
  rw [key] at h1
  exact (Units.mul_right_eq_zero _).mp h1

/-- For a positive unit the presentation by charges is a C*-planar algebra. -/
theorem Presentation.ofCharge_isCStar {r : ℝ} (hr : 0 < r) (hc : (c : 𝕜) = (r : 𝕜)) :
    (Presentation.ofCharge L c).IsCStar := by
  have hstar : star (c : 𝕜) = c := by rw [hc, RCLike.star_def, RCLike.conj_ofReal]
  refine ⟨Presentation.ofCharge_isPlanar L c, fun k => inferInstanceAs (Module.Finite 𝕜 𝕜),
    Presentation.ofCharge_isNondegenerate L c, Presentation.ofCharge_toFun_starCombination L c hstar,
    fun k y => ?_⟩
  let m : ℤ := charge (shade false k) ((List.range k).map (Slice.cap (L := L))) +
    charge (shade false k) ((List.range k).reverse.map (Slice.cup (L := L)))
  have hclose : ∀ T : TangleB L false k k, (TangleB.closureLeft k T).charge = m + T.charge := by
    rintro ⟨w, hw⟩
    show charge (shade false k) ((List.range k).map Slice.cap ++ (w.map (Slice.shift k) ++
      (List.range k).reverse.map Slice.cup)) = _ + charge false w
    rw [charge_append, charge_append, charge_map_shift, shade_shade]
    ring
  have hpf : ∀ z : MonoidAlgebra 𝕜 (TangleB L false k k),
      (Presentation.ofCharge L c).partitionFunction (shade false k)
          (MonoidAlgebra.mapDomain (TangleB.closureLeft k) z) =
        ((c ^ m : 𝕜ˣ) : 𝕜) * (Presentation.ofCharge L c).toFun k z := by
    intro z
    rw [Presentation.ofCharge_toFun]
    induction z using MonoidAlgebra.induction_linear with
    | zero =>
      have h := Presentation.IsPlanar.partitionFunction_smul (Presentation.ofCharge_isPlanar L c)
        (shade false k) (0 : 𝕜) (0 : MonoidAlgebra 𝕜 (TangleB L (shade false k) 0 0))
      rw [MonoidAlgebra.mapDomain_zero, map_zero, mul_zero]
      rwa [zero_smul, zero_mul] at h
    | add f g hf hg =>
      rw [MonoidAlgebra.mapDomain_add,
        Presentation.IsPlanar.partitionFunction_add (Presentation.ofCharge_isPlanar L c), hf, hg,
        map_add, mul_add]
    | single T a =>
      rw [MonoidAlgebra.mapDomain_single,
        show (MonoidAlgebra.single (TangleB.closureLeft k T) a :
            MonoidAlgebra 𝕜 (TangleB L (shade false k) 0 0)) =
          a • MonoidAlgebra.of 𝕜 _ (TangleB.closureLeft k T) by simp,
        Presentation.IsPlanar.partitionFunction_smul (Presentation.ofCharge_isPlanar L c),
        Presentation.ofCharge_partitionFunction_of, chargeFun_single, hclose, zpow_add,
        Units.val_mul]
      ring
  refine ⟨r ^ m * ‖(Presentation.ofCharge L c).toFun k y‖ ^ 2,
    mul_nonneg (zpow_nonneg hr.le m) (sq_nonneg _), ?_⟩
  rw [hpf, map_mul, Presentation.ofCharge_toFun_starCombination L c hstar, RCLike.star_def,
    RCLike.conj_mul, Units.val_zpow_eq_zpow_val, hc, RCLike.ofReal_mul, RCLike.ofReal_zpow,
    RCLike.ofReal_pow]

end PlanarAlgebraB
