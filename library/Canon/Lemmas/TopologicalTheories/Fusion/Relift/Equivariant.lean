/-
Equivariant data onto a fixed summand, scalar on a central subgroup.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralInflation
import Canon.Lemmas.TopologicalTheories.Fusion.CentreEquivariant
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Relifts onto a fixed summand

Let `i` be a summand of a half-braided object and `j` one of another, of the same degree and fixed
by all degrees. Let a central subgroup `N` fix `i`, and let the quotient of the two monoidality
scalars commute on `N`, up to weights `w`. Over an algebraically closed field the regular action
of `G ⧸ N` then carries an equivariant datum from the orbit of `i` to `j` on which `N` acts by
scalars inverse to the weights, up to a constant for each element.

## Main results

* `FarTopology.Fusion.Relift.ratio_cocycle`: the quotient is a cocycle.
* `FarTopology.Fusion.Relift.exists_equivariant`: the datum.
-/

universe u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Relift

open HigherFusion HigherFusion.GradedTwoVect FarTopology.Fusion.TwistedCentre

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {a a' : GradedTwoVect k G}
  (h : TwoHalfBraiding (monoidal ω hω) a) (h' : TwoHalfBraiding (monoidal ω hω) a')

/-- The quotient of the monoidality scalars at two summands. -/
def ratio (g g' : G) (l : a.ι) (j : a'.ι) : kˣ :=
  Units.mk0 _ (coeff_ne_zero' h g g' l) / Units.mk0 _ (coeff_ne_zero' h' g g' j)

/-- The quotient at two summands of one degree, the second fixed, is a cocycle. -/
theorem ratio_cocycle {l : a.ι} {j : a'.ι} (hd : a'.deg j = a.deg l)
    (hj : ∀ g, perm h' g j = j) (g g' g'' : G) :
    ratio h h' g (g' * g'') l j * ratio h h' g' g'' (perm h g l) j =
      ratio h h' (g * g') g'' l j * ratio h h' g g' l j := by
  have e := coeff_cocycle h g g' g'' l
  have e' := coeff_cocycle h' g g' g'' j
  rw [hj, hd] at e'
  ext
  simp only [ratio, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
  have := coeff_ne_zero' h' g (g' * g'') j
  have := coeff_ne_zero' h' g' g'' j
  have := coeff_ne_zero' h' (g * g') g'' j
  have := coeff_ne_zero' h' g g' j
  field_simp
  grind

variable [IsAlgClosed k]

/-- A symmetric quotient on a subgroup fixing the summand is a coboundary there. -/
theorem exists_potential {l : a.ι} {j : a'.ι} (hd : a'.deg j = a.deg l)
    (hj : ∀ g, perm h' g j = j) {N : Subgroup G} (hc : N ≤ Subgroup.center G)
    (hl : ∀ x ∈ N, perm h x l = l)
    (hs : ∀ x ∈ N, ∀ y ∈ N, ratio h h' x y l j = ratio h h' y x l j) :
    ∃ κ : N → kˣ, ∀ x y : N, κ x * κ y = κ (x * y) * ratio h h' x y l j := by
  have hco : ∀ x y z : N, ratio h h' x y l j * ratio h h' (x * y : G) z l j =
      ratio h h' y z l j * ratio h h' x (y * z : G) l j := fun x y z => by
    have e := ratio_cocycle h h' hd hj x y z
    rw [hl _ x.2] at e
    rw [mul_comm, ← e, mul_comm]
  let c := ratio h h' 1 1 l j
  have h1 : ∀ y : N, ratio h h' 1 y l j = c := fun y => by
    have e := hco 1 1 y
    simp only [OneMemClass.coe_one, one_mul] at e
    exact mul_right_cancel e.symm
  let μ : N → N → kˣ := fun x y => ratio h h' x y l j / c
  have hμ : CochainExtension.IsTwisting μ :=
    { cocycle := fun x y z => by
        simp only [μ, div_mul_div_comm, Subgroup.coe_mul]
        rw [hco]
      one_left := fun y => by simp only [μ, OneMemClass.coe_one, h1, div_self']
      one_right := fun y => by
        simp only [μ, OneMemClass.coe_one]
        rw [hs _ y.2 _ N.one_mem, h1, div_self'] }
  obtain ⟨β, ν, hβ, -, hν⟩ := exists_inflated_of_symmetric_units
    (1 : N →* PUnit.{1}) (fun _ => ⟨1, rfl⟩) (fun x _ => Subgroup.mem_center_iff.2 fun y =>
      Subtype.ext (Subgroup.mem_center_iff.1 (hc x.2) y)) hμ
    (fun x _ y => by simp only [μ]; rw [hs _ x.2 _ y.2])
  refine ⟨fun x => c / ν x, fun x y => ?_⟩
  have e := hν x y
  change μ x y * ν x * ν y = β 1 1 * ν (x * y) at e
  rw [hβ.one_left, one_mul] at e
  change c / ν x * (c / ν y) = c / ν (x * y) * ratio h h' x y l j
  rw [← e]
  ext
  simp only [μ, Units.val_mul, Units.val_div_eq_div_val]
  have := (ν x).ne_zero
  have := (ν y).ne_zero
  have := c.ne_zero
  have := (ratio h h' x y l j).ne_zero
  field_simp

variable [Fintype G]

/-- **The equivariant datum onto a fixed summand**, scalar on the central subgroup. -/
theorem exists_equivariant {i : a.ι} {j : a'.ι} (hd : a'.deg j = a.deg i)
    (hj : ∀ g, perm h' g j = j) {N : Subgroup G} (hc : N ≤ Subgroup.center G)
    (hi : ∀ x ∈ N, perm h x i = i) (w : G → a.ι → kˣ)
    (hsym : ∀ x ∈ N, ∀ g, ratio h h' g x i j * w x (perm h g i) = ratio h h' x g i j * w x i) :
    ∃ (f : a ⟶ a') (E : Equivariant h h' f) (c : G → kˣ),
      (∀ b, f.tgt b = j) ∧ Nonempty f.basis ∧ (∀ x ∈ N, ∀ b, E.act x b = b) ∧
        ∀ x ∈ N, ∀ b, E.scalar x b * w x (f.src b) = c x := by
  have : N.Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_center_iff.1 (hc hx) g, mul_inv_cancel_right]
    exact hx⟩
  have hcomm : ∀ (x : N) (g : G), g * (x : G) = x * g := fun x g =>
    Subgroup.mem_center_iff.1 (hc x.2) g
  obtain ⟨κ, hκ⟩ := exists_potential h h' hd hj hc hi fun x hx y hy => by
    have e := hsym x hx y
    rw [hi y hy] at e
    exact (mul_right_cancel e).symm
  let σ : G → N := fun g => ⟨g * (g : G ⧸ N).out⁻¹, by
    have e : ((g * (g : G ⧸ N).out⁻¹ : G) : G ⧸ N) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).1 e⟩
  obtain ⟨ν, hν⟩ : ∃ ν : G → kˣ,
      ∀ (x : N) (g : G), ν (x * g) * ratio h h' x g i j = κ x * ν g := by
    refine ⟨fun g => κ (σ g) / ratio h h' (σ g) (g : G ⧸ N).out i j, fun x g => ?_⟩
    have hq : ((x * g : G) : G ⧸ N) = (g : G ⧸ N) := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 x.2, one_mul]
    have hσ : σ (x * g) = x * σ g := Subtype.ext (by
      simp only [σ, Subgroup.coe_mul, hq, mul_assoc])
    have hg : (σ g : G) * (g : G ⧸ N).out = g := inv_mul_cancel_right _ _
    have e := ratio_cocycle h h' hd hj x (σ g) (g : G ⧸ N).out
    rw [hi _ x.2, hg] at e
    have ek := hκ x (σ g)
    simp only [hσ, hq]
    rw [div_mul_eq_mul_div, mul_div, eq_comm, div_eq_iff_eq_mul, ek, Subgroup.coe_mul,
      div_mul_eq_mul_div, eq_comm, div_eq_iff_eq_mul, mul_assoc]
    simp only [mul_assoc]
    refine congrArg (κ (x * σ g) * ·) ?_
    rw [e, mul_comm]
  let F : G → G → kˣ := fun g t => ratio h h' t g i j * ν (t * g) / ν t
  have hF : ∀ (g : G) {t t' : G}, (t : G ⧸ N) = t' → F g t = F g t' := by
    suffices e : ∀ (g t : G) (x : N), F g (x * t) = F g t by
      intro g t t' htt
      have hx : t' * t⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).1 (by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, htt, mul_inv_cancel])
      rw [← e g t ⟨_, hx⟩]
      change F g (t' * t⁻¹ * t) = _
      rw [inv_mul_cancel_right]
    intro g t x
    have e := ratio_cocycle h h' hd hj x t g
    rw [hi _ x.2] at e
    have e₁ := hν x (t * g)
    have e₂ := hν x t
    rw [← mul_assoc] at e₁
    simp only [F]
    rw [div_eq_div_iff_mul_eq_mul]
    refine mul_right_cancel (b := κ x) ?_
    calc _ = ratio h h' (x * t) g i j * ν (x * t * g) * (κ x * ν t) := by
          ac_rfl
      _ = ν (x * t * g) * ν (x * t) * (ratio h h' (x * t) g i j * ratio h h' x t i j) := by
          rw [← e₂]; ac_rfl
      _ = ν (x * t * g) * ν (x * t) * (ratio h h' x (t * g) i j * ratio h h' t g i j) := by
          rw [e]
      _ = ν (x * t) * (κ x * ν (t * g)) * ratio h h' t g i j := by
          rw [← e₁]; ac_rfl
      _ = _ := by ac_rfl
  have hp : ∀ {t t' : G}, (t : G ⧸ N) = t' → perm h t i = perm h t' i := fun {t t'} htt => by
    have hx : t' * t⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).1 (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, htt, mul_inv_cancel])
    conv_rhs => rw [← inv_mul_cancel_right t' t, perm_mul, hi _ hx]
  let f : a ⟶ a' := ⟨G ⧸ N, fun q => perm h q.out i, fun _ => j, fun q => by
    rw [deg_perm', hd, mul_assoc]
    have hz : a.deg i * q.out = q.out * a.deg i := by
      have e := deg_perm h' q.out j
      rw [hj, hd] at e
      exact e.symm
    rw [hz, inv_mul_cancel_left]⟩
  have hout : ∀ (q : G ⧸ N) (g : G), ((q * (g : G ⧸ N)).out : G ⧸ N) = (q.out * g : G) := fun q g =>
    by rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
  let E : Equivariant h h' f :=
    { act := fun g => Equiv.mulRight (g : G ⧸ N)
      scalar := fun g q => F g q.out
      act_mul := fun g g' q => by
        change q * ((g * g' : G) : G ⧸ N) = q * (g : G ⧸ N) * (g' : G ⧸ N)
        rw [QuotientGroup.mk_mul, mul_assoc]
      src_act := fun g q => by
        change perm h (q * (g : G ⧸ N)).out i = perm h g (perm h q.out i)
        rw [hp (hout q g), perm_mul]
      tgt_act := fun g q => (hj g).symm
      scalar_mul := fun g g' q => by
        change coeff h' g g' j * ((F g q.out : k) * F g' (q * (g : G ⧸ N)).out) =
          (F (g * g') q.out : k) * coeff h g g' (perm h q.out i)
        rw [hF g' (hout q g)]
        have e := ratio_cocycle h h' hd hj q.out g g'
        have e' : F g q.out * F g' (q.out * g) =
            F (g * g') q.out * ratio h h' g g' (perm h q.out i) j := by
          simp only [F, ← mul_assoc q.out]
          rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul]
          calc _ = ratio h h' (q.out * g) g' i j * ratio h h' q.out g i j *
                (ν (q.out * g) * ν (q.out * g * g') * ν q.out) := by ac_rfl
            _ = ratio h h' q.out (g * g') i j * ratio h h' g g' (perm h q.out i) j *
                (ν (q.out * g) * ν (q.out * g * g') * ν q.out) := by rw [e]
            _ = _ := by ac_rfl
        have e'' := congrArg Units.val e'
        simp only [Units.val_mul, ratio, Units.val_div_eq_div_val, Units.val_mk0] at e''
        rw [e'']
        have := coeff_ne_zero' h' g g' j
        field_simp }
  refine ⟨f, E, fun x => if hx : x ∈ N then κ ⟨x, hx⟩ * w x i else 1, fun _ => rfl, ⟨(1 : G ⧸ N)⟩,
    fun x hx q => ?_, fun x hx q => ?_⟩
  · change q * (x : G ⧸ N) = q
    rw [(QuotientGroup.eq_one_iff x).2 hx, mul_one]
  · simp only [dif_pos hx]
    change F x q.out * w x (perm h q.out i) = _
    simp only [F]
    rw [hcomm ⟨x, hx⟩, div_mul_eq_mul_div, div_eq_iff_eq_mul]
    calc _ = ratio h h' q.out x i j * w x (perm h q.out i) * ν (x * q.out) := by ac_rfl
      _ = ν (x * q.out) * ratio h h' x q.out i j * w x i := by rw [hsym x hx]; ac_rfl
      _ = _ := by rw [hν ⟨x, hx⟩]; ac_rfl

end FarTopology.Fusion.Relift

end
