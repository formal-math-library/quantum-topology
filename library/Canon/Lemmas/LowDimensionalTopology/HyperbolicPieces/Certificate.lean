/-
Certificates of lattices of hyperbolic 3-space: finitely many inequalities and identities.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeOfCovering
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Translations
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Certificates of lattices

A certificate for a representation `ρ` of a group `G` in the isometries of hyperbolic 3-space
consists of a base point, radii, finite lists of elements and, for each cusp, a null vector, two
translations and the remaining elements of the stabiliser.  Its conditions are inequalities
between finitely many Lorentz products and distances, identities in `G`, and one covering of a
closed ball.  They imply that the lists are complete, that `ρ` is faithful and that a torsion-free
normal subgroup of finite index maps onto a torsion-free lattice.

The radius of the balls is `log Q`, the room is `log q`, and `C` is the hyperbolic cosine of the
radius of the ball that is covered.

## Main definitions

* `LowDimensionalTopology.LatticeData`, `LowDimensionalTopology.LatticeData.IsCertificate`.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.mem_ball_list`, `injective`,
  `isTorsionFreeLattice`, `exists_near_or_mem`, `eq_of_meet`.
-/

open Real Set Metric Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord Pointwise

noncomputable section

namespace LowDimensionalTopology

/-- The data of a certificate of a lattice. -/
structure LatticeData (G J : Type*) where
  /-- The base point. -/
  center : (HalfSpaceModel 2)
  /-- The exponential of the radius of the balls. -/
  bigRadius : ℝ
  /-- The exponential of the room. -/
  room : ℝ
  /-- The hyperbolic cosine of the radius of the covered ball. -/
  coverCosh : ℝ
  /-- The elements that may move the ball onto one meeting it. -/
  nearList : Finset G
  /-- The elements whose balls cover. -/
  coverList : Finset G
  /-- Representatives of the translates of each horoball that may meet the ball. -/
  cuspList : J → Finset G
  /-- Representatives of the translates of each horoball that cover. -/
  coverCusps : J → Finset G
  /-- The null vector of each cusp. -/
  null : J → (ℝ × EuclideanSpace ℝ (Fin 3))
  /-- The vector of the first translation. -/
  fstVec : J → (ℝ × EuclideanSpace ℝ (Fin 3))
  /-- The vector of the second translation. -/
  sndVec : J → (ℝ × EuclideanSpace ℝ (Fin 3))
  /-- The first translation. -/
  fstGen : J → G
  /-- The second translation. -/
  sndGen : J → G
  /-- The elements of the stabiliser up to translations. -/
  stabList : J → Finset G
  /-- The bound on the exponents of short translations. -/
  bound : J → ℕ

namespace LatticeData

variable {G J : Type*} [Group G] (D : LatticeData G J)

/-- The stabiliser of a cusp. -/
def stab (j : J) : Subgroup G :=
  Subgroup.closure ({D.fstGen j, D.sndGen j} ∪ (D.stabList j : Set G))

/-- The hyperbolic cosine of twice the radius. -/
def twiceCosh : ℝ := (D.bigRadius ^ 2 + (D.bigRadius ^ 2)⁻¹) / 2

/-- The null vector of a translate of a cusp. -/
def nullAt (ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (j : J) (g : G) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) := linearRep (ρ g) (D.null j)

/-- The conditions on a certificate, for a subgroup `K` that holds the translations. -/
structure IsCertificate (ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (K : Subgroup G) : Prop
    where
  /-- The radius is positive. -/
  one_lt_bigRadius : 1 < D.bigRadius
  /-- The room is positive. -/
  one_lt_room : 1 < D.room
  /-- The covered ball holds the ball. -/
  ball_le : (D.bigRadius + D.bigRadius⁻¹) / 2 ≤ D.coverCosh
  /-- The cusp vectors are null and future. -/
  isFutureNull : ∀ j, IsFutureNull (D.null j)
  /-- The first vector is horospherical. -/
  fstVec_perp : ∀ j, lorentzProd (D.fstVec j) (D.null j) = 0
  /-- The second vector is horospherical. -/
  sndVec_perp : ∀ j, lorentzProd (D.sndVec j) (D.null j) = 0
  /-- The two vectors are independent. -/
  gram_pos : ∀ j, 0 < gram (D.fstVec j) (D.sndVec j)
  /-- The first generator is the first translation. -/
  isTranslation_fst : ∀ j, IsTranslation (D.null j) (D.fstVec j) (ρ (D.fstGen j))
  /-- The second generator is the second translation. -/
  isTranslation_snd : ∀ j, IsTranslation (D.null j) (D.sndVec j) (ρ (D.sndGen j))
  /-- The translations lie in the subgroup. -/
  fstGen_mem : ∀ j, D.fstGen j ∈ K
  /-- The other elements of the stabiliser fix the null vector. -/
  stabList_fix : ∀ j, ∀ t ∈ D.stabList j, linearRep (ρ t) (D.null j) = D.null j
  /-- The stabiliser is that of translations times the list. -/
  stab_eq : ∀ j, ∀ p ∈ D.stab j, ∃ k l : ℤ, ∃ t ∈ D.stabList j,
    p = D.fstGen j ^ k * D.sndGen j ^ l * t
  /-- The identity is listed. -/
  one_mem : (1 : G) ∈ D.nearList
  /-- The list is symmetric. -/
  inv_mem : ∀ u ∈ D.nearList, u⁻¹ ∈ D.nearList
  /-- Products of listed elements that may meet the ball are listed. -/
  mul_mem : ∀ u ∈ D.nearList, ∀ v ∈ D.nearList,
    cosh (dist (ρ (u * v) D.center) D.center) < D.twiceCosh → u * v ∈ D.nearList
  /-- Listed elements carry listed horoballs to listed ones if these may meet the ball. -/
  mul_coset_mem : ∀ j, ∀ u ∈ D.nearList, ∀ f ∈ D.cuspList j,
    cosh (dist (ρ u D.center) D.center) < D.twiceCosh →
      level D.center (D.nullAt ρ j (u * f)) < D.bigRadius →
        ∃ f' ∈ D.cuspList j, (u * f)⁻¹ * f' ∈ D.stab j
  /-- Balls at one listed horoball that may meet are listed. -/
  mul_inv_mem : ∀ j, ∀ f ∈ D.cuspList j, ∀ f' ∈ D.cuspList j, ∀ t ∈ D.stabList j, ∀ k l : ℤ,
    |k| ≤ D.bound j → |l| ≤ D.bound j →
      cosh (dist (ρ (f * (D.fstGen j ^ k * D.sndGen j ^ l * t) * f'⁻¹) D.center) D.center) <
        D.twiceCosh → f * (D.fstGen j ^ k * D.sndGen j ^ l * t) * f'⁻¹ ∈ D.nearList
  /-- Longer translations move further than twice the radius. -/
  bound_le : ∀ j, ∀ f ∈ D.cuspList j, ∀ f' ∈ D.cuspList j, ∀ t ∈ D.stabList j,
    D.bigRadius ^ 2 * cosh (dist (ρ f⁻¹ D.center) (ρ (t * f'⁻¹) D.center)) ≤
      1 + level (ρ (t * f'⁻¹) D.center) (D.null j) ^ 2 * gram (D.fstVec j) (D.sndVec j) *
        ((D.bound j : ℝ) + 1) ^ 2 / (2 * (-lorentzProd (D.fstVec j) (D.fstVec j) +
          -lorentzProd (D.sndVec j) (D.sndVec j)))
  /-- Different listed horoballs are disjoint. -/
  eq_of_inter : ∀ i j, ∀ f ∈ D.cuspList i, ∀ f' ∈ D.cuspList j,
    lorentzProd (D.nullAt ρ i f) (D.nullAt ρ j f') < 2 → i = j ∧ f⁻¹ * f' ∈ D.stab i
  /-- The closed ball is covered with room. -/
  cover : ∀ x, cosh (dist x D.center) ≤ D.coverCosh →
    (∃ w ∈ D.coverList, dist x (ρ w D.center) + log D.room ≤ log D.bigRadius) ∨
      ∃ j, ∃ f ∈ D.coverCusps j, D.room * level x (D.nullAt ρ j f) ≤ 1
  /-- The covered ball reaches the bands of the horoballs modulo the translations. -/
  band_le : ∀ j, ((level D.center (D.null j))⁻¹ + level D.center (D.null j) * D.room +
    level D.center (D.null j) * (-lorentzProd (D.fstVec j) (D.fstVec j) +
      -lorentzProd (D.sndVec j) (D.sndVec j)) / 2) / 2 ≤ D.coverCosh
  /-- Covering balls that may meet the ball are listed. -/
  coverList_ball : ∀ w ∈ D.coverList,
    cosh (dist (ρ w D.center) D.center) < D.twiceCosh → w ∈ D.nearList
  /-- Covering balls that may meet a horoball are listed. -/
  coverList_cusp : ∀ w ∈ D.coverList, ∀ j, level (ρ w D.center) (D.null j) < D.bigRadius →
    ∃ f ∈ D.cuspList j, (w⁻¹)⁻¹ * f ∈ D.stab j
  /-- Covering horoballs that may meet the ball are listed. -/
  coverCusps_ball : ∀ i, ∀ f ∈ D.coverCusps i, level D.center (D.nullAt ρ i f) < D.bigRadius →
    ∃ f' ∈ D.cuspList i, f⁻¹ * f' ∈ D.stab i
  /-- Covering horoballs are equal to or disjoint from the horoballs of the cusps. -/
  coverCusps_cusp : ∀ i, ∀ f ∈ D.coverCusps i, ∀ j,
    D.nullAt ρ i f = D.null j ∨ 2 ≤ lorentzProd (D.nullAt ρ i f) (D.null j)
  /-- Each cusp has a translate at the ball. -/
  exists_coset : ∀ j, ∃ f ∈ D.cuspList j, level D.center (D.nullAt ρ j f) < D.bigRadius
  /-- The elements whose balls meet the ball generate. -/
  closure_eq_top : Subgroup.closure
    {u | u ∈ D.nearList ∧ cosh (dist (ρ u D.center) D.center) < D.twiceCosh} = ⊤
  /-- No listed element other than the identity acts trivially. -/
  eq_one_of_map_eq_one : ∀ u ∈ D.nearList, ρ u = 1 → u = 1

namespace IsCertificate

variable {D} {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}
    (h : D.IsCertificate ρ K)

include h

theorem bigRadius_pos : 0 < D.bigRadius := one_pos.trans h.one_lt_bigRadius

theorem cosh_twice_log : cosh (2 * log D.bigRadius) = D.twiceCosh := by
  rw [two_mul, ← log_mul h.bigRadius_pos.ne' h.bigRadius_pos.ne', cosh_log
    (mul_pos h.bigRadius_pos h.bigRadius_pos), twiceCosh, sq]

theorem cosh_dist_lt_of_meet {x y : HalfSpaceModel 2}
    (hxy : (ball x (log D.bigRadius) ∩ ball y (log D.bigRadius)).Nonempty) :
    cosh (dist y x) < D.twiceCosh := by
  obtain ⟨z, hz, hz'⟩ := hxy
  rw [← h.cosh_twice_log, cosh_lt_cosh, abs_of_nonneg dist_nonneg,
    abs_of_pos (mul_pos two_pos (log_pos h.one_lt_bigRadius))]
  linarith [dist_triangle_left y x z, mem_ball.1 hz, mem_ball.1 hz']

theorem meet_of_cosh_dist_lt {x y : HalfSpaceModel 2} (hxy : cosh (dist y x) < D.twiceCosh) :
    (ball x (log D.bigRadius) ∩ ball y (log D.bigRadius)).Nonempty := by
  rw [← h.cosh_twice_log, cosh_lt_cosh, abs_of_nonneg dist_nonneg,
    abs_of_pos (mul_pos two_pos (log_pos h.one_lt_bigRadius)), dist_comm] at hxy
  exact inter_ball_nonempty hxy

theorem level_lt_of_meet {n : (ℝ × EuclideanSpace ℝ (Fin 3))} (hn : IsFutureNull n)
    {x : HalfSpaceModel 2}
    (hx : (ball x (log D.bigRadius) ∩ horoball n).Nonempty) : level x n < D.bigRadius := by
  simpa [exp_log h.bigRadius_pos] using level_lt_exp_of_meet hn hx

theorem linearRep_null_of_mem {j : J} {p : G} (hp : p ∈ D.stab j) :
    linearRep (ρ p) (D.null j) = D.null j := by
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain (rfl | rfl) | hx := hx
    · exact (h.isTranslation_fst j).linearRep_null (h.isFutureNull j).1 (h.fstVec_perp j)
    · exact (h.isTranslation_snd j).linearRep_null (h.isFutureNull j).1 (h.sndVec_perp j)
    · exact h.stabList_fix j x hx
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, map_mul, mul_apply_eq_comp, hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx, map_inv, linearRep_inv_apply]

theorem image_horoball_of_mem {j : J} {p : G} (hp : p ∈ D.stab j) :
    ρ p '' horoball (D.null j) = horoball (D.null j) := by
  rw [image_horoball, h.linearRep_null_of_mem hp]

theorem isTranslation_zpow_mul (j : J) (k l : ℤ) :
    IsTranslation (D.null j) ((k : ℝ) • D.fstVec j + (l : ℝ) • D.sndVec j)
      (ρ (D.fstGen j ^ k * D.sndGen j ^ l)) := by
  rw [map_mul, map_zpow, map_zpow]
  have hn := (h.isFutureNull j).1
  exact ((h.isTranslation_fst j).zpow hn (h.fstVec_perp j) k).mul hn
    (by simp [h.fstVec_perp j]) (by simp [h.sndVec_perp j])
    ((h.isTranslation_snd j).zpow hn (h.sndVec_perp j) l)

omit h in
theorem zpow_mul_mem_stab (j : J) (k l : ℤ) : D.fstGen j ^ k * D.sndGen j ^ l ∈ D.stab j :=
  (D.stab j).mul_mem
    ((D.stab j).zpow_mem (Subgroup.subset_closure (Or.inl (Or.inl rfl))) k)
    ((D.stab j).zpow_mem (Subgroup.subset_closure (Or.inl (Or.inr rfl))) l)

theorem sum_self_pos (j : J) :
    0 < -lorentzProd (D.fstVec j) (D.fstVec j) + -lorentzProd (D.sndVec j) (D.sndVec j) := by
  have hb := lorentzProd_self_nonpos (h.isFutureNull j) (h.fstVec_perp j)
  have hc := lorentzProd_self_nonpos (h.isFutureNull j) (h.sndVec_perp j)
  have hg := h.gram_pos j
  rw [gram] at hg
  rcases hb.lt_or_eq with hb | hb
  · linarith
  · rw [hb, zero_mul] at hg
    linarith [sq_nonneg (lorentzProd (D.fstVec j) (D.sndVec j))]

/-- Long translations separate the balls at two listed horoballs. -/
theorem twiceCosh_le_of_long {j : J} {f f' t : G} (hf : f ∈ D.cuspList j) (hf' : f' ∈ D.cuspList j)
    (ht : t ∈ D.stabList j) {k l : ℤ} (hkl : (D.bound j : ℤ) < |k| ∨ (D.bound j : ℤ) < |l|) :
    D.twiceCosh ≤
      cosh (dist (ρ (f * (D.fstGen j ^ k * D.sndGen j ^ l * t) * f'⁻¹) D.center) D.center) := by
  by_contra hlt
  push Not at hlt
  rw [show f * (D.fstGen j ^ k * D.sndGen j ^ l * t) * f'⁻¹ =
    f * ((D.fstGen j ^ k * D.sndGen j ^ l) * (t * f'⁻¹)) by group, map_mul, map_mul,
    IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← (ρ f⁻¹).dist_eq,
    ← IsometryEquiv.mul_apply (ρ f⁻¹), ← map_mul, inv_mul_cancel, map_one] at hlt
  simp only [IsometryEquiv.coe_one, id_eq] at hlt
  set x := ρ f⁻¹ D.center
  set y := ρ (t * f'⁻¹) D.center
  set g := ρ (D.fstGen j ^ k * D.sndGen j ^ l) with hg
  have hR := log_pos h.one_lt_bigRadius
  have hd : dist (g y) x < 2 * log D.bigRadius := by
    rwa [← h.cosh_twice_log, cosh_lt_cosh, abs_of_nonneg dist_nonneg,
      abs_of_pos (mul_pos two_pos hR)] at hlt
  have hup : cosh (dist (g y) y) < D.bigRadius ^ 2 * cosh (dist x y) := by
    have h1 : cosh (dist (g y) y) < cosh (2 * log D.bigRadius + dist x y) := by
      rw [cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos (by positivity)]
      linarith [dist_triangle (g y) x y]
    refine h1.trans_le ?_
    rw [show D.bigRadius ^ 2 = exp (2 * log D.bigRadius) by
      rw [two_mul, exp_add, exp_log h.bigRadius_pos, sq], ← cosh_add_sinh, cosh_add]
    nlinarith [sinh_lt_cosh (x := dist x y), sinh_nonneg_iff.2 (mul_pos two_pos hR).le]
  rw [(h.isTranslation_zpow_mul j k l).cosh_dist] at hup
  have hb := h.bound_le j f hf f' hf' t ht
  set a := level y (D.null j)
  set b := D.fstVec j
  set c := D.sndVec j
  set S := -lorentzProd b b + -lorentzProd c c with hS
  have hSpos : 0 < S := h.sum_self_pos j
  set q := -lorentzProd ((k : ℝ) • b + (l : ℝ) • c) ((k : ℝ) • b + (l : ℝ) • c) with hq
  have hq0 : 0 ≤ q := neg_nonneg.2 (lorentzProd_self_nonpos (h.isFutureNull j)
    (by simp [b, c, h.fstVec_perp j, h.sndVec_perp j]))
  have hsq : ∀ m : ℤ, (D.bound j : ℤ) < |m| → ((D.bound j : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 :=
    fun m hm => by
      rw [← sq_abs (m : ℝ)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact_mod_cast hm
  have hbc : -lorentzProd b b ≤ S ∧ -lorentzProd c c ≤ S := by
    have h1 := lorentzProd_self_nonpos (h.isFutureNull j) (h.fstVec_perp j)
    have h2 := lorentzProd_self_nonpos (h.isFutureNull j) (h.sndVec_perp j)
    constructor <;> linarith
  have hlow : gram b c * ((D.bound j : ℝ) + 1) ^ 2 ≤ q * S := by
    rcases hkl with hk | hl
    · exact (mul_le_mul_of_nonneg_left (hsq k hk) (h.gram_pos j).le).trans
        ((gram_mul_sq_le b c k l).trans (mul_le_mul_of_nonneg_left hbc.2 hq0))
    · refine (mul_le_mul_of_nonneg_left (hsq l hl) (h.gram_pos j).le).trans ?_
      have := gram_mul_sq_le c b (l : ℝ) k
      rw [gram_comm, add_comm ((l : ℝ) • c)] at this
      exact this.trans (mul_le_mul_of_nonneg_left hbc.1 hq0)
  have hdiv : a ^ 2 * gram b c * ((D.bound j : ℝ) + 1) ^ 2 / (2 * S) ≤ a ^ 2 * q / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul_of_nonneg_left hlow (sq_nonneg a)]
  rw [hq] at hdiv
  linarith

/-- The translations bring a point of a band of a horoball into the covered ball. -/
theorem exists_zpow_mul_cosh_le (j : J) (x : HalfSpaceModel 2) : ∃ k l : ℤ,
    cosh (dist (ρ (D.fstGen j ^ k * D.sndGen j ^ l) x) D.center) ≤
      (level x (D.null j) / level D.center (D.null j) +
        level D.center (D.null j) / level x (D.null j) +
          level x (D.null j) * level D.center (D.null j) *
            (-lorentzProd (D.fstVec j) (D.fstVec j) + -lorentzProd (D.sndVec j) (D.sndVec j)) / 2) /
        2 := by
  obtain ⟨k, l, hkl⟩ := exists_translate_dist_le (h.isFutureNull j) (h.fstVec_perp j)
    (h.sndVec_perp j) (h.gram_pos j) D.center x
  exact ⟨k, l, hkl _ (h.isTranslation_zpow_mul j k l)⟩

/-- The checked data are covering data for the action by `ρ`. -/
theorem isCoveringData :
    letI := MulAction.compHom (HalfSpaceModel 2) ρ
    haveI : IsIsometricSMul G (HalfSpaceModel 2) := ⟨fun g => (ρ g).isometry⟩
    IsCoveringData D.center (log D.bigRadius) (log D.room) (fun j => horoball (D.null j))
      D.stab (D.nearList : Set G) fun j => QuotientGroup.mk '' (D.cuspList j : Set G) := by
  let : MulAction G (HalfSpaceModel 2) := MulAction.compHom (HalfSpaceModel 2) ρ
  have : IsIsometricSMul G (HalfSpaceModel 2) := ⟨fun g => (ρ g).isometry⟩
  have hsmul : ∀ (g : G) (x : HalfSpaceModel 2), g • x = ρ g x := fun _ _ => rfl
  have hball : ∀ g : G, g • ball D.center (log D.bigRadius) =
      ball (ρ g D.center) (log D.bigRadius) := fun g => Metric.smul_ball g _ _
  have hhoro : ∀ (g : G) (j : J), g • horoball (D.null j) = horoball (D.nullAt ρ j g) :=
    fun g j => image_horoball (ρ g) (D.null j)
  have hnull : ∀ j g, IsFutureNull (D.nullAt ρ j g) := fun j g => (h.isFutureNull j).map _
  have hcong : ∀ j {g g' : G}, g⁻¹ * g' ∈ D.stab j → D.nullAt ρ j g' = D.nullAt ρ j g := by
    intro j g g' hg
    rw [nullAt, nullAt, show g' = g * (g⁻¹ * g') by group, map_mul, map_mul, mul_apply_eq_comp,
      h.linearRep_null_of_mem hg]
  refine
    { pos := log_pos h.one_lt_room
      radius_pos := log_pos h.one_lt_bigRadius
      isPreconnected_ball := isModel_coord.isPreconnected_ball _ _
      isOpen := fun j => isOpen_horoball _
      isPreconnected := fun j => isPreconnected_horoball (h.isFutureNull j)
      smul_eq := fun j p hp => h.image_horoball_of_mem hp
      one_mem := h.one_mem
      inv_mem := h.inv_mem
      mul_mem := fun u hu v hv ⟨x, ⟨hx, _⟩, hx'⟩ =>
        h.mul_mem u hu v hv (h.cosh_dist_lt_of_meet ⟨x, hx, by rwa [hball] at hx'⟩)
      mul_coset_mem := ?_
      mul_inv_mem := ?_
      eq_of_inter := ?_
      room_ball := ?_
      room_set := ?_
      exists_coset := ?_
      closure_eq_top := ?_ }
  · intro j u hu f hf hx
    obtain ⟨x, ⟨hx, hxu⟩, hxf⟩ := hx
    obtain ⟨f₀, hf₀, he⟩ := hf
    rw [hball] at hxu
    rw [hhoro] at hxf
    have hff : f⁻¹ * f₀ ∈ D.stab j := QuotientGroup.eq.1 he.symm
    have hnulls : D.nullAt ρ j (u * f₀) = D.nullAt ρ j (u * f) :=
      hcong j (by simpa [mul_assoc] using hff)
    obtain ⟨f', hf', hmem⟩ := h.mul_coset_mem j u hu f₀ hf₀ (h.cosh_dist_lt_of_meet ⟨x, hx, hxu⟩)
      (hnulls ▸ h.level_lt_of_meet (hnull j _) ⟨x, hx, hxf⟩)
    refine ⟨f', hf', (QuotientGroup.eq.2 ?_).symm⟩
    have hp := (D.stab j).mul_mem hff hmem
    rwa [show f⁻¹ * f₀ * ((u * f₀)⁻¹ * f') = (u * f)⁻¹ * f' by group] at hp
  · intro j f f' hf hf' hx
    obtain ⟨x, ⟨hx, hxf⟩, -⟩ := hx
    rw [hball] at hxf
    obtain ⟨f₀, hf₀, he⟩ := hf
    obtain ⟨f₁, hf₁, he'⟩ := hf'
    have hp : f₀⁻¹ * f * (f'⁻¹ * f₁) ∈ D.stab j :=
      (D.stab j).mul_mem (QuotientGroup.eq.1 he) (QuotientGroup.eq.1 he'.symm)
    obtain ⟨k, l, t, ht, hpe⟩ := h.stab_eq j _ hp
    have hg : f * f'⁻¹ = f₀ * (D.fstGen j ^ k * D.sndGen j ^ l * t) * f₁⁻¹ := by
      rw [← hpe]; group
    have hd := h.cosh_dist_lt_of_meet ⟨x, hx, hxf⟩
    rw [hg] at hd ⊢
    by_cases hk : |k| ≤ D.bound j ∧ |l| ≤ D.bound j
    · exact h.mul_inv_mem j f₀ hf₀ f₁ hf₁ t ht k l hk.1 hk.2 hd
    · refine absurd hd (not_lt.2 (h.twiceCosh_le_of_long hf₀ hf₁ ht ?_))
      rw [not_and_or, not_le, not_le] at hk
      exact hk
  · intro i j f f' hf hf' hx
    obtain ⟨x, ⟨-, hxi⟩, hxj⟩ := hx
    obtain ⟨f₀, hf₀, he⟩ := hf
    obtain ⟨f₁, hf₁, he'⟩ := hf'
    have h0 := QuotientGroup.eq.1 he
    have h1 := QuotientGroup.eq.1 he'
    rw [hhoro, hcong i h0] at hxi
    rw [hhoro, hcong j h1] at hxj
    obtain ⟨rfl, hmem⟩ := h.eq_of_inter i j f₀ hf₀ f₁ hf₁
      (lorentzProd_lt_two_of_meet (hnull i _) (hnull j _) ⟨x, hxi, hxj⟩)
    refine ⟨rfl, ?_⟩
    have hp := (D.stab i).mul_mem ((D.stab i).mul_mem ((D.stab i).inv_mem h0) hmem) h1
    rwa [show (f₀⁻¹ * f)⁻¹ * (f₀⁻¹ * f₁) * (f₁⁻¹ * f') = f⁻¹ * f' by group] at hp
  · intro x hx
    have hC : cosh (dist x D.center) ≤ D.coverCosh := by
      refine le_trans ?_ h.ball_le
      rw [← cosh_log h.bigRadius_pos, cosh_le_cosh, abs_of_nonneg dist_nonneg,
        abs_of_pos (log_pos h.one_lt_bigRadius)]
      exact (mem_ball.1 hx).le
    obtain ⟨w, hw, hd⟩ | ⟨j, f, hf, hd⟩ := h.cover x hC
    · refine .inl ⟨w, h.coverList_ball w hw (h.cosh_dist_lt_of_meet ⟨x, hx, ?_⟩), hd⟩
      rw [mem_ball]
      linarith [log_pos h.one_lt_room]
    · right
      have hdeep : ball x (log D.room) ⊆ horoball (D.nullAt ρ j f) :=
        ball_subset_horoball (hnull j f) (by rwa [exp_log (one_pos.trans h.one_lt_room)])
      obtain ⟨f', hf', hmem⟩ := h.coverCusps_ball j f hf (h.level_lt_of_meet (hnull j f)
        ⟨x, hx, hdeep (mem_ball_self (log_pos h.one_lt_room))⟩)
      exact ⟨j, f, ⟨f', hf', (QuotientGroup.eq.2 hmem).symm⟩, by rwa [hhoro]⟩
  · intro j x hx
    by_cases hdeep : D.room * level x (D.null j) ≤ 1
    · exact .inl (ball_subset_horoball (h.isFutureNull j)
        (by rwa [exp_log (one_pos.trans h.one_lt_room)]))
    obtain ⟨k, l, hkl⟩ := h.exists_zpow_mul_cosh_le j x
    set p := D.fstGen j ^ k * D.sndGen j ^ l
    have hp : p ∈ D.stab j := zpow_mul_mem_stab j k l
    have hlev : level (ρ p x) (D.null j) = level x (D.null j) :=
      (h.isTranslation_zpow_mul j k l).level_eq (h.isFutureNull j).1
        (by simp [h.fstVec_perp j, h.sndVec_perp j]) x
    set a := level x (D.null j)
    set e := level D.center (D.null j) with he
    have hapos : 0 < a := (h.isFutureNull j).level_pos x
    have hepos : 0 < e := (h.isFutureNull j).level_pos _
    have ha1 : a < 1 := hx
    have hband : cosh (dist (ρ p x) D.center) ≤ D.coverCosh := by
      refine hkl.trans (le_trans ?_ (h.band_le j))
      rw [not_le] at hdeep
      have h1 : a / e ≤ e⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) ha1.le
      have h2 : e / a ≤ e * D.room := by
        rw [div_le_iff₀ hapos, mul_assoc]
        exact le_mul_of_one_le_right hepos.le hdeep.le
      have h3 : a * e ≤ e := mul_le_of_le_one_left hepos.le ha1.le
      rw [← he]
      linarith [mul_le_mul_of_nonneg_right h3 (h.sum_self_pos j).le]
    obtain ⟨w, hw, hd⟩ | ⟨i, f, hf, hd⟩ := h.cover _ hband
    · right
      have hpw : dist x (ρ (p⁻¹ * w) D.center) = dist (ρ p x) (ρ w D.center) := by
        rw [← (ρ p).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      obtain ⟨f, hf, hmem⟩ := h.coverList_cusp w hw j (h.level_lt_of_meet (h.isFutureNull j)
        ⟨ρ p x, mem_ball.2 (by linarith [log_pos h.one_lt_room]),
          by rw [mem_horoball, hlev]; exact ha1⟩)
      refine ⟨p⁻¹ * w, ⟨f, hf, (QuotientGroup.eq.2 ?_).symm⟩, by rwa [hsmul, hpw]⟩
      have hq := (D.stab j).mul_mem ((D.stab j).inv_mem hp) hmem
      rwa [show p⁻¹ * (w⁻¹⁻¹ * f) = ((p⁻¹ * w)⁻¹)⁻¹ * f by group] at hq
    · exfalso
      rcases h.coverCusps_cusp i f hf j with heq | hge
      · rw [heq, hlev] at hd
        exact hdeep hd
      · refine hge.not_gt
            (lorentzProd_lt_two_of_meet (hnull i f) (h.isFutureNull j) ⟨ρ p x, ?_, ?_⟩)
        · rw [mem_horoball]
          nlinarith [(hnull i f).level_pos (ρ p x), h.one_lt_room]
        · rw [mem_horoball, hlev]
          exact ha1
  · intro j
    obtain ⟨f, hf, hlt⟩ := h.exists_coset j
    refine ⟨f, ⟨f, hf, rfl⟩, ?_⟩
    rw [hhoro]
    exact exists_mem_ball_horoball (hnull j f) (log_pos h.one_lt_bigRadius)
      (by rwa [exp_log h.bigRadius_pos])
  · rw [eq_top_iff, ← h.closure_eq_top]
    refine Subgroup.closure_mono fun u hu => ⟨hu.1, ?_⟩
    rw [hball]
    exact h.meet_of_cosh_dist_lt hu.2

/-- An element that moves the base point less than twice the radius is listed. -/
theorem mem_ball_list {g : G} (hg : cosh (dist (ρ g D.center) D.center) < D.twiceCosh) :
    g ∈ D.nearList := by
  let : MulAction G (HalfSpaceModel 2) := MulAction.compHom (HalfSpaceModel 2) ρ
  have : IsIsometricSMul G (HalfSpaceModel 2) := ⟨fun g => (ρ g).isometry⟩
  refine h.isCoveringData.mem_of_meet ?_
  rw [Metric.smul_ball]
  exact h.meet_of_cosh_dist_lt hg

/-- Translates of cusps whose horoballs meet are equal. -/
theorem eq_of_meet {i j : J} {g : G}
    (hg : (horoball (D.null i) ∩ horoball (D.nullAt ρ j g)).Nonempty) :
    i = j ∧ g ∈ D.stab j := by
  let : MulAction G (HalfSpaceModel 2) := MulAction.compHom (HalfSpaceModel 2) ρ
  have : IsIsometricSMul G (HalfSpaceModel 2) := ⟨fun g => (ρ g).isometry⟩
  refine h.isCoveringData.eq_of_meet (g := g) ?_
  rwa [show g • horoball (D.null j) = horoball (D.nullAt ρ j g) from image_horoball _ _]

/-- The orbit is dense up to the radius, outside the horoballs. -/
theorem exists_near_or_mem (x : HalfSpaceModel 2) :
    (∃ g : G, dist x (ρ g D.center) < log D.bigRadius) ∨
    ∃ j, ∃ g : G, level x (D.nullAt ρ j g) < 1 := by
  let : MulAction G (HalfSpaceModel 2) := MulAction.compHom (HalfSpaceModel 2) ρ
  have : IsIsometricSMul G (HalfSpaceModel 2) := ⟨fun g => (ρ g).isometry⟩
  obtain hg | ⟨j, g, hx⟩ := h.isCoveringData.exists_mem_or_mem x
  · exact .inl hg
  · refine .inr ⟨j, g, ?_⟩
    rwa [show g • horoball (D.null j) = horoball (D.nullAt ρ j g) from image_horoball _ _] at hx

/-- The representation is faithful. -/
theorem injective : Function.Injective ρ := by
  let : MulAction G (HalfSpaceModel 2) := MulAction.compHom (HalfSpaceModel 2) ρ
  have : IsIsometricSMul G (HalfSpaceModel 2) := ⟨fun g => (ρ g).isometry⟩
  exact h.isCoveringData.injective ρ (fun _ _ => rfl) h.eq_one_of_map_eq_one

/-- The subgroup maps onto a torsion-free lattice. -/
theorem isTorsionFreeLattice [Finite J] [K.Normal] [K.FiniteIndex]
    (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) :
    IsTorsionFreeLattice (K.map ρ) := by
  let : MulAction G (HalfSpaceModel 2) := MulAction.compHom (HalfSpaceModel 2) ρ
  have : IsIsometricSMul G (HalfSpaceModel 2) := ⟨fun g => (ρ g).isometry⟩
  refine h.isCoveringData.isTorsionFreeLattice ρ (fun _ _ => rfl) D.nearList.finite_toSet K htf
    fun j δ hδ => ?_
  set b := D.fstVec j
  set e := level D.center (D.null j) with he
  set S := -lorentzProd b b + -lorentzProd (D.sndVec j) (D.sndVec j)
  have hepos : 0 < e := (h.isFutureNull j).level_pos _
  have hbb : 0 < -lorentzProd b b := by
    refine (neg_nonneg.2 (lorentzProd_self_nonpos (h.isFutureNull j) (h.fstVec_perp j))).lt_of_ne
      fun hb => ?_
    have := h.gram_pos j
    rw [gram, neg_eq_zero.1 hb.symm] at this
    linarith [sq_nonneg (lorentzProd b (D.sndVec j))]
  have hne : ρ (D.fstGen j) ≠ 1 := fun h1 => by
    have := (h.isTranslation_fst j).cosh_dist D.center
    rw [h1, IsometryEquiv.coe_one, id_eq, dist_self, cosh_zero] at this
    nlinarith [pow_pos hepos 2]
  set c := 2 * (cosh δ - 1) / -lorentzProd b b with hc
  have hcpos : 0 < c := by
    have : 1 < cosh δ := one_lt_cosh.2 hδ.ne'
    exact div_pos (mul_pos two_pos (sub_pos.2 this)) hbb
  refine ⟨(e⁻¹ + e / sqrt c + e * S / 2) / 2, fun x hx hthick => ?_⟩
  obtain ⟨k, l, hkl⟩ := h.exists_zpow_mul_cosh_le j x
  refine ⟨(D.fstGen j ^ k * D.sndGen j ^ l)⁻¹, ?_⟩
  show dist x (ρ (D.fstGen j ^ k * D.sndGen j ^ l)⁻¹ D.center) ≤ _
  rw [← (ρ (D.fstGen j ^ k * D.sndGen j ^ l)).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, IsometryEquiv.coe_one, id_eq]
  refine le_trans ?_ (le_trans hkl ?_)
  · exact ((self_le_sinh_iff.2 dist_nonneg).trans (sinh_lt_cosh (x := _)).le)
  · have hth := hthick (D.fstGen j) (Subgroup.subset_closure (.inl (.inl rfl))) (h.fstGen_mem j) hne
    have hcd : cosh δ ≤ cosh (dist (ρ (D.fstGen j) x) x) := by
      rw [cosh_le_cosh, abs_of_pos hδ, abs_of_nonneg dist_nonneg]
      exact hth
    rw [(h.isTranslation_fst j).cosh_dist] at hcd
    have hapos := (h.isFutureNull j).level_pos x
    have ha1 : level x (D.null j) < 1 := hx
    have hca : c ≤ level x (D.null j) ^ 2 := by
      rw [hc, div_le_iff₀ hbb]
      linarith
    have hsa : sqrt c ≤ level x (D.null j) := sqrt_le_iff.2 ⟨hapos.le, hca⟩
    have h1 : level x (D.null j) / e ≤ e⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) ha1.le
    have h2 : e / level x (D.null j) ≤ e / sqrt c :=
      div_le_div_of_nonneg_left hepos.le (sqrt_pos.2 hcpos) hsa
    have h3 : level x (D.null j) * e ≤ e := mul_le_of_le_one_left hepos.le ha1.le
    linarith [mul_le_mul_of_nonneg_right h3 (h.sum_self_pos j).le]

end IsCertificate

end LatticeData

end LowDimensionalTopology
