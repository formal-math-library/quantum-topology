/-
The intersection number of a map to the circle and its twist along a band.
-/
import Canon.Lemmas.Surface.AnnulusLog
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Walker.Filling.TorusCollapse
import Canon.Lemmas.Walker.HalfAngle

/-!
# The collapse of a band to the torus

The twist along a band of a surface changes the turns of a map to the circle by a multiple of the
height in the band.  The height and a map to the circle that turns once along the band collapse the
surface, less a disc in the band, to the torus less a disc.  So the intersection number of the map
and its twist is the number of turns of the twist, up to the orientation of the disc.

## Main definitions

* `ComparisonTheorems.Walker.Filling.turnsHom x`: the turns of a class of maps to the circle.
* `ComparisonTheorems.Walker.Filling.bandPoint b x y`: the coordinates of the disc in the band.

## Main results

* `ComparisonTheorems.Walker.Filling.intersectionForm_turns_comp_twist`
-/

open Set Topology FundamentalGroup Bruschlinsky Casson.IsCassonOrientation
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker.Filling

variable {X P S : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace S] {g : ℕ}

/-- The turns of a class of maps to the circle. -/
def turnsHom (x : X) : H1 X →+ Additive (FundamentalGroup X x) →+ ℝ :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk' (fun u : Additive C(X, Circle) => turns u.toMul x)
    fun u v => AddMonoidHom.ext fun w => by
      have h := congrArg Multiplicative.toAdd
        (Circle.fundamentalGroupEquiv_map_mul u.toMul v.toMul x w.toMul)
      exact (congrArg Int.cast h).trans (Int.cast_add _ _))
    fun u hu => AddMonoidHom.ext fun w => by
      obtain ⟨F, hF⟩ : IsNull u.toMul := hu
      have h := Circle.map_eq_one_of_lift u.toMul F (fun a => (hF a).symm) x w.toMul
      exact (congrArg (fun z => ((Circle.fundamentalGroupEquiv (u.toMul x) z).toAdd : ℝ)) h).trans
        (by simp)

/-- The turns of the class of a map are its turns. -/
theorem turnsHom_cls (r : C(X, Circle)) (x : X) : turnsHom x (cls r) = turns r x := rfl

variable {b : Circle × Icc (0 : ℝ) 1 → S}

/-- A point of the open band, by the tangents of half its angle and of its height. -/
def bandPoint (b : Circle × Icc (0 : ℝ) 1 → S) (x y : ℝ) : S :=
  b (Circle.ofTan x, projIcc 0 1 zero_le_one (1 / 2 + Real.arctan y / π))

/-- The height of these coordinates is inside the band. -/
theorem height_mem_Ioo (y : ℝ) : 1 / 2 + Real.arctan y / π ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.pi_pos
  have h1 : -(1 / 2) < Real.arctan y / π := by
    rw [lt_div_iff₀ h]
    linarith [Real.neg_pi_div_two_lt_arctan y]
  have h2 : Real.arctan y / π < 1 / 2 := by
    rw [div_lt_iff₀ h]
    linarith [Real.arctan_lt_pi_div_two y]
  constructor <;> linarith

/-- The height in the band of these coordinates. -/
theorem coe_projIcc_arctan (y : ℝ) :
    (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + Real.arctan y / π) : ℝ) =
      1 / 2 + Real.arctan y / π := by
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self (height_mem_Ioo y))]

section Band

variable [T2Space S] (hb : IsEmbedding b) (ho : IsOpen (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}))
include hb

include ho in
/-- A function of the height in a band with the same value at both ends extends by this value. -/
theorem exists_height {Z : Type*} [TopologicalSpace Z] {φ : ℝ → Z} (hφ : Continuous φ)
    (h : φ 1 = φ 0) :
    ∃ C : C(S, Z), (∀ p, C (b p) = φ p.2) ∧ ∀ x, x ∉ range b → C x = φ 0 := by
  let F : S → Z := Function.extend b (fun p => φ p.2) fun _ => φ 0
  have hF : ∀ p, F (b p) = φ p.2 := fun p => hb.injective.extend_apply _ _ p
  have hF' : ∀ x, x ∉ range b → F x = φ 0 := fun x hx => Function.extend_apply' _ _ _ hx
  refine ⟨⟨F, ?_⟩, hF, hF'⟩
  rw [← continuousOn_univ,
    show (univ : Set S) = range b ∪ (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1})ᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ range b)).imp id
        fun hx ⟨p, _, e⟩ => hx ⟨p, e⟩).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isCompact_range hb.continuous).isClosed
    ho.isClosed_compl
  · rw [← image_univ, hb.isInducing.continuousOn_image_iff]
    exact (hφ.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.congr
      fun p _ => hF p
  · refine (continuousOn_const (c := φ 0)).congr fun x hx => ?_
    by_cases hr : x ∈ range b
    · obtain ⟨p, rfl⟩ := hr
      rw [hF]
      rcases p.2.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
      rcases p.2.2.2.eq_or_lt with h1 | h1
      · rw [h1, h]
      exact absurd (mem_image_of_mem b
        (show p ∈ {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} from ⟨h0, h1⟩)) hx
    · exact hF' x hr

/-- Every class of maps to the circle contains a map that is a power of the angle on the band. -/
theorem exists_cls_eq_zpow [NormalSpace S] (A : C(S, Circle)) :
    ∃ (m : ℤ) (A' : C(S, Circle)), cls A' = cls A ∧ ∀ p, A' (b p) = p.1 ^ m := by
  obtain ⟨F, hF⟩ := Surface.exists_log_annulus (A.comp ⟨b, hb.continuous⟩)
  obtain ⟨G, hG⟩ := F.exists_extension (Continuous.isClosedEmbedding hb.continuous hb.injective)
  have hG' : ∀ p, G (b p) = F p := DFunLike.congr_fun hG
  let E : C(S, Circle) := ⟨fun x => Circle.exp (G x), by fun_prop⟩
  refine ⟨Circle.degree (Surface.core (A.comp ⟨b, hb.continuous⟩)), A / E, ?_, fun p => ?_⟩
  · rw [cls_div, cls_eq_zero_iff.2 (show IsNull E from ⟨G, fun x => rfl⟩), sub_zero]
  · exact div_eq_iff_eq_mul.2 ((hF p).trans (congrArg _ (congrArg Circle.exp (hG' p).symm)))

include ho in
/-- The twist along a band adds to a class of maps to the circle a multiple of the height. -/
theorem cls_comp_twist {C A : C(S, Circle)} {m k : ℤ}
    (hC : ∀ p, C (b p) = Circle.exp (2 * π * (p.2 - 1 / 2)))
    (hC' : ∀ x, x ∉ range b → C x = Circle.exp (-π)) (hA : ∀ p, A (b p) = p.1 ^ m) {T : C(S, S)}
    (hT : ∀ p, T (b p) = b (Surface.AnnulusTwist.twist k p)) (hT' : ∀ x, x ∉ range b → T x = x) :
    cls (A.comp T) = cls A + (k * m) • cls C := by
  obtain ⟨G, hG, hG'⟩ := exists_height hb ho
    (φ := fun t => 2 * π * (Surface.AnnulusTwist.profile t - t + 1 / 2)) (by
      have := Surface.AnnulusTwist.contDiff_profile.continuous
      fun_prop) (by
      rw [Surface.AnnulusTwist.profile_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
        Surface.AnnulusTwist.profile_of_ge (show 2 / 3 ≤ (1 : ℝ) by norm_num)]
      ring)
  rw [← cls_zsmul, ← cls_mul, cls_eq_cls_iff]
  refine ⟨(k * m : ℤ) • G, fun x => ?_⟩
  change A (T x) / (A x * C x ^ (k * m)) = Circle.exp ((k * m : ℤ) • G x)
  rw [div_eq_iff_eq_mul, zsmul_eq_mul]
  by_cases hx : x ∈ range b
  · obtain ⟨p, rfl⟩ := hx
    rw [hT, hA, hA, hC, hG, Surface.AnnulusTwist.twist_apply, mul_zpow, ← Circle.exp_intCast_mul,
      ← Circle.exp_intCast_mul, mul_left_comm (Circle.exp _), ← Circle.exp_add]
    congr 2
    push_cast
    ring
  · rw [hT' x hx, hC' x hx, hG' x hx, ← Circle.exp_intCast_mul, mul_left_comm, ← Circle.exp_add,
      Surface.AnnulusTwist.profile_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    ring_nf
    simp

end Band

/-- A point of the torus with one coordinate `-1` is not in the disc. -/
theorem mem_puncturedTorus_of_re_eq {z w : Circle} (h : (z : ℂ).re = -1 ∨ (w : ℂ).re = -1) :
    (z, w) ∈ puncturedTorus := by
  have h1 := (Circle.re_mem_Icc z).1
  have h2 := (Circle.re_mem_Icc w).1
  change (1 + 3 * (z : ℂ).re) * (1 + 3 * (w : ℂ).re) ≤ 4
  rcases h with h | h <;> rw [h] <;> linarith

/-- The tangent of half the angle changes its sign with the angle. -/
theorem ofTan_zpow (e : ℤˣ) (x : ℝ) :
    Circle.ofTan x ^ (e : ℤ) = Circle.ofTan (((e : ℤ) : ℝ) * x) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp
  · simp [ofTan_eq_exp, Circle.exp_neg]

/-- A map to the circle which turns once along a band and the height in the band have the
intersection number `1` on the surface less a disc in the band. -/
theorem intersectionForm_turns_height (hg : 0 < g) {C A : C(S, Circle)} {e : ℤˣ}
    (hC : ∀ p, C (b p) = Circle.exp (2 * π * (p.2 - 1 / 2)))
    (hC' : ∀ x, x ∉ range b → C x = Circle.exp (-π)) (hA : ∀ p, A (b p) = p.1 ^ (e : ℤ))
    (j : C(P, S)) (hj : ∀ q x y, j q = bandPoint b x y → 1 ≤ x ^ 2 + y ^ 2) {ℓ : C(Circle, P)}
    (hℓ : ∀ z : Circle, j (ℓ z) = bandPoint b (((e : ℤ) : ℝ) * (z : ℂ).re) (-(z : ℂ).im)) {x : P}
    {c : Fin (2 * g) → FundamentalGroup P x} (hc : RepresentsLoop (commutatorWord c) ℓ) :
    intersectionForm (evenTerms c) (oddTerms c) (turns (A.comp j) x) (turns (C.comp j) x) = 1 := by
  have hpt : ∀ x y, A (bandPoint b x y) = Circle.ofTan (((e : ℤ) : ℝ) * x) ∧
      C (bandPoint b x y) = Circle.ofTan y := fun x y => by
    rw [bandPoint, hA, hC, ofTan_zpow, coe_projIcc_arctan, ofTan_eq_exp y]
    refine ⟨rfl, congrArg _ ?_⟩
    field_simp
    ring
  have hee : (((e : ℤ) : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hmem : ∀ q, (A (j q), C (j q)) ∈ puncturedTorus := fun q => by
    by_cases hq : j q ∈ range b
    · obtain ⟨⟨z, t⟩, hp⟩ := hq
      by_cases hz : (z : ℂ).re = -1
      · refine mem_puncturedTorus_of_re_eq (Or.inl ?_)
        rw [← hp, hA]
        rcases Int.units_eq_one_or e with rfl | rfl <;> simp [hz]
      by_cases ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1
      · have e₁ : j q = bandPoint b (Circle.tanHalf z) (Real.tan (π * (t - 1 / 2))) := by
          have hπ := Real.pi_pos
          rw [← hp, bandPoint,
            Circle.ofTan_tanHalf ((Circle.re_mem_Icc z).1.lt_of_ne (Ne.symm hz))]
          refine congrArg b (Prod.ext rfl (Subtype.ext ?_))
          rw [coe_projIcc_arctan, Real.arctan_tan (by nlinarith [ht.1]) (by nlinarith [ht.2])]
          field_simp
          ring
        rw [e₁, (hpt _ _).1, (hpt _ _).2, ofTan_mem_puncturedTorus_iff, mul_pow, hee, one_mul]
        exact hj q _ _ e₁
      · refine mem_puncturedTorus_of_re_eq (Or.inr ?_)
        rw [← hp, hC, Circle.re_exp]
        rcases t.2.1.eq_or_lt with h0 | h0
        · rw [← h0, show 2 * π * (0 - 1 / 2) = -π by ring]
          simp
        · rw [le_antisymm t.2.2 (not_lt.1 fun h1 => ht ⟨h0, h1⟩),
            show 2 * π * (1 - 1 / 2) = π by ring, Real.cos_pi]
    · exact mem_puncturedTorus_of_re_eq (Or.inr (by rw [hC' _ hq, Circle.re_exp]; simp))
  refine intersectionForm_turns_eq_one hg ⟨fun q => ⟨(A (j q), C (j q)), hmem q⟩, by fun_prop⟩
    (ContinuousMap.ext fun z => Subtype.ext (Prod.ext ?_ ?_)) hc
  · change A (j (ℓ z)) = Circle.ofTan (z : ℂ).re
    rw [hℓ, (hpt _ _).1, ← mul_assoc, ← sq, hee, one_mul]
  · change C (j (ℓ z)) = Circle.ofTan (-(z : ℂ).im)
    rw [hℓ, (hpt _ _).2]

/-- **The intersection number of a map to the circle and its twist along a band.**  If it is a unit,
then it is the number of turns of the twist, up to the orientation of the disc in the band. -/
theorem intersectionForm_turns_comp_twist [T2Space S] [NormalSpace S] (hb : IsEmbedding b)
    (ho : IsOpen (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1})) {k : ℤ} {T : C(S, S)}
    (hT : ∀ p, T (b p) = b (Surface.AnnulusTwist.twist k p)) (hT' : ∀ x, x ∉ range b → T x = x)
    {e : ℤˣ} (j : C(P, S)) (hj : ∀ q x y, j q = bandPoint b x y → 1 ≤ x ^ 2 + y ^ 2)
    {ℓ : C(Circle, P)}
    (hℓ : ∀ z : Circle, j (ℓ z) = bandPoint b (((e : ℤ) : ℝ) * (z : ℂ).re) (-(z : ℂ).im)) {x : P}
    {c : Fin (2 * g) → FundamentalGroup P x} (hc : RepresentsLoop (commutatorWord c) ℓ)
    (A : C(S, Circle)) {u : ℤˣ} (h : intersectionForm (evenTerms c) (oddTerms c)
      (turns (A.comp j) x) (turns ((A.comp T).comp j) x) = (u : ℤ)) : (u : ℤ) = k * e := by
  obtain ⟨m, A', hA, hA'⟩ := exists_cls_eq_zpow hb A
  obtain ⟨C, hC, hC'⟩ := exists_height hb ho (φ := fun t => Circle.exp (2 * π * (t - 1 / 2)))
    (by fun_prop) (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
  have hC'' : ∀ x, x ∉ range b → C x = Circle.exp (-π) := fun x hx => by
    rw [hC' x hx]
    congr 1
    ring
  have hg : 0 < g := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    subst h0
    rw [intersectionForm, Finset.univ_eq_empty, Finset.sum_empty] at h
    exact u.ne_zero (by exact_mod_cast h.symm)
  -- the turns of the twisted map
  have hcls : cls ((A.comp T).comp j) = cls (A.comp j) + (k * m) • cls (C.comp j) := by
    have h1 := congrArg (pullback j) (cls_comp_twist hb ho hC hC'' hA' hT hT')
    have h2 : cls (A'.comp T) = cls (A.comp T) := congrArg (pullback T) hA
    rw [h2, hA, map_add, map_zsmul] at h1
    exact h1
  have hturn : turns ((A.comp T).comp j) x =
      turns (A.comp j) x + (k * m) • turns (C.comp j) x := by
    simp only [← turnsHom_cls, hcls, map_add, map_zsmul]
  have hsmul : ∀ (n : ℤ) (s t : Additive (FundamentalGroup P x) →+ ℝ),
      intersectionForm (evenTerms c) (oddTerms c) (n • s) t =
        n * intersectionForm (evenTerms c) (oddTerms c) s t ∧
      intersectionForm (evenTerms c) (oddTerms c) s (s + n • t) =
        n * intersectionForm (evenTerms c) (oddTerms c) s t := fun n s t => by
    simp only [intersectionForm, Finset.mul_sum, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
      zsmul_eq_mul]
    exact ⟨Finset.sum_congr rfl fun i _ => by ring, Finset.sum_congr rfl fun i _ => by ring⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, intersectionForm (evenTerms c) (oddTerms c) (turns (A.comp j) x)
      (turns (C.comp j) x) = N := by
    have hint : ∀ (r : C(P, Circle)) (w : FundamentalGroup P x), ∃ n : ℤ,
        turns r x (Additive.ofMul w) = n := fun r w => ⟨_, rfl⟩
    choose n hn using hint
    exact ⟨∑ i, (n (A.comp j) (evenTerms c i) * n (C.comp j) (oddTerms c i) -
      n (A.comp j) (oddTerms c i) * n (C.comp j) (evenTerms c i)), by
        simp only [intersectionForm, hn, Int.cast_sum, Int.cast_sub, Int.cast_mul]⟩
  rw [hturn, (hsmul _ _ _).2, hN] at h
  have h1 : k * m * N = u := by exact_mod_cast h
  obtain ⟨m, rfl⟩ : IsUnit m := isUnit_of_dvd_unit ⟨k * N, by rw [← h1]; ring⟩ u.isUnit
  have h2 := intersectionForm_turns_height hg (A := A' ^ ((e : ℤ) * m)) hC hC'' (fun p => by
    change A' (b p) ^ ((e : ℤ) * m) = _
    rw [hA', ← zpow_mul, mul_left_comm, Int.units_coe_mul_self, mul_one]) j hj hℓ hc
  have h3 : turns ((A' ^ ((e : ℤ) * m)).comp j) x = ((e : ℤ) * m) • turns (A.comp j) x := by
    change turnsHom x (((e : ℤ) * m) • pullback j (cls A')) = _
    rw [hA, map_zsmul]
    rfl
  rw [h3, (hsmul _ _ _).1, hN] at h2
  have h4 : (e : ℤ) * m * N = 1 := by exact_mod_cast h2
  linear_combination (k * e) * h4 - h1 - k * m * N * Int.units_coe_mul_self e

end ComparisonTheorems.Walker.Filling

end
