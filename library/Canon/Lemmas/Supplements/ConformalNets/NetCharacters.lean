/-
Isomorphisms of a net fix the implementers of its supported diffeomorphisms.
-/
import Canon.Lemmas.Supplements.ConformalNets.Characters
import Canon.Lemmas.Supplements.ConformalNets.ImplementerLimits
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.Conversion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.ExtendedImplementer

/-!
# Isomorphisms of a net and implementers

A diffeomorphism supported inside an interval is implemented by unitary elements, unique up to the
centre. An automorphism of the net carries an implementer to an implementer. On a minimal central
projection that it fixes it therefore multiplies implementers by a phase, which is a continuous
character of the diffeomorphisms, so it is `1`.

## Main definitions and results

* `Supplements.ConformalNets.IsMinimalCentral`: minimal central projections.
* `Supplements.ConformalNets.hom_implementer_mul`: automorphisms fix implementers.
-/

open Filter Set Topology VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open scoped InnerProductSpace ContDiff

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A : Net} {K : Interval} {a b : ℝ} {w : ℝ → ℝ}

/-- A diffeomorphism supported inside an interval restricts to it. -/
theorem exists_supportedEmb (hw : IsSupportedDiffeo a b w) (ha : K.lo < a) (hb : b < K.hi) :
    ∃ g : Interval.Emb K K, (∀ t, (g t : ℝ) = w t) ∧ g.range = K.carrier ∧ ∃ δ > (0 : ℝ),
      ∀ t : K.carrier, (t : ℝ) < K.lo + δ ∨ K.hi - δ < (t : ℝ) → g t = t := by
  obtain ⟨k, -, hk, -, hwk, -⟩ := exists_inverse_fun hw.contDiff hw.deriv_pos
    (R := max |a| |b| + 1) fun x hx => hw.eq_self x fun h => by
      have := abs_le_max_abs_abs h.1 h.2
      linarith
  obtain ⟨g, hg, -, hr, hfix⟩ := exists_intervalEmb hw.contDiff hw.deriv_pos hk hwk K
    (ε := min (a - K.lo) (K.hi - b) / 2) (half_pos (lt_min (sub_pos.2 ha) (sub_pos.2 hb)))
    fun x hx => hw.eq_self x fun h => by
      have h₁ := min_le_left (a - K.lo) (K.hi - b)
      have h₂ := min_le_right (a - K.lo) (K.hi - b)
      rcases hx with hx | hx <;> linarith [h.1, h.2]
  exact ⟨g, hg, hr, hfix⟩

/-- A minimal central projection of the algebra of an interval. -/
structure IsMinimalCentral (A : Net) (K : Interval) (e : (A.alg K).Elements) : Prop where
  /-- It is central. -/
  commute : ∀ x, Commute e x
  /-- It is a projection. -/
  isStarProjection : IsStarProjection e
  /-- It is not zero. -/
  ne_zero : e ≠ 0
  /-- It carries central elements to its multiples. -/
  exists_mul_eq : ∀ z, (∀ x, Commute z x) → ∃ c : ℂ, z * e = c • e

/-- **Automorphisms of a net fix implementers** of supported diffeomorphisms, on each minimal
central projection that they fix. -/
theorem hom_implementer_mul (hA : A.IsConformal) (hK : K.hi - K.lo < 4) (α : NetIso A A)
    {e : (A.alg K).Elements} (he : IsMinimalCentral A K e) (hαe : α.hom K e = e) (ha : K.lo < a)
    (hb : b < K.hi) (hw : IsSupportedDiffeo a b w) {g : Interval.Emb K K}
    (hg : ∀ t, (g t : ℝ) = w t) {x : (A.alg K).Elements} (hx : IsImplementer A g x) :
    α.hom K x * e = x * e := by
  classical
  have hα : ∀ x y, α.hom K (x * y) = α.hom K x * α.hom K y := map_mul (α.hom K).toStarAlgHom
  have hαc : ∀ (c : ℂ) x, α.hom K (c • x) = c • α.hom K x := map_smul (α.hom K).toStarAlgHom
  have himp : ∀ {g : Interval.Emb K K} {x}, IsImplementer A g x → IsImplementer A g (α.hom K x) :=
    fun h => h.map (α.bijective K).2 (α.natural _)
  have hex : ∀ {a b : ℝ} {w : ℝ → ℝ}, K.lo < a → b < K.hi → IsSupportedDiffeo a b w →
      ∃ (g : Interval.Emb K K) (x : (A.alg K).Elements), (∀ t, (g t : ℝ) = w t) ∧
        IsImplementer A g x := fun ha hb hw => by
    obtain ⟨g, hg, hr, hfix⟩ := exists_supportedEmb hw ha hb
    obtain ⟨x, hx⟩ := hA.innerCovariance g hr hfix
    exact ⟨g, x, hg, hx⟩
  -- the phase by which the automorphism multiplies the implementers of a diffeomorphism
  let R : (ℝ → ℝ) → ℂ → Prop := fun w c => ∀ (g : Interval.Emb K K), (∀ t, (g t : ℝ) = w t) →
    ∀ x, IsImplementer A g x → α.hom K x * e = c • (x * e)
  have hR : ∀ {a b : ℝ} {w : ℝ → ℝ}, K.lo < a → b < K.hi → IsSupportedDiffeo a b w →
      ∃ c, ‖c‖ = 1 ∧ R w c := fun ha hb hw => by
    obtain ⟨g, x, hg, hx⟩ := hex ha hb hw
    obtain ⟨c, hc⟩ := he.exists_mul_eq _ (hx.commute_star_mul (himp hx))
    have hxc : α.hom K x * e = c • (x * e) := by
      rw [← mul_smul_comm, ← hc, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem hx.1,
        one_mul]
    refine ⟨c, ?_, fun g' hg' y hy => ?_⟩
    · have hu : ∀ {y : (A.alg K).Elements}, IsImplementer A g y → ‖(y * e).1‖ = ‖e.1‖ :=
        fun {y} hy => CStarRing.norm_mem_unitary_mul e.1
          (Unitary.map_mem (A.alg K).alg.toStarSubalgebra.subtype hy.1)
      have h₁ : ‖(α.hom K x * e).1‖ = ‖c‖ * ‖(x * e).1‖ := by
        rw [hxc]
        exact norm_smul c (x * e).1
      rw [hu (himp hx), hu hx] at h₁
      have h₂ : ‖e.1‖ ≠ 0 := norm_ne_zero_iff.2 fun h => he.ne_zero (Subtype.ext h)
      exact (mul_right_cancel₀ h₂ ((one_mul _).trans h₁)).symm
    · obtain rfl : g' = g :=
        Interval.Emb.ext (funext fun t => Subtype.ext ((hg' t).trans (hg t).symm))
      obtain ⟨d, hd⟩ := he.exists_mul_eq _ (hx.commute_star_mul hy)
      have e₁ : y = x * (star x * y) := by
        rw [← mul_assoc, Unitary.mul_star_self_of_mem hx.1, one_mul]
      have e₂ : y * e = d • (x * e) := by
        rw [← mul_smul_comm, ← hd, ← mul_assoc, ← e₁]
      have e₃ : α.hom K y * e = d • (α.hom K x * e) := by
        conv_lhs => rw [← hαe, ← hα, e₂, hαc, hα, hαe]
      rw [e₃, e₂, hxc, smul_comm]
  have hne : ∀ {g : Interval.Emb K K} {x}, IsImplementer A g x → x * e ≠ 0 := fun {g x} hx h =>
    he.ne_zero (by
      rw [← one_mul e, ← Unitary.star_mul_self_of_mem hx.1, mul_assoc, h, mul_zero])
  let χ : (ℝ → ℝ) → ℂ := fun w => if h : ∃ c, ‖c‖ = 1 ∧ R w c then h.choose else 1
  have hχ : ∀ {a b : ℝ} {w : ℝ → ℝ}, K.lo < a → b < K.hi → IsSupportedDiffeo a b w →
      ‖χ w‖ = 1 ∧ R w (χ w) := fun ha hb hw => by
    have h := hR ha hb hw
    simp only [χ, dif_pos h]
    exact h.choose_spec
  have h₁ := eq_one_of_continuous_character χ (fun ha hb hw => (hχ ha hb hw).1)
    (fun {a b v w} ha hb hv hw => ?_) (fun {a b w} ha hb hw hlim => ?_) ha hb hw
  · have h := (hχ ha hb hw).2 g hg x hx
    rwa [h₁, one_smul] at h
  · obtain ⟨g₁, x₁, hg₁, hx₁⟩ := hex ha hb hv
    obtain ⟨g₂, x₂, hg₂, hx₂⟩ := hex ha hb hw
    have h := (hχ ha hb (hv.comp hw)).2 (g₁.comp g₂) (fun t => (hg₁ _).trans (congrArg v (hg₂ t))) _
      (hx₁.mul hx₂)
    refine smul_left_injective ℂ (hne (hx₁.mul hx₂)) (h.symm.trans ?_)
    show _ = (χ v * χ w) • (x₁ * x₂ * e)
    rw [hα, mul_assoc, (hχ ha hb hw).2 g₂ hg₂ x₂ hx₂, mul_smul_comm, ← (he.commute x₂).eq,
      ← mul_assoc, (hχ ha hb hv).2 g₁ hg₁ x₁ hx₁, mul_assoc x₁ x₂, ← (he.commute x₂).eq,
      smul_mul_assoc, smul_smul, mul_comm, mul_assoc]
  · obtain ⟨δ, hδ, hδ'⟩ := exists_between
      (lt_min (lt_min (sub_pos.2 ha) (sub_pos.2 hb)) (half_pos (sub_pos.2 K.lt)))
    obtain ⟨hδ₁, hδ₂⟩ := lt_min_iff.1 hδ'
    obtain ⟨hδa, hδb⟩ := lt_min_iff.1 hδ₁
    let P : Interval := ⟨K.lo + δ, K.hi - δ, by linarith⟩
    have hPlo : K.lo < P.lo := show K.lo < K.lo + δ by linarith
    have hPhi : P.hi < K.hi := show K.hi - δ < K.hi by linarith
    choose f hf using fun n => (exists_supportedEmb (hw n) ha hb)
    choose f' hf' hr hfix using fun n => (exists_supportedEmb (K := P) (hw n)
      (show K.lo + δ < a by linarith) (show b < K.hi - δ by linarith))
    choose y hy using fun n => hA.innerCovariance (f' n) (hr n) (hfix n)
    let i : Interval.Emb P K := Interval.Emb.incl hPlo.le hPhi.le
    have hi : i.IsPreserving := fun _ _ h => h
    have hiy : ∀ n, IsImplementer A (f n) (A.map i (y n)) := fun n => by
      have hu : A.map i (y n) ∈ unitary (A.alg K).Elements :=
        Unitary.map_mem (A.mapHom i hi) (hy n).1
      refine ⟨hu, fun x => ?_⟩
      have h := IsImplementer.extend (r := 0) hA (by simpa using hPlo) (by simpa using hPhi)
        (i := i) (fun t => (add_zero _).symm) (hy n) (hw n).contDiff (hw n).deriv_pos
        (fun t => by rw [add_zero, add_zero]; exact hf' n t) (fun t ht => ?_)
        (Interval.Emb.id K) (f n) (fun t => (hf n).1 t) x
      · rw [A.map_id] at h
        rw [h, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
      · refine (hw n).eq_self t fun h => ?_
        rcases ht with ht | ht
        · have ht' : t ≤ K.lo + δ + 0 := ht
          linarith [h.1]
        · have ht' : K.hi - δ + 0 ≤ t := ht
          linarith [h.2]
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
    obtain ⟨z, hz, hc, hz₀⟩ := exists_limit_implementers hA hK hPlo hPhi (f := f)
      ⟨w, id, fun n => (hw n).contDiff, contDiff_id, fun n t => ((hf n).1 t).symm, fun t => rfl,
        fun k => (hlim k).tendstoUniformlyOn⟩ (i := i) (fun t => rfl) (fun n => (hy n).1)
      (fun n => (hiy n).2) U hU
    obtain ⟨c, hce⟩ := he.exists_mul_eq _ hc
    -- a vector of the projection
    obtain ⟨v, hv, hev⟩ : ∃ v, v ≠ 0 ∧ e.1 v = v := by
      by_contra! h
      refine he.ne_zero (Subtype.ext (ContinuousLinearMap.ext fun u => ?_))
      by_contra hu
      exact h (e.1 u) hu (DFunLike.congr_fun
        (congrArg Subtype.val he.isStarProjection.isIdempotentElem.eq) u)
    have hc₀ : c ≠ 0 := fun h => he.ne_zero (hz₀ e (by
      rw [h, zero_smul] at hce
      have h' := congrArg star hce
      rw [star_mul, star_zero, he.isStarProjection.isSelfAdjoint.star_eq] at h'
      rw [← (he.commute _).eq, h']))
    have hy₁ : ∀ n, ‖(y n).1‖ ≤ 1 := fun n => norm_coe_unitary_le (hy n).1
    have hval (x : (A.alg K).Elements) (hx : x * e = c • e) : ⟪v, x.1 v⟫_ℂ = c * ⟪v, v⟫_ℂ := by
      have h : x.1 (e.1 v) = c • e.1 v := DFunLike.congr_fun (congrArg Subtype.val hx) v
      rw [hev] at h
      rw [h, inner_smul_right]
    have hlim₁ : Tendsto (fun n => ⟪v, (A.map i (y n)).1 v⟫_ℂ) U (𝓝 (c * ⟪v, v⟫_ℂ)) := by
      rw [← hval _ hce]
      exact IsNormalMap.tendsto (A.normalMapHom i hi).rep (A.normalMapHom i hi).isNormalMap_rep
        (.of_forall hy₁) hz v v
    have hlim₂ : Tendsto (fun n => ⟪v, (α.hom K (A.map i (y n))).1 v⟫_ℂ) U (𝓝 (c * ⟪v, v⟫_ℂ)) := by
      rw [← hval (α.hom K (A.map i z)) (by conv_lhs => rw [← hαe, ← hα, hce, hαc, hαe])]
      exact IsNormalMap.tendsto ((α.hom K).comp (A.normalMapHom i hi)).rep
        ((α.hom K).comp (A.normalMapHom i hi)).isNormalMap_rep (.of_forall hy₁) hz v v
    have hcv : c * ⟪v, v⟫_ℂ ≠ 0 := mul_ne_zero hc₀ (inner_self_ne_zero.2 hv)
    have h := hlim₂.div hlim₁ hcv
    rw [div_self hcv] at h
    refine h.congr' ?_
    filter_upwards [hlim₁.eventually_ne hcv] with n hn
    refine (div_eq_iff hn).2 ?_
    have h' : (α.hom K (A.map i (y n))).1 (e.1 v) = χ (w n) • (A.map i (y n)).1 (e.1 v) :=
      DFunLike.congr_fun (congrArg Subtype.val ((hχ ha hb (hw n)).2 (f n) (hf n).1 _ (hiy n))) v
    rw [hev] at h'
    exact (congrArg _ h').trans (inner_smul_right _ _ _)

end Supplements.ConformalNets

end
