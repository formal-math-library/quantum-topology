/-
Homeomorphisms of an annulus are straightened on a band by an isotopy fixed on the edges.
-/
import Canon.Lemmas.Port.Topology.Plane.CircleHomeomorphism
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.ProjIcc

/-!
# Straightening a homeomorphism of an annulus on a band

A homeomorphism `u` of `Circle × [-1, 1]` that keeps both edges becomes, after a motion of the
source that fixes the edges, the product of the identity or of the inversion of the circle with
the identity on the band `-3/4 ≤ t ≤ -1/4`: a band where the map does not depend on `t` is
inserted at the lower edge and the map of that edge is straightened inside the band.

## Main results

* `Sutured.exists_isotopy_circle`: a homeomorphism of the circle is isotopic to a diffeomorphism.
* `Sutured.exists_bandMotion`: the motion.
-/

open scoped Manifold ContDiff
open Set Function unitInterval
open Topology

noncomputable section

namespace Sutured

/-- A homeomorphism of the circle is joined to a diffeomorphism by bijections. -/
theorem exists_isotopy_circle (β : Circle ≃ₜ Circle) :
    ∃ (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (κ : I → Circle → Circle), Continuous (uncurry κ) ∧
      (∀ s, Bijective (κ s)) ∧ (∀ z, κ 0 z = β z) ∧ ∀ z, κ 1 z = ρ z := by
  obtain ⟨e, he, G, hGc, hGb, hGn, hG0, hG1⟩ := Port.exists_circle_isotopy β
  let κ : I → Circle → Circle := fun s z =>
    ⟨G s z, mem_sphere_zero_iff_norm.2 ((hGn s z).trans (Circle.norm_coe z))⟩
  have hκ : ∀ s z, ((κ s z : Circle) : ℂ) = G s z := fun _ _ => rfl
  have hκc : Continuous (uncurry κ) :=
    (hGc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hκb : ∀ s, Bijective (κ s) := fun s => by
    refine ⟨fun z w h => Circle.coe_injective ((hGb s).1 (congrArg Subtype.val h)), fun w => ?_⟩
    obtain ⟨x, hx⟩ := (hGb s).2 (w : ℂ)
    have hn : ‖x‖ = 1 := by rw [← hGn s x, hx, Circle.norm_coe]
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hn⟩, Circle.coe_injective hx⟩
  have h0 : ∀ z, κ 0 z = β z := fun z => Circle.coe_injective (by
    simpa [hκ] using hG0 1 z zero_le_one)
  rcases he with rfl | rfl
  · exact ⟨Diffeomorph.refl (𝓡 1) Circle ∞, κ, hκc, hκb, h0,
      fun z => Circle.coe_injective (by simp [hκ, hG1])⟩
  · refine ⟨{ toEquiv := Equiv.inv Circle
              contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
              contMDiff_invFun := contMDiff_inv (𝓡 1) ∞ }, κ, hκc, hκb, h0,
      fun z => Circle.coe_injective ?_⟩
    rw [hκ, hG1]
    exact (Circle.coe_inv_eq_conj z).symm

/-- The position in the whole annulus of a point of the part `t ≥ a`. -/
def upperPos (a t : ℝ) : ℝ := -1 + 2 * (t - a) / (1 - a)

/-- The position in the part `t ≥ a` of a point of the whole annulus. -/
def upperPosInv (a w : ℝ) : ℝ := a + (w + 1) * (1 - a) / 2

theorem upperPos_upperPosInv {a : ℝ} (ha : a < 1) (w : ℝ) :
    upperPos a (upperPosInv a w) = w := by
  have : (1 : ℝ) - a ≠ 0 := by linarith
  rw [upperPos, upperPosInv]
  field_simp
  ring

theorem upperPosInv_upperPos {a : ℝ} (ha : a < 1) (t : ℝ) :
    upperPosInv a (upperPos a t) = t := by
  have : (1 : ℝ) - a ≠ 0 := by linarith
  rw [upperPos, upperPosInv]
  field_simp
  ring

theorem upperPos_mem {a t : ℝ} (ha : a < 1) (ht : t ∈ Icc a 1) :
    upperPos a t ∈ Icc (-1 : ℝ) 1 := by
  have h : 0 < 1 - a := by linarith
  rw [upperPos]
  constructor
  · linarith [div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 ht.1)) h.le]
  · have : 2 * (t - a) / (1 - a) ≤ 2 := (div_le_iff₀ h).2 (by linarith [ht.2])
    linarith

theorem upperPosInv_mem {a w : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hw : w ∈ Icc (-1 : ℝ) 1) :
    upperPosInv a w ∈ Icc (-1 : ℝ) 1 := by
  have h0 : 0 ≤ (w + 1) * (1 - a) := mul_nonneg (by linarith [hw.1]) (by linarith [ha.2])
  have h2 : (w + 1) * (1 - a) ≤ 2 * (1 - a) :=
    mul_le_mul_of_nonneg_right (by linarith [hw.2]) (by linarith [ha.2])
  rw [upperPosInv]
  constructor <;> linarith [ha.1]

/-- The bottom of the interval. -/
private abbrev lowEnd : Icc (-1 : ℝ) 1 := ⟨-1, left_mem_Icc.2 (by norm_num)⟩

/-- The top of the interval. -/
private abbrev highEnd : Icc (-1 : ℝ) 1 := ⟨1, right_mem_Icc.2 (by norm_num)⟩

/-- The nearest point of the interval. -/
private abbrev toBand (t : ℝ) : Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num) t

/-- A map of the annulus applied for `|t| ≤ 1`, the identity beyond. -/
def bandExtend (f : Circle × Icc (-1 : ℝ) 1 → Circle × Icc (-1 : ℝ) 1) (p : Circle × ℝ) :
    Circle × ℝ :=
  if |p.2| ≤ 1 then ((f (p.1, toBand p.2)).1, ((f (p.1, toBand p.2)).2 : ℝ)) else p

theorem bandExtend_apply (f : Circle × Icc (-1 : ℝ) 1 → Circle × Icc (-1 : ℝ) 1) (z : Circle)
    (t : Icc (-1 : ℝ) 1) : bandExtend f (z, t) = ((f (z, t)).1, ((f (z, t)).2 : ℝ)) := by
  rw [bandExtend, if_pos (abs_le.2 t.2), show toBand ((z, (t : ℝ)).2) = t from projIcc_val _ t]

theorem bandExtend_bandExtend {f g : Circle × Icc (-1 : ℝ) 1 → Circle × Icc (-1 : ℝ) 1}
    (h : ∀ x, f (g x) = x) (p : Circle × ℝ) : bandExtend f (bandExtend g p) = p := by
  by_cases hp : |p.2| ≤ 1
  · obtain ⟨z, t⟩ := p
    lift t to Icc (-1 : ℝ) 1 using abs_le.1 hp
    rw [bandExtend_apply g, bandExtend_apply f, Prod.mk.eta, h]
  · rw [bandExtend, bandExtend, if_neg hp, if_neg hp]

/-- **Straightening on a band.**  After a motion of the cylinder supported in the annulus, a
homeomorphism of the annulus that keeps the edges is a product on a band below the middle. -/
theorem exists_bandMotion (u : Circle × Icc (-1 : ℝ) 1 ≃ₜ Circle × Icc (-1 : ℝ) 1)
    (htop : ∀ z, ((u (z, highEnd)).2 : ℝ) = 1)
    (hbot : ∀ p, ((u p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1) :
    ∃ (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (Q : I → Circle × ℝ → Circle × ℝ),
      Continuous (uncurry Q) ∧ (∀ s, Bijective (Q s)) ∧ (∀ p, Q 0 p = p) ∧
      (∀ s p, 1 ≤ |p.2| → Q s p = p) ∧
      ∀ (z : Circle) (t : Icc (-1 : ℝ) 1), (t : ℝ) ∈ Icc (-(3 / 4) : ℝ) (-(1 / 4)) →
        Q 1 (z, t) = ((u.symm (ρ z, t)).1, ((u.symm (ρ z, t)).2 : ℝ)) := by
  -- the map of the lower edge
  have hlow : ∀ z, u (z, lowEnd) = ((u (z, lowEnd)).1, lowEnd) := fun z =>
    Prod.ext rfl (Subtype.ext ((hbot _).2 rfl))
  have hlow' : ∀ z, u.symm (z, lowEnd) = ((u.symm (z, lowEnd)).1, lowEnd) := fun z =>
    Prod.ext rfl (Subtype.ext ((hbot _).1 (by rw [u.apply_symm_apply])))
  let β : Circle ≃ₜ Circle :=
    { toFun := fun z => (u (z, lowEnd)).1
      invFun := fun z => (u.symm (z, lowEnd)).1
      left_inv := fun z => by
        show (u.symm ((u (z, lowEnd)).1, lowEnd)).1 = z
        rw [← hlow, u.symm_apply_apply]
      right_inv := fun z => by
        show (u ((u.symm (z, lowEnd)).1, lowEnd)).1 = z
        rw [← hlow', u.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hβ : ∀ z, β z = (u (z, lowEnd)).1 := fun _ => rfl
  obtain ⟨ρ, κ, hκc, hκb, hκ0, hκ1⟩ := exists_isotopy_circle β
  -- the top of the band and the weight of the straightening in it
  let a : I → ℝ := fun s => -1 + s
  have ha : ∀ s, a s ∈ Icc (-1 : ℝ) 0 := fun s =>
    ⟨show -1 ≤ -1 + (s : ℝ) by linarith [s.2.1], show -1 + (s : ℝ) ≤ 0 by linarith [s.2.2]⟩
  have ha1 : ∀ s, a s < 1 := fun s => lt_of_le_of_lt (ha s).2 one_pos
  let μ : I → ℝ → I := fun s t => projIcc 0 1 zero_le_one (4 * min (t + 1) (a s - t))
  have hμ0 : ∀ s t, min (t + 1) (a s - t) ≤ 0 → μ s t = 0 := fun s t h =>
    projIcc_of_le_left zero_le_one (by linarith)
  let T : I → Circle × Icc (-1 : ℝ) 1 → Circle × Icc (-1 : ℝ) 1 := fun s p =>
    if (p.2 : ℝ) ≤ a s then (κ (μ s p.2) p.1, p.2)
    else ((u (p.1, toBand (upperPos (a s) p.2))).1,
      toBand (upperPosInv (a s) (u (p.1, toBand (upperPos (a s) p.2))).2))
  have hTc : Continuous (uncurry T) := by
    have hac : Continuous fun q : I × Circle × Icc (-1 : ℝ) 1 => a q.1 := by fun_prop
    have ht : Continuous fun q : I × Circle × Icc (-1 : ℝ) 1 => (q.2.2 : ℝ) := by fun_prop
    have hup : Continuous fun q : I × Circle × Icc (-1 : ℝ) 1 =>
        u (q.2.1, toBand (upperPos (a q.1) q.2.2)) :=
      u.continuous.comp (continuous_snd.fst.prodMk (continuous_projIcc.comp
        (continuous_const.add ((continuous_const.mul (ht.sub hac)).div (continuous_const.sub hac)
          fun q => by linarith [ha1 q.1]))))
    refine Continuous.if_le ?_ ?_ ht hac fun q hq => ?_
    · refine Continuous.prodMk (hκc.comp (Continuous.prodMk ?_ continuous_snd.fst))
        continuous_snd.snd
      exact (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
        (continuous_const.mul ((ht.add continuous_const).min (hac.sub ht)))
    · refine hup.fst.prodMk (continuous_projIcc.comp ?_)
      show Continuous fun q : I × Circle × Icc (-1 : ℝ) 1 => a q.1 + (((u _).2 : ℝ) + 1) *
        (1 - a q.1) / 2
      exact hac.add ((((continuous_subtype_val.comp hup.snd).add continuous_const).mul
        (continuous_const.sub hac)).div_const 2)
    · have h1 : toBand (upperPos (a q.1) q.2.2) = lowEnd := by
        rw [hq, upperPos, sub_self, mul_zero, zero_div, add_zero]
        exact projIcc_left (by norm_num)
      rw [h1, hμ0 _ _ ((min_le_right _ _).trans (by linarith)), hκ0, hβ]
      refine Prod.ext rfl ?_
      show q.2.2 = toBand (upperPosInv (a q.1) _)
      rw [(hbot (q.2.1, lowEnd)).2 rfl, upperPosInv, neg_add_cancel, zero_mul, zero_div, add_zero,
        ← hq]
      exact (projIcc_val _ _).symm
  have hlower : ∀ s z {t : Icc (-1 : ℝ) 1}, (t : ℝ) ≤ a s → T s (z, t) = (κ (μ s t) z, t) :=
    fun s z t h => if_pos h
  have hupper : ∀ s z {t : Icc (-1 : ℝ) 1} (h' : a s < t),
      ∃ q, q = u (z, ⟨upperPos (a s) t, upperPos_mem (ha1 s) ⟨h'.le, t.2.2⟩⟩) ∧
        (T s (z, t)).1 = q.1 ∧ ((T s (z, t)).2 : ℝ) = upperPosInv (a s) q.2 ∧
          a s < upperPosInv (a s) q.2 := by
    intro s z t h'
    have hm := upperPos_mem (ha1 s) ⟨h'.le, t.2.2⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [T, if_neg (not_le.2 h'), toBand, projIcc_of_mem _ hm]
    · simp only [T, if_neg (not_le.2 h'), toBand, projIcc_of_mem _ hm]
      rw [projIcc_of_mem _ (upperPosInv_mem ⟨(ha s).1, (ha1 s).le⟩ (Subtype.prop _))]
    · have hne : ((u (z, ⟨_, hm⟩)).2 : ℝ) ≠ -1 := fun h => by
        have := (hbot _).1 h
        rw [show ((z, (⟨_, hm⟩ : Icc (-1 : ℝ) 1)).2 : ℝ) = upperPos (a s) t from rfl,
          upperPos] at this
        have hpos : 0 < 2 * ((t : ℝ) - a s) / (1 - a s) :=
          div_pos (by linarith) (by linarith [ha1 s])
        linarith
      have hlt : -1 < ((u (z, ⟨_, hm⟩)).2 : ℝ) :=
        lt_of_le_of_ne (u (z, ⟨_, hm⟩)).2.2.1 (Ne.symm hne)
      rw [upperPosInv]
      have : 0 < (((u (z, ⟨_, hm⟩)).2 : ℝ) + 1) * (1 - a s) :=
        mul_pos (by linarith) (by linarith [ha1 s])
      linarith
  have hTb : ∀ s, Bijective (T s) := by
    intro s
    refine ⟨fun ⟨z, t⟩ ⟨z', t'⟩ h => ?_, fun ⟨y, τ⟩ => ?_⟩
    · rcases le_or_gt (t : ℝ) (a s) with ht | ht <;> rcases le_or_gt (t' : ℝ) (a s) with ht' | ht'
      · rw [hlower s z ht, hlower s z' ht', Prod.ext_iff] at h
        obtain ⟨h1, rfl⟩ := h
        rw [(hκb _).1 h1]
      · obtain ⟨q, -, -, h2, h3⟩ := hupper s z' ht'
        rw [hlower s z ht] at h
        rw [← h] at h2
        exact absurd ht (not_le.2 (h2 ▸ h3))
      · obtain ⟨q, -, -, h2, h3⟩ := hupper s z ht
        rw [hlower s z' ht'] at h
        rw [h] at h2
        exact absurd ht' (not_le.2 (h2 ▸ h3))
      · obtain ⟨q, hq, h1, h2, -⟩ := hupper s z ht
        obtain ⟨q', hq', h1', h2', -⟩ := hupper s z' ht'
        have hqq : q = q' := by
          refine Prod.ext (h1.symm.trans ((congrArg Prod.fst h).trans h1')) (Subtype.ext ?_)
          have hh := h2.symm.trans ((congrArg (fun x => ((x.2 : Icc (-1 : ℝ) 1) : ℝ)) h).trans h2')
          have := congrArg (upperPos (a s)) hh
          rwa [upperPos_upperPosInv (ha1 s), upperPos_upperPosInv (ha1 s)] at this
        have := u.injective (hq.symm.trans (hqq.trans hq'))
        obtain ⟨rfl, h4⟩ := Prod.ext_iff.1 this
        refine Prod.ext rfl (Subtype.ext ?_)
        have := congrArg (fun x : Icc (-1 : ℝ) 1 => upperPosInv (a s) x) h4
        simpa [upperPosInv_upperPos (ha1 s)] using this
    · rcases le_or_gt (τ : ℝ) (a s) with hτ | hτ
      · obtain ⟨z, hz⟩ := (hκb (μ s τ)).2 y
        exact ⟨(z, τ), by rw [hlower s z hτ, hz]⟩
      · have hw := upperPos_mem (ha1 s) ⟨hτ.le, τ.2.2⟩
        set q := u.symm (y, ⟨_, hw⟩) with hq
        have hqne : ((q.2 : Icc (-1 : ℝ) 1) : ℝ) ≠ -1 := fun h => by
          have := (hbot q).2 h
          rw [hq, u.apply_symm_apply, show ((y, (⟨_, hw⟩ : Icc (-1 : ℝ) 1)).2 : ℝ) =
            upperPos (a s) τ from rfl, upperPos] at this
          have hpos : 0 < 2 * ((τ : ℝ) - a s) / (1 - a s) :=
            div_pos (by linarith) (by linarith [ha1 s])
          linarith
        have hlt : a s < upperPosInv (a s) q.2 := by
          have : 0 < ((q.2 : ℝ) + 1) * (1 - a s) :=
            mul_pos (by linarith [lt_of_le_of_ne q.2.2.1 (Ne.symm hqne)]) (by linarith [ha1 s])
          rw [upperPosInv]
          linarith
        refine ⟨(q.1, ⟨_, upperPosInv_mem ⟨(ha s).1, (ha1 s).le⟩ q.2.2⟩), ?_⟩
        obtain ⟨r, hr, h1, h2, -⟩ := hupper s q.1 (t := ⟨_, _⟩) hlt
        have hru : r = (y, ⟨_, hw⟩) := by
          rw [hr]
          have he : (⟨_, upperPos_mem (ha1 s) ⟨hlt.le, (upperPosInv_mem
              ⟨(ha s).1, (ha1 s).le⟩ q.2.2).2⟩⟩ : Icc (-1 : ℝ) 1) = q.2 :=
            Subtype.ext (upperPos_upperPosInv (ha1 s) _)
          exact (congrArg (fun x => u (q.1, x)) he).trans (by rw [hq]; exact u.apply_symm_apply _)
        refine Prod.ext (h1.trans (by rw [hru])) (Subtype.ext (h2.trans ?_))
        rw [hru]
        exact upperPosInv_upperPos (ha1 s) _
  have hT0 : ∀ p, T 0 p = u p := fun ⟨z, t⟩ => by
    have ha0 : a 0 = -1 := by simp [a]
    rcases le_or_gt (t : ℝ) (a 0) with ht | ht
    · obtain rfl : t = lowEnd := Subtype.ext (le_antisymm (ht.trans ha0.le) t.2.1)
      rw [hlower 0 z ht, hμ0 _ _ ((min_le_left _ _).trans (by norm_num)), hκ0, hβ, ← hlow]
    · obtain ⟨q, hq, h1, h2, -⟩ := hupper 0 z ht
      have : q = u (z, t) := hq.trans (congrArg (fun x => u (z, x)) (Subtype.ext (by
        show upperPos (a 0) t = t
        rw [ha0, upperPos]
        ring)))
      refine Prod.ext (h1.trans (by rw [this])) (Subtype.ext (h2.trans ?_))
      rw [this, ha0, upperPosInv]
      ring
  have hTlow : ∀ s z, T s (z, lowEnd) = u (z, lowEnd) := fun s z => by
    rw [hlower s z (ha s).1, hμ0 _ _ ((min_le_left _ _).trans (by norm_num)), hκ0, hβ, ← hlow]
  have hTtop : ∀ s z, T s (z, highEnd) = u (z, highEnd) := fun s z => by
    obtain ⟨q, hq, h1, h2, -⟩ := hupper s z (t := highEnd) (ha1 s)
    have hq' : q = u (z, highEnd) := hq.trans (congrArg (fun x => u (z, x)) (Subtype.ext (by
      show upperPos (a s) 1 = 1
      rw [upperPos, mul_div_assoc, div_self (by linarith [ha1 s])]
      norm_num)))
    refine Prod.ext (h1.trans (by rw [hq'])) (Subtype.ext (h2.trans ?_))
    rw [hq', upperPosInv, htop]
    ring
  -- the motion
  let R : I → Circle × Icc (-1 : ℝ) 1 → Circle × Icc (-1 : ℝ) 1 := fun s => u.symm ∘ T s
  have hRb : ∀ s, Bijective (R s) := fun s => u.symm.bijective.comp (hTb s)
  have hedge : ∀ s z {t : Icc (-1 : ℝ) 1}, |(t : ℝ)| = 1 → R s (z, t) = (z, t) := by
    intro s z t ht
    rcases (abs_eq zero_le_one).1 ht with h | h
    · obtain rfl : t = highEnd := Subtype.ext h
      show u.symm (T s (z, highEnd)) = _
      rw [hTtop, u.symm_apply_apply]
    · obtain rfl : t = lowEnd := Subtype.ext h
      show u.symm (T s (z, lowEnd)) = _
      rw [hTlow, u.symm_apply_apply]
  refine ⟨ρ, fun s => bandExtend (R s), ?_, fun s => ?_, fun p => ?_, fun s p hp => ?_,
    fun z t ht => ?_⟩
  · have hR : Continuous fun q : I × Circle × ℝ => R q.1 (q.2.1, toBand q.2.2) :=
      u.symm.continuous.comp (hTc.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
        (continuous_projIcc.comp continuous_snd.snd))))
    refine Continuous.if_le (hR.fst.prodMk (continuous_subtype_val.comp hR.snd)) continuous_snd
      (continuous_abs.comp continuous_snd.snd) continuous_const fun q hq => ?_
    have hmem : q.2.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hq.le
    have htb : toBand q.2.2 = ⟨q.2.2, hmem⟩ := projIcc_of_mem _ hmem
    rw [htb, hedge q.1 q.2.1 (t := ⟨q.2.2, hmem⟩) hq]
  · exact bijective_iff_has_inverse.2 ⟨bandExtend (Equiv.ofBijective _ (hRb s)).symm,
      bandExtend_bandExtend fun x => Equiv.ofBijective_symm_apply_apply _ (hRb s) x,
      bandExtend_bandExtend fun x => Equiv.ofBijective_apply_symm_apply _ (hRb s) x⟩
  · obtain ⟨z, t⟩ := p
    by_cases ht : |t| ≤ 1
    · lift t to Icc (-1 : ℝ) 1 using abs_le.1 ht
      have : R 0 (z, t) = (z, t) := by
        show u.symm (T 0 (z, t)) = _
        rw [hT0, u.symm_apply_apply]
      show bandExtend (R 0) (z, (t : ℝ)) = (z, (t : ℝ))
      rw [bandExtend_apply, this]
    · exact if_neg ht
  · obtain ⟨z, t⟩ := p
    rcases eq_or_lt_of_le hp with h | h
    · lift t to Icc (-1 : ℝ) 1 using abs_le.1 h.ge
      show bandExtend (R s) (z, (t : ℝ)) = (z, (t : ℝ))
      rw [bandExtend_apply, hedge s z h.symm]
    · exact if_neg (not_le.2 h)
  · have ha' : a 1 = 0 := by simp [a]
    have hμ1 : μ 1 t = 1 := projIcc_of_right_le zero_le_one (by
      rw [ha']
      have : 1 / 4 ≤ min ((t : ℝ) + 1) (0 - t) := le_min (by linarith [ht.1]) (by linarith [ht.2])
      linarith)
    show bandExtend (R 1) (z, (t : ℝ)) = _
    rw [bandExtend_apply]
    show ((u.symm (T 1 (z, t))).1, ((u.symm (T 1 (z, t))).2 : ℝ)) = _
    rw [hlower 1 z (by rw [ha']; linarith [ht.2]), hμ1, hκ1]

end Sutured
