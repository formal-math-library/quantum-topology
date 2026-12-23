import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Split
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Straightening

/-!
# Disjoint curves on the torus have the same slope

An essential simple closed curve on the torus that misses a curve of slope `r` lies in the strip
along that curve, where it is isotopic to a level circle, so it has slope `r` as well.

## Main results

* `Canon.Slope.IsRepresentedBy.of_disjoint`
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval

namespace Canon

/-- An embedded, non-contractible circle in the open strip is isotopic on the torus to the curve
along which the strip runs. -/
lemma areAmbientIsotopic_range_torusStripMap {p q : ℤ} (hpq : IsCoprime p q) (hq : 0 < q)
    (F : C(Circle, Circle × ℝ)) (hF : Injective F) (hFs : ∀ u, (F u).2 ∈ Ioo (0 : ℝ) 1)
    (hn : ¬ F.Nullhomotopic) :
    AreAmbientIsotopic (range fun u => torusStripMap p q (F u)) (range (torusCurve p q)) := by
  obtain ⟨m, ⟨hm0, hm1⟩, g, hg, hgF⟩ := exists_isBandShear_image_level zero_lt_one F hF hFs hn
  set w := min m (1 - m) / 2
  have hw : 0 < w := half_pos (lt_min hm0 (by linarith))
  let E : C(Circle × ℝ, Circle × ℝ) := ⟨fun x => g (x.1, m + w * x.2), by fun_prop⟩
  have hF0 : ∀ u, ∃ v, E (v, 0) = F u := fun u => by
    obtain ⟨⟨v, s⟩, hs, hv⟩ := hgF.superset (mem_range_self u)
    obtain rfl : s = m := hs.2
    exact ⟨v, by simpa [E] using hv⟩
  have hE : IsEssentialBand 0 1 E :=
    { injOn := fun x _ y _ h => by
        have h' := g.injective h
        simp only [Prod.mk.injEq, add_right_inj, mul_right_inj' hw.ne'] at h'
        exact Prod.ext h'.1 h'.2
      snd_mem := fun x hx => by
        obtain ⟨h₁, h₂⟩ := mem_cylinderBand.1 hx
        refine hg.snd_mem_Ioo_iff.2 ?_
        show m + w * x.2 ∈ Ioo (0 : ℝ) 1
        have h₃ : w + w = min m (1 - m) := add_halves _
        have := min_le_left m (1 - m)
        have := min_le_right m (1 - m)
        constructor <;> nlinarith
      not_nullhomotopic := fun h0 => hn (by
        choose v hv using hF0
        have hvc : Continuous v := (show Continuous fun u => (g.symm (F u)).1 by fun_prop).congr
          fun u => by simp [← hv u, E]
        convert h0.comp_left ⟨v, hvc⟩ using 1
        exact ContinuousMap.ext fun u => (hv u).symm) }
  obtain ⟨Φ, hΦ1, hΦ0, hΦout, π', η, θ, -, hs⟩ := exists_straightening_family (fun _ : Unit => E)
    (fun _ => hE) Subsingleton.pairwise (fun _ => 1 / 2) (1 / 4) (by norm_num)
    (fun _ _ => by norm_num) (fun i j hij hj => by simp at hj; omega)
  obtain ⟨ψ, hψ, hψe⟩ := exists_isotopy_torusStripMap hpq hq Φ hΦ1 hΦ0 hΦout
  obtain ⟨h, hh⟩ := exists_fibreRotation (ContinuousMap.const Circle (-(π / q)))
  have hlev : ∀ u, h (ψ (torusStripMap p q (E (θ () u, 0)))) = torusCurve p q u := fun u => by
    rw [hψe _ (mem_cylinderBand.2 ((hE.snd_mem _ (mem_cylinderBand.2 (by norm_num))).imp
        le_of_lt le_of_lt)), (hs ()).2.2 u 0 (by norm_num), mul_zero, add_zero, hh.2]
    refine Prod.ext rfl ?_
    show u ^ p * Circle.exp (2 * π * (1 / 2) / q) * Circle.exp (-(π / q)) = u ^ p
    rw [mul_assoc, ← Circle.exp_add, show 2 * π * (1 / 2) / q + -(π / q) = 0 by ring,
      Circle.exp_zero, mul_one]
  refine ⟨ψ.trans h, hψ.trans_congr hh.1, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := hF0 u
    obtain ⟨v, rfl⟩ := (θ ()).surjective v
    exact ⟨v, (hlev v).symm.trans (congrArg (fun z => h (ψ (torusStripMap p q z))) hv)⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨_, ?_, hlev u⟩
    obtain ⟨v, hv⟩ := hgF.subset
      (⟨(θ () u, m), ⟨trivial, rfl⟩, rfl⟩ : g (θ () u, m) ∈ g '' (univ ×ˢ {m}))
    exact ⟨v, by simp [hv, E]⟩

/-- A simple closed curve that is not null-homotopic and misses the curve `p μ + q λ` is isotopic
to it. -/
lemma areAmbientIsotopic_torusCurve_of_disjoint {p q : ℤ} (hpq : IsCoprime p q) (hq : 0 < q)
    {C : Set Torus} (hC : IsNontrivialSimpleClosedCurve C)
    (hd : Disjoint C (range (torusCurve p q))) :
    AreAmbientIsotopic C (range (torusCurve p q)) := by
  obtain ⟨c, hc, rfl, hn⟩ := hC
  obtain ⟨F, hF, hFs⟩ := exists_torusStripLift hpq hq c fun z hz =>
    disjoint_left.1 hd (mem_range_self z) hz
  have := areAmbientIsotopic_range_torusStripMap hpq hq F
    (fun a b hab => hc.injective (by rw [← hF, ← hF, hab])) hFs fun h0 => hn (by
      convert h0.comp_right ⟨torusStripMap p q, continuous_torusStripMap⟩ using 1
      exact ContinuousMap.ext fun u => (hF u).symm)
  simpa only [hF] using this

/-- Two disjoint simple closed curves on the torus that are not null-homotopic have the same
slope. -/
theorem Slope.IsRepresentedBy.of_disjoint {r : OnePoint ℚ} {C C' : Set Torus}
    (h : (Slope.ofRat r).IsRepresentedBy C) (h' : IsNontrivialSimpleClosedCurve C')
    (hd : Disjoint C C') : (Slope.ofRat r).IsRepresentedBy C' := by
  obtain ⟨hN, hC⟩ := h
  refine ⟨h', ?_⟩
  -- a homeomorphism taking `C` to a curve takes `C'` to a non-trivial curve that misses it
  have hmove : ∀ {p q : ℤ}, IsCoprime p q → 0 < q → ∀ k : Torus ≃ₜ Torus,
      k '' C = range (torusCurve p q) → AreAmbientIsotopic (k '' C') (range (torusCurve p q)) := by
    intro p q hpq hq k hk
    refine areAmbientIsotopic_torusCurve_of_disjoint hpq hq ?_ (hk ▸ ?_)
    · obtain ⟨c, hc, rfl, hn⟩ := h'
      refine ⟨(k : C(Torus, Torus)).comp c, k.isEmbedding.comp hc, range_comp k c, fun h0 => hn ?_⟩
      convert h0.comp_right (k.symm : C(Torus, Torus)) using 1
      exact ContinuousMap.ext fun u => (k.symm_apply_apply (c u)).symm
    · exact ((disjoint_image_iff k.injective).2 hd).symm
  induction r using OnePoint.rec with
  | infty =>
    obtain ⟨k, hk, hkC⟩ : AreAmbientIsotopic C (range (torusCurve 1 0)) := Quotient.exact hC
    let sw : Torus ≃ₜ Torus := Homeomorph.prodComm Circle Circle
    have hsw : sw '' range (torusCurve 1 0) = range (torusCurve 0 1) := by
      rw [← range_comp]
      exact congrArg range (funext fun z => by simp [sw, torusCurve])
    have hkC' : k.trans sw '' C = range (torusCurve 0 1) := by
      rw [← hsw, ← hkC]
      exact image_comp sw k C
    obtain ⟨l, hl, hlC⟩ := hmove isCoprime_one_right one_pos (k.trans sw) hkC'
    refine Quotient.sound ⟨k.trans ((sw.trans l).trans sw), ?_, ?_⟩
    · have := hk.trans_congr (((AreIsotopic.refl sw).trans_congr hl).trans_congr
        (AreIsotopic.refl sw))
      rwa [show (Homeomorph.refl Torus).trans ((sw.trans (Homeomorph.refl Torus)).trans sw) =
        Homeomorph.refl Torus from Homeomorph.ext fun z => by simp [sw]] at this
    · have h10 : sw '' range (torusCurve 0 1) = range (torusCurve 1 0) := by
        rw [← hsw, image_image]
        simp [sw]
      show k.trans ((sw.trans l).trans sw) '' C' = range (torusCurve 1 0)
      rw [← h10, ← hlC]
      simp only [image_image]
      rfl
  | coe r =>
    obtain ⟨k, hk, hkC⟩ : AreAmbientIsotopic C (range (torusCurve r.num r.den)) :=
      Quotient.exact hC
    have hk' : AreAmbientIsotopic C' (k '' C') := ⟨k, hk, rfl⟩
    exact Quotient.sound (hk'.trans
      (hmove (Rat.isCoprime_num_den r) (by exact_mod_cast r.pos) k hkC))

end Canon

end
