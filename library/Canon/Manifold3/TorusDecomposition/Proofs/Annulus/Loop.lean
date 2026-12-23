/-
Loops of annuli.
-/
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Lemmas.Topology.MappingTorus.Presentation
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.Topology.UnitInterval

/-!
# Loops of annuli

An annulus `e : Circle × [0, 1] → Y` is a map; its circles are the images of the circles
`Circle × {t}`.  Two annuli with a common end circle make one annulus with the circles of both,
and a space covered by an annulus whose two ends are one circle is a torus in coordinates in which
those circles are the circles `{u} × S¹`, or else the mapping torus of the inversion.

## Main results

* `NormalSurfaces.AnnulusCut.exists_concat`: two annuli with a common end.
* `NormalSurfaces.AnnulusCut.exists_loopCoordinates`: an annulus closed up.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Real

namespace NormalSurfaces.AnnulusCut

variable {Y : Type*} [TopologicalSpace Y]

/-- The circle of an annulus at a height. -/
abbrev circleAt (e : Circle × I → Y) (t : I) : Set Y := range fun z => e (z, t)

/-- The circles of an annulus. -/
abbrev circlesOf (e : Circle × I → Y) : Set (Set Y) := range (circleAt e)

/-- An injective self-map of the circle is a homeomorphism. -/
theorem exists_homeomorph_of_injective {h : Circle → Circle} (hc : Continuous h)
    (hi : Injective h) : ∃ k : Circle ≃ₜ Circle, ∀ z, k z = h z :=
  ⟨hc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective h ⟨hi, Canon.surjective_of_injective_circle hc hi⟩), fun _ => rfl⟩

/-- Two parametrisations of one circle differ by a homeomorphism of the circle. -/
theorem exists_reparam [T2Space Y] {f g : Circle → Y} (hf : Continuous f) (hg : Continuous g)
    (hfi : Injective f) (hgi : Injective g) (h : range f = range g) :
    ∃ k : Circle ≃ₜ Circle, ∀ z, g (k z) = f z := by
  let ef := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  let eg := (hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph
  refine ⟨(ef.trans (Homeomorph.setCongr h)).trans eg.symm, fun z => ?_⟩
  exact congrArg Subtype.val (eg.apply_symm_apply (Homeomorph.setCongr h (ef z)))

/-- The circles of the first half and of the second half of the unit interval. -/
private def fstHalf (t : I) : I := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

private def sndHalf (t : I) : I := ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

/-- **Two annuli with a common end circle** make one annulus with the circles of both.  It is
injective below its top if the two annuli meet only in the common end and in a circle that is
the bottom of the first and the top of the second; injective, if in the common end alone. -/
theorem exists_concat [T2Space Y] {e₁ e₂ : C(Circle × I, Y)} (h₁ : Injective e₁)
    (h₂ : Injective e₂) (hend : circleAt e₁ 1 = circleAt e₂ 0)
    (hmeet : range e₁ ∩ range e₂ ⊆ circleAt e₁ 1 ∪ circleAt e₁ 0 ∩ circleAt e₂ 1) :
    ∃ e : C(Circle × I, Y), range e = range e₁ ∪ range e₂ ∧
      circlesOf e₁ ∪ circlesOf e₂ ⊆ circlesOf e ∧ circleAt e 0 = circleAt e₁ 0 ∧
      circleAt e 1 = circleAt e₂ 1 ∧ (Injective fun z => e (z, 1)) ∧
      InjOn e {p | p.2 ≠ 1} ∧
      (range e₁ ∩ range e₂ ⊆ circleAt e₁ 1 → Injective e) := by
  classical
  obtain ⟨k, hk⟩ := exists_reparam (f := fun z => e₁ (z, 1)) (g := fun z => e₂ (z, 0))
    (by fun_prop) (by fun_prop) (fun x y h => congrArg Prod.fst (h₁ h))
    (fun x y h => congrArg Prod.fst (h₂ h)) hend
  let up : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let dn : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  let f : Circle × I → Y := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then e₁ (p.1, up p.2) else e₂ (k p.1, dn p.2)
  have hcont : Continuous f := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      fun p hp => ?_
    rw [show up p.2 = 1 from projIcc_of_right_le _ (by rw [hp]; norm_num),
      show dn p.2 = 0 from projIcc_of_le_left _ (by rw [hp]; norm_num)]
    exact (hk p.1).symm
  have hlo : ∀ z t, f (z, fstHalf t) = e₁ (z, t) := fun z t => by
    have h : (fstHalf t : ℝ) = t / 2 := rfl
    simp only [f, h, if_pos (show (t : ℝ) / 2 ≤ 1 / 2 by linarith [t.2.2])]
    refine congrArg (fun s => e₁ (z, s)) (Subtype.ext ?_)
    simp [up, h, mul_div_cancel₀]
  have hhi : ∀ z t, f (z, sndHalf t) = e₂ (k z, t) := fun z t => by
    have h : (sndHalf t : ℝ) = (t + 1) / 2 := rfl
    rcases eq_or_ne t 0 with rfl | ht
    · rw [show sndHalf 0 = fstHalf 1 from Subtype.ext (by simp [sndHalf, fstHalf]), hlo, hk]
    · have ht' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)
      simp only [f, h, if_neg (show ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2 by linarith)]
      refine congrArg (fun s => e₂ (k z, s)) (Subtype.ext ?_)
      simp [dn, h, mul_div_cancel₀]
  have hsplit : ∀ u : I, (∃ t, u = fstHalf t) ∨ ∃ t, t ≠ 0 ∧ u = sndHalf t := fun u => by
    rcases le_or_gt (u : ℝ) (1 / 2) with hu | hu
    · exact .inl ⟨⟨2 * u, by constructor <;> linarith [u.2.1]⟩,
        Subtype.ext (by simp [fstHalf])⟩
    · refine .inr ⟨⟨2 * u - 1, by constructor <;> linarith [u.2.2]⟩, fun e => ?_,
        Subtype.ext (by simp [sndHalf])⟩
      have := congrArg Subtype.val e
      simp at this
      linarith
  have hlev₁ : ∀ t, circleAt f (fstHalf t) = circleAt e₁ t := fun t => by simp only [circleAt, hlo]
  have hlev₂ : ∀ t, circleAt f (sndHalf t) = circleAt e₂ t := fun t => by
    simp only [circleAt, hhi]
    exact k.surjective.range_comp fun z => e₂ (z, t)
  have h0 : fstHalf 0 = 0 := Subtype.ext (by simp [fstHalf])
  have h1 : sndHalf 1 = 1 := Subtype.ext (by norm_num [sndHalf])
  -- a common value in the interior of both halves
  have hmix : ∀ z t w s, f (z, fstHalf t) = f (w, sndHalf s) → s ≠ 0 →
      (e₁ (z, t) ∈ circleAt e₁ 1 → False) ∧
        (e₁ (z, t) ∈ circleAt e₁ 0 ∩ circleAt e₂ 1 → s = 1) := by
    intro z t w s h hs
    rw [hlo, hhi] at h
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rw [hend, h] at hm
      obtain ⟨v, hv⟩ := hm
      exact hs (congrArg Prod.snd (h₂ hv)).symm
    · obtain ⟨v, hv⟩ := hm.2
      exact (congrArg Prod.snd (h₂ (hv.trans h))).symm
  refine ⟨⟨f, hcont⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨⟨z, u⟩, rfl⟩
      rcases hsplit u with ⟨t, rfl⟩ | ⟨t, -, rfl⟩
      exacts [.inl ⟨_, (hlo z t).symm⟩, .inr ⟨_, (hhi z t).symm⟩]
    · rintro _ ⟨⟨z, t⟩, rfl⟩
      exact ⟨_, hlo z t⟩
    · rintro _ ⟨⟨z, t⟩, rfl⟩
      obtain ⟨w, rfl⟩ := k.surjective z
      exact ⟨_, hhi w t⟩
  · rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    exacts [⟨_, hlev₁ t⟩, ⟨_, hlev₂ t⟩]
  · exact (congrArg (circleAt f) h0.symm).trans (hlev₁ 0)
  · exact (congrArg (circleAt f) h1.symm).trans (hlev₂ 1)
  · intro x y h
    change f (x, 1) = f (y, 1) at h
    rw [← h1, hhi, hhi] at h
    exact k.injective (congrArg Prod.fst (h₂ h))
  all_goals
    first
    | rintro ⟨z, u⟩ hu ⟨w, v⟩ hv h
    | rintro hstrict ⟨z, u⟩ ⟨w, v⟩ h
    rcases hsplit u with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩ <;> rcases hsplit v with ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
    · simp only [ContinuousMap.coe_mk, hlo] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₁ h)
      rfl
    · obtain ⟨no, top⟩ := hmix z t w s h hs
      simp only [ContinuousMap.coe_mk, hlo, hhi] at h
      rcases hmeet ⟨mem_range_self (z, t), h ▸ mem_range_self _⟩ with hm | hm
      · exact (no hm).elim
      · first
        | exact absurd ((congrArg sndHalf (top hm)).trans h1) hv
        | exact (no (hstrict ⟨mem_range_self (z, t), h ▸ mem_range_self _⟩)).elim
    · obtain ⟨no, top⟩ := hmix w s z t h.symm ht
      simp only [ContinuousMap.coe_mk, hlo, hhi] at h
      rcases hmeet ⟨mem_range_self (w, s), h ▸ mem_range_self _⟩ with hm | hm
      · exact (no hm).elim
      · first
        | exact absurd ((congrArg sndHalf (top hm)).trans h1) hu
        | exact (no (hstrict ⟨mem_range_self (w, s), h ▸ mem_range_self _⟩)).elim
    · simp only [ContinuousMap.coe_mk, hhi] at h
      obtain ⟨h', rfl⟩ := Prod.mk.inj (h₂ h)
      exact Prod.ext (k.injective h') rfl

/-- An annulus read downwards has the same circles. -/
theorem exists_reverse (e : C(Circle × I, Y)) :
    ∃ e' : C(Circle × I, Y), range e' = range e ∧ circlesOf e' = circlesOf e ∧
      circleAt e' 0 = circleAt e 1 ∧ circleAt e' 1 = circleAt e 0 ∧
      (Injective e → Injective e') := by
  refine ⟨e.comp ⟨fun p => (p.1, σ p.2), by fun_prop⟩, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · exact (Surjective.range_comp (f := fun p : Circle × I => (p.1, σ p.2))
      (fun p => ⟨(p.1, σ p.2), Prod.ext rfl (unitInterval.symm_symm p.2)⟩) e :)
  · exact (Surjective.range_comp (fun t => ⟨σ t, unitInterval.symm_symm t⟩) (circleAt e) :)
  · simp [circleAt]
  · simp [circleAt]
  · intro p q hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h (a₁ := (p.1, σ p.2)) (a₂ := (q.1, σ q.2)) hpq)
    exact Prod.ext h1 (unitInterval.symm_inj.1 h2)

/-- Surjections of a compact space onto Hausdorff spaces with one kernel differ by a
homeomorphism. -/
theorem exists_homeomorph_of_fibres_eq {A B C : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [T2Space C] {f : A → B} {g : A → C}
    (hf : Continuous f) (hg : Continuous g) (hfs : Surjective f) (hgs : Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) : ∃ φ : B ≃ₜ C, ∀ a, φ (f a) = g a := by
  have : CompactSpace B := hfs.compactSpace hf
  let φ : B → C := fun b => g (surjInv hfs b)
  have hφ : ∀ a, φ (f a) = g a := fun a => (h _ _).1 (surjInv_eq hfs (f a))
  have hφc : Continuous φ := ((hf.isClosedMap.isQuotientMap hf hfs).continuous_iff).2
    (hg.congr fun a => (hφ a).symm)
  have hb : Bijective φ := by
    refine ⟨fun x y e => ?_, fun c => ?_⟩
    · obtain ⟨a, rfl⟩ := hfs x
      obtain ⟨b, rfl⟩ := hfs y
      exact (h a b).2 (by rwa [hφ, hφ] at e)
    · obtain ⟨a, rfl⟩ := hgs c
      exact ⟨f a, hφ a⟩
  exact ⟨hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hb), hφ⟩

/-- **An annulus with one circle at its two ends** gives coordinates of a torus in which its
circles are the circles `{u} × S¹`, or else presents the space as the mapping torus of the
inversion of the circle. -/
theorem exists_loopCoordinates [T2Space Y] (e : C(Circle × I, Y)) (hs : Surjective e)
    (hi : InjOn e {p | p.2 ≠ 1}) (hi1 : Injective fun z => e (z, 1))
    (hend : circleAt e 1 = circleAt e 0) :
    (∃ Φ : Circle × Circle ≃ₜ Y, ∀ C ∈ circlesOf e, ∃ u, (range fun z => Φ (u, z)) = C) ∨
      ∃ q : Circle × ℝ → Y, MappingTorusB.IsPresentation (Homeomorph.inv Circle) q := by
  have hi0 : Injective fun z => e (z, 0) := fun x y h =>
    congrArg Prod.fst (hi zero_ne_one zero_ne_one h)
  obtain ⟨h, hh⟩ := exists_reparam (f := fun z => e (z, 1)) (g := fun z => e (z, 0))
    (by fun_prop) (by fun_prop) hi1 hi0 hend
  obtain ⟨ε, hε, G, hG, hGb, hG0, hG1⟩ := Circle.exists_isotopy_zpow h
  -- the circles turned so that the monodromy is `z ↦ z ^ ε`
  let H : I → Circle → Circle := fun t z => h.symm (G t z)
  have hHb : ∀ t, Bijective (H t) := fun t => h.symm.bijective.comp (hGb t)
  have hHc : Continuous fun p : Circle × I => H p.2 p.1 :=
    h.symm.continuous.comp (hG.comp (continuous_snd.prodMk continuous_fst))
  let e' : Circle × I → Y := fun p => e (H p.2 p.1, p.2)
  have hc : Continuous e' := e.continuous.comp (hHc.prodMk continuous_snd)
  have hs' : Surjective e' := fun y => by
    obtain ⟨⟨z, t⟩, rfl⟩ := hs y
    obtain ⟨w, hw⟩ := (hHb t).2 z
    exact ⟨(w, t), by simp [e', hw]⟩
  have htop : ∀ z, e' (z, 1) = e' (z ^ ε, 0) := fun z => by
    simp only [e', H, hG1, hG0, h.symm_apply_apply]
    rw [← hh]
    simp
  have hlev : ∀ t, circleAt e' t = circleAt e t := fun t =>
    (hHb t).2.range_comp fun z => e (z, t)
  have hinj : InjOn e' {p | p.2 ≠ 1} := by
    rintro ⟨z, t⟩ ht ⟨w, s⟩ hs h'
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (hi (x₁ := (H t z, t)) (x₂ := (H s w, s)) ht hs h')
    exact Prod.ext ((hHb t).1 h1) rfl
  have hpow : ∀ z : Circle, (z ^ ε) ^ ε = z := fun z => by
    rw [← zpow_mul]
    rcases hε with rfl | rfl <;> norm_num
  have hkey : ∀ z w t s, e' (z, t) = e' (w, s) ↔ (z = w ∧ t = s) ∨
      (t = 1 ∧ s = 0 ∧ w = z ^ ε) ∨ (t = 0 ∧ s = 1 ∧ z = w ^ ε) := by
    intro z w t s
    refine ⟨fun h' => ?_, ?_⟩
    · rcases eq_or_ne t 1 with rfl | ht <;> rcases eq_or_ne s 1 with rfl | hs
      · rw [htop, htop] at h'
        have h2 := congrArg Prod.fst (hinj zero_ne_one zero_ne_one h')
        exact .inl ⟨by rw [← hpow z, ← hpow w]; exact congrArg (· ^ ε) h2, rfl⟩
      · rw [htop] at h'
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj zero_ne_one hs h')
        exact .inr (.inl ⟨rfl, h2.symm, h1.symm⟩)
      · rw [htop] at h'
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj ht zero_ne_one h')
        exact .inr (.inr ⟨h2, rfl, h1⟩)
      · exact .inl (Prod.mk.inj (hinj ht hs h'))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      exacts [rfl, htop z, (htop w).symm]
  rcases hε with rfl | rfl
  · left
    let g : Circle × I → Circle × Circle := fun p => (Circle.exp (2 * π * p.2), p.1)
    have hgs : Surjective g := fun ⟨u, z⟩ => by
      obtain ⟨t, ht⟩ := Canon.surjective_exp_two_pi u
      exact ⟨(z, t), Prod.ext ht rfl⟩
    obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_fibres_eq (f := g) (g := e') (by fun_prop) hc hgs hs'
      fun ⟨z, t⟩ ⟨w, s⟩ => by
        rw [hkey, Prod.ext_iff]
        simp only [g, zpow_one]
        constructor
        · rintro ⟨h1, rfl⟩
          obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h1
          have hj' : (t : ℝ) = s + j := by nlinarith [Real.pi_pos]
          have hlo : -1 ≤ j := by exact_mod_cast (by linarith [t.2.1, s.2.2] : (-1 : ℝ) ≤ j)
          have hup : j ≤ 1 := by exact_mod_cast (by linarith [t.2.2, s.2.1] : (j : ℝ) ≤ 1)
          obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by omega
          · refine .inr (.inr ⟨Subtype.ext ?_, Subtype.ext ?_, rfl⟩) <;> push_cast at hj' ⊢ <;>
              linarith [t.2.1, s.2.2]
          · exact .inl ⟨rfl, Subtype.ext (by simpa using hj')⟩
          · refine .inr (.inl ⟨Subtype.ext ?_, Subtype.ext ?_, rfl⟩) <;> push_cast at hj' ⊢ <;>
              linarith [t.2.2, s.2.1]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp [Circle.exp_two_pi]
    refine ⟨Φ, ?_⟩
    rintro _ ⟨t, rfl⟩
    refine ⟨Circle.exp (2 * π * t), ?_⟩
    rw [← hlev]
    exact congrArg range (funext fun z => hΦ (z, t))
  · right
    let s : Setoid (Circle × ℝ) := ⟨MappingTorusB.SameOrbit (Homeomorph.inv Circle),
      fun a => MappingTorusB.SameOrbit.refl _ a, fun h => h.symm, fun h h' => h.trans h'⟩
    have hq₀ : MappingTorusB.IsPresentation (Homeomorph.inv Circle) (Quotient.mk s) :=
      ⟨isQuotientMap_quotient_mk', fun _ _ => Quotient.eq⟩
    have : T2Space (Quotient s) := hq₀.t2Space
    have hres := hq₀.isQuotientMap_restrict_Icc
    obtain ⟨φ, -⟩ := exists_homeomorph_of_fibres_eq (f := fun p : Circle × I =>
      Quotient.mk s (p.1, (p.2 : ℝ))) (g := e') hres.continuous hc hres.surjective hs'
      fun ⟨z, t⟩ ⟨w, r⟩ => by
        rw [hkey, hq₀.apply_eq_iff_of_mem_Icc t.2 r.2]
        simp only [zpow_neg_one, Homeomorph.coe_inv, ← Subtype.coe_inj,
          Icc.coe_zero, Icc.coe_one]
        refine or_congr Iff.rfl ?_
        rw [or_comm]
        exact or_congr (by constructor <;> rintro ⟨a, b, rfl⟩ <;> exact ⟨a, b, (inv_inv _).symm⟩)
          (by constructor <;> rintro ⟨a, b, rfl⟩ <;> exact ⟨a, b, (inv_inv _).symm⟩)
    exact ⟨φ ∘ Quotient.mk s, φ.isQuotientMap.comp hq₀.isQuotientMap, fun a b =>
      φ.injective.eq_iff.trans hq₀.apply_eq_iff⟩

end NormalSurfaces.AnnulusCut
