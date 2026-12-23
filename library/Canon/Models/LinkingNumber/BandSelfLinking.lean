/-
The self-linking number of a band depends only on the band as a set, up to isotopy of space.
-/
import Canon.Lemmas.Topology.AnnulusEdges
import Canon.Models.LinkingNumber.BandLevels
import Canon.Models.LinkingNumber.Disk
import Canon.Models.LinkingNumber.Framing

/-!
# The self-linking number of a band given as a set

A knotted band is parametrised by `S¹ × [0, 1]`, and its self-linking number counts the linking of
its core with one of its edges.  The number does not depend on the parametrisation: two bands
with the same image have the same self-linking number, and so have two bands one of which is
carried onto the other by an isotopy of space.

## Main results

* `Linking.lk_reverse_right`, `Linking.lk_reverse`: the linking number changes its sign when one
  of two disjoint closed curves is reversed, and is unchanged when both are.
* `KnottedBand.lkCount_eq_of_isotopy`: the linking of core and edge is carried along by an isotopy.
* `KnottedBand.isSelfLinkingNumber_eq_of_isotopy`: so is the self-linking number.
-/

open Set Function Real
open scoped unitInterval

noncomputable section

namespace Linking

/-- The linking number changes its sign when the second curve is reversed. -/
theorem lk_reverse_right (α β : C(I, E)) (hα : α 0 = α 1)
    (hne : ∀ u v, α u ≠ β v) :
    lk α (β.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) = -lk α β := by
  let G : C(I × I, E) := β.comp ⟨fun p => p.1 * unitInterval.symm p.2, by fun_prop⟩
  have key := Framing.lk_square α hα G fun u p => hne _ _
  have e1 : G.comp ⟨fun v => (1, v), by fun_prop⟩ =
      β.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ := by
    ext v : 1
    simp [G]
  have e2 : G.comp ⟨fun v => (0, v), by fun_prop⟩ = ContinuousMap.const I (β 0) := by
    ext v : 1
    simp [G]
  have e3 : G.comp ⟨fun x => (x, 1), by fun_prop⟩ = ContinuousMap.const I (β 0) := by
    ext v : 1
    simp [G]
  have e4 : G.comp ⟨fun x => (x, 0), by fun_prop⟩ = β := by
    ext v : 1
    simp [G]
  rw [e1, e2, e3, e4, Framing.lk_const α _ fun u => hne u 0] at key
  omega

/-- The linking number is unchanged when both curves are reversed. -/
theorem lk_reverse (α β : C(I, E)) (hα : α 0 = α 1) (hβ : β 0 = β 1)
    (hne : ∀ u v, α u ≠ β v) :
    lk (α.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      (β.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) = lk α β := by
  have hα' : α.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ 0 =
      α.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ 1 := by
    simp [hα]
  rw [lk_reverse_right _ _ hα' fun u v => hne _ _,
    ← lk_comm _ _ hα' hβ fun u v => hne _ _,
    lk_reverse_right _ _ hβ fun u v => (hne _ _).symm, neg_neg,
    lk_comm _ _ hα hβ hne]

end Linking

namespace KnottedBand

/-- A band as an embedded annulus `S¹ × [-1, 1]`. -/
def annulus (b : KnottedBand) : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun a => b.toFun (a.1, (1 + (a.2 : ℝ)) / 2), by
    have h : Continuous b.toFun := by
      have hq : Topology.IsQuotientMap (Prod.map Circle.exp id : ℝ × ℝ → Circle × ℝ) :=
        (Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
          (by fun_prop) (Circle.exp_surjective.prodMap surjective_id)
      exact hq.continuous_iff.2 b.contDiff'.continuous
    exact h.comp (by fun_prop)⟩

theorem annulus_injective (b : KnottedBand) : Injective b.annulus := by
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  have e := b.injOn' (x₁ := (z, (1 + (s : ℝ)) / 2)) (x₂ := (w, (1 + (t : ℝ)) / 2))
    ⟨mem_univ _, by constructor <;> linarith [s.2.1, s.2.2]⟩
    ⟨mem_univ _, by constructor <;> linarith [t.2.1, t.2.2]⟩ h
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  exact Prod.ext rfl (Subtype.ext (by linarith))

theorem range_annulus (b : KnottedBand) : range b.annulus = b.toFun '' (univ ×ˢ Icc 0 1) := by
  ext x
  constructor
  · rintro ⟨⟨z, s⟩, rfl⟩
    exact ⟨(z, (1 + (s : ℝ)) / 2), ⟨mem_univ _, by constructor <;> linarith [s.2.1, s.2.2]⟩, rfl⟩
  · rintro ⟨⟨z, u⟩, ⟨-, hu⟩, rfl⟩
    refine ⟨(z, ⟨2 * u - 1, by constructor <;> linarith [hu.1, hu.2]⟩), ?_⟩
    show b.toFun (z, (1 + (2 * u - 1)) / 2) = b.toFun (z, u)
    congr 2
    ring

/-- The closed curve on a band at constant height and constant speed, run through in the direction
`d = ±1`. -/
def levelLoop (b : KnottedBand) (d : ℤ) (t : ℝ) : C(I, Linking.E) :=
  Linking.coords.comp (b.annulus.comp
    ⟨fun u => AnnulusCore.point (d * (u : ℝ), t), AnnulusCore.continuous_point.comp (by fun_prop)⟩)

theorem levelLoop_one_zero (b : KnottedBand) : b.levelLoop 1 0 = b.core.loop := by
  ext u : 1
  show Linking.coords (b.toFun _) = Linking.coords (b.toFun _)
  simp [AnnulusCore.point, AnnulusCore.clamp_of_mem (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)]

theorem levelLoop_one_one (b : KnottedBand) : b.levelLoop 1 1 = b.pushoff.loop := by
  ext u : 1
  show Linking.coords (b.toFun _) = Linking.coords (b.toFun _)
  simp [AnnulusCore.point, AnnulusCore.clamp_of_mem (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)]

theorem levelLoop_one_neg_one (b : KnottedBand) :
    b.levelLoop 1 (-1) = (b.level 0 ⟨le_rfl, zero_le_one⟩).loop := by
  ext u : 1
  show Linking.coords (b.toFun _) = Linking.coords (b.toFun _)
  simp [AnnulusCore.point, AnnulusCore.clamp_of_mem (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)]

/-- A point of the annulus does not change when its angle changes by full turns. -/
theorem point_add_int (s t : ℝ) (k : ℤ) :
    AnnulusCore.point (s + k, t) = AnnulusCore.point (s, t) := by
  have e : 2 * π * (s + k) = 2 * π * s + k * (2 * π) := by ring
  have h : Circle.exp (2 * π * (s + k)) = Circle.exp (2 * π * s) := Circle.exp_eq_exp.2 ⟨k, e⟩
  simp only [AnnulusCore.point, h]

theorem levelLoop_neg_one (b : KnottedBand) (t : ℝ) : b.levelLoop (-1) t =
    (b.levelLoop 1 t).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ := by
  ext u : 1
  show Linking.coords (b.annulus (AnnulusCore.point (((-1 : ℤ) : ℝ) * u, t))) =
    Linking.coords (b.annulus (AnnulusCore.point (((1 : ℤ) : ℝ) * (unitInterval.symm u : I), t)))
  have e : ((-1 : ℤ) : ℝ) * (u : ℝ) + ((1 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) * (1 - (u : ℝ)) := by
    push_cast
    ring
  rw [← point_add_int (((-1 : ℤ) : ℝ) * u) t 1, unitInterval.coe_symm_eq, e]

theorem levelLoop_closed (b : KnottedBand) (d : ℤ) (t : ℝ) :
    b.levelLoop d t 0 = b.levelLoop d t 1 := by
  show Linking.coords (b.annulus (AnnulusCore.point (d * ((0 : I) : ℝ), t))) =
    Linking.coords (b.annulus (AnnulusCore.point (d * ((1 : I) : ℝ), t)))
  rw [← point_add_int (d * ((0 : I) : ℝ)) t d]
  simp

theorem levelLoop_ne (b : KnottedBand) {d d' : ℤ} {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) (hst : s ≠ t) (u v : I) : b.levelLoop d s u ≠ b.levelLoop d' t v :=
  fun h => hst (AnnulusCore.point_eq_point hs ht
    (b.annulus_injective (Linking.coords_injective h))).1

/-- **The linking of core and edge of a band depends only on the band as a set, up to isotopy.**
If an isotopy `F` of space carries one band onto another, then the core of the first band links
its edge as often as the core of the second band links its edge. -/
theorem lkCount_eq_of_isotopy {b b' : KnottedBand}
    (F : C(I × EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ t, Injective fun x => F (t, x)) (h0 : ∀ x, F (0, x) = x)
    (h1 : (fun x => F (1, x)) '' (b.toFun '' (univ ×ˢ Icc 0 1)) = b'.toFun '' (univ ×ˢ Icc 0 1)) :
    b.core.lkCount b.pushoff = b'.core.lkCount b'.pushoff := by
  let γ : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun a => F (1, b.annulus a), by fun_prop⟩
  have hγ : Injective γ := (hF 1).comp b.annulus_injective
  have hr : range γ = range b'.annulus := by
    rw [range_annulus, ← h1, ← range_annulus, ← range_comp]
    rfl
  obtain ⟨k, hk⟩ := AnnulusCore.exists_transition γ b'.annulus b'.annulus_injective hr.le
  obtain ⟨h, hh⟩ := AnnulusCore.exists_transition b'.annulus γ hγ hr.ge
  have hhk : ∀ a, h (k a) = a := fun a => hγ (by rw [hh, hk])
  have hkh : ∀ a, k (h a) = a := fun a => b'.annulus_injective (by rw [hk, hh])
  obtain ⟨S, d, hSc, hS, hd⟩ := AnnulusCore.exists_strip_lift k
  obtain ⟨S', d', hS'c, hS', hd'⟩ := AnnulusCore.exists_strip_lift h
  obtain ⟨-, hdd⟩ := AnnulusCore.exists_int_lift_comp hhk hSc hS'c hS hS' hd hd'
  have hd1 : d = 1 ∨ d = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdd with hx | hx
    · exact Or.inl hx.2
    · exact Or.inr hx.2
  have hd0 : d ≠ 0 := by rcases hd1 with hx | hx <;> rw [hx] <;> norm_num
  obtain ⟨τ, -, θ, -, hτ, -, -, -, -, -, hθ, -⟩ := AnnulusCore.exists_boundary_lifts hhk hkh
  have hτm : τ ∈ Icc (-1 : ℝ) 1 := by
    rcases hτ with rfl | rfl <;> constructor <;> norm_num
  have hheight : ∀ s, AnnulusCore.height k (s, 1) = τ := fun s => by
    rw [AnnulusCore.height, hθ]
    simp only [AnnulusCore.point, AnnulusCore.clamp_of_mem hτm]
  have hcore : ∀ s, |AnnulusCore.height k (s, 0)| < 1 := fun s =>
    AnnulusCore.abs_height_lt_one hhk hSc hS hd hd0 (by simp)
  have hper : ∀ t, AnnulusCore.height k (1, t) = AnnulusCore.height k (0, t) := fun t => by
    simp only [AnnulusCore.height]
    rw [← AnnulusCore.point_add_one 0 t, zero_add]
  have hpt := AnnulusCore.continuous_point
  have hm0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hclosed : ∀ t : ℝ, AnnulusCore.point (((1 : I) : ℝ), t) =
      AnnulusCore.point (((0 : I) : ℝ), t) := fun t => by
    simpa using point_add_int 0 t 1
  -- the isotopy of space
  have key := Linking.lk_homotopy
    (Linking.coords.comp ⟨fun p => F (p.1, b.annulus (AnnulusCore.point (p.2, 0))), by fun_prop⟩)
    (Linking.coords.comp ⟨fun p => F (p.1, b.annulus (AnnulusCore.point (p.2, 1))), by fun_prop⟩)
    (fun t u v e => zero_ne_one (AnnulusCore.point_eq_point hm0 hm1
      (b.annulus_injective (hF t (Linking.coords_injective e)))).1)
    (fun t => congrArg (fun a => Linking.coords (F (t, b.annulus a))) (hclosed 0).symm)
    (fun t => congrArg (fun a => Linking.coords (F (t, b.annulus a))) (hclosed 1).symm)
  -- the motion inside the second band
  have key' := Linking.lk_homotopy
    (Linking.coords.comp ⟨fun p : I × I => b'.annulus (AnnulusCore.point
      ((1 - (p.1 : ℝ)) * S (p.2, 0) + p.1 * (d * (p.2 : ℝ)),
        (1 - (p.1 : ℝ)) * AnnulusCore.height k (p.2, 0))), by
      have := AnnulusCore.continuous_height k
      fun_prop⟩)
    (Linking.coords.comp ⟨fun p : I × I => b'.annulus (AnnulusCore.point
      ((1 - (p.1 : ℝ)) * S (p.2, 1) + p.1 * (d * (p.2 : ℝ)), τ)), by fun_prop⟩)
    (fun t u v e => ?_) (fun t => ?_) (fun t => ?_)
  · have e0 : ∀ u : I, b'.annulus (AnnulusCore.point (S (u, 0), AnnulusCore.height k (u, 0))) =
        F (1, b.annulus (AnnulusCore.point (u, 0))) := fun u => by
      rw [AnnulusCore.point_lift hS, hk]
      rfl
    have e1 : ∀ u : I, b'.annulus (AnnulusCore.point (S (u, 1), τ)) =
        F (1, b.annulus (AnnulusCore.point (u, 1))) := fun u => by
      rw [← hheight u, AnnulusCore.point_lift hS, hk]
      rfl
    have hl : ∀ K : ParametrizedKnot, K.loop 0 = K.loop 1 := Linking.Disk.loop_closed
    have hlv : Linking.lk (b'.levelLoop d 0) (b'.levelLoop d τ) =
        Linking.lk (b'.levelLoop 1 0) (b'.levelLoop 1 τ) := by
      rcases hd1 with rfl | rfl
      · rfl
      · rw [levelLoop_neg_one, levelLoop_neg_one]
        exact Linking.lk_reverse _ _ (b'.levelLoop_closed 1 0) (b'.levelLoop_closed 1 τ)
          (b'.levelLoop_ne hm0 hτm (by rcases hτ with rfl | rfl <;> norm_num))
    have hτ' : Linking.lk (b'.levelLoop 1 0) (b'.levelLoop 1 τ) = b'.core.lkCount b'.pushoff := by
      rcases hτ with rfl | rfl
      · rw [levelLoop_one_zero, levelLoop_one_one]
        rfl
      · rw [levelLoop_one_zero, levelLoop_one_neg_one]
        exact b'.lkCount_core_level_zero
    rw [← hτ', ← hlv]
    calc b.core.lkCount b.pushoff
        = Linking.lk (b.levelLoop 1 0) (b.levelLoop 1 1) := by
          rw [levelLoop_one_zero, levelLoop_one_one]; rfl
      _ = _ := by
          refine Eq.trans ?_ key
          congr 1 <;> ext u : 1 <;> simp [levelLoop, h0]
      _ = _ := by
          refine Eq.trans ?_ key'
          congr 1 <;> ext u : 1 <;> simp [e0, e1]
      _ = _ := by
          congr 1 <;> ext u : 1 <;> simp [levelLoop]
  · have h2 := (AnnulusCore.point_eq_point ?_ hτm
      (b'.annulus_injective (Linking.coords_injective e))).1
    · have h3 := hcore u
      have h4 : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
      rw [← h2, abs_mul, abs_of_nonneg (by linarith [t.2.2])] at h4
      nlinarith [abs_nonneg (AnnulusCore.height k (u, 0)), t.2.1, t.2.2]
    · have h3 := abs_lt.1 (hcore u)
      constructor <;> nlinarith [t.2.1, t.2.2]
  · refine congrArg (fun a => Linking.coords (b'.annulus a)) ?_
    have e := hd 0 0
    rw [zero_add] at e
    simp only [Icc.coe_zero, Icc.coe_one]
    rw [hper, e, ← point_add_int _ _ d]
    congr 2
    ring
  · refine congrArg (fun a => Linking.coords (b'.annulus a)) ?_
    have e := hd 0 1
    rw [zero_add] at e
    simp only [Icc.coe_zero, Icc.coe_one]
    rw [e, ← point_add_int _ _ d]
    congr 2
    ring

/-- **The self-linking number of a band depends only on the band as a set, up to isotopy.** -/
theorem isSelfLinkingNumber_eq_of_isotopy {b b' : KnottedBand}
    (F : C(I × EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ t, Injective fun x => F (t, x)) (h0 : ∀ x, F (0, x) = x)
    (h1 : (fun x => F (1, x)) '' (b.toFun '' (univ ×ˢ Icc 0 1)) = b'.toFun '' (univ ×ˢ Icc 0 1))
    {n m : ℤ} (hn : b.IsSelfLinkingNumber n) (hm : b'.IsSelfLinkingNumber m) : n = m := by
  obtain ⟨h, D, hT, rfl⟩ := hn
  obtain ⟨h', D', hT', rfl⟩ := hm
  exact (Linking.Disk.lkCount_eq_sum _ _ h D.toFun D.contDiff' D.boundary' hT).symm.trans
    ((lkCount_eq_of_isotopy F hF h0 h1).trans
      (Linking.Disk.lkCount_eq_sum _ _ h' D'.toFun D'.contDiff' D'.boundary' hT'))

/-- Two bands with the same image have the same self-linking number. -/
theorem isSelfLinkingNumber_eq_of_image_eq {b b' : KnottedBand}
    (h : b.toFun '' (univ ×ˢ Icc 0 1) = b'.toFun '' (univ ×ˢ Icc 0 1)) {n m : ℤ}
    (hn : b.IsSelfLinkingNumber n) (hm : b'.IsSelfLinkingNumber m) : n = m :=
  isSelfLinkingNumber_eq_of_isotopy ⟨Prod.snd, continuous_snd⟩ (fun _ _ _ e => e) (fun _ => rfl)
    (by simpa using h) hn hm

end KnottedBand
