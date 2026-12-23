/-
Deformations from necks.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Collars
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc

/-!
# Deformations from necks

A stable curve nearly within a stable curve `C` deforms onto it: a neck is two collars that meet
in the middle circle or in the node, and a marked disc is the cone on its rim.

## Main results

* `StableMappingClass.Moduli.isDeformationWithin_of_necks`: from an embedded core and necks.
* `StableMappingClass.Moduli.IsNearlyWithin.isDeformationWithin`: for curves nearly within `C`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- A map into the image of a continuous injection of a compact space lifts continuously. -/
theorem exists_continuous_lift {S T Y : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace T] [TopologicalSpace Y] [T2Space Y] {a : S → Y} (ha : Continuous a)
    (hinj : Injective a) {u : T → Y} (hu : Continuous u) (hur : ∀ t, u t ∈ range a) :
    ∃ φ : T → S, Continuous φ ∧ ∀ t, a (φ t) = u t := by
  choose φ hφ using hur
  refine ⟨φ, (ha.isClosedEmbedding hinj).isInducing.continuous_iff.2 ?_, hφ⟩
  exact hu.congr fun t => (hφ t).symm

/-- The inclusion of the circle into the closed disc. -/
def circleToDisc (ζ : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨ζ, by simp [Circle.norm_coe]⟩

/-- The inclusion of the circle is continuous. -/
theorem continuous_circleToDisc : Continuous circleToDisc :=
  continuous_subtype_val.subtype_mk _

/-- The point at parameter `s` of the radius to a point of the circle. -/
def discPolar (p : Circle × ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨((projIcc 0 1 zero_le_one p.2 : ℝ) : ℂ) * p.1, by
    have h := (projIcc (0 : ℝ) 1 zero_le_one p.2).2
    simpa [abs_of_nonneg h.1, Circle.norm_coe] using h.2⟩

/-- Polar coordinates are continuous. -/
theorem continuous_discPolar : Continuous discPolar :=
  ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
    (continuous_projIcc.comp continuous_snd))).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _

/-- Polar coordinates on the unit interval. -/
theorem coe_discPolar {ζ : Circle} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (discPolar (ζ, s) : ℂ) = (s : ℂ) * ζ := by
  simp [discPolar, projIcc_of_mem _ hs]

/-- At parameter `1` polar coordinates give the circle. -/
theorem discPolar_one (ζ : Circle) : discPolar (ζ, 1) = circleToDisc ζ :=
  Subtype.ext (by simp [coe_discPolar, circleToDisc])

/-- Away from the centre polar coordinates are injective. -/
theorem discPolar_inj {ζ ξ : Circle} {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : discPolar (ζ, s) = discPolar (ξ, t)) : ζ = ξ ∧ s = t := by
  have h' := congrArg Subtype.val h
  rw [coe_discPolar (Ioc_subset_Icc_self hs), coe_discPolar ht] at h'
  have hst : s = t := by
    simpa [abs_of_pos hs.1, abs_of_nonneg ht.1, Circle.norm_coe] using congrArg norm h'
  subst hst
  exact ⟨Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.1.ne') h'), rfl⟩

/-- Every point of the disc has polar coordinates. -/
theorem exists_discPolar (v : closedBall (0 : ℂ) 1) :
    ∃ ζ s, s ∈ Icc (0 : ℝ) 1 ∧ discPolar (ζ, s) = v := by
  have hv : ‖(v : ℂ)‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, mem_closedBall_zero_iff.1 v.2⟩
  rcases eq_or_ne (v : ℂ) 0 with h | h
  · exact ⟨1, 0, by simp, Subtype.ext (by simp [coe_discPolar, h])⟩
  · refine ⟨circleDirection ⟨v, h⟩, ‖(v : ℂ)‖, hv, Subtype.ext ?_⟩
    rw [coe_discPolar hv]
    exact mul_div_cancel₀ _ (by simpa using h)

/-- A marked disc is the cone on any parametrisation of its rim. -/
theorem exists_cone {D : StableNodalCurve g n} {A N : Set D.carrier} {q : D.carrier}
    (hN : IsMarkedDisc D A q N) {u : Circle → D.carrier} (hu : Continuous u) (hui : Injective u)
    (hur : range u = A) :
    ∃ E : Circle × ℝ → D.carrier, Continuous E ∧ (∀ ζ, E (ζ, 1) = u ζ) ∧ (∀ ζ, E (ζ, 0) = q) ∧
      (∀ p, E p ∈ N) ∧ (∀ y ∈ N, ∃ ζ s, s ∈ Icc (0 : ℝ) 1 ∧ E (ζ, s) = y) ∧
      (∀ ζ ξ s t, s ∈ Ioc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → E (ζ, s) = E (ξ, t) → ζ = ξ ∧ s = t) ∧
      ∀ ζ s, s ∈ Ioc (0 : ℝ) 1 → E (ζ, s) ∉ D.branchSet ∪ range D.mark := by
  obtain ⟨a, ha, rfl, hA, rfl, hsp⟩ := hN
  have hA' : A = range (a ∘ circleToDisc) := by
    rw [← hA]
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, by simpa [Submonoid.unitSphere] using hv⟩, rfl⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨_, Circle.norm_coe ζ, rfl⟩
  have hi : Injective (a ∘ circleToDisc) :=
    ha.comp fun ζ ξ h => Subtype.ext (congrArg (fun v : closedBall (0 : ℂ) 1 => (v : ℂ)) h)
  obtain ⟨φ, hφc, hφ⟩ := exists_continuous_lift (S := Circle)
    (a := a ∘ circleToDisc) (a.continuous.comp continuous_circleToDisc) hi hu
    fun ζ => hA' ▸ hur ▸ mem_range_self ζ
  have hφi : Injective φ := fun ζ ξ h => hui (by rw [← hφ, h, hφ])
  have hφs : Surjective φ := fun ξ => by
    obtain ⟨ζ, hζ⟩ : (a ∘ circleToDisc) ξ ∈ range u := by rw [hur, hA']; exact mem_range_self ξ
    exact ⟨ζ, hi (by rw [hφ, hζ])⟩
  have hzero : ∀ ξ, discPolar (ξ, 0) = ⟨0, mem_closedBall_self zero_le_one⟩ := fun ξ =>
    Subtype.ext (by simp [coe_discPolar])
  refine ⟨fun p => a (discPolar (φ p.1, p.2)), a.continuous.comp
      (continuous_discPolar.comp ((hφc.comp continuous_fst).prodMk continuous_snd)),
    fun ζ => ?_, fun ζ => ?_, fun p => mem_range_self _, fun y hy => ?_,
    fun ζ ξ s t hs ht h => ?_, fun ζ s hs h => ?_⟩
  · simp only [discPolar_one]
    exact hφ ζ
  · simp only [hzero]
  · obtain ⟨v, rfl⟩ := hy
    obtain ⟨ξ, s, hs, rfl⟩ := exists_discPolar v
    obtain ⟨ζ, rfl⟩ := hφs ξ
    exact ⟨ζ, s, hs, rfl⟩
  · obtain ⟨h₁, h₂⟩ := discPolar_inj hs ht (ha h)
    exact ⟨hφi h₁, h₂⟩
  · have h' : a (discPolar (φ ζ, s)) = a (discPolar (φ ζ, 0)) := by
      rw [hzero]
      exact hsp.subset ⟨mem_range_self _, h⟩
    exact hs.1.ne' (discPolar_inj hs (by simp) (ha h')).2

/-- A neck is two collars on parametrisations of its rims. -/
theorem exists_collars {D : StableNodalCurve g n} {N : Set D.carrier} {u : Bool → Circle →
    D.carrier}
    (hu : ∀ b, Continuous (u b)) (hui : ∀ b, Injective (u b))
    (hN : IsNeck D (range (u false)) (range (u true)) N) :
    ∃ E : Bool → Circle × ℝ → D.carrier, (∀ b, Continuous (E b)) ∧
      (∀ b ζ, E b (ζ, 1) = u b ζ) ∧ (∀ b p, E b p ∈ N) ∧
      (∀ y ∈ N, ∃ b ζ s, s ∈ Icc (0 : ℝ) 1 ∧ E b (ζ, s) = y) ∧
      (∀ b c ζ ξ s t, s ∈ Ioc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → E b (ζ, s) = E c (ξ, t) →
        b = c ∧ ζ = ξ ∧ s = t) ∧
      (∀ b ζ s, s ∈ Ioc (0 : ℝ) 1 → E b (ζ, s) ∉ D.branchSet) ∧
      ((∃ j, {y | ∃ b ζ, E b (ζ, 0) = y} = {(D.node j).1, (D.node j).2}) ∨
        ∃ c : C(Circle, D.carrier), Injective c ∧ Disjoint (range c) D.branchSet ∧
          {y | ∃ b ζ, E b (ζ, 0) = y} = range c) := by
  rcases hN with ⟨a, ha, hr, hA, hB, hd⟩ | ⟨p, q, P, Q, ⟨j, hj⟩, hPQ, hU, hP, hQ⟩
  · subst hr
    let e : Bool → unitInterval := fun b => if b then 1 else 0
    have hend : ∀ b, range (u b) = range fun ξ => a (ξ, e b) := by
      intro b
      cases b
      · rw [← hA]
        ext y
        exact ⟨fun ⟨⟨ξ, t⟩, (ht : t = 0), h⟩ => ⟨ξ, by subst ht; exact h⟩,
          fun ⟨ξ, h⟩ => ⟨(ξ, 0), rfl, h⟩⟩
      · rw [← hB]
        ext y
        exact ⟨fun ⟨⟨ξ, t⟩, (ht : t = 1), h⟩ => ⟨ξ, by subst ht; exact h⟩,
          fun ⟨ξ, h⟩ => ⟨(ξ, 1), rfl, h⟩⟩
    have hi : ∀ b, Injective fun ξ => a (ξ, e b) := fun b ξ ξ' h => (Prod.mk.inj (ha h)).1
    have hlift : ∀ b, ∃ φ : Circle → Circle, Continuous φ ∧ ∀ ζ, a (φ ζ, e b) = u b ζ := fun b =>
      exists_continuous_lift (S := Circle) (a := fun ξ => a (ξ, e b))
        (a.continuous.comp (continuous_id.prodMk continuous_const)) (hi b) (hu b)
        fun ζ => hend b ▸ mem_range_self ζ
    choose φ hφc hφ using hlift
    have hφi : ∀ b, Injective (φ b) := fun b ζ ξ h => hui b (by rw [← hφ, h, hφ])
    have hφs : ∀ b, Surjective (φ b) := fun b ξ => by
      obtain ⟨ζ, hζ⟩ : a (ξ, e b) ∈ range (u b) := (hend b).symm ▸ ⟨ξ, rfl⟩
      exact ⟨ζ, hi b (by simp only [hφ, hζ])⟩
    let τ : Bool → ℝ → unitInterval := fun b s =>
      projIcc 0 1 zero_le_one (if b then (1 + s) / 2 else (1 - s) / 2)
    have hτ : ∀ b s, s ∈ Icc (0 : ℝ) 1 →
        (τ b s : ℝ) = if b then (1 + s) / 2 else (1 - s) / 2 := by
      intro b s hs
      cases b <;> simp only [τ, Bool.false_eq_true, if_false, if_true] <;>
        rw [projIcc_of_mem _ ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩]
    refine ⟨fun b p => a (φ b p.1, τ b p.2), fun b => a.continuous.comp
        (((hφc b).comp continuous_fst).prodMk (continuous_projIcc.comp
          (by cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop))),
      fun b ζ => ?_, fun b p => mem_range_self _, fun y hy => ?_,
      fun b c ζ ξ s t hs ht h => ?_, fun b ζ s hs h => ?_, Or.inr ?_⟩
    · have : τ b 1 = e b := Subtype.ext (by rw [hτ b 1 (by simp)]; cases b <;> simp [e])
      simp only [this, hφ]
    · obtain ⟨⟨ξ, t⟩, rfl⟩ := hy
      rcases le_total (t : ℝ) (1 / 2) with ht | ht
      · obtain ⟨ζ, rfl⟩ := hφs false ξ
        have hs : 1 - 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.1]⟩
        exact ⟨false, ζ, _, hs, congrArg a (Prod.ext rfl (Subtype.ext
          (by simp [hτ _ _ hs])))⟩
      · obtain ⟨ζ, rfl⟩ := hφs true ξ
        have hs : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
        exact ⟨true, ζ, _, hs, congrArg a (Prod.ext rfl (Subtype.ext
          (by simp [hτ _ _ hs])))⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (ha h)
      have h₂' := congrArg Subtype.val h₂
      rw [hτ b s (Ioc_subset_Icc_self hs), hτ c t ht] at h₂'
      have hbc : b = c := by
        cases b <;> cases c <;>
          simp only [Bool.false_eq_true, if_false, if_true] at h₂' ⊢ <;> linarith [hs.1, ht.1]
      subst hbc
      exact ⟨rfl, hφi b h₁, by cases b <;>
        simp only [Bool.false_eq_true, if_false, if_true] at h₂' <;> linarith⟩
    · exact disjoint_left.1 hd (mem_range_self _) (Or.inl h)
    · have h0 : ∀ b, τ b 0 = τ false 0 := fun b => Subtype.ext (by
        rw [hτ b 0 (by simp), hτ false 0 (by simp)]; cases b <;> simp)
      refine ⟨⟨fun ξ => a (ξ, τ false 0), a.continuous.comp
        (continuous_id.prodMk continuous_const)⟩, fun ξ ξ' h => (Prod.mk.inj (ha h)).1,
        disjoint_left.2 fun y hy hy' => ?_, ?_⟩
      · obtain ⟨ξ, rfl⟩ := hy
        exact disjoint_left.1 hd (mem_range_self _) (Or.inl hy')
      · ext y
        constructor
        · rintro ⟨b, ζ, rfl⟩
          exact ⟨φ b ζ, by simp [h0 b]⟩
        · rintro ⟨ξ, rfl⟩
          obtain ⟨ζ, rfl⟩ := hφs false ξ
          exact ⟨false, ζ, rfl⟩
  · subst hU
    obtain ⟨E₀, hE₀c, hE₀1, hE₀0, hE₀N, hE₀s, hE₀i, hE₀b⟩ := exists_cone hP (hu false) (hui false)
        rfl
    obtain ⟨E₁, hE₁c, hE₁1, hE₁0, hE₁N, hE₁s, hE₁i, hE₁b⟩ := exists_cone hQ (hu true) (hui true) rfl
    refine ⟨fun b : Bool => if b then E₁ else E₀, fun b => by cases b <;> simp [hE₀c, hE₁c],
      fun b ζ => by cases b <;> simp [hE₀1, hE₁1], fun b p' => ?_, fun y hy => ?_,
      fun b c ζ ξ s t hs ht h => ?_, fun b ζ s hs => ?_, Or.inl ⟨j, ?_⟩⟩
    · cases b
      exacts [Or.inl (hE₀N _), Or.inr (hE₁N _)]
    · rcases hy with hy | hy
      · obtain ⟨ζ, s, hs, h⟩ := hE₀s y hy
        exact ⟨false, ζ, s, hs, h⟩
      · obtain ⟨ζ, s, hs, h⟩ := hE₁s y hy
        exact ⟨true, ζ, s, hs, h⟩
    · cases b <;> cases c <;> simp only [Bool.false_eq_true, if_false, if_true] at h
      · exact ⟨rfl, hE₀i ζ ξ s t hs ht h⟩
      · exact (disjoint_left.1 hPQ (hE₀N _) (h ▸ hE₁N _)).elim
      · exact (disjoint_left.1 hPQ (hE₀N (ξ, t)) (h ▸ hE₁N _)).elim
      · exact ⟨rfl, hE₁i ζ ξ s t hs ht h⟩
    · cases b
      exacts [fun h => hE₀b ζ s hs (Or.inl h), fun h => hE₁b ζ s hs (Or.inl h)]
    · have hset : {y | ∃ (b : Bool) (ζ : Circle), (if b then E₁ else E₀) (ζ, 0) = y} = ({p, q} :
        Set D.carrier) := by
        ext y
        simp only [mem_ofPred_eq, Bool.exists_bool, Bool.false_eq_true, if_false, if_true, hE₀0,
          hE₁0, exists_const, mem_insert_iff, mem_singleton_iff, eq_comm (b := y)]
      rw [hset]
      rcases Sym2.eq_iff.1 hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂, pair_comm]

/-- **Deformations from necks.**  The map `h` embeds the core of `C`, discs being removed at the
branches only, and for each node a neck fills the gap between the two rims.  Then `D` deforms
onto `C`, with the dilatation of `h`. -/
theorem isDeformationWithin_of_necks {C D : StableNodalCurve g n}
    {z : Fin C.nodes × Bool → OpenPartialHomeomorph C.carrier ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ p, (toNodalCurve C).branch p ∈ (z p).source ∧ z p ((toNodalCurve C).branch p) = 0)
    (htarget : ∀ p, closedBall 0 r ⊆ (z p).target)
    (hdisj : Pairwise (Disjoint on fun p => (z p).symm '' closedBall 0 r))
    {h : C.carrier → D.carrier} (hh : ContinuousOn h (core z r)) (hinj : InjOn h (core z r))
    (hbranch : Disjoint (h '' core z r) D.branchSet)
    (hmark : ∀ i, C.mark i ∈ core z r ∧ h (C.mark i) = D.mark i)
    {neck : Fin C.nodes → Set D.carrier}
    (hneck : ∀ k, IsNeck D (h '' rim (z (k, false)) r) (h '' rim (z (k, true)) r) (neck k) ∧
      neck k ∩ h '' core z r = h '' rim (z (k, false)) r ∪ h '' rim (z (k, true)) r)
    (hneckd : Pairwise (Disjoint on neck)) (hcover : h '' core z r ∪ (⋃ k, neck k) = univ)
    {U K : Set C.carrier} (hU : IsOpen U) (hKU : K ⊆ U) (hUc : U ⊆ core z r) {ε : ℝ}
    (hhU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U) (hdil : HasDilatationLE h K ε) :
    C.IsDeformationWithin K ε D := by
  let rp : Fin C.nodes × Bool → Circle → C.carrier := fun p ζ => (z p).symm ((r : ℂ) * ζ)
  have hnorm : ∀ ζ : Circle, ‖(r : ℂ) * ζ‖ = r := fun ζ => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.le]
  have hmem : ∀ p (ζ : Circle), (r : ℂ) * ζ ∈ (z p).target := fun p ζ =>
    htarget p (by rw [mem_closedBall_zero_iff, hnorm])
  have hcore : ∀ p ζ, rp p ζ ∈ core z r := by
    rintro p ζ q ⟨v, hv, e⟩
    have hvt : v ∈ (z q).target := htarget q (ball_subset_closedBall hv)
    by_cases hqp : q = p
    · subst hqp
      rw [mem_ball_zero_iff, (z q).symm.injOn hvt (hmem q ζ) e, hnorm] at hv
      exact lt_irrefl r hv
    · exact disjoint_left.1 (hdisj hqp) ⟨v, ball_subset_closedBall hv, rfl⟩
        (e ▸ ⟨_, by rw [mem_closedBall_zero_iff, hnorm], rfl⟩)
  have hrange : ∀ p, range (fun ζ => h (rp p ζ)) = h '' rim (z p) r := by
    intro p
    rw [rim, ← image_comp]
    ext y
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨_, by rw [mem_sphere_zero_iff_norm, hnorm], rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨circleDirection ⟨v, fun e => hr.ne' (by rw [← hv, e, norm_zero])⟩, ?_⟩
      change h ((z p).symm _) = h ((z p).symm v)
      congr 2
      change (r : ℂ) * (v / ‖v‖) = v
      rw [hv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hex : ∀ k, _ := fun k => exists_collars (u := fun b ζ => h (rp (k, b) ζ))
    (fun b => hh.comp_continuous ((z (k, b)).continuousOn_symm.comp_continuous
      (continuous_const.mul continuous_subtype_val) (hmem (k, b))) (hcore (k, b)))
    (fun b ζ ξ e => Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
      ((z (k, b)).symm.injOn (hmem _ ζ) (hmem _ ξ) (hinj (hcore _ ζ) (hcore _ ξ) e))))
    (by rw [hrange, hrange]; exact (hneck k).1)
  choose E hEc hE1 hEN hEs hEi hEb hE0 using hex
  have hsame : ∀ {p q : Fin C.nodes × Bool} {v w}, E p.1 p.2 v = E q.1 q.2 w → p.1 = q.1 :=
    fun {p q v w} e => by
      by_contra hne
      exact disjoint_left.1 (hneckd hne) (hEN p.1 p.2 v) (e ▸ hEN q.1 q.2 w)
  refine isDeformationWithin_of_collars hr hz htarget hdisj hh hinj hbranch hmark
    (E := fun p => E p.1 p.2) (fun p => (hEc p.1 p.2).continuousOn) (fun p => hE1 p.1 p.2)
    (fun p q ζ ξ s t hs ht e => ?_) (fun p q ζ ξ e => hsame e) (fun p => hEb p.1 p.2)
    (fun p ζ s hs hy => ?_) (fun y => ?_) (fun k => hE0 k) hU hKU hUc hhU hdil
  · obtain ⟨k, b⟩ := p
    obtain ⟨l, c⟩ := q
    obtain rfl : k = l := hsame e
    obtain ⟨rfl, h₁, h₂⟩ := hEi k b c ζ ξ s t hs ht e
    exact ⟨rfl, h₁, h₂⟩
  · have h' : E p.1 p.2 (ζ, s) ∈ neck p.1 ∩ h '' core z r := ⟨hEN _ _ _, hy⟩
    rw [(hneck p.1).2, ← hrange, ← hrange] at h'
    rcases h' with ⟨ξ, e⟩ | ⟨ξ, e⟩ <;>
      exact ((hEi p.1 _ p.2 ξ ζ 1 s (by simp) hs ((hE1 p.1 _ ξ).trans e)).2.2).symm
  · rcases (hcover.symm ▸ mem_univ y : y ∈ h '' core z r ∪ ⋃ k, neck k) with hy | hy
    · exact Or.inl hy
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      obtain ⟨b, ζ, s, hs, e⟩ := hEs k y hk
      exact Or.inr ⟨(k, b), ζ, s, hs, e⟩

/-- **A curve nearly within a stable curve deforms onto it**, with the same bound on a set that
avoids the closed discs of the coordinates. -/
theorem IsNearlyWithin.isDeformationWithin {C D : StableNodalCurve g n}
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ p, (toNodalCurve C).branch p ∈ (z (.inl p)).source ∧
      z (.inl p) ((toNodalCurve C).branch p) = 0)
    (hzm : ∀ i, C.mark i ∈ (z (.inr i)).source ∧ z (.inr i) (C.mark i) = 0)
    (htarget : ∀ s, closedBall 0 r ⊆ (z s).target)
    (hdisj : Pairwise (Disjoint on fun s => (z s).symm '' closedBall 0 r)) {ε : ℝ}
    (hD : IsNearlyWithin z r ε D) {K : Set C.carrier}
    (hK : ∀ s, Disjoint K ((z s).symm '' closedBall 0 r)) : C.IsDeformationWithin K ε D := by
  classical
  have := C.compactSpace
  obtain ⟨h, U, neck, cap, hU, hKU, hhU, hinjU, hdil, hsp, hneck, hcap, hd, hcov⟩ := hD
  let zb : Fin C.nodes × Bool → OpenPartialHomeomorph C.carrier ℂ := fun p => z (.inl p)
  let rp : Fin n → Circle → C.carrier := fun i ζ => (z (.inr i)).symm ((r : ℂ) * ζ)
  have hnorm : ∀ ζ : Circle, ‖(r : ℂ) * ζ‖ = r := fun ζ => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.le]
  have hmem : ∀ i (ζ : Circle), (r : ℂ) * ζ ∈ (z (.inr i)).target := fun i ζ =>
    htarget _ (by rw [mem_closedBall_zero_iff, hnorm])
  have huniq : ∀ s t (w v : ℂ), ‖w‖ ≤ r → ‖v‖ ≤ r → (z s).symm w = (z t).symm v →
      s = t ∧ w = v := by
    intro s t w v hw hv e
    have hst : s = t := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) ⟨w, by simpa using hw, rfl⟩
        (e ▸ ⟨v, by simpa using hv, rfl⟩)
    subst hst
    exact ⟨rfl, (z s).symm.injOn (htarget s (by simpa using hw)) (htarget s (by simpa using hv)) e⟩
  have hrim : ∀ s v, ‖v‖ = r → (z s).symm v ∈ core z r := by
    rintro s v hv t ⟨w, hw, e⟩
    rw [mem_ball_zero_iff] at hw
    obtain ⟨-, rfl⟩ := huniq _ _ _ _ hw.le hv.le e
    exact hw.ne hv
  have hrange : ∀ i, range (fun ζ => h (rp i ζ)) = h '' rim (z (.inr i)) r := by
    intro i
    rw [rim, ← image_comp]
    ext y
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨_, by rw [mem_sphere_zero_iff_norm, hnorm], rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨circleDirection ⟨v, fun e => hr.ne' (by rw [← hv, e, norm_zero])⟩, ?_⟩
      change h ((z (.inr i)).symm _) = h ((z (.inr i)).symm v)
      congr 2
      change (r : ℂ) * (v / ‖v‖) = v
      rw [hv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hex : ∀ i, _ := fun i => exists_cone (hcap i).1 (u := fun ζ => h (rp i ζ))
    (hhU.continuousOn.comp_continuous ((z (.inr i)).continuousOn_symm.comp_continuous
      (continuous_const.mul continuous_subtype_val) (hmem i))
      fun ζ => hKU (hrim _ _ (hnorm ζ)))
    (fun ζ ξ e => Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
      ((z (.inr i)).symm.injOn (hmem _ ζ) (hmem _ ξ)
        (hinjU (hKU (hrim _ _ (hnorm ζ))) (hKU (hrim _ _ (hnorm ξ))) e))))
    (hrange i)
  choose F hFc hF1 hF0 hFN hFs hFi hFb using hex
  -- the extension over the marked discs
  let H : C.carrier → D.carrier := fun x =>
    if hx : ∃ i, x ∈ (z (.inr i)).symm '' ball 0 r then
      if hw : z (.inr hx.choose) x ≠ 0 then
        F hx.choose (circleDirection ⟨_, hw⟩, ‖z (.inr hx.choose) x‖ / r)
      else D.mark hx.choose
    else h x
  have hHcore : ∀ x ∈ core z r, H x = h x := fun x hx => by
    have hx' : ¬∃ i, x ∈ (z (.inr i)).symm '' ball 0 r := fun ⟨i, hi⟩ => hx _ hi
    simp only [H, dif_neg hx']
  have hHdisc : ∀ i (ζ : Circle) s, s ∈ Icc (0 : ℝ) 1 →
      H ((z (.inr i)).symm (((s * r : ℝ) : ℂ) * ζ)) = F i (ζ, s) := by
    intro i ζ s hs
    have ha : ‖((s * r : ℝ) : ℂ) * ζ‖ = s * r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (mul_nonneg hs.1 hr.le)]
    rcases hs.2.lt_or_eq with hs1 | rfl
    · have hball : (z (.inr i)).symm (((s * r : ℝ) : ℂ) * ζ) ∈ (z (.inr i)).symm '' ball 0 r :=
        ⟨_, by rw [mem_ball_zero_iff, ha]; nlinarith, rfl⟩
      have hx : ∃ j, (z (.inr i)).symm (((s * r : ℝ) : ℂ) * ζ) ∈
          (z (.inr j)).symm '' ball 0 r := ⟨i, hball⟩
      have hj : hx.choose = i := by
        obtain ⟨v, hv, e⟩ := hx.choose_spec
        exact Sum.inr_injective
          (huniq _ _ _ _ (mem_ball_zero_iff.1 hv).le (ha.trans_le (by nlinarith)) e).1
      have hv : z (.inr i) ((z (.inr i)).symm (((s * r : ℝ) : ℂ) * ζ)) =
          ((s * r : ℝ) : ℂ) * ζ :=
        (z (.inr i)).right_inv (htarget _ (by rw [mem_closedBall_zero_iff, ha]; nlinarith))
      simp only [H, dif_pos hx]
      rcases hs.1.lt_or_eq with hs0 | rfl
      · have hne : ((s * r : ℝ) : ℂ) * ζ ≠ 0 := fun e => by
          rw [e, norm_zero] at ha; nlinarith
        rw [dif_pos (by rw [hj, hv]; exact hne)]
        have key : ∀ j, j = i → ∀ hw : z (.inr j) ((z (.inr i)).symm (((s * r : ℝ) : ℂ) * ζ)) ≠ 0,
            F j (circleDirection ⟨_, hw⟩,
              ‖z (.inr j) ((z (.inr i)).symm (((s * r : ℝ) : ℂ) * ζ))‖ / r) = F i (ζ, s) := by
          rintro j rfl hw
          simp only [hv, ha, circleDirection_mul (mul_pos hs0 hr), mul_div_cancel_right₀ _ hr.ne']
        exact key _ hj _
      · rw [dif_neg (by rw [hj, hv]; simp), hj, hF0]
    · rw [one_mul, hHcore _ (hrim _ _ (hnorm ζ)), hF1]
  have hz0 : ∀ i, (z (.inr i)).symm 0 = C.mark i := fun i => by
    rw [← (hzm i).2, (z (.inr i)).left_inv (hzm i).1]
  -- a point of the branch core is in the core or in a marked disc
  have hcases : ∀ x ∈ core zb r, x ∈ core z r ∨ ∃ i, ∃ ζ : Circle, ∃ s, s ∈ Ico (0 : ℝ) 1 ∧
      x = (z (.inr i)).symm (((s * r : ℝ) : ℂ) * ζ) := by
    intro x hx
    by_cases hxc : x ∈ core z r
    · exact Or.inl hxc
    simp only [core, mem_ofPred_eq, not_forall, not_not] at hxc
    obtain ⟨(p | i), v, hv, rfl⟩ := hxc
    · exact absurd ⟨v, hv, rfl⟩ (hx p)
    rw [mem_ball_zero_iff] at hv
    rcases eq_or_ne v 0 with rfl | hv0
    · exact Or.inr ⟨i, 1, 0, by simp, by simp⟩
    · refine Or.inr ⟨i, circleDirection ⟨v, hv0⟩, ‖v‖ / r,
        ⟨by positivity, by rwa [div_lt_one hr]⟩, congrArg _ ?_⟩
      change v = (((‖v‖ / r * r : ℝ)) : ℂ) * (v / ‖v‖)
      rw [div_mul_cancel₀ _ hr.ne', mul_div_cancel₀ _ (by simpa using hv0)]
  have hsub : core z r ⊆ core zb r := fun x hx p => hx (.inl p)
  have hdiscsub : ∀ i, (z (.inr i)).symm '' closedBall 0 r ⊆ core zb r := by
    rintro i _ ⟨v, hv, rfl⟩ p ⟨w, hw, e⟩
    exact Sum.inl_ne_inr (huniq _ _ _ _ (mem_ball_zero_iff.1 hw).le
      (mem_closedBall_zero_iff.1 hv) e).1
  have hrimb : ∀ p, h '' rim (z (.inl p)) r = H '' rim (zb p) r := fun p =>
    image_congr fun x ⟨v, hv, e⟩ =>
      e ▸ (hHcore _ (hrim _ _ (by simpa using hv))).symm
  have hFcap : ∀ i ζ s, s ∈ Icc (0 : ℝ) 1 → F i (ζ, s) ∈ h '' core z r → s = 1 := by
    intro i ζ s hs hy
    have h' : F i (ζ, s) ∈ cap i ∩ h '' core z r := ⟨hFN _ _, hy⟩
    rw [(hcap i).2, ← hrange] at h'
    obtain ⟨ξ, e⟩ := h'
    exact ((hFi i ξ ζ 1 s (by simp) hs ((hF1 i ξ).trans e)).2).symm
  have hHcap : ∀ x ∈ core zb r, x ∉ core z r → ∃ i, H x ∈ cap i := fun x hx hxc => by
    obtain ⟨i, ζ, s, hs, rfl⟩ := (hcases x hx).resolve_left hxc
    exact ⟨i, (hHdisc i ζ s (Ico_subset_Icc_self hs)).symm ▸ hFN _ _⟩
  let V : Set C.carrier := U ∩ (⋃ s, (z s).symm '' closedBall 0 r)ᶜ
  have hV : IsOpen V := hU.inter (isClosed_iUnion_of_finite fun s =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((z s).continuousOn_symm.mono (htarget s))).isClosed).isOpen_compl
  have hVc : V ⊆ core z r := fun x hx s ⟨v, hv, e⟩ =>
    hx.2 (mem_iUnion.2 ⟨s, v, ball_subset_closedBall hv, e⟩)
  have hKc : K ⊆ core z r := fun x hx s ⟨v, hv, e⟩ =>
    disjoint_left.1 (hK s) hx ⟨v, ball_subset_closedBall hv, e⟩
  refine isDeformationWithin_of_necks (z := zb) (h := H) hr hz (fun p => htarget _)
    (fun p q hpq => hdisj (fun e => hpq (Sum.inl_injective e))) ?_ ?_ ?_ (fun i => ?_)
    (neck := neck) (fun k => ?_) (fun k l hkl => hd (fun e => hkl (Sum.inl_injective e))) ?_
    hV (fun x hx => ⟨hKU (hKc hx), fun hx' => ?_⟩) (hVc.trans hsub)
    ((hhU.mono inter_subset_left).congr fun x hx => hHcore x (hVc hx)) ?_
  · -- continuity
    have heq : core zb r = core z r ∪ ⋃ i, (z (.inr i)).symm '' closedBall 0 r := by
      refine Subset.antisymm (fun x hx => ?_) (union_subset hsub (iUnion_subset hdiscsub))
      rcases hcases x hx with hxc | ⟨i, ζ, s, hs, rfl⟩
      · exact Or.inl hxc
      · refine Or.inr (mem_iUnion.2 ⟨i, _, ?_, rfl⟩)
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg (mul_nonneg hs.1 hr.le)]
        nlinarith [hs.2]
    have hc : ∀ i, IsCompact ((z (.inr i)).symm '' closedBall 0 r) := fun i =>
      (isCompact_closedBall _ _).image_of_continuousOn
        ((z (.inr i)).continuousOn_symm.mono (htarget _))
    rw [heq]
    refine ContinuousOn.union_of_isClosed ((hhU.continuousOn.mono hKU).congr hHcore) ?_
      (isClosed_core fun s => ball_subset_closedBall.trans (htarget s))
      (isClosed_iUnion_of_finite fun i => (hc i).isClosed)
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun i => (hc i).isClosed) fun i => ?_
    -- through polar coordinates
    let π' : Circle × Icc (0 : ℝ) 1 → C.carrier := fun p =>
      (z (.inr i)).symm (((p.2 * r : ℝ) : ℂ) * p.1)
    have hπc : Continuous π' := (z (.inr i)).continuousOn_symm.comp_continuous
      (by fun_prop) fun p => htarget _ (by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg (mul_nonneg p.2.2.1 hr.le)]
        nlinarith [p.2.2.2])
    have hπr : range π' = (z (.inr i)).symm '' closedBall 0 r := by
      ext x
      constructor
      · rintro ⟨⟨ζ, s⟩, rfl⟩
        refine ⟨_, ?_, rfl⟩
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg (mul_nonneg s.2.1 hr.le)]
        nlinarith [s.2.2]
      · rintro ⟨v, hv, rfl⟩
        rw [mem_closedBall_zero_iff] at hv
        rcases eq_or_ne v 0 with rfl | hv0
        · exact ⟨(1, ⟨0, by simp⟩), by simp [π']⟩
        · refine ⟨(circleDirection ⟨v, hv0⟩, ⟨‖v‖ / r, by positivity, by rwa [div_le_one hr]⟩),
            ?_⟩
          refine congrArg (z (.inr i)).symm ?_
          change (((‖v‖ / r * r : ℝ)) : ℂ) * (v / ‖v‖) = v
          rw [div_mul_cancel₀ _ hr.ne', mul_div_cancel₀ _ (by simpa using hv0)]
    rw [← hπr, continuousOn_iff_continuous_domRestrict]
    have hq : IsQuotientMap (rangeFactorization π') :=
      IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
        (hπc.subtype_mk _)
    rw [hq.continuous_iff]
    exact ((hFc i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr
      fun p => (hHdisc i p.1 p.2 p.2.2).symm
  · -- injectivity
    intro x hx y hy e
    rcases hcases x hx with hxc | ⟨i, ζ, s, hs, rfl⟩ <;>
      rcases hcases y hy with hyc | ⟨j, ξ, t, ht, rfl⟩
    · rw [hHcore x hxc, hHcore y hyc] at e
      exact hinjU (hKU hxc) (hKU hyc) e
    · rw [hHcore x hxc, hHdisc j ξ t (Ico_subset_Icc_self ht)] at e
      exact absurd (hFcap j ξ t (Ico_subset_Icc_self ht) (e ▸ ⟨x, hxc, rfl⟩)) ht.2.ne
    · rw [hHcore y hyc, hHdisc i ζ s (Ico_subset_Icc_self hs)] at e
      exact absurd (hFcap i ζ s (Ico_subset_Icc_self hs) (e.symm ▸ ⟨y, hyc, rfl⟩)) hs.2.ne
    · rw [hHdisc i ζ s (Ico_subset_Icc_self hs), hHdisc j ξ t (Ico_subset_Icc_self ht)] at e
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (hd (i := .inr i) (j := .inr j) (fun e' => hne (Sum.inr_injective
            e')))
          (hFN i (ζ, s)) (e ▸ hFN j (ξ, t))
      rcases hs.1.lt_or_eq with hs0 | rfl
      · obtain ⟨rfl, rfl⟩ := hFi i ζ ξ s t ⟨hs0, hs.2.le⟩ (Ico_subset_Icc_self ht) e
        rfl
      · rcases ht.1.lt_or_eq with ht0 | rfl
        · exact absurd (hFi i ξ ζ t 0 ⟨ht0, ht.2.le⟩ (by simp) e.symm).2 ht0.ne'
        · simp
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hb
    rcases hcases x hx with hxc | ⟨i, ζ, s, hs, rfl⟩
    · exact disjoint_left.1 hsp ⟨x, hxc, (hHcore x hxc).symm⟩ (Or.inl hb)
    · rw [hHdisc i ζ s (Ico_subset_Icc_self hs)] at hb
      rcases hs.1.lt_or_eq with hs0 | rfl
      · exact hFb i ζ s ⟨hs0, hs.2.le⟩ (Or.inl hb)
      · rw [hF0] at hb
        rcases hb with ⟨k, hk⟩ | ⟨k, hk⟩
        exacts [D.mark_ne_branch i (k, false) hk.symm, D.mark_ne_branch i (k, true) hk.symm]
  · refine ⟨hdiscsub i ⟨0, mem_closedBall_self hr.le, hz0 i⟩, ?_⟩
    have h' := hHdisc i 1 0 (by simp)
    rw [hF0] at h'
    simpa [hz0] using h'
  · refine ⟨by rw [← hrimb, ← hrimb]; exact (hneck k).1, ?_⟩
    rw [← hrimb, ← hrimb, ← (hneck k).2]
    refine Subset.antisymm ?_ fun y ⟨hy, x, hx, e⟩ =>
      ⟨hy, x, hsub hx, (hHcore x hx).trans e⟩
    rintro _ ⟨hy, x, hx, rfl⟩
    by_cases hxc : x ∈ core z r
    · exact ⟨hy, x, hxc, (hHcore x hxc).symm⟩
    · obtain ⟨i, hi⟩ := hHcap x hx hxc
      exact (disjoint_left.1 (hd (i := .inl k) (j := .inr i) Sum.inl_ne_inr) hy hi).elim
  · refine eq_univ_of_forall fun y => ?_
    rcases (hcov.symm ▸ mem_univ y : y ∈ h '' core z r ∪ (⋃ k, neck k) ∪ ⋃ i, cap i) with
      (⟨x, hx, rfl⟩ | hy) | hy
    · exact Or.inl ⟨x, hsub hx, hHcore x hx⟩
    · exact Or.inr hy
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨ζ, s, hs, rfl⟩ := hFs i y hi
      refine Or.inl ⟨_, hdiscsub i ⟨_, ?_, rfl⟩, hHdisc i ζ s hs⟩
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg (mul_nonneg hs.1 hr.le)]
      nlinarith [hs.2]
  · obtain ⟨s, hs⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 (hK s) hx hs
  · intro x hx L hL
    have hxV : x ∈ V := ⟨hKU (hKc hx), fun hx' => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (hK s) hx hs⟩
    refine hdil x (hKc hx) L (hL.trans ?_)
    have he : H =ᶠ[𝓝 x] h := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV)
      fun y hy => hHcore y (hVc hy)
    exact he.mfderiv_eq

end StableMappingClass.Moduli
