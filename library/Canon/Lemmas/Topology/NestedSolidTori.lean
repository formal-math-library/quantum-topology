/-
A collar of a closed piece of a space absorbs a product attached to it.
-/
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Products absorbed by a collar

Let a product `T × I` be attached to a collar `T × I` of a compact piece of a Hausdorff space,
along the front of the collar.  Then the piece with the product is homeomorphic to the piece, by a
map that moves only points of the collar and of the product.  So the complement of the inner one
of two nested solid tori with a product between them is that of the outer one.

## Main results

* `Topology.exists_homeomorph_union_collar`: a collar absorbs a product.
* `Topology.exists_homeomorph_compl_solidTorus`: the complements of two nested solid tori.
* `Topology.exists_image_closedBall_subset`: a thin solid torus lies in a neighbourhood of its
  core.
-/

open Set Metric Function
open scoped unitInterval

namespace Topology

variable {S T : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [CompactSpace T]

/-- **A collar absorbs a product.** -/
theorem exists_homeomorph_union_collar {A : Set S} (hA : IsCompact A) {c h : T × I → S}
    (hc : Continuous c) (hci : Injective c) (hh : Continuous h) (hhi : Injective h)
    (hcA : ∀ p, c p ∈ A ↔ p.2 = 1) (hhA : ∀ p, h p ∉ A) (h0 : ∀ x, h (x, 0) = c (x, 0))
    (hhc : ∀ x s p, h (x, s) = c p → s = 0) :
    ∃ Ψ : ↥(A ∪ range c) ≃ₜ ↥(A ∪ range c ∪ range h),
      (∀ x : ↥(A ∪ range c), (x : S) ∈ A → (Ψ x : S) = x) ∧
        ∀ x hx, (Ψ ⟨c (x, 0), hx⟩ : S) = h (x, 1) := by
  have := isCompact_iff_compactSpace.1 hA
  let a : I → I := fun t => ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let b : I → I := fun t => ⟨(1 + t) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  let p : A ⊕ (T × I) ⊕ (T × I) → S :=
    Sum.elim Subtype.val (Sum.elim (fun x => c (x.1, a x.2)) fun x => c (x.1, b x.2))
  let q : A ⊕ (T × I) ⊕ (T × I) → S :=
    Sum.elim Subtype.val (Sum.elim (fun x => h (x.1, σ x.2)) c)
  have hp : Continuous p := by fun_prop
  have hq : Continuous q := by fun_prop
  have hpA : ∀ z, p z ∈ A ∪ range c := by
    rintro (x | x | x)
    exacts [Or.inl x.2, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]
  have hqA : ∀ z, q z ∈ A ∪ range c ∪ range h := by
    rintro (x | x | x)
    exacts [Or.inl (Or.inl x.2), Or.inr ⟨_, rfl⟩, Or.inl (Or.inr ⟨_, rfl⟩)]
  have hP : IsQuotientMap fun z => (⟨p z, hpA z⟩ : ↥(A ∪ range c)) := by
    refine IsQuotientMap.of_compact_t2 (hp.subtype_mk hpA) ?_
    rintro ⟨_, hx | ⟨⟨x, t⟩, rfl⟩⟩
    · exact ⟨Sum.inl ⟨_, hx⟩, rfl⟩
    · rcases le_total (t : ℝ) (1 / 2) with ht | ht
      · exact ⟨Sum.inr (Sum.inl (x, ⟨2 * t, by linarith [t.2.1], by linarith⟩)),
          Subtype.ext (congrArg (fun s => c (x, s)) (Subtype.ext (by simp [a])))⟩
      · exact ⟨Sum.inr (Sum.inr (x, ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩)),
          Subtype.ext (congrArg (fun s => c (x, s)) (Subtype.ext (by simp [b])))⟩
  have hQ : IsQuotientMap fun z => (⟨q z, hqA z⟩ : ↥(A ∪ range c ∪ range h)) := by
    refine IsQuotientMap.of_compact_t2 (hq.subtype_mk hqA) ?_
    rintro ⟨_, (hx | ⟨x, rfl⟩) | ⟨⟨x, t⟩, rfl⟩⟩
    · exact ⟨Sum.inl ⟨_, hx⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inr x), rfl⟩
    · exact ⟨Sum.inr (Sum.inl (x, σ t)), Subtype.ext (by simp [q])⟩
  have haA : ∀ x t, c (x, a t) ∉ A := fun x t h => by
    have e := congrArg Subtype.val ((hcA _).1 h)
    have := t.2.2
    simp only [a, Icc.coe_one] at e
    linarith
  have hbA : ∀ (y : A) x, y = c (x.1, b x.2) ↔ y = c x := fun y x => by
    have key : ∀ t : I, b t = 1 ↔ t = 1 := fun t => by
      simp only [b, Subtype.ext_iff, Icc.coe_one]
      constructor <;> intro h <;> linarith
    constructor <;> intro e
    · have h1 := (key _).1 ((hcA _).1 (e ▸ y.2))
      rw [e, (key _).2 h1, ← h1]
    · have h1 := (hcA _).1 (e ▸ y.2)
      rw [e, (key _).2 h1, ← h1]
  have hab : ∀ x y : T × I, c (x.1, a x.2) = c (y.1, b y.2) ↔ h (x.1, σ x.2) = c y := by
    rintro ⟨x, t⟩ ⟨y, s⟩
    constructor <;> intro e
    · obtain ⟨rfl, e⟩ := Prod.mk.inj (hci e)
      have e' : (t : ℝ) / 2 = (1 + s) / 2 := congrArg Subtype.val e
      have hs : s = 0 := Subtype.ext (by rw [Icc.coe_zero]; linarith [t.2.2, s.2.1])
      have ht : t = 1 := Subtype.ext (by rw [Icc.coe_one]; linarith [t.2.2, s.2.1])
      rw [hs, ht, unitInterval.symm_one, h0]
    · have ht := hhc _ _ _ e
      rw [ht, h0] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hci e)
      refine congrArg (fun s => c (x, s)) (Subtype.ext ?_)
      have := congrArg Subtype.val ht
      simp only [unitInterval.coe_symm_eq, Icc.coe_zero] at this
      simp only [a, b, Icc.coe_zero]
      linarith
  have hpq : ∀ z z', p z = p z' ↔ q z = q z' := by
    rintro (x | x | x) (y | y | y)
    · rfl
    · exact iff_of_false (fun e => haA y.1 y.2 (mem_of_eq_of_mem e.symm x.2))
        fun e => hhA _ (mem_of_eq_of_mem e.symm x.2)
    · exact hbA x y
    · exact iff_of_false (fun e => haA x.1 x.2 (mem_of_eq_of_mem e y.2))
        fun e => hhA _ (mem_of_eq_of_mem e y.2)
    · refine (hci.eq_iff.trans ?_).trans hhi.eq_iff.symm
      simp [a, Subtype.ext_iff]
    · exact hab x y
    · exact eq_comm.trans ((hbA y x).trans eq_comm)
    · exact eq_comm.trans ((hab y x).trans eq_comm)
    · refine (hci.eq_iff.trans ?_).trans hci.eq_iff.symm
      simp [b, Prod.ext_iff, Subtype.ext_iff]
  have hker : ∀ z z', (⟨p z, hpA z⟩ : ↥(A ∪ range c)) = ⟨p z', hpA z'⟩ ↔
      (⟨q z, hqA z⟩ : ↥(A ∪ range c ∪ range h)) = ⟨q z', hqA z'⟩ := fun z z' => by
    rw [Subtype.mk.injEq, Subtype.mk.injEq, hpq]
  have hΨ := IsQuotientMap.homeomorphOfKerEq_apply hP hQ hker
  refine ⟨IsQuotientMap.homeomorphOfKerEq hP hQ hker,
    fun x hx => congrArg Subtype.val (hΨ (Sum.inl ⟨x, hx⟩)), fun x hx => ?_⟩
  have e := congrArg Subtype.val (hΨ (Sum.inr (Sum.inl (x, 0))))
  simpa [p, q, a] using e

/-- **The complements of nested solid tori** with a product between them are homeomorphic, by a
map that moves only points near the outer one. -/
theorem exists_homeomorph_compl_solidTorus [CompactSpace S] {g f : Circle × ℂ → S}
    (hg : IsOpenEmbedding g) {h : (Circle × Circle) × I → S} (hh : IsClosedEmbedding h)
    (h0 : ∀ x : Circle × Circle, h (x, 0) = g (x.1, (x.2 : ℂ)))
    (hr : range h = g '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1))
    (hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1)) :
    ∃ Ψ : ↥(g '' (univ ×ˢ ball 0 1))ᶜ ≃ₜ ↥(f '' (univ ×ˢ ball 0 1))ᶜ,
      (∀ x : ↥(g '' (univ ×ˢ ball 0 1))ᶜ,
        (x : S) ∉ g '' (univ ×ˢ closedBall 0 2) → (Ψ x : S) = x) ∧
      ∀ (u : Circle × Circle) hu, (Ψ ⟨g (u.1, (u.2 : ℂ)), hu⟩ : S) = h (u, 1) := by
  have hmem : ∀ (z : Circle) (w : ℂ) (r : ℝ), g (z, w) ∈ g '' (univ ×ˢ ball 0 r) ↔ ‖w‖ < r :=
    fun z w r => by simp [hg.injective.mem_set_image]
  have hclosed : ∀ p, ∃ z w, ‖w‖ ≤ 1 ∧ h p = g (z, w) := fun p => by
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, e⟩ := (hr.subset (mem_range_self p)).1
    exact ⟨z, w, mem_closedBall_zero_iff.1 hw, e.symm⟩
  let c : (Circle × Circle) × I → S := fun p => g (p.1.1, ((1 + p.2 : ℝ) : ℂ) * (p.1.2 : ℂ))
  have hn : ∀ p : (Circle × Circle) × I,
      ‖((1 + p.2 : ℝ) : ℂ) * (p.1.2 : ℂ)‖ = 1 + p.2 := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [p.2.2.1])]
  have hci : Injective c := fun p p' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hg.injective e)
    have e3 : (1 : ℝ) + p.2 = 1 + p'.2 := (hn p).symm.trans ((congrArg norm e2).trans (hn p'))
    rw [e3] at e2
    have hne : ((1 + p'.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [p'.2.2.1])
    exact Prod.ext (Prod.ext e1 (Circle.ext (mul_left_cancel₀ hne e2)))
      (Subtype.ext (add_left_cancel e3))
  have hcA : ∀ p r, c p ∈ g '' (univ ×ˢ ball 0 r) ↔ 1 + (p.2 : ℝ) < r := fun p r => by
    rw [← hn p]
    exact hmem _ _ _
  have hcont : Continuous c := hg.continuous.comp (by fun_prop)
  have hA : IsCompact (g '' (univ ×ˢ ball 0 2))ᶜ :=
    (hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact
  have hc0 : ∀ x, h (x, 0) = c (x, 0) := fun x => by simp [c, h0]
  obtain ⟨Ψ, hΨA, hΨ⟩ := exists_homeomorph_union_collar hA hcont hci hh.continuous hh.injective
    (fun p => by
      rw [mem_compl_iff, hcA, not_lt, Subtype.ext_iff, Icc.coe_one]
      constructor <;> intro h <;> linarith [p.2.2.2])
    (fun p hp => by
      obtain ⟨z, w, hw, e⟩ := hclosed p
      rw [e, mem_compl_iff, hmem] at hp
      linarith) hc0
    (fun x s p e => by
      obtain ⟨z, w, hw, e'⟩ := hclosed (x, s)
      have hp : p.2 = 0 := Subtype.ext (by
        have h1 := congrArg (fun p => ‖p.2‖) (hg.injective (e'.symm.trans e))
        rw [Icc.coe_zero]
        linarith [p.2.2.1, hn p])
      have e1 : h (x, s) = h (p.1, 0) := by rw [e, hc0, ← hp]
      exact (Prod.mk.inj (hh.injective e1)).2)
  have h1 : (g '' (univ ×ˢ ball 0 1))ᶜ = (g '' (univ ×ˢ ball 0 2))ᶜ ∪ range c := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset (compl_subset_compl.2
      (image_mono (prod_mono_right (ball_subset_ball one_le_two)))) ?_)
    · by_cases h : x ∈ g '' (univ ×ˢ ball 0 2)
      · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h
        rw [mem_ball_zero_iff] at hw
        rw [mem_compl_iff, hmem, not_lt] at hx
        refine Or.inr ⟨((z, Circle.exp (Complex.arg w)), ⟨‖w‖ - 1, by linarith, by linarith⟩), ?_⟩
        simp only [c, add_sub_cancel, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      · exact Or.inl h
    · rintro _ ⟨p, rfl⟩
      rw [mem_compl_iff, hcA]
      linarith [p.2.2.1]
  have h2 : (f '' (univ ×ˢ ball 0 1))ᶜ = (g '' (univ ×ˢ ball 0 2))ᶜ ∪ range c ∪ range h := by
    rw [← h1, hr]
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ g '' (univ ×ˢ ball 0 1)
      · exact Or.inr ⟨image_mono (prod_mono_right ball_subset_closedBall) h, hx⟩
      · exact Or.inl h
    · rintro (hx | hx)
      · exact fun h => hx (hsub (image_mono (prod_mono_right ball_subset_closedBall) h))
      · exact hx.2
  refine ⟨(Homeomorph.setCongr h1).trans (Ψ.trans (Homeomorph.setCongr h2.symm)), fun x hx => ?_,
    fun u hu => ?_⟩
  · exact hΨA ⟨x, _⟩ fun h => hx (image_mono (prod_mono_right ball_subset_closedBall) h)
  · have e : g (u.1, (u.2 : ℂ)) = c (u, 0) := (h0 u).symm.trans (hc0 u)
    exact (congrArg (fun y => (Ψ y : S)) (Subtype.ext e)).trans (hΨ u (h1.subset (e ▸ hu)))

/-- A thin solid torus lies in a neighbourhood of its core. -/
theorem exists_image_closedBall_subset {X : Type*} [TopologicalSpace X] {f : Circle × ℂ → X}
    (hf : Continuous f) {U : Set X} (hU : IsOpen U) (h : ∀ z, f (z, 0) ∈ U) :
    ∃ r ∈ Ioo (0 : ℝ) 1, f '' (univ ×ˢ closedBall 0 r) ⊆ U := by
  have h1 : ∀ᶠ w : ℂ in 𝓝 0, ∀ z ∈ (univ : Set Circle), f (z, w) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun z _ =>
      (hf.comp continuous_swap).continuousAt.eventually (hU.mem_nhds (h z))
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.eventually_iff.1 h1
  refine ⟨min r (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
  exact hrU (closedBall_subset_closedBall (min_le_left _ _) hw) z (mem_univ z)

end Topology
