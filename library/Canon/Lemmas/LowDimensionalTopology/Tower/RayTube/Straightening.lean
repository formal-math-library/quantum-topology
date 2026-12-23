/-
Straightening a solid torus given along rays.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straightening a solid torus given along rays

In the open solid torus `Circle × ℂ` a small solid torus about the core is given by a map
`(x, s) ↦ (A (x, s), s • q (x, s))` of `(Circle × Circle) × [0, r]`: `x` is the point of the
boundary torus and `s` the place on the ray to it.  The rays may be bent and the discs need not go
to discs.  If the distance from the core increases along every ray and, on the core, the angle
`q / ‖q‖` is monotone around each fibre, then a homeomorphism of the solid torus that moves a
compact set only takes the small torus onto a round one, twisted by the winding of the angle, ray
by ray.

The torus maps at the levels of the distance form an isotopy, which ends at the map on the core;
that one is joined to a twist by straight lines in the universal cover.

## Main results

* `LowDimensionalTopology.Tower.surjective_of_injective_torus`: an injective continuous map of the torus to
  itself is onto.
* `LowDimensionalTopology.Tower.exists_twist_isotopy`: monotone fibred torus maps are isotopic to twists.
* `LowDimensionalTopology.Tower.exists_homeomorph_straighten`.
-/

open Set Topology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An injective continuous map of the torus to itself is onto. -/
theorem surjective_of_injective_torus {f : Circle × Circle → Circle × Circle} (hf : Continuous f)
    (hinj : Function.Injective f) : Function.Surjective f := by
  have hchart : ∀ p : Circle × Circle, ∃ φ : OpenPartialHomeomorph (Circle × Circle)
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), p ∈ φ.source := fun p =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (chartAt (EuclideanSpace ℝ (Fin 1)) p.2),
      mem_chart_source _ p.1, mem_chart_source _ p.2⟩
  have hopen : IsOpenMap f := Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := id)
    continuous_id Function.injective_id hchart hchart hf hinj
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range hf).isClosed, hopen.isOpen_range⟩
    (range_nonempty f))

/-- The point of the plane at distance `δ` in the direction `x.2` over `x.1`. -/
def polarPoint (p : (Circle × Circle) × ℝ) : Circle × ℂ :=
  (p.1.1, p.2 • (p.1.2 : ℂ))

/-- Polar points depend continuously on their coordinates. -/
theorem continuous_polarPoint : Continuous polarPoint :=
  (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))

/-- The distance from the core of a polar point. -/
theorem norm_polarPoint {p : (Circle × Circle) × ℝ} (hp : 0 ≤ p.2) :
    ‖(polarPoint p).2‖ = p.2 := by
  simp [polarPoint, abs_of_nonneg hp, Circle.norm_coe]

/-- Polar points off the core determine their coordinates. -/
theorem eq_of_polarPoint_eq {p p' : (Circle × Circle) × ℝ} (hp : 0 < p.2) (hp' : 0 ≤ p'.2)
    (h : polarPoint p = polarPoint p') : p = p' := by
  have hs : p.2 = p'.2 := by rw [← norm_polarPoint hp.le, h, norm_polarPoint hp']
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Prod.ext h1 (Subtype.ext ?_)) hs
  simp only [polarPoint, ← hs] at h2
  exact smul_right_injective ℂ hp.ne' h2

/-- Every point of the solid torus is a polar point. -/
theorem exists_polarPoint_eq (y : Circle × ℂ) :
    ∃ u : Circle, polarPoint ((y.1, u), ‖y.2‖) = y := by
  refine ⟨Circle.exp y.2.arg, Prod.ext rfl ?_⟩
  simp [polarPoint, Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

/-- **Monotone fibred maps of the torus are isotopic to twists.**  The lift `(σ, Q)` is increasing,
each in its own variable, and `Q` gains `k` turns around the core. -/
theorem exists_twist_isotopy {σ : ℝ → ℝ} (hσ : Continuous σ) (hσm : StrictMono σ)
    (hσp : ∀ θ, σ (θ + 2 * Real.pi) = σ θ + 2 * Real.pi) {Q : ℝ × ℝ → ℝ} (hQ : Continuous Q)
    (hQm : ∀ θ, StrictMono fun α => Q (θ, α))
    (hQ₁ : ∀ θ α, Q (θ, α + 2 * Real.pi) = Q (θ, α) + 2 * Real.pi) {k : ℤ}
    (hQ₂ : ∀ θ α, Q (θ + 2 * Real.pi, α) = Q (θ, α) + 2 * Real.pi * k) :
    ∃ G : ℝ → Circle × Circle → Circle × Circle,
      Continuous (fun p : ℝ × Circle × Circle => G p.1 p.2) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, Function.Injective (G τ)) ∧
      (∀ x, G 0 x = (x.1, x.1 ^ k * x.2)) ∧
      ∀ θ α, G 1 (Circle.exp θ, Circle.exp α) = (Circle.exp (σ θ), Circle.exp (Q (θ, α))) := by
  set σt : ℝ → ℝ → ℝ := fun τ θ => (1 - τ) * θ + τ * σ θ with hσt
  set Qt : ℝ → ℝ → ℝ → ℝ := fun τ θ α => (1 - τ) * (k * θ + α) + τ * Q (θ, α) with hQt
  have hσtp : ∀ τ θ, σt τ (θ + 2 * Real.pi) = σt τ θ + 2 * Real.pi := fun τ θ => by
    simp only [hσt, hσp]; ring
  have hσtn : ∀ τ θ (j : ℤ), σt τ (θ + j * (2 * Real.pi)) = σt τ θ + j * (2 * Real.pi) := by
    intro τ θ j
    have hper : Function.Periodic (fun x => σt τ x - x) (2 * Real.pi) := fun x => by
      simp only [hσtp]; ring
    have := (hper.int_mul j) θ
    linarith
  have hQtn : ∀ τ θ α (i j : ℤ), Qt τ (θ + i * (2 * Real.pi)) (α + j * (2 * Real.pi)) =
      Qt τ θ α + ((i * k + j : ℤ) : ℝ) * (2 * Real.pi) := by
    intro τ θ α i j
    have h₁ : Function.Periodic (fun x => Qt τ x α - k * x) (2 * Real.pi) := fun x => by
      simp only [hQt, hQ₂]; ring
    have h₂ : Function.Periodic (fun y => Qt τ (θ + i * (2 * Real.pi)) y - y) (2 * Real.pi) :=
      fun y => by simp only [hQt, hQ₁]; ring
    have e₁ := (h₁.int_mul i) θ
    have e₂ := (h₂.int_mul j) α
    push_cast
    linarith
  let G : ℝ → Circle × Circle → Circle × Circle := fun τ x =>
    (Circle.exp (σt τ (Complex.arg (x.1 : ℂ))),
      Circle.exp (Qt τ (Complex.arg (x.1 : ℂ)) (Complex.arg (x.2 : ℂ))))
  have hval : ∀ τ θ α, G τ (Circle.exp θ, Circle.exp α) =
      (Circle.exp (σt τ θ), Circle.exp (Qt τ θ α)) := by
    intro τ θ α
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp α))
    simp only [G, hi, hj, hσtn, hQtn]
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨i, rfl⟩) (Circle.exp_eq_exp.2 ⟨i * k + j, rfl⟩)
  have hσtc : Continuous fun p : ℝ × ℝ => σt p.1 p.2 := by
    simp only [hσt]; fun_prop
  have hQtc : Continuous fun p : ℝ × ℝ × ℝ => Qt p.1 p.2.1 p.2.2 := by
    simp only [hQt]; fun_prop
  have hexp : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  refine ⟨G, ?_, fun τ hτ x y hxy => ?_, fun x => ?_, fun θ α => ?_⟩
  · refine ((IsOpenQuotientMap.id (X := ℝ)).prodMap (hexp.prodMap hexp)).continuous_comp_iff.1 ?_
    have : ((fun p : ℝ × Circle × Circle => G p.1 p.2) ∘
        Prod.map id (Prod.map Circle.exp Circle.exp)) = fun p : ℝ × ℝ × ℝ =>
          (Circle.exp (σt p.1 p.2.1), Circle.exp (Qt p.1 p.2.1 p.2.2)) :=
      funext fun p => hval p.1 p.2.1 p.2.2
    rw [this]
    exact (Circle.exp.continuous.comp (hσtc.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        (Circle.exp.continuous.comp hQtc)
  · have hσi : StrictMono (σt τ) := fun a b hab => by
      simp only [hσt]
      rcases hτ.1.eq_or_lt with h | h
      · subst h; linarith
      · nlinarith [hσm hab, hτ.2]
    have hQi : ∀ θ, StrictMono (Qt τ θ) := fun θ a b hab => by
      have h1 := hQm θ hab
      simp only [hQt] at *
      rcases hτ.1.eq_or_lt with h | h
      · subst h; linarith
      · nlinarith [hτ.2]
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1
    obtain ⟨α, hα⟩ := Circle.exp_surjective x.2
    obtain ⟨θ', hθ'⟩ := Circle.exp_surjective y.1
    obtain ⟨α', hα'⟩ := Circle.exp_surjective y.2
    rw [show x = (Circle.exp θ, Circle.exp α) by rw [hθ, hα],
      show y = (Circle.exp θ', Circle.exp α') by rw [hθ', hα'], hval, hval] at hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 h1
    rw [← hσtn] at hi
    have hθθ : θ = θ' + i * (2 * Real.pi) := hσi.injective hi
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h2
    have hαα : α = α' + ((j - i * k : ℤ) : ℝ) * (2 * Real.pi) := by
      refine (hQi θ).injective ?_
      rw [hj, hθθ, hQtn]
      push_cast; ring
    exact Prod.ext (by rw [← hθ, ← hθ']; exact Circle.exp_eq_exp.2 ⟨i, hθθ⟩)
      (by rw [← hα, ← hα']; exact Circle.exp_eq_exp.2 ⟨_, hαα⟩)
  · obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1
    obtain ⟨α, hα⟩ := Circle.exp_surjective x.2
    rw [show x = (Circle.exp θ, Circle.exp α) by rw [hθ, hα], hval]
    simp [hσt, hQt, Circle.exp_add, Circle.exp_intCast_mul]
  · rw [hval]; simp [hσt, hQt]

/-- **Homeomorphisms of the solid torus from their polar coordinates.**  A bijection of
`(Circle × Circle) × [0, d]` that keeps the floor and moves its circles as wholes there descends
to the solid torus of radius `d`. -/
theorem exists_homeomorph_polar {d : ℝ}
    {F : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ}
    (hF : ContinuousOn F (univ ×ˢ Icc 0 d)) (hbij : BijOn F (univ ×ˢ Icc 0 d) (univ ×ˢ Icc 0 d))
    (hfloor : ∀ p ∈ (univ : Set (Circle × Circle)) ×ˢ Icc 0 d, (F p).2 = 0 ↔ p.2 = 0)
    {φ : Circle → Circle} (hφ : Function.Injective φ) (hφF : ∀ x, (F (x, 0)).1.1 = φ x.1) :
    ∃ e : {y : Circle × ℂ // ‖y.2‖ ≤ d} ≃ₜ {y : Circle × ℂ // ‖y.2‖ ≤ d},
      ∀ (x : Circle × Circle) (δ : ℝ) (hy : ‖(polarPoint (x, δ)).2‖ ≤ d), δ ∈ Icc 0 d →
        (e ⟨polarPoint (x, δ), hy⟩).1 = polarPoint (F (x, δ)) := by
  have hcpt : IsCompact {y : Circle × ℂ | ‖y.2‖ ≤ d} := by
    rw [show {y : Circle × ℂ | ‖y.2‖ ≤ d} = univ ×ˢ Metric.closedBall (0 : ℂ) d by ext y; simp]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  have : CompactSpace {y : Circle × ℂ // ‖y.2‖ ≤ d} := isCompact_iff_compactSpace.1 hcpt
  set D : Set ((Circle × Circle) × ℝ) := univ ×ˢ Icc 0 d with hD
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  let P : D → {y : Circle × ℂ // ‖y.2‖ ≤ d} := fun p =>
    ⟨polarPoint p.1, (norm_polarPoint p.2.2.1).trans_le p.2.2.2⟩
  let J : D → {y : Circle × ℂ // ‖y.2‖ ≤ d} := fun p => P ⟨F p.1, hbij.mapsTo p.2⟩
  have hPc : Continuous P := (continuous_polarPoint.comp continuous_subtype_val).subtype_mk _
  have hJc : Continuous J :=
    hPc.comp ((continuousOn_iff_continuous_domRestrict.1 hF).subtype_mk _)
  have hPs : Function.Surjective P := fun y => by
    obtain ⟨u, hu⟩ := exists_polarPoint_eq y.1
    exact ⟨⟨((y.1.1, u), ‖y.1.2‖), trivial, norm_nonneg _, y.2⟩, Subtype.ext hu⟩
  have hP0 : ∀ p q : D, p.1.2 = 0 → (P p = P q ↔ q.1.2 = 0 ∧ p.1.1.1 = q.1.1.1) := by
    intro p q hp
    simp only [P, Subtype.mk.injEq, polarPoint, hp, zero_smul, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(smul_eq_zero.1 h2.symm).resolve_right (Circle.coe_ne_zero _), h1⟩
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  have hiff : ∀ p q : D, P p = P q ↔ J p = J q := by
    intro p q
    rcases p.2.2.1.eq_or_lt with h0 | h0
    · have hF0 : (F p.1).2 = 0 := (hfloor _ p.2).2 h0.symm
      have hc : ∀ a : D, a.1.2 = 0 → (F a.1).1.1 = φ a.1.1.1 := fun a ha => by
        rw [show a.1 = (a.1.1, 0) from Prod.ext rfl ha, hφF]
      rw [hP0 p q h0.symm, hP0 ⟨F p.1, hbij.mapsTo p.2⟩ ⟨F q.1, hbij.mapsTo q.2⟩ hF0]
      simp only [hfloor _ q.2]
      exact and_congr_right fun hq => by rw [hc p h0.symm, hc q hq]; exact hφ.eq_iff.symm
    · have hF0 : 0 < (F p.1).2 :=
        lt_of_le_of_ne (hbij.mapsTo p.2).2.1 fun h => h0.ne' ((hfloor _ p.2).1 h.symm)
      constructor <;> intro h
      · rw [Subtype.ext (eq_of_polarPoint_eq h0 q.2.2.1 (congrArg Subtype.val h)) (a2 := q)]
      · rw [Subtype.ext (hbij.injOn p.2 q.2
          (eq_of_polarPoint_eq hF0 (hbij.mapsTo q.2).2.1 (congrArg Subtype.val h)))]
  have hJs : Function.Surjective J := fun y => by
    obtain ⟨p, rfl⟩ := hPs y
    obtain ⟨q, hq, hqp⟩ := hbij.surjOn p.2
    exact ⟨⟨q, hq⟩, congrArg P (Subtype.ext hqp)⟩
  choose sec hsec using hPs
  have hbij' : Function.Bijective fun y => J (sec y) := by
    refine ⟨fun y y' h => ?_, fun y => ?_⟩
    · rw [← hsec y, ← hsec y', (hiff _ _).2 h]
    · obtain ⟨p, rfl⟩ := hJs y
      exact ⟨P p, (hiff _ _).1 (hsec _)⟩
  have hec : Continuous (Equiv.ofBijective _ hbij') :=
    (hPc.isClosedMap.isQuotientMap hPc fun y => ⟨sec y, hsec y⟩).continuous_iff.2 (by
      rw [show Equiv.ofBijective _ hbij' ∘ P = J from funext fun p => (hiff _ _).1 (hsec _)]
      exact hJc)
  refine ⟨Continuous.homeoOfEquivCompactToT2 hec, fun x δ hy hδ => ?_⟩
  exact congrArg Subtype.val ((hiff _ ⟨(x, δ), trivial, hδ⟩).1 (hsec (P ⟨(x, δ), trivial, hδ⟩)))

/-- A homeomorphism of a round solid torus that fixes its boundary extends by the identity. -/
theorem exists_homeomorph_extend {d : ℝ}
    (e : {y : Circle × ℂ // ‖y.2‖ ≤ d} ≃ₜ {y : Circle × ℂ // ‖y.2‖ ≤ d})
    (he : ∀ y, ‖y.1.2‖ = d → e y = y) :
    ∃ Ψ : Circle × ℂ ≃ₜ Circle × ℂ,
      (∀ y : {y : Circle × ℂ // ‖y.2‖ ≤ d}, Ψ y.1 = (e y).1) ∧ ∀ y, d ≤ ‖y.2‖ → Ψ y = y := by
  classical
  have hglue : ∀ a : {y : Circle × ℂ // ‖y.2‖ ≤ d} ≃ₜ {y : Circle × ℂ // ‖y.2‖ ≤ d},
      (∀ y, ‖y.1.2‖ = d → a y = y) →
        Continuous fun y => if hy : ‖y.2‖ ≤ d then (a ⟨y, hy⟩).1 else y := by
    intro a ha
    have hcl : IsClosed {y : Circle × ℂ | ‖y.2‖ ≤ d} :=
      isClosed_le continuous_snd.norm continuous_const
    have hon : ContinuousOn (fun y => if hy : ‖y.2‖ ≤ d then (a ⟨y, hy⟩).1 else y)
        {y | ‖y.2‖ ≤ d} := by
      refine continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp a.continuous).congr ?_)
      rintro ⟨y, hy⟩
      simp only [domRestrict_apply, Function.comp_apply]
      rw [dif_pos (show ‖y.2‖ ≤ d from hy)]
    have hoff : ContinuousOn (fun y => if hy : ‖y.2‖ ≤ d then (a ⟨y, hy⟩).1 else y)
        {y | d ≤ ‖y.2‖} := continuousOn_id.congr fun y hy => by
      by_cases hyd : ‖y.2‖ ≤ d
      · simp only [dif_pos hyd, id_eq, ha ⟨y, hyd⟩ (le_antisymm hyd hy)]
      · simp only [dif_neg hyd, id_eq]
    have := hon.union_of_isClosed hoff hcl (isClosed_le continuous_const continuous_snd.norm)
    rw [show {y : Circle × ℂ | ‖y.2‖ ≤ d} ∪ {y | d ≤ ‖y.2‖} = univ from
      eq_univ_of_forall fun y => le_total ‖y.2‖ d] at this
    exact continuousOn_univ.1 this
  refine ⟨{ toFun := fun y => if hy : ‖y.2‖ ≤ d then (e ⟨y, hy⟩).1 else y
            invFun := fun y => if hy : ‖y.2‖ ≤ d then (e.symm ⟨y, hy⟩).1 else y
            left_inv := fun y => ?_
            right_inv := fun y => ?_
            continuous_toFun := hglue e he
            continuous_invFun := hglue e.symm fun y hy => e.symm_apply_eq.2 (he y hy).symm },
    fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : ‖y.2‖ ≤ d
    · simp only [dif_pos hy, dif_pos (e ⟨y, hy⟩).2, Subtype.coe_eta, e.symm_apply_apply]
    · simp only [dif_neg hy]
  · by_cases hy : ‖y.2‖ ≤ d
    · simp only [dif_pos hy, dif_pos (e.symm ⟨y, hy⟩).2, Subtype.coe_eta, e.apply_symm_apply]
    · simp only [dif_neg hy]
  · simp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, dif_pos y.2]
  · simp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    by_cases hyd : ‖y.2‖ ≤ d
    · simp only [dif_pos hyd, he ⟨y, hyd⟩ (le_antisymm hyd hy)]
    · simp only [dif_neg hyd]

/-- The place on each ray at a given level, continuously. -/
theorem exists_level_inverse {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    {h : (Circle × Circle) × ℝ → ℝ} (hh : ContinuousOn h (univ ×ˢ Icc 0 r))
    (hmono : ∀ x, StrictMonoOn (fun s => h (x, s)) (Icc 0 r))
    (h0 : ∀ x, h (x, 0) = 0) (hdr : ∀ x, d ≤ h (x, r)) :
    ∃ ρ : (Circle × Circle) × ℝ → ℝ, Continuous ρ ∧ (∀ p, ρ p ∈ Icc 0 r) ∧
      (∀ x, ∀ δ ∈ Icc 0 d, h (x, ρ (x, δ)) = δ) ∧
      ∀ x, ∀ s ∈ Icc 0 r, h (x, s) ≤ d → ρ (x, h (x, s)) = s := by
  set N : Set ((Circle × Circle) × ℝ) := {p ∈ univ ×ˢ Icc 0 r | h p ≤ d}
  have hcl : IsClosed ((univ : Set (Circle × Circle)) ×ˢ Icc (0 : ℝ) r) :=
    isClosed_univ.prod isClosed_Icc
  have : CompactSpace N := isCompact_iff_compactSpace.1
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (hcl.isClosed_le hh continuousOn_const) fun p hp => hp.1)
  have hnn : ∀ p : N, 0 ≤ h p.1 := fun p => by
    have := (hmono p.1.1).monotoneOn (left_mem_Icc.2 hr) p.2.1.2 p.2.1.2.1
    simpa [h0] using this
  let lev : N → ((univ : Set (Circle × Circle)) ×ˢ Icc 0 d : Set _) := fun p =>
    ⟨(p.1.1, h p.1), trivial, hnn p, p.2.2⟩
  have hbij : Function.Bijective lev := by
    refine ⟨fun p q he => ?_, fun y => ?_⟩
    · replace he := congrArg Subtype.val he
      simp only [lev, Prod.mk.injEq] at he
      refine Subtype.ext (Prod.ext he.1 ((hmono p.1.1).injOn p.2.1.2 q.2.1.2 ?_))
      rw [show ((p.1.1, q.1.2) : (Circle × Circle) × ℝ) = q.1 from Prod.ext he.1 rfl]
      exact he.2
    · obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hr
        (f := fun s => h (y.1.1, s)) (hh.comp (by fun_prop) fun s hs => ⟨trivial, hs⟩)
        (show y.1.2 ∈ Icc (h (y.1.1, 0)) (h (y.1.1, r)) from
          ⟨(h0 _).le.trans y.2.2.1, y.2.2.2.trans (hdr _)⟩)
      exact ⟨⟨(y.1.1, s), ⟨trivial, hs⟩, hsy.trans_le y.2.2.2⟩,
        Subtype.ext (Prod.ext rfl hsy)⟩
  have hlc : Continuous (Equiv.ofBijective lev hbij) := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuousOn_iff_continuous_domRestrict.1 (hh.mono fun p hp => hp.1))) _
  let e := Continuous.homeoOfEquivCompactToT2 hlc
  have hc : ∀ δ : ℝ, max 0 (min d δ) ∈ Icc 0 d := fun δ =>
    ⟨le_max_left _ _, max_le hd (min_le_left _ _)⟩
  let ρ : (Circle × Circle) × ℝ → ℝ := fun p =>
    (e.symm ⟨(p.1, max 0 (min d p.2)), trivial, hc p.2⟩).1.2
  refine ⟨ρ, (continuous_snd.comp continuous_subtype_val).comp (e.symm.continuous.comp
    (by fun_prop)), fun p => (e.symm _).2.1.2, fun x δ hδ => ?_, fun x s hs hsd => ?_⟩
  · have hclamp : max 0 (min d δ) = δ := by rw [min_eq_right hδ.2, max_eq_right hδ.1]
    have he := congrArg Subtype.val (e.apply_symm_apply ⟨(x, max 0 (min d δ)), trivial, hc δ⟩)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    simp only [ρ]
    rw [show ((x, (e.symm ⟨(x, max 0 (min d δ)), trivial, hc δ⟩).1.2) :
      (Circle × Circle) × ℝ) = (e.symm ⟨(x, max 0 (min d δ)), trivial, hc δ⟩).1 from
      Prod.ext h1.symm rfl]
    exact h2.trans hclamp
  · have hclamp : max 0 (min d (h (x, s))) = h (x, s) := by
      rw [min_eq_right hsd, max_eq_right ((h0 x).symm.le.trans
        ((hmono x).monotoneOn (left_mem_Icc.2 hr) hs hs.1))]
    have he : e ⟨(x, s), ⟨trivial, hs⟩, hsd⟩ =
        ⟨(x, max 0 (min d (h (x, s)))), trivial, hc _⟩ := Subtype.ext (Prod.ext rfl hclamp.symm)
    simp only [ρ, ← he, e.symm_apply_apply]

/-- A continuous family of injective torus maps, level by level, is a bijection of the layers. -/
theorem bijOn_levels {d : ℝ} {f : ℝ → Circle × Circle → Circle × Circle}
    (hf : Continuous fun p : ℝ × Circle × Circle => f p.1 p.2)
    (hinj : ∀ δ ∈ Icc 0 d, Function.Injective (f δ)) :
    BijOn (fun p : (Circle × Circle) × ℝ => (f p.2 p.1, p.2)) (univ ×ˢ Icc 0 d)
      (univ ×ˢ Icc 0 d) := by
  refine ⟨fun p hp => ⟨trivial, hp.2⟩, fun p hp q _ h => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    rw [← h2] at h1
    exact Prod.ext (hinj p.2 hp.2 h1) h2
  · obtain ⟨x, hx⟩ := surjective_of_injective_torus
      (hf.comp (continuous_const.prodMk continuous_id)) (hinj p.2 hp.2) p.1
    exact ⟨(x, p.2), ⟨trivial, hp.2⟩, Prod.ext hx rfl⟩

/-- Sliding the levels below `e` towards a smaller radial function keeps them in order. -/
theorem strictMonoOn_slide {a e : ℝ} {g : ℝ → ℝ} (he : 0 < e) (hg : StrictMonoOn g (Icc 0 a))
    (hle : ∀ δ ∈ Icc 0 a, g δ ≤ δ) :
    StrictMonoOn (fun δ => (1 - max 0 (min 1 ((δ - e) / e))) * g δ +
      max 0 (min 1 ((δ - e) / e)) * δ) (Icc 0 a) := by
  intro δ hδ δ' hδ' hlt
  have hm : max 0 (min 1 ((δ - e) / e)) ≤ max 0 (min 1 ((δ' - e) / e)) :=
    max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) he.le))
  have h0 : 0 ≤ max 0 (min 1 ((δ - e) / e)) := le_max_left _ _
  have h1 : max 0 (min 1 ((δ' - e) / e)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hg' := hg hδ hδ' hlt
  have hgd := hle δ hδ
  simp only
  generalize max 0 (min 1 ((δ - e) / e)) = a₁ at hm h0 ⊢
  generalize max 0 (min 1 ((δ' - e) / e)) = a₂ at hm h1 ⊢
  rcases (h0.trans hm).eq_or_lt with h | h
  · subst h
    rw [le_antisymm hm h0]
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hgd (sub_nonneg.2 hm),
      mul_le_mul_of_nonneg_left hg'.le (sub_nonneg.2 h1), mul_lt_mul_of_pos_left hlt h]

/-- **Straightening a solid torus given along rays.** -/
theorem exists_homeomorph_straighten {r : ℝ} (hr : 0 < r)
    {A : (Circle × Circle) × ℝ → Circle} {q : (Circle × Circle) × ℝ → ℂ}
    (hA : ContinuousOn A (univ ×ˢ Icc 0 r)) (hq : ContinuousOn q (univ ×ˢ Icc 0 r))
    (hq0 : ∀ p ∈ (univ : Set (Circle × Circle)) ×ˢ Icc 0 r, q p ≠ 0)
    (hinj : InjOn (fun p => (A p, p.2 • q p)) (univ ×ˢ Ioc 0 r))
    (hmono : ∀ x, StrictMonoOn (fun s => s * ‖q (x, s)‖) (Icc 0 r))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hσm : StrictMono σ)
    (hσp : ∀ θ, σ (θ + 2 * Real.pi) = σ θ + 2 * Real.pi) {Q : ℝ × ℝ → ℝ} (hQ : Continuous Q)
    (hQm : ∀ θ, StrictMono fun α => Q (θ, α))
    (hQ₁ : ∀ θ α, Q (θ, α + 2 * Real.pi) = Q (θ, α) + 2 * Real.pi) {k : ℤ}
    (hQ₂ : ∀ θ α, Q (θ + 2 * Real.pi, α) = Q (θ, α) + 2 * Real.pi * k)
    (hA0 : ∀ θ α, A ((Circle.exp θ, Circle.exp α), 0) = Circle.exp (σ θ))
    (hq00 : ∀ θ α, q ((Circle.exp θ, Circle.exp α), 0) =
      ‖q ((Circle.exp θ, Circle.exp α), 0)‖ • (Circle.exp (Q (θ, α)) : ℂ)) :
    ∃ (Ψ : Circle × ℂ ≃ₜ Circle × ℂ) (R c r' : ℝ), 0 < c ∧ 0 < r' ∧ r' ≤ r ∧
      (∀ y, R ≤ ‖y.2‖ → Ψ y = y) ∧
      ∀ x : Circle × Circle, ∀ s ∈ Icc 0 r',
        Ψ (A (x, s), s • q (x, s)) = (x.1, (c * s) • ((x.1 ^ k * x.2 : Circle) : ℂ)) := by
  obtain ⟨G, hG, hGinj, hG0, hG1⟩ := exists_twist_isotopy hσ hσm hσp hQ hQm hQ₁ hQ₂
  set S : Set ((Circle × Circle) × ℝ) := univ ×ˢ Icc 0 r with hS
  have hScpt : IsCompact S := isCompact_univ.prod isCompact_Icc
  let dir : (Circle × Circle) × ℝ → Circle := fun p => Circle.exp (q p).arg
  have hdircoe : ∀ p, q p = ‖q p‖ • (dir p : ℂ) := fun p => by
    simp [dir, Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have hdir : ContinuousOn dir S := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ((hq.norm.inv₀ fun p hp => norm_ne_zero_iff.2 (hq0 p hp)).smul hq).congr fun p hp => ?_
    show (dir p : ℂ) = ‖q p‖⁻¹ • q p
    conv_rhs => rw [hdircoe p]
    rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_norm, Circle.norm_coe, mul_one,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hq0 p hp)), one_smul]
  obtain ⟨p₀, hp₀, hmin⟩ :=
    hScpt.exists_isMinOn ⟨((1, 1), 0), trivial, left_mem_Icc.2 hr.le⟩ hq.norm
  set c := ‖q p₀‖
  have hc0 : 0 < c := norm_pos_iff.2 (hq0 _ hp₀)
  have hcle : ∀ p ∈ S, c ≤ ‖q p‖ := fun p hp => hmin hp
  set d := c * r with hd
  have hd0 : 0 < d := mul_pos hc0 hr
  obtain ⟨ρ, hρc, hρI, hρh, hρinv⟩ := exists_level_inverse hr.le hd0.le
    (h := fun p : (Circle × Circle) × ℝ => p.2 * ‖q p‖)
    (continuous_snd.continuousOn.mul hq.norm) hmono (fun x => by simp) fun x => by
      have := mul_le_mul_of_nonneg_left (hcle (x, r) ⟨trivial, right_mem_Icc.2 hr.le⟩) hr.le
      linarith
  simp only at hρh hρinv
  have hρ0 : ∀ x, ρ (x, 0) = 0 := fun x => by
    simpa using hρinv x 0 (left_mem_Icc.2 hr.le) (by simpa using hd0.le)
  have hρS : ∀ p : (Circle × Circle) × ℝ, (p.1, ρ p) ∈ S := fun p => ⟨trivial, hρI p⟩
  -- the torus maps at the levels
  let f : ℝ → Circle × Circle → Circle × Circle := fun δ x =>
    (A (x, ρ (x, δ)), dir (x, ρ (x, δ)))
  have hfc : Continuous fun p : ℝ × Circle × Circle => f p.1 p.2 := by
    have hin : Continuous fun p : ℝ × Circle × Circle => (p.2, ρ (p.2, p.1)) :=
      continuous_snd.prodMk (hρc.comp (continuous_snd.prodMk continuous_fst))
    exact (hA.comp_continuous hin fun p => hρS (p.2, p.1)).prodMk
      (hdir.comp_continuous hin fun p => hρS (p.2, p.1))
  have hf0 : ∀ x, f 0 x = G 1 x := fun x => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1
    obtain ⟨α, hα⟩ := Circle.exp_surjective x.2
    rw [show x = (Circle.exp θ, Circle.exp α) by rw [hθ, hα], hG1]
    simp only [f, hρ0, hA0]
    refine Prod.ext rfl (Subtype.ext ?_)
    exact smul_right_injective ℂ
      (norm_ne_zero_iff.2 (hq0 _ ⟨trivial, left_mem_Icc.2 hr.le⟩))
      ((hdircoe _).symm.trans (hq00 θ α))
  have hfinj : ∀ δ ∈ Icc 0 d, Function.Injective (f δ) := by
    intro δ hδ x x' he
    rcases hδ.1.eq_or_lt with h0 | h0
    · subst h0
      rw [hf0, hf0] at he
      exact hGinj 1 ⟨zero_le_one, le_rfl⟩ he
    · have hpos : ∀ z, 0 < ρ (z, δ) := fun z => by
        refine lt_of_le_of_ne (hρI _).1 fun h => ?_
        have := hρh z δ hδ
        rw [← h, zero_mul] at this
        exact h0.ne this
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      simp only [f] at h1 h2
      have hkey : ∀ z, ρ (z, δ) • q (z, ρ (z, δ)) = δ • (dir (z, ρ (z, δ)) : ℂ) := fun z => by
        conv_lhs => rw [hdircoe (z, ρ (z, δ)), smul_smul, hρh z δ hδ]
      exact congrArg Prod.fst (hinj (x₁ := (x, ρ (x, δ))) (x₂ := (x', ρ (x', δ)))
        ⟨trivial, hpos x, (hρI (x, δ)).2⟩ ⟨trivial, hpos x', (hρI (x', δ)).2⟩
        (Prod.ext h1 (by simp only [hkey, h2])))
  -- the levels pushed out, with the isotopy to the twist below
  let τ : ℝ → ℝ := fun δ => max 0 (min 1 ((δ - d / 3) / (d / 3)))
  let fam : ℝ → Circle × Circle → Circle × Circle := fun δ x =>
    if δ ≤ 2 * d / 3 then G (τ δ) x else f (max 0 (3 * (δ - 2 * d / 3))) x
  have hτ0 : ∀ δ, δ ≤ d / 3 → τ δ = 0 := fun δ hδ => max_eq_left
    ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hfam0 : ∀ δ x, δ ≤ d / 3 → fam δ x = G 0 x := fun δ x hδ => by
    simp only [fam, if_pos (hδ.trans (by linarith : d / 3 ≤ 2 * d / 3)), hτ0 δ hδ]
  have hfamc : Continuous fun p : ℝ × Circle × Circle => fam p.1 p.2 := by
    refine continuous_if_le continuous_fst continuous_const
      (hG.comp (((by fun_prop : Continuous τ).comp continuous_fst).prodMk
        continuous_snd)).continuousOn
      (hfc.comp ((((by fun_prop : Continuous fun δ : ℝ => max 0 (3 * (δ - 2 * d / 3)))).comp
        continuous_fst).prodMk continuous_snd)).continuousOn
      fun p hp => ?_
    have hτ1 : τ p.1 = 1 := by
      simp only [τ, hp]
      rw [show (2 * d / 3 - d / 3) / (d / 3) = 1 by field_simp; ring]
      simp
    simp only [hτ1]
    rw [show max 0 (3 * (p.1 - 2 * d / 3)) = 0 by simp [hp], hf0]
  have hfaminj : ∀ δ ∈ Icc 0 d, Function.Injective (fam δ) := by
    intro δ hδ
    by_cases h : δ ≤ 2 * d / 3
    · simp only [fam, if_pos h]
      exact hGinj _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · simp only [fam, if_neg h]
      exact hfinj _ ⟨le_max_left _ _, max_le hd0.le (by linarith [hδ.2])⟩
  -- the radial step
  let χ : ℝ → ℝ := fun δ => max 0 (min 1 ((δ - d / 9) / (d / 9)))
  let back : Circle × Circle → Circle × Circle := fun y => (y.1, y.1 ^ (-k) * y.2)
  let ℓ : (Circle × Circle) × ℝ → ℝ := fun p =>
    (1 - χ p.2) * (c * ρ (back p.1, p.2)) + χ p.2 * p.2
  have hχ0 : ∀ δ, δ ≤ d / 9 → χ δ = 0 := fun δ hδ => max_eq_left
    ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hχ1 : χ d = 1 := by
    simp only [χ]
    rw [min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one]
  have hℓc : Continuous ℓ := by fun_prop
  have hρle : ∀ x, ∀ δ ∈ Icc 0 d, c * ρ (x, δ) ≤ δ := fun x δ hδ => by
    have := mul_le_mul_of_nonneg_left (hcle _ (hρS (x, δ))) (hρI (x, δ)).1
    rw [hρh x δ hδ] at this
    linarith
  have hℓm : ∀ y, StrictMonoOn (fun δ => ℓ (y, δ)) (Icc 0 d) := fun y =>
    strictMonoOn_slide (e := d / 9) (g := fun δ => c * ρ (back y, δ)) (by positivity)
      (fun δ hδ δ' hδ' hlt => mul_lt_mul_of_pos_left
        (lt_of_not_ge fun hge => by
          have := (hmono (back y)).monotoneOn (hρI _) (hρI _) hge
          simp only [hρh _ δ hδ, hρh _ δ' hδ'] at this
          linarith) hc0)
      fun δ hδ => hρle _ δ hδ
  have hℓ0 : ∀ y, ℓ (y, 0) = 0 := fun y => by simp [ℓ, hρ0]
  have hℓd : ∀ y, ℓ (y, d) = d := fun y => by simp [ℓ, hχ1]
  have hℓbij : BijOn (fun p => (p.1, ℓ p)) ((univ : Set (Circle × Circle)) ×ˢ Icc 0 d)
      (univ ×ˢ Icc 0 d) := by
    refine ⟨fun p hp => ⟨trivial, ?_, ?_⟩, fun p hp q hq h => ?_, fun p hp => ?_⟩
    · exact (hℓ0 p.1).symm.le.trans ((hℓm p.1).monotoneOn (left_mem_Icc.2 hd0.le) hp.2 hp.2.1)
    · exact ((hℓm p.1).monotoneOn hp.2 (right_mem_Icc.2 hd0.le) hp.2.2).trans (hℓd p.1).le
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2
      refine Prod.ext h1 ((hℓm p.1).injOn hp.2 hq.2 ?_)
      rw [show ((p.1, q.2) : (Circle × Circle) × ℝ) = q from Prod.ext h1 rfl]
      exact h2
    · obtain ⟨δ, hδ, hδp⟩ := intermediate_value_Icc hd0.le (f := fun δ => ℓ (p.1, δ))
        (hℓc.comp (by fun_prop)).continuousOn (show p.2 ∈ Icc (ℓ (p.1, 0)) (ℓ (p.1, d)) from
          ⟨(hℓ0 _).le.trans hp.2.1, hp.2.2.trans (hℓd _).symm.le⟩)
      exact ⟨(p.1, δ), ⟨trivial, hδ⟩, Prod.ext rfl hδp⟩
  -- the three maps of the round solid torus
  have hσinj : Function.Injective fun z : Circle => (f 0 (z, 1)).1 := fun z z' h => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective z'
    simp only [f, hρ0, ← Circle.exp_zero, hA0] at h
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 h
    have hper : Function.Periodic (fun x => σ x - x) (2 * Real.pi) := fun x => by
      simp only [hσp]; ring
    have := (hper.int_mul i) θ'
    exact Circle.exp_eq_exp.2 ⟨i, hσm.injective (by linarith)⟩
  have hffix : ∀ x, (f 0 x).1 = (f 0 (x.1, 1)).1 := fun x => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1
    obtain ⟨α, hα⟩ := Circle.exp_surjective x.2
    rw [show x = (Circle.exp θ, Circle.exp α) by rw [hθ, hα]]
    simp only [f, hρ0, ← Circle.exp_zero, hA0]
  obtain ⟨E₁, hE₁⟩ := exists_homeomorph_polar (d := d)
    (F := fun p => (f p.2 p.1, p.2)) (by fun_prop)
    (bijOn_levels hfc hfinj) (fun p _ => Iff.rfl) hσinj hffix
  obtain ⟨E₂, hE₂⟩ := exists_homeomorph_polar (d := d)
    (F := fun p => (fam p.2 p.1, p.2)) (by fun_prop) (bijOn_levels hfamc hfaminj)
    (fun p _ => Iff.rfl) Function.injective_id fun x => by
      simp [hfam0 0 x (by linarith), hG0]
  obtain ⟨E₃, hE₃⟩ := exists_homeomorph_polar (d := d) (F := fun p => (p.1, ℓ p)) (by fun_prop)
    hℓbij (fun p hp => ⟨fun h => (hℓm p.1).injOn hp.2 (left_mem_Icc.2 hd0.le)
      (h.trans (hℓ0 p.1).symm), fun h => by
        rw [show p = (p.1, 0) from Prod.ext rfl h]; exact hℓ0 p.1⟩)
    Function.injective_id fun x => rfl
  have hmem : ∀ (x : Circle × Circle) {δ : ℝ}, δ ∈ Icc 0 d → ‖(polarPoint (x, δ)).2‖ ≤ d :=
    fun x δ hδ => (norm_polarPoint hδ.1).trans_le hδ.2
  have hstep : ∀ (x : Circle × Circle) (δ : ℝ) (hδ : δ ∈ Icc 0 d),
      ((E₁.symm.trans E₂).trans E₃) ⟨polarPoint (f δ x, δ), hmem _ hδ⟩ =
        E₃ ⟨polarPoint (fam δ x, δ), hmem _ hδ⟩ := by
    intro x δ hδ
    simp only [Homeomorph.trans_apply]
    rw [show E₁.symm ⟨polarPoint (f δ x, δ), hmem _ hδ⟩ = ⟨polarPoint (x, δ), hmem _ hδ⟩ from
      E₁.symm_apply_eq.2 (Subtype.ext (hE₁ x δ (hmem _ hδ) hδ).symm)]
    exact congrArg E₃ (Subtype.ext (hE₂ x δ _ hδ))
  obtain ⟨Ψ, hΨin, hΨout⟩ := exists_homeomorph_extend ((E₁.symm.trans E₂).trans E₃) fun y hy => by
    obtain ⟨u, hu⟩ := exists_polarPoint_eq y.1
    have hdI : d ∈ Icc 0 d := right_mem_Icc.2 hd0.le
    obtain ⟨x, hx⟩ := surjective_of_injective_torus
      (hfc.comp (continuous_const.prodMk continuous_id)) (hfinj d hdI) (y.1.1, u)
    have hy' : y = ⟨polarPoint (f d x, d), hmem _ hdI⟩ :=
      Subtype.ext (by rw [← hu, hy]; simp only [Function.comp_apply] at hx; exact hx ▸ rfl)
    rw [hy', hstep x d hdI]
    refine Subtype.ext ((hE₃ _ d _ hdI).trans ?_)
    rw [hℓd]
    simp only [fam, if_neg (show ¬ d ≤ 2 * d / 3 by linarith)]
    rw [show max 0 (3 * (d - 2 * d / 3)) = d by rw [max_eq_right] <;> linarith]
  obtain ⟨B, hB⟩ := hScpt.exists_bound_of_continuousOn hq.norm
  have hr'0 : 0 < min r (d / 9 / (|B| + 1)) := by positivity
  refine ⟨Ψ, d, c, _, hc0, hr'0, min_le_left _ _, hΨout, fun x s hs => ?_⟩
  have hsr : s ∈ Icc 0 r := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hsmall : s * ‖q (x, s)‖ ≤ d / 9 := by
    have hb : ‖q (x, s)‖ ≤ |B| + 1 := by
      have := hB (x, s) ⟨trivial, hsr⟩
      rw [norm_norm] at this
      linarith [le_abs_self B]
    calc s * ‖q (x, s)‖ ≤ d / 9 / (|B| + 1) * (|B| + 1) :=
          mul_le_mul (hs.2.trans (min_le_right _ _)) hb (norm_nonneg _) (by positivity)
      _ = d / 9 := div_mul_cancel₀ _ (by positivity)
  set δ := s * ‖q (x, s)‖
  have hδ : δ ∈ Icc 0 d := ⟨mul_nonneg hs.1 (norm_nonneg _), by linarith⟩
  have hρs : ρ (x, δ) = s := hρinv x s hsr hδ.2
  have hpt : polarPoint (f δ x, δ) = (A (x, s), s • q (x, s)) := by
    simp only [polarPoint, f, hρs]
    refine Prod.ext rfl ?_
    conv_rhs => rw [hdircoe (x, s), smul_smul]
  have hback : back (G 0 x) = x := by
    simp only [back, hG0, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [← hpt, hΨin ⟨_, hmem (f δ x) hδ⟩, hstep x δ hδ, hE₃ _ δ _ hδ,
    hfam0 δ x (by linarith)]
  simp only [polarPoint, ℓ, hχ0 δ hsmall]
  rw [hback, hρs, hG0]
  simp

end LowDimensionalTopology.Tower
