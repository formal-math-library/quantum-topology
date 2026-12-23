/-
Lifts of fibred tubes to a cover of the subgroup of a regular fibre.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tubes in a cover of the subgroup of the fibre

In a cover whose loops are the powers of a regular fibre, itself of infinite order, an open tube
of type `(p, q)` lifts as its `q`-fold unwrapping: the open sheets, on which the fibres are the
straight circles and through which every point of the cover goes.

## Main definitions

* `NormalSurfaces.SeifertClass.IsFibreCovering`: such a cover.
* `NormalSurfaces.SeifertClass.unwrap`: the unwrapping of a tube.
* `NormalSurfaces.SeifertClass.IsSheet`: its lifts.

## Main results

* `NormalSurfaces.SeifertClass.IsFibreCovering.exists_isSheet`: every point is on a sheet over any
  tube through its image.
* `NormalSurfaces.SeifertClass.IsFibreCovering.range_eq_of_mem`: two sheets over one tube that
  meet have one range.
-/

open Set Topology FundamentalGroup Manifold3
open scoped unitInterval

namespace NormalSurfaces.SeifertClass

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]

/-- A covering in which the loops are the powers of a regular fibre, this being of infinite
order. -/
structure IsFibreCovering (S : SeifertFibration M) (π : C(E, M)) : Prop where
  /-- It is a covering. -/
  isCoveringMap : IsCoveringMap π
  /-- The loops are the powers of the fibre. -/
  range_map : ∀ (e : E) (d : FundamentalGroup M (π e)), IsFibreClass S d →
    (FundamentalGroup.map π e).range = Subgroup.zpowers d
  /-- The fibre has infinite order. -/
  not_isOfFinOrder : ∀ (e : E) (d : FundamentalGroup M (π e)), IsFibreClass S d → ¬ IsOfFinOrder d

/-- The tube of type `(p, q)` unwrapped `q` times, with straight fibres. -/
noncomputable def unwrap (p : ℤ) (q : ℕ) (v : ℂ × Circle) : ℂ × Circle :=
  tubeAct p q v.2 (v.1, 1)

/-- A lift of an unwrapped tube. -/
structure IsSheet (S : SeifertFibration M) (π : C(E, M)) (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M)
    (Ψ : ℂ × Circle → E) : Prop where
  /-- It is over a tube. -/
  isTube : S.IsTube p q φ
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding Ψ
  /-- It lies over the unwrapped tube. -/
  map_eq : ∀ v, π (Ψ v) = φ (unwrap p q v)

variable {p : ℤ} {q : ℕ}

/-- The unwrapping is continuous. -/
@[fun_prop] theorem continuous_unwrap : Continuous (unwrap p q) :=
  continuous_tubeAct.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))

/-- The unwrapping is onto. -/
theorem unwrap_surjective (hq : q ≠ 0) : Function.Surjective (unwrap p q) := fun a => by
  obtain ⟨u, hu⟩ := exists_zpow_eq (Int.natCast_ne_zero.2 hq) a.2
  refine ⟨(((u ^ p : Circle) : ℂ)⁻¹ * a.1, u), Prod.ext ?_ ?_⟩
  · simp [unwrap, tubeAct, mul_inv_cancel_left₀ (zpow_ne_zero p (Circle.coe_ne_zero u))]
  · rw [← hu, zpow_natCast]
    simp [unwrap, tubeAct]

/-- The unwrapping is a local homeomorphism onto its image, open as a map. -/
theorem isOpenMap_unwrap (hq : q ≠ 0) : IsOpenMap (unwrap p q) :=
  isOpenMap_tubeAct_slice hq 1

/-- Turning the straight circle is the action of the tube. -/
theorem unwrap_mul (z : ℂ) (u θ : Circle) :
    unwrap p q (z, θ * u) = tubeAct p q θ (unwrap p q (z, u)) :=
  tubeAct_mul θ u (z, 1)

/-- Two points have one unwrapping exactly when a root of unity carries one to the other. -/
theorem exists_root_of_unwrap_eq {z z' : ℂ} {u u' : Circle}
    (h : unwrap p q (z', u') = unwrap p q (z, u)) :
    ∃ η : Circle, η ^ q = 1 ∧ z' = ((η ^ (-p) : Circle) : ℂ) * z ∧ u' = η * u := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  simp only [unwrap, tubeAct, mul_one] at h₁ h₂
  refine ⟨u' / u, by rw [div_pow, h₂, div_self'], ?_, (div_mul_cancel u' u).symm⟩
  rw [zpow_neg, div_zpow, inv_div, Circle.coe_div, div_mul_eq_mul_div, ← h₁,
    mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]

/-- A root of unity moves the points of the unwrapping along its point inverses. -/
theorem unwrap_root {η : Circle} (hη : η ^ q = 1) (v : ℂ × Circle) :
    unwrap p q (((η ^ (-p) : Circle) : ℂ) * v.1, η * v.2) = unwrap p q v := by
  refine Prod.ext ?_ ?_
  · simp only [unwrap, tubeAct, ← mul_assoc, ← Circle.coe_mul]
    congr 2
    rw [mul_zpow, zpow_neg, mul_comm (η ^ p), mul_inv_cancel_right]
  · simp [unwrap, tubeAct, mul_pow, hη]

/-- The power map with a constant in front has the degree of the power. -/
theorem degree_const_mul_zpow (c : Circle) (k : ℤ) :
    Circle.degree ⟨fun z : Circle => c * z ^ k, by fun_prop⟩ = k := by
  have h := Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle c) (ContinuousMap.id Circle) 1 k
  rw [Circle.degree_const, Circle.degree_id, mul_zero, zero_add, mul_one] at h
  exact (congrArg Circle.degree (ContinuousMap.ext fun z => by simp)).trans h

/-- The positive class of the circle is that of the loop once round. -/
theorem positiveGenerator_one :
    Circle.positiveGenerator 1 = circleClass (ContinuousMap.id Circle) :=
  (Circle.eq_positiveGenerator Circle.fundamentalGroupEquiv_circleClass_id).symm

namespace IsFibreCovering

variable {S : SeifertFibration M} {π : C(E, M)} (hπ : IsFibreCovering S π)
  {φ : ℂ × Circle → M}
include hπ

/-- **A loop of a tube lifts to a closed path exactly when the multiplicity divides its
degree.** -/
theorem lift_closed_iff (h : S.IsTube p q φ) (f : C(Circle, ℂ × Circle)) (Γ : C(I, E))
    (hΓ : ∀ t : I, π (Γ t) = φ (f (Circle.exp (2 * Real.pi * (t : ℝ))))) :
    Γ 1 = Γ 0 ↔ (q : ℤ) ∣ Circle.degree (ContinuousMap.snd.comp f) := by
  set k := Circle.degree (ContinuousMap.snd.comp f)
  have hx : φ (f 1) = π (Γ 0) := by rw [hΓ]; simp
  set t' := mapOfEq (tubeMap h) hx (turn (f 1))
  have hd : IsFibreClass S (t' ^ q) := ⟨p, q, φ, h, f 1, hx, Or.inl (map_pow _ _ _).symm⟩
  -- the class of the loop
  have hc : mapOfEq ((tubeMap h).comp f) hx (Circle.positiveGenerator 1) = t' ^ k := by
    refine (mapOfEq_mapOfEq (tubeMap h) f (rfl : f 1 = f 1) hx _).symm.trans ?_
    rw [mapOfEq_positiveGenerator, map_zpow]
  have hclass : mapOfEq ((tubeMap h).comp f) hx (Circle.positiveGenerator 1) = fromPath
      (Path.Homotopic.Quotient.mk
        { toFun := fun t : I => π (Γ t)
          source' := rfl
          target' := by rw [hΓ, hΓ]; simp : Path (π (Γ 0)) (π (Γ 0)) }) := by
    rw [positiveGenerator_one]
    refine (mapOfEq_apply _ hx _).trans ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact (hΓ t).symm
  -- closed lifts are the classes of the loops of the cover
  have key : Γ 1 = Γ 0 ↔ t' ^ k ∈ (FundamentalGroup.map π (Γ 0)).range := by
    rw [← hc, hclass]
    constructor
    · intro h1
      exact ⟨fromPath (Path.Homotopic.Quotient.mk ⟨Γ, rfl, h1⟩), rfl⟩
    · rintro ⟨g, hg⟩
      obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
      have h2 := congrArg Subtype.val
        (congrArg (fun c => hπ.isCoveringMap.monodromy c ⟨Γ 0, rfl⟩) hg)
      have h3 := congrArg Subtype.val
        (hπ.isCoveringMap.monodromy_map (Path.Homotopic.Quotient.mk δ))
      have h4 : Γ = hπ.isCoveringMap.liftPath
          ⟨fun t => π (Γ t), π.continuous.comp Γ.continuous⟩ (Γ 0) rfl :=
        (hπ.isCoveringMap.eq_liftPath_iff' rfl).2 ⟨rfl, rfl⟩
      refine (congrArg (fun F : C(I, E) => F 1) h4).trans ?_
      exact h2.symm.trans h3
  rw [key, hπ.range_map _ _ hd]
  constructor
  · rintro ⟨m, hm⟩
    beta_reduce at hm
    rw [← zpow_natCast, ← zpow_mul] at hm
    have hinf : ¬ IsOfFinOrder t' := fun hf => hπ.not_isOfFinOrder _ _ hd hf.pow
    exact ⟨m, (injective_zpow_iff_not_isOfFinOrder.2 hinf hm).symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm, zpow_mul, zpow_natCast]⟩

/-- A lift of an unwrapped tube takes one root of unity to one point at most. -/
theorem root_eq_one (h : S.IsTube p q φ) {Ψ : ℂ × Circle → E} (hc : Continuous Ψ)
    (hΨ : ∀ v, π (Ψ v) = φ (unwrap p q v)) {η : Circle} (hη : η ^ q = 1) {v : ℂ × Circle}
    (hv : Ψ (((η ^ (-p) : Circle) : ℂ) * v.1, η * v.2) = Ψ v) : η = 1 := by
  let R : ℂ × Circle → ℂ × Circle := fun v => (((η ^ (-p) : Circle) : ℂ) * v.1, η * v.2)
  have hall : Ψ ∘ R = Ψ := hπ.isCoveringMap.eq_of_comp_eq (hc.comp (by fun_prop)) hc
    (funext fun w => by simp only [Function.comp_apply, R, hΨ, unwrap_root hη]) v hv
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective η
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (q : ℝ) * θ = j * (2 * Real.pi) := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, Circle.exp_eq_one] at hη
    exact hη
  -- along the core the turn by `θ` is closed
  let f : C(Circle, ℂ × Circle) := ⟨fun z => (0, z ^ j), by fun_prop⟩
  let Γ : C(I, E) := ⟨fun t => Ψ (0, Circle.exp (θ * (t : ℝ))), hc.comp (by fun_prop)⟩
  have h1 : Γ 1 = Γ 0 := by simpa [R, Γ] using congrFun hall (0, 1)
  have hk := (hπ.lift_closed_iff h f Γ fun t => ?_).1 h1
  · rw [show ContinuousMap.snd.comp f = ⟨fun z : Circle => z ^ j, continuous_zpow j⟩ from rfl,
      Circle.degree_zpow] at hk
    obtain ⟨m, rfl⟩ := hk
    rw [Circle.exp_eq_one]
    refine ⟨m, mul_left_cancel₀ (Nat.cast_ne_zero.2 h.ne_zero : (q : ℝ) ≠ 0) ?_⟩
    rw [hj]
    push_cast
    ring
  · simp only [Γ, f, ContinuousMap.coe_mk, hΨ]
    refine congrArg φ (Prod.ext (by simp [unwrap, tubeAct]) ?_)
    simp only [unwrap, tubeAct, mul_one, ← Circle.exp_nsmul, ← Circle.exp_zsmul, nsmul_eq_mul,
      zsmul_eq_mul]
    rw [← mul_assoc, hj]
    ring_nf

/-- An unwrapped tube lifts through every point over one of its points. -/
theorem exists_continuous_lift (h : S.IsTube p q φ) (v₀ : ℂ × Circle) (e : E)
    (he : π e = φ (unwrap p q v₀)) :
    ∃ Ψ : ℂ × Circle → E, Continuous Ψ ∧ Ψ v₀ = e ∧ ∀ v, π (Ψ v) = φ (unwrap p q v) := by
  obtain ⟨s₀, hs₀⟩ := Circle.exp_surjective v₀.2
  let cov : ℂ × ℝ → ℂ × Circle := fun x => (x.1, Circle.exp x.2)
  have hcov : IsOpenQuotientMap cov := IsOpenQuotientMap.id.prodMap
    ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := hπ.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨φ ∘ unwrap p q ∘ cov, h.isOpenEmbedding.continuous.comp
      (continuous_unwrap.comp hcov.continuous)⟩ (v₀.1, s₀) e (by simp [cov, hs₀, he])
  have hLv : ∀ x, π (L x) = φ (unwrap p q (cov x)) := fun x => congrFun hL x
  have hper : ∀ z : ℂ, Function.Periodic (fun s => L (z, s)) (2 * Real.pi) := by
    intro z s
    let f : C(Circle, ℂ × Circle) := ⟨fun θ => unwrap p q (z, Circle.exp s * θ), by fun_prop⟩
    let Γ : C(I, E) := ⟨fun t => L (z, s + 2 * Real.pi * (t : ℝ)), by fun_prop⟩
    have hdeg : Circle.degree (ContinuousMap.snd.comp f) = q := by
      refine Eq.trans (congrArg Circle.degree (ContinuousMap.ext fun θ => ?_))
        (degree_const_mul_zpow (Circle.exp s ^ q) q)
      simp [f, unwrap, tubeAct, mul_pow]
    have h1 := (hπ.lift_closed_iff h f Γ fun t => by
      simp [Γ, f, hLv, cov, Circle.exp_add]).2 (hdeg ▸ dvd_rfl)
    simpa [Γ] using h1
  let Ψ : ℂ × Circle → E := fun v => L (v.1, (v.2 : ℂ).arg)
  have hΨL : ∀ x, Ψ (cov x) = L x := fun ⟨z, s⟩ => by
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
    show L (z, ((Circle.exp s : Circle) : ℂ).arg) = L (z, s)
    rw [hj]
    exact (hper z).int_mul j s
  refine ⟨Ψ, ?_, ?_, fun v => ?_⟩
  · rw [← hcov.continuous_comp_iff, show Ψ ∘ cov = L from funext hΨL]
    exact L.continuous
  · rw [show v₀ = cov (v₀.1, s₀) from Prod.ext rfl hs₀.symm, hΨL, hL₀]
  · obtain ⟨x, rfl⟩ := hcov.surjective v
    rw [hΨL, hLv]

/-- A continuous lift of an unwrapped tube is a sheet. -/
theorem isSheet_of_continuous (h : S.IsTube p q φ) {Ψ : ℂ × Circle → E} (hc : Continuous Ψ)
    (hΨ : ∀ v, π (Ψ v) = φ (unwrap p q v)) : IsSheet S π p q φ Ψ := by
  have hinj : Function.Injective Ψ := fun ⟨z, u⟩ ⟨z', u'⟩ he => by
    obtain ⟨η, hη, rfl, rfl⟩ := exists_root_of_unwrap_eq (z := z) (u := u) (z' := z') (u' := u')
      (h.isOpenEmbedding.injective
      (by rw [← hΨ (z', u'), ← hΨ (z, u), he]))
    obtain rfl := hπ.root_eq_one h hc hΨ hη (v := (z, u)) he.symm
    simp
  refine ⟨h, .of_continuous_injective_isOpenMap hc hinj fun W hW => ?_, hΨ⟩
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  -- near `Ψ v` the covering is injective
  obtain ⟨e, hev, he⟩ := hπ.isCoveringMap.isLocalHomeomorph (Ψ v)
  have hopen : IsOpen (φ '' (unwrap p q '' (W ∩ Ψ ⁻¹' e.source))) :=
    h.isOpenEmbedding.isOpenMap _ (isOpenMap_unwrap h.ne_zero _
      (hW.inter (e.open_source.preimage hc)))
  refine Filter.mem_of_superset ((e.open_source.inter (hopen.preimage π.continuous)).mem_nhds
    ⟨hev, _, ⟨v, ⟨hv, hev⟩, rfl⟩, (hΨ v).symm⟩) ?_
  rintro x ⟨hx, _, ⟨w, ⟨hw, hwe⟩, rfl⟩, hxw⟩
  exact ⟨w, hw, e.injOn hwe hx (by rw [← he, hΨ, hxw])⟩

/-- **Sheets.** Over every tube through its image there is a sheet through a point of the
cover. -/
theorem exists_isSheet (h : S.IsTube p q φ) {e : E} (he : π e ∈ range φ) :
    ∃ Ψ, IsSheet S π p q φ Ψ ∧ e ∈ range Ψ := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨v, rfl⟩ := unwrap_surjective (p := p) h.ne_zero a
  obtain ⟨Ψ, hc, hv, hΨ⟩ := hπ.exists_continuous_lift h v e ha.symm
  exact ⟨Ψ, hπ.isSheet_of_continuous h hc hΨ, v, hv⟩

/-- Two sheets over one tube that meet have one range. -/
theorem range_eq_of_mem {Ψ Ψ' : ℂ × Circle → E} (hΨ : IsSheet S π p q φ Ψ)
    (hΨ' : IsSheet S π p q φ Ψ') {e : E} (he : e ∈ range Ψ) (he' : e ∈ range Ψ') :
    range Ψ = range Ψ' := by
  obtain ⟨⟨z, u⟩, rfl⟩ := he
  obtain ⟨⟨z', u'⟩, he'⟩ := he'
  obtain ⟨η, hη, rfl, rfl⟩ := exists_root_of_unwrap_eq (z := z) (u := u) (z' := z') (u' := u')
    (hΨ.isTube.isOpenEmbedding.injective
    (by rw [← hΨ'.map_eq (z', u'), ← hΨ.map_eq (z, u), he']))
  let R : ℂ × Circle → ℂ × Circle := fun v => (((η ^ (-p) : Circle) : ℂ) * v.1, η * v.2)
  have hR : Function.Surjective R := fun v =>
    ⟨(((η ^ p : Circle) : ℂ) * v.1, η⁻¹ * v.2), Prod.ext (by
      simp only [R, ← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Circle.coe_one, one_mul]) (by simp [R])⟩
  have hall : Ψ' ∘ R = Ψ := hπ.isCoveringMap.eq_of_comp_eq
    (hΨ'.isOpenEmbedding.continuous.comp (by fun_prop)) hΨ.isOpenEmbedding.continuous
    (funext fun v => by
      simp only [Function.comp_apply, R, hΨ.map_eq, hΨ'.map_eq, unwrap_root hη]) (z, u) he'
  rw [← hall, hR.range_comp]

end IsFibreCovering

end NormalSurfaces.SeifertClass
