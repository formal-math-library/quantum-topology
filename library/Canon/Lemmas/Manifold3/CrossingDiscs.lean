/-
Circles that bound discs on the boundary of a solid torus.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic

/-!
# Circles that bound discs on the boundary of a solid torus

Two circles on the boundary of a solid torus that cross once do not both bound discs in it: the
boundary off a disc is then a torus with one hole, on which the coordinate along the solid torus has
a continuous angle, while a longitude has none.

If two solid tori with such a boundary fill a simply connected space, parallel circles of the torus
do not bound discs on its two sides: else powers of the two coordinates fit together to a map to the
circle that winds along the circles crossing them.

## Main results

* `Manifold3.SolidTorus.exists_angle`, `Manifold3.SolidTorus.exists_angle_on_disc`,
  `Manifold3.SolidTorus.angle_sub_eq`: angles of maps to the circle.
* `Manifold3.SolidTorus.exists_angle_on_boundary`, `Manifold3.SolidTorus.periodic_of_disc`: the
  angle of the coordinate on the boundary.
* `Manifold3.SolidTorus.not_both_bound`: two crossing circles do not both bound.
* `Manifold3.SolidTorus.not_parallel`: parallel circles do not bound on different sides.
-/

open Set Topology Filter
open scoped Real

namespace Manifold3.SolidTorus

/-- A map from a simply connected space to the circle has a continuous angle. -/
theorem exists_angle {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → Circle} (hf : Continuous f) :
    ∃ L : A → ℝ, Continuous L ∧ ∀ x, Circle.exp (L x) = f x := by
  obtain ⟨x₀⟩ : Nonempty A := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ x₀ (f x₀ : ℂ).arg (Circle.exp_arg _)
  exact ⟨L, L.continuous, fun x => congrFun hL x⟩

/-- On an embedded disc a map to the circle has a continuous angle. -/
theorem exists_angle_on_disc {Y : Type*} [TopologicalSpace Y] {g : Y → Circle}
    {F : Metric.closedBall (0 : ℂ) 1 → Y} (hF : IsEmbedding F) (hg : ContinuousOn g (range F)) :
    ∃ L : Y → ℝ, ContinuousOn L (range F) ∧ ∀ y ∈ range F, Circle.exp (L y) = g y := by
  have hc := convex_closedBall (0 : ℂ) 1
  have := hc.contractibleSpace ⟨0, by simp⟩
  have := hc.locallyPathConnectedSpace
  obtain ⟨L, hL, hLg⟩ := exists_angle (hg.comp_continuous hF.continuous mem_range_self)
  refine ⟨Function.extend F L 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hL.comp hF.toHomeomorph.symm.continuous).congr fun y => ?_
    obtain ⟨z, rfl⟩ := hF.toHomeomorph.surjective y
    exact (congrArg L (hF.toHomeomorph.symm_apply_apply z)).trans
      (hF.injective.extend_apply L 0 z).symm
  · rintro _ ⟨z, rfl⟩
    rw [hF.injective.extend_apply]
    exact hLg z

/-- Two continuous angles of one map on a connected set change by the same amount. -/
theorem angle_sub_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {a b : X → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (h : ∀ x ∈ s, Circle.exp (a x) = Circle.exp (b x)) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    a y - a x = b y - b x := by
  have h1 : Circle.exp (a x - b x) = 1 := by rw [Circle.exp_sub, h x hx, div_self']
  have h2 := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (g₂ := fun z => b z + (a x - b x)) hs ha
    (hb.add continuousOn_const) (fun z hz => by simp [Circle.exp_add, h1, h z hz]) hx
    (add_sub_cancel _ _).symm hy
  linarith

/-- A compact space without a point, embedded in a space as the complement of a closed set: the map
back, with the closed set going to the point, is continuous. -/
theorem continuous_collapse {T M : Type*} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace M]
    [T2Space M] {p : T} {j : ({p}ᶜ : Set T) → M} (hj : IsOpenEmbedding j) :
    Continuous (Function.extend j (fun x => (x : T)) fun _ => p) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range j
  · obtain ⟨x, rfl⟩ := hy
    refine hj.continuousAt_iff.1 ?_
    rw [Function.extend_comp hj.injective]
    exact continuous_subtype_val.continuousAt
  · intro U hU
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
    rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy ⟨x, hx⟩] at hpV
    have hs : Vᶜ ⊆ ({p}ᶜ : Set T) := fun x hx h => hx (mem_singleton_iff.1 h ▸ hpV)
    have hK : IsCompact (j '' (Subtype.val ⁻¹' Vᶜ)) := by
      refine (Subtype.isCompact_iff.2 ?_).image hj.continuous
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hs]
      exact hV.isClosed_compl.isCompact
    rw [mem_map]
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)]
      with z hz
    by_cases hz' : z ∈ range j
    · obtain ⟨x, rfl⟩ := hz'
      rw [mem_preimage, hj.injective.extend_apply]
      exact hVU (not_not.1 fun h => hz ⟨x, h, rfl⟩)
    · rw [mem_preimage, Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hz' ⟨x, hx⟩]
      exact hVU hpV

/-- The boundary of a solid torus is the union of a disc and a torus of two angles with one hole.
The coordinate along the solid torus, turned back to one on the disc, has a continuous angle on the
plane of the two angles, and this is not periodic in both. -/
theorem exists_angle_on_boundary {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {B D : Set Y} (f : B ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) {p : Circle × Circle}
    {e : Circle × Circle → Y} (he : IsEmbedding (({p}ᶜ : Set (Circle × Circle)).domRestrict e))
    {F₀ : Metric.closedBall (0 : ℂ) 1 → Y} (hF₀ : IsEmbedding F₀) (hD : range F₀ = D) (hDB : D ⊆ B)
    (heB : ∀ q ≠ p, e q ∈ B ∧ e q ∉ D)
    (hf : ∀ y : B, (y : Y) ∈ e '' {p}ᶜ ∪ D ↔ ‖((f y).1 : ℂ)‖ = 1) :
    ∃ (V : Y → Circle) (g : Circle × Circle → Circle) (L : ℝ × ℝ → ℝ), ContinuousOn V B ∧
      (∀ y ∈ D, V y = 1) ∧ g p = 1 ∧ (∀ q ≠ p, g q = V (e q)) ∧ Continuous L ∧
      (∀ v, Circle.exp (L v) = g (Circle.exp v.1, Circle.exp v.2)) ∧
      ¬ (Function.Periodic L (2 * π, 0) ∧ Function.Periodic L (0, 2 * π)) := by
  classical
  -- the coordinate along the solid torus
  let W : Y → Circle := fun y => if h : y ∈ B then (f ⟨y, h⟩).2 else 1
  have hWf : ∀ y : B, W y = (f y).2 := fun y => dif_pos y.2
  have hW : ContinuousOn W B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_snd.comp f.continuous).congr fun y => (hWf y).symm
  -- turned back to one on the disc
  subst hD
  have hDc : IsClosed (range F₀) := (isCompact_range hF₀.continuous).isClosed
  obtain ⟨δ, hδ, hδW⟩ := exists_angle_on_disc hF₀ (hW.mono hDB)
  obtain ⟨η, hη⟩ := ContinuousMap.exists_restrict_eq hDc
    ⟨(range F₀).domRestrict δ, continuousOn_iff_continuous_domRestrict.1 hδ⟩
  let V : Y → Circle := fun y => W y * Circle.exp (-η y)
  have hV : ContinuousOn V B :=
    hW.mul (Circle.exp.continuous.comp η.continuous.neg).continuousOn
  have hV1 : ∀ y ∈ range F₀, V y = 1 := fun y hy => by
    have h : η y = δ y := congrArg (fun k : C(range F₀, ℝ) => k ⟨y, hy⟩) hη
    rw [show V y = W y * Circle.exp (-η y) from rfl, ← hδW y hy, h, ← Circle.exp_add,
      add_neg_cancel, Circle.exp_zero]
  -- the boundary, with the disc collapsed, is the torus
  let M : Set Y := e '' {p}ᶜ ∪ range F₀
  have hMB : M ⊆ B := by
    rintro y (⟨q, hq, rfl⟩ | hy)
    exacts [(heB q hq).1, hDB hy]
  have hM : CompactSpace M := by
    have h : M = (fun w => (f.symm w : Y)) '' {w | ‖(w.1 : ℂ)‖ = 1} := by
      ext y
      constructor
      · intro hy
        exact ⟨f ⟨y, hMB hy⟩, (hf ⟨y, hMB hy⟩).1 hy, by simp⟩
      · rintro ⟨w, hw, rfl⟩
        exact (hf _).2 (by simpa using hw)
    refine isCompact_iff_compactSpace.1 (h ▸ (IsClosed.isCompact ?_).image
      (continuous_subtype_val.comp f.symm.continuous))
    exact isClosed_eq (by fun_prop) continuous_const
  let j : ({p}ᶜ : Set (Circle × Circle)) → M := fun x => ⟨e x, Or.inl ⟨x, x.2, rfl⟩⟩
  have hjr : ∀ y : M, y ∈ range j ↔ (y : Y) ∉ range F₀ := by
    rintro ⟨y, hy⟩
    constructor
    · rintro ⟨x, hx⟩
      exact congrArg Subtype.val hx ▸ (heB x x.2).2
    · intro h
      obtain ⟨q, hq, rfl⟩ := hy.resolve_right h
      exact ⟨⟨q, hq⟩, rfl⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨he.codRestrict M _, ?_⟩
    rw [show range j = (Subtype.val ⁻¹' range F₀)ᶜ from ext hjr]
    exact (hDc.preimage continuous_subtype_val).isOpen_compl
  let c : M → Circle × Circle := Function.extend j (fun x => (x : Circle × Circle)) fun _ => p
  have hc : Continuous c := continuous_collapse hj
  let g : Circle × Circle → Circle := fun q => if q = p then 1 else V (e q)
  have hcj : ∀ x, c (j x) = x := fun x => hj.injective.extend_apply _ _ x
  have hcD : ∀ y : M, (y : Y) ∈ range F₀ → c y = p := fun y hy =>
    Function.extend_apply' _ _ _ fun h => (hjr y).1 h hy
  have hgc : ∀ y : M, g (c y) = V y := fun y => by
    by_cases hy : (y : Y) ∈ range F₀
    · rw [hcD y hy, hV1 _ hy]
      exact if_pos rfl
    · obtain ⟨x, rfl⟩ := (hjr y).2 hy
      rw [hcj]
      exact if_neg x.2
  have hg : Continuous g := by
    have hsurj : Function.Surjective c := fun q => by
      by_cases hq : q = p
      · exact ⟨⟨F₀ ⟨0, by simp⟩, Or.inr (mem_range_self _)⟩, hq ▸ hcD _ (mem_range_self _)⟩
      · exact ⟨_, hcj ⟨q, hq⟩⟩
    refine (hc.isClosedMap.isQuotientMap hc hsurj).continuous_iff.2 ?_
    exact (continuousOn_iff_continuous_domRestrict.1 (hV.mono hMB)).congr fun y => (hgc y).symm
  -- its angle on the plane of the two angles
  let E : ℝ × ℝ → Circle × Circle := fun v => (Circle.exp v.1, Circle.exp v.2)
  have hE : Continuous E := (Circle.exp.continuous.comp continuous_fst).prodMk
    (Circle.exp.continuous.comp continuous_snd)
  obtain ⟨L, hL, hLg⟩ := exists_angle (hg.comp hE)
  refine ⟨V, g, L, hV, hV1, if_pos rfl, fun q hq => if_neg hq, hL, hLg, fun ⟨hP1, hP2⟩ => ?_⟩
  -- but a longitude has none
  let κ : ℝ → M := fun t => ⟨f.symm (⟨1, by simp⟩, Circle.exp t), (hf _).2 (by simp)⟩
  have hκ : Continuous κ := Continuous.subtype_mk (continuous_subtype_val.comp
    (f.symm.continuous.comp (continuous_const.prodMk Circle.exp.continuous))) _
  have hκ2 : κ (2 * π) = κ 0 := by simp [κ]
  obtain ⟨a, ha, hae⟩ := exists_angle (continuous_fst.comp (hc.comp hκ))
  obtain ⟨b, hb, hbe⟩ := exists_angle (continuous_snd.comp (hc.comp hκ))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hae (2 * π)).trans
    ((congrArg (fun y => (c y).1) hκ2).trans (hae 0).symm))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hbe (2 * π)).trans
    ((congrArg (fun y => (c y).2) hκ2).trans (hbe 0).symm))
  have h1 := angle_sub_eq isPreconnected_univ (a := fun t => L (a t, b t))
    (b := fun t => t + -η (κ t)) (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (fun t _ => by
      rw [hLg, Function.comp_apply, show E (a t, b t) = c (κ t) from Prod.ext (hae t) (hbe t), hgc,
        Circle.exp_add]
      refine congrArg (· * _) ((hWf _).trans ?_)
      simp) (mem_univ 0) (mem_univ (2 * π))
  have h2 := ((hP1.zsmul m).add_period (hP2.zsmul n)) (a 0, b 0)
  have h3 : ((a 0, b 0) + (m • (2 * π, (0 : ℝ)) + n • ((0 : ℝ), 2 * π)) : ℝ × ℝ) =
      (a (2 * π), b (2 * π)) := by
    simp [hm, hn]
  rw [h3] at h2
  simp only [h2, hκ2, sub_self] at h1
  linarith [Real.pi_pos]

/-- If a circle of the torus bounds a disc in the solid torus, the angle of the coordinate along the
solid torus is periodic in its direction. -/
theorem periodic_of_disc {Y : Type*} [TopologicalSpace Y] {B : Set Y} {p : Circle × Circle}
    {e : Circle × Circle → Y} (he : IsEmbedding (({p}ᶜ : Set (Circle × Circle)).domRestrict e))
    {V : Y → Circle} (hV : ContinuousOn V B) {g : Circle × Circle → Circle}
    (hg : ∀ q ≠ p, g q = V (e q)) {L : ℝ × ℝ → ℝ} (hL : Continuous L)
    (hLg : ∀ v, Circle.exp (L v) = g (Circle.exp v.1, Circle.exp v.2))
    {F : Metric.closedBall (0 : ℂ) 1 → Y} (hF : IsEmbedding F) (hFB : range F ⊆ B) {v₀ w : ℝ × ℝ}
    (hw : Circle.exp w.1 = 1 ∧ Circle.exp w.2 = 1)
    (hu : ∀ t : ℝ, (Circle.exp (v₀ + t • w).1, Circle.exp (v₀ + t • w).2) ≠ p ∧
      e (Circle.exp (v₀ + t • w).1, Circle.exp (v₀ + t • w).2) ∈ range F) :
    Function.Periodic L w := by
  obtain ⟨A, hA, hAV⟩ := exists_angle_on_disc hF (hV.mono hFB)
  have hE : Continuous fun t : ℝ =>
      ((Circle.exp (v₀ + t • w).1, Circle.exp (v₀ + t • w).2) : Circle × Circle) := by fun_prop
  have hcont := he.continuous.comp (hE.subtype_mk fun t => (hu t).1)
  have h1 := angle_sub_eq isPreconnected_univ (a := fun t : ℝ => L (v₀ + t • w))
    (b := fun t => A (e (Circle.exp (v₀ + t • w).1, Circle.exp (v₀ + t • w).2)))
    (Continuous.continuousOn (by fun_prop))
    (hA.comp_continuous hcont fun t => (hu t).2).continuousOn (fun t _ => by
      rw [hLg, hAV _ (hu t).2, hg _ (hu t).1]) (mem_univ 0) (mem_univ 1)
  have h2 : ∀ v v', L (v + w) - L v = L (v' + w) - L v' := fun v v' => by
    have h := angle_sub_eq isPreconnected_univ (a := fun v => L (v + w)) (b := L)
      (Continuous.continuousOn (by fun_prop)) hL.continuousOn (fun v _ => by
        rw [hLg, hLg, Prod.fst_add, Prod.snd_add, Circle.exp_add, Circle.exp_add, hw.1, hw.2,
          mul_one, mul_one]) (mem_univ v') (mem_univ v)
    linarith
  intro v
  have h3 := h2 v v₀
  simp only [one_smul, zero_smul, add_zero, Prod.fst_add, Prod.snd_add, Circle.exp_add, hw.1, hw.2,
    mul_one, sub_self] at h1
  linarith

/-- The boundary of a solid torus is the union of a disc and a torus of two angles with one hole.
Then the two circles of the torus do not both bound discs in the solid torus. -/
theorem not_both_bound {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {B D : Set Y}
    (f : B ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) {p : Circle × Circle} (hp : p.1 ≠ 1 ∧ p.2 ≠ 1)
    {e : Circle × Circle → Y} (he : IsEmbedding (({p}ᶜ : Set (Circle × Circle)).domRestrict e))
    {F₀ : Metric.closedBall (0 : ℂ) 1 → Y} (hF₀ : IsEmbedding F₀) (hD : range F₀ = D) (hDB : D ⊆ B)
    (heB : ∀ q ≠ p, e q ∈ B ∧ e q ∉ D) (hf : ∀ y : B, (y : Y) ∈ e '' {p}ᶜ ∪ D ↔ ‖((f y).1 : ℂ)‖ = 1)
    {F G : Metric.closedBall (0 : ℂ) 1 → Y} (hF : IsEmbedding F) (hFB : range F ⊆ B)
    (hFe : e '' {q | q.1 = 1} ⊆ range F) (hG : IsEmbedding G) (hGB : range G ⊆ B)
    (hGe : e '' {q | q.2 = 1} ⊆ range G) : False := by
  obtain ⟨V, g, L, hV, -, -, hg, hL, hLg, hP⟩ :=
    exists_angle_on_boundary f he hF₀ hD hDB heB hf
  exact hP ⟨periodic_of_disc he hV hg hL hLg hG hGB (v₀ := 0) (by simp) fun t =>
      have h : Circle.exp ((0 : ℝ × ℝ) + t • (2 * π, 0)).2 = 1 := by simp
      ⟨fun h' => hp.2 (h' ▸ h), hGe ⟨_, h, rfl⟩⟩,
    periodic_of_disc he hV hg hL hLg hF hFB (v₀ := 0) (by simp) fun t =>
      have h : Circle.exp ((0 : ℝ × ℝ) + t • (0, 2 * π)).1 = 1 := by simp
      ⟨fun h' => hp.1 (h' ▸ h), hFe ⟨_, h, rfl⟩⟩⟩

/-- The angle changes by a multiple of a full turn along each circle of the torus. -/
theorem exists_winding {L : ℝ × ℝ → ℝ} (hL : Continuous L) {g : Circle × Circle → Circle}
    (hLg : ∀ v, Circle.exp (L v) = g (Circle.exp v.1, Circle.exp v.2)) {w : ℝ × ℝ}
    (hw : Circle.exp w.1 = 1 ∧ Circle.exp w.2 = 1) :
    ∃ n : ℤ, ∀ v, L (v + w) = L v + n * (2 * π) := by
  have h : ∀ v, Circle.exp (L (v + w)) = Circle.exp (L v) := fun v => by
    rw [hLg, hLg, Prod.fst_add, Prod.snd_add, Circle.exp_add, Circle.exp_add, hw.1, hw.2,
      mul_one, mul_one]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h 0)
  refine ⟨n, fun v => ?_⟩
  have := angle_sub_eq isPreconnected_univ (a := fun v => L (v + w)) (b := L)
    (Continuous.continuousOn (by fun_prop)) hL.continuousOn (fun v _ => h v)
    (mem_univ 0) (mem_univ v)
  linarith

/-- Let two solid tori fill a simply connected space, the boundary of each being the union of a disc
and of one torus of two angles with a hole. Then two parallel circles of the torus do not bound
discs on different sides. -/
theorem not_parallel {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {B D : Fin 2 → Set Y}
    {p : Circle × Circle} {e : Circle × Circle → Y}
    (he : IsEmbedding (({p}ᶜ : Set (Circle × Circle)).domRestrict e))
    (hD : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧ range F = D i)
    (hDB : ∀ i, D i ⊆ B i) (heD : ∀ i, ∀ q ≠ p, e q ∉ D i)
    (hf : ∀ i, ∃ f : B i ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle, ∀ y : B i,
      (y : Y) ∈ e '' {p}ᶜ ∪ D i ↔ ‖((f y).1 : ℂ)‖ = 1)
    (hB : B 0 ∪ B 1 = univ) (hS : B 0 ∩ B 1 = e '' {p}ᶜ ∪ D 0 ∩ D 1) {a : Fin 2 → Circle}
    (ha : ∀ i, p.2 ≠ a i) (hF : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧
      range F ⊆ B i ∧ e '' {q | q.2 = a i} ⊆ range F) : False := by
  classical
  choose F₀ hF₀ hD using hD
  choose f hf using hf
  choose F hF hFB hFe using hF
  have heS : ∀ q ≠ p, e q ∈ B 0 ∩ B 1 := fun q hq => hS ▸ Or.inl ⟨q, hq, rfl⟩
  have heB : ∀ i, ∀ q ≠ p, e q ∈ B i ∧ e q ∉ D i := fun i q hq => ⟨by
    fin_cases i
    exacts [(heS q hq).1, (heS q hq).2], heD i q hq⟩
  choose V g L hV hVD hgp hg hL hLg hP using fun i =>
    exists_angle_on_boundary (f i) he (hF₀ i) (hD i) (hDB i) (heB i) (hf i)
  -- the angles are periodic along the parallel circles, so they wind along the others
  have hP1 : ∀ i, Function.Periodic (L i) (2 * π, 0) := fun i => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective (a i)
    have h : ∀ t : ℝ, Circle.exp (((0, s) : ℝ × ℝ) + t • (2 * π, 0)).2 = a i := by simp [hs]
    exact periodic_of_disc he (hV i) (hg i) (hL i) (hLg i) (hF i) (hFB i) (v₀ := (0, s)) (by simp)
      fun t => ⟨fun h' => ha i (h' ▸ h t), hFe i ⟨_, h t, rfl⟩⟩
  choose n hn using fun i => exists_winding (hL i) (hLg i) (w := (0, 2 * π)) (by simp)
  have hn0 : ∀ i, n i ≠ 0 := fun i h => hP i ⟨hP1 i, fun v => by simp [hn i v, h]⟩
  -- a combination of them is an angle on the torus
  let K : ℝ × ℝ → ℝ := fun v => n 1 * L 0 v - n 0 * L 1 v
  have hK : Continuous K := ((hL 0).const_mul _).sub ((hL 1).const_mul _)
  have hK1 : Function.Periodic K (2 * π, 0) := fun v => by
    simp only [K, hP1 0 v, hP1 1 v]
  have hK2 : Function.Periodic K (0, 2 * π) := fun v => by
    simp only [K, hn 0 v, hn 1 v]
    ring
  let E : ℝ × ℝ → Circle × Circle := fun v => (Circle.exp v.1, Circle.exp v.2)
  have hE : IsOpenQuotientMap E := by
    have h := Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap
    exact h.prodMap h
  have hKE : ∀ v v', E v = E v' → K v = K v' := fun v v' h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    have h2 := ((hK1.zsmul m).add_period (hK2.zsmul l)) v'
    rwa [show v' + (m • (2 * π, (0 : ℝ)) + l • ((0 : ℝ), 2 * π)) = v by
      ext <;> simp [hm, hl]] at h2
  let k : Circle × Circle → ℝ := fun q => K (Function.surjInv hE.surjective q)
  have hkE : ∀ v, k (E v) = K v := fun v => hKE _ _ (Function.surjInv_eq hE.surjective (E v))
  have hk : Continuous k := hE.isQuotientMap.continuous_iff.2 (hK.congr fun v => (hkE v).symm)
  have hkg : ∀ q, Circle.exp (k q) = g 0 q ^ n 1 / g 1 q ^ n 0 := fun q => by
    obtain ⟨v, rfl⟩ := hE.surjective q
    rw [hkE, Circle.exp_sub, Circle.exp_intCast_mul, Circle.exp_intCast_mul, hLg, hLg]
  -- it extends to the whole space
  have hBc : ∀ i, IsClosed (B i) := fun i => by
    have : CompactSpace (B i) := (f i).symm.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  have hSc : IsClosed (B 0 ∩ B 1) := (hBc 0).inter (hBc 1)
  have hDc : IsClosed (D 0) := hD 0 ▸ (isCompact_range (hF₀ 0).continuous).isClosed
  let j : ({p}ᶜ : Set (Circle × Circle)) → (B 0 ∩ B 1 : Set Y) := fun x => ⟨e x, heS x x.2⟩
  have hjr : ∀ y : (B 0 ∩ B 1 : Set Y), y ∈ range j ↔ (y : Y) ∉ D 0 := by
    rintro ⟨y, hy⟩
    constructor
    · rintro ⟨x, hx⟩
      exact congrArg Subtype.val hx ▸ heD 0 x x.2
    · intro h
      obtain ⟨q, hq, rfl⟩ := (hS.subset hy).resolve_right fun h' => h h'.1
      exact ⟨⟨q, hq⟩, rfl⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨he.codRestrict _ _, ?_⟩
    rw [show range j = (Subtype.val ⁻¹' D 0)ᶜ from ext hjr]
    exact (hDc.preimage continuous_subtype_val).isOpen_compl
  have : CompactSpace (B 0 ∩ B 1 : Set Y) := isCompact_iff_compactSpace.1 hSc.isCompact
  let c : (B 0 ∩ B 1 : Set Y) → Circle × Circle :=
    Function.extend j (fun x => (x : Circle × Circle)) fun _ => p
  have hc : Continuous c := continuous_collapse hj
  obtain ⟨κ, hκ⟩ := ContinuousMap.exists_restrict_eq hSc ⟨k ∘ c, hk.comp hc⟩
  have hκS : ∀ y : (B 0 ∩ B 1 : Set Y), κ y = k (c y) := fun y =>
    congrArg (fun k : C((B 0 ∩ B 1 : Set Y), ℝ) => k y) hκ
  -- so the powers of the two coordinates fit together
  let R : Y → Circle := fun y =>
    if y ∈ B 0 then V 0 y ^ n 1 else V 1 y ^ n 0 * Circle.exp (κ y)
  have hR1 : ∀ y ∈ B 1, R y = V 1 y ^ n 0 * Circle.exp (κ y) := fun y hy => by
    by_cases h0 : y ∈ B 0
    · refine (if_pos h0).trans ?_
      rw [hκS ⟨y, h0, hy⟩]
      by_cases h : y ∈ D 0
      · have h1 : y ∈ D 1 := ((hS.subset ⟨h0, hy⟩).resolve_left fun ⟨q, hq, h'⟩ =>
          heD 0 q hq (h' ▸ h)).2
        rw [show c ⟨y, h0, hy⟩ = p from Function.extend_apply' _ _ _ fun h' => (hjr _).1 h' h, hkg,
          hgp, hgp, hVD 0 y h, hVD 1 y h1]
        simp
      · obtain ⟨x, hx⟩ := (hjr ⟨y, h0, hy⟩).2 h
        have hxy : e x = y := congrArg Subtype.val hx
        rw [← hx, show c (j x) = x from hj.injective.extend_apply _ _ x, hkg, hg 0 x x.2,
          hg 1 x x.2, hxy, mul_div_cancel]
    · exact if_neg h0
  have hR : Continuous R := by
    rw [← continuousOn_univ, ← hB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hBc 0) (hBc 1)
    · exact ((hV 0).zpow _).congr fun y hy => if_pos hy
    · exact (((hV 1).zpow _).mul (Circle.exp.continuous.comp κ.continuous).continuousOn).congr hR1
  -- the angle of the map so obtained would not wind
  obtain ⟨ρ, hρ, hρR⟩ := exists_angle hR
  obtain ⟨s, hs⟩ := Circle.exp_surjective (p.1 * Circle.exp π)
  have hu : ∀ t, E (s, t) ≠ p := fun t h => Circle.exp_pi_ne_one
    (mul_eq_left.1 (hs.symm.trans (congrArg Prod.fst h)))
  have hcont : Continuous fun t : ℝ => e (E (s, t)) :=
    he.continuous.comp ((hE.continuous.comp (Continuous.prodMk_right s)).subtype_mk hu)
  have h := angle_sub_eq isPreconnected_univ (a := fun t => ρ (e (E (s, t))))
    (b := fun t => n 1 * L 0 (s, t)) (hρ.comp hcont).continuousOn
    (((hL 0).comp (Continuous.prodMk_right s)).const_mul _).continuousOn (fun t _ => by
      rw [hρR, Circle.exp_intCast_mul, hLg]
      exact (if_pos (heS _ (hu t)).1).trans (congrArg (· ^ n 1) (hg 0 _ (hu t)).symm))
    (mem_univ 0) (mem_univ (2 * π))
  have h2 := hn 0 (s, 0)
  rw [show ((s, 0) : ℝ × ℝ) + (0, 2 * π) = (s, 2 * π) by simp] at h2
  rw [show E (s, 2 * π) = E (s, 0) by simp [E], sub_self, h2] at h
  have h3 : (n 1 : ℝ) * (n 0 * (2 * π)) = 0 := by linarith
  simp [hn0, Real.pi_ne_zero] at h3

end Manifold3.SolidTorus
