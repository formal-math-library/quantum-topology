/-
Maps from a Seifert fibred space to the circle and maps from the space of fibres.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Topology.Order.Compact

/-!
# Maps to the circle from a Seifert fibred space

A map to the circle which has a logarithm on one fibre of a connected Seifert fibred space has
one on every fibre, and then it is, up to a map with a logarithm, a map from the space of fibres:
one takes the least value of the logarithm on each fibre.  Consequently maps which are dependent
on the space of fibres are dependent, together with one more, on the space itself.

* `Manifold3.SeifertFibration.isNullOnFibre_iff`: being null on a fibre is the same for all fibres.
* `Manifold3.SeifertFibration.exists_descends`: such a map descends up to a null map.
* `Manifold3.SeifertFibration.exists_combination_isNull`: of three maps to the circle a non-trivial
  combination is null if of any two maps from the space of fibres one is.
-/

open Topology Bruschlinsky
open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- The inclusion of the fibre through a point. -/
def fibreIncl (x : M) : C({y | S.fibres.r y x}, M) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A rotated point of the disc lies in the disc. -/
theorem rotate_mem_closedBall (u : Circle) (z : Metric.closedBall (0 : ℂ) 1) :
    (u : ℂ) * (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
  exact mem_closedBall_zero_iff.1 z.2

/-- Near a point, being null on a fibre is being null on the whole model torus. -/
theorem exists_nhds_isNull (g : C(M, Circle)) (x : M) :
    ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle), N ∈ 𝓝 x ∧
      (∀ a b : N, S.fibres.r a b ↔ (fibredSolidTorus p q).r (e a) (e b)) ∧
      (∀ a ∈ N, ∀ b, S.fibres.r a b → b ∈ N) ∧
      ∀ y ∈ N, IsNull (g.comp (S.fibreIncl y)) ↔
        IsNull (g.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(N, Circle)) := by
  obtain ⟨N, p, q, e, hN, hsat, -, hq, he⟩ := S.exists_nhds x
  refine ⟨N, p, q, e, mem_nhdsSet_iff_forall.mp hN x (S.fibres.refl x), he, hsat, fun y hy => ?_⟩
  let i : C({z | S.fibres.r z y}, N) :=
    ⟨fun z => ⟨z, hsat y hy z (S.fibres.symm z.2)⟩, by fun_prop⟩
  refine ⟨fun h => ?_, fun h => h.comp i⟩
  let G : C(Metric.closedBall (0 : ℂ) 1 × Circle, Circle) :=
    g.comp ⟨fun a => (e.symm a).1, by fun_prop⟩
  let z := (e ⟨y, hy⟩).1
  let w := (e ⟨y, hy⟩).2
  let c : C(Circle, Circle) :=
    G.comp ⟨fun u => (⟨0, Metric.mem_closedBall_self zero_le_one⟩, u), by fun_prop⟩
  -- the loop along the fibre through `y`
  let o : C(Circle, Metric.closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun θ => (⟨_, rotate_mem_closedBall (θ ^ p) z⟩, θ ^ q * w),
      (((continuous_subtype_val.comp (continuous_zpow (G := Circle) p)).mul
        continuous_const).subtype_mk fun θ => rotate_mem_closedBall (θ ^ p) z).prodMk
        ((continuous_zpow (G := Circle) q).mul continuous_const)⟩
  let ℓ : C(Circle, {z | S.fibres.r z y}) := ⟨fun θ => ⟨(e.symm (o θ)).1,
    S.fibres.symm ((he ⟨y, hy⟩ (e.symm (o θ))).2 (by
      rw [e.apply_symm_apply]; exact ⟨θ, rfl, rfl⟩))⟩, by fun_prop⟩
  have h1 : IsNull (G.comp o) := h.comp ℓ
  -- it is homotopic to a multiple of the core
  have h2 : (G.comp o).Homotopic (c.comp ⟨fun θ => θ ^ q * w, by
      have := continuous_zpow (G := Circle) q
      fun_prop⟩) := by
    refine ⟨⟨⟨fun a => G (⟨((1 - a.1 : ℝ) : ℂ) * ((o a.2).1 : ℂ), ?_⟩, (o a.2).2), ?_⟩,
      fun θ => ?_, fun θ => ?_⟩⟩
    · have h := mem_closedBall_zero_iff.1 (o a.2).1.2
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [a.1.2.2])]
      nlinarith [norm_nonneg ((o a.2).1 : ℂ), a.1.2.1, a.1.2.2]
    · fun_prop
    · simp
    · simp [c, o]
  have h3 : Circle.degree c = 0 := by
    have hd := isNull_iff_degree_eq_zero.1 ((isNull_iff_of_homotopic h2).1 h1)
    have he : (⟨fun θ => θ ^ q * w, by
        have := continuous_zpow (G := Circle) q
        fun_prop⟩ : C(Circle, Circle)).Homotopic
        ⟨fun θ => θ ^ q, continuous_zpow q⟩ := by
      obtain ⟨t, ht⟩ := Circle.exp_surjective w
      exact ⟨⟨⟨fun a => a.2 ^ q * Circle.exp ((1 - a.1 : ℝ) * t), by
          have := continuous_zpow (G := Circle) q
          fun_prop⟩, fun θ => by simp [ht], fun θ => by simp⟩⟩
    rw [Circle.degree_comp, Circle.degree_eq_of_homotopic he, Circle.degree_zpow] at hd
    exact (mul_eq_zero.1 hd).resolve_right hq
  -- hence the map is null on the model
  have h4 : G.Homotopic (c.comp ⟨Prod.snd, continuous_snd⟩) := by
    refine ⟨⟨⟨fun a => G (⟨((1 - a.1 : ℝ) : ℂ) * (a.2.1 : ℂ), ?_⟩, a.2.2), ?_⟩,
      fun θ => ?_, fun θ => ?_⟩⟩
    · have h := mem_closedBall_zero_iff.1 a.2.1.2
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [a.1.2.2])]
      nlinarith [norm_nonneg (a.2.1 : ℂ), a.1.2.1, a.1.2.2]
    · fun_prop
    · simp
    · simp [c]
  have h5 : IsNull G :=
    (isNull_iff_of_homotopic h4).2 ((isNull_iff_degree_eq_zero.2 h3).comp _)
  have h6 := h5.comp ⟨e, e.continuous⟩
  have : G.comp ⟨e, e.continuous⟩ =
      (g.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(N, Circle)) := by
    ext a
    simp [G]
  rwa [this] at h6

/-- Being null on the fibre is the same for every fibre of a connected space. -/
theorem isNullOnFibre_iff [PreconnectedSpace M] (g : C(M, Circle)) (x y : M) :
    IsNull (g.comp (S.fibreIncl x)) ↔ IsNull (g.comp (S.fibreIncl y)) := by
  have hloc : IsLocallyConstant fun y => IsNull (g.comp (S.fibreIncl y)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨N, p, q, e, hN, -, -, hiff⟩ := S.exists_nhds_isNull g x
    filter_upwards [hN] with y hy
    exact propext ((hiff y hy).trans (hiff x (mem_of_mem_nhds hN)).symm)
  exact iff_of_eq (hloc.apply_eq_of_preconnectedSpace x y)

/-- A map that is null on every fibre is, up to a null map, a map from the space of fibres. -/
theorem exists_descends (g : C(M, Circle))
    (hg : ∀ x, IsNull (g.comp (S.fibreIncl x))) :
    ∃ h : C(Quotient S.fibres, Circle),
      IsNull (g / h.comp ⟨Quotient.mk S.fibres, continuous_quotient_mk'⟩) := by
  choose L hL using hg
  let m : M → ℝ := fun x => sInf (Set.range (L x))
  -- the least logarithm is the same angle all along the fibre
  have key : ∀ x (F : C({z | S.fibres.r z x}, ℝ)), (∀ z, g z.1 = Circle.exp (F z)) →
      Circle.exp (sInf (Set.range F)) = Circle.exp (m x) ∧
        ∀ a, F a - sInf (Set.range F) = L x a - m x := by
    intro x F hF
    have : ConnectedSpace {z | S.fibres.r z x} :=
      isConnected_iff_connectedSpace.1 (S.isConnected_fibre x)
    obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (F := F) (G := L x) F.continuous
      (L x).continuous fun z => (hF z).symm.trans (hL x z)
    have hr : Set.range F = (OrderIso.addRight ((k : ℝ) * (2 * Real.pi))) '' Set.range (L x) := by
      rw [← Set.range_comp]
      congr 1
      funext z
      simp [hk]
    have : CompactSpace {z | S.fibres.r z x} := isCompact_iff_compactSpace.1 (S.isCompact_fibre x)
    have hinf : sInf (Set.range F) = m x + k * (2 * Real.pi) := by
      rw [hr, ← (OrderIso.addRight ((k : ℝ) * (2 * Real.pi))).map_csInf'
        (Set.range_nonempty _) (isCompact_range (L x).continuous).bddBelow]
      rfl
    exact ⟨Circle.exp_eq_exp.2 ⟨k, hinf⟩, fun a => by rw [hinf, hk]; ring⟩
  -- read on a model torus, where the logarithm is one function
  have hloc : ∀ x, ∃ (N : Set M) (P : N → ℝ) (D : N → ℝ), N ∈ 𝓝 x ∧
      Continuous P ∧ Continuous D ∧ (∀ a : N, Circle.exp (P a) = Circle.exp (m a)) ∧
      ∀ a : N, D a = L a ⟨a, S.fibres.refl a⟩ - m a := by
    intro x
    obtain ⟨N, p, q, e, hN, he, hsat, hiff⟩ := S.exists_nhds_isNull g x
    obtain ⟨F, hF⟩ := (hiff x (mem_of_mem_nhds hN)).1 ⟨L x, hL x⟩
    let orb : N × Circle → N := fun a => e.symm
      (⟨_, rotate_mem_closedBall (a.2 ^ p) (e a.1).1⟩, a.2 ^ q * (e a.1).2)
    have horb : Continuous orb :=
      e.symm.continuous.comp
        ((((continuous_subtype_val.comp ((continuous_zpow (G := Circle) p).comp continuous_snd)).mul
          (continuous_subtype_val.comp (continuous_fst.comp (e.continuous.comp
            continuous_fst)))).subtype_mk
              fun a : N × Circle => rotate_mem_closedBall (a.2 ^ p) (e a.1).1).prodMk
        (((continuous_zpow (G := Circle) q).comp continuous_snd).mul
          (continuous_snd.comp (e.continuous.comp continuous_fst))))
    let P : N → ℝ := fun a => sInf ((fun θ => F (orb (a, θ))) '' Set.univ)
    have hP : Continuous P :=
      isCompact_univ.continuous_sInf (f := fun a θ => F (orb (a, θ)))
        (F.continuous.comp horb)
    have hrange : ∀ a : N,
        (fun θ => F (orb (a, θ))) '' Set.univ =
          Set.range fun z : {z | S.fibres.r z a} => F ⟨z, hsat a a.2 z (S.fibres.symm z.2)⟩ := by
      intro a
      ext v
      simp only [Set.image_univ, Set.mem_range]
      constructor
      · rintro ⟨θ, rfl⟩
        exact ⟨⟨orb (a, θ), S.fibres.symm ((he a (orb (a, θ))).2 (by
          simp only [orb, e.apply_symm_apply]
          exact ⟨θ, rfl, rfl⟩))⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨θ, h1, h2⟩ := (he a ⟨z, hsat a a.2 z (S.fibres.symm z.2)⟩).1 (S.fibres.symm z.2)
        refine ⟨θ, congrArg F ?_⟩
        apply e.injective
        simp only [orb, e.apply_symm_apply]
        exact Prod.ext (Subtype.ext h1.symm) h2.symm
    have hFz : ∀ a : N, Continuous fun z : {z | S.fibres.r z a} =>
        F ⟨z, hsat a a.2 z (S.fibres.symm z.2)⟩ := fun a =>
      F.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    refine ⟨N, P, fun a => F a - P a, hN, hP, F.continuous.sub hP,
      fun a => ?_, fun a => ?_⟩
    · simp only [P, hrange a]
      exact (key a ⟨_, hFz a⟩ fun z => hF ⟨z, hsat a a.2 z (S.fibres.symm z.2)⟩).1
    · simp only [P, hrange a]
      exact (key a ⟨_, hFz a⟩ fun z => hF ⟨z, hsat a a.2 z (S.fibres.symm z.2)⟩).2
        ⟨a, S.fibres.refl a⟩
  have hm : Continuous fun x => Circle.exp (m x) := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨N, P, -, hN, hP, -, hPm, -⟩ := hloc x
    have h : ContinuousOn (fun x => Circle.exp (m x)) N :=
      continuousOn_iff_continuous_domRestrict.2 ((Circle.exp.continuous.comp hP).congr hPm)
    exact h.continuousAt hN
  have hconst : ∀ x y, S.fibres x y → Circle.exp (m x) = Circle.exp (m y) := fun x y hxy => by
    let t : C({z | S.fibres.r z y}, {z | S.fibres.r z x}) :=
      ⟨fun z => ⟨z, S.fibres.trans z.2 (S.fibres.symm hxy)⟩, by fun_prop⟩
    have hr : Set.range ((L x).comp t) = Set.range (L x) :=
      Function.Surjective.range_comp
        (fun z => ⟨⟨z, S.fibres.trans z.2 hxy⟩, rfl⟩ : Function.Surjective t) (L x)
    rw [← (key y ((L x).comp t) fun z => hL x (t z)).1, hr]
  let ψ : C(M, ℝ) := ⟨fun x => L x ⟨x, S.fibres.refl x⟩ - m x, continuous_iff_continuousAt.2
    fun x => by
      obtain ⟨N, -, D, hN, -, hD, -, hDm⟩ := hloc x
      have h : ContinuousOn (fun x => L x ⟨x, S.fibres.refl x⟩ - m x) N :=
        continuousOn_iff_continuous_domRestrict.2 (hD.congr hDm)
      exact h.continuousAt hN⟩
  refine ⟨⟨Quotient.lift (fun x => Circle.exp (m x)) hconst, hm.quotient_lift _⟩, ψ, fun x => ?_⟩
  show g x / Circle.exp (m x) = Circle.exp (L x ⟨x, S.fibres.refl x⟩ - m x)
  rw [Circle.exp_sub, ← hL x ⟨x, S.fibres.refl x⟩]
  rfl

/-- If of any two maps from the space of fibres to the circle a non-trivial combination is null,
then of any three maps from the connected fibred space one is. -/
theorem exists_combination_isNull [ConnectedSpace M]
    (hB : ∀ u v : C(Quotient S.fibres, Circle),
      ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ IsNull (u ^ a * v ^ b))
    (g : Fin 3 → C(M, Circle)) :
    ∃ a : Fin 3 → ℤ, a ≠ 0 ∧ IsNull (g 0 ^ a 0 * g 1 ^ a 1 * g 2 ^ a 2) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨j⟩ := S.nonempty_fibre_homeomorph x₀
  let d : C(M, Circle) → ℤ := fun u =>
    Circle.degree ((u.comp (S.fibreIncl x₀)).comp (j.symm : C(Circle, _)))
  have hzero : ∀ u, d u = 0 → ∀ x, IsNull (u.comp (S.fibreIncl x)) := fun u hu x => by
    refine (S.isNullOnFibre_iff u x₀ x).1 ?_
    have h := (isNull_iff_degree_eq_zero.2 hu).comp (⟨j, j.continuous⟩ : C({y | S.fibres.r y x₀}, Circle))
    convert h using 1
    ext z
    simp
  have hd : ∀ u v a b, d (u ^ a * v ^ b) = a * d u + b * d v := fun u v a b => by
    simp only [d]
    rw [← Circle.degree_zpow_mul_zpow]
    congr 1
  -- two combinations of degree zero
  have hpair : ∀ u v : C(M, Circle), d u = 0 → d v = 0 →
      ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ IsNull (u ^ a * v ^ b) := fun u v hu hv => by
    obtain ⟨hu', hu''⟩ := S.exists_descends u (hzero u hu)
    obtain ⟨hv', hv''⟩ := S.exists_descends v (hzero v hv)
    obtain ⟨a, b, hab, hn⟩ := hB hu' hv'
    refine ⟨a, b, hab, cls_eq_zero_iff.1 ?_⟩
    rw [cls_mul, cls_zsmul, cls_zsmul, cls_eq_cls_iff.2 hu'', cls_eq_cls_iff.2 hv'', ← cls_zsmul,
      ← cls_zsmul, ← cls_mul, cls_eq_zero_iff]
    exact hn.comp ⟨Quotient.mk S.fibres, continuous_quotient_mk'⟩
  by_cases h0 : d (g 0) = 0
  · by_cases h1 : d (g 1) = 0
    · obtain ⟨a, b, hab, hn⟩ := hpair _ _ h0 h1
      refine ⟨![a, b, 0], fun h => ?_, by simpa using hn⟩
      have := congrFun h 0
      have := congrFun h 1
      simp_all
    · obtain ⟨a, b, hab, hn⟩ := hpair (g 0) (g 1 ^ d (g 2) * g 2 ^ (-d (g 1))) h0
        (by rw [hd]; ring)
      refine ⟨![a, b * d (g 2), -(b * d (g 1))], fun h => ?_, ?_⟩
      · have := congrFun h 0
        have h2 := congrFun h 2
        simp_all
      · rw [← cls_eq_zero_iff, cls_mul, cls_zsmul, cls_zsmul] at hn
        simp only [cls_mul, cls_zsmul] at hn
        simp only [← cls_eq_zero_iff, cls_mul, cls_zsmul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        rw [← hn]
        module
  · obtain ⟨a, b, hab, hn⟩ := hpair (g 0 ^ d (g 1) * g 1 ^ (-d (g 0)))
      (g 0 ^ d (g 2) * g 2 ^ (-d (g 0))) (by rw [hd]; ring) (by rw [hd]; ring)
    refine ⟨![a * d (g 1) + b * d (g 2), -(a * d (g 0)), -(b * d (g 0))], fun h => ?_, ?_⟩
    · have := congrFun h 1
      have h2 := congrFun h 2
      simp_all
    · rw [← cls_eq_zero_iff, cls_mul, cls_zsmul, cls_zsmul] at hn
      simp only [cls_mul, cls_zsmul] at hn
      simp only [← cls_eq_zero_iff, cls_mul, cls_zsmul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← hn]
      module

end Manifold3.SeifertFibration
