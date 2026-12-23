/-
A bordered surface times an interval, cut along bands times the interval.
-/
import Canon.Manifold3.Fibration.Proofs.BandDisc
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfSlabs

/-!
# A bordered surface times an interval as a ball with identifications

A surface with bands that cut it into a disc, times the interval, is cut into a ball by the
middles of the bands times the interval.  So it has a cutting map along the rims of these
rectangles.

## Main result

* `Manifold3.exists_cuttingMap_prod`: the cutting map.
-/

noncomputable section

open Set Function Topology Metric Canon
open scoped Manifold unitInterval

namespace Manifold3

/-- Bands across a surface, numbered by `Fin k`. -/
private abbrev Band (k : ℕ) : Type := (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1

/-- The rectangle across a band times the interval. -/
private def rect : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Icc (-1 : ℝ) 1 ∧ y 1 ∈ Icc (0 : ℝ) 1}

/-- The box. -/
private def box : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 0 ∈ Icc (-1 : ℝ) 1 ∧ y 1 ∈ Icc (0 : ℝ) 1 ∧ y 2 ∈ Icc (0 : ℝ) 1}

/-- The slab over a half-plane. -/
private def halfSlab : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | 0 ≤ y 0 ∧ y 2 ∈ Icc (0 : ℝ) 1}

/-- A rectangle is a disc, its sides going to the circle. -/
private theorem exists_homeomorph_rect :
    ∃ τ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Icc (-1 : ℝ) 1 × I,
      ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
        |((τ z).1 : ℝ)| = 1 ∨ (τ z).2 = 0 ∨ (τ z).2 = 1 := by
  have hcl : IsClosed rect := (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  have hc : Convex ℝ rect := ((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap).inter
    ((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap)
  let π₂ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).trans Homeomorph.finTwoArrow
  have hint : ∀ y, y ∈ interior rect ↔ y 0 ∈ Ioo (-1 : ℝ) 1 ∧ y 1 ∈ Ioo (0 : ℝ) 1 := fun y => by
    rw [show rect = π₂ ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) from rfl, ← π₂.preimage_interior,
      interior_prod_eq, interior_Icc, interior_Icc]
    rfl
  obtain ⟨φ, hφ⟩ := exists_homeomorph_closedBall_of_convex hc hcl
    ⟨!₂[0, 1 / 2], (hint _).2 ⟨by norm_num, by norm_num⟩⟩
    ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
        Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2])
  let ρ : rect ≃ₜ Icc (-1 : ℝ) 1 × I :=
    { toFun := fun y => (⟨y.1 0, y.2.1⟩, ⟨y.1 1, y.2.2⟩)
      invFun := fun a => ⟨!₂[(a.1 : ℝ), (a.2 : ℝ)], a.1.2, a.2.2⟩
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun a => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨φ.symm.trans ρ, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := φ.surjective z
  rw [hφ, hcl.frontier_eq, Homeomorph.trans_apply, φ.symm_apply_apply, mem_sdiff, hint]
  simp only [y.2, true_and]
  show ¬(y.1 0 ∈ Ioo (-1 : ℝ) 1 ∧ y.1 1 ∈ Ioo (0 : ℝ) 1) ↔
    |y.1 0| = 1 ∨ (⟨y.1 1, y.2.2⟩ : I) = 0 ∨ (⟨y.1 1, y.2.2⟩ : I) = 1
  simp only [Subtype.ext_iff, Icc.coe_zero, Icc.coe_one, abs_eq (zero_le_one (α := ℝ))]
  constructor
  · intro h
    by_contra! h'
    exact h ⟨⟨lt_of_le_of_ne' y.2.1.1 h'.1.2, lt_of_le_of_ne y.2.1.2 h'.1.1⟩,
      lt_of_le_of_ne' y.2.2.1 h'.2.1, lt_of_le_of_ne y.2.2.2 h'.2.2⟩
  · rintro ((h | h) | h | h) ⟨h0, h1⟩ <;> simp [h] at h0 h1

/-- A disc times the interval is a ball. -/
private theorem nonempty_homeomorph_disc_prod_interval :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨τ, -⟩ := exists_homeomorph_rect
  have hcl : IsClosed box := (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2)))
  have hc : Convex ℝ box := ((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap).inter
    (((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap).inter
      ((convex_Icc _ _).linear_preimage
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap))
  have hne : (interior box).Nonempty := by
    refine ⟨!₂[0, 1 / 2, 1 / 2], interior_maximal
      (t := {y : EuclideanSpace ℝ (Fin 3) | y 0 ∈ Ioo (-1 : ℝ) 1} ∩
        ({y | y 1 ∈ Ioo (0 : ℝ) 1} ∩ {y | y 2 ∈ Ioo (0 : ℝ) 1})) ?_ ?_ ?_⟩
    · exact fun y hy =>
        ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2.1, Ioo_subset_Icc_self hy.2.2⟩
    · exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
        ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).inter
          (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)))
    · exact ⟨by norm_num, by norm_num, by simp; norm_num⟩
  obtain ⟨φ, -⟩ := exists_homeomorph_closedBall_of_convex hc hcl hne
    ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
        Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        sq_abs]
      nlinarith [hz.1.1, hz.1.2, hz.2.1.1, hz.2.1.2, hz.2.2.1, hz.2.2.2])
  let ρ : (Icc (-1 : ℝ) 1 × I) × I ≃ₜ box :=
    { toFun := fun a => ⟨!₂[(a.1.1 : ℝ), (a.1.2 : ℝ), (a.2 : ℝ)], a.1.1.2, a.1.2.2, a.2.2⟩
      invFun := fun y => ((⟨y.1 0, y.2.1⟩, ⟨y.1 1, y.2.2.1⟩), ⟨y.1 2, y.2.2.2⟩)
      left_inv := fun a => rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨((τ.prodCongr (Homeomorph.refl I)).trans ρ).trans φ⟩

variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P]

/-- A surface with boundary times the interval is a three-manifold whose boundary lies over the
boundary and at the ends. -/
private theorem isManifold_prod_interval :
    IsTopologicalManifoldWithBoundary 3 (P × I) ∧
      ∀ p : P × I, p ∈ manifoldBoundary 3 (P × I) ↔
        p.1 ∈ (𝓡∂ 2).boundary P ∨ p.2 = 0 ∨ p.2 = 1 := by
  have hcl : IsClosed halfSlab :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2))
  have hc : Convex ℝ halfSlab := ((convex_Ici (0 : ℝ)).linear_preimage
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap).inter
    ((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap)
  let π : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun a => !₂[a.1, a.2.1, a.2.2]
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun a => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hint : ∀ y, y ∈ interior halfSlab ↔ 0 < y 0 ∧ y 2 ∈ Ioo (0 : ℝ) 1 := fun y => by
    rw [show halfSlab = π ⁻¹' (Ici (0 : ℝ) ×ˢ (univ ×ˢ Icc (0 : ℝ) 1)) from
      Set.ext fun y => ⟨fun h => ⟨h.1, mem_univ _, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩,
      ← π.preimage_interior, interior_prod_eq,
      interior_prod_eq, interior_univ, interior_Icc, interior_Ici]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_univ _, h.2⟩⟩
  have hne : (interior halfSlab).Nonempty :=
    ⟨!₂[1, 0, 1 / 2], (hint _).2 ⟨by norm_num, by simp; norm_num⟩⟩
  let ψ : EuclideanHalfSpace 2 × I ≃ₜ halfSlab :=
    { toFun := fun a => ⟨!₂[a.1.val 0, a.1.val 1, (a.2 : ℝ)], a.1.2, a.2.2⟩
      invFun := fun y => (⟨!₂[y.1 0, y.1 1], y.2.1⟩, ⟨y.1 2, y.2.2⟩)
      left_inv := fun a => Prod.ext (Subtype.ext (by ext i; fin_cases i <;> rfl)) rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have key : ∀ p : P × I,
      (∃ e : OpenPartialHomeomorph (P × I) (EuclideanHalfSpace 3), p ∈ e.source) ∧
        (p ∈ manifoldBoundary 3 (P × I) ↔
          p.1 ∈ (𝓡∂ 2).boundary P ∨ p.2 = 0 ∨ p.2 = 1) := by
    rintro ⟨z, t⟩
    set c := chartAt (EuclideanHalfSpace 2) z
    have hz : z ∈ c.source := mem_chart_source _ z
    let g := (c.prod (OpenPartialHomeomorph.refl I)).trans ψ.toOpenPartialHomeomorph
    have hg : (z, t) ∈ g.source := by simp [g, hz]
    obtain ⟨e, he⟩ := exists_chart_of_convex hc hcl hne (g (z, t))
    refine ⟨⟨g.trans e, by simp [hg, he]⟩, ?_⟩
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff g hg,
      mem_manifoldBoundary_convex_iff hc hcl hne, hcl.frontier_eq, mem_sdiff, hint,
      ← manifoldBoundary_eq_boundary, OpenPartialHomeomorph.mem_manifoldBoundary_iff c hz,
      mem_manifoldBoundary_halfSpace_iff]
    simp only [Subtype.coe_prop, true_and]
    show ¬(0 < (c z).val 0 ∧ (t : ℝ) ∈ Ioo (0 : ℝ) 1) ↔ _
    simp only [Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
    constructor
    · intro h
      by_contra! h'
      exact h ⟨(c z).2.lt_of_ne' h'.1, t.2.1.lt_of_ne' h'.2.1, t.2.2.lt_of_ne h'.2.2⟩
    · rintro (h | h | h) ⟨h0, h1⟩ <;> simp [h] at h0 h1
  have : SecondCountableTopology P :=
    have := (𝓡∂ 2).secondCountableTopology
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) P
  exact ⟨⟨inferInstance, inferInstance, fun p => (key p).1⟩, fun p => (key p).2⟩

variable {k : ℕ}

/-- **A bordered surface times the interval, cut along bands times the interval**, is a ball
with identifications. -/
theorem exists_cuttingMap_prod (hbd : ((𝓡∂ 2).boundary P).Nonempty)
    (β : Band k → P) (hβ : IsEmbedding β) (hopen : IsOpen (β '' {q | |(q.2 : ℝ)| < 1}))
    (hmem : ∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1)
    (hconn : IsPathConnected (range fun a => β (a, ⟨0, by norm_num⟩))ᶜ)
    (hnull : ∀ (x : P) (l : Path x x), (∀ t, l t ∉ range fun a => β (a, ⟨0, by norm_num⟩)) →
      l.Homotopic (Path.refl x)) :
    Nonempty (CuttingMap (univ : Set (P × I))
      ((𝓡∂ 2).boundary P ×ˢ univ ∪ univ ×ˢ {0, 1})
      fun j : Fin k => {z | ∃ a : Icc (-1 : ℝ) 1, z.1 = β ((j, a), ⟨0, by norm_num⟩) ∧
        (|(a : ℝ)| = 1 ∨ z.2 = 0 ∨ z.2 = 1)}) := by
  obtain ⟨τ, hτ⟩ := exists_homeomorph_rect
  obtain ⟨φ, -⟩ := exists_bandCore_disc hβ hopen hbd hconn hnull
  obtain ⟨hM, hMb⟩ := isManifold_prod_interval (P := P)
  set F : Set (P × I) := (𝓡∂ 2).boundary P ×ˢ univ ∪ univ ×ˢ {0, 1} with hFdef
  have hF : ∀ p : P × I, p ∈ F ↔ p.1 ∈ (𝓡∂ 2).boundary P ∨ p.2 = 0 ∨ p.2 = 1 := fun p => by
    simp [F]
  let mid : Set P := range fun a : Fin k × Icc (-1 : ℝ) 1 => β (a, ⟨0, by norm_num⟩)
  let e : Fin k → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → P × I :=
    fun j w => (β ((j, (τ w.1).1), ⟨(w.2 : ℝ) / 2, by linarith [w.2.2.1], by linarith [w.2.2.2]⟩),
      (τ w.1).2)
  have hec : ∀ j, Continuous (e j) := fun j => by fun_prop
  have hinj : ∀ {i j w w'}, e i w = e j w' → i = j ∧ w = w' := fun {i j w w'} h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hβ.injective h1)
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h3
    refine ⟨h5, Prod.ext (τ.injective (Prod.ext h6 h2)) (Subtype.ext ?_)⟩
    have := congrArg Subtype.val h4
    simp only at this
    linarith
  have hslab : SlabsInBody e univ F :=
    { isManifold := hM.of_homeomorph (Homeomorph.Set.univ (P × I)).symm
      isCompact := isCompact_univ
      boundary_eq := by
        rw [← image_manifoldBoundary (Homeomorph.Set.univ (P × I)).symm, image_image]
        exact (image_id' _).trans (Set.ext fun p => (hMb p).trans (hF p).symm)
      isEmbedding := fun j => ((hec j).isClosedEmbedding fun w w' h => (hinj h).2).isEmbedding
      range_subset := fun _ => subset_univ _
      mem_iff := fun j w => by rw [hF, hτ]; exact or_congr_left (hmem _)
      disjoint := fun i j hij => disjoint_left.2 fun p ⟨w, hw⟩ ⟨w', hw'⟩ =>
        hij (hinj (hw.trans hw'.symm)).1 }
  -- what is left is the disc times the interval
  have hcompl : slabComplement e univ =
      (β '' {q | |(q.2 : ℝ)| < 1 / 2})ᶜ ×ˢ (univ : Set I) := by
    ext ⟨x, t⟩
    simp only [slabComplement, mem_sdiff, mem_univ, true_and, and_true, mem_prod, mem_compl_iff,
      mem_iUnion, slabInterior]
    refine not_congr ⟨fun ⟨j, w, hw, h⟩ => ⟨_, ?_, congrArg Prod.fst h⟩, ?_⟩
    · show |(w.2 : ℝ) / 2| < 1 / 2
      rw [abs_div, abs_two]
      linarith [show |(w.2 : ℝ)| < 1 from hw]
    · rintro ⟨⟨⟨j, a⟩, s⟩, hs, rfl⟩
      have hs' : |(s : ℝ)| < 1 / 2 := hs
      obtain ⟨h1, h2⟩ := abs_lt.1 hs'
      refine ⟨j, (τ.symm (a, t), ⟨2 * s, by linarith, by linarith⟩), ?_, ?_⟩
      · show |2 * (s : ℝ)| < 1
        rw [abs_mul, abs_two]
        linarith
      · simp [e]
  obtain ⟨δ⟩ := nonempty_homeomorph_disc_prod_interval
  let κ₁ : ↥((β '' {q | |(q.2 : ℝ)| < 1 / 2})ᶜ ×ˢ (univ : Set I)) ≃ₜ
      ↥(β '' {q | |(q.2 : ℝ)| < 1 / 2})ᶜ × I :=
    (Homeomorph.Set.prod _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ I))
  let κ₂ : ↥(β '' {q | |(q.2 : ℝ)| < 1 / 2})ᶜ × I ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := (φ.prodCongr (Homeomorph.refl I)).trans δ
  let ψ : ↥(slabComplement e univ) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Homeomorph.setCongr hcompl).trans (κ₁.trans κ₂)
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have hpre : IsPreconnected (slabComplement e univ) := isPreconnected_iff_preconnectedSpace.2
    (ψ.symm.surjective.denseRange.preconnectedSpace ψ.symm.continuous)
  -- the surface off the curves
  obtain ⟨b, hb, hbm⟩ : ∃ b ∈ (𝓡∂ 2).boundary P, b ∉ mid := by
    obtain ⟨p, hp⟩ := hbd
    by_cases hpm : p ∈ mid
    · obtain ⟨a, rfl⟩ := hpm
      have h1 : |(a.2 : ℝ)| = 1 := (hmem (a, ⟨0, by norm_num⟩)).1 hp
      refine ⟨β (a, ⟨1 / 2, by norm_num⟩), (hmem (a, ⟨1 / 2, by norm_num⟩)).2 h1, ?_⟩
      rintro ⟨a', h⟩
      have := congrArg (fun q : Band k => (q.2 : ℝ)) (hβ.injective h)
      norm_num at this
    · exact ⟨p, hp, hpm⟩
  let c : Fin k → Set (P × I) := fun j => {z | ∃ a : Icc (-1 : ℝ) 1,
    z.1 = β ((j, a), ⟨0, by norm_num⟩) ∧ (|(a : ℝ)| = 1 ∨ z.2 = 0 ∨ z.2 = 1)}
  have hoff : ∀ p, p ∈ F \ ⋃ j, c j ↔ p ∈ F ∧ p.1 ∉ mid := fun p => by
    refine and_congr_right fun hp => not_congr ⟨fun h => ?_, ?_⟩
    · obtain ⟨j, a, ha, -⟩ := mem_iUnion.1 h
      exact ⟨(j, a), ha.symm⟩
    · rintro ⟨⟨j, a⟩, ha⟩
      refine mem_iUnion.2 ⟨j, a, ha.symm, ?_⟩
      rcases (hF p).1 hp with h | h
      · exact .inl ((hmem _).1 (ha.symm ▸ h : β ((j, a), _) ∈ _))
      · exact .inr h
  have hends : ∀ t : I, t = 0 ∨ t = 1 → IsPathConnected ((fun z : P => (z, t)) '' midᶜ) ∧
      (fun z : P => (z, t)) '' midᶜ ⊆ F \ ⋃ j, c j := fun t ht =>
    ⟨hconn.image (by fun_prop), by
      rintro _ ⟨z, hz, rfl⟩
      exact (hoff _).2 ⟨(hF _).2 (.inr ht), hz⟩⟩
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  have hvert : ∀ y ∈ (𝓡∂ 2).boundary P, y ∉ mid → ∀ t : I,
      JoinedIn (F \ ⋃ j, c j) (y, t) (y, 0) := fun y hy hym t => by
    refine ((isPathConnected_univ.image (f := fun s : I => (y, s)) (by fun_prop)).joinedIn
      _ ⟨t, mem_univ _, rfl⟩ _ ⟨0, mem_univ _, rfl⟩).mono ?_
    rintro _ ⟨s, -, rfl⟩
    exact (hoff _).2 ⟨(hF _).2 (.inl hy), hym⟩
  have hjoin : ∀ y ∉ mid, ∀ t : I, t = 0 ∨ t = 1 → JoinedIn (F \ ⋃ j, c j) (y, t) (b, t) :=
    fun y hy t ht =>
      ((hends t ht).1.joinedIn _ ⟨y, hy, rfl⟩ _ ⟨b, hbm, rfl⟩).mono (hends t ht).2
  have hsurf : IsPathConnected (F \ ⋃ j, c j) := by
    refine ⟨(b, 0), (hoff _).2 ⟨(hF _).2 (.inr (.inl rfl)), hbm⟩, fun {p} hp => JoinedIn.symm ?_⟩
    obtain ⟨hpF, hpm⟩ := (hoff p).1 hp
    obtain ⟨y, t⟩ := p
    rcases (hF _).1 hpF with hy | h0 | h1
    · exact (hvert y hy hpm t).trans (hjoin y hpm 0 (.inl rfl))
    · subst h0; exact hjoin y hpm 0 (.inl rfl)
    · subst h1; exact (hjoin y hpm 1 (.inr rfl)).trans (hvert b hb hbm 1)
  refine hslab.nonempty_cuttingMap (c := c) ⟨(b, 0), mem_univ _⟩ (fun z hz => ?_)
    hsurf.isConnected.isPreconnected fun j => Subset.antisymm ?_ ?_
  · rw [hpre.connectedComponentIn hz]
    exact ⟨ψ⟩
  · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨(τ w.1).1, congrArg β (Prod.ext rfl (Subtype.ext (by simp [hw2]))), (hτ w.1).1 hw1⟩
  · rintro ⟨x, t⟩ ⟨a, ha, h⟩
    refine ⟨(τ.symm (a, t), ⟨0, by norm_num⟩), ⟨(hτ _).2 ?_, rfl⟩, ?_⟩
    · rw [τ.apply_symm_apply]; exact h
    · simp only [e, τ.apply_symm_apply, zero_div]
      exact Prod.ext ha.symm rfl

end Manifold3
