/-
Surgery along 2-spheres from bicollars of the spheres and charts of the new balls.
-/
import Canon.Published3.Topology.SphereSurgery

/-!
# Surgery along bicollared 2-spheres

Surgery along a finite family of bicollared 2-spheres is often described by its result alone: the
new space has two new points for every sphere, without them it is the old space without the
spheres, and the new points have balls around them in which the two sides of the spheres are the
punctured balls. This is surgery along the spheres in the sense of `Published3.IsSphereSurgery`.

## Main results

* `Published3.isCutAlong_of_isOpenEmbedding`, `Published3.frontier_compl_image`: the cut along a
  bicollared surface, and its frontier.
* `Published3.isSphereSurgery_of_centres`: the description by the new points.
-/

namespace Published3

open Metric Set Topology

/-- A product neighbourhood `C : F × ℝ → M` of a surface `C (F × {0})`, given by a parametrisation
of the surface, shows what the space cut along the surface is. -/
theorem isCutAlong_of_isOpenEmbedding {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]
    {C : F × ℝ → M} (hC : IsOpenEmbedding C) (hcl : IsClosed (C '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) :
    Manifold3.IsCutAlong (C '' {p | p.2 = 0}) (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  have hemb : IsEmbedding fun x : F => C (x, 0) :=
    hC.isEmbedding.comp (.of_comp (by fun_prop) continuous_fst .id)
  have hrange : range (fun x : F => C (x, 0)) = C '' {p | p.2 = 0} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, rfl⟩
    · rintro ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩
      exact ⟨x, rfl⟩
  let e : F ≃ₜ C '' {p : F × ℝ | p.2 = 0} := hemb.toHomeomorph.trans (.setCongr hrange)
  have he : ∀ x, (e x : M) = C (x, 0) := fun x => rfl
  have himage : ∀ s : Set ℝ, (fun p : C '' {p : F × ℝ | p.2 = 0} × ℝ => C (e.symm p.1, p.2)) ''
      {p | p.2 ∈ s} = C '' {p | p.2 ∈ s} := fun s => by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(e.symm p.1, p.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(e p.1, p.2), hp, by simp⟩
  refine ⟨fun p => C (e.symm p.1, p.2),
    hC.comp (e.symm.prodCongr (.refl ℝ)).isOpenEmbedding, fun x => ?_, ?_, ?_⟩
  · change C (e.symm x, 0) = x
    rw [← he, e.apply_symm_apply]
  · rwa [himage]
  · rw [himage]

/-- Cutting along a surface with a product neighbourhood `C : F × ℝ → M` makes a new frontier that
consists of the two copies of the surface at the levels `1` and `-1`. -/
theorem frontier_compl_image {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]
    {C : F × ℝ → M} (hC : IsOpenEmbedding C) (hcl : IsClosed (C '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) :
    frontier (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = C '' {p | |p.2| = 1} := by
  have hopen : IsOpen (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) :=
    hC.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)
  have hclos : closure (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) = C '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    have hsub : {p : F × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1} ⊆ {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
      fun p hp => Ioo_subset_Icc_self hp
    refine (closure_minimal (image_mono hsub) hcl).antisymm ?_
    have h := (isOpenMap_snd (X := F)).preimage_closure_eq_closure_preimage continuous_snd
      (Ioo (-1 : ℝ) 1)
    rw [closure_Ioo (by norm_num)] at h
    change C '' (Prod.snd ⁻¹' Icc (-1) 1) ⊆ _
    rw [h]
    exact image_closure_subset_closure_image hC.continuous
  rw [frontier_compl, hopen.frontier_eq, hclos, ← image_sdiff hC.injective]
  congr 1
  ext p
  simp only [mem_sdiff, mem_ofPred_eq, mem_Icc, mem_Ioo, abs_eq (zero_le_one' ℝ)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra! h4
    exact h3 ⟨lt_of_le_of_ne h1 (Ne.symm h4.2), lt_of_le_of_ne h2 h4.1⟩
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- The form in which surgery is often given: for a finite family of bicollared 2-spheres
`C : (ι × S²) × ℝ → M`, the space `N` without its new points is `M` without the spheres, and around
every new point there is a ball whose point `θ u`, for a unit vector `u` and `θ > 0`, is the point
of `M` over the point `u` of the sphere at the level `θ`, or `-θ` for the ball on the other side.
This is surgery along the 2-spheres. -/
theorem isSphereSurgery_of_centres {ι M N : Type*} [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
    {C : (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → M} (hC : IsOpenEmbedding C)
    (hcl : IsClosed (C '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) {i : N → M}
    {g : (ι × Bool) × EuclideanSpace ℝ (Fin 3) → N} (hg : IsOpenEmbedding g)
    (hi : IsOpenEmbedding ((g '' {p | p.2 = 0})ᶜ.domRestrict i))
    (hir : i '' (g '' {p | p.2 = 0})ᶜ = (C '' {p | p.2 = 0})ᶜ)
    (hgC : ∀ k e (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ : ℝ), 0 < θ →
      i (g ((k, e), θ • (u : EuclideanSpace ℝ (Fin 3)))) = C ((k, u), cond e θ (-θ))) :
    IsSphereSurgery (C '' {p | p.2 = 0}) N := by
  have hcut := isCutAlong_of_isOpenEmbedding hC hcl
  have hfr := frontier_compl_image hC hcl
  set B := g '' {p : (ι × Bool) × EuclideanSpace ℝ (Fin 3) | p.2 = 0} with hBdef
  set X := (C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hXdef
  have hgB : ∀ p, g p ∈ B ↔ p.2 = 0 := fun p => hg.injective.mem_set_image
  have hinj : InjOn i Bᶜ := injOn_iff_injective.2 hi.injective
  -- the value of `i` on the ball, in terms of the norm
  have hgC' : ∀ k e (x : EuclideanSpace ℝ (Fin 3)), x ≠ 0 → ∃ u,
      i (g ((k, e), x)) = C ((k, u), cond e ‖x‖ (-‖x‖)) := by
    intro k e x hx
    refine ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩, ?_⟩
    rw [← hgC k e _ ‖x‖ (norm_pos_iff.2 hx), smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
  have hlev : ∀ z ∈ Bᶜ, ∀ k u t, i z = C ((k, u), t) →
      ∃ e, ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = |t| ∧ z = g ((k, e), x) := by
    intro z hz k u t hzt
    have ht : t ≠ 0 := fun h => (hir.subset ⟨z, hz, rfl⟩) ⟨((k, u), t), h, hzt.symm⟩
    have hx : |t| • (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      rw [← norm_ne_zero_iff]
      simpa [norm_smul] using ht
    refine ⟨decide (0 < t), |t| • (u : EuclideanSpace ℝ (Fin 3)), by simp [norm_smul],
      hinj hz (fun h => hx ((hgB _).1 h)) ?_⟩
    rw [hgC _ _ _ _ (abs_pos.2 ht), hzt]
    congr 2
    rcases ht.lt_or_gt with h | h
    · simp [h.not_gt, abs_of_neg h]
    · simp [h, abs_of_pos h]
  let e := hi.isEmbedding.toHomeomorph
  have hXr : ∀ y : X, (y : M) ∈ range (Bᶜ.domRestrict i) := fun y => by
    rw [range_domRestrict, hir]
    rintro ⟨p, hp, hpy⟩
    exact y.2 ⟨p, by simp [show p.2 = 0 from hp], hpy⟩
  let j : X → N := fun y => (e.symm ⟨y, hXr y⟩).1
  have hij : ∀ y, i (j y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply ⟨y, hXr y⟩)
  have hjB : ∀ y, j y ∈ Bᶜ := fun y => (e.symm ⟨y, hXr y⟩).2
  have hjemb : IsEmbedding j := IsEmbedding.subtypeVal.comp
    (e.symm.isEmbedding.comp (IsEmbedding.subtypeVal.codRestrict _ hXr))
  -- a point of `N` lies in the image of `X` when it is not in an open unit ball
  have hjr : ∀ z, z ∈ range j ↔ z ∉ g '' {p | ‖p.2‖ < 1} := by
    intro z
    constructor
    · rintro ⟨y, rfl⟩ ⟨⟨⟨k, e'⟩, x⟩, hx, hxy⟩
      have hx0 : x ≠ 0 := fun h => hjB y (hxy ▸ (hgB _).2 h)
      obtain ⟨u, hu⟩ := hgC' k e' x hx0
      refine y.2 ⟨((k, u), cond e' ‖x‖ (-‖x‖)), ?_, (hu.symm.trans (congrArg i hxy)).trans (hij y)⟩
      rw [mem_ofPred_eq, mem_Ioo, ← abs_lt]
      cases e' <;> simpa using hx
    · intro hz
      have hzB : z ∈ Bᶜ := by
        rintro ⟨p, hp, rfl⟩
        exact hz ⟨p, by simp [show p.2 = 0 from hp], rfl⟩
      have hzX : i z ∈ X := by
        rintro ⟨⟨⟨k, u⟩, t⟩, ht, htz⟩
        obtain ⟨e', x, hx, rfl⟩ := hlev z hzB k u t htz.symm
        exact hz ⟨((k, e'), x), hx.trans_lt (abs_lt.2 ht), rfl⟩
      exact ⟨⟨i z, hzX⟩, hinj (hjB _) hzB (hij _)⟩
  have hjcl : IsClosedEmbedding j := by
    refine ⟨hjemb, ?_⟩
    have h : range j = (g '' {p | ‖p.2‖ < 1})ᶜ := Set.ext hjr
    rw [h]
    exact (hg.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (ι × Bool)
  let b : Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N := fun p => g (f.symm p.1, p.2)
  have hbc : Continuous b := hg.continuous.comp
    (.prodMk ((continuous_of_discreteTopology (f := f.symm)).comp continuous_fst) (by fun_prop))
  have hbinj : Function.Injective b := fun p q h => by
    have h' := Prod.ext_iff.1 (hg.injective h)
    exact Prod.ext (f.symm.injective h'.1) (Subtype.ext h'.2)
  have hbr : ∀ z, z ∈ range b ↔ z ∈ g '' {p | ‖p.2‖ ≤ 1} := by
    intro z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(f.symm p.1, p.2), mem_closedBall_zero_iff.1 p.2.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(f p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩), by simp [b]⟩
  -- the balls and `X` meet in the unit spheres
  have hmeet : range j ∩ range b = g '' {p | ‖p.2‖ = 1} := by
    ext z
    rw [mem_inter_iff, hjr, hbr]
    constructor
    · rintro ⟨h1, p, hp, rfl⟩
      exact ⟨p, le_antisymm hp (not_lt.1 fun h => h1 ⟨p, h, rfl⟩), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨fun ⟨q, hq, hqp⟩ => ?_, p, (show ‖p.2‖ = 1 from hp).le, rfl⟩
      rw [hg.injective hqp] at hq
      exact (show ‖p.2‖ < 1 from hq).ne hp
  refine ⟨X, n, j, b, hcut, hjcl, hbc.isClosedEmbedding hbinj, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ g '' {p | ‖p.2‖ < 1}
    · obtain ⟨p, hp, rfl⟩ := hz
      exact Or.inr ((hbr _).2 ⟨p, (show ‖p.2‖ < 1 from hp).le, rfl⟩)
    · exact Or.inl ((hjr z).2 hz)
  · rw [hmeet]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(f p.1, ⟨p.2, mem_closedBall_zero_iff.2 (show ‖p.2‖ = 1 from hp).le⟩), hp,
        by simp [b]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(f.symm p.1, p.2), hp, rfl⟩
  · rw [hmeet]
    ext z
    constructor
    · rintro ⟨⟨⟨k, e'⟩, x⟩, hx, rfl⟩
      have hx1 : ‖x‖ = 1 := hx
      obtain ⟨y, hy⟩ := (hjr (g ((k, e'), x))).2 fun ⟨q, hq, hqp⟩ => by
        rw [hg.injective hqp] at hq
        exact (show ‖x‖ < 1 from hq).ne hx1
      refine ⟨y, ?_, hy⟩
      obtain ⟨u, hu⟩ := hgC' k e' x fun h => by simp [h] at hx1
      rw [mem_preimage, hfr, ← hij y, hy, hu]
      exact ⟨((k, u), cond e' ‖x‖ (-‖x‖)), by cases e' <;> simp [hx1], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, hfr] at hy
      obtain ⟨⟨⟨k, u⟩, t⟩, ht, hty⟩ := hy
      obtain ⟨e', x, hx, hxy⟩ := hlev (j y) (hjB y) k u t ((hij y).trans hty.symm)
      exact ⟨((k, e'), x), hx.trans ht, hxy.symm⟩

end Published3
