/-
The result of a Dehn surgery on a link is a 3-manifold.
-/
import Canon.Lemmas.Manifold3.DehnSurgeryManifold

/-!
# The result of a Dehn surgery on a link is a 3-manifold

A result of a Dehn surgery on a link with any number of components in a Hausdorff 3-manifold is
locally homeomorphic to the Euclidean 3-space.  It is homeomorphic to the space obtained by gluing
solid tori to the exterior along parametrisations of the boundary tori of the tube; away from the
seams this space looks like the exterior or like an open solid torus, and the seams have a
two-sided collar.

* `GluedSpace.homeomorphOfClosedCover`: a space covered by two closed embeddings that meet
  exactly along the seam is the glued space.
* `Manifold3.IsDehnSurgery.exists_openPartialHomeomorph`: every point of a result of a Dehn
  surgery on a link in a Hausdorff 3-manifold has a chart with values in `ℝ³`.
-/

open scoped Manifold NNReal
open Set Metric Topology

namespace GluedSpace

variable {A B N : Type*} {a : N → A} {b : N → B} [TopologicalSpace A] [TopologicalSpace B]

/-- Recognition of a glued space without compactness: a space covered by the images of two closed
embeddings that meet exactly along the seam is homeomorphic to the glued space. -/
noncomputable def homeomorphOfClosedCover {Y : Type*} [TopologicalSpace Y] {f : A → Y} {g : B → Y}
    (h : ∀ y, f (a y) = g (b y)) (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g)
    (hfg : ∀ x z, f x = g z → ∃ y, x = a y ∧ z = b y) (hcov : range f ∪ range g = univ) :
    GluedSpace a b ≃ₜ Y :=
  (Equiv.ofBijective (desc f g h)
    ⟨desc_injective h hf.injective hg.injective hfg,
      desc_surjective h hcov⟩).toHomeomorphOfContinuousClosed
    (continuous_desc h hf.continuous hg.continuous) (by
      intro C hC
      have himg : desc f g h '' C = f '' (inl a b ⁻¹' C) ∪ g '' (inr a b ⁻¹' C) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
          · exact Or.inl ⟨p, hx, rfl⟩
          · exact Or.inr ⟨q, hx, rfl⟩
        · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
          · exact ⟨inl a b p, hp, rfl⟩
          · exact ⟨inr a b q, hq, rfl⟩
      change IsClosed (desc f g h '' C)
      rw [himg]
      exact (hf.isClosedMap _ (hC.preimage continuous_inl)).union
        (hg.isClosedMap _ (hC.preimage continuous_inr)))

end GluedSpace

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- A space obtained from the exterior of a link in a Hausdorff 3-manifold by attaching solid tori
along the boundary tori of a tube is locally homeomorphic to the Euclidean 3-space: away from the
seams it looks like the exterior or like an open solid torus, and each seam has a two-sided
collar. -/
theorem exists_openPartialHomeomorph_of_isDehnFillingGluing [T2Space M] (T : Knot.Tube L)
    {W : Type*} [TopologicalSpace W] {j : T.exterior → W}
    {g : Fin n → closedBall (0 : ℂ) 1 × Circle → W} {c : Fin n → Circle → T.exterior}
    (h : IsDehnFillingGluing j g (fun i => Subtype.val ⁻¹' T.boundaryTorus i) c) (w : W) :
    ∃ e : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3)), w ∈ e.source := by
  obtain ⟨hj, hg, hdisj, hcov, hint, hbd, -⟩ := h
  -- the solid tori, taken together
  have hGc : Continuous fun z : Fin n × (closedBall (0 : ℂ) 1 × Circle) => g z.1 z.2 :=
    continuous_prod_of_discrete_left.2 fun i => (hg i).continuous
  have hGi : Function.Injective
      fun z : Fin n × (closedBall (0 : ℂ) 1 × Circle) => g z.1 z.2 := by
    rintro ⟨i, z⟩ ⟨k, z'⟩ hzz
    have hik : i = k := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj i k hne) ⟨z, rfl⟩ ⟨z', hzz.symm⟩
    subst hik
    have hz : z = z' := (hg i).injective hzz
    rw [hz]
  have hG : IsClosedEmbedding
      fun z : Fin n × (closedBall (0 : ℂ) 1 × Circle) => g z.1 z.2 := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap hGc hGi fun C hC => ?_
    have himg : (fun z : Fin n × (closedBall (0 : ℂ) 1 × Circle) => g z.1 z.2) '' C =
        ⋃ i, g i '' (Prod.mk i ⁻¹' C) := by
      ext y
      constructor
      · rintro ⟨⟨i, z⟩, hz, rfl⟩
        exact mem_iUnion.2 ⟨i, z, hz, rfl⟩
      · intro hy
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
        exact ⟨(i, z), hz, rfl⟩
    rw [himg]
    exact isClosed_iUnion_of_finite fun i =>
      (hg i).isClosedMap _ (hC.preimage (by fun_prop))
  -- the seam
  have hex : ∀ y : Fin n × (Circle × Circle), ∃ x : T.exterior,
      (x : M) ∈ T.boundaryTorus y.1 ∧ j x = g y.1 (torusToSolidTorus y.2) := fun y => by
    have h1 : g y.1 (torusToSolidTorus y.2) ∈ j '' (Subtype.val ⁻¹' T.boundaryTorus y.1) := by
      rw [← hbd y.1]
      exact ⟨_, (Set.ext_iff.1 range_torusToSolidTorus _).1 ⟨y.2, rfl⟩, rfl⟩
    obtain ⟨x, hx, hjx⟩ := h1
    exact ⟨x, hx, hjx⟩
  choose a ha_mem ha using hex
  let b : Fin n × (Circle × Circle) → Fin n × (closedBall (0 : ℂ) 1 × Circle) :=
    fun y => (y.1, torusToSolidTorus y.2)
  have hbc : Continuous b :=
    continuous_fst.prodMk (isEmbedding_torusToSolidTorus.continuous.comp continuous_snd)
  have hbi : Function.Injective b := by
    rintro ⟨i, y⟩ ⟨k, y'⟩ h
    have h1 : i = k := congrArg Prod.fst h
    have h2 : torusToSolidTorus y = torusToSolidTorus y' := congrArg Prod.snd h
    rw [h1, isEmbedding_torusToSolidTorus.injective h2]
  have hb : IsClosedEmbedding b := hbc.isClosedEmbedding hbi
  have hac : Continuous a := by
    rw [hj.isEmbedding.continuous_iff]
    have h1 : j ∘ a = (fun z : Fin n × (closedBall (0 : ℂ) 1 × Circle) => g z.1 z.2) ∘ b :=
      funext ha
    rw [h1]
    exact hGc.comp hbc
  have hai : Function.Injective a := fun y y' h => hbi (hGi (by
    show g y.1 (torusToSolidTorus y.2) = g y'.1 (torusToSolidTorus y'.2)
    rw [← ha y, ← ha y', h]))
  have ha_ce : IsClosedEmbedding a := hac.isClosedEmbedding hai
  have ha_surj : ∀ (i : Fin n) (x : T.exterior), (x : M) ∈ T.boundaryTorus i →
      ∃ y, a (i, y) = x := by
    intro i x hx
    have h1 : j x ∈ g i '' {z | ‖(z.1 : ℂ)‖ = 1} := by
      rw [hbd i]
      exact ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hgz⟩ := h1
    obtain ⟨y, rfl⟩ : z ∈ range torusToSolidTorus := by
      rw [range_torusToSolidTorus]
      exact hz
    exact ⟨y, hj.injective ((ha (i, y)).trans hgz)⟩
  have hfg : ∀ (x : T.exterior) (z : Fin n × (closedBall (0 : ℂ) 1 × Circle)),
      j x = g z.1 z.2 → ∃ y, x = a y ∧ z = b y := by
    rintro x ⟨i, z⟩ hxz
    have h1 : j x ∈ j '' (Subtype.val ⁻¹' T.boundaryTorus i) := by
      rw [← hint i]
      exact ⟨⟨x, rfl⟩, ⟨z, hxz.symm⟩⟩
    obtain ⟨x', hx', hjx'⟩ := h1
    have hxx' : x' = x := hj.injective hjx'
    subst hxx'
    obtain ⟨y, hy⟩ := ha_surj i x' hx'
    refine ⟨(i, y), hy.symm, ?_⟩
    have h2 : g i z = g i (torusToSolidTorus y) := by
      rw [← ha (i, y), hy]
      exact hxz.symm
    show (i, z) = (i, torusToSolidTorus y)
    rw [(hg i).injective h2]
  have hcov' : range j ∪
      range (fun z : Fin n × (closedBall (0 : ℂ) 1 × Circle) => g z.1 z.2) = univ := by
    rw [← hcov]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨i, z⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, z, rfl⟩
    · intro hy
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
      exact ⟨(i, z), rfl⟩
  let e := GluedSpace.homeomorphOfClosedCover (a := a) (b := b) ha hj hG hfg hcov'
  -- the collars of the seam on both sides
  have hφ : ∀ i, ∃ κ : ℝ≥0 × (Circle × Circle) → T.exterior, IsOpenEmbedding κ ∧
      (∀ y, κ (0, y) = a (i, y)) ∧ ∀ x, (κ x : M) ∈ range (T i) := fun i =>
    T.exists_isOpenEmbedding_collar i (φ := fun y => a (i, y))
      (hac.comp (continuous_const.prodMk continuous_id))
      (fun y y' h => congrArg Prod.snd (hai h)) (by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact ha_mem (i, y)
        · intro hx
          exact ha_surj i x hx)
  choose κ hκ hκ0 hκr using hφ
  let σ : ℝ≥0 × (Fin n × (Circle × Circle)) ≃ₜ Fin n × (ℝ≥0 × (Circle × Circle)) :=
    { toFun := fun x => (x.2.1, (x.1, x.2.2))
      invFun := fun x => (x.2.1, (x.1, x.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c₁ : ℝ≥0 × (Fin n × (Circle × Circle)) → T.exterior := fun x => κ x.2.1 (x.1, x.2.2)
  let c₂ : ℝ≥0 × (Fin n × (Circle × Circle)) → Fin n × (closedBall (0 : ℂ) 1 × Circle) :=
    fun x => (x.2.1, Complex.solidTorusCollar (x.1, x.2.2))
  have hc₁ : IsOpenEmbedding c₁ := by
    have hcont : Continuous c₁ := by
      have h1 : Continuous fun q : Fin n × (ℝ≥0 × (Circle × Circle)) => κ q.1 q.2 :=
        continuous_prod_of_discrete_left.2 fun i => (hκ i).continuous
      exact h1.comp σ.continuous
    have hopen : IsOpenMap c₁ := by
      have h1 : IsOpenMap fun q : Fin n × (ℝ≥0 × (Circle × Circle)) => κ q.1 q.2 :=
        isOpenMap_prod_of_discrete_left.2 fun i => (hκ i).isOpenMap
      exact h1.comp σ.isOpenMap
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont ?_ hopen
    rintro ⟨s, i, y⟩ ⟨s', k, y'⟩ hh
    have hh' : κ i (s, y) = κ k (s', y') := hh
    obtain ⟨p, hp⟩ := hκr i (s, y)
    obtain ⟨p', hp'⟩ := hκr k (s', y')
    have hik : i = k := (T.injective (hp.trans ((congrArg Subtype.val hh').trans hp'.symm))).1
    subst hik
    have h2 := (hκ i).injective hh'
    rw [Prod.mk.injEq] at h2
    rw [h2.1, h2.2]
  have hc₂ : IsOpenEmbedding c₂ :=
    (IsOpenEmbedding.id.prodMap Complex.isOpenEmbedding_solidTorusCollar).comp σ.isOpenEmbedding
  have h₁ : ∀ y, c₁ (0, y) = a y := fun y => hκ0 y.1 y.2
  have h₂ : ∀ y, c₂ (0, y) = b y := fun y =>
    Prod.ext rfl (Complex.solidTorusCollar_zero y.2)
  have key : ∀ x : GluedSpace a b,
      ∃ e' : OpenPartialHomeomorph (GluedSpace a b) (EuclideanSpace ℝ (Fin 3)),
        x ∈ e'.source := by
    intro x
    rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₁ := c₁) (c₂ := c₂) h₁ x
      with ⟨u, rfl⟩ | ⟨p, rfl⟩ | ⟨v, rfl⟩
    · refine exists_openPartialHomeomorph_of_isOpenEmbedding
        (GluedSpace.isOpenEmbedding_inl_compl ha_ce hb) u ?_
      have hf : IsOpenEmbedding
          (fun x : ((range a)ᶜ : Set T.exterior) => ((x : T.exterior) : M)) := by
        refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
        have hr : range (fun x : ((range a)ᶜ : Set T.exterior) => ((x : T.exterior) : M)) =
            T.closedTubeᶜ := by
          ext m
          constructor
          · rintro ⟨x, rfl⟩ hm
            rw [T.closedTube_eq] at hm
            rcases hm with hm | hm
            · exact x.1.2 hm
            · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
              obtain ⟨y, hy⟩ := ha_surj i x.1 hi
              exact x.2 ⟨(i, y), hy⟩
          · intro hm
            have hext : m ∈ T.exterior := fun h => hm (by
              rw [T.closedTube_eq]
              exact Or.inl h)
            refine ⟨⟨⟨m, hext⟩, ?_⟩, rfl⟩
            rintro ⟨y, hy⟩
            apply hm
            rw [T.closedTube_eq]
            refine Or.inr (mem_iUnion.2 ⟨y.1, ?_⟩)
            have h3 := ha_mem y
            rw [hy] at h3
            exact h3
        rw [hr]
        exact T.isCompact_closedTube.isClosed.isOpen_compl
      exact exists_openPartialHomeomorph_of_isOpenEmbedding_chartedSpace hf u
    · refine exists_openPartialHomeomorph_of_isOpenEmbedding
        (GluedSpace.isOpenEmbedding_bicollar hai hbi hc₁ hc₂ h₁ h₂) p ?_
      obtain ⟨s, i, y⟩ := p
      have hι : IsOpenEmbedding (fun q : ℝ × (Circle × Circle) =>
          ((q.1, (i, q.2)) : ℝ × (Fin n × (Circle × Circle)))) := by
        refine IsOpenEmbedding.id.prodMap
          (IsOpenEmbedding.of_continuous_injective_isOpenMap
            (continuous_const.prodMk continuous_id) (fun q q' h => congrArg Prod.snd h)
            fun U hU => ?_)
        have h3 : (fun q : Circle × Circle => (i, q)) '' U = ({i} : Set (Fin n)) ×ˢ U := by
          ext q
          constructor
          · rintro ⟨q', hq', rfl⟩
            exact ⟨rfl, hq'⟩
          · rintro ⟨hq1, hq2⟩
            exact ⟨q.2, hq2, Prod.ext hq1.symm rfl⟩
        rw [h3]
        exact (isOpen_discrete _).prod hU
      exact exists_openPartialHomeomorph_of_isOpenEmbedding hι (s, y)
        (exists_openPartialHomeomorph_real_prod_torus (s, y))
    · refine exists_openPartialHomeomorph_of_isOpenEmbedding
        (GluedSpace.isOpenEmbedding_inr_compl ha_ce hb) v ?_
      have hS : IsClosedEmbedding
          (fun z : Fin n × (closedBall (0 : ℂ) 1 × Circle) => T.solidTorusMap z.1 z.2) :=
        (continuous_prod_of_discrete_left.2 fun i =>
          T.continuous_solidTorusMap i).isClosedEmbedding (by
            rintro ⟨i, z⟩ ⟨k, z'⟩ h
            have h' : T.solidTorusMap i z = T.solidTorusMap k z' := h
            obtain ⟨h1, h2⟩ := T.solidTorusMap_eq_iff.1 h'
            rw [h1, h2])
      have hf : IsOpenEmbedding
          (fun z : ((range b)ᶜ : Set (Fin n × (closedBall (0 : ℂ) 1 × Circle))) =>
            T.solidTorusMap z.1.1 z.1.2) := by
        refine ⟨hS.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
        have hr : range (fun z : ((range b)ᶜ :
            Set (Fin n × (closedBall (0 : ℂ) 1 × Circle))) => T.solidTorusMap z.1.1 z.1.2) =
            T.openTube := by
          ext m
          constructor
          · rintro ⟨⟨⟨i, z⟩, hz⟩, rfl⟩
            have h1 : ‖(z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.1.2
            have h2 : ‖(z.1 : ℂ)‖ ≠ 1 := fun h => by
              obtain ⟨y, hy⟩ : z ∈ range torusToSolidTorus := by
                rw [range_torusToSolidTorus]
                exact h
              exact hz ⟨(i, y), by rw [← hy]⟩
            exact mem_iUnion.2 ⟨i, (Complex.arg (z.2 : ℂ), (z.1 : ℂ)),
              ⟨mem_univ _, mem_ball_zero_iff.2 (lt_of_le_of_ne h1 h2)⟩, rfl⟩
          · intro hm
            obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hm
            have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
            refine ⟨⟨(i, (⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, Circle.exp t)), ?_⟩,
              T.solidTorusMap_exp i _ t⟩
            rintro ⟨y, hy⟩
            have h3 : torusToSolidTorus y.2 =
                (⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, Circle.exp t) := congrArg Prod.snd hy
            have h4 : ‖((torusToSolidTorus y.2).1 : ℂ)‖ = 1 :=
              (Set.ext_iff.1 range_torusToSolidTorus _).1 ⟨y.2, rfl⟩
            rw [h3] at h4
            exact hw'.ne h4
        rw [hr]
        exact T.isOpen_openTube
      exact exists_openPartialHomeomorph_of_isOpenEmbedding_chartedSpace hf v
  obtain ⟨e', he'⟩ := key (e.symm w)
  have h1 := exists_openPartialHomeomorph_of_isOpenEmbedding e.isOpenEmbedding (e.symm w)
    ⟨e', he'⟩
  rwa [e.apply_symm_apply] at h1

/-- A result of a Dehn surgery on a link, with any number of components, in a Hausdorff 3-manifold
is locally homeomorphic to the Euclidean 3-space: every point of it has a chart with values in
`ℝ³`. -/
theorem IsDehnSurgery.exists_openPartialHomeomorph [T2Space M] {T : Knot.Tube L}
    {p q : Fin n → ℤ} {W : Type*} [TopologicalSpace W] (h : IsDehnSurgery T p q W) (w : W) :
    ∃ e : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3)), w ∈ e.source := by
  obtain ⟨c, -, -, -, j, g, hg⟩ := h
  exact exists_openPartialHomeomorph_of_isDehnFillingGluing T hg w

end Manifold3
