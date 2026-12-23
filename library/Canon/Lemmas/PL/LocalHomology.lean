/-
Piecewise-linear orientability in local homology.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.PL.SignExtension
import Canon.Lemmas.PL.SimplexOrientable
import Canon.Lemmas.TopManifold.InteriorFamily
import Canon.Lemmas.TopManifold.ModelWithCorners

/-!
# Piecewise-linear orientability in local homology

A piecewise-linear manifold is orientable, in the sense of `PL.IsOrientableB`, when its charts have
coherent signs.  A topological manifold `M` of dimension `n` is oriented by generators `α_x` of the
infinite cyclic groups `H_n(M, M ∖ {x}; ℤ)` at the points `x` of its interior, which near every
point are the images of one class.  Here the two notions are shown to agree.

The affine simplices of a chart around `x` whose frames have a fixed orientation give a generator of
`H_n(M, M ∖ {x}; ℤ)`.  Under an affine change of coordinates it is multiplied by the sign of the
determinant.  A piecewise-linear change of coordinates is affine near points arbitrarily close to
`x`, and generators that come from classes near `x` are equal at `x` when they are equal at one of
these points; so it multiplies the generator by its orientation character
(`PL.hasSimplexClass_change`).  Hence the signs of the charts of an orientable manifold give
coherent generators, and coherent generators give signs of the charts at the interior points, which
extend to the boundary (`PL.isOrientableB_of_sign_on`).

## Main results

* `PL.isOrientableB_iff_exists_homologyAlong`: a piecewise-linear manifold is orientable exactly
  when the groups `H_n(M, M ∖ {x}; ℤ)` at its interior points have coherent generators.
* `PL.isOrientableB_iff_nonempty_topManifoldOrientation`: it is orientable exactly when it is
  orientable as a topological manifold, in the sense of `TopManifold.Orientation`.
-/

open Module AlgebraicTopology Set Filter Topology
open scoped Manifold

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ}

/-- **The class under an affine change of coordinates.**  Let `g` and `g'` be two topological
charts, seen as maps from open subsets of a normed space of dimension `n ≠ 0`, and let `a` be an
affine automorphism with linear part `L` such that `g = g' ∘ a` near `p`.  If the affine simplices
around `p` with frames of the orientation `ω`, read through `g`, have the class `κ`, then the affine
simplices around `a p` with frames of the image orientation, read through `g'`, have the class
`κ`. -/
theorem HasSimplexClass.of_eventually_eq_affine (hF : finrank ℝ F = n) (hn : n ≠ 0)
    {D D' : Set F} {g g' : F → X} {hg : ContinuousOn g D} {hg' : ContinuousOn g' D'} {x : X}
    {ω : Orientation ℝ F (Fin n)} {κ : homologyAlong ℤ ({x} : Set X) n}
    (h : HasSimplexClass hg x ω κ) (hD : IsOpen D) (hinj : InjOn g D) (hD' : IsOpen D') {p : F}
    (hp : p ∈ D) (hpx : g p = x) (a : F →ᵃ[ℝ] F) (L : F ≃ₗ[ℝ] F) (hL : L = a.linear)
    (hap : a p ∈ D') (hga : ∀ᶠ q in 𝓝 p, g q = g' (a q)) :
    HasSimplexClass hg' x (Orientation.map (Fin n) L ω) κ := by
  subst hpx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hD.mem_nhds hp)
    (inter_mem hga (a.continuous_of_finiteDimensional.continuousAt (hD'.mem_nhds hap))))
  obtain ⟨-, -, t₀, -, ht₀, -⟩ := id h
  obtain ⟨w, hwω, hsub⟩ := exists_basis_simplexAround_subset_ball hF hn p ω hr t₀
  set b := simplexAround p w t₀
  have hw : ∀ i, w i = b i.succ - b 0 := fun i => (simplexAround_succ_sub p w t₀ i).symm
  have hb₀ : SingularSimplex.affine b t₀ = p :=
    sum_smul_simplexAround p w (stdSimplex.sum_eq_one t₀)
  have hab : ∀ t, SingularSimplex.affine (a ∘ b) t = a (SingularSimplex.affine b t) := by
    intro t
    have h1 := Finset.univ.map_affineCombination b t (stdSimplex.sum_eq_one t) a
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (stdSimplex.sum_eq_one t),
      Finset.affineCombination_eq_linear_combination _ _ _ (stdSimplex.sum_eq_one t)] at h1
    exact h1.symm
  have hb : ∀ t, SingularSimplex.affine b t ∈ D := fun t => (hball (hsub t)).1
  have hb' : ∀ t, SingularSimplex.affine (a ∘ b) t ∈ D' := fun t => by
    rw [hab]
    exact (hball (hsub t)).2.2
  have hcl := h.relChainClass_eq hD hinj b hb t₀ ht₀ (congrArg g hb₀) w hw hwω
  refine ⟨a ∘ b, hb', t₀, w.map L, ht₀, ?_, fun i => ?_, ?_, ?_⟩
  · rw [hab, hb₀, (hball (Metric.mem_ball_self hr)).2.1]
  · rw [Basis.map_apply, hw i, ← LinearEquiv.coe_coe, hL, map_sub, Function.comp_apply,
      Function.comp_apply]
    have h1 := a.linearMap_vsub (b i.succ) (b 0)
    rw [vsub_eq_sub, vsub_eq_sub, map_sub] at h1
    exact h1
  · rw [Basis.orientation_map, hwω]
  · rw [← hcl]
    have h2 : affineSimplexOn hg' (a ∘ b) hb' = affineSimplexOn hg b hb :=
      congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => by
        change g' (SingularSimplex.affine (a ∘ b) t) = g (SingularSimplex.affine b t)
        rw [hab, (hball (hsub t)).2.1])
    rw [h2]

end AlgebraicTopology

namespace PL

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph M H)

/-- The inverse of a chart is continuous on the interior of its target in the model vector
space. -/
theorem continuousOn_extend_symm_interior :
    ContinuousOn (e.extend I).symm (interior (e.extend I).target) :=
  e.continuousOn_extend_symm.mono interior_subset

/-- The inverse of a chart is injective on the interior of its target in the model vector space. -/
theorem injOn_extend_symm_interior :
    InjOn (e.extend I).symm (interior (e.extend I).target) :=
  (e.extend I).symm.injOn.mono interior_subset

/-- The inverse of a chart maps the open subsets of the interior of its target in the model vector
space to open sets. -/
theorem isOpen_extend_symm_image {V : Set E} (hV : V ⊆ interior (e.extend I).target)
    (hVo : IsOpen V) : IsOpen ((e.extend I).symm '' V) := by
  rw [(e.extend I).symm_image_eq_source_inter_preimage (hV.trans interior_subset)]
  exact e.isOpen_extend_preimage' hVo

variable {I e}

/-- A chart sends the interior points of its domain to interior points of its target. -/
theorem extend_mem_interior_target [FiniteDimensional ℝ E] [ChartedSpace H M] {x : M}
    (hx : x ∈ e.source) (hxi : I.IsInteriorPoint x) :
    e.extend I x ∈ interior (e.extend I).target :=
  e.mem_interior_extend_target (e.map_source hx)
    ((Brouwer.isInteriorPoint_iff_of_mem_source I e hx).1 hxi)

end Chart

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Arbitrarily close to an interior point there are points near which a piecewise-linear coordinate
change is a single affine map, whose determinant has the sign of the orientation character. -/
theorem exists_mem_eventually_eq_affine {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ (plGroupoid I).maximalAtlas M) (he' : e' ∈ (plGroupoid I).maximalAtlas M) {x : M}
    (hx : x ∈ e.source ∩ e'.source) (hxi : I.IsInteriorPoint x) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ y ∈ N ∩ (e.source ∩ e'.source), I.IsInteriorPoint y ∧ ∃ a : E →ᵃ[ℝ] E,
      0 < ((transitionSign I e e' x : ℤ) : ℝ) * LinearMap.det a.linear ∧
        a (e.extend I y) = e'.extend I y ∧
          ∀ᶠ q in 𝓝 (e.extend I y), (e.extend I).symm q = (e'.extend I).symm (a q) := by
  obtain ⟨u, hu, A, hA, hsel⟩ := transitionSign_spec he he' hx
  set O : Set H := (e.target ∩ e.symm ⁻¹' (interior N ∩ e'.source)) ∩ interior u
  have hO : IsOpen O :=
    (e.isOpen_inter_preimage_symm (isOpen_interior.inter e'.open_source)).inter isOpen_interior
  have hxO : e x ∈ O := ⟨⟨e.map_source hx.1, by
    rw [mem_preimage, e.left_inv hx.1]
    exact ⟨mem_interior_iff_mem_nhds.2 hN, hx.2⟩⟩, mem_interior_iff_mem_nhds.2 hu⟩
  set W : Set E := interior (range I) ∩ I.symm ⁻¹' O
  have hW : IsOpen W := isOpen_interior.inter (hO.preimage I.continuous_symm)
  have hWx : I (e x) ∈ W := ⟨(Brouwer.isInteriorPoint_iff_of_mem_source I e hx.1).1 hxi, by
    rwa [mem_preimage, I.left_inv]⟩
  obtain ⟨a, ha, W₀, hW₀, hW₀o, ⟨q, hq⟩, hWa⟩ := exists_isOpen_eqOn_of_selection
    (G := fun p => I (e' (e.symm (I.symm p)))) A hW ⟨_, hWx⟩
    (I.continuous.comp_continuousOn (e'.continuousOn.comp (e.continuousOn_symm.comp
      I.continuous_symm.continuousOn fun p hp => hp.2.1.1) fun p hp => hp.2.1.2.2)) fun p hp => by
        obtain ⟨a, ha, hpa⟩ := hsel (I.symm p) (interior_subset hp.2.2)
        exact ⟨a, ha, by simpa [I.right_inv (interior_subset hp.1)] using hpa⟩
  have hqW := hW₀ hq
  have hqe : e.extend I (e.symm (I.symm q)) = q := by
    simp [e.right_inv hqW.2.1.1, I.right_inv (interior_subset hqW.1)]
  refine ⟨e.symm (I.symm q), ⟨interior_subset hqW.2.1.2.1, e.map_target hqW.2.1.1,
    hqW.2.1.2.2⟩, ?_, a, hA a ha, ?_, ?_⟩
  · rw [Brouwer.isInteriorPoint_iff_of_mem_source I e (e.map_target hqW.2.1.1)]
    change e.extend I (e.symm (I.symm q)) ∈ interior (range I)
    rw [hqe]
    exact hqW.1
  · rw [hqe, ← hWa q hq]
    simp
  · rw [hqe]
    filter_upwards [hW₀o.mem_nhds hq] with p hp
    rw [← hWa p hp]
    simp [e'.left_inv (hW₀ hp).2.1.2.2]

/-- In a manifold with corners the interior has a nonempty connected trace on arbitrarily small
neighbourhoods of every point. -/
theorem exists_nhds_isPreconnected_inter_interior (I : ModelWithCorners ℝ E H) (x : M) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W ∩ I.interior M) ∧ (W ∩ I.interior M).Nonempty := by
  set c := chartAt H x
  have hxc : x ∈ c.source := mem_chart_source H x
  have hmem : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hxc))
      ((c.continuousAt_symm (c.map_source hxc)) (by rwa [c.left_inv hxc]))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (I.image_mem_nhdsWithin hmem)
  have hW : c.source ∩ c ⁻¹' (I ⁻¹' Metric.ball (I (c x)) r) ∈ 𝓝 x :=
    inter_mem (c.open_source.mem_nhds hxc)
      ((c.continuousAt hxc) (I.continuousAt (Metric.ball_mem_nhds _ hr)))
  have htrace : c.source ∩ c ⁻¹' (I ⁻¹' Metric.ball (I (c x)) r) ∩ I.interior M =
      (c.extend I).symm '' (Metric.ball (I (c x)) r ∩ interior (range I)) := by
    ext y
    constructor
    · rintro ⟨⟨hy, hyr⟩, hyi⟩
      exact ⟨c.extend I y, ⟨hyr, (Brouwer.isInteriorPoint_iff_of_mem_source I c hy).1 hyi⟩,
        c.extend_left_inv hy⟩
    · rintro ⟨q, ⟨hqr, hqi⟩, rfl⟩
      obtain ⟨h, hh, rfl⟩ := hsub ⟨hqr, interior_subset hqi⟩
      have h1 : (c.extend I).symm (I h) = c.symm h := by simp
      rw [h1]
      have h2 : c.symm h ∈ c.source := c.map_target hh.1
      refine ⟨⟨h2, by simpa [c.right_inv hh.1] using hqr⟩, ?_⟩
      refine (Brouwer.isInteriorPoint_iff_of_mem_source I c h2).2 ?_
      rwa [c.right_inv hh.1]
  refine ⟨_, hW, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hyr⟩
    obtain ⟨h, hh, hhy⟩ := hsub ⟨hyr, mem_range_self (c y)⟩
    have h1 := hh.2
    rwa [mem_preimage, I.injective hhy, c.left_inv hy] at h1
  · rw [htrace]
    refine ((convex_ball _ _).inter I.convex_range.interior).isPreconnected.image _
      (c.continuousOn_extend_symm.mono ?_)
    rintro q ⟨hqr, hqi⟩
    obtain ⟨h, hh, rfl⟩ := hsub ⟨hqr, interior_subset hqi⟩
    simpa using hh.1
  · rw [htrace]
    exact (ball_inter_interior_range_nonempty I (c x) hr).image _

end Generic

section Homology

variable {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- **The class of the oriented simplices of a chart.**  At an interior point of the domain of a
chart of a manifold of dimension `n ≠ 0`, the affine simplices of the chart around the point with
frames of a given orientation `ω` have a class in `H_n(M | x; ℤ)`, which generates the module. -/
theorem exists_hasSimplexClass_extend (hn : finrank ℝ E ≠ 0) {e : OpenPartialHomeomorph M H} {x : M}
    (hx : x ∈ e.source) (hxi : I.IsInteriorPoint x) (ω : Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ κ : homologyAlong ℤ ({x} : Set M) (finrank ℝ E), Submodule.span ℤ {κ} = ⊤ ∧
      HasSimplexClass (continuousOn_extend_symm_interior I e) x ω κ := by
  have h := exists_hasSimplexClass (hg := continuousOn_extend_symm_interior I e) rfl hn
    isOpen_interior (injOn_extend_symm_interior I e)
    (fun V hV hVo => isOpen_extend_symm_image I e hV hVo) (extend_mem_interior_target hx hxi) ω
  rwa [e.extend_left_inv hx] at h

/-- **The class under a piecewise-linear coordinate change.**  At an interior point of the domains
of two charts `e` and `e'` of the maximal piecewise-linear atlas, the class of the affine simplices
of `e'` with frames of an orientation `ω` is the class of those of `e`, multiplied by the
orientation character of the coordinate change. -/
theorem hasSimplexClass_change (hn : finrank ℝ E ≠ 0) {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ (plGroupoid I).maximalAtlas M) (he' : e' ∈ (plGroupoid I).maximalAtlas M) {x : M}
    (hx : x ∈ e.source ∩ e'.source) (hxi : I.IsInteriorPoint x)
    {ω : Orientation ℝ E (Fin (finrank ℝ E))}
    {κ : homologyAlong ℤ ({x} : Set M) (finrank ℝ E)}
    (h : HasSimplexClass (continuousOn_extend_symm_interior I e) x ω κ) :
    HasSimplexClass (continuousOn_extend_symm_interior I e') x ω
      ((transitionSign I e e' x : ℤ) • κ) := by
  obtain ⟨κ', -, hκ'⟩ := exists_hasSimplexClass_extend hn hx.2 hxi ω
  obtain ⟨U, hU, hxU, ζ, hζ⟩ := h.exists_nhds (injOn_extend_symm_interior I e)
    fun V hV hVo => isOpen_extend_symm_image I e hV hVo
  obtain ⟨U', hU', hxU', ζ', hζ'⟩ := hκ'.exists_nhds (injOn_extend_symm_interior I e')
    fun V hV hVo => isOpen_extend_symm_image I e' hV hVo
  obtain ⟨c, hc⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 hxi
  obtain ⟨y, ⟨⟨hy, hyU, hyU'⟩, hye, hye'⟩, hyi, a, ha, hay, hya⟩ :=
    exists_mem_eventually_eq_affine he he' hx hxi (inter_mem
      (homologyAlong.eventually_restrict_eq_iff ℤ c hc (hU'.mem_nhds hxU') (hU.mem_nhds hxU) ζ'
        ((transitionSign I e e' x : ℤ) • ζ)) (inter_mem (hU.mem_nhds hxU) (hU'.mem_nhds hxU')))
  have hdet : LinearMap.det a.linear ≠ 0 := fun h0 => by simp [h0] at ha
  have hL : (LinearMap.equivOfDetNeZero a.linear hdet : E →ₗ[ℝ] E) = a.linear := rfl
  have key := (hζ y hyU).of_eventually_eq_affine rfl hn
    (hg' := continuousOn_extend_symm_interior I e') isOpen_interior
    (injOn_extend_symm_interior I e) isOpen_interior
    (extend_mem_interior_target hye hyi) (e.extend_left_inv hye) a _ hL
    (hay ▸ extend_mem_interior_target hye' hyi) hya
  have hyy : (homologyAlong.restrict ℤ (singleton_subset_iff.2 hyU') (finrank ℝ E)).hom ζ' =
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hyU) (finrank ℝ E)).hom
        ((transitionSign I e e' x : ℤ) • ζ) := by
    rw [map_zsmul]
    refine (hζ' y hyU').unique ?_ isOpen_interior (injOn_extend_symm_interior I e')
    rcases Int.units_eq_one_or (transitionSign I e e' x) with h1 | h1
    · rw [h1] at ha ⊢
      rw [(Orientation.map_eq_iff_det_pos ω _ (by simp)).2 (by simpa [hL] using ha)] at key
      rwa [Units.val_one, one_zsmul]
    · rw [h1] at ha ⊢
      rw [(Orientation.map_eq_neg_iff_det_neg ω _ (by simp)).2 (by simpa [hL] using ha)] at key
      have h2 := key.neg rfl hn isOpen_interior (injOn_extend_symm_interior I e')
      have h3 : (- -ω : Orientation ℝ E (Fin (finrank ℝ E))) = ω := neg_neg ω
      rw [h3] at h2
      rwa [Units.val_neg, Units.val_one, neg_one_zsmul]
  have hxx := (hy hyU' hyU).1 hyy
  rw [map_zsmul, (hζ x hxU).unique h isOpen_interior (injOn_extend_symm_interior I e)] at hxx
  rw [← hxx]
  exact hζ' x hxU'

variable [HasGroupoid M (plGroupoid I)]

/-- **The local homology classes of an orientable piecewise-linear manifold.**  The groups
`H_n(M | x; ℤ)` at the interior points of an orientable piecewise-linear manifold of dimension
`n ≠ 0` have a locally consistent family of generators: the classes of the affine simplices of the
charts, multiplied by the signs of the charts. -/
theorem IsOrientableB.exists_homologyAlong (hn : finrank ℝ E ≠ 0) (h : IsOrientableB I M) :
    ∃ α : ∀ x : M, homologyAlong ℤ ({x} : Set M) (finrank ℝ E),
      ∀ x, I.IsInteriorPoint x → Submodule.span ℤ {α x} = ⊤ ∧
        ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ I.interior M ∧
          ∃ β : homologyAlong ℤ U (finrank ℝ E), ∀ y (hy : y ∈ U),
            (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) _).hom β = α y := by
  obtain ⟨σ, hσ, hσσ⟩ := h
  have hmax : ∀ x : M, chartAt H x ∈ (plGroupoid I).maximalAtlas M := fun x =>
    (plGroupoid I).chart_mem_maximalAtlas x
  set ω₀ := (finBasis ℝ E).orientation
  choose! κ hκ hκω using fun (x : M) (hx : I.IsInteriorPoint x) =>
    exists_hasSimplexClass_extend hn (mem_chart_source H x) hx ω₀
  refine ⟨fun x => (σ (chartAt H x) x : ℤ) • κ x, fun x hx => ⟨?_, ?_⟩⟩
  · beta_reduce
    rcases Int.units_eq_one_or (σ (chartAt H x) x) with h1 | h1
    · rw [h1, Units.val_one, one_zsmul, hκ x hx]
    · rw [h1, Units.val_neg, Units.val_one, neg_one_zsmul, ← neg_singleton, Submodule.span_neg,
        hκ x hx]
  · obtain ⟨U, hU, hxU, ζ, hζ⟩ := (hκω x hx).exists_nhds (injOn_extend_symm_interior I _)
      fun V hV hVo => isOpen_extend_symm_image I _ hV hVo
    refine ⟨U ∩ I.interior M ∩ ((chartAt H x).source ∩
      interior {y | σ (chartAt H x) y = σ (chartAt H x) x}),
      (hU.inter (Brouwer.isOpen_manifoldInterior I)).inter
        ((chartAt H x).open_source.inter isOpen_interior),
      ⟨⟨hxU, hx⟩, mem_chart_source H x,
        mem_interior_iff_mem_nhds.2 (hσ _ (hmax x) x (mem_chart_source H x))⟩,
      fun y hy => hy.1.2, (σ (chartAt H x) x : ℤ) • (homologyAlong.restrict ℤ
        (inter_subset_left.trans inter_subset_left) _).hom ζ, ?_⟩
    rintro y ⟨⟨hyU, hyi⟩, hyx, hyσ⟩
    have hyy : y ∈ (chartAt H y).source := mem_chart_source H y
    replace hyσ : σ (chartAt H x) y = σ (chartAt H x) x := by
      have h := interior_subset hyσ
      exact h
    have h1 := (hκω y hyi).unique
      (hasSimplexClass_change hn (hmax x) (hmax y) ⟨hyx, hyy⟩ hyi (hζ y hyU))
      isOpen_interior (injOn_extend_symm_interior I _)
    beta_reduce
    rw [map_zsmul, homologyAlong.restrict_restrict, h1,
      transitionSign_eq_of I (hσσ _ (hmax x) _ (hmax y) y ⟨hyx, hyy⟩), ← mul_zsmul]
    congr 1
    rw [← Units.val_mul, mul_left_comm, Int.units_mul_self, mul_one, hyσ]

/-- **The signs of the charts of a homology orientation.**  If the groups `H_n(M | x; ℤ)` at the
interior points of a piecewise-linear manifold of dimension `n ≠ 0` have a locally consistent family
of generators, then the manifold is orientable: a chart has the sign with which the classes of its
affine simplices give the generators. -/
theorem isOrientableB_of_homologyAlong (hn : finrank ℝ E ≠ 0)
    (α : ∀ x : M, homologyAlong ℤ ({x} : Set M) (finrank ℝ E))
    (hα : ∀ x, I.IsInteriorPoint x → Submodule.span ℤ {α x} = ⊤ ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ β : homologyAlong ℤ U (finrank ℝ E), ∀ y (hy : y ∈ U),
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) _).hom β = α y) :
    IsOrientableB I M := by
  set ω₀ := (finBasis ℝ E).orientation
  choose! κ hκ hκω using fun (e : OpenPartialHomeomorph M H) (x : M)
    (hx : x ∈ e.source ∩ I.interior M) => exists_hasSimplexClass_extend hn hx.1 hx.2 ω₀
  -- the sign of a chart is determined by the generator
  have huniq : ∀ (e : OpenPartialHomeomorph M H), ∀ x ∈ e.source ∩ I.interior M, ∀ s t : ℤˣ,
      (s : ℤ) • κ e x = (t : ℤ) • κ e x → s = t := by
    intro e x hx s t hst
    have hne := Manifold.neg_ne_self_of_span_eq_top hx.2 (hκ e x hx)
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · rfl
    · exact absurd (by simpa using hst.symm) hne
    · exact absurd (by simpa using hst) hne
    · rfl
  have hex : ∀ (e : OpenPartialHomeomorph M H), ∀ x ∈ e.source ∩ I.interior M,
      ∃ s : ℤˣ, α x = (s : ℤ) • κ e x := by
    intro e x hx
    rcases Manifold.eq_or_eq_neg_of_span_eq_top hx.2 (hκ e x hx) (hα x hx.2).1 with h | h
    · exact ⟨1, by rw [h, Units.val_one, one_zsmul]⟩
    · exact ⟨-1, by rw [h, Units.val_neg, Units.val_one, neg_one_zsmul]⟩
  choose! σ hσ using hex
  refine isOrientableB_of_sign_on (fun x U hU => exists_nhds_isPreconnected_inter_interior I x hU) σ
    (fun e he x hx => ?_) fun e he e' he' x hx => ?_
  · obtain ⟨U, hU, hxU, ζ, hζ⟩ := (hκω e x hx).exists_nhds (injOn_extend_symm_interior I _)
      fun V hV hVo => isOpen_extend_symm_image I _ hV hVo
    obtain ⟨-, U', hU', hxU', β, hβ⟩ := hα x hx.2
    obtain ⟨c, hc⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 hx.2
    rw [eventually_nhdsWithin_iff]
    filter_upwards [homologyAlong.eventually_restrict_eq_iff ℤ c hc (hU'.mem_nhds hxU')
      (hU.mem_nhds hxU) β ((σ e x : ℤ) • ζ), hU.mem_nhds hxU, hU'.mem_nhds hxU',
      e.open_source.mem_nhds hx.1] with y hy hyU hyU' hye hyi
    have hclass : ∀ (z : M) (hz : z ∈ U), z ∈ e.source ∩ I.interior M →
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hz) _).hom ζ = κ e z := fun z hz hze =>
      (hζ z hz).unique (hκω e z hze) isOpen_interior (injOn_extend_symm_interior I _)
    refine huniq e y ⟨hye, hyi⟩ _ _ ?_
    rw [← hσ e y ⟨hye, hyi⟩, ← hclass y hyU ⟨hye, hyi⟩, ← map_zsmul, ← hβ y hyU']
    refine (hy hyU' hyU).2 ?_
    rw [hβ x hxU', map_zsmul, hclass x hxU hx, hσ e x hx]
  · have hxe : x ∈ e.source ∩ I.interior M := ⟨hx.1.1, hx.2⟩
    have hxe' : x ∈ e'.source ∩ I.interior M := ⟨hx.1.2, hx.2⟩
    have h1 := (hκω e' x hxe').unique (hasSimplexClass_change hn he he' hx.1 hx.2 (hκω e x hxe))
      isOpen_interior (injOn_extend_symm_interior I _)
    have h2 := (hσ e x hxe).symm.trans (hσ e' x hxe')
    rw [h1, ← mul_zsmul, ← Units.val_mul] at h2
    rw [huniq e x hxe _ _ h2, mul_right_comm, Int.units_mul_self, one_mul]

omit [T2Space M] [HasGroupoid M (plGroupoid I)] in
/-- In dimension zero every point is an interior point. -/
theorem isInteriorPoint_of_finrank_eq_zero (h0 : finrank ℝ E = 0) (x : M) :
    I.IsInteriorPoint x := by
  have : Subsingleton E := Module.finrank_zero_iff.1 h0
  obtain ⟨v, hv⟩ := I.nonempty_interior
  rwa [ModelWithCorners.IsInteriorPoint, Subsingleton.elim (extChartAt I x x) v]

omit [T2Space M] in
/-- A piecewise-linear manifold of dimension zero is orientable: every chart has the sign `1`. -/
theorem isOrientableB_of_finrank_eq_zero (h0 : finrank ℝ E = 0) : IsOrientableB I M := by
  refine ⟨fun _ _ => 1, fun _ _ _ _ => Eventually.of_forall fun _ => rfl,
    fun e he e' he' x hx => ?_⟩
  obtain ⟨u, hu, A, -, hsel⟩ := transitionSign_spec he he' hx
  exact ⟨u, hu, A, fun a _ => by simp [LinearMap.det_eq_one_of_finrank_eq_zero h0], hsel⟩

/-- **Piecewise-linear orientability in local homology.**  A Hausdorff piecewise-linear manifold
`M` of dimension `n`, with or without boundary, is orientable exactly when there are generators
`α_x` of the groups `H_n(M, M ∖ {x}; ℤ)` for the points `x` of the interior of `M` such that every
point of the interior has an open neighbourhood `U` in the interior and a class `β` of
`H_n(M, M ∖ U; ℤ)` which projects to `α_y` for each `y` in `U`. -/
theorem isOrientableB_iff_exists_homologyAlong :
    IsOrientableB I M ↔ ∃ α : ∀ x : M, homologyAlong ℤ ({x} : Set M) (finrank ℝ E),
      ∀ x, I.IsInteriorPoint x → Submodule.span ℤ {α x} = ⊤ ∧
        ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ I.interior M ∧
          ∃ β : homologyAlong ℤ U (finrank ℝ E), ∀ y (hy : y ∈ U),
            (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) _).hom β = α y := by
  by_cases hn : finrank ℝ E = 0
  · refine ⟨fun _ => ?_, fun _ => isOrientableB_of_finrank_eq_zero hn⟩
    have hint : ∀ x : M, I.IsInteriorPoint x := isInteriorPoint_of_finrank_eq_zero hn
    obtain ⟨α, hα, hc⟩ := Manifold.exists_isLocallyConsistent_of_finrank_eq_zero (I := I) hn hint
    refine ⟨α, fun x hx => ⟨hα x, ?_⟩⟩
    obtain ⟨U, hU, hxU, β, hβ⟩ := hc x
    exact ⟨U, hU, hxU, fun y _ => hint y, β, hβ⟩
  · refine ⟨fun h => h.exists_homologyAlong hn, fun ⟨α, hα⟩ =>
      isOrientableB_of_homologyAlong hn α fun x hx => ⟨(hα x hx).1, ?_⟩⟩
    obtain ⟨U, hU, hxU, -, β, hβ⟩ := (hα x hx).2
    exact ⟨U, hU, hxU, β, hβ⟩

/-- **Piecewise-linear and topological orientability agree.**  A Hausdorff piecewise-linear manifold
of dimension `n`, with or without boundary, is orientable exactly when it is orientable as a
topological manifold, that is, when the local homology groups at its interior points have a
coherent choice of generators. -/
theorem isOrientableB_iff_nonempty_topManifoldOrientation :
    IsOrientableB I M ↔ Nonempty (TopManifold.Orientation (finrank ℝ E) M) := by
  have hI : TopManifold.manifoldInterior (finrank ℝ E) M = I.interior M := by
    ext x
    by_cases hn : finrank ℝ E = 0
    · exact ⟨fun _ => isInteriorPoint_of_finrank_eq_zero hn x, fun _ h0 => absurd hn h0.out⟩
    · have : NeZero (finrank ℝ E) := ⟨hn⟩
      exact Iff.trans ⟨fun h => h, fun h _ => h⟩
        (TopManifold.notMem_boundary_iff_isInteriorPoint I rfl x)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rw [isOrientableB_iff_exists_homologyAlong,
    TopManifold.nonempty_orientation_iff_exists_homologyAlong fun x hx => ?_, hI]
  · rfl
  · rw [hI] at hx
    obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 hx
    let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    exact ⟨e.transHomeomorph L.toHomeomorph, he⟩

end Homology

end PL
