/-
The local classes of an orbifold chart and their change under a holomorphic transition.
-/
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ChartCochains
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.LocalDegree

/-!
# Local classes of orbifold charts

Near a point `w` of the domain of a chart the image of a fundamental chain of the fibre is
`|G| / |G_w|` times the image of a small chain representing the orientation at `w`.  Two charts
whose stabilisers have equal orders and which are related by a map with invertible complex
derivative at `w` therefore define the same class `q_* / |G|` at the image of `w`.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.stabilizerCard_smul_push`: the multiplicity.
* `StableMappingClass.Moduli.OrbifoldChart.exists_push_eq_of_hasFDerivAt`: small chains with the
  same image.
* `StableMappingClass.Moduli.OrbifoldChart.homologousRel_of_hasFDerivAt`: the comparison.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology Module

noncomputable section

namespace StableMappingClass.Moduli

/-- The images of chains homologous relative to a set are homologous relative to every set into
which the map carries it. -/
theorem homologousRel_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {S : Set X} {T : Set Y} (hST : MapsTo f S T) {n : ℕ} {b b' : singularChain X n}
    (h : HomologousRel S b b') :
    HomologousRel T (singularChainPush n f b) (singularChainPush n f b') := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨singularChainPush (n + 1) f w, singularChainPush n f u,
    singularChainPush_mem_singularChainsIn n f hST hu, ?_⟩
  rw [singularChainBoundary_singularChainPush, hw, map_sub, map_sub]
  rfl

namespace OrbifoldChart

variable {d : ℕ} {X : Type} [TopologicalSpace X] (c : OrbifoldChart d X)

/-- The fibre of a point of the target is finite. -/
theorem finite_fibre (w : c.source) : (c.map ⁻¹' {c.map w}).Finite :=
  (finite_range fun γ : c.G => γ • w).subset fun _ hv => (c.map_eq_iff _ _).1 (Eq.symm hv)

/-- Every point of the domain has a neighbourhood which meets its fibre only in the point. -/
theorem exists_isOpen_inter_fibre (w : c.source) :
    ∃ U : Set c.source, IsOpen U ∧ w ∈ U ∧ ∀ v ∈ U, c.map v = c.map w → v = w :=
  ⟨(c.map ⁻¹' {c.map w} \ {w})ᶜ,
    ((c.finite_fibre w).subset sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl,
    fun _ hv h => by_contra fun hne => hv ⟨h, hne⟩⟩

/-- **The multiplicity of a point of the domain.**  If `g` represents the orientation at `w` and
lives in a set meeting the fibre of `w` only there, and `b` is a fundamental chain of the fibre,
then `|G_w|` times the image of `b` is `|G|` times that of `g`. -/
theorem stabilizerCard_smul_push {w : c.source} {U : Set c.source}
    (hU : ∀ v ∈ U, c.map v = c.map w → v = w) {g : singularChain c.source (2 * d)}
    (hgU : g ∈ singularChainsIn c.source U (2 * d)) (hg : c.orientation g w)
    {b : singularChain c.source (2 * d)}
    (hb : IsOrientedFundamentalChain c.orientation (c.map ⁻¹' {c.map w}) b) :
    HomologousRel {c.map w}ᶜ
      ((c.stabilizerCard w : ℤ) • singularChainPush (2 * d) c.map b)
      ((Nat.card c.G : ℤ) • singularChainPush (2 * d) c.map g) := by
  classical
  have hO := c.isOrientation_orientation
  have hgw : singularChainBoundary c.source (2 * d) g ∈
      singularChainsIn c.source (c.map ⁻¹' {c.map w})ᶜ (2 * d - 1) := by
    have hsub : (c.map ⁻¹' {c.map w})ᶜ ⊆ ({w}ᶜ : Set c.source) := fun v hv hvw => hv (by
      rw [Set.mem_singleton_iff.1 hvw]
      exact Set.mem_singleton _)
    have h1 := boundary_mem_of_homologousRel (S := ({w}ᶜ : Set c.source))
      (singularChainsIn_mono hsub _ hb.1) (hO.homologousRel (hb.2 w (Set.mem_singleton _)) hg)
    have hsub' : U ∩ {w}ᶜ ⊆ (c.map ⁻¹' {c.map w})ᶜ := fun v hv hvw => hv.2 (hU v hv.1 hvw)
    exact singularChainsIn_mono hsub' _
      (mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn hgU) h1)
  have hdT : singularChainBoundary c.source (2 * d)
      ((c.stabilizerCard w : ℤ) • b - transferSum c.G (2 * d) g) ∈
      singularChainsIn c.source (c.map ⁻¹' {c.map w})ᶜ (2 * d - 1) := by
    rw [map_sub, map_zsmul, singularChainBoundary_transferSum, transferSum_apply]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hb.1) (Submodule.sum_mem _ fun γ _ =>
      singularChainPush_mem_singularChainsIn _ (translateMap c.G γ)
        (S := (c.map ⁻¹' {c.map w})ᶜ) (T := (c.map ⁻¹' {c.map w})ᶜ)
        (fun v hv hv' => hv ((c.map_smul γ v).symm.trans hv')) hgw)
  have hloc : ∀ u ∈ c.map ⁻¹' {c.map w}, HomologousRel {u}ᶜ
      ((c.stabilizerCard w : ℤ) • b - transferSum c.G (2 * d) g) 0 := by
    intro u hu
    obtain ⟨δ, hδ⟩ := (c.map_eq_iff w u).1 (Eq.symm hu)
    have hterm : ∀ γ : c.G, HomologousRel {u}ᶜ
        (singularChainPush (2 * d) (translateMap c.G γ) g) (if γ • w = u then b else 0) := by
      intro γ
      split_ifs with h
      · refine hO.homologousRel ?_ (hb.2 u hu)
        rw [← h]
        exact c.mapsOrientation_translate γ g w hg
      · refine HomologousRel.of_mem
          (singularChainPush_mem_singularChainsIn _ (translateMap c.G γ) (S := U)
            (T := ({u}ᶜ : Set _))
            (fun v hv hvu => h ?_) hgU)
        have hvu' : γ • v = u := hvu
        rw [← hU v hv (by rw [← c.map_smul γ v, hvu']; exact hu), hvu']
    have hsum : ∀ s : Finset c.G, HomologousRel {u}ᶜ
        (∑ γ ∈ s, singularChainPush (2 * d) (translateMap c.G γ) g)
        (∑ γ ∈ s, if γ • w = u then b else 0) := fun s => by
      induction s using Finset.induction with
      | empty => exact HomologousRel.refl _ _
      | insert γ s hγ ih =>
        rw [Finset.sum_insert hγ, Finset.sum_insert hγ]
        exact (hterm γ).add ih
    have hcard : (Finset.univ.filter fun γ : c.G => γ • w = u).card = c.stabilizerCard w := by
      rw [OrbifoldChart.stabilizerCard, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr ((Equiv.mulLeft δ⁻¹).subtypeEquiv fun γ => ?_)
      rw [Equiv.coe_mulLeft, ← coe_smul, mul_smul]
      exact ⟨fun h => by rw [h, ← hδ, inv_smul_smul],
        fun h => by rw [← hδ, ← inv_smul_eq_iff, Subtype.ext_iff]; exact h⟩
    have h := hsum Finset.univ
    rw [← transferSum_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      hcard, ← natCast_zsmul] at h
    have h2 := (HomologousRel.refl _ ((c.stabilizerCard w : ℤ) • b)).add h.neg
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h2
  have hK : IsCompact (c.map ⁻¹' {c.map w}) := (c.finite_fibre w).isCompact
  have hTb : HomologousRel (c.map ⁻¹' {c.map w})ᶜ (transferSum c.G (2 * d) g)
      ((c.stabilizerCard w : ℤ) • b) :=
    HomologousRel.of_sub ((hO.isLocallyDetected hK).2 _ hdT hloc)
  have h := (homologousRel_push c.map (T := {c.map w}ᶜ) (fun _ hv => hv) hTb).symm
  rwa [map_zsmul, singularChainPush_transferSum c.G c.map_smul,
    ← Nat.card_eq_fintype_card] at h

/-- The chart at a point of the domain, as a local inverse of the coordinates. -/
theorem exists_coord_chart (w : c.source) :
    ∃ e : OpenPartialHomeomorph c.source (EuclideanSpace ℝ (Fin (2 * d))),
      w ∈ e.source ∧ EqOn e c.coord e.source ∧
        ∀ x ∈ e.target, ((e.symm x : c.source) : Fin d → ℂ) = (realCoord d).symm x := by
  obtain ⟨e, hw, he⟩ :=
    exists_chart_of_isLocalHomeomorph c.isOpenEmbedding_coord.isLocalHomeomorph w
  refine ⟨e, hw, he, fun x hx => ((realCoord d).symm_apply_eq).2 ?_ |>.symm⟩
  exact (e.right_inv hx).symm.trans (he (e.map_target hx))

variable (c' : OrbifoldChart d X)

/-- **Small chains with equal images.**  Let `φ` map a neighbourhood of `w` into the domain of
`c'` over the identity, with an invertible complex derivative at `w`.  In given neighbourhoods of
`w` and of `φ w` there are chains with the same image which represent the orientations. -/
theorem exists_push_eq_of_hasFDerivAt {w : c.source} {v : c'.source}
    {φ : (Fin d → ℂ) → (Fin d → ℂ)} {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hA : HasFDerivAt φ A (w : Fin d → ℂ))
    (hdet : LinearMap.det (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ≠ 0)
    (hφv : φ (w : Fin d → ℂ) = v) {W : Set (Fin d → ℂ)} (hW : IsOpen W)
    (hwW : (w : Fin d → ℂ) ∈ W) (hφc : ContinuousOn φ W)
    (heq : EqOn (c'.toFun ∘ φ) c.toFun W) {U : Set c.source} (hU : IsOpen U) (hwU : w ∈ U)
    {U' : Set c'.source} (hU' : IsOpen U') (hvU' : v ∈ U') :
    ∃ g ∈ singularChainsIn c.source U (2 * d), ∃ g' ∈ singularChainsIn c'.source U' (2 * d),
      c.orientation g w ∧ c'.orientation g' v ∧
        singularChainPush (2 * d) c.map g = singularChainPush (2 * d) c'.map g' := by
  obtain ⟨e, hw, he, hes⟩ := c.exists_coord_chart w
  obtain ⟨e', hv, he', hes'⟩ := c'.exists_coord_chart v
  -- the transition in coordinates
  let f : EuclideanSpace ℝ (Fin (2 * d)) → EuclideanSpace ℝ (Fin (2 * d)) :=
    fun x => realCoord d (φ ((realCoord d).symm x))
  let B : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
    (realCoord d : (Fin d → ℂ) →L[ℝ] _).comp
      ((A.restrictScalars ℝ).comp ((realCoord d).symm : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] _))
  have hp : (realCoord d).symm (c.coord w) = (w : Fin d → ℂ) :=
    (realCoord d).symm_apply_apply _
  have hfp : f (c.coord w) = c'.coord v := by
    change realCoord d (φ ((realCoord d).symm (c.coord w))) = realCoord d v
    rw [hp, hφv]
  have hB : HasFDerivAt f B (c.coord w) := by
    have h1 : HasFDerivAt φ (A.restrictScalars ℝ) ((realCoord d).symm (c.coord w)) := by
      rw [hp]
      exact hA.restrictScalars ℝ
    exact ((realCoord d).hasFDerivAt).comp (c.coord w)
      (h1.comp (c.coord w) (realCoord d).symm.hasFDerivAt)
  have hBdet : 0 < LinearMap.det
      (B : EuclideanSpace ℝ (Fin (2 * d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d))) :=
    lt_of_lt_of_eq (Complex.normSq_pos.2 hdet) (det_realCoord_conj _).symm
  have hanti : ∃ C, AntilipschitzWith C B :=
    ⟨_, (LinearEquiv.toContinuousLinearEquiv
      (LinearMap.equivOfDetNeZero _ hBdet.ne')).antilipschitz⟩
  -- the domain of the simplices
  let D₀ : Set (EuclideanSpace ℝ (Fin (2 * d))) := {x | x ∈ e.target ∧ e.symm x ∈ U ∧
    (realCoord d).symm x ∈ W ∧ f x ∈ e'.target ∧ e'.symm (f x) ∈ U' ∧
      (f x = c'.coord v → x = c.coord w)}
  have hWn : (realCoord d).symm ⁻¹' W ∈ 𝓝 (c.coord w) :=
    (hW.preimage (realCoord d).symm.continuous).mem_nhds (by rwa [mem_preimage, hp])
  have hfc : ContinuousOn f ((realCoord d).symm ⁻¹' W) :=
    (realCoord d).continuous.comp_continuousOn
      (hφc.comp (realCoord d).symm.continuous.continuousOn fun _ hx => hx)
  have htgt : c.coord w ∈ e.target := he hw ▸ e.map_source hw
  have hesw : e.symm (c.coord w) = w := by rw [← he hw, e.left_inv hw]
  have htgt' : c'.coord v ∈ e'.target := he' hv ▸ e'.map_source hv
  have hesv : e'.symm (c'.coord v) = v := by rw [← he' hv, e'.left_inv hv]
  have hD₀ : D₀ ∈ 𝓝 (c.coord w) := by
    have h4 : {x | f x ∈ e'.target ∩ e'.symm ⁻¹' U'} ∈ 𝓝 (c.coord w) :=
      (hfc.continuousAt hWn).preimage_mem_nhds ((e'.isOpen_inter_preimage_symm hU').mem_nhds
        (by rw [hfp]; exact ⟨htgt', show e'.symm _ ∈ U' by rw [hesv]; exact hvU'⟩))
    have h6 : ∀ᶠ x in 𝓝 (c.coord w), f x = c'.coord v → x = c.coord w := by
      have h := eventually_nhdsWithin_iff.1 (hB.eventually_ne hanti (c := c'.coord v))
      filter_upwards [h] with x hx hfx
      by_contra hne
      exact hx hne hfx
    filter_upwards [(e.isOpen_inter_preimage_symm hU).mem_nhds
      ⟨htgt, show e.symm _ ∈ U by rw [hesw]; exact hwU⟩, hWn, h4,
      h6] with x h1 h2 h3 h5
    exact ⟨h1.1, h1.2, h2, h3.1, h3.2, h5⟩
  obtain ⟨a, bas, N, ha, hbas, hdetb, -, hpN, hN, -⟩ := exists_affine_simplex_mem_nhds hD₀
  obtain ⟨t₀, ht₀, h₀⟩ := hN _ hpN
  have hfD : MapsTo f D₀ e'.target := fun x hx => hx.2.2.2.1
  have hfD₀ : ContinuousOn f D₀ := hfc.mono fun x hx => hx.2.2.1
  let g : singularChain c.source (2 * d) :=
    Finsupp.single (affineSimplexOn e.continuousOn_symm a fun t => (ha t).1) 1
  let g' : singularChain c'.source (2 * d) :=
    Finsupp.single (affineSimplexOn (e'.continuousOn_symm.comp hfD₀ hfD) a ha) 1
  refine ⟨g, single_mem_singularChainsIn_of_forall_mem _ (fun t => (ha t).2.1) _,
    g', single_mem_singularChainsIn_of_forall_mem _ (fun t => (ha t).2.2.2.2.1) _,
    ⟨e, a, fun t => (ha t).1, t₀, bas, hw, he, ht₀, h₀, hbas, hdetb, HomologousRel.refl _ _⟩,
    isOrientationCycleAt_affineSimplexOn_of_hasFDerivAt hv he' hfD₀ hfD hfp
      (fun x hx => hx.2.2.2.2.2) hB hBdet a ha t₀ ht₀ h₀ bas hbas hdetb, ?_⟩
  rw [singularChainPush_single, singularChainPush_single]
  refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) ?_
  refine Eq.trans (b := SingularSimplex.ofMap (c.map.comp
    ⟨fun t => e.symm (SingularSimplex.affine a t), e.continuousOn_symm.comp_continuous
      (SingularSimplex.affine a).continuous fun t => (ha t).1⟩)) rfl ?_
  refine Eq.trans (b := SingularSimplex.ofMap (c'.map.comp
    ⟨fun t => e'.symm (f (SingularSimplex.affine a t)),
      (e'.continuousOn_symm.comp hfD₀ hfD).comp_continuous
        (SingularSimplex.affine a).continuous ha⟩))
    (congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)) rfl
  change c.toFun ((e.symm (SingularSimplex.affine a t) : c.source) : Fin d → ℂ) =
    c'.toFun ((e'.symm (f (SingularSimplex.affine a t)) : c'.source) : Fin d → ℂ)
  rw [hes _ (ha t).1, hes' _ (ha t).2.2.2.1, ← heq (ha t).2.2.1]
  exact congrArg c'.toFun ((realCoord d).symm_apply_apply _).symm

/-- **The comparison of two charts at a point.**  In the situation of
`exists_push_eq_of_hasFDerivAt`, if the stabilisers of `w` and `φ w` have the same order, the
fundamental chains of the two fibres have proportional images. -/
theorem homologousRel_of_hasFDerivAt {w : c.source} {v : c'.source}
    {φ : (Fin d → ℂ) → (Fin d → ℂ)} {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hA : HasFDerivAt φ A (w : Fin d → ℂ))
    (hdet : LinearMap.det (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ≠ 0)
    (hφv : φ (w : Fin d → ℂ) = v) {W : Set (Fin d → ℂ)} (hW : IsOpen W)
    (hwW : (w : Fin d → ℂ) ∈ W) (hφc : ContinuousOn φ W)
    (heq : EqOn (c'.toFun ∘ φ) c.toFun W) (hs : c.stabilizerCard w = c'.stabilizerCard v)
    {b : singularChain c.source (2 * d)} {b' : singularChain c'.source (2 * d)}
    (hb : IsOrientedFundamentalChain c.orientation (c.map ⁻¹' {c.map w}) b)
    (hb' : IsOrientedFundamentalChain c'.orientation (c'.map ⁻¹' {c.map w}) b') :
    HomologousRel {c.map w}ᶜ
      ((c.stabilizerCard w * Nat.card c'.G : ℤ) • singularChainPush (2 * d) c.map b)
      ((c.stabilizerCard w * Nat.card c.G : ℤ) • singularChainPush (2 * d) c'.map b') := by
  obtain ⟨U, hUo, hwU, hU⟩ := c.exists_isOpen_inter_fibre w
  obtain ⟨U', hU'o, hvU', hU'⟩ := c'.exists_isOpen_inter_fibre v
  obtain ⟨g, hgU, g', hg'U, hg, hg', hgg'⟩ :=
    exists_push_eq_of_hasFDerivAt c c' hA hdet hφv hW hwW hφc heq hUo hwU hU'o hvU'
  have hy : c'.map v = c.map w := by
    change c'.toFun (v : Fin d → ℂ) = c.toFun w
    rw [← hφv]
    exact heq hwW
  have h1 := (c.stabilizerCard_smul_push hU hgU hg hb).zsmul (Nat.card c'.G : ℤ)
  have h2 := (c'.stabilizerCard_smul_push hU' hg'U hg' (hy.symm ▸ hb')).zsmul (Nat.card c.G : ℤ)
  rw [smul_smul, smul_smul, hgg', mul_comm (Nat.card c'.G : ℤ) (c.stabilizerCard w : ℤ),
    mul_comm (Nat.card c'.G : ℤ) (Nat.card c.G : ℤ)] at h1
  rw [smul_smul, smul_smul, hy, ← hs, mul_comm (Nat.card c.G : ℤ) (c.stabilizerCard w : ℤ)] at h2
  exact h1.trans h2.symm

end OrbifoldChart

end StableMappingClass.Moduli
