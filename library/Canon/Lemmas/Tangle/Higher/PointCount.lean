import Canon.Lemmas.Tangle.Higher.EmptyFibre

/-!
# The number of points of a family of bordisms of dimension zero

Around each of its points a family of embedded bordisms of dimension zero over the extended
simplex is the graph of a map from the simplex, by the inverse function theorem: the family is
submersive over the simplex and has its dimension.  As the family is compact over each compact
set of parameters, the number of its points over a parameter is locally constant, hence
constant, the extended simplex being connected: points do not appear, disappear, split or
collide along a simplex of configurations.

## Main results

* `HigherBord.PBordSimplex.exists_isOpen_existsUnique`: a point of the family has arbitrarily
  small neighbourhoods with exactly one point of the family over each nearby parameter.
* `HigherBord.PBordSimplex.ncard_setOf_mem_eq`, `HigherTangle.TangSimplex.ncard_fibre_eq`: the
  number of points over a parameter does not depend on the parameter.
-/

open Filter Topology

namespace HigherBord

variable {r d l : ℕ} {k : Fin d → ℕ}

/-- Around each of its points, a family of embedded bordisms of dimension zero is the graph of
a map from the simplex: the point has arbitrarily small open neighbourhoods that contain exactly
one point of the family over each parameter near that of the point. -/
theorem PBordSimplex.exists_isOpen_existsUnique (σ : PBordSimplex r 0 d k l) {x : Total r d l}
    (hx : x ∈ σ.M) {O : Set (Total r d l)} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ V : Set (Total r d l), IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ∀ᶠ s in 𝓝 x.2.2, ∃! y, y ∈ σ.M ∧ y ∈ V ∧ y.2.2 = s := by
  obtain ⟨-, c, F, hc, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, -, hT⟩ := σ.submersion x hx
  have hΦ : HasStrictFDerivAt (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e))
      ((fderiv ℝ F x.toAmbient).prod (Ambient.simplexChart r d l)) x.toAmbient :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk
      (Ambient.simplexChart r d l).hasStrictFDerivAt
  have hrange := range_prod_simplexChart hsurj hT
  have hfin : Module.finrank ℝ (Ambient r d l) =
      Module.finrank ℝ ((Fin c → ℝ) × (Fin l → ℝ)) := by
    rw [← hc]
    simp
  have hker : ((fderiv ℝ F x.toAmbient).prod (Ambient.simplexChart r d l)).ker = ⊥ :=
    LinearMap.ker_eq_bot.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2
      (LinearMap.range_eq_top.1 hrange))
  have hΦ' : HasStrictFDerivAt (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e))
      ((ContinuousLinearEquiv.ofBijective _ hker hrange :
        Ambient r d l ≃L[ℝ] (Fin c → ℝ) × (Fin l → ℝ)) :
          Ambient r d l →L[ℝ] (Fin c → ℝ) × (Fin l → ℝ)) x.toAmbient := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hΦ
  obtain ⟨O', hO', rfl⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hO
  have hU'open : IsOpen (((hΦ'.toOpenPartialHomeomorph _).source ∩ U) ∩ O') :=
    ((hΦ'.toOpenPartialHomeomorph _).open_source.inter hU).inter hO'
  have hxU' : x.toAmbient ∈ ((hΦ'.toOpenPartialHomeomorph _).source ∩ U) ∩ O' :=
    ⟨⟨hΦ'.mem_toOpenPartialHomeomorph_source, hxU⟩, hxO⟩
  refine ⟨Total.toAmbient ⁻¹' (((hΦ'.toOpenPartialHomeomorph _).source ∩ U) ∩ O'),
    hU'open.preimage Total.continuous_toAmbient, hxU', fun y hy => hy.2, ?_⟩
  have hFx : F x.toAmbient = 0 :=
    ((Set.ext_iff.1 hMU x.toAmbient).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  have himg : (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e)) ''
      (((hΦ'.toOpenPartialHomeomorph _).source ∩ U) ∩ O') ∈
      𝓝 ((fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e)) x.toAmbient) := by
    rw [← hΦ.map_nhds_eq_of_surj hrange]
    exact Filter.image_mem_map (hU'open.mem_nhds hxU')
  have hg : Continuous fun s : ExtSimplex l =>
      ((0 : Fin c → ℝ), fun i : Fin l => s.1 (Fin.castSucc i)) :=
    continuous_const.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp continuous_subtype_val)
  have hgx : ((0 : Fin c → ℝ), fun i : Fin l => x.2.2.1 (Fin.castSucc i)) =
      (F x.toAmbient, Ambient.simplexChart r d l x.toAmbient) :=
    Prod.ext hFx.symm rfl
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := x.2.2) (by rw [hgx]; exact himg)]
    with s hs
  obtain ⟨e, heU', hes⟩ := hs
  obtain ⟨y, hy, rfl⟩ : e ∈ Total.toAmbient '' σ.M :=
    ((Set.ext_iff.1 hMU e).2 ⟨congrArg Prod.fst hes, heU'.1.2⟩).1
  have hys : y.2.2 = s := ExtSimplex.ext_castSucc fun i => congrFun (congrArg Prod.snd hes) i
  refine ⟨y, ⟨hy, heU', hys⟩, ?_⟩
  rintro y' ⟨hy', hy'U, hy's⟩
  have hF' : F y'.toAmbient = 0 :=
    ((Set.ext_iff.1 hMU _).1 ⟨⟨y', hy', rfl⟩, hy'U.1.2⟩).1
  have hΦeq : (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e)) y'.toAmbient =
      (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e)) y.toAmbient :=
    Prod.ext (hF'.trans (congrArg Prod.fst hes).symm) (by
      funext i
      change y'.2.2.1 (Fin.castSucc i) = y.2.2.1 (Fin.castSucc i)
      rw [hy's, hys])
  exact Total.toAmbient_injective
    ((hΦ'.toOpenPartialHomeomorph _).injOn hy'U.1.1 heU'.1.1 hΦeq)

/-- The part over one parameter of a family of embedded bordisms of dimension zero is finite. -/
theorem PBordSimplex.finite_setOf_mem (σ : PBordSimplex r 0 d k l) (s : ExtSimplex l) :
    {x | x ∈ σ.M ∧ x.2.2 = s}.Finite := by
  have hcomp : IsCompact {x | x ∈ σ.M ∧ x.2.2 = s} :=
    σ.isCompact_inter_preimage_simplex (isCompact_singleton (x := s))
  have hV : ∀ x ∈ {x | x ∈ σ.M ∧ x.2.2 = s}, ∃ V ∈ 𝓝 x,
      ∀ y ∈ {x | x ∈ σ.M ∧ x.2.2 = s}, y ∈ V → y = x := by
    rintro x ⟨hx, rfl⟩
    obtain ⟨V, hVo, hxV, -, hev⟩ := σ.exists_isOpen_existsUnique hx isOpen_univ (Set.mem_univ x)
    refine ⟨V, hVo.mem_nhds hxV, fun y hy hyV => ?_⟩
    exact hev.self_of_nhds.unique ⟨hy.1, hyV, hy.2⟩ ⟨hx, hxV, rfl⟩
  choose! V hVn hVu using hV
  obtain ⟨t, ht, hcover⟩ := hcomp.elim_nhds_subcover V hVn
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hcover hy)
  rw [hVu x (ht x hxt) y hy hyx]
  exact hxt

/-- The number of points of a family of embedded bordisms of dimension zero over a parameter is
locally constant in the parameter. -/
theorem PBordSimplex.eventually_ncard_eq (σ : PBordSimplex r 0 d k l) (s₀ : ExtSimplex l) :
    ∀ᶠ s in 𝓝 s₀, {x | x ∈ σ.M ∧ x.2.2 = s}.ncard = {x | x ∈ σ.M ∧ x.2.2 = s₀}.ncard := by
  have hfin := σ.finite_setOf_mem s₀
  obtain ⟨D, hD, hDdisj⟩ := hfin.t2_separation
  have hV : ∀ x ∈ {x | x ∈ σ.M ∧ x.2.2 = s₀}, ∃ V : Set (Total r d l), IsOpen V ∧ x ∈ V ∧
      V ⊆ D x ∧ ∀ᶠ s in 𝓝 s₀, ∃! y, y ∈ σ.M ∧ y ∈ V ∧ y.2.2 = s := by
    rintro x ⟨hx, rfl⟩
    exact σ.exists_isOpen_existsUnique hx (hD x).2 (hD x).1
  choose! V hVo hxV hVD hVev using hV
  -- near `s₀` all points of the family lie in the chosen neighbourhoods
  have hfar : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ σ.M, y.2.2 = s →
      y ∈ ⋃ x ∈ {x | x ∈ σ.M ∧ x.2.2 = s₀}, V x := by
    by_contra hcon
    obtain ⟨u, hu, hPu⟩ := Filter.exists_seq_forall_of_frequently (Filter.not_eventually.1 hcon)
    have hcomp : IsCompact ((σ.M ∩ (fun x : Total r d l => x.2.2) ⁻¹'
        insert s₀ (Set.range u)) \ ⋃ x ∈ {x | x ∈ σ.M ∧ x.2.2 = s₀}, V x) :=
      (σ.isCompact_inter_preimage_simplex hu.isCompact_insert_range).diff
        (isOpen_biUnion hVo)
    have hcl := (hcomp.image (continuous_snd.comp continuous_snd)).isClosed
    have hmem : ∀ j, u j ∈ (fun x : Total r d l => x.2.2) '' ((σ.M ∩
        (fun x : Total r d l => x.2.2) ⁻¹' insert s₀ (Set.range u)) \
          ⋃ x ∈ {x | x ∈ σ.M ∧ x.2.2 = s₀}, V x) := fun j => by
      have hj := hPu j
      simp only [not_forall] at hj
      obtain ⟨y, hy, hyu, hyV⟩ := hj
      exact ⟨y, ⟨⟨hy, Or.inr ⟨j, hyu.symm⟩⟩, hyV⟩, hyu⟩
    obtain ⟨y, ⟨⟨hy, -⟩, hyV⟩, hys⟩ := hcl.mem_of_tendsto hu (Filter.Eventually.of_forall hmem)
    exact hyV (Set.mem_biUnion (show y ∈ {x | x ∈ σ.M ∧ x.2.2 = s₀} from ⟨hy, hys⟩)
      (hxV y ⟨hy, hys⟩))
  filter_upwards [hfar, (Filter.eventually_all_finite hfin).2 hVev] with s hs hex
  symm
  refine Set.ncard_congr (fun x hx => (hex x hx).exists.choose) (fun x hx => ?_)
    (fun a b ha hb hab => ?_) (fun y hy => ?_)
  · exact ⟨(hex x hx).exists.choose_spec.1, (hex x hx).exists.choose_spec.2.2⟩
  · by_contra hne
    have h1 := hVD a ha (hex a ha).exists.choose_spec.2.1
    have h2 := hVD b hb (hex b hb).exists.choose_spec.2.1
    rw [hab] at h1
    exact Set.disjoint_left.1 (hDdisj ha hb hne) h1 h2
  · obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hs y hy.1 hy.2)
    exact ⟨x, hx, (hex x hx).unique (hex x hx).exists.choose_spec ⟨hy.1, hyx, hy.2⟩⟩

/-- The number of points of a family of embedded bordisms of dimension zero over a parameter
does not depend on the parameter. -/
theorem PBordSimplex.ncard_setOf_mem_eq (σ : PBordSimplex r 0 d k l) (s s' : ExtSimplex l) :
    {x | x ∈ σ.M ∧ x.2.2 = s}.ncard = {x | x ∈ σ.M ∧ x.2.2 = s'}.ncard := by
  have hloc : IsLocallyConstant fun s : ExtSimplex l => {x | x ∈ σ.M ∧ x.2.2 = s}.ncard :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => σ.eventually_ncard_eq s₀
  have h := (hloc.comp_continuous (ExtSimplex.continuous_lineTo s s')).apply_eq_of_preconnectedSpace
    0 1
  simpa only [Function.comp_apply, ExtSimplex.lineTo_zero, ExtSimplex.lineTo_one] using h

end HigherBord

namespace HigherTangle

open HigherBord

variable {r e l : ℕ} {k : Fin (e + 0) → ℕ}

/-- The fibre of a family over a parameter has as many points as the part of the family over
that parameter. -/
theorem ncard_fibre {r d l : ℕ} (M : Set (Total r d l)) (s : ExtSimplex l) :
    (fibre M s).ncard = {x | x ∈ M ∧ x.2.2 = s}.ncard := by
  have hinj : Function.Injective fun v : EuclideanSpace ℝ (Fin r ⊕ Fin d) =>
      ((fun i => v (Sum.inl i), fun j => v (Sum.inr j), s) : Total r d l) := by
    intro v w h
    ext i
    cases i with
    | inl a => exact congrFun (congrArg Prod.fst h) a
    | inr b => exact congrFun (congrArg (fun x : Total r d l => x.2.1) h) b
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨WithLp.toLp 2 (Sum.elim x.1 x.2.1), hx, rfl⟩

/-- The fibres of a simplex of framed tangles of dimension zero all have the same number of
points. -/
theorem TangSimplex.ncard_fibre_eq (σ : TangSimplex r e 0 k l) (s s' : ExtSimplex l) :
    (fibre σ.M s).ncard = (fibre σ.M s').ncard := by
  rw [ncard_fibre, ncard_fibre]
  exact σ.toPBordSimplex.ncard_setOf_mem_eq s s'

/-- The fibres of the pullbacks of a simplex of framed tangles of dimension zero along maps of
vertex sets all have the same number of points. -/
theorem TangSimplex.ncard_fibre_spatial_eq {m m' : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (g : Fin (m' + 1) → Fin (l + 1)) (σ : TangSimplex r e 0 k l) (s : ExtSimplex m)
    (s' : ExtSimplex m') :
    (fibre (σ.spatial f).M s).ncard = (fibre (σ.spatial g).M s').ncard :=
  σ.ncard_fibre_eq (ExtSimplex.map f s) (ExtSimplex.map g s')

end HigherTangle
