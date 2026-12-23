/-
The circles over the fibres in a cover of the subgroup of a regular fibre, and their space.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverSheets
import Canon.Lemmas.Topology.TrivialPullback
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The space of fibres of a cover of the subgroup of the fibre

In such a cover the path components of the preimages of the fibres are the straight circles of
the sheets. Their space is a surface without cone points over which the cover is a circle bundle;
it is simply connected, as the loops of the cover are powers of a fibre, and it is not compact
when the sheets are infinitely many.

## Main definitions

* `NormalSurfaces.SeifertClass.liftedFibre`, `NormalSurfaces.SeifertClass.liftedFibres`: the
  circles over the fibres.
* `NormalSurfaces.SeifertClass.coverMk`: the projection to their space.

## Main results

* `NormalSurfaces.SeifertClass.IsFibreCovering.simplyConnectedSpace_fibres`,
  `NormalSurfaces.SeifertClass.IsFibreCovering.not_compactSpace_fibres`: the space is a plane.
* `NormalSurfaces.SeifertClass.IsFibreCovering.exists_product`: over a plane the cover is the
  plane times the circle.
* `NormalSurfaces.SeifertClass.IsFibreCovering.isFibreClass_circle`: its circles are regular
  fibres.
-/

open Set Topology FundamentalGroup Manifold3
open scoped unitInterval

namespace NormalSurfaces.SeifertClass

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  {S : SeifertFibration M} {π : C(E, M)}

/-- The circle through a point of the cover: the part of the preimage of the fibre that can be
reached from it. -/
def liftedFibre (S : SeifertFibration M) (π : C(E, M)) (a : E) : Set E :=
  pathComponentIn (π ⁻¹' {x | S.fibres.r (π a) x}) a

/-- The partition of the cover into these circles. -/
def liftedFibres (S : SeifertFibration M) (π : C(E, M)) : Setoid E :=
  Setoid.ker (liftedFibre S π)

/-- The projection of the cover to the space of its circles. -/
def coverMk (S : SeifertFibration M) (π : C(E, M)) (a : E) : Quotient (liftedFibres S π) :=
  Quotient.mk _ a

/-- A point lies on its circle. -/
theorem mem_liftedFibre_self (a : E) : a ∈ liftedFibre S π a :=
  mem_pathComponentIn_self (S.fibres.refl _)

/-- Two points have one projection exactly when the second lies on the circle of the first. -/
theorem coverMk_eq_iff {a b : E} : coverMk S π a = coverMk S π b ↔ b ∈ liftedFibre S π a := by
  refine ⟨fun h => (Quotient.exact h : liftedFibre S π a = _) ▸ mem_liftedFibre_self b,
    fun h => Quotient.sound (show liftedFibre S π a = liftedFibre S π b from ?_)⟩
  have hr : S.fibres.r (π a) (π b) :=
    (pathComponentIn_subset h : b ∈ π ⁻¹' {x | S.fibres.r (π a) x})
  have hset : {x | S.fibres.r (π b) x} = {x | S.fibres.r (π a) x} :=
    ext fun _ => ⟨S.fibres.trans hr, S.fibres.trans (S.fibres.symm hr)⟩
  rw [liftedFibre, liftedFibre, hset]
  exact (pathComponentIn_congr h).symm

/-- Points of one circle lie over one fibre. -/
theorem rel_of_coverMk_eq {a b : E} (h : coverMk S π a = coverMk S π b) :
    S.fibres.r (π a) (π b) :=
  (pathComponentIn_subset (coverMk_eq_iff.1 h) : b ∈ π ⁻¹' {x | S.fibres.r (π a) x})

/-- A path over one fibre stays on one circle. -/
theorem coverMk_eq_of_path {a b : E} (δ : Path a b) (h : ∀ t, S.fibres.r (π a) (π (δ t))) :
    coverMk S π a = coverMk S π b :=
  coverMk_eq_iff.2 ⟨δ, h⟩

/-- The projection is continuous. -/
theorem continuous_coverMk : Continuous (coverMk S π) := continuous_quotient_mk'

/-- The projection is onto. -/
theorem coverMk_surjective : Function.Surjective (coverMk S π) := Quotient.mk_surjective

/-- A map over the identity carries circles to circles. -/
theorem coverMk_map_eq {f : E → E} (hf : Continuous f) (hfπ : ∀ a, π (f a) = π a) {a b : E}
    (h : coverMk S π a = coverMk S π b) : coverMk S π (f a) = coverMk S π (f b) := by
  obtain ⟨δ, hδ⟩ := coverMk_eq_iff.1 h
  refine coverMk_eq_of_path (δ.map hf) fun t => ?_
  show S.fibres.r (π (f a)) (π (f (δ t)))
  rw [hfπ, hfπ]
  exact hδ t

variable {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} {Ψ : ℂ × Circle → E}

namespace IsSheet

variable [T2Space E] (hΨ : IsSheet S π p q φ Ψ)
include hΨ

omit [T2Space E] in
/-- The sheet covers its tube. -/
theorem map_mem_range (v : ℂ × Circle) : π (Ψ v) ∈ range φ := ⟨_, (hΨ.map_eq v).symm⟩

/-- **The circles of a sheet are straight.** -/
theorem liftedFibre_eq (z : ℂ) (u : Circle) :
    liftedFibre S π (Ψ (z, u)) = Ψ '' ({z} ×ˢ univ) := by
  have hcirc : ∀ u', S.fibres.r (π (Ψ (z, u))) (π (Ψ (z, u'))) := fun u' => by
    rw [hΨ.map_eq, hΨ.map_eq, hΨ.isTube.rel_iff]
    exact ⟨u' / u, by rw [← unwrap_mul, div_mul_cancel]⟩
  have hpc : IsPathConnected (Ψ '' ({z} ×ˢ (univ : Set Circle))) := by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    rw [singleton_prod, image_image, image_univ]
    exact isPathConnected_range (hΨ.isOpenEmbedding.continuous.comp (by fun_prop))
  refine Subset.antisymm ?_ (hpc.subset_pathComponentIn
    (mem_image_of_mem Ψ ⟨rfl, mem_univ u⟩) ?_)
  swap
  · rintro _ ⟨⟨z', u'⟩, ⟨hz', -⟩, rfl⟩
    obtain rfl : z' = z := hz'
    exact hcirc u'
  -- the other circles of the sheet over the fibre are finitely many
  let F := π ⁻¹' {x | S.fibres.r (π (Ψ (z, u))) x}
  have hfin : {ζ : ℂ | ∃ η : Circle, η ^ q = 1 ∧ ζ = ((η ^ (-p) : Circle) : ℂ) * z}.Finite := by
    refine (((Polynomial.nthRoots q (1 : ℂ)).toFinset.finite_toSet.preimage
      Circle.coe_injective.injOn).image fun η : Circle => ((η ^ (-p) : Circle) : ℂ) * z).subset ?_
    rintro _ ⟨η, hη, rfl⟩
    refine ⟨η, ?_, rfl⟩
    show (η : ℂ) ∈ ((Polynomial.nthRoots q (1 : ℂ)).toFinset : Set ℂ)
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hΨ.isTube.ne_zero)]
    rw [← Circle.coe_pow, hη, Circle.coe_one]
  set Z := {ζ : ℂ | ∃ η : Circle, η ^ q = 1 ∧ ζ = ((η ^ (-p) : Circle) : ℂ) * z} \ {z}
  have hO : IsOpen (Ψ '' (Zᶜ ×ˢ univ)) :=
    hΨ.isOpenEmbedding.isOpenMap _ (hfin.sdiff.isClosed.isOpen_compl.prod isOpen_univ)
  have hOF : Ψ '' (Zᶜ ×ˢ univ) ∩ F ⊆ Ψ '' ({z} ×ˢ univ) := by
    rintro _ ⟨⟨⟨z', u'⟩, ⟨hz', -⟩, rfl⟩, hr⟩
    have hr' : S.fibres.r (φ (unwrap p q (z, u))) (φ (unwrap p q (z', u'))) := by
      rw [← hΨ.map_eq, ← hΨ.map_eq]
      exact hr
    obtain ⟨θ, hθ⟩ := (hΨ.isTube.rel_iff _ _).1 hr'
    rw [← unwrap_mul] at hθ
    obtain ⟨η, hη, he, -⟩ := exists_root_of_unwrap_eq (hΨ.isTube.isOpenEmbedding.injective hθ)
    exact ⟨_, ⟨not_not.1 fun hne => hz' ⟨⟨η, hη, he⟩, hne⟩, mem_univ u'⟩, rfl⟩
  have hK : IsClosed (Ψ '' ({z} ×ˢ (univ : Set Circle))) :=
    ((isCompact_singleton.prod isCompact_univ).image hΨ.isOpenEmbedding.continuous).isClosed
  intro x hx
  by_contra hxK
  obtain ⟨y, hy, hyO, hyK⟩ := (isPathConnected_pathComponentIn (F := F) (x := Ψ (z, u))
    (S.fibres.refl _)).isConnected.isPreconnected _ _ hO hK.isOpen_compl
      (fun y _ => (em (y ∈ Ψ '' ({z} ×ˢ (univ : Set Circle)))).imp
        (fun ⟨w, hw, e⟩ => ⟨w, ⟨fun hn => hn.2 hw.1, mem_univ _⟩, e⟩) id)
      ⟨_, mem_liftedFibre_self _, _, ⟨fun hn => hn.2 (mem_singleton _), mem_univ u⟩, rfl⟩
      ⟨x, hx, hxK⟩
  exact hyK (hOF ⟨hyO, pathComponentIn_subset hy⟩)

/-- Two points of a sheet have one circle exactly when their planar parts agree. -/
theorem coverMk_eq_coverMk_iff {v w : ℂ × Circle} :
    coverMk S π (Ψ v) = coverMk S π (Ψ w) ↔ v.1 = w.1 := by
  rw [coverMk_eq_iff, hΨ.liftedFibre_eq, hΨ.isOpenEmbedding.injective.mem_set_image]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, mem_univ _⟩⟩

/-- The circle of a point of a sheet lies on it. -/
theorem exists_eq_of_coverMk_eq {v : ℂ × Circle} {a : E}
    (h : coverMk S π (Ψ v) = coverMk S π a) : ∃ u, Ψ (v.1, u) = a := by
  rw [coverMk_eq_iff, hΨ.liftedFibre_eq] at h
  obtain ⟨⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := h
  obtain rfl : z = v.1 := hz
  exact ⟨u, rfl⟩

omit [T2Space E] in
/-- The chart of a sheet in the space of circles. -/
theorem continuous_chart : Continuous fun z => coverMk S π (Ψ (z, 1)) :=
  continuous_coverMk.comp (hΨ.isOpenEmbedding.continuous.comp (by fun_prop))

/-- The circles over the chart of a sheet form the sheet. -/
theorem preimage_range_chart :
    coverMk S π ⁻¹' range (fun z => coverMk S π (Ψ (z, 1))) = range Ψ := by
  ext a
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := hΨ.exists_eq_of_coverMk_eq hz
    exact mem_range_self _
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, hΨ.coverMk_eq_coverMk_iff.2 rfl⟩

end IsSheet

namespace IsFibreCovering

variable (hπ : IsFibreCovering S π)
include hπ

/-- The cover is Hausdorff. -/
theorem t2Space : T2Space E := by
  have := S.isOrientableManifold.1
  refine ⟨fun a b hab => ?_⟩
  by_cases h : π a = π b
  · exact hπ.isCoveringMap.isSeparatedMap a b h hab
  · exact separated_by_continuous π.continuous h

variable (hM : TopManifold.boundary 3 M = ∅)
include hM

/-- Every point is on a sheet. -/
theorem exists_sheet (a : E) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (Ψ : ℂ × Circle → E),
      IsSheet S π p q φ Ψ ∧ a ∈ range Ψ := by
  obtain ⟨p, q, φ, h, -, hx⟩ := S.exists_isTube hM (π a) (W := univ) Filter.univ_mem
  obtain ⟨Ψ, hΨ, ha⟩ := hπ.exists_isSheet h ⟨_, hx⟩
  exact ⟨p, q, φ, Ψ, hΨ, ha⟩

/-- The projection is open. -/
theorem isOpenMap_coverMk : IsOpenMap (coverMk S π) := by
  have := hπ.t2Space
  intro O hO
  refine isOpen_coinduced.2 (isOpen_iff_mem_nhds.2 ?_)
  rintro y ⟨x, hxO, hxy⟩
  obtain ⟨p, q, φ, Ψ, hΨ, ⟨⟨z, u⟩, rfl⟩⟩ := hπ.exists_sheet hM y
  obtain ⟨u', rfl⟩ := hΨ.exists_eq_of_coverMk_eq hxy.symm
  have hW : IsOpen (Ψ '' ({ζ | Ψ (ζ, u') ∈ O} ×ˢ (univ : Set Circle))) :=
    hΨ.isOpenEmbedding.isOpenMap _ ((hO.preimage
      (hΨ.isOpenEmbedding.continuous.comp (by fun_prop))).prod isOpen_univ)
  refine Filter.mem_of_superset (hW.mem_nhds ⟨(z, u), ⟨hxO, mem_univ _⟩, rfl⟩) ?_
  rintro _ ⟨⟨ζ, v⟩, ⟨hζ, -⟩, rfl⟩
  exact ⟨_, hζ, hΨ.coverMk_eq_coverMk_iff.2 rfl⟩

/-- The projection is an open quotient map. -/
theorem isOpenQuotientMap_coverMk : IsOpenQuotientMap (coverMk S π) :=
  ⟨coverMk_surjective, continuous_coverMk, hπ.isOpenMap_coverMk hM⟩

/-- The chart of a sheet is an open embedding of the plane. -/
theorem isOpenEmbedding_chart (hΨ : IsSheet S π p q φ Ψ) :
    IsOpenEmbedding fun z => coverMk S π (Ψ (z, 1)) := by
  have := hπ.t2Space
  refine .of_continuous_injective_isOpenMap hΨ.continuous_chart
    (fun z w h => hΨ.coverMk_eq_coverMk_iff.1 h) fun U hU => ?_
  have e : (fun z => coverMk S π (Ψ (z, 1))) '' U = coverMk S π '' (Ψ '' (U ×ˢ univ)) := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨(z, 1), ⟨hz, mem_univ _⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z, v⟩, ⟨hz, -⟩, rfl⟩, rfl⟩
      exact ⟨z, hz, hΨ.coverMk_eq_coverMk_iff.2 rfl⟩
  rw [e]
  exact hπ.isOpenMap_coverMk hM _ (hΨ.isOpenEmbedding.isOpenMap _ (hU.prod isOpen_univ))

/-- Every point of the space of circles is in a chart. -/
theorem exists_plane_chart (b : Quotient (liftedFibres S π)) :
    ∃ e : OpenPartialHomeomorph (Quotient (liftedFibres S π)) ℂ, b ∈ e.source := by
  have := hπ.t2Space
  obtain ⟨a, rfl⟩ := coverMk_surjective b
  obtain ⟨p, q, φ, Ψ, hΨ, ⟨v, rfl⟩⟩ := hπ.exists_sheet hM a
  refine ⟨((hπ.isOpenEmbedding_chart hM hΨ).toOpenPartialHomeomorph _).symm, ?_⟩
  rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨v.1, hΨ.coverMk_eq_coverMk_iff.2 rfl⟩

/-- The space of circles is Hausdorff. -/
theorem t2Space_fibres : T2Space (Quotient (liftedFibres S π)) := by
  have := hπ.t2Space
  rw [t2Space_iff_of_isOpenQuotientMap (hπ.isOpenQuotientMap_coverMk hM), ← isOpen_compl_iff,
    isOpen_iff_mem_nhds]
  rintro ⟨a, b⟩ hab
  by_cases hr : S.fibres.r (π a) (π b)
  · obtain ⟨p, q, φ, Ψ, hΨ, ⟨v, rfl⟩⟩ := hπ.exists_sheet hM a
    obtain ⟨w, hw⟩ := hΨ.map_mem_range v
    obtain ⟨Ψ', hΨ', ⟨v', rfl⟩⟩ := hπ.exists_isSheet hΨ.isTube (e := b)
      (hΨ.isTube.mem_range w (by rw [hw]; exact hr))
    by_cases hrange : range Ψ = range Ψ'
    · obtain ⟨v'', hv''⟩ : Ψ' v' ∈ range Ψ := hrange ▸ mem_range_self v'
      rw [← hv''] at hab ⊢
      obtain ⟨U, V, hU, hV, hvU, hvV, hUV⟩ :=
        t2_separation fun h => hab (hΨ.coverMk_eq_coverMk_iff.2 h)
      refine Filter.mem_of_superset (prod_mem_nhds
        ((hΨ.isOpenEmbedding.isOpenMap _ (hU.prod isOpen_univ)).mem_nhds
          ⟨v, ⟨hvU, mem_univ _⟩, rfl⟩)
        ((hΨ.isOpenEmbedding.isOpenMap _ (hV.prod isOpen_univ)).mem_nhds
          ⟨v'', ⟨hvV, mem_univ _⟩, rfl⟩)) ?_
      rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ h
      exact disjoint_left.1 hUV hx.1 ((hΨ.coverMk_eq_coverMk_iff.1 h).symm ▸ hy.1)
    · refine Filter.mem_of_superset (prod_mem_nhds
        (hΨ.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self v))
        (hΨ'.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self v'))) ?_
      rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ h
      obtain ⟨u, hu⟩ := hΨ.exists_eq_of_coverMk_eq h
      exact hrange (hπ.range_eq_of_mem hΨ hΨ' ⟨_, hu⟩ (mem_range_self y))
  · refine Filter.mem_of_superset ((S.isClosed_setOf_rel.preimage
      (π.continuous.prodMap π.continuous)).isOpen_compl.mem_nhds hr) ?_
    exact fun _ h h' => h (rel_of_coverMk_eq h')

/-- The space of circles is second countable when the fibres of the cover are countable. -/
theorem secondCountableTopology_fibres (hcount : ∀ x, (π ⁻¹' {x}).Countable) :
    SecondCountableTopology (Quotient (liftedFibres S π)) := by
  have := hπ.t2Space
  have := S.isOrientableManifold.2.1
  -- countably many tubes, each with countably many sheets
  choose P Qn φ hφ _ hφx using fun x : M => S.exists_isTube hM x (W := univ) Filter.univ_mem
  obtain ⟨T, hT, hTM⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => range (φ x))
    fun x => (hφ x).isOpenEmbedding.isOpen_range
  have hsheet : ∀ x, ∀ e : ↥(π ⁻¹' {x}), ∃ Ψ, IsSheet S π (P x) (Qn x) (φ x) Ψ ∧ ↑e ∈ range Ψ :=
    fun x e => hπ.exists_isSheet (hφ x) ⟨(0, 1), (hφx x).trans e.2.symm⟩
  choose Ψ hΨ hΨe using hsheet
  have : Countable ↥T := hT.to_subtype
  have : ∀ x, Countable ↥(π ⁻¹' {x}) := fun x => (hcount x).to_subtype
  have hcover : ⋃ i : Σ x : T, ↥(π ⁻¹' {x.1}),
      range (fun z => coverMk S π (Ψ i.1.1 i.2 (z, 1))) = univ := by
    refine eq_univ_of_forall fun b => ?_
    obtain ⟨a, rfl⟩ := coverMk_surjective b
    have ha : π a ∈ ⋃ x ∈ T, range (φ x) := by
      rw [hTM]
      exact mem_iUnion.2 ⟨π a, _, hφx _⟩
    obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 ha
    obtain ⟨Ψ₁, hΨ₁, hv⟩ := hπ.exists_isSheet (hφ x) hax
    -- the sheet goes through a point over the centre of its tube
    obtain ⟨v₀, hv₀⟩ := unwrap_surjective (p := P x) (hφ x).ne_zero (0, 1)
    let e : ↥(π ⁻¹' {x}) := ⟨Ψ₁ v₀, by
      show π (Ψ₁ v₀) = x
      rw [hΨ₁.map_eq, hv₀, hφx]⟩
    obtain ⟨w, rfl⟩ := (hπ.range_eq_of_mem hΨ₁ (hΨ x e) (mem_range_self v₀) (hΨe x e)) ▸ hv
    exact mem_iUnion.2 ⟨⟨⟨x, hx⟩, e⟩, w.1, (hΨ x e).coverMk_eq_coverMk_iff.2 rfl⟩
  have hopen := fun i : Σ x : T, ↥(π ⁻¹' {x.1}) =>
    hπ.isOpenEmbedding_chart hM (hΨ i.1.1 i.2)
  have : ∀ i : Σ x : T, ↥(π ⁻¹' {x.1}),
      SecondCountableTopology (range fun z => coverMk S π (Ψ i.1.1 i.2 (z, 1))) :=
    fun i => (hopen i).isEmbedding.toHomeomorph.symm.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun i => (hopen i).isOpen_range) hcover

/-- The space of circles is not compact when the fibres of the cover are infinite. -/
theorem not_compactSpace_fibres [Nonempty E] (hinf : ∀ x, (π ⁻¹' {x}).Infinite) :
    ¬ CompactSpace (Quotient (liftedFibres S π)) := by
  have := hπ.t2Space
  have := S.isOrientableManifold.1
  intro hB
  choose P Qn φ Ψ hΨ hΨa using hπ.exists_sheet hM
  choose v hv using hΨa
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun a => (fun z => coverMk S π (Ψ a (z, 1))) '' Metric.ball (v a).1 1)
    (fun a => (hπ.isOpenEmbedding_chart hM (hΨ a)).isOpenMap _ Metric.isOpen_ball) fun b _ => by
      obtain ⟨a, rfl⟩ := coverMk_surjective b
      exact mem_iUnion.2 ⟨a, _, Metric.mem_ball_self one_pos,
        (((hΨ a).coverMk_eq_coverMk_iff (v := ((v a).1, 1)) (w := v a)).2 rfl).trans
          (congrArg _ (hv a))⟩
  have hE : IsCompact (univ : Set E) := by
    refine (t.finite_toSet.isCompact_biUnion fun a _ => ((isCompact_closedBall (v a).1 1).prod
      (isCompact_univ (X := Circle))).image (hΨ a).isOpenEmbedding.continuous).of_isClosed_subset
      isClosed_univ fun y _ => ?_
    obtain ⟨a, ha, z, hz, hzy⟩ := mem_iUnion₂.1 (ht (mem_univ (coverMk S π y)))
    obtain ⟨u, hu⟩ := (hΨ a).exists_eq_of_coverMk_eq hzy
    exact mem_iUnion₂.2 ⟨a, ha, (z, u), ⟨Metric.ball_subset_closedBall hz, mem_univ _⟩, hu⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  have hd : IsDiscrete (π ⁻¹' {π a}) := isDiscrete_iff_discreteTopology.2
    (hπ.isCoveringMap (π a)).discreteTopology_fiber
  exact hinf (π a) ((hE.of_isClosed_subset (isClosed_singleton.preimage π.continuous)
    (subset_univ _)).finite hd)

/-- Near every point of the space of circles the cover is a product. -/
theorem exists_isTrivialPullback_nhds (b : Quotient (liftedFibres S π)) :
    ∃ A ∈ 𝓝 b, ∃ (Φ : E × Quotient (liftedFibres S π) → Circle)
      (P : Quotient (liftedFibres S π) × Circle → E),
      IsTrivialPullback (coverMk S π) id A Φ P := by
  have := hπ.t2Space
  obtain ⟨a, rfl⟩ := coverMk_surjective b
  obtain ⟨p, q, φ, Ψ, hΨ, hb⟩ := hπ.exists_sheet hM a
  have hc := hπ.isOpenEmbedding_chart hM hΨ
  let c := hc.toOpenPartialHomeomorph _
  let d := hΨ.isOpenEmbedding.toOpenPartialHomeomorph _
  have hd : ∀ v, d.symm (Ψ v) = v := fun v =>
    hΨ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hcinv : ∀ z, c.symm (coverMk S π (Ψ (z, 1))) = z := fun z =>
    hc.toOpenPartialHomeomorph_left_inv
  refine ⟨_, hc.isOpen_range.mem_nhds ((Set.ext_iff.1 hΨ.preimage_range_chart a).2 hb),
    fun x => (d.symm x.1).2, fun x => Ψ (c.symm x.1, x.2), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · refine continuous_snd.comp_continuousOn (d.symm.continuousOn.comp continuous_fst.continuousOn
      ?_)
    rintro ⟨x, b'⟩ ⟨hb', hx⟩
    have hx' : x ∈ coverMk S π ⁻¹' range (fun z => coverMk S π (Ψ (z, 1))) := by
      rw [mem_preimage, show coverMk S π x = b' from hx]
      exact hb'
    rw [hΨ.preimage_range_chart] at hx'
    simpa [d] using hx'
  · refine hΨ.isOpenEmbedding.continuous.comp_continuousOn
      ((c.symm.continuousOn.comp continuous_fst.continuousOn ?_).prodMk continuous_snd.continuousOn)
    rintro ⟨b', u⟩ ⟨hb', -⟩
    simpa [c] using hb'
  · rintro _ ⟨z, rfl⟩ u
    simp only [hcinv, id_eq]
    exact hΨ.coverMk_eq_coverMk_iff.2 rfl
  · rintro _ ⟨z, rfl⟩ u
    simp only [hd]
  · rintro x _ ⟨z, rfl⟩ hx
    obtain ⟨u, rfl⟩ := hΨ.exists_eq_of_coverMk_eq (v := (z, 1)) hx.symm
    simp only [hd, hcinv]

/-- **The circles of the cover are regular fibres.** -/
theorem isFibreClass_circle (f : C(Circle, E)) (hf : Function.Injective f)
    (hfc : ∀ θ, coverMk S π (f θ) = coverMk S π (f 1)) :
    IsFibreClass S (mapOfEq (π.comp f) (rfl : π (f 1) = π (f 1))
      (Circle.positiveGenerator 1)) := by
  have := hπ.t2Space
  obtain ⟨p, q, φ, Ψ, hΨ, ⟨⟨z, u⟩, hz⟩⟩ := hπ.exists_sheet hM (f 1)
  have hmem : ∀ θ, ∃ v, Ψ (z, v) = f θ := fun θ =>
    hΨ.exists_eq_of_coverMk_eq (v := (z, u)) (by rw [hz, hfc θ])
  choose s hs using hmem
  let d := hΨ.isOpenEmbedding.toOpenPartialHomeomorph _
  have hsd : ∀ θ, s θ = (d.symm (f θ)).2 := fun θ => by
    rw [← hs θ]
    exact congrArg Prod.snd
      (hΨ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv (x := (z, s θ))).symm
  have hsc : Continuous s := by
    rw [show s = fun θ => (d.symm (f θ)).2 from funext hsd]
    refine continuous_snd.comp (d.symm.continuousOn.comp_continuous f.continuous fun θ => ?_)
    rw [← hs θ]
    simp [d]
  -- the circle coordinate, turned to start at one
  let τ : C(Circle, Circle) := ⟨fun θ => s θ * u⁻¹, hsc.mul continuous_const⟩
  have hτ1 : τ 1 = 1 := by
    have : s 1 = u := congrArg Prod.snd (hΨ.isOpenEmbedding.injective ((hs 1).trans hz.symm))
    simp [τ, this]
  have hτi : Function.Injective τ := fun θ θ' h => hf <| by
    rw [← hs θ, ← hs θ', mul_right_cancel (h : s θ * u⁻¹ = s θ' * u⁻¹)]
  have ha : φ (unwrap p q (z, u)) = π (f 1) := by rw [← hΨ.map_eq, hz]
  have he : π.comp f = ((tubeMap hΨ.isTube).comp (orbit p q (unwrap p q (z, u)))).comp τ := by
    ext θ
    simp only [ContinuousMap.comp_apply, orbit, tubeMap, ContinuousMap.coe_mk, τ]
    rw [← unwrap_mul, inv_mul_cancel_right, ← hΨ.map_eq, hs]
  have hd := isFibreClass_orbit (S := S) hΨ.isTube ha
  rw [mapOfEq_congr he rfl (by rw [← he]),
    ← mapOfEq_mapOfEq ((tubeMap hΨ.isTube).comp (orbit p q (unwrap p q (z, u)))) τ hτ1
      ((congrArg φ orbit_one).trans ha) (Circle.positiveGenerator 1)]
  rcases mapOfEq_positiveGenerator_of_injective τ hτi hτ1 with e | e <;> rw [e]
  · exact hd
  · rw [map_inv]
    exact hd.inv

/-- **The space of circles is simply connected.** -/
theorem simplyConnectedSpace_fibres [PathConnectedSpace E] :
    SimplyConnectedSpace (Quotient (liftedFibres S π)) := by
  have := hπ.t2Space
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨coverMk_surjective.pathConnectedSpace continuous_coverMk, fun b γ => ?_⟩
  obtain ⟨e, rfl⟩ := coverMk_surjective b
  -- an exact lift, closed along the circle
  have hγ : Continuous fun x : ℝ × ℝ => γ.extend x.1 := by fun_prop
  obtain ⟨Φ, P, hP⟩ := exists_isTrivialPullback_univ (p := coverMk S π)
    (f := fun x : ℝ × ℝ => γ.extend x.1) fun x => by
      obtain ⟨A, hA, Φ, P, h⟩ := hπ.exists_isTrivialPullback_nhds hM (γ.extend x.1)
      exact ⟨_, hγ.continuousAt.preimage_mem_nhds hA, _, _, h.comp hγ⟩
  have hPc : Continuous P := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hP.continuousOn_param
  let v₀ := Φ (e, (0, 0))
  let δ : Path e (P ((1, 0), v₀)) :=
    { toFun := fun t => P (((t : ℝ), 0), v₀)
      continuous_toFun := hPc.comp (by fun_prop)
      source' := hP.param_coord e (0, 0) (mem_univ _) (by simp)
      target' := by simp }
  have hδ : ∀ t, coverMk S π (δ t) = γ t := fun t =>
    (hP.proj_param ((t : ℝ), 0) (mem_univ _) v₀).trans (γ.extend_extends' t)
  have h1 : coverMk S π (P ((1, 0), v₀)) = coverMk S π e := by
    have := hδ 1
    rwa [δ.target, γ.target] at this
  obtain ⟨η, hη⟩ := coverMk_eq_iff.1 h1
  have hηc : ∀ t, coverMk S π (η t) = coverMk S π (P ((1, 0), v₀)) := fun t =>
    (coverMk_eq_of_path ((η.subpath 0 t).cast η.source.symm rfl) fun s => hη _).symm
  let c : C(E, Quotient (liftedFibres S π)) := ⟨coverMk S π, continuous_coverMk⟩
  have hmapped : ((δ.trans η).map c.continuous).Homotopic γ := by
    rw [Path.map_trans, show δ.map c.continuous = γ.cast rfl h1 from Path.ext (funext hδ),
      show η.map c.continuous = (Path.refl (coverMk S π e)).cast h1 rfl from
        Path.ext (funext fun t => (hηc t).trans h1)]
    rw [← Path.cast_trans]
    exact ⟨Path.Homotopy.transRefl γ⟩
  refine hmapped.symm.trans ?_
  -- the loops of the cover are powers of a circle
  obtain ⟨p, q, φ, Ψ, hΨ, ⟨⟨z, u⟩, hz⟩⟩ := hπ.exists_sheet hM e
  let f : C(Circle, E) := ⟨fun θ => Ψ (z, θ * u),
    hΨ.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hf1 : f 1 = e := by simpa [f] using hz
  subst hf1
  have hcirc : ∀ θ, coverMk S π (f θ) = coverMk S π (f 1) := fun θ =>
    hΨ.coverMk_eq_coverMk_iff.2 rfl
  have hfc := hπ.isFibreClass_circle hM f (fun θ θ' h => mul_right_cancel
    (congrArg Prod.snd (hΨ.isOpenEmbedding.injective h))) hcirc
  set g : FundamentalGroup E (f 1) := fromPath (Path.Homotopic.Quotient.mk (δ.trans η))
  obtain ⟨m, hm⟩ : FundamentalGroup.map π (f 1) g ∈ Subgroup.zpowers (mapOfEq (π.comp f)
      (rfl : π (f 1) = π (f 1)) (Circle.positiveGenerator 1)) := by
    rw [← hπ.range_map _ _ hfc]
    exact ⟨g, rfl⟩
  have hg : g = mapOfEq f rfl (Circle.positiveGenerator 1) ^ m := by
    refine hπ.isCoveringMap.injective_path_homotopic_map _ _ ?_
    show FundamentalGroup.map π (f 1) g = FundamentalGroup.map π (f 1) _
    rw [map_zpow, ← mapOfEq_rfl π (mapOfEq f rfl (Circle.positiveGenerator 1)),
      mapOfEq_mapOfEq]
    exact hm.symm
  have hcg : FundamentalGroup.map c (f 1) g = 1 := by
    rw [hg, map_zpow, ← mapOfEq_rfl c (mapOfEq f rfl (Circle.positiveGenerator 1)),
      mapOfEq_mapOfEq, mapOfEq_congr
        (show c.comp f = ContinuousMap.const Circle (coverMk S π (f 1)) from
          ContinuousMap.ext hcirc) rfl rfl, positiveGenerator_one]
    have h0 : mapOfEq (ContinuousMap.const Circle (coverMk S π (f 1)))
        (rfl : coverMk S π (f 1) = coverMk S π (f 1))
        (circleClass (ContinuousMap.id Circle)) = 1 :=
      (mapOfEq_apply _ rfl _).trans (congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun _ => rfl)))
    exact (congrArg (· ^ m) h0).trans (one_zpow m)
  exact Path.Homotopic.Quotient.exact hcg

/-- **Over a plane the cover is the plane times the circle.** -/
theorem exists_product (g : ℂ ≃ₜ Quotient (liftedFibres S π)) :
    ∃ H : ℂ × Circle ≃ₜ E, ∀ v, coverMk S π (H v) = g v.1 := by
  have := hπ.t2Space
  let κ : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have hg : Continuous (g ∘ κ.symm) := g.continuous.comp κ.symm.continuous
  obtain ⟨Φ, P, hP⟩ := exists_isTrivialPullback_univ (p := coverMk S π) (f := g ∘ κ.symm)
    fun x => by
      obtain ⟨A, hA, Φ, P, h⟩ := hπ.exists_isTrivialPullback_nhds hM ((g ∘ κ.symm) x)
      exact ⟨_, hg.continuousAt.preimage_mem_nhds hA, _, _, h.comp hg⟩
  have hPc : Continuous P := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hP.continuousOn_param
  let h : ℂ × Circle → E := fun v => P (κ v.1, v.2)
  have hp : ∀ v, coverMk S π (h v) = g v.1 := fun v =>
    (hP.proj_param _ (mem_univ _) _).trans (by simp)
  obtain ⟨hopen, hrange⟩ := Topology.isOpenEmbedding_of_comp_eq continuous_coverMk
    g.isOpenEmbedding (e := h)
    (hPc.comp ((κ.continuous.comp continuous_fst).prodMk continuous_snd)) hp
    (fun z u u' e => by
      simpa [h, hP.coord_param _ (mem_univ _)] using congrArg (fun x => Φ (x, κ z)) e)
    (fun z x hx => ⟨Φ (x, κ z), hP.param_coord x (κ z) (mem_univ _) (by simpa using hx)⟩)
  rw [g.surjective.range_eq, preimage_univ] at hrange
  exact ⟨hopen.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hrange), hp⟩

end IsFibreCovering

end NormalSurfaces.SeifertClass
