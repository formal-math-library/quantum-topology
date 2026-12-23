import Canon.Lemmas.Manifold3.SeifertFibred.Closed
import Canon.Lemmas.Manifold3.SeifertFibred.Tubes

/-!
# The space of fibres of a Seifert fibration

The space of fibres is the quotient by the partition into fibres. The projection is open, and the
quotient is Hausdorff and second countable; every open tube gives a plane chart of it, so that
without boundary it is a surface. Its regular points, those under a tube of type `(0, 1)`, form an
open set with discrete complement, over which the projection is a circle bundle.

* `Manifold3.SeifertFibration.fibreMk`: the projection.
* `Manifold3.SeifertFibration.IsTube.exists_chart`: the chart of a tube.
* `Manifold3.SeifertFibration.regularPart`: the regular points.
* `Manifold3.SeifertFibration.isCompact_preimage_fibreMk`: the projection is proper.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- The projection of a Seifert fibred space to its space of fibres. -/
def SeifertFibration.fibreMk (x : M) : Quotient S.fibres := Quotient.mk S.fibres x

/-- Two points have one projection exactly when they lie on one fibre. -/
theorem SeifertFibration.fibreMk_eq_iff {x y : M} :
    S.fibreMk x = S.fibreMk y ↔ S.fibres.r x y :=
  Quotient.eq

/-- The projection is surjective. -/
theorem SeifertFibration.fibreMk_surjective : Function.Surjective S.fibreMk :=
  Quotient.mk_surjective

/-- The projection is continuous. -/
theorem SeifertFibration.continuous_fibreMk : Continuous S.fibreMk :=
  continuous_quotient_mk'

/-- The projection is open: the union of the fibres that meet an open set is open. -/
theorem SeifertFibration.isOpenMap_fibreMk : IsOpenMap S.fibreMk := by
  intro U hU
  refine isOpen_coinduced.mpr (isOpen_iff_mem_nhds.mpr fun y hy => ?_)
  obtain ⟨u, hu, huy⟩ := hy
  obtain ⟨N, p, q, e, hN, hsat, -, -, he⟩ := S.exists_nhds_nat y
  have hyN : N ∈ 𝓝 y := mem_nhdsSet_iff_forall.mp hN y (S.fibres.refl y)
  have hy' : y ∈ N := subset_of_mem_nhdsSet hN (S.fibres.refl y)
  have hu' : u ∈ N := hsat y hy' u (S.fibres.symm (S.fibreMk_eq_iff.mp huy))
  obtain ⟨θ, hθ⟩ := (he ⟨u, hu'⟩ ⟨y, hy'⟩).mp (S.fibreMk_eq_iff.mp huy)
  -- near `y`, acting by `θ⁻¹` in the model lands in `U`
  have hcont : Continuous fun z : N => ((e.symm (solidTorusAct p q θ⁻¹ (e z))) : M) :=
    continuous_subtype_val.comp (e.symm.continuous.comp ((continuous_solidTorusAct p q).comp
      (continuous_const.prodMk e.continuous)))
  have hbase : (e.symm (solidTorusAct p q θ⁻¹ (e ⟨y, hy'⟩)) : M) = u := by
    rw [hθ, ← solidTorusAct_mul, inv_mul_cancel, solidTorusAct_one, e.symm_apply_apply]
  have hnear : (fun z : N => ((e.symm (solidTorusAct p q θ⁻¹ (e z))) : M)) ⁻¹' U ∈
      𝓝 (⟨y, hy'⟩ : N) := (hU.preimage hcont).mem_nhds (by rw [mem_preimage, hbase]; exact hu)
  rw [nhds_subtype_eq_comap] at hnear
  obtain ⟨V, hV, hVU⟩ := hnear
  refine Filter.mem_of_superset (Filter.inter_mem hV hyN) fun z hz => ?_
  refine ⟨_, hVU (show (⟨z, hz.2⟩ : N) ∈ Subtype.val ⁻¹' V from hz.1), S.fibreMk_eq_iff.mpr ?_⟩
  refine (he _ ⟨z, hz.2⟩).mpr ⟨θ, ?_⟩
  rw [e.apply_symm_apply, solidTorusAct_act_inv]

/-- The projection is an open quotient map. -/
theorem SeifertFibration.isOpenQuotientMap_fibreMk : IsOpenQuotientMap S.fibreMk :=
  ⟨S.fibreMk_surjective, S.continuous_fibreMk, S.isOpenMap_fibreMk⟩

/-- The space of fibres is Hausdorff. -/
theorem SeifertFibration.t2Space_fibreSpace : T2Space (Quotient S.fibres) := by
  rw [t2Space_iff_of_isOpenQuotientMap S.isOpenQuotientMap_fibreMk]
  convert S.isClosed_setOf_rel using 1
  ext a
  exact S.fibreMk_eq_iff

/-- The space of fibres is second countable. -/
theorem SeifertFibration.secondCountableTopology_fibreSpace :
    SecondCountableTopology (Quotient S.fibres) :=
  have := S.isOrientableManifold.secondCountableTopology
  S.isOpenQuotientMap_fibreMk.isQuotientMap.secondCountableTopology S.isOpenMap_fibreMk

variable {S} {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}

/-- The image of a tube is a union of fibres. -/
theorem SeifertFibration.IsTube.mem_range (h : S.IsTube p q φ) (a : ℂ × Circle) {x : M}
    (hx : S.fibres.r (φ a) x) : x ∈ range φ := by
  obtain ⟨θ, rfl⟩ := (h.rel_iff a x).mp hx
  exact mem_range_self _

/-- The chart of a tube: an open embedding of the plane into the space of fibres, under which the
model projection becomes the projection to the space of fibres. -/
theorem SeifertFibration.IsTube.exists_chart (h : S.IsTube p q φ) :
    ∃ c : ℂ → Quotient S.fibres, IsOpenEmbedding c ∧
      (∀ a, c (tubeProj p q a) = S.fibreMk (φ a)) ∧ S.fibreMk ⁻¹' range c = range φ := by
  choose s hs using tubeProj_surjective (p := p) h.ne_zero
  have hc : ∀ a, S.fibreMk (φ (s (tubeProj p q a))) = S.fibreMk (φ a) := by
    intro a
    obtain ⟨θ, hθ⟩ := (tubeProj_eq_iff h.isCoprime h.ne_zero).mp (hs (tubeProj p q a))
    exact S.fibreMk_eq_iff.mpr ((h.rel_iff _ _).mpr ⟨θ, congrArg φ hθ⟩)
  refine ⟨fun v => S.fibreMk (φ (s v)), .of_continuous_injective_isOpenMap ?_ ?_ ?_, hc, ?_⟩
  · have hq : IsQuotientMap (tubeProj p q) := (isOpenMap_tubeProj h.ne_zero).isQuotientMap
      continuous_tubeProj (tubeProj_surjective h.ne_zero)
    refine hq.continuous_iff.mpr ((S.continuous_fibreMk.comp h.isOpenEmbedding.continuous).congr ?_)
    exact fun a => (hc a).symm
  · intro v w hvw
    obtain ⟨θ, hθ⟩ := (h.rel_iff _ _).mp (S.fibreMk_eq_iff.mp hvw)
    rw [← hs w, h.isOpenEmbedding.injective hθ, tubeProj_tubeAct, hs]
  · intro U hU
    have himg : (fun v => S.fibreMk (φ (s v))) '' U =
        S.fibreMk '' (φ '' (tubeProj p q ⁻¹' U)) := by
      ext b
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨s v, by rwa [hs], rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨_, ha, hc a⟩
    rw [himg]
    exact S.isOpenMap_fibreMk _ (h.isOpenEmbedding.isOpenMap _
      (hU.preimage continuous_tubeProj))
  · ext x
    constructor
    · rintro ⟨v, hv⟩
      exact h.mem_range _ (S.fibreMk_eq_iff.mp hv)
    · rintro ⟨a, rfl⟩
      exact ⟨_, hc a⟩

variable (S)

/-- Without boundary every point of the space of fibres is the origin of the chart of a tube
inside any given neighbourhood of it. -/
theorem SeifertFibration.exists_tube_chart (hM : TopManifold.boundary 3 M = ∅)
    (b : Quotient S.fibres) {U : Set (Quotient S.fibres)} (hU : U ∈ 𝓝 b) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (c : ℂ → Quotient S.fibres),
      S.IsTube p q φ ∧ IsOpenEmbedding c ∧ (∀ a, c (tubeProj p q a) = S.fibreMk (φ a)) ∧
        S.fibreMk ⁻¹' range c = range φ ∧ range c ⊆ U ∧ c 0 = b := by
  obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
  have hW : S.fibreMk ⁻¹' U ∈ 𝓝ˢ {y | S.fibres.r y x} := mem_nhdsSet_iff_forall.mpr fun y hy =>
    S.continuous_fibreMk.continuousAt.preimage_mem_nhds (by rwa [S.fibreMk_eq_iff.mpr hy])
  obtain ⟨p, q, φ, hφ, hφU, hφx⟩ := S.exists_isTube hM x hW
  obtain ⟨c, hc, hcφ, hcr⟩ := hφ.exists_chart
  refine ⟨p, q, φ, c, hφ, hc, hcφ, hcr, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨a, rfl⟩ := tubeProj_surjective (p := p) hφ.ne_zero v
    rw [hcφ]
    exact hφU (mem_range_self a)
  · rw [← (tubeProj_eq_zero_iff (p := p) hφ.ne_zero).mpr (rfl : ((0, 1) : ℂ × Circle).1 = 0),
      hcφ, hφx]

/-- The regular points of the space of fibres: those under a tube of type `(0, 1)`. -/
def SeifertFibration.regularPart : Set (Quotient S.fibres) :=
  {b | ∃ φ : ℂ × Circle → M, S.IsTube 0 1 φ ∧ b ∈ S.fibreMk '' range φ}

/-- The regular points form an open set. -/
theorem SeifertFibration.isOpen_regularPart : IsOpen S.regularPart := by
  refine isOpen_iff_mem_nhds.mpr fun b ⟨φ, hφ, hb⟩ => ?_
  refine Filter.mem_of_superset
    ((S.isOpenMap_fibreMk _ hφ.isOpenEmbedding.isOpen_range).mem_nhds hb) fun b' hb' => ?_
  exact ⟨φ, hφ, hb'⟩

variable {S}

/-- A point under a tube with `q = 1` is regular. -/
theorem SeifertFibration.IsTube.mem_regularPart {p : ℤ} {φ : ℂ × Circle → M}
    (h : S.IsTube p 1 φ) (a : ℂ × Circle) : S.fibreMk (φ a) ∈ S.regularPart := by
  obtain ⟨φ', hφ', hr, -⟩ := h.exists_untwist
  exact ⟨φ', hφ', mem_image_of_mem _ (hr ▸ mem_range_self a)⟩

/-- Every point of a tube off its core is regular. -/
theorem SeifertFibration.IsTube.mem_regularPart_of_ne_zero {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    (h : S.IsTube p q φ) {a : ℂ × Circle} (ha : a.1 ≠ 0) :
    S.fibreMk (φ a) ∈ S.regularPart := by
  -- shrink the tube to the slice through `a`
  obtain ⟨δ, hδ, hδinj⟩ := exists_dist_lt_zpow_eq_one (Int.natCast_ne_zero.mpr h.ne_zero)
  have hn : 0 < ‖a.1‖ := norm_pos_iff.mpr ha
  obtain ⟨r, hr, hr2, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ‖a.1‖ / 2 ∧ r ≤ δ * ‖a.1‖ / 8 :=
    ⟨min (‖a.1‖ / 2) (δ * ‖a.1‖ / 8), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  let ψ : ℂ × Circle → ℂ × Circle := fun b => tubeAct p q b.2 (discMap a.1 r b.1, a.2)
  have hd : ∀ z, ‖discMap a.1 r z - a.1‖ < r := fun z => by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (discMap_mem_ball _ hr _)
  have hinj : Function.Injective ψ := by
    rintro ⟨z, η⟩ ⟨z', η'⟩ heq
    have h₁ : ((η ^ p : Circle) : ℂ) * discMap a.1 r z =
        ((η' ^ p : Circle) : ℂ) * discMap a.1 r z' :=
      congrArg Prod.fst heq
    have h₂ : η ^ q = η' ^ q :=
      mul_right_cancel (congrArg Prod.snd heq : η ^ q * a.2 = η' ^ q * a.2)
    set ξ : Circle := (η' / η) ^ p with hξdef
    have h₄ : (η' / η) ^ (q : ℤ) = 1 := by rw [zpow_natCast, div_pow, h₂, div_self']
    have h₅ : discMap a.1 r z = (ξ : ℂ) * discMap a.1 r z' := by
      rw [hξdef, div_zpow, Circle.coe_div, div_mul_eq_mul_div, ← h₁,
        mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]
    have h₆ : ξ ^ (q : ℤ) = 1 := by rw [hξdef, ← zpow_mul, mul_comm, zpow_mul, h₄, one_zpow]
    have h₇ : ξ = 1 := by
      by_contra hne
      have hdist : δ ≤ ‖(ξ : ℂ) - 1‖ := by
        by_contra hlt
        refine hne (hδinj ξ ?_ h₆)
        rw [show dist ξ 1 = dist (ξ : ℂ) ((1 : Circle) : ℂ) from rfl, dist_eq_norm,
          Circle.coe_one]
        exact not_le.mp hlt
      have hz' : ‖a.1‖ / 2 ≤ ‖discMap a.1 r z'‖ := by
        have := norm_le_norm_add_norm_sub' a.1 (discMap a.1 r z')
        rw [norm_sub_rev] at this
        linarith [hd z']
      have hge : δ * (‖a.1‖ / 2) ≤ ‖discMap a.1 r z - discMap a.1 r z'‖ := by
        rw [h₅, ← sub_one_mul, norm_mul]
        exact mul_le_mul hdist hz' (by positivity) (norm_nonneg _)
      have hle : ‖discMap a.1 r z - discMap a.1 r z'‖ ≤
          ‖discMap a.1 r z - a.1‖ + ‖discMap a.1 r z' - a.1‖ := by
        rw [norm_sub_rev (discMap a.1 r z') a.1]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith [hd z, hd z', mul_pos hδ hn]
    have hη : η = η' := (div_eq_one.mp (eq_one_of_zpow_eq_one h.isCoprime h₇ h₄)).symm
    rw [h₇, Circle.coe_one, one_mul] at h₅
    exact Prod.ext ((isOpenEmbedding_discMap _ hr).injective h₅) hη
  have hψ : IsOpenEmbedding ψ := by
    refine .of_continuous_injective_isOpenMap (continuous_tubeAct.comp (continuous_snd.prodMk
      (((isOpenEmbedding_discMap _ hr).continuous.comp continuous_fst).prodMk continuous_const)))
      hinj ?_
    exact (isOpenMap_tubeAct_slice h.ne_zero a.2).comp
      ((isOpenEmbedding_discMap _ hr).isOpenMap.prodMap IsOpenMap.id)
  refine ⟨φ ∘ ψ, ⟨h.isOpenEmbedding.comp hψ, isCoprime_zero_left.mpr (by simp), one_ne_zero,
    fun b x => ?_⟩, mem_image_of_mem _ ⟨(0, 1), ?_⟩⟩
  · have hcomm : ∀ θ, tubeAct p q θ (ψ b) = ψ (tubeAct 0 1 θ b) := by
      intro θ
      change tubeAct p q θ (tubeAct p q b.2 (discMap a.1 r b.1, a.2)) = _
      rw [← tubeAct_mul]
      simp [ψ, tubeAct]
    simp only [Function.comp_apply, h.rel_iff, hcomm]
  · simp [ψ, discMap_zero, tubeAct_one]

variable (S)

/-- The points that are not regular are isolated. -/
theorem SeifertFibration.eventually_mem_regularPart (hM : TopManifold.boundary 3 M = ∅)
    (b : Quotient S.fibres) : ∀ᶠ b' in 𝓝[≠] b, b' ∈ S.regularPart := by
  obtain ⟨p, q, φ, c, hφ, hc, hcφ, -, -, hc0⟩ := S.exists_tube_chart hM b Filter.univ_mem
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hc.isOpen_range.mem_nhds ⟨0, hc0⟩]
  rintro _ ⟨v, rfl⟩ hne
  obtain ⟨a, rfl⟩ := tubeProj_surjective (p := p) hφ.ne_zero v
  rw [hcφ]
  refine hφ.mem_regularPart_of_ne_zero fun ha => hne ?_
  rw [(tubeProj_eq_zero_iff (p := p) hφ.ne_zero).mpr ha, hc0]
  rfl

/-- The set of points that are not regular is closed and meets every compact set in finitely
many points. -/
theorem SeifertFibration.finite_compl_regularPart_inter (hM : TopManifold.boundary 3 M = ∅)
    {K : Set (Quotient S.fibres)} (hK : IsCompact K) : (K \ S.regularPart).Finite := by
  refine (hK.diff S.isOpen_regularPart).finite (isDiscrete_iff_discreteTopology.mpr ?_)
  rw [discreteTopology_subtype_iff]
  intro b _
  have h := S.eventually_mem_regularPart hM b
  exact Filter.inf_principal_eq_bot.mpr (Filter.mem_of_superset h fun b' hb' hK' => hK'.2 hb')

/-- Without boundary every point of the space of fibres has a chart to the plane. -/
theorem SeifertFibration.exists_plane_chart (hM : TopManifold.boundary 3 M = ∅)
    (b : Quotient S.fibres) :
    ∃ e : OpenPartialHomeomorph (Quotient S.fibres) ℂ, b ∈ e.source := by
  obtain ⟨_, _, _, c, _, hc, _, _, _, hc0⟩ := S.exists_tube_chart hM b Filter.univ_mem
  exact ⟨(hc.toOpenPartialHomeomorph c).symm, by simp [← hc0]⟩

/-- Without boundary the space of fibres is charted over the plane. -/
theorem SeifertFibration.nonempty_chartedSpace_fibreSpace (hM : TopManifold.boundary 3 M = ∅) :
    Nonempty (ChartedSpace ℂ (Quotient S.fibres)) := by
  choose e he using S.exists_plane_chart hM
  exact ⟨{ atlas := range e
           chartAt := e
           mem_chart_source := he
           chart_mem_atlas := fun b => mem_range_self b }⟩

/-- Without boundary the space of fibres is locally compact. -/
theorem SeifertFibration.locallyCompactSpace_fibreSpace (hM : TopManifold.boundary 3 M = ∅) :
    LocallyCompactSpace (Quotient S.fibres) :=
  let ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace hM
  ChartedSpace.locallyCompactSpace ℂ (Quotient S.fibres)

/-- Without boundary the preimage of a compact set of fibres is compact. -/
theorem SeifertFibration.isCompact_preimage_fibreMk (hM : TopManifold.boundary 3 M = ∅)
    {K : Set (Quotient S.fibres)} (hK : IsCompact K) : IsCompact (S.fibreMk ⁻¹' K) := by
  choose p q φ c hφ hc hcφ hcr _ hc0 using
    fun b => S.exists_tube_chart hM b (Filter.univ_mem (f := 𝓝 b))
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun b => c b '' Metric.closedBall 0 1) fun b _ => by
    have h := (hc b).isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)
    rwa [hc0] at h
  refine (t.isCompact_biUnion fun b _ => (((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_univ (X := Circle))).image (hφ b).isOpenEmbedding.continuous)).of_isClosed_subset
    ((@IsCompact.isClosed _ _ S.t2Space_fibreSpace _ hK).preimage S.continuous_fibreMk) ?_
  intro x hx
  obtain ⟨b, hb, v, hv, hvx⟩ := mem_iUnion₂.mp (ht hx)
  obtain ⟨a, rfl⟩ : x ∈ range (φ b) := hcr b ▸ ⟨v, hvx⟩
  have ha : tubeProj (p b) (q b) a = v := (hc b).injective ((hcφ b a).trans hvx.symm)
  rw [← ha, mem_closedBall_zero_iff, norm_tubeProj,
    pow_le_one_iff_of_nonneg (norm_nonneg _) (hφ b).ne_zero] at hv
  exact mem_iUnion₂.mpr ⟨b, hb, mem_image_of_mem _ ⟨mem_closedBall_zero_iff.mpr hv, mem_univ _⟩⟩

end Manifold3
