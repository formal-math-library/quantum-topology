/-
Separation properties of the two-sphere, through stereographic projection.
-/
import Canon.Lemmas.Jordan.ArcIsotopy
import Canon.Lemmas.Jordan.PairSeparation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Separation of the two-sphere by arcs and continua

The facts of plane topology in `Canon.Lemmas.Jordan` are carried to the two-sphere by
stereographic projection from a point off the sets in question.

## Main statements

* `SphereArcs.mem_connectedComponentIn_compl_union`: Janiszewski's theorem on the sphere.
* `SphereArcs.isPreconnected_compl_arc`: an arc does not separate the sphere.
* `SphereArcs.not_isPreconnected_compl_union_pair`: two continua meeting in two points separate it.
* `SphereArcs.exists_straighten`: an arc is a straight segment in suitable coordinates.
-/

noncomputable section

open Set Metric Topology

namespace SphereArcs

/-- The unit sphere of space. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The sphere is locally connected. -/
theorem locallyConnectedSpace_S2 : LocallyConnectedSpace S2 :=
  haveI := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2
  inferInstance

/-- The sphere is connected. -/
theorem preconnectedSpace_S2 : PreconnectedSpace S2 :=
  Subtype.preconnectedSpace (isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
    (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).isConnected.isPreconnected

attribute [local instance] locallyConnectedSpace_S2 preconnectedSpace_S2

/-- The stereographic projection from `v` onto the complex plane. -/
def planeChart (v : S2) : OpenPartialHomeomorph S2 ℂ :=
  (stereographic' 2 v).transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

/-- The chart from `v` misses only `v`. -/
theorem planeChart_source (v : S2) : (planeChart v).source = {v}ᶜ := by
  simp [planeChart]

/-- The chart from `v` is onto the plane. -/
theorem planeChart_target (v : S2) : (planeChart v).target = univ := by
  simp [planeChart]

/-- Every point other than `v` is in the source of the chart from `v`. -/
theorem mem_source_of_ne {v x : S2} (h : x ≠ v) : x ∈ (planeChart v).source := by
  rw [planeChart_source]; exact h

/-- A set that misses `v` lies in the source of the chart from `v`. -/
theorem subset_source {v : S2} {A : Set S2} (hv : v ∉ A) : A ⊆ (planeChart v).source := fun x hx =>
  mem_source_of_ne fun h : x = v => hv (h ▸ hx)

/-- The inverse chart is continuous on the whole plane. -/
theorem continuous_planeChart_symm (v : S2) : Continuous (planeChart v).symm := by
  simpa [planeChart_target] using (planeChart v).continuousOn_symm

/-- A closed set that misses `v` has compact image under the chart from `v`. -/
theorem isCompact_image_planeChart {v : S2} {A : Set S2} (hA : IsClosed A) (hv : v ∉ A) :
    IsCompact (planeChart v '' A) :=
  hA.isCompact.image_of_continuousOn ((planeChart v).continuousOn.mono (subset_source hv))

/-- The complement of the image of a set under a chart from a point off it. -/
theorem compl_image_planeChart {v : S2} {A : Set S2} (hv : v ∉ A) :
    (planeChart v '' A)ᶜ = planeChart v '' (Aᶜ \ {v}) := by
  set φ := planeChart v with hφ
  have hAv : Aᶜ \ {v} ⊆ φ.source := fun x hx => mem_source_of_ne hx.2
  ext z
  obtain ⟨x, hx, rfl⟩ : z ∈ φ '' φ.source := by
    rw [φ.image_source_eq_target, hφ, planeChart_target]; trivial
  rw [mem_compl_iff, φ.injOn.mem_image_iff (subset_source hv) hx, φ.injOn.mem_image_iff hAv hx]
  have hxv : x ≠ v := by rw [hφ, planeChart_source] at hx; exact hx
  simp [hxv]

/-- The inverse chart carries a set back. -/
theorem symm_image_planeChart {v : S2} {A : Set S2} (hv : v ∉ A) :
    (planeChart v).symm '' (planeChart v '' A) = A :=
  (planeChart v).symm_image_image_of_subset_source (subset_source hv)

/-- An open set with a point has a point different from two given ones. -/
theorem exists_mem_ne {U : Set S2} (hU : IsOpen U) {a : S2} (ha : a ∈ U) (b c : S2) :
    ∃ v ∈ U, v ≠ b ∧ v ≠ c := by
  by_contra! hne
  set e := planeChart (-a)
  have has : a ∈ e.source := mem_source_of_ne (ne_neg_of_mem_unit_sphere ℝ a)
  have hfin : (e '' (U ∩ e.source)).Finite :=
    Set.Finite.subset (Set.toFinite {e b, e c}) <| by
      rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
      by_cases hxb : x = b
      · exact Or.inl (by rw [hxb])
      · exact Or.inr (by rw [hne x hx hxb]; rfl)
  exact infinite_of_mem_nhds (e a)
    ((e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right).mem_nhds
      (mem_image_of_mem e ⟨ha, has⟩)) hfin

/-- A component of an open set is closed in it. -/
theorem closure_connectedComponentIn_inter_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) (x : X) :
    closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := fun y ⟨hy, hyU⟩ => by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy _ hU.connectedComponentIn
    (mem_connectedComponentIn hyU)
  rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hyU

/-- A punctured disc of the plane is connected. -/
theorem isPreconnected_ball_diff_singleton (c : ℂ) (r : ℝ) : IsPreconnected (ball c r \ {c}) := by
  have h : ball c r \ {c} =
      (fun p : ℝ × ℂ => c + p.1 • p.2) '' (Ioo 0 r ×ˢ sphere (0 : ℂ) 1) := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
      refine ⟨(‖x - c‖, ‖x - c‖⁻¹ • (x - c)), ⟨⟨hpos, mem_ball_iff_norm.1 hx⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · simp only [smul_inv_smul₀ hpos.ne', add_sub_cancel]
    · rintro ⟨⟨t, u⟩, ⟨⟨ht, htr⟩, hu⟩, rfl⟩
      have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      refine ⟨by simpa [dist_eq_norm, norm_smul, hn, abs_of_pos ht] using htr, fun h => ?_⟩
      have : t • u = 0 := add_eq_left.1 h
      simp [ht.ne', norm_ne_zero_iff.1 (hn ▸ one_ne_zero : ‖u‖ ≠ 0)] at this
  rw [h]
  exact (isPreconnected_Ioo.prod
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)).image _
    (by fun_prop)

/-- A connected open set of the sphere stays connected without one of its points. -/
theorem isPreconnected_diff_singleton {U : Set S2} (hU : IsOpen U) (hUc : IsPreconnected U)
    (v : S2) : IsPreconnected (U \ {v}) := by
  by_cases hv : v ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hv]
  set e := planeChart (-v)
  have hvs : v ∈ e.source := mem_source_of_ne (ne_neg_of_mem_unit_sphere ℝ v)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 <|
    (continuous_planeChart_symm (-v)).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (e.symm (e v)) by rw [e.left_inv hvs]; exact hU.mem_nhds hv)
  set G := e.symm '' (ball (e v) r \ {e v})
  have hG : IsPreconnected G :=
    (isPreconnected_ball_diff_singleton (e v) r).image _ (continuous_planeChart_symm _).continuousOn
  have hd : IsOpen (U \ {v}) := hU.sdiff isClosed_singleton
  have hGs : G ⊆ U \ {v} := by
    rintro _ ⟨x, ⟨hx, hxv⟩, rfl⟩
    refine ⟨hrs hx, fun h => hxv ?_⟩
    rw [mem_singleton_iff] at h ⊢
    rw [← e.right_inv (by simp [e, planeChart_target] : x ∈ e.target), h]
  have key : ∀ x ∈ U \ {v}, (connectedComponentIn (U \ {v}) x ∩ G).Nonempty := fun x hx => by
    by_contra hne
    have hsub : U ⊆ connectedComponentIn (U \ {v}) x := by
      refine hUc.subset_of_closure_inter_subset hd.connectedComponentIn
        ⟨x, hx.1, mem_connectedComponentIn hx⟩ fun y ⟨hy, hyU⟩ => ?_
      by_cases hyv : y = v
      · subst hyv
        obtain ⟨z, ⟨hzs, hzb⟩, hz⟩ := mem_closure_iff_nhds.1 hy _
          ((e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).mem_nhds
            ⟨hvs, mem_ball_self hr⟩)
        exact absurd ⟨z, hz, e z, ⟨hzb, fun h => (connectedComponentIn_subset _ _ hz).2
          (e.injOn hzs hvs h)⟩, e.left_inv hzs⟩ hne
      · exact closure_connectedComponentIn_inter_subset hd x ⟨hy, hyU, hyv⟩
    exact (connectedComponentIn_subset _ _ (hsub hv)).2 rfl
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨a, ha, haG⟩ := key x hx
  obtain ⟨b, hb, hbG⟩ := key y hy
  refine ⟨connectedComponentIn (U \ {v}) x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq ha, connectedComponentIn_eq
    (hG.subset_connectedComponentIn haG hGs hbG), ← connectedComponentIn_eq hb]
  exact mem_connectedComponentIn hy

/-- The complement of a closed set without a further point `v`, read in the plane from `v`,
keeps the components. -/
theorem mem_connectedComponentIn_image {C : Set S2} (hC : IsClosed C) {v a b : S2} (hv : v ∉ C)
    (hva : v ≠ a) (hvb : v ≠ b) :
    planeChart v a ∈ connectedComponentIn (planeChart v '' C)ᶜ (planeChart v b) ↔
      a ∈ connectedComponentIn Cᶜ b := by
  set φ := planeChart v
  rw [compl_image_planeChart hv]
  constructor
  · intro h
    obtain ⟨x, hx, hxe⟩ := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
    have hb : b ∈ Cᶜ \ {v} := φ.injOn (mem_source_of_ne hx.2) (mem_source_of_ne hvb.symm) hxe ▸ hx
    refine (isPreconnected_connectedComponentIn.image _
      (continuous_planeChart_symm v).continuousOn).subset_connectedComponentIn
        ⟨φ b, mem_connectedComponentIn (mem_image_of_mem φ hb),
          φ.left_inv (mem_source_of_ne hvb.symm)⟩ ?_
        ⟨φ a, h, φ.left_inv (mem_source_of_ne hva.symm)⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := connectedComponentIn_subset _ _ hz
    rw [φ.left_inv (mem_source_of_ne hx.2)]
    exact hx.1
  · intro h
    have hbC : b ∈ Cᶜ := connectedComponentIn_nonempty_iff.1 ⟨a, h⟩
    have hpre := isPreconnected_diff_singleton hC.isOpen_compl.connectedComponentIn
      (isPreconnected_connectedComponentIn (F := Cᶜ) (x := b)) v
    exact (hpre.image φ (φ.continuousOn.mono fun x hx => mem_source_of_ne hx.2)
      ).subset_connectedComponentIn (mem_image_of_mem φ ⟨mem_connectedComponentIn hbC, hvb.symm⟩)
      (image_mono (sdiff_le_sdiff_right (connectedComponentIn_subset _ _)))
      (mem_image_of_mem φ ⟨h, hva.symm⟩)

/-- **Janiszewski's theorem on the sphere**: closed sets with connected intersection, neither of
which separates two points, do not separate them together. -/
theorem mem_connectedComponentIn_compl_union {A B : Set S2} (hA : IsClosed A) (hB : IsClosed B)
    (hI : IsPreconnected (A ∩ B)) {a b : S2} (ha : a ∈ connectedComponentIn Aᶜ b)
    (ha' : a ∈ connectedComponentIn Bᶜ b) : a ∈ connectedComponentIn (A ∪ B)ᶜ b := by
  have hb : b ∈ (A ∪ B)ᶜ := by
    rw [compl_union]
    exact ⟨connectedComponentIn_nonempty_iff.1 ⟨a, ha⟩,
      connectedComponentIn_nonempty_iff.1 ⟨a, ha'⟩⟩
  obtain ⟨v, hv, hva, hvb⟩ := exists_mem_ne (hA.union hB).isOpen_compl hb a b
  have hvA : v ∉ A := fun h => hv (Or.inl h)
  have hvB : v ∉ B := fun h => hv (Or.inr h)
  rw [← mem_connectedComponentIn_image (hA.union hB) hv hva hvb, image_union]
  refine Jordan.mem_connectedComponentIn_union (isCompact_image_planeChart hA hvA)
    (isCompact_image_planeChart hB hvB) ?_
    ((mem_connectedComponentIn_image hA hvA hva hvb).2 ha)
    ((mem_connectedComponentIn_image hB hvB hva hvb).2 ha')
  rw [← (planeChart v).injOn.image_inter (subset_source hvA) (subset_source hvB)]
  exact hI.image _ ((planeChart v).continuousOn.mono (inter_subset_left.trans (subset_source hvA)))

variable {c : ℝ → S2}

/-- An arc does not fill the sphere. -/
theorem exists_notMem_arc (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) :
    ∃ v, v ∉ c '' Icc 0 1 := by
  by_contra! hall
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpre := (isPreconnected_diff_singleton isOpen_univ isPreconnected_univ (c (1 / 2))).image _
    ((Jordan.continuousOn_invFunOn isCompact_Icc hc hi).mono fun x _ => hall x)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 / 2 →
      t ∈ Function.invFunOn c (Icc 0 1) '' (univ \ {c (1 / 2)}) := fun t ht hne =>
    ⟨c t, ⟨trivial, fun h => hne (hi ht hm h)⟩, hi.leftInvOn_invFunOn ht⟩
  obtain ⟨x, ⟨-, hx⟩, hx'⟩ := hpre.Icc_subset (hmem 0 ⟨le_rfl, zero_le_one⟩ (by norm_num))
    (hmem 1 ⟨zero_le_one, le_rfl⟩ (by norm_num)) hm
  exact hx (by rw [mem_singleton_iff, ← hx', Function.invFunOn_eq (hall x)])

/-- The image of an arc of the sphere in the plane is an arc. -/
theorem isArc_image_planeChart (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) {v : S2}
    (hv : v ∉ c '' Icc 0 1) :
    Jordan.IsArc (planeChart v '' (c '' Icc 0 1)) (planeChart v (c 0)) (planeChart v (c 1)) := by
  have hs := subset_source hv
  rw [image_image]
  exact Jordan.IsArc.of_Icc zero_lt_one
    (((planeChart v).continuousOn.mono hs).comp hc (mapsTo_image c _))
    (((planeChart v).injOn.mono hs).comp hi (mapsTo_image c _))

/-- An arc does not separate the sphere. -/
theorem isPreconnected_compl_arc (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) :
    IsPreconnected (c '' Icc 0 1)ᶜ := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hL : IsClosed (c '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hc).isClosed
  obtain ⟨v, hv, hva, hvb⟩ := exists_mem_ne hL.isOpen_compl hb a b
  refine ⟨connectedComponentIn (c '' Icc 0 1)ᶜ b, connectedComponentIn_subset _ _, ?_,
    mem_connectedComponentIn hb, isPreconnected_connectedComponentIn⟩
  rw [← mem_connectedComponentIn_image hL hv hva hvb]
  refine (isArc_image_planeChart hc hi hv).isPreconnected_compl.subset_connectedComponentIn
    ?_ subset_rfl ?_ <;> rw [compl_image_planeChart hv]
  exacts [mem_image_of_mem _ ⟨hb, hvb.symm⟩, mem_image_of_mem _ ⟨ha, hva.symm⟩]

/-- **Separation by two continua** on the sphere: closed connected sets which meet in exactly two
points and do not cover the sphere separate it. -/
theorem not_isPreconnected_compl_union_pair {A B : Set S2} (hA : IsClosed A) (hB : IsClosed B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) {p q : S2} (hpq : p ≠ q)
    (hI : A ∩ B = {p, q}) {v : S2} (hv : v ∉ A ∪ B) : ¬ IsPreconnected (A ∪ B)ᶜ := fun hc => by
  set φ := planeChart v
  have hvA : v ∉ A := fun h => hv (Or.inl h)
  have hvB : v ∉ B := fun h => hv (Or.inr h)
  have hp : p ∈ A ∩ B := hI ▸ mem_insert p {q}
  have hq : q ∈ A ∩ B := hI ▸ mem_insert_of_mem p rfl
  refine Jordan.not_isPreconnected_compl_union_pair (isCompact_image_planeChart hA hvA)
    (isCompact_image_planeChart hB hvB)
    (hAc.image _ (φ.continuousOn.mono (subset_source hvA)))
    (hBc.image _ (φ.continuousOn.mono (subset_source hvB)))
    (fun h => hpq (φ.injOn (subset_source hvA hp.1) (subset_source hvA hq.1) h)) ?_ ?_
  · rw [← φ.injOn.image_inter (subset_source hvA) (subset_source hvB), hI, image_pair]
  · rw [← image_union, compl_image_planeChart hv]
    exact (isPreconnected_diff_singleton (hA.union hB).isOpen_compl hc v).image _
      (φ.continuousOn.mono fun y hy => mem_source_of_ne hy.2)

/-- **Straightening.** An arc of the sphere is the image of a segment of the real line under an
injective continuous open map of the plane. -/
theorem exists_straighten (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) :
    ∃ (g : ℂ → S2) (s₀ s₁ : ℝ), s₀ < s₁ ∧ Continuous g ∧ Function.Injective g ∧ IsOpenMap g ∧
      g s₀ = c 0 ∧ g s₁ = c 1 ∧ g '' ((fun u : ℝ => (u : ℂ)) '' Icc s₀ s₁) = c '' Icc 0 1 := by
  obtain ⟨v, hv⟩ := exists_notMem_arc hc hi
  set φ := planeChart v with hφ
  have hL := isArc_image_planeChart hc hi hv
  set α := φ '' (c '' Icc 0 1)
  obtain ⟨R, hR, hsub⟩ : ∃ R : ℝ, 0 < R ∧ α ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hL.isCompact.isBounded.subset_ball (0 : ℂ)
    exact ⟨max R 1, lt_max_of_lt_right one_pos, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  set k : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (R : ℂ) (by exact_mod_cast hR.ne')
  have hk : Jordan.IsArc (k.symm '' α) (k.symm (φ (c 0))) (k.symm (φ (c 1))) := by
    obtain ⟨γ, hγ, hγi, hγα, h0, h1⟩ := hL
    exact ⟨k.symm ∘ γ, k.symm.continuous.comp_continuousOn hγ, k.symm.injective.comp_injOn hγi,
      by rw [image_comp, hγα], by rw [Function.comp_apply, h0], by rw [Function.comp_apply, h1]⟩
  obtain ⟨f, s₀, s₁, -, hss, -, -, hf0, hf1, hfα⟩ := hk.exists_homeomorph_eq_segment (by
    rintro _ ⟨z, hz, rfl⟩
    have := mem_ball_zero_iff.1 (hsub hz)
    simp only [k, Homeomorph.mulLeft₀_symm_apply, mem_ball_zero_iff, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    rw [inv_mul_lt_iff₀ hR, mul_one]
    exact this)
  set h : ℂ ≃ₜ ℂ := f.symm.trans k with hh
  have hc0 : c 0 ∈ φ.source := subset_source hv (mem_image_of_mem c (by simp))
  have hc1 : c 1 ∈ φ.source := subset_source hv (mem_image_of_mem c (by simp))
  refine ⟨fun z => φ.symm (h z), s₀, s₁, hss, (continuous_planeChart_symm v).comp h.continuous,
    fun a b e => h.injective (φ.symm.injOn (by simp [hφ, planeChart_target])
      (by simp [hφ, planeChart_target]) e), fun W hW => ?_, ?_, ?_, ?_⟩
  · rw [show (fun z => φ.symm (h z)) '' W = φ.symm '' (h '' W) from (image_image φ.symm h W).symm]
    exact φ.isOpen_image_symm_of_subset_target (h.isOpenMap W hW)
      (by rw [hφ, planeChart_target]; exact subset_univ _)
  · show φ.symm (k (f.symm s₀)) = c 0
    rw [← hf0, f.symm_apply_apply, k.apply_symm_apply, φ.left_inv hc0]
  · show φ.symm (k (f.symm s₁)) = c 1
    rw [← hf1, f.symm_apply_apply, k.apply_symm_apply, φ.left_inv hc1]
  · rw [show (fun z => φ.symm (h z)) = φ.symm ∘ k ∘ f.symm from rfl, image_comp, image_comp,
      ← hfα, ← image_comp f.symm, f.symm_comp_self, image_id, ← image_comp k, k.self_comp_symm,
      image_id]
    exact symm_image_planeChart hv

end SphereArcs
