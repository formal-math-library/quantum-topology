import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Necklace
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PlaneSupported
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Diffeomorphisms that fix the graph of a necklace

A diffeomorphism which is the identity near the graph of a necklace carries each of the four open
quarters to itself. As these are planes, Smale's theorem on each of them shows that such a
diffeomorphism is isotopic to the identity.

## Main results

* `Canon.Necklace.isIsotopicToIdIn_of_eq_id_near_graph`: it is isotopic to the identity.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon

/-- A diffeomorphism which maps an open set onto itself and moves only points of a closed subset
of it there, continued by the identity outside, is a diffeomorphism. -/
theorem exists_diffeomorph_piecewise_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (h : M ≃ₘ⟮I, I⟯ M) {U K : Set M} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (hh : ∀ x ∈ U, x ∉ K → h x = x) (hinv : ∀ x, h x ∈ U ↔ x ∈ U) :
    ∃ k : M ≃ₘ⟮I, I⟯ M, (∀ x ∈ U, k x = h x) ∧ ∀ x ∉ K, k x = x := by
  classical
  have key : ∀ f : M ≃ₘ⟮I, I⟯ M, (∀ x ∈ U, x ∉ K → f x = x) →
      ContMDiff I I ∞ (U.piecewise f id) := fun f hf x => by
    by_cases hx : x ∈ U
    · exact f.contMDiff.contMDiffAt.congr_of_eventuallyEq
        ((hU.eventually_mem hx).mono fun y hy => piecewise_eq_of_mem _ _ _ hy)
    · refine contMDiffAt_id.congr_of_eventuallyEq
        ((hK.isOpen_compl.eventually_mem fun h' => hx (hKU h')).mono fun y hy => ?_)
      by_cases hyU : y ∈ U
      · simp [hyU, hf y hyU hy]
      · simp [hyU]
  have hs : ∀ x, h.symm x ∈ U ↔ x ∈ U := fun x => by
    conv_rhs => rw [← h.apply_symm_apply x]
    exact (hinv _).symm
  refine ⟨{ toFun := U.piecewise h id
            invFun := U.piecewise h.symm id
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            contMDiff_toFun := key h hh
            contMDiff_invFun := key h.symm fun x hx hxK => by
              conv_lhs => rw [← hh x hx hxK]
              exact h.symm_apply_apply x },
    fun x hx => piecewise_eq_of_mem _ _ _ hx, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · simp [hx, (hinv x).2 hx]
    · simp [hx]
  · by_cases hx : x ∈ U
    · simp [hx, (hs x).2 hx]
    · simp [hx]
  · show U.piecewise h id x = x
    by_cases hxU : x ∈ U
    · simp [hxU, hh x hxU hx]
    · simp [hxU]

namespace Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  (N : Necklace F n)

/-- An open quarter is open. -/
theorem isOpen_quarter (q : Bool × Bool) : IsOpen (N.quarter q) :=
  (isOpen_lt continuous_const (continuous_const.mul (N.height false).continuous)).inter
    (isOpen_lt continuous_const (continuous_const.mul (N.height true).continuous))

/-- An open quarter lies in the closed one. -/
theorem quarter_subset_closedQuarter (q : Bool × Bool) : N.quarter q ⊆ N.closedQuarter q :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-- A closed quarter is closed. -/
theorem isClosed_closedQuarter (q : Bool × Bool) : IsClosed (N.closedQuarter q) :=
  (isClosed_le continuous_const (continuous_const.mul (N.height false).continuous)).inter
    (isClosed_le continuous_const (continuous_const.mul (N.height true).continuous))

/-- A closed quarter is compact. -/
theorem isCompact_closedQuarter (q : Bool × Bool) : IsCompact (N.closedQuarter q) := by
  rw [show N.closedQuarter q = N.model q '' Metric.closedBall 0 1 from
    (N.isDiscModel q).image_closedBall.symm]
  exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (N.isDiscModel q).continuousOn

/-- A point of a closed quarter off the graph is in the open quarter. -/
theorem mem_quarter_of_notMem_graph {q : Bool × Bool} {x : F} (hx : x ∈ N.closedQuarter q)
    (h : x ∉ N.graph) : x ∈ N.quarter q := by
  have h0 : ∀ b, N.height b x ≠ 0 := fun b e => h (N.mem_graph_iff.2 ⟨b, e⟩)
  exact ⟨hx.1.lt_of_ne' (mul_ne_zero (by cases q.1 <;> simp) (h0 false)),
    hx.2.lt_of_ne' (mul_ne_zero (by cases q.2 <;> simp) (h0 true))⟩

/-- An open quarter is off the graph. -/
theorem notMem_graph_of_mem_quarter {q : Bool × Bool} {x : F} (hx : x ∈ N.quarter q) :
    x ∉ N.graph := fun h => by
  obtain ⟨b, hb⟩ := N.mem_graph_iff.1 h
  cases b <;> simp [quarter, hb] at hx

/-- A point off the graph lies in an open quarter. -/
theorem exists_mem_quarter {x : F} (h : x ∉ N.graph) : ∃ q, x ∈ N.quarter q := by
  have hs : ∀ r : ℝ, r ≠ 0 → ∃ a : Bool, 0 < (bif a then 1 else -1) * r := fun r hr => by
    rcases hr.lt_or_gt with h' | h'
    · exact ⟨false, by simp [h']⟩
    · exact ⟨true, by simp [h']⟩
  have h0 : ∀ b, N.height b x ≠ 0 := fun b e => h (N.mem_graph_iff.2 ⟨b, e⟩)
  obtain ⟨a, ha⟩ := hs _ (h0 false)
  obtain ⟨b, hb⟩ := hs _ (h0 true)
  exact ⟨(a, b), ha, hb⟩

/-- Different open quarters are disjoint. -/
theorem eq_of_mem_quarter {x : F} {q q' : Bool × Bool} (h : x ∈ N.quarter q)
    (h' : x ∈ N.quarter q') : q = q' := by
  have key : ∀ {a a' : Bool} {r : ℝ}, 0 < (bif a then 1 else -1) * r →
      0 < (bif a' then 1 else -1) * r → a = a' := fun {a a' r} h₁ h₂ => by
    cases a <;> cases a' <;> simp only [cond_true, cond_false] at h₁ h₂ <;>
      first | rfl | linarith
  exact Prod.ext (key h.1 h'.1) (key h.2 h'.2)

/-- An open quarter is an embedded plane. -/
theorem exists_plane_quarter (q : Bool × Bool) :
    ∃ e : EuclideanSpace ℝ (Fin 2) → F, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧ Injective e ∧
      range e = N.quarter q := by
  have hM := N.isDiscModel q
  let J : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let B : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  let b : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { B.toPartialEquiv with
      open_source := B.open_source
      open_target := B.open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
      contMDiffOn_invFun :=
        OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }
  have hBmem : ∀ z, B z ∈ Metric.ball (0 : ℂ) 1 := fun z => B.map_source (mem_univ z)
  have hBinj : Injective B := injOn_univ.1 B.injOn
  refine ⟨fun x => N.model q (B (J x)), fun x => ?_, fun x y hxy => J.injective (hBinj
    (hM.injOn (Metric.ball_subset_closedBall (hBmem _)) (Metric.ball_subset_closedBall (hBmem _))
      hxy)), ?_⟩
  · refine (J.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 2) (P := F)
      (g := fun z => N.model q (B z)) ?_
    exact (show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B (J x) from
      ⟨b, mem_univ _, fun _ _ => rfl⟩).comp (K := 𝓡 2) (P := F)
      (isLocalDiffeomorphAt_of_injOn Metric.isOpen_ball hM.contMDiffOn
        (hM.injOn.mono Metric.ball_subset_closedBall) hM.bijective_mfderiv (hBmem _))
  · have hr : range (fun x => B (J x)) = Metric.ball (0 : ℂ) 1 := by
      refine Subset.antisymm (range_subset_iff.2 fun x => hBmem _) fun z hz => ?_
      exact ⟨J.symm (B.symm z), by simp only [ContinuousLinearEquiv.apply_symm_apply]
                                   exact B.right_inv hz⟩
    rw [range_comp' (N.model q), hr]
    exact hM.image_ball

/-- An open quarter is preconnected. -/
theorem isPreconnected_quarter (q : Bool × Bool) : IsPreconnected (N.quarter q) := by
  obtain ⟨e, he, -, hrange⟩ := N.exists_plane_quarter q
  exact hrange ▸ isPreconnected_range he.contMDiff.continuous

/-- A closed set which contains an open quarter meets the graph. -/
theorem exists_mem_graph_of_quarter_subset (q : Bool × Bool) {S : Set F} (hS : IsClosed S)
    (hqS : N.quarter q ⊆ S) : ∃ p ∈ S, p ∈ N.graph := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, hinj, hrange⟩ := N.exists_plane_quarter q
  have hq : IsClosed (N.quarter q) := isClosed_of_closure_subset fun p hp =>
    N.mem_quarter_of_notMem_graph
      (closure_minimal (N.quarter_subset_closedQuarter q) (N.isClosed_closedQuarter q) hp)
      (hcon p (closure_minimal hqS hS hp))
  have hemb : Topology.IsEmbedding e := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    he.contMDiff.continuous hinj he.isOpenMap).isEmbedding
  have : IsCompact (univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hemb.isCompact_iff, image_univ, hrange]
    exact (N.isCompact_closedQuarter q).of_isClosed_subset hq (N.quarter_subset_closedQuarter q)
  exact noncompact_univ _ this

/-- A diffeomorphism which is the identity near the graph maps each open quarter into itself. -/
theorem mapsTo_quarter (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hφ : ∀ p ∈ N.graph, ∀ᶠ x in 𝓝 p, φ x = x) (q : Bool × Bool) :
    MapsTo φ (N.quarter q) (N.quarter q) := by
  have hoff : ∀ x, x ∉ N.graph → φ x ∉ N.graph := fun x hx e =>
    hx (φ.injective (hφ _ e).self_of_nhds ▸ e)
  -- some point of the quarter near the graph is fixed
  obtain ⟨y, hyq, hy⟩ : ∃ y ∈ N.quarter q, φ y = y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, hp0⟩ := N.exists_mem_graph_of_quarter_subset q
      (S := (interior {x | φ x = x})ᶜ) isOpen_interior.isClosed_compl
      fun x hx h' => hcon x hx (interior_subset (s := {x | φ x = x}) h')
    exact hp (mem_interior_iff_mem_nhds.2 (hφ p hp0))
  refine fun x hx => ((N.isPreconnected_quarter q).image _ φ.continuous.continuousOn)
    |>.subset_left_of_subset_union (N.isOpen_quarter q)
      (isOpen_biUnion fun r (_ : r ≠ q) => N.isOpen_quarter r)
      (disjoint_left.2 fun z hz hz' => by
        obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 hz'
        exact hr (N.eq_of_mem_quarter hzr hz))
      (image_subset_iff.2 fun z hz => by
        obtain ⟨r, hr⟩ := N.exists_mem_quarter (hoff z (N.notMem_graph_of_mem_quarter hz))
        by_cases hrq : r = q
        · exact .inl (hrq ▸ hr)
        · exact .inr (mem_iUnion₂.2 ⟨r, hrq, hr⟩))
      ⟨y, ⟨y, hyq, hy⟩, hyq⟩ ⟨x, hx, rfl⟩

/-- A diffeomorphism which is the identity near the graph is isotopic to the identity. -/
theorem isIsotopicToIdIn_of_eq_id_near_graph [T2Space F] (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hφ : ∀ p ∈ N.graph, ∀ᶠ x in 𝓝 p, φ x = x) : IsIsotopicToIdIn (𝓡 2) univ φ := by
  classical
  suffices ∀ s : Finset (Bool × Bool), ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F,
      (∀ p ∈ N.graph, ∀ᶠ x in 𝓝 p, φ x = x) →
      (∀ q ∉ s, ∀ x ∈ N.quarter q, φ x = x) → IsIsotopicToIdIn (𝓡 2) univ φ from
    this Finset.univ φ hφ fun q hq => absurd (Finset.mem_univ q) hq
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro φ hφ hq
    have : ⇑φ = id := funext fun x => by
      by_cases hx : x ∈ N.graph
      · exact (hφ x hx).self_of_nhds
      · obtain ⟨q, hxq⟩ := N.exists_mem_quarter hx
        exact hq q (Finset.notMem_empty q) x hxq
    exact this ▸ .id
  | @insert q s hqs ih =>
    intro φ hφ hout
    set S := interior {x | φ x = x}
    have hwall : ∀ p ∈ N.graph, p ∈ S := fun p hp => mem_interior_iff_mem_nhds.2 (hφ p hp)
    -- what is moved in the quarter is compact
    set K := N.closedQuarter q ∩ Sᶜ
    have hK : IsClosed K := (N.isClosed_closedQuarter q).inter isOpen_interior.isClosed_compl
    have hKU : K ⊆ N.quarter q := fun x hx =>
      N.mem_quarter_of_notMem_graph hx.1 fun h => hx.2 (hwall x h)
    have hfix : ∀ x ∈ N.quarter q, x ∉ K → φ x = x := fun x hx hxK => by
      by_contra hne
      exact hxK ⟨N.quarter_subset_closedQuarter q hx,
        fun h => hne (interior_subset (s := {x | φ x = x}) h)⟩
    have hinv : ∀ x, φ x ∈ N.quarter q ↔ x ∈ N.quarter q := fun x => by
      refine ⟨fun h => ?_, fun h => N.mapsTo_quarter φ hφ q h⟩
      by_cases hx : x ∈ N.graph
      · rwa [(hφ x hx).self_of_nhds] at h
      · obtain ⟨r, hr⟩ := N.exists_mem_quarter hx
        exact N.eq_of_mem_quarter (N.mapsTo_quarter φ hφ r hr) h ▸ hr
    obtain ⟨k, hkU, hkK⟩ :=
      exists_diffeomorph_piecewise_id φ (N.isOpen_quarter q) hK hKU hfix hinv
    -- the part in the quarter is isotopic to the identity
    obtain ⟨e, he, hinj, hrange⟩ := N.exists_plane_quarter q
    have hemb : Topology.IsEmbedding e :=
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he.contMDiff.continuous hinj
        he.isOpenMap).isEmbedding
    have hC : IsCompact (e ⁻¹' K) := by
      rw [hemb.isCompact_iff, image_preimage_eq_of_subset (hrange ▸ hKU)]
      exact (N.isCompact_closedQuarter q).inter_right isOpen_interior.isClosed_compl
    have hk : IsIsotopicToIdIn (𝓡 2) univ k :=
      (isIsotopicToIdIn_of_supported_plane he hinj hC k fun x hx =>
        hkK x fun h => hx (by rw [image_preimage_eq_of_subset (hrange ▸ hKU)]; exact h)).mono
        (subset_univ _)
    have hksymm : ∀ x ∉ K, k.symm x = x := fun x hx =>
      (congrArg k.symm (hkK x hx).symm).trans (k.symm_apply_apply x)
    -- the rest moves nothing in the quarter
    have hrest := ih (φ.trans k.symm) (fun p hp => by
        have h1 : ∀ᶠ x in 𝓝 p, x ∉ K := hK.isOpen_compl.eventually_mem fun h => h.2 (hwall p hp)
        filter_upwards [hφ p hp, h1] with x hx hxK
        show k.symm (φ x) = x
        rw [hx, hksymm x hxK]) (fun r hr x hx => by
        show k.symm (φ x) = x
        by_cases hrq : r = q
        · subst hrq
          rw [← hkU x hx, k.symm_apply_apply]
        · rw [hout r (by simp [hrq, hr]) x hx,
            hksymm x fun h => hrq (N.eq_of_mem_quarter hx (hKU h))])
    have : ⇑φ = k ∘ φ.trans k.symm := funext fun x => (k.apply_symm_apply (φ x)).symm
    exact this ▸ hk.comp hrest

end Necklace

end Canon

end
