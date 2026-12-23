import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Outside
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Integral potentials on the lifted tetrahedra

An integer jump across the triangles of a simply connected covering of a polyhedron which is,
around each vertex off the outside, the difference of a function and vanishes at the outside is
the difference of a function constant at each component over the outside: the local functions,
averaged barycentrically, give a map to the circle, and its real lift absorbs the differences of
choices. When no cut is large such a function is constant off a small set.
-/

open Set Topology Geometry Filter
open scoped Manifold Classical Real

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {p : X → M} {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)

include h

/-- A jump on adjacent lifted tetrahedra which has local potentials at the vertices off the
outside and vanishes at triangles with a vertex over the outside has a potential that is constant
at each component over the outside. -/
theorem exists_potential [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {J : Finset X → Finset X → ℤ}
    (hout : ∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, (q ∩ q').card = 3 →
      ∀ v ∈ q ∩ q', p v ∈ outside K ρ → J q q' = 0)
    (hloc : ∀ v, p v ∉ outside K ρ → ∃ m : Finset X → ℤ, ∀ q ∈ tetrahedra p K ρ,
      ∀ q' ∈ tetrahedra p K ρ, (q ∩ q').card = 3 → v ∈ q → v ∈ q' → m q' - m q = J q q') :
    ∃ n : Finset X → ℤ,
      (∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, (q ∩ q').card = 3 →
        n q' - n q = J q q') ∧
      ∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, ∀ v ∈ q, ∀ v' ∈ q',
        p v ∈ outside K ρ → v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v → n q = n q' := by
  have hex : ∀ v, ∃ m : Finset X → ℤ, (p v ∈ outside K ρ → m = 0) ∧ ∀ q ∈ tetrahedra p K ρ,
      ∀ q' ∈ tetrahedra p K ρ, (q ∩ q').card = 3 → v ∈ q → v ∈ q' → m q' - m q = J q q' := by
    intro v
    by_cases hv : p v ∈ outside K ρ
    · exact ⟨0, fun _ ↦ rfl, fun q hq q' hq' hqq' hvq hvq' ↦ by
        simp [hout q hq q' hq' hqq' v (Finset.mem_inter.2 ⟨hvq, hvq'⟩) hv]⟩
    · obtain ⟨m, hm⟩ := hloc v hv
      exact ⟨m, fun hv' ↦ absurd hv' hv, hm⟩
  choose m hm₀ hm using hex
  let L : Finset X → X → ℝ := fun q z ↦
    ∑ v ∈ q, bary K (coord (p v)) (coord (p z)) * m v q
  let e : ℝ → Circle := fun x ↦ Circle.exp (2 * π * x)
  have he : ∀ {a b : ℝ}, e a = e b ↔ ∃ k : ℤ, a = b + k := fun {a b} ↦ by
    simp only [e, Circle.exp_eq_exp]
    refine exists_congr fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk]; ring⟩
    have := Real.pi_pos
    exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linarith)
  let OnTet : Finset X → X → Prop := fun q z ↦ q ∈ tetrahedra p K ρ ∧
    ∃ s ∈ K.faces, ∃ σ, IsSimplexLift p ρ s σ ∧ (∃ y ∈ openFace s, σ y = z) ∧ s.image σ ⊆ q
  have eval : ∀ {q : Finset X} {s : Finset E} {σ : E → X} {y : E}, q ∈ tetrahedra p K ρ →
      s ∈ K.faces → IsSimplexLift p ρ s σ → y ∈ openFace s → s.image σ ⊆ q →
      L q (σ y) = ∑ u ∈ s, bary K u y * m (σ u) q := by
    intro q s σ y hq hs hσ hy hsq
    have hcoord : ∀ u ∈ s, coord (p (σ u)) = u := fun u hu ↦
      h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ hu)
    have hzero : ∀ v ∈ q, v ∉ s.image σ → bary K (coord (p v)) y * (m v q : ℝ) = 0 := by
      intro v hv hvs
      rw [(bary_spec hs (openFace_subset_convexHull s hy)).2.1 _ fun hu ↦ hvs ?_, zero_mul]
      refine Finset.mem_image.2 ⟨_, hu, ?_⟩
      exact h.injOn_coord hq.1 (hsq (Finset.mem_image_of_mem σ hu)) hv (hcoord _ hu)
    simp only [L, h.coord_lift (h.subset hs) hσ (openFace_subset_convexHull s hy)]
    rw [← Finset.sum_subset hsq hzero, Finset.sum_image fun a ha b hb hab ↦ by
      rw [← hcoord a ha, hab, hcoord b hb]]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [hcoord u hu]
  have compat : ∀ {q q' z}, OnTet q z → OnTet q' z → ∃ k : ℤ, L q z = L q' z + k := by
    rintro q q' z ⟨hq, s, hs, σ, hσ, ⟨y, hy, rfl⟩, hsq⟩
      ⟨hq', s', hs', σ', hσ', ⟨y', hy', hyy'⟩, hsq'⟩
    rw [h.carrier_unique hs' hs hσ' hσ hy' hy hyy'] at hsq'
    obtain ⟨u₀, hu₀⟩ := SimplicialComplex.nonempty_of_mem_faces hs
    refine ⟨m (σ u₀) q - m (σ u₀) q', ?_⟩
    have same : ∀ u ∈ s, m (σ u) q - m (σ u) q' = m (σ u₀) q - m (σ u₀) q' := by
      intro u hu
      have hmem : q' ∈ {r | m (σ u) q - m (σ u) r = m (σ u₀) q - m (σ u₀) r} :=
        h.mem_of_superset_face (a := s.image σ) (fun r hr r' hr' hsr hsr' hrr' hr₀ ↦ by
          have h₁ := hm (σ u) r hr r' hr' hrr' (hsr (Finset.mem_image_of_mem σ hu))
            (hsr' (Finset.mem_image_of_mem σ hu))
          have h₂ := hm (σ u₀) r hr r' hr' hrr' (hsr (Finset.mem_image_of_mem σ hu₀))
            (hsr' (Finset.mem_image_of_mem σ hu₀))
          simp only [mem_ofPred_eq] at hr₀ ⊢
          omega) ⟨s, hs, σ, hσ, rfl⟩ hq hq' hsq hsq' (by simp)
      exact hmem
    rw [eval hq hs hσ hy hsq, eval hq' hs hσ hy hsq',
      ← one_mul (((_ : ℤ) : ℝ)), ← (bary_spec hs (openFace_subset_convexHull s hy)).2.2.1,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← same u hu]
    push_cast
    ring
  let g : X → Circle := fun z ↦
    if hz : ∃ q, OnTet q z then e (L hz.choose z) else 1
  have g_tet : ∀ {q z}, OnTet q z → g z = e (L q z) := fun {q z} hq ↦ by
    have hz : ∃ q, OnTet q z := ⟨q, hq⟩
    simp only [g, dif_pos hz]
    exact he.2 (compat hz.choose_spec hq)
  have g_out : ∀ {z}, p z ∈ outside K ρ → g z = 1 := by
    intro z hz
    by_cases hex : ∃ q, OnTet q z
    · obtain ⟨q, hq, s, hs, σ, hσ, ⟨y, hy, rfl⟩, hsq⟩ := hex
      rw [g_tet ⟨hq, s, hs, σ, hσ, ⟨y, hy, rfl⟩, hsq⟩, eval hq hs hσ hy hsq,
        Finset.sum_eq_zero fun u hu ↦ by
          rw [hm₀ _ (connectedComponentIn_subset (p ⁻¹' outside K ρ) _
            (h.vertex_mem_component hs hσ hy hz hu))]
          simp]
      simp [e]
    · simp only [g, dif_neg hex]
  have exists_tet : ∀ {t : Finset E} {τ : E → X}, t ∈ K.faces → IsSimplexLift p ρ t τ →
      ∀ {y : E}, y ∈ openFace t → ∃ q, OnTet q (τ y) ∧ t.image τ ⊆ q := by
    intro t τ ht hτ y hy
    obtain ⟨q, hq, htq⟩ := h.exists_mem_tetrahedra ⟨t, ht, τ, hτ, rfl⟩
    exact ⟨q, ⟨hq, t, ht, τ, hτ, ⟨y, hy, rfl⟩, htq⟩, htq⟩
  have hbary : ∀ v, ContinuousOn (bary K v) K.space := fun v ↦
    (isPiecewiseAffineOn_vertexMap h.finite_K _).1.congr fun x hx ↦ bary_eq_vertexMap v hx
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    rw [ContinuousAt, Filter.tendsto_def]
    intro O hO
    by_cases hzK : p z ∈ ρ '' K.space
    · obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through hzK
      obtain ⟨W, hW, hWl⟩ := h.exists_nhds_lift_through hs hσ hy
      let Q : Set (Finset X) := {q ∈ tetrahedra p K ρ | s.image σ ⊆ q}
      have hQ : Q.Finite := by
        refine Set.Finite.of_finite_image
          (h.finite_K.subset (image_subset_iff.2 fun q hq ↦ h.image_coord_mem hq.1.1 :
            (Finset.image (coord ∘ p)) '' Q ⊆ K.faces)) fun q hq q' hq' hqq' ↦ ?_
        exact (h.exists_unique_above ⟨s, hs, σ, hσ, rfl⟩ (h.image_coord_mem hq'.1.1)
          (Finset.image_subset_image hq'.2)).unique ⟨hq.1.1, hq.2, hqq'⟩ ⟨hq'.1.1, hq'.2, rfl⟩
      have hnear : ∀ q ∈ Q, ∀ᶠ w in 𝓝 (σ y), p w ∈ ρ '' K.space → e (L q w) ∈ O := by
        intro q hq
        have hmaps : MapsTo (fun w ↦ coord (p w)) (p ⁻¹' (ρ '' K.space)) K.space := by
          rintro w ⟨x, hx, hxw⟩
          simpa [← hxw, h.coord_apply x (h.space_subset hx)] using hx
        have hL : ContinuousWithinAt (fun w ↦ e (L q w)) (p ⁻¹' (ρ '' K.space)) (σ y) := by
          refine (Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul
            (continuousOn_finsetSum q fun v _ ↦ ((hbary _).comp
              (h.continuous_coord.comp h.isCoveringMap.continuous).continuousOn hmaps).mul
              continuousOn_const))) _ hzK
        have hval : e (L q (σ y)) = g (σ y) :=
          (g_tet ⟨hq.1, s, hs, σ, hσ, ⟨y, hy, rfl⟩, hq.2⟩).symm
        have hO' : O ∈ 𝓝 (e (L q (σ y))) := by rwa [hval]
        exact eventually_nhdsWithin_iff.1 (hL hO')
      have hin : ∀ᶠ w in 𝓝 (σ y), p w ∈ ρ '' K.space → g w ∈ O := by
        filter_upwards [hW, (eventually_all_finite hQ).2 hnear] with w hw hwQ hwK
        obtain ⟨t, ht, -, τ, hτ, -, hst, y', hy', rfl⟩ := hWl w hw hwK
        obtain ⟨q, hq, htq⟩ := exists_tet ht hτ hy'
        exact (g_tet hq).symm ▸ hwQ q ⟨hq.1, hst.trans htq⟩ hwK
      by_cases hzo : p (σ y) ∈ outside K ρ
      · filter_upwards [hin] with w hw
        by_cases hwK : p w ∈ ρ '' K.space
        · exact hw hwK
        · change g w ∈ O
          rw [g_out (mem_outside_of_notMem hwK), ← g_out hzo]
          exact mem_of_mem_nhds hO
      · filter_upwards [hin, h.isCoveringMap.continuous.continuousAt
          (h.isClosed_outside.isOpen_compl.mem_nhds hzo)] with w hw hwo
        exact hw (by_contra fun hwK ↦ hwo (mem_outside_of_notMem hwK))
    · filter_upwards [h.isCoveringMap.continuous.continuousAt
        (h.isCompact_image_space.isClosed.isOpen_compl.mem_nhds hzK)] with w hw
      change g w ∈ O
      rw [g_out (mem_outside_of_notMem hw), ← g_out (mem_outside_of_notMem hzK)]
      exact mem_of_mem_nhds hO
  obtain ⟨z₀⟩ : Nonempty X := inferInstance
  obtain ⟨a, ha⟩ := Circle.exp_surjective (g z₀)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨g, hg⟩ z₀ a ha
  let F : X → ℝ := fun z ↦ G z / (2 * π)
  have hF : ∀ z, e (F z) = g z := fun z ↦ by
    have := congrFun hG z
    simp only [e, F, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
    exact this
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
  have hFc : Continuous F := G.continuous.div_const _
  have const : ∀ q ∈ tetrahedra p K ρ, ∃ k : ℤ, ∀ v ∈ q, (m v q : ℝ) - F v = k := by
    rintro q ⟨⟨b, hb, σ, hσ, rfl⟩, hcard⟩
    let d : E → ℝ := fun x ↦ L (b.image σ) (σ x) - F (σ x)
    have hd : ∀ x ∈ convexHull ℝ (b : Set E), d x ∈ range ((↑) : ℤ → ℝ) := by
      intro x hx
      obtain ⟨s, hsb, hs, hxs⟩ := exists_mem_openFace hx
      obtain ⟨k, hk⟩ := he.1 ((hF (σ x)).trans (g_tet (q := b.image σ)
        ⟨⟨⟨b, hb, σ, hσ, rfl⟩, hcard⟩, s, K.down_closed hb hsb hs, σ, hσ.mono hsb,
          ⟨x, hxs, rfl⟩, Finset.image_subset_image hsb⟩))
      exact ⟨-k, by simp only [d]; rw [hk]; push_cast; ring⟩
    have hmaps : MapsTo (fun x ↦ coord (p (σ x))) (convexHull ℝ (b : Set E)) K.space :=
      fun x hx ↦ by
        simpa [h.coord_lift (h.subset hb) hσ hx] using K.convexHull_subset_space hb hx
    have hdc : ContinuousOn d (convexHull ℝ (b : Set E)) :=
      (continuousOn_finsetSum _ fun v _ ↦ ((hbary _).comp ((h.continuous_coord.comp
        h.isCoveringMap.continuous).comp_continuousOn hσ.1) hmaps).mul continuousOn_const).sub
        (hFc.comp_continuousOn hσ.1)
    obtain ⟨u₀, hu₀⟩ := SimplicialComplex.nonempty_of_mem_faces hb
    obtain ⟨k, hk⟩ := hd u₀ (subset_convexHull ℝ _ hu₀)
    refine ⟨k, fun v hv ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    have heq : d u = d u₀ := (convex_convexHull ℝ (b : Set E)).isPreconnected.constant_of_mapsTo
      hdisc hdc hd (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hu₀)
    have hsingle : ({u} : Finset E) ∈ K.faces :=
      K.down_closed hb (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty u)
    have hval := eval (q := b.image σ) ⟨⟨b, hb, σ, hσ, rfl⟩, hcard⟩ hsingle
      (hσ.mono (Finset.singleton_subset_iff.2 hu)) (by simp [openFace_singleton] : u ∈ openFace {u})
      (Finset.image_subset_image (Finset.singleton_subset_iff.2 hu))
    have hone : bary K u u = 1 := by
      have := (bary_spec hsingle (by simp : u ∈ convexHull ℝ (({u} : Finset E) : Set E))).2.2.1
      simpa using this
    rw [Finset.sum_singleton, hone, one_mul] at hval
    rw [← hval, hk]
    exact heq
  choose! n hn using const
  refine ⟨n, fun q hq q' hq' hqq' ↦ ?_, fun q hq q' hq' v hv v' hv' hvo hc ↦ ?_⟩
  · obtain ⟨v, hv⟩ : (q ∩ q').Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hvq, hvq'⟩ := Finset.mem_inter.1 hv
    have := hm v q hq q' hq' hqq' hvq hvq'
    have h₁ := hn q hq v hvq
    have h₂ := hn q' hq' v hvq'
    rw [← this]
    exact_mod_cast (by linarith : (n q' : ℝ) - n q = m v q' - m v q)
  · have hv'o : p v' ∈ outside K ρ := connectedComponentIn_subset (p ⁻¹' outside K ρ) v hc
    have hint : MapsTo F (connectedComponentIn (p ⁻¹' outside K ρ) v) (range ((↑) : ℤ → ℝ)) := by
      intro w hw
      obtain ⟨k, hk⟩ := he.1 ((hF w).trans
        ((g_out (connectedComponentIn_subset (p ⁻¹' outside K ρ) v hw)).trans
          (show (1 : Circle) = e 0 by simp [e])))
      exact ⟨k, by simp [hk]⟩
    have heq : F v = F v' := isPreconnected_connectedComponentIn.constant_of_mapsTo hdisc
      hFc.continuousOn hint (mem_connectedComponentIn hvo) hc
    have h₁ := hn q hq v hv
    have h₂ := hn q' hq' v' hv'
    simp only [hm₀ v hvo, hm₀ v' hv'o, Pi.zero_apply, Int.cast_zero] at h₁ h₂
    exact_mod_cast (by linarith : (n q : ℝ) = n q')

/-- A potential, constant at each component over the outside and jumping at finitely many
triangles, is constant off a small set when no cut is large. -/
theorem exists_isSmall_ne [PreconnectedSpace X] {n : Finset X → ℤ}
    (hn : ∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, ∀ v ∈ q, ∀ v' ∈ q',
      p v ∈ outside K ρ → v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v → n q = n q')
    (hfin : {t : Finset X × Finset X | t.1 ∈ tetrahedra p K ρ ∧ t.2 ∈ tetrahedra p K ρ ∧
      (t.1 ∩ t.2).card = 3 ∧ n t.1 ≠ n t.2}.Finite)
    (hno : ¬ ∃ A, IsLargeCut p K ρ A) :
    ∃ k, IsSmall p K ρ {q ∈ tetrahedra p K ρ | n q ≠ k} := by
  have small_mono : ∀ {A B : Set (Finset X)}, A ⊆ B → IsSmall p K ρ B → IsSmall p K ρ A :=
    fun hAB hB ↦ ⟨hB.1.subset hAB, fun q hq ↦ hB.2 q (hAB hq)⟩
  have small_union : ∀ {A B : Set (Finset X)}, IsSmall p K ρ A → IsSmall p K ρ B →
      IsSmall p K ρ (A ∪ B) :=
    fun hA hB ↦ ⟨hA.1.union hB.1, fun q hq ↦ hq.elim (hA.2 q) (hB.2 q)⟩
  let T := tetrahedra p K ρ
  by_cases hT : IsSmall p K ρ T
  · exact ⟨0, small_mono (fun q hq ↦ hq.1) hT⟩
  have hrange : (n '' T).Finite := by
    let R := (fun t : Finset X × Finset X ↦ n t.1) ''
      {t | t.1 ∈ T ∧ t.2 ∈ T ∧ (t.1 ∩ t.2).card = 3 ∧ n t.1 ≠ n t.2}
    by_cases hsub : n '' T ⊆ R
    · exact (hfin.image _).subset hsub
    obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hR⟩ := not_subset.1 hsub
    refine (finite_singleton (n q₀)).subset ?_
    rcases h.eq_empty_or_eq_tetrahedra (A := {q ∈ T | n q = n q₀}) (fun q hq ↦ hq.1)
      (fun q hq q' hq' hqq' hqA ↦ ⟨hq', by_contra fun hne ↦ hR
        ⟨(q, q'), ⟨hq, hq', hqq', fun e ↦ hne (e.symm.trans hqA.2)⟩, hqA.2⟩⟩)
      (fun q hq q' hq' v hv v' hv' hvo hc hqA ↦
        ⟨hq', (hn q hq q' hq' v hv v' hv' hvo hc).symm.trans hqA.2⟩) with hA | hA
    · exact absurd (show q₀ ∈ {q ∈ T | n q = n q₀} from ⟨hq₀, rfl⟩) (hA ▸ notMem_empty q₀)
    · rintro _ ⟨q, hq, rfl⟩
      exact (hA.symm.subset hq).2
  obtain ⟨b, hb⟩ := hrange.bddAbove
  obtain ⟨a, ha⟩ := hrange.bddBelow
  have hcut : ∀ k, IsCut p K ρ {q ∈ T | k ≤ n q} := fun k ↦
    ⟨fun q hq ↦ hq.1, (hfin.image fun t ↦ t.1 ∩ t.2).subset (by
      rintro t ⟨ht, q, ⟨hq, hqk⟩, q', ⟨hq', hq'k⟩, htq, htq'⟩
      have hne : n q ≠ n q' := fun e ↦ hq'k ⟨hq', e ▸ hqk⟩
      have hle : (q ∩ q').card ≤ 3 := by
        by_contra hgt
        have h₁ : q ∩ q' = q := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hq.2]; omega)
        have h₂ : q ∩ q' = q' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hq'.2]; omega)
        exact hne (by rw [← h₁, h₂])
      have heq : t = q ∩ q' := Finset.eq_of_subset_of_card_le (Finset.subset_inter htq htq')
        (by omega)
      exact ⟨(q, q'), ⟨hq, hq', heq ▸ ht, hne⟩, heq.symm⟩),
      fun q hq q' hq' v hv v' hv' hvo hc ↦ by
        simp [T, hq, hq', hn q hq q' hq' v hv v' hv' hvo hc]⟩
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun k ↦ IsSmall p K ρ (T \ {q ∈ T | k ≤ n q}))
    ⟨b, fun k hk ↦ not_lt.1 fun hbk ↦ hT (small_mono (fun q hq ↦
      (⟨hq, fun hq' ↦ absurd (hb ⟨q, hq, rfl⟩) (by have := hq'.2; omega)⟩ :
        q ∈ T \ {q ∈ T | k ≤ n q})) hk)⟩
    ⟨a, small_mono (B := ∅) (fun q hq ↦ hq.2 ⟨hq.1, ha ⟨q, hq.1, rfl⟩⟩) ⟨finite_empty, by simp⟩⟩
  refine ⟨k, small_mono (fun q hq ↦ ?_) (small_union hk (by_contra fun hA ↦
    hno ⟨_, hcut (k + 1), hA, fun hA' ↦ absurd (hmax (k + 1) hA') (by omega)⟩))⟩
  by_cases hlt : k ≤ n q
  · exact Or.inr ⟨hq.1, lt_of_le_of_ne hlt (Ne.symm hq.2)⟩
  · exact Or.inl ⟨hq.1, fun hq' ↦ hlt hq'.2⟩

end IsCoveredPolyhedron

end Canon.SphereTheorem
