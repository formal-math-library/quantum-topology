/-
The region and the level of a slide.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PlaneDisc
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.RimGraph
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.SlideArcs
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.SlideCorner

/-!
# The region and the level of a slide

In square coordinates about a bigon between the rim and a locally line-like graph, a small region
meets the rim in one arc, and that arc slides to one which misses the graph and crosses a second
graph finitely often, each time through the side of a square reached by it from inside and outside.

## Main results

* `Manifold3.Hyperbolisation.exists_slideRegion`.
-/

open Set Function Topology Filter Metric Geometry Geometry.SimplicialComplex Canon TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A segment with no end on the lines through the sides of a square crosses its rim finitely. -/
theorem finite_segment_inter_sphere {ρ : ℝ} (hρ : 0 < ρ) {p q : Fin 2 → ℝ}
    (hp : ∀ i, |p i| ≠ ρ) : (segment ℝ p q ∩ sphere 0 ρ).Finite := by
  refine Finite.subset (s := ⋃ i : Fin 2, ⋃ c ∈ ({ρ, -ρ} : Set ℝ),
    {x ∈ segment ℝ p q | x i = c}) (finite_iUnion fun i => (toFinite _).biUnion fun c hc => ?_)
    fun x ⟨hx, hxρ⟩ => ?_
  · refine Set.Subsingleton.finite fun x ⟨hx, hxc⟩ y ⟨hy, hyc⟩ => ?_
    rw [segment_eq_image'] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    have hne : q i - p i ≠ 0 := fun h => hp i (by
      simp [h] at hxc
      rcases hc with rfl | rfl <;> simp [hxc, abs_of_pos hρ])
    simp at hxc hyc
    rw [show a = b from mul_right_cancel₀ hne (by linarith)]
  · rw [mem_sphere_zero_iff_norm] at hxρ
    obtain ⟨i, hi⟩ : ∃ i, |x i| = ρ := by
      by_contra! h
      exact lt_irrefl ρ (hxρ.symm.trans_lt ((pi_norm_lt_iff hρ).2 fun i =>
        lt_of_le_of_ne ((norm_le_pi_norm x i).trans hxρ.le) (h i)))
    exact mem_iUnion.2 ⟨i, mem_biUnion (eq_or_eq_neg_of_abs_eq hi : x i = ρ ∨ x i = -ρ) ⟨hx, rfl⟩⟩

/-- A polyhedral graph in a square is finitely many segments in its coordinates. -/
theorem exists_preimage_segments [FiniteDimensional ℝ E] {j : (Fin 2 → ℝ) → E}
    (hj : IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2)) {T : Set E}
    (hT : IsPolyhedralGraph T) :
    ∃ G : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
      plBall 2 ∩ j ⁻¹' T = ⋃ p ∈ G, segment ℝ p.1 p.2 := by
  obtain ⟨q, hq, hinv⟩ := (MarkedSphere.IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hj
  have hN : IsCompactPolyhedron (j '' plBall 2) := GluingSpines.isCompactPolyhedron_image
    ((Ends.exists_complex_plBall 2).elim fun Q hQ => ⟨Q, hQ⟩) hj.isPiecewiseAffineOn
  obtain ⟨G, -, hG⟩ := IsPolyhedralGraph.exists_segments
    ((hT.mono (CommonTriangulation.isCompactPolyhedron_inter hT.1 hN) inter_subset_left).image hN
      inter_subset_right hq.isPiecewiseAffineOn)
  refine ⟨G, hG ▸ Set.ext fun x => ⟨fun ⟨hx, hxT⟩ => ?_, ?_⟩⟩
  · exact ⟨j x, ⟨hxT, mem_image_of_mem j hx⟩, hinv.1 hx⟩
  · rintro ⟨_, ⟨hyT, u, hu, rfl⟩, rfl⟩
    rw [hinv.1 hu]
    exact ⟨hu, hyT⟩

variable [FiniteDimensional ℝ E]

/-- **The region and the level of a slide.** -/
theorem exists_slideRegion {A S H P Q : Set E} (hA : IsCompactPolyhedron A)
    (hM : IsTopologicalManifold 3 A) (hb : IsPolyhedralBand A S H) (hP : IsPolyhedralGraph P)
    (hPS : IsTransverseBand S H P) (hQ : IsPolyhedralGraph Q) (hQA : Q ⊆ setBoundary A)
    (hQS : IsTransverseBand S H Q)
    (hline : ∀ x ∈ Q, ∃ γ : ℝ → E, ContinuousOn γ (Icc (-1) 1) ∧ InjOn γ (Icc (-1) 1) ∧
      γ 0 = x ∧ γ '' Icc (-1) 1 ⊆ Q ∧ ∀ᶠ y in 𝓝[Q] x, y ∈ γ '' Ioo (-1) 1)
    {j : (Fin 2 → ℝ) → E} (hj : IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2))
    (hjA : j '' plBall 2 ⊆ setBoundary A) {α δ : Set E} {a b : E}
    (hα : Jordan.IsArc α a b) (hδ : Jordan.IsArc δ a b) (hαS : α ⊆ S) (hδQ : δ ⊆ Q)
    (hjα : j '' {x ∈ sphere 0 (1 / 2) | 0 ≤ x 0} = α)
    (hjδ : j '' {x ∈ sphere 0 (1 / 2) | x 0 ≤ 0} = δ) (hja : j ![0, -1 / 2] = a)
    (hjb : j ![0, 1 / 2] = b)
    (hD : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) (1 / 2), j x ∈ S → x ∈ sphere 0 (1 / 2) ∧ 0 ≤ x 0) :
    ∃ (φ h : (Fin 2 → ℝ) → Fin 2 → ℝ) (arc₀ arcₜ : Set (Fin 2 → ℝ)),
      IsPiecewiseAffineBijOn φ (plBall 2) (φ '' plBall 2) ∧ φ '' plBall 2 ⊆ ball 0 1 ∧
      IsPiecewiseAffineBijOn h (plBall 2) (plBall 2) ∧ EqOn h id (plSphere 1) ∧
      (∀ p ∈ plBall 2, φ (h p) ∈ arcₜ ↔ φ p ∈ arc₀) ∧ arc₀ ⊆ φ '' plBall 2 ∧
      IsPreconnected arc₀ ∧ ![0, -1 / 2] ∈ arc₀ ∧
      (∀ x ∈ φ '' plBall 2, j x ∈ S ↔ x ∈ arc₀) ∧ (∀ x ∈ arcₜ, j x ∉ Q) ∧
      (arcₜ ∩ j ⁻¹' P).Finite ∧
      ∀ x ∈ arcₜ, j x ∈ P → ∃ ρ : ℝ, 0 < ρ ∧ ‖x‖ = ρ ∧
        (∀ᶠ y in 𝓝 x, y ∈ φ '' plBall 2 ∧ (y ∈ arcₜ ↔ ‖y‖ = ρ)) ∧
        x ∈ closure (j ⁻¹' P ∩ {y | ‖y‖ < ρ}) ∧ x ∈ closure (j ⁻¹' P ∩ {y | ρ < ‖y‖}) := by
  classical
  set B := setBoundary A
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  have hSB : IsPolyhedralGraph (S ∩ B) := by
    obtain ⟨h1, 𝒯, h2, h3, h4⟩ :=
      exists_rim_graph hA hb.surface_isCompactPolyhedron hSA hM hb.witness.1
    exact ⟨h1, 𝒯, h2, h3, h4.subset⟩
  have hbB : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  have hhalf : closedBall (0 : Fin 2 → ℝ) (1 / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hjx : ∀ {x}, x ∈ plBall 2 → j x ∈ B := fun hx => hjA (mem_image_of_mem j hx)
  have hinj : ∀ {K : Set (Fin 2 → ℝ)} {x}, K ⊆ sphere 0 (1 / 2) → x ∈ plBall 2 →
      j x ∈ j '' K → x ∈ K := fun hK hx ⟨y, hy, h⟩ =>
    hj.bijOn.injOn (hbB (hhalf (sphere_subset_closedBall (hK hy)))) hx h ▸ hy
  -- the corners
  obtain ⟨GR, hGR⟩ := exists_preimage_segments hj hSB
  obtain ⟨sa, εa, hεa, hεa4, hca⟩ := exists_slideCorner hM hb hQA hQS hj hjA hGR hαS hδQ hjα hjδ
    hD (σ := -1) (.inr rfl) (hja.symm ▸ hα) (hja.symm ▸ hδ) (hja.symm ▸ hline a (hδQ hδ.left_mem))
  obtain ⟨sb, εb, hεb, hεb4, hcb⟩ := exists_slideCorner hM hb hQA hQS hj hjA hGR hαS hδQ hjα hjδ
    hD (σ := 1) (.inl rfl) (hjb.symm ▸ hα.symm) (hjb.symm ▸ hδ.symm)
    (hjb.symm ▸ hline b (hδQ hδ.symm.left_mem))
  set ε₀ := min εa εb
  have hε₀ : 0 < ε₀ := lt_min hεa hεb
  set k := 2 + |sa| + |sb| with hk_def
  set Ca : Set (Fin 2 → ℝ) := ball ![0, -1 / 2] εa
  set Cb : Set (Fin 2 → ℝ) := ball ![0, 1 / 2] εb
  have hends : ∀ {x : Fin 2 → ℝ}, x ∈ plBall 2 → (j x = a → x ∈ Ca) ∧ (j x = b → x ∈ Cb) :=
    fun {x} hx => by
      have hc : ∀ σ : ℝ, |σ| = 1 → (![0, σ / 2] : Fin 2 → ℝ) ∈ plBall 2 := fun σ hσ i => by
        fin_cases i <;> simp [abs_div, hσ]; norm_num
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hj.bijOn.injOn hx (hc (-1) (by norm_num)) (h.trans hja.symm)]
        exact mem_ball_self hεa
      · rw [hj.bijOn.injOn hx (hc 1 (by norm_num)) (h.trans hjb.symm)]
        exact mem_ball_self hεb
  -- the gaps
  have hclosed : ∀ Y : Set E, IsClosed Y → IsCompact (plBall 2 ∩ j ⁻¹' Y) := fun Y hY =>
    (isCompact_plBall 2).of_isClosed_subset
      (hj.isPiecewiseAffineOn.1.preimage_isClosed_of_isClosed (isCompact_plBall 2).isClosed hY)
      inter_subset_left
  have hgood : ∀ Y : Set E, IsCompactPolyhedron Y → ∀ O : Set (Fin 2 → ℝ),
      IsCompact ((plBall 2 ∩ j ⁻¹' Y) \ (Ca ∪ Cb ∪ interior O)) := fun Y hY O =>
    (hclosed _ (GluingSpines.isCompact_of_isCompactPolyhedron hY).isClosed).diff
      ((isOpen_ball.union isOpen_ball).union isOpen_interior)
  set αI : Set (Fin 2 → ℝ) := {x | j x ∈ S ∩ B → j x ∈ α}
  set δI : Set (Fin 2 → ℝ) := {x | j x ∈ Q → j x ∈ δ}
  obtain ⟨η₁, hη₁, hgapR⟩ : ∃ η, 0 < η ∧
      ∀ x ∈ (plBall 2 ∩ j ⁻¹' (S ∩ B)) \ (Ca ∪ Cb ∪ interior αI), η ≤ ‖x‖ - 1 / 2 := by
    refine (hgood _ hSB.1 _).exists_forall_le' (by fun_prop) fun x ⟨⟨hx, hxS⟩, hxO⟩ =>
      sub_pos.2 (lt_of_not_ge fun hle => hxO ?_)
    obtain ⟨hxs, hx0⟩ := hD x (mem_closedBall_zero_iff.2 hle) hxS.1
    have hxα : j x ∈ α := hjα ▸ mem_image_of_mem j ⟨hxs, hx0⟩
    by_cases hxa : j x = a
    · exact .inl (.inl ((hends hx).1 hxa))
    by_cases hxb : j x = b
    · exact .inl (.inr ((hends hx).2 hxb))
    obtain ⟨γ, hγ, hγi, hγ0, -, hev⟩ := hb.rim_isLine hxS
    have hαT : α ⊆ S ∩ B := fun y hy => ⟨hαS hy, by
      rw [← hjα] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      exact hjx (hbB (hhalf (sphere_subset_closedBall hu.1)))⟩
    exact .inr (mem_interior_iff_mem_nhds.2 (eventually_chart hj.isPiecewiseAffineOn.1
      (hhalf (sphere_subset_closedBall hxs))
      (exists_nhds_subset_arc hα hαT hxα hxa hxb hγ hγi hγ0 hev)))
  obtain ⟨η₂, hη₂, hgapQ⟩ : ∃ η, 0 < η ∧
      ∀ x ∈ (plBall 2 ∩ j ⁻¹' Q) \ (Ca ∪ Cb ∪ interior δI), η ≤ max |‖x‖ - 1 / 2| (x 0) := by
    refine (hgood _ hQ.1 _).exists_forall_le' (by fun_prop) fun x ⟨⟨hx, hxQ⟩, hxO⟩ =>
      lt_of_not_ge fun hle => hxO ?_
    have hn : ‖x‖ = 1 / 2 := sub_eq_zero.1 (abs_nonpos_iff.1 ((le_max_left _ _).trans hle))
    have hxs : x ∈ sphere (0 : Fin 2 → ℝ) (1 / 2) := mem_sphere_zero_iff_norm.2 hn
    have hxδ : j x ∈ δ := hjδ ▸ mem_image_of_mem j ⟨hxs, (le_max_right _ _).trans hle⟩
    by_cases hxa : j x = a
    · exact .inl (.inl ((hends hx).1 hxa))
    by_cases hxb : j x = b
    · exact .inl (.inr ((hends hx).2 hxb))
    obtain ⟨γ, hγ, hγi, hγ0, -, hev⟩ := hline _ hxQ
    exact .inr (mem_interior_iff_mem_nhds.2 (eventually_chart hj.isPiecewiseAffineOn.1
      (hhalf (sphere_subset_closedBall hxs))
      (exists_nhds_subset_arc hδ hδQ hxδ hxa hxb hγ hγi hγ0 hev)))
  have hF : (plBall 2 ∩ j ⁻¹' (P ∩ S ∪ Q ∩ S)).Finite := Finite.of_finite_image
    ((hPS.1.union hQS.1).subset (image_subset_iff.2 fun x hx => hx.2))
    (hj.bijOn.injOn.mono inter_subset_left)
  obtain ⟨η₃, hη₃, hgapF⟩ : ∃ η, 0 < η ∧
      ∀ x ∈ {x ∈ plBall 2 ∩ j ⁻¹' (P ∩ S ∪ Q ∩ S) | 1 / 2 < ‖x‖}, η ≤ ‖x‖ - 1 / 2 :=
    (hF.subset (sep_subset _ _)).isCompact.exists_forall_le' (by fun_prop)
      fun x hx => sub_pos.2 hx.2
  set η := min (min η₁ η₂) (min η₃ (min ε₀ (1 / 4)))
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hη₃ (lt_min hε₀ (by norm_num)))
  obtain ⟨hηR, hηQ, hηF, hηε, hη4⟩ : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ ∧ η ≤ ε₀ ∧ η ≤ 1 / 4 := by
    simp only [η]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hk : 0 < k := by positivity
  set T := η / (4 * k)
  have hT : 0 < T := by positivity
  have hkT : 4 * (k * T) = η := by simp only [T]; field_simp
  have hTk : 2 * T ≤ k * T :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg sa, abs_nonneg sb]) hT.le
  have hslope : ∀ {σ s : ℝ}, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) → |s| * T ≤ k * T := by
    rintro σ s (⟨-, h⟩ | ⟨-, h⟩) <;> rw [h] <;>
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg sa, abs_nonneg sb]) hT.le
  have hsa := hslope (.inl ⟨rfl, rfl⟩ : (-1 : ℝ) = -1 ∧ sa = sa ∨ _)
  have hsb := hslope (.inr ⟨rfl, rfl⟩ : _ ∨ (1 : ℝ) = 1 ∧ sb = sb)
  -- the level
  obtain ⟨GP, hGP⟩ := exists_preimage_segments hj hP
  obtain ⟨Bad, hBad, hlev⟩ := exists_badLevels GP
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρB⟩ : ∃ ρ ∈ Ioo (1 / 2 : ℝ) (1 / 2 + T),
      ρ ∉ Bad ∪ ⋃ p ∈ (GP : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))), ⋃ i : Fin 2, {|p.1 i|} :=
    ((Ioo_infinite (by linarith)).sdiff
      (hBad.union (GP.finite_toSet.biUnion fun p _ => finite_iUnion fun i => toFinite _))).nonempty
  simp only [mem_union, mem_iUnion, mem_singleton_iff, not_or, not_exists,
    Finset.mem_coe] at hρB
  obtain ⟨t, rfl⟩ : ∃ t, 1 / 2 + t = ρ := ⟨ρ - 1 / 2, by ring⟩
  have ht : 0 < t := by linarith
  have htT : t < T := by linarith
  obtain ⟨φ, h, hφ, hh, hhr, hφb, hφ1, harc0, harct, hφn, hφh⟩ :=
    exists_slideModel (r := 1 / 2) sa sb (by norm_num) ht htT (by linarith) (by linarith)
  set M := φ '' plBall 2
  have hMb : ∀ x ∈ M, ‖x‖ < 1 / 2 + η ∧ x ∈ ball (0 : Fin 2 → ℝ) 1 := fun x hx => by
    have := mem_closedBall_zero_iff.1 (hφb hx)
    have h2 : 2 * (2 + |sa| + |sb|) * T = 2 * (k * T) := by rw [hk_def]; ring
    exact ⟨by linarith, mem_ball_zero_iff.2 (by linarith)⟩
  have hMp : M ⊆ plBall 2 := fun x hx => hbB (hMb x hx).2
  have hray : ∀ σ s : ℝ, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) → ∀ τ ∈ Icc 0 T, ∀ x : Fin 2 → ℝ,
      x 0 = s * τ → σ * x 1 = 1 / 2 + τ → j x ∈ S ∧ ‖x‖ = 1 / 2 + τ := by
    intro σ s hp τ hτ x h0 h1
    have hσ := sign_eq hp
    have hsτ : |s * τ| ≤ k * T := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact (mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg s)).trans (hslope hp)
    refine ⟨?_, norm_of_ray hσ hτ.1 (by norm_num) (by linarith) h0 h1⟩
    have hx : x ∈ ball ![0, σ / 2] ε₀ := by
      rw [mem_ball, dist_pi_lt_iff hε₀, Fin.forall_fin_two]
      simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, h0]
      refine ⟨by linarith, ?_⟩
      rw [show |x 1 - σ / 2| = |σ * x 1 - 1 / 2| by
        rcases hσ with rfl | rfl
        · simp
        · rw [← abs_neg]; ring_nf, h1, add_sub_cancel_left, abs_of_nonneg hτ.1]
      linarith [hτ.2]
    have hform : σ * x 1 = 1 / 2 ∧ 0 ≤ x 0 ∨
        1 / 2 < σ * x 1 ∧ x 0 = s * (σ * x 1 - 1 / 2) := by
      rcases hτ.1.eq_or_lt with e | e
      · exact .inl ⟨by linarith, by rw [h0, ← e, mul_zero]⟩
      · exact .inr ⟨by linarith, by rw [h0, h1]; ring⟩
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hca x (ball_subset_ball (min_le_left _ _) hx)).1.2 hform
    · exact (hcb x (ball_subset_ball (min_le_right _ _) hx)).1.2 hform
  -- the arc before the slide
  have hMS : ∀ x ∈ M, (j x ∈ S ↔ x ∈ slideArc sa sb (1 / 2) T 0 1) := fun x hx => by
    constructor
    · intro hxS
      obtain ⟨hx', -⟩ := hMb x hx
      by_cases hxK : x ∈ Ca ∪ Cb ∪ interior αI
      swap
      · linarith [hgapR x ⟨⟨hMp hx, hxS, hjx (hMp hx)⟩, hxK⟩]
      have hball : ∀ σ s : ℝ, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) → ∀ ε ≤ (1 / 4 : ℝ),
          x ∈ ball ![0, σ / 2] ε →
          (σ * x 1 = 1 / 2 ∧ 0 ≤ x 0 ∨ 1 / 2 < σ * x 1 ∧ x 0 = s * (σ * x 1 - 1 / 2)) →
          x ∈ slideArc sa sb (1 / 2) T 0 1 := by
        intro σ s hp ε hε hxb hform
        have hσ := sign_eq hp
        have hσx : |x 1| = |σ * x 1| := by rcases hσ with rfl | rfl <;> simp
        rcases hform with ⟨h1, h0⟩ | ⟨h1, h0⟩
        · refine mem_slideArc_of_sphere hT.le (by norm_num) ?_ h0
          have hx0 := (dist_le_pi_dist x ![0, σ / 2] 0).trans_lt (hxb.trans_le hε)
          simp only [Real.dist_eq, Matrix.cons_val_zero, sub_zero] at hx0
          rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hσx
          exact norm_eq_of_abs (by linarith) hσx.le (.inr hσx)
        · refine mem_slideArc.2 ⟨σ, s, hp, (mem_slideHalf hσ hT.le (by norm_num)).2
            (.inl ⟨σ * x 1 - 1 / 2, ⟨by linarith, ?_⟩, h0, by ring⟩)⟩
          have h' := hφ1 x hx
          rw [hσx] at h'
          linarith [abs_le.1 h']
      rcases hxK with (hxC | hxC) | hxC
      · exact hball (-1) sa (.inl ⟨rfl, rfl⟩) εa hεa4 hxC ((hca x hxC).1.1 hxS)
      · exact hball 1 sb (.inr ⟨rfl, rfl⟩) εb hεb4 hxC ((hcb x hxC).1.1 hxS)
      · obtain ⟨h1, h2⟩ := hinj (sep_subset _ _) (hMp hx)
          (hjα.symm.subset (interior_subset hxC ⟨hxS, hjx (hMp hx)⟩))
        exact mem_slideArc_of_sphere hT.le (by norm_num) (mem_sphere_zero_iff_norm.1 h1) h2
    · intro hxa
      rcases slideArc_zero_cases hT.le (by norm_num) hxa with
        ⟨σ, s, hp, τ, hτ, h0, h1⟩ | ⟨h1, h0⟩
      · exact (hray σ s hp τ hτ x h0 h1).1
      · exact hαS (hjα ▸ mem_image_of_mem j ⟨mem_sphere_zero_iff_norm.2 h1, h0⟩)
  -- the arc after the slide
  have hcases := fun x (hx : x ∈ slideArc sa sb (1 / 2) T t (-1)) =>
    slideArc_cases (by norm_num : (0 : ℝ) < 1 / 2) ht.le htT.le (by linarith) (by linarith) hx
  have hrayPQ : ∀ σ s : ℝ, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) → ∀ τ ∈ Icc t T, ∀ x ∈ M,
      x 0 = s * τ → σ * x 1 = 1 / 2 + τ → j x ∉ P ∧ j x ∉ Q := by
    intro σ s hp τ hτ x hx h0 h1
    obtain ⟨hxS, hn⟩ := hray σ s hp τ ⟨ht.le.trans hτ.1, hτ.2⟩ x h0 h1
    have hne : j x ∉ P ∩ S ∪ Q ∩ S := fun hm => by
      have := hgapF x ⟨⟨hMp hx, hm⟩, by rw [hn]; linarith [hτ.1]⟩
      rw [hn] at this
      linarith [hτ.2]
    exact ⟨fun h => hne (.inl ⟨h, hxS⟩), fun h => hne (.inr ⟨h, hxS⟩)⟩
  refine ⟨φ, h, _, _, hφ, fun x hx => (hMb x hx).2, hh, hhr, hφh, harc0, ?_, ?_, hMS,
    fun x hx hxQ => ?_, ?_, fun x hx hxP => ?_⟩
  · obtain ⟨i, hi, -⟩ := isPLCell_slideArc (r := 1 / 2) (w := 1) (sa := sa) (sb := sb)
      (by norm_num) le_rfl hT (by linarith) (by linarith) abs_one
    rw [← hi.bijOn.image_eq]
    exact (convex_plBall 1).isPreconnected.image i hi.isPiecewiseAffineOn.1
  · exact mem_slideArc_of_sphere hT.le (by norm_num)
      (norm_eq_of_abs (by simp) (by norm_num) (.inr (by norm_num))) (by simp)
  · rcases hcases x hx with ⟨σ, s, hp, τ, hτ, h0, h1⟩ | ⟨hn, -, hcase⟩
    · exact (hrayPQ σ s hp τ hτ x (harct hx) h0 h1).2 hxQ
    have hx0 : x 0 ≤ k * T := by
      rcases hcase with e | ⟨σ, s, hp, -, e⟩
      · linarith
      · nlinarith [hslope hp, mul_le_mul_of_nonneg_right (le_abs_self s) ht.le,
          mul_le_mul_of_nonneg_left htT.le (abs_nonneg s)]
    by_cases hxK : x ∈ Ca ∪ Cb ∪ interior δI
    swap
    · have h1 := hgapQ x ⟨⟨hMp (harct hx), hxQ⟩, hxK⟩
      rcases le_max_iff.1 h1 with h2 | h2
      · rw [hn, add_sub_cancel_left, abs_of_pos ht] at h2; linarith
      · linarith
    have hcore : ∀ σ s ε : ℝ, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) → ε ≤ 1 / 4 →
        x ∈ ball ![0, σ / 2] ε →
        (σ * x 1 = 1 / 2 ∧ x 0 ≤ 0 ∨ 1 / 2 < σ * x 1 ∧ s * (σ * x 1 - 1 / 2) < x 0) → False := by
      intro σ s ε hp hε hxb hform
      have hd := fun i => (dist_le_pi_dist x ![0, σ / 2] i).trans_lt (hxb.trans_le hε)
      have hd0 := hd 0
      have hd1 := hd 1
      simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hd0 hd1
      have hd0' := abs_lt.1 hd0
      have hd1' := abs_lt.1 hd1
      rcases hcase with e | ⟨σ', s', hp', h1', h0'⟩
      · linarith
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hform with ⟨e, -⟩ | ⟨-, e⟩ <;>
        first | linarith | (rw [h1', add_sub_cancel_left] at e; linarith)
    rcases hxK with (hxC | hxC) | hxC
    · exact hcore (-1) sa εa (.inl ⟨rfl, rfl⟩) hεa4 hxC ((hca x hxC).2 hxQ)
    · exact hcore 1 sb εb (.inr ⟨rfl, rfl⟩) hεb4 hxC ((hcb x hxC).2 hxQ)
    · have h' := interior_subset hxC hxQ
      rw [← hjδ] at h'
      linarith [mem_sphere_zero_iff_norm.1 (hinj (sep_subset _ _) (hMp (harct hx)) h').1]
  · refine ((GP.finite_toSet.biUnion fun p hp => finite_segment_inter_sphere (q := p.2)
      (by linarith : 0 < 1 / 2 + t) fun i e => hρB.2 p hp i e.symm)).subset fun x ⟨hx, hxP⟩ => ?_
    rcases hcases x hx with ⟨σ, s, hp, τ, hτ, h0, h1⟩ | ⟨hn, -⟩
    · exact absurd hxP (hrayPQ σ s hp τ hτ x (harct hx) h0 h1).1
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hGP.subset ⟨hMp (harct hx), hxP⟩)
      exact mem_biUnion (Finset.mem_coe.2 hp) ⟨hxp, mem_sphere_zero_iff_norm.2 hn⟩
  · rcases hcases x hx with ⟨σ, s, hp, τ, hτ, h0, h1⟩ | ⟨hn, hev, -⟩
    · exact absurd hxP (hrayPQ σ s hp τ hτ x (harct hx) h0 h1).1
    have hcl := hlev x (hGP.subset ⟨hMp (harct hx), hxP⟩) (hn.symm ▸ hρB.1)
    rw [← hGP, hn] at hcl
    exact ⟨_, by linarith, hn, inter_mem (hφn x hn.le) hev,
      closure_mono (inter_subset_inter_left _ inter_subset_right) hcl.1,
      closure_mono (inter_subset_inter_left _ inter_subset_right) hcl.2⟩

end Manifold3.Hyperbolisation
