/-
Sliding a rim across a bigon.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.DiscFrame
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.SlideRegion

/-!
# Sliding a rim across a bigon

A bigon between the rim of a polyhedral band and a locally line-like graph in the boundary is
removed by a piecewise-affine bijection of the manifold supported near the bigon: it carries the
side in the rim just past the side in the graph, at a level where a second graph is crossed from
both sides, so that transversality persists and the graph meets the rim in fewer points.

## Main results

* `Manifold3.Hyperbolisation.exists_slide_of_bigon`.
-/

open Set Function Topology Filter Metric Geometry Geometry.SimplicialComplex Canon TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near a point of the rim of a square the outside of the square is connected. -/
theorem isPreconnected_outside {ρ ε : ℝ} (hρ : 0 < ρ) {x : Fin 2 → ℝ} (hx : ‖x‖ = ρ)
    (hε : 0 < ε) (hεi : ∀ i, |x i| < ρ → ε ≤ ρ - |x i|) (hερ : ε ≤ ρ) :
    IsPreconnected (ball x ε ∩ {y | ρ < ‖y‖}) := by
  set u := (1 + ε / (2 * ρ)) • x
  have hpos : (0 : ℝ) < 1 + ε / (2 * ρ) := by positivity
  have hu : u ∈ ball x ε ∩ {y | ρ < ‖y‖} := by
    constructor
    · rw [mem_ball_iff_norm, show u - x = (ε / (2 * ρ)) • x by simp only [u]; module, norm_smul,
        Real.norm_of_nonneg (by positivity), hx]
      field_simp
      linarith
    · show ρ < ‖u‖
      rw [norm_smul, Real.norm_of_nonneg hpos.le, hx]
      field_simp
      linarith
  have hstar : StarConvex ℝ u (ball x ε ∩ {y | ρ < ‖y‖}) := by
    intro y hy c d hc hd hcd
    refine ⟨(convex_ball x ε) hu.1 hy.1 hc hd hcd, ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, ρ < |y i| := by
      by_contra! h
      exact absurd hy.2 (not_lt.2 ((pi_norm_le_iff_of_nonneg hρ.le).2 h))
    have hyx : |y i - x i| < ε := (norm_le_pi_norm (y - x) i).trans_lt (mem_ball_iff_norm.1 hy.1)
    have hxi : |x i| = ρ := le_antisymm (hx ▸ norm_le_pi_norm x i) (le_of_not_gt fun h => by
      linarith [abs_sub_abs_le_abs_sub (y i) (x i), hεi i h])
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ i)
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have h1 : ρ < (1 + ε / (2 * ρ)) * ρ := lt_mul_of_one_lt_left hρ (by simp; positivity)
    obtain rfl : c = 1 - d := by linarith
    rcases eq_or_eq_neg_of_abs_eq hxi with h | h
    · have hy' : ρ < y i := by
        rcases lt_abs.1 hi with h' | h'
        · exact h'
        · linarith [(abs_lt.1 hyx).1]
      refine lt_abs.2 (.inl ?_)
      rw [h]
      nlinarith [mul_le_mul_of_nonneg_left hy'.le hd, mul_le_mul_of_nonneg_left h1.le hc]
    · have hy' : ρ < -y i := by
        rcases lt_abs.1 hi with h' | h'
        · linarith [(abs_lt.1 hyx).2]
        · exact h'
      refine lt_abs.2 (.inr ?_)
      rw [h]
      nlinarith [mul_le_mul_of_nonneg_left hy'.le hd, mul_le_mul_of_nonneg_left h1.le hc]
  exact (hstar.isPathConnected hu).isConnected.isPreconnected

/-- **Crossing a level.** Where the rim of a band is the rim of a square in a chart of the
boundary, a set which comes to it from inside and from outside the square comes to it from both
sides of the half band. -/
theorem IsPolyhedralBand.transverse_of_level {A S H : Set E} (hM : IsTopologicalManifold 3 A)
    (hb : IsPolyhedralBand A S H) {j : (Fin 2 → ℝ) → E}
    (hj : IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2))
    (hjA : j '' plBall 2 ⊆ setBoundary A) {x : Fin 2 → ℝ} (hx1 : x ∈ ball 0 1) {ρ : ℝ}
    (hρ : 0 < ρ) (hxρ : ‖x‖ = ρ) (hS : ∀ᶠ y in 𝓝 x, j y ∈ S ↔ ‖y‖ = ρ) {P : Set E}
    (h₁ : x ∈ closure (j ⁻¹' P ∩ {y | ‖y‖ < ρ}))
    (h₂ : x ∈ closure (j ⁻¹' P ∩ {y | ρ < ‖y‖})) :
    j x ∈ closure (P ∩ (H \ S)) ∧ j x ∈ closure (P \ H) := by
  have hbB : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  have hxB : j x ∈ S ∩ setBoundary A :=
    ⟨hS.self_of_nhds.2 hxρ, hjA (mem_image_of_mem j (hbB hx1))⟩
  obtain ⟨W, hW, hSW, hWo, hsides⟩ := hb.exists_sides
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem
    (isOpen_ball.mem_nhds hx1) hS) ((hj.isPiecewiseAffineOn.1.continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hx1) hbB)).preimage_mem_nhds
        (hW.mem_nhds (hSW hxB))))
  let d : Fin 2 → ℝ := fun i => if |x i| < ρ then ρ - |x i| else ρ
  have hd : ∀ i, 0 < d i := fun i => by simp only [d]; split_ifs <;> linarith
  set ε := min ε₁ (min ρ (min (d 0) (d 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hρ (lt_min (hd 0) (hd 1)))
  have hεd : ∀ i, |x i| < ρ → ε ≤ ρ - |x i| := fun i hi => by
    have h : ε ≤ d i := by
      fin_cases i
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [d, if_pos hi] using h
  have hy : ∀ y ∈ ball x ε, y ∈ plBall 2 ∧ j y ∈ W ∧ (j y ∈ S ↔ ‖y‖ = ρ) := fun y hy => by
    obtain ⟨⟨hy1, hyS⟩, hyW⟩ := hε₁' (ball_subset_ball (min_le_left _ _) hy)
    exact ⟨hbB hy1, hyW, hyS⟩
  have hcont : ContinuousOn j (ball x ε) := hj.isPiecewiseAffineOn.1.mono fun y h' => (hy y h').1
  have hV : ∀ s : Set ℝ, ρ ∉ s → j '' (ball x ε ∩ {y | ‖y‖ ∈ s}) ⊆ (W \ S) ∩ setBoundary A := by
    rintro s hs _ ⟨y, ⟨hyb, hys⟩, rfl⟩
    obtain ⟨hyp, hyW, hyS⟩ := hy y hyb
    exact ⟨⟨hyW, fun h => hs (hyS.1 h ▸ hys)⟩, hjA (mem_image_of_mem j hyp)⟩
  obtain ⟨O, hO, hxO, hOj⟩ := exists_open_chart hM hj hjA hx1 (ball_mem_nhds x hε)
  have hside := (hb.transverse_of_sides hWo
    (((convex_ball x ε).inter (show Convex ℝ {y : Fin 2 → ℝ | ‖y‖ < ρ} by
      simpa [ball, dist_zero_right] using convex_ball (0 : Fin 2 → ℝ) ρ)).isPreconnected.image j
        (hcont.mono inter_subset_left))
    ((isPreconnected_outside hρ hxρ hε hεd
      ((min_le_right _ _).trans (min_le_left _ _))).image j (hcont.mono inter_subset_left))
    (hV (Iio ρ) (lt_irrefl ρ)) (hV (Ioi ρ) (lt_irrefl ρ)) (hsides _ hxB) hO hxO
    fun y ⟨hyO, hyS⟩ => by
      obtain ⟨u, hu, rfl⟩ := hOj hyO
      rcases lt_trichotomy ‖u‖ ρ with h | h | h
      · exact .inl (mem_image_of_mem j ⟨hu, h⟩)
      · exact absurd ((hy u hu).2.2.2 h) hyS
      · exact .inr (mem_image_of_mem j ⟨hu, h⟩)).1
  have hcl : ∀ s : Set (Fin 2 → ℝ), x ∈ closure (j ⁻¹' P ∩ s) →
      j x ∈ closure (P ∩ j '' (ball x ε ∩ s)) := fun s hs => by
    refine closure_mono ?_
      (((hcont x (mem_ball_self hε)).mono inter_subset_left).mem_closure_image
        (isOpen_ball.inter_closure ⟨mem_ball_self hε, hs⟩))
    rintro _ ⟨y, ⟨hyb, hyP, hys⟩, rfl⟩
    exact ⟨hyP, mem_image_of_mem j ⟨hyb, hys⟩⟩
  exact hside P (hcl _ h₁) (hcl _ h₂)

variable [FiniteDimensional ℝ E]

/-- **Sliding the rim across a bigon.** A bigon between the rim and a locally line-like transverse
graph is removed by a piecewise-affine bijection supported near it: the band stays transverse to
that graph, to the parts of it that it crossed and to a second one, the graph meets the rim in
fewer points, none of them new, and the parts of the rim missing the bigon stay where they are. -/
theorem exists_slide_of_bigon {A S H P Q : Set E} (hA : IsCompactPolyhedron A)
    (hM : IsTopologicalManifold 3 A) (hb : IsPolyhedralBand A S H) (hP : IsPolyhedralGraph P)
    (hPA : P ⊆ setBoundary A) (hPS : IsTransverseBand S H P) (hQ : IsPolyhedralGraph Q)
    (hQA : Q ⊆ setBoundary A) (hQS : IsTransverseBand S H Q)
    (hline : ∀ x ∈ Q, ∃ γ : ℝ → E, ContinuousOn γ (Icc (-1) 1) ∧ InjOn γ (Icc (-1) 1) ∧
      γ 0 = x ∧ γ '' Icc (-1) 1 ⊆ Q ∧ ∀ᶠ y in 𝓝[Q] x, y ∈ γ '' Ioo (-1) 1)
    {G : ℂ → E} (hG : ContinuousOn G (closedBall 0 1)) (hGi : InjOn G (closedBall 0 1))
    (hGA : MapsTo G (closedBall 0 1) (setBoundary A)) {α δ : Set E} {a b : E}
    (hα : Jordan.IsArc α a b) (hδ : Jordan.IsArc δ a b) (hrim : G '' sphere 0 1 = α ∪ δ)
    (hαS : α ⊆ S) (hδQ : δ ⊆ Q) (hδS : δ ∩ S = {a, b}) (hopen : Disjoint (G '' ball 0 1) S)
    {U : Set E} (hU : IsOpen U) (hGU : MapsTo G (closedBall 0 1) U) :
    ∃ f, IsPiecewiseAffineBijOn f A A ∧ EqOn f id (A \ U) ∧
      IsTransverseBand (f '' S) (f '' H) P ∧ IsTransverseBand (f '' S) (f '' H) Q ∧
      (∀ L ⊆ Q, IsTransverseBand S H L → IsTransverseBand (f '' S) (f '' H) L) ∧
      Q ∩ f '' S ⊆ S ∧ (Q ∩ f '' S).ncard < (Q ∩ S).ncard ∧
      ∀ x ∈ S ∩ setBoundary A,
        Disjoint (connectedComponentIn (S ∩ setBoundary A) x) (G '' closedBall 0 1) → f x = x := by
  classical
  set B := setBoundary A
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  have hBA : B ⊆ A := setBoundary_subset A
  have hSB : IsPolyhedralGraph (S ∩ B) := by
    obtain ⟨h1, 𝒯, h2, h3, h4⟩ :=
      exists_rim_graph hA hb.surface_isCompactPolyhedron hSA hM hb.witness.1
    exact ⟨h1, 𝒯, h2, h3, h4.subset⟩
  have hint : α ∩ δ = {a, b} := by
    refine Subset.antisymm (fun y hy => hδS.subset ⟨hy.2, hαS hy.1⟩) ?_
    rintro y (rfl | rfl)
    exacts [⟨hα.left_mem, hδ.left_mem⟩, ⟨hα.symm.left_mem, hδ.symm.left_mem⟩]
  have hrimB : G '' sphere 0 1 ⊆ B :=
    (image_mono sphere_subset_closedBall).trans hGA.image_subset
  have hrimΓ : G '' sphere 0 1 ⊆ (S ∩ B) ∪ Q := fun y hy =>
    (hrim.subset hy).imp (fun h => ⟨hαS h, hrimB hy⟩) fun h => hδQ h
  obtain ⟨j, hj, hjAU, hjD, hjδ, hjα, hja, hjb⟩ :=
    exists_discFrame hA hM hG hGi hGA (hSB.union hQ) hα hδ hrim hint hrimΓ hU hGU
  have hjA : j '' plBall 2 ⊆ B := hjAU.trans inter_subset_left
  have hbB : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  have hhalf : closedBall (0 : Fin 2 → ℝ) (1 / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hD : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) (1 / 2), j x ∈ S →
      x ∈ sphere 0 (1 / 2) ∧ 0 ≤ x 0 := fun x hx hxS => by
    have hxα : j x ∈ α := by
      obtain ⟨z, hz, hze⟩ := hjD.subset (mem_image_of_mem j hx)
      rcases (ball_union_sphere (x := (0 : ℂ)) (ε := 1)).symm.subset hz with hz | hz
      · exact absurd hxS (disjoint_left.1 hopen ⟨z, hz, hze⟩)
      · rcases hrim.subset ⟨z, hz, hze⟩ with h | h
        · exact h
        · rcases hδS.subset ⟨h, hxS⟩ with e | e
          · exact e ▸ hα.left_mem
          · exact mem_singleton_iff.1 e ▸ hα.symm.left_mem
    rw [← hjα] at hxα
    obtain ⟨u, hu, he⟩ := hxα
    obtain rfl := hj.bijOn.injOn (hbB (hhalf (sphere_subset_closedBall hu.1))) (hbB (hhalf hx)) he
    exact hu
  obtain ⟨φ, h, arc₀, arcₜ, hφ, hφb, hh, hhr, hφh, harc0, harcc, harca, hMS, hQt, hPfin, hPlev⟩ :=
    exists_slideRegion hA hM hb hP hPS hQ hQA hQS hline hj hjA hα hδ hαS hδQ hjα hjδ hja hjb hD
  set M := φ '' plBall 2
  have hMp : M ⊆ plBall 2 := hφb.trans hbB
  -- the move
  have hj' : IsPiecewiseAffineBijOn (j ∘ φ) (plBall 2) (j '' M) :=
    (show IsPiecewiseAffineBijOn j M (j '' M) from
      ⟨hj.isPiecewiseAffineOn.mono hMp, (hj.bijOn.injOn.mono hMp).bijOn_image⟩).comp hφ
  obtain ⟨f, hf, hfU, hfB, hfh⟩ := exists_move_of_disc hA hM hj' ((image_mono hMp).trans hjA) hU
    ((image_mono hMp).trans (hjAU.trans inter_subset_right)) hh hhr
  have hfix : ∀ {X : Set E} {y}, X ⊆ A → y ∈ B → y ∉ j '' M → (y ∈ f '' X ↔ y ∈ X) :=
    fun {X y} hX hyB hyN => by
      have he : f y = y := hfB ⟨hyB, hyN⟩
      exact ⟨fun ⟨x, hx, h'⟩ => hf.bijOn.injOn (hX hx) (hBA hyB) (h'.trans he.symm) ▸ hx,
        fun h' => ⟨y, h', he⟩⟩
  have hfS : ∀ x ∈ M, (j x ∈ f '' S ↔ x ∈ arcₜ) := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hh.bijOn.surjOn hp
    have hq' : φ q ∈ M := mem_image_of_mem φ hq
    rw [show j (φ (h q)) = f (j (φ q)) from (hfh q hq).symm, hf.bijOn.injOn.mem_image_iff hSA
      (hBA (hjA (mem_image_of_mem j (hMp hq')))), hMS _ hq', hφh q hq]
  have hNc : IsClosed (j '' M) := (((isCompact_plBall 2).image_of_continuousOn
    hφ.isPiecewiseAffineOn.1).image_of_continuousOn (hj.isPiecewiseAffineOn.1.mono hMp)).isClosed
  have hoff : ∀ {X : Set E}, X ⊆ B → IsTransverseBand S H X → ∀ z ∈ X ∩ f '' S, z ∉ j '' M →
      z ∈ closure (X ∩ (f '' H \ f '' S)) ∧ z ∈ closure (X \ f '' H) := by
    intro X hX hXS z ⟨hzX, hzS⟩ hzN
    obtain ⟨h1, h2⟩ := hXS.2 z ⟨hzX, (hfix hSA (hX hzX) hzN).1 hzS⟩
    constructor <;> refine mem_closure_iff.2 fun O hO hzO => ?_
    · obtain ⟨y, ⟨hyO, hyN⟩, hyX, hyH, hyS⟩ :=
        mem_closure_iff.1 h1 (O ∩ (j '' M)ᶜ) (hO.inter hNc.isOpen_compl) ⟨hzO, hzN⟩
      exact ⟨y, hyO, hyX, (hfix hb.subset (hX hyX) hyN).2 hyH,
        mt (hfix hSA (hX hyX) hyN).1 hyS⟩
    · obtain ⟨y, ⟨hyO, hyN⟩, hyX, hyH⟩ :=
        mem_closure_iff.1 h2 (O ∩ (j '' M)ᶜ) (hO.inter hNc.isOpen_compl) ⟨hzO, hzN⟩
      exact ⟨y, hyO, hyX, mt (hfix hb.subset (hX hyX) hyN).1 hyH⟩
  have hQsub : Q ∩ f '' S ⊆ (Q ∩ S) \ j '' M := fun z ⟨hzQ, hzS⟩ => by
    have hzN : z ∉ j '' M := by
      rintro ⟨x, hx, rfl⟩
      exact hQt x ((hfS x hx).1 hzS) hzQ
    exact ⟨⟨hzQ, (hfix hSA (hQA hzQ) hzN).1 hzS⟩, hzN⟩
  refine ⟨f, hf, hfU, ⟨?_, fun z hz => ?_⟩,
    ⟨hQS.1.subset fun z hz => (hQsub hz).1, fun z hz => hoff hQA hQS z hz (hQsub hz).2⟩,
    fun L hL hLS => ⟨hQS.1.subset fun z hz => (hQsub ⟨hL hz.1, hz.2⟩).1,
      fun z hz => hoff (hL.trans hQA) hLS z hz (hQsub ⟨hL hz.1, hz.2⟩).2⟩,
    fun z hz => (hQsub hz).1.2, ?_, fun x hx hdisj => ?_⟩
  · refine (hPS.1.union (hPfin.image j)).subset fun z ⟨hzP, hzS⟩ => ?_
    by_cases hzN : z ∈ j '' M
    · obtain ⟨x, hx, rfl⟩ := hzN
      exact .inr (mem_image_of_mem j ⟨(hfS x hx).1 hzS, hzP⟩)
    · exact .inl ⟨hzP, (hfix hSA (hPA hzP) hzN).1 hzS⟩
  · by_cases hzN : z ∈ j '' M
    swap
    · exact hoff hPA hPS z hz hzN
    obtain ⟨x, hx, rfl⟩ := hzN
    obtain ⟨ρ, hρ, hxρ, hev, h₁, h₂⟩ := hPlev x ((hfS x hx).1 hz.2) hz.1
    refine (hb.image hA hf hM).1.transverse_of_level hM hj hjA (hφb hx) hρ hxρ ?_ h₁ h₂
    filter_upwards [hev] with y hy using (hfS y hy.1).trans hy.2
  · refine ncard_lt_ncard ((ssubset_iff_of_subset fun z hz => (hQsub hz).1).2
      ⟨a, ⟨hδQ hδ.left_mem, hαS hα.left_mem⟩, fun h' => (hQsub h').2 ?_⟩) hQS.1
    exact ⟨_, harc0 harca, hja⟩
  · have hxN : x ∉ j '' M := by
      rintro ⟨y, hy, rfl⟩
      refine disjoint_left.1 hdisj ((harcc.image j
        (hj.isPiecewiseAffineOn.1.mono (harc0.trans hMp))).subset_connectedComponentIn
          (mem_image_of_mem j ((hMS y hy).1 hx.1)) ?_ (mem_image_of_mem j harca)) ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨(hMS u (harc0 hu)).2 hu, hjA (mem_image_of_mem j (hMp (harc0 hu)))⟩
      · rw [hja]
        exact image_mono sphere_subset_closedBall (hrim.symm.subset (.inl hα.left_mem))
    exact hfB ⟨hx.2, hxN⟩

end Manifold3.Hyperbolisation
