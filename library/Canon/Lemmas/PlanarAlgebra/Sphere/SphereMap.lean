/-
Closed pictures with isotopic tangles on the sphere.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.TangleClasses
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.PlanarAlgebra.Sphere.Isotopy
import Canon.Lemmas.PlanarAlgebra.Sphere.Places

/-!
# Closed pictures with isotopic tangles on the sphere

Let an isotopy of the sphere carry the tangle of one closed picture onto the tangle of another one.
Then it carries the drawings onto each other, and the second picture is isotopic to the first one
after some strands of the first one have been led around.

## Main results

* `FurtherNotions.PlanarIsotopy.IsCutOut.isSphereDiscMap`: a homeomorphism of the sphere that carries
  tangles onto each other carries the drawings onto each other.
* `FurtherNotions.PlanarIsotopy.IsTangleMap.toSphere_mem_sphereBlack_iff`: the black part of the sphere.
* `FurtherNotions.PlanarIsotopy.exists_isoIn_of_isCarried`: closed pictures on the sphere.
-/

open Set Metric Filter Topology ShadedPlanar
open PlanarAlgebra hiding Colour
open scoped OnePoint

universe u

noncomputable section

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {Y Y' : Colour} {n n' : ℕ} {T : Picture X Y}
  {T' : Picture X Y'} {e : ι ≃ Fin n} {e' : ι ≃ Fin n'} {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ}
  {R R' : PlanarTangle} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {z : ℂ}

/-- The drawing of a closed picture lies in a disc that is smaller than the unit disc. -/
theorem IsRoundDrawing.norm_lt (h : IsRoundDrawing T v ρ S) (hY : Y.2 = 0) (hz : z ∈ S) :
    ‖z‖ < 3 / 4 := by
  have h1 := abs_lt.1 (h.isDrawing.abs_re_lt z hz)
  have h2 : -1 / 2 < z.im := not_le.1 fun h2 => notMem_empty _ ((h.isDrawing.below z h2).1 hz)
  have h3 : z.im < 1 / 2 := not_le.1 fun h3 => by
    obtain ⟨j, hj, -⟩ := (h.isDrawing.above z h3).1 hz
    rw [hY] at hj
    exact Nat.not_lt_zero j hj
  rw [← sq_lt_sq₀ (norm_nonneg z) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- Outside the open discs about the vertices the drawing of a closed picture consists of the
strings of its tangle. -/
theorem IsCutOut.mem_image_support_iff (h : IsCutOut T e v ρ S R) (hY : Y.2 = 0) {q : OnePoint ℂ}
    (hq : ∀ i, q ∉ OnePoint.some '' ball (v i) (ρ i)) :
    q ∈ OnePoint.some '' R.diagram.curves.support ↔ q ∈ OnePoint.some '' S := by
  rw [h.support_eq]
  refine ⟨fun h1 => image_mono inter_subset_left h1, ?_⟩
  rintro ⟨z, hz, rfl⟩
  refine mem_image_of_mem _ ⟨hz, mem_closedBall_zero_iff.2 (by linarith [h.norm_lt hY hz]),
    fun h1 => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  exact hq i (mem_image_of_mem _ hi)

/-- **A homeomorphism of the sphere that carries the tangle of one closed picture onto the tangle of
another one** carries the drawings onto each other. On the discs it has to be a diffeomorphism. -/
theorem IsCutOut.isSphereDiscMap (h : IsCutOut T e v ρ S R) (h' : IsCutOut T' e' v' ρ' S' R')
    (hY : Y.2 = 0) (hY' : Y'.2 = 0)
    (hs : Φ '' (OnePoint.some '' R.diagram.curves.support) =
      OnePoint.some '' R'.diagram.curves.support)
    (hd : ∀ (i : ι) (j : Fin (R.diagram.n + 1)) (j' : Fin (R'.diagram.n + 1)), (j : ℕ) = e i + 1 →
      (j' : ℕ) = e' i + 1 →
        Φ '' (OnePoint.some '' R.diagram.disc j) = OnePoint.some '' R'.diagram.disc j' ∧
          Φ '' (OnePoint.some '' R.star j) = OnePoint.some '' R'.star j' ∧
            ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ ∀ z ∈ R.diagram.disc j, Φ z = φ z) :
    IsSphereDiscMap v ρ S v' ρ' S' Φ := by
  have hlt : ∀ i, (e i : ℕ) + 1 < R.diagram.n + 1 := fun i => by
    rw [h.card_eq]
    exact Nat.succ_lt_succ (e i).2
  have hlt' : ∀ i, (e' i : ℕ) + 1 < R'.diagram.n + 1 := fun i => by
    rw [h'.card_eq]
    exact Nat.succ_lt_succ (e' i).2
  have hdisc : ∀ i, Φ '' (OnePoint.some '' closedBall (v i) (ρ i)) =
      OnePoint.some '' closedBall (v' i) (ρ' i) := fun i => by
    rw [← h.disc_eq i ⟨_, hlt i⟩ rfl, ← h'.disc_eq i ⟨_, hlt' i⟩ rfl]
    exact (hd i _ _ rfl rfl).1
  have hball : ∀ i, Φ '' (OnePoint.some '' ball (v i) (ρ i)) =
      OnePoint.some '' ball (v' i) (ρ' i) := fun i => by
    rw [← interior_closedBall _ (h.pos i).ne', ← interior_closedBall _ (h'.pos i).ne',
      ← interior_image_some, Φ.image_interior, hdisc, interior_image_some]
  -- a plane diffeomorphism with the values of `Φ` on a disc
  have hφ : ∀ i, ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ (∀ z ∈ closedBall (v i) (ρ i), Φ z = φ z) ∧
      φ '' R.diagram.disc ⟨_, hlt i⟩ = R'.diagram.disc ⟨_, hlt' i⟩ ∧
      φ '' ↑(R.diagram.marks ⟨_, hlt i⟩) = ↑(R'.diagram.marks ⟨_, hlt' i⟩) ∧
      φ '' R.star ⟨_, hlt i⟩ = R'.star ⟨_, hlt' i⟩ := fun i => by
    obtain ⟨h1, h2, φ, hφ, h3⟩ := hd i ⟨_, hlt i⟩ ⟨_, hlt' i⟩ rfl rfl
    have key : ∀ {A A' : Set ℂ}, A ⊆ R.diagram.disc ⟨_, hlt i⟩ →
        Φ '' (OnePoint.some '' A) = OnePoint.some '' A' → φ '' A = A' := by
      intro A A' hA h4
      refine OnePoint.coe_injective.image_injective ?_
      rw [← h4, image_image, image_image]
      exact image_congr fun z hz => (h3 z (hA hz)).symm
    refine ⟨φ, hφ, fun z hz => h3 z ((h.disc_eq i ⟨_, hlt i⟩ rfl).ge hz), key subset_rfl h1,
      key (fun z hz => ?_) ?_, key (fun z hz => ?_) h2⟩
    · exact image_mono sphere_subset_closedBall (R.diagram.marks_sub _ hz)
    · rw [coe_marks, coe_marks, IsSameDisc.image_sphere (h.pos i) (h.disc_eq i _ rfl),
        IsSameDisc.image_sphere (h'.pos i) (h'.disc_eq i _ rfl), image_inter OnePoint.coe_injective,
        image_inter Φ.injective, hs, image_some_sphere (h.pos i) (h'.pos i) (hdisc i),
        image_inter OnePoint.coe_injective]
    · exact image_mono sphere_subset_closedBall (star_eq R hz).1.1
  refine ⟨hdisc, fun q hq => ?_, fun i z hz hzS => ?_, fun i z hz hzS => ?_⟩
  · rw [← h.mem_image_support_iff hY hq, ← h'.mem_image_support_iff hY' fun i hi => hq i ?_, ← hs,
      Φ.injective.mem_set_image]
    rwa [← hball, Φ.injective.mem_set_image] at hi
  · obtain ⟨φ, hφ, h1, h2, h3, h4⟩ := hφ i
    have h5 := (IsSameDisc.mem_sphere_iff (h.pos i) (c := v i)).2 hz
    rw [h1 _ (sphere_subset_closedBall h5)]
    refine congrArg _ ((h.isSameDisc h' rfl rfl).apply_mark hφ h2 h3 h4 ?_)
    rw [← Finset.mem_coe, h.marks_eq rfl]
    exact ⟨hzS, h5⟩
  · obtain ⟨φ, hφ, h1, h2, h3, h4⟩ := hφ i
    have h5 := (IsSameDisc.mem_sphere_iff (h.pos i) (c := v i)).2 hz
    rw [h1 _ (sphere_subset_closedBall h5)]
    have h6 := (h.isSameDisc h' rfl rfl).apply_gap hφ h2 h3 h4 hz (by
      rw [← Finset.mem_coe, h.marks_eq rfl]
      exact fun h => hzS h.1)
    rw [h'.marks_eq rfl, sdiff_inter_self_eq_sdiff] at h6
    exact mem_image_of_mem _ h6

/-- Outside the unit disc a closed picture has the shading of the far left. -/
theorem IsRoundDrawing.isShadedAt_iff_of_one_le (h : IsRoundDrawing T v ρ S) (hY : Y.2 = 0)
    (hz : 1 ≤ ‖z‖) : IsShadedAt Y.1 S z ↔ Y.1 = true := by
  have h1 : ∀ {w : ℂ}, 1 ≤ ‖w‖ → w ∈ (closedBall (0 : ℂ) (3 / 4))ᶜ := fun hw h1 => by
    linarith [mem_closedBall_zero_iff.1 h1]
  have h2 : Disjoint (closedBall (0 : ℂ) (3 / 4))ᶜ S := disjoint_compl_left.mono_right fun w hw =>
    mem_closedBall_zero_iff.2 (h.norm_lt hY hw).le
  rw [h.isDrawing.isShadedAt_iff (valid_iff.1 T.valid).2 h2
    ((Jordan.isPreconnected_compl_closedBall _ _).subset_connectedComponentIn (h1 hz) subset_rfl
      (h1 (w := -Complex.I) (by simp))), h.isDrawing.isShadedAt_of_im_lt (by norm_num)]

/-- If the regions on the left of the discs are white, the stars are the distinguished intervals. -/
theorem IsCutOut.ofPlanarTangle (h : IsCutOut T e v ρ S R) (hY : Y.2 = 0)
    (hX : ∀ i, (X i).1 = false) :
    ShadedTangle.IsCutOut T e v ρ S (ShadedTangle.ofPlanarTangle R) where
  toIsDiagramCutOut := h.toIsDiagramCutOut
  outer_interval := by
    have h0 : R.diagram.colour 0 = 0 := by
      have h1 := R.diagram.card_marks 0
      rw [← ncard_coe_finset, h.outer_marks_eq, h.ncard_inter_unit_sphere, hY] at h1
      omega
    have h1 : (ShadedTangle.ofPlanarTangle R).interval 0 = R.diagram.chart 0 '' sphere 0 1 :=
      if_pos h0
    rw [h1, IsSameDisc.image_sphere one_pos (disc_zero _)]
    simp
  interval i j hj := by
    have hl : v i - ρ i * Complex.I ∈ sphere (v i) (ρ i) := by simp [abs_of_pos (h.pos i)]
    obtain ⟨h1, h2⟩ := Checks.ShadedTangle.white_disc h (hX i) hj
    by_cases h0 : R.diagram.colour j = 0
    · have h3 : (ShadedTangle.ofPlanarTangle R).interval j = R.diagram.chart j '' sphere 0 1 :=
        if_pos h0
      rwa [h3, IsSameDisc.image_sphere (h.pos i) (h.disc_eq i j hj)]
    · have h3 : (ShadedTangle.ofPlanarTangle R).interval j = R.star j := if_neg h0
      rw [h3, Checks.ShadedTangle.star_eq_lowest (h.pos i) (h.disc_eq i j hj) h1 (h2 h0)]
      refine mem_connectedComponentIn ⟨hl, fun h3 => ?_⟩
      have h4 := h1 _ h3
      simp at h4
      linarith [h.pos i]

/-- The tangles of a closed picture are diffeomorphic to those that are cut out of its drawings. -/
theorem exists_isTangleMap (hY : Y.2 = 0) (hX : ∀ i, (X i).1 = false)
    (h : (ShadedTangle.ofPlanarTangle R).IsTangleOf T e) :
    ∃ v ρ S R' φ, IsCutOut T e v ρ S R' ∧ IsTangleMap R' R φ := by
  obtain ⟨R', v, ρ, S, hR'⟩ := exists_isTangleOf T e
  obtain ⟨φ, hφ⟩ := ShadedTangle.ofPlanarTangle_diffeomorphic_iff.1
    ((ShadedTangle.IsTangleOf.isotopic_iff ⟨v, ρ, S, _, hR'.ofPlanarTangle hY hX, .refl _⟩ h).1
      (.refl T))
  exact ⟨v, ρ, S, R', φ, hR', hφ⟩

/-- The black part of the sphere for the tangle of a closed picture. -/
theorem IsTangleMap.toSphere_mem_sphereBlack_iff {φ : ℂ ≃ₜ ℂ} (hφ : IsTangleMap R R' φ)
    (h : IsCutOut T e v ρ S R) (h' : (ShadedTangle.ofPlanarTangle R').IsTangleOf T e)
    (hY : Y.2 = 0) (hzS : z ∉ S) (hzd : ∀ i, z ∉ closedBall (v i) (ρ i)) :
    toSphere (φ z) ∈ R'.sphereBlack ↔ IsShadedAt Y.1 S z := by
  have hB : φ '' ball 0 1 = ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero, φ.image_interior, hφ.2.1]
  have h1 := h'.colour_zero
  have h2 : R'.IsOuterBlack ↔ Y.1 = true := by
    rw [Checks.LabelledTangle.isOuterBlack_iff ((congrArg Prod.snd h1).trans hY), h1]
  simp only [PlanarTangle.sphereBlack, mem_union, toSphere_injective.mem_set_image, mem_ofPred_eq]
  rw [← hφ.2.2.2.2.2, ← hB, φ.injective.mem_set_image, φ.injective.mem_set_image, h2,
    mem_ball_zero_iff]
  by_cases hz : ‖z‖ < 1
  · rw [h.mem_black z]
    · exact or_iff_left fun h3 => h3.2 hz
    · rw [h.toIsDiagramCutOut.complement_eq]
      exact ⟨mem_ball_zero_iff.2 hz, fun h3 => h3.elim hzS fun h3 => (mem_iUnion.1 h3).elim hzd⟩
  · rw [h.isShadedAt_iff_of_one_le hY (not_lt.1 hz), and_iff_left hz]
    exact or_iff_right fun h3 => hz (mem_ball_zero_iff.1 (R.black_sub h3).1)

open scoped Manifold in
/-- **Closed pictures whose tangles are isotopic on the sphere** are isotopic when some strands of
the first one are led around. The shadings tell the parity of their number. -/
theorem exists_isoIn_of_isCarried {L : ℕ → Type u} {P P' : LabelledPlanarTangle L}
    {σ : Fin P.diagram.n ≃ Fin P'.diagram.n} {F : Published2.AmbientIsotopy (𝓡 2) TwoSphere}
    (hF : P.IsCarried P' (F.stage 1) σ) (hX : ∀ i, (X i).1 = false) {s s' : Bool}
    {T : Picture X (s, 0)} {T' : Picture X (s', 0)} {e : ι ≃ Fin P.diagram.n}
    (hT : (ShadedTangle.ofPlanarTangle P.toPlanarTangle).IsTangleOf T e)
    (hT' : (ShadedTangle.ofPlanarTangle P'.toPlanarTangle).IsTangleOf T' (e.trans σ)) :
    ∃ u₁ u₂ a j, T.word = u₁ ++ u₂ ∧ Runs X 0 u₁ a ∧ Runs X a u₂ 0 ∧ j ≤ a ∧ s' = shade s j ∧
      IsoIn X 0 0 (turnBy j u₁ ++ turnBy j u₂) T'.word := by
  obtain ⟨v, ρ, S, R, φ, h, hφ⟩ := exists_isTangleMap rfl hX hT
  obtain ⟨v', ρ', S', R', φ', h', hφ'⟩ := exists_isTangleMap rfl hX hT'
  -- the map between the two drawings
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ q,
      sphereEquiv (φ'.onePointCongr (Φ q)) =
        F.stage 1 (sphereEquiv (φ.onePointCongr q)) :=
    ⟨φ.onePointCongr.trans (sphereEquiv.trans ((F.stage 1).toHomeomorph.trans
      (sphereEquiv.symm.trans φ'.onePointCongr.symm))), fun q => by
        simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
        rfl⟩
  have hcoe : ∀ {q : OnePoint ℂ} {z z' : ℂ}, q = z → (Φ q = z' ↔
      F.stage 1 (toSphere (φ z)) = toSphere (φ' z')) := by
    rintro q z z' rfl
    rw [← φ'.onePointCongr.injective.eq_iff, ← sphereEquiv.injective.eq_iff, hΦ]
    rfl
  have key : ∀ {A A' B B' : Set ℂ}, φ '' A = B → φ' '' A' = B' →
      F.stage 1 '' (toSphere '' B) = toSphere '' B' →
        Φ '' (OnePoint.some '' A) = OnePoint.some '' A' := by
    rintro A A' _ _ rfl rfl hB
    refine (φ'.onePointCongr.trans sphereEquiv).injective.image_injective ?_
    simp only [image_image, Homeomorph.trans_apply, hΦ] at hB ⊢
    exact hB
  have hmap : IsSphereDiscMap v ρ S v' ρ' S' Φ := by
    refine h.isSphereDiscMap h' rfl rfl (key hφ.2.2.2.2.1 hφ'.2.2.2.2.1 hF.1)
      fun i j j' hj hj' => ?_
    have h1 := hφ.2.2.2.1 j (e i).succ hj
    have h2 := hφ'.2.2.2.1 j' (σ (e i)).succ hj'
    obtain ⟨ξ, hξ, hξF⟩ := exists_isOrientedDiffeo_eqOn (F := F) (t := 1)
      (P.diagram.chart_diffeo (e i).succ) fun z hz => by
        have h3 := (hF.2.2 (e i)).1.le (mem_image_of_mem _ (mem_image_of_mem toSphere hz))
        exact range_toSphere.le (image_subset_range _ _ h3)
    refine ⟨key h1.1 h2.1 (hF.2.2 _).1, key h1.2.2.2 h2.2.2.2 (hF.2.2 _).2.1,
      φ.trans (ξ.trans φ'.symm), ?_, fun z hz => (hcoe rfl).2 ?_⟩
    · rw [isOrientedDiffeo_iff] at hξ ⊢
      exact (isOrientedDiffeo_iff.1 hφ.1).trans (hξ.trans (isOrientedDiffeo_iff.1 hφ'.1).symm)
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, φ'.apply_symm_apply]
      exact (hξF (φ z) (h1.1.le (mem_image_of_mem φ hz))).symm
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hmap.exists_isSphereMap h.toIsRoundDrawing h'.toIsRoundDrawing
  have hends : ends (2 * 0) = ∅ := eq_empty_of_forall_notMem fun x ⟨k, hk, _⟩ =>
    Nat.not_lt_zero k hk
  have hD := h.isDrawing
  have hD' := h'.isDrawing
  simp only [hends] at hD hD'
  -- a point `q` that goes to the outer region of the second drawing
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  obtain ⟨q, q', hq, hq', hqz⟩ := exists_apply_coe Ψ 1
    ((finite_lt_nat T.word.length).image fun k => (z k).im)
  have hqz' : ∀ k < T.word.length, (z k).im ≠ q.im := fun k hk h3 => hqz ⟨k, hk, h3⟩
  obtain ⟨u₁, u₂, a, hu, -, h1, h2, hj, hiso⟩ := hΨ.exists_isoIn hD hz hD' T.nodup T'.nodup
    (fun i => iff_of_true (T.mem i) (T'.mem i)) hq hqz' (by linarith)
  refine ⟨u₁, u₂, a, _, hu, h1, h2, hj, ?_, hiso⟩
  -- the shading at the point `q`
  have hq1 : 1 < ‖q'‖ := hq'.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm q'))
  have hS' : q' ∉ S' := fun h3 => by linarith [h'.norm_lt rfl h3]
  have hqS : q ∉ S := fun h3 => by
    have h4 := (hΨ.mem_iff _).2 (mem_image_of_mem _ h3)
    rw [hq, OnePoint.coe_injective.mem_set_image] at h4
    exact hS' h4
  have hd' : ∀ i, q' ∉ closedBall (v' i) (ρ' i) := fun i hi => hq1.not_gt (mem_ball_zero_iff.1
    (h'.subset_ball i (closedBall_subset_closedBall (by linarith [h'.pos i]) hi)))
  have hd : ∀ {p : OnePoint ℂ}, Φ p = q' → ∀ i, p ∉ OnePoint.some '' closedBall (v i) (ρ i) :=
    fun hp i hi => by
      have h3 := mem_image_of_mem Φ hi
      rw [hmap.image_disc, hp, OnePoint.coe_injective.mem_set_image] at h3
      exact hd' i h3
  have hΦq : Φ q = q' := by
    have h3 := hΨΦ (Φ.symm q') fun i hi =>
      hd (Φ.apply_symm_apply _) i (image_mono ball_subset_closedBall hi)
    rw [Φ.apply_symm_apply, ← hq] at h3
    rw [← Ψ.injective h3, Φ.apply_symm_apply, hq]
  rw [Bool.eq_iff_iff, ← h'.isShadedAt_iff_of_one_le rfl hq1.le,
    ← hφ'.toSphere_mem_sphereBlack_iff h' hT' rfl hS' hd', ← (hcoe rfl).1 hΦq, ← hF.2.1,
    (EquivLike.injective (F.stage 1)).mem_set_image, hφ.toSphere_mem_sphereBlack_iff h hT rfl hqS
      fun i hi => hd hΦq i (mem_image_of_mem _ hi)]
  exact hD.isShadedAt_iff_of_regular hqS fun a ha => hz.regular _ ha fun k hk h3 =>
    hqz' k hk (by rw [← h3])

end FurtherNotions.PlanarIsotopy
