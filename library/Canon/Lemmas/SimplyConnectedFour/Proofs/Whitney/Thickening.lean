/-
The parts of the Whitney discs beyond the balls, thickened in the exterior.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Shrink
import Canon.Lemmas.DiscEmbedding.SubdomainDisc
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Exterior

/-!
# Discs in the exterior

Over a small disc of normal directions the part of a model beyond the ball is the product of the
disc of radius one with that small disc.  For a small size of the balls and smaller tubes these
products go into the exterior, their circles to the spheres, and they are normal thickenings of
generic immersions of the disc.

## Main definitions

* `SimplyConnectedFour.beyondTube`: the tube beyond the ball.
* `SimplyConnectedFour.IsSmallSize`: a size of balls and tubes for which all of them are apart.

## Main results

* `SimplyConnectedFour.eventually_exists_isSmallSize`: small sizes exist.
* `SimplyConnectedFour.IsSmallSize.exists_thickenedDisc`: the discs in the exterior.
-/

open Set Function Filter Topology Metric Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The plane as the complex numbers. -/
private abbrev toC : P₂ ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-! ### The tube beyond a ball -/

/-- The part beyond the ball over a disc of radius `r` of normal directions, parametrised by the
product of the disc and the plane. -/
def beyondTube (δ r : ℝ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℂ × ℂ :=
  beyondWedge δ (Complex.orthonormalBasisOneI.repr.symm q.1,
    Complex.orthonormalBasisOneI.repr.symm (r • OpenPartialHomeomorph.univUnitBall q.2))

variable {δ r : ℝ}

/-- The normal coordinate is in the small disc. -/
theorem norm_beyondTube_snd_lt (hr : 0 < r) (q : P₂ × P₂) : ‖(beyondTube δ r q).2‖ < r := by
  have h := mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ q.2) :
    OpenPartialHomeomorph.univUnitBall q.2 ∈ ball (0 : P₂) 1)
  simp only [beyondTube, beyondWedge, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr h

/-- The core of the tube. -/
theorem beyondTube_zero (δ r : ℝ) (w : P₂) :
    beyondTube δ r (w, 0) = (discPoint (beyondRadius δ 0 • toC w), 0) := by
  simp [beyondTube, beyondWedge]

/-- The tube is one to one. -/
theorem injective_beyondTube (hδ : 0 < δ) (hδ1 : δ < 1) (hr : r ≠ 0) :
    Injective (beyondTube δ r) := fun p q h => by
  have h' := injective_beyondWedge hδ hδ1 h
  exact Prod.ext (toC.injective (congrArg Prod.fst h'))
    (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
      (smul_right_injective P₂ hr (toC.injective (congrArg Prod.snd h'))))

/-- The disc of radius one is the part beyond the ball: over the open disc off the closed ball,
over the circle on the sphere. -/
theorem beyondTube_excess (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) (hrδ : r ≤ δ / 2)
    {q : P₂ × P₂} (hq : ‖q.1‖ ≤ 1) :
    beyondTube δ r q ∉ wedge δ ∧
      (beyondTube δ r q ∈ closedWedge δ ↔ ‖q.1‖ = 1) ∧
        δ / 2 ≤ discHeight (beyondTube δ r q).1 := by
  have hy := (norm_beyondTube_snd_lt hr q (δ := δ)).trans_le hrδ
  obtain ⟨h1, h2⟩ := upperHeight_le_discHeight_iff hδ hδ1 (toC q.1, (beyondTube δ r q).2)
  change (upperHeight δ (beyondTube δ r q).2 ≤ discHeight (beyondTube δ r q).1 ↔ _) at h1
  change (discHeight (beyondTube δ r q).1 = upperHeight δ (beyondTube δ r q).2 ↔ _) at h2
  rw [LinearIsometryEquiv.norm_map] at h1 h2
  have he := sq_add_sub_eq hy (discHeight (beyondTube δ r q).1)
  have hlo := lowerHeight_lt_upperHeight hy
  have hle := h1.2 hq
  have hhalf := (upperHeight_mem hδ.le (beyondTube δ r q).2).1
  refine ⟨fun hw => ?_, ⟨fun hw => ?_, fun h => ?_⟩, hhalf.trans hle⟩
  · nlinarith [hw.2]
  · refine h2.1 (le_antisymm (not_lt.1 fun hlt => ?_) hle)
    nlinarith [hw.2, mul_pos (sub_pos.2 hlt) (sub_pos.2 (hlo.trans hlt))]
  · refine ⟨whitneyInterior_subset (discPoint_mem _), sub_nonpos.1 (he.trans_le ?_)⟩
    rw [h2.2 h, sub_self, zero_mul]

/-- The tube is smooth. -/
theorem contDiffAt_beyondTube (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) (hrδ : r ≤ δ / 2)
    (q : P₂ × P₂) : ContDiffAt ℝ ∞ (beyondTube δ r) q :=
  (contDiffAt_beyondWedge hδ hδ1 (p := (toC q.1, toC (r • OpenPartialHomeomorph.univUnitBall q.2)))
    ((norm_beyondTube_snd_lt hr q (δ := δ)).trans_le hrδ :)).comp q
    ((toC.contDiff.comp contDiff_fst).prodMk (toC.contDiff.comp
      ((OpenPartialHomeomorph.contDiff_univUnitBall.comp contDiff_snd).const_smul r))).contDiffAt

/-- The tube has injective differential. -/
theorem injective_fderiv_beyondTube (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) (hrδ : r ≤ δ / 2)
    (q : P₂ × P₂) : Injective (fderiv ℝ (beyondTube δ r) q) := by
  let σ : P₂ → P₂ := fun v => r • OpenPartialHomeomorph.univUnitBall ((1 : ℝ) • v)
  have hσ : ContDiff ℝ ∞ σ :=
    (OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_id.const_smul _)).const_smul _
  let L : P₂ × P₂ →L[ℝ] ℂ × ℂ :=
    ((toC.toContinuousLinearEquiv : P₂ →L[ℝ] ℂ)).prodMap
      ((toC.toContinuousLinearEquiv : P₂ →L[ℝ] ℂ))
  have he : beyondTube δ r = beyondWedge δ ∘ L ∘ Prod.map id σ := funext fun p => by
    show _ = beyondWedge δ (toC p.1, toC (σ p.2))
    simp only [σ, one_smul]
    rfl
  have hy := (norm_beyondTube_snd_lt hr q (δ := δ)).trans_le hrδ
  have hLq : L (Prod.map id σ q) =
      (toC q.1, toC (r • OpenPartialHomeomorph.univUnitBall q.2)) := by
    show (toC q.1, toC (σ q.2)) = _
    simp only [σ, one_smul]
  obtain ⟨e, he'⟩ : ∃ e : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ),
      ∀ u, fderiv ℝ (beyondWedge δ) (L (Prod.map id σ q)) u = e u := by
    have hl := isLocalDiffeomorphAt_beyondWedge hδ hδ1 (p := L (Prod.map id σ q))
      (hLq ▸ (hy :))
    exact ⟨hl.mfderivToContinuousLinearEquiv (by simp), fun u => by
      rw [← mfderiv_eq_fderiv]; exact rfl⟩
  have hpm : HasFDerivAt (Prod.map id σ)
      ((ContinuousLinearMap.id ℝ P₂).prodMap (fderiv ℝ σ q.2)) q :=
    (hasFDerivAt_id q.1).prodMap q ((hσ.differentiable (by simp)) q.2).hasFDerivAt
  have hbw : DifferentiableAt ℝ (beyondWedge δ) (L (Prod.map id σ q)) :=
    (contDiffAt_beyondWedge hδ hδ1 (hLq ▸ (hy :))).differentiableAt (by simp)
  rw [he, (hbw.hasFDerivAt.comp q (L.hasFDerivAt.comp q hpm)).fderiv]
  intro u v huv
  simp only [ContinuousLinearMap.comp_apply, he'] at huv
  have h := e.injective huv
  simp only [L] at h
  exact Prod.ext (toC.injective (congrArg Prod.fst h))
    ((DiscEmbedding.bijective_fderiv_smul_univUnitBall hr.ne' one_ne_zero q.2).1
      (toC.injective (congrArg Prod.snd h)))

/-- The tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_beyondTube (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r)
    (hrδ : r ≤ δ / 2) (q : P₂ × P₂) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P₂ × P₂) 𝓘(ℝ, ℂ × ℂ) ∞ (beyondTube δ r) q := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun p => (contDiffAt_beyondTube hδ hδ1 hr hrδ p).contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨injective_fderiv_beyondTube hδ hδ1 hr hrδ q,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (beyondTube δ r) q : P₂ × P₂ →ₗ[ℝ] ℂ × ℂ))
      (by simp [Complex.finrank_real_complex])).1 (injective_fderiv_beyondTube hδ hδ1 hr hrδ q)⟩

/-! ### Small sizes -/

variable {X : ClosedFour} {S : Set X.carrier} {κ : Type} {F G : κ → SphereModel → X.carrier}
  {Φ : κ → ℂ × ℂ → X.carrier} {U N : κ → Set (ℂ × ℂ)}

/-- A size `δ` of balls and `r` of tubes: the closed balls are near the frontiers, the tubes
beyond are in the models, and their images meet those of the closed balls only as they must. -/
structure IsSmallSize (Φ : κ → ℂ × ℂ → X.carrier) (U N : κ → Set (ℂ × ℂ)) (δ r : ℝ) : Prop where
  pos : 0 < δ
  lt_one : δ < 1
  closedWedge_subset : ∀ k, closedWedge δ ⊆ U k
  tube_pos : 0 < r
  tube_le : r ≤ δ / 2
  mem : ∀ k, ∀ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), ‖q.1‖ ≤ 1 →
    beyondTube δ r q ∈ N k \ (sheet ∪ sheet')
  eq_of_apply_eq : ∀ k, ∀ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), ‖q.1‖ ≤ 1 →
    ∀ l, ∀ z ∈ closedWedge δ, Φ k (beyondTube δ r q) = Φ l z → l = k ∧ z = beyondTube δ r q

/-- **Small sizes exist.** -/
theorem eventually_exists_isSmallSize [Finite κ]
    (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k))
    (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ r, IsSmallSize Φ U N δ r := by
  choose δ₀ hδ₀ hlow using fun k => exists_low_subset (hΦ k).isOpen_nhd (hΦ k).edge_subset
  have hW : ∀ k, IsOpen (N k \ (sheet ∪ sheet')) := fun k => (hΦ k).isOpen.sdiff isClosed_sheets
  -- thin tubes over the discs above a height
  have hthin : ∀ (k : κ) (a : ℝ), 0 < a → ∃ ε > 0,
      {x : ℂ | x ∈ whitneyDisc ∧ a ≤ discHeight x} ×ˢ closedBall (0 : ℂ) ε ⊆
        N k \ (sheet ∪ sheet') ∧ IsCompact {x : ℂ | x ∈ whitneyDisc ∧ a ≤ discHeight x} := by
    intro k a ha
    have hK : IsCompact {x : ℂ | x ∈ whitneyDisc ∧ a ≤ discHeight x} :=
      DiscEmbedding.isCompact_whitneyDisc.of_isClosed_subset
        (continuousOn_discHeight.preimage_isClosed_of_isClosed
          DiscEmbedding.isCompact_whitneyDisc.isClosed isClosed_Ici) fun x hx => hx.1
    have hsub : {x : ℂ | x ∈ whitneyDisc ∧ a ≤ discHeight x} ×ˢ ({0} : Set ℂ) ⊆
        N k \ (sheet ∪ sheet') := by
      rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
      exact ⟨(hΦ k).disc_subset ⟨hx.1, rfl⟩,
        notMem_sheets (discHeight_pos_iff.1 (ha.trans_le hx.2))⟩
    obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ :=
      generalized_tube_lemma hK isCompact_singleton (hW k) hsub
    obtain ⟨ε, hε, hεv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (h0v rfl))
    exact ⟨ε, hε, (prod_mono hKu hεv).trans huv, hK⟩
  choose ε hε hεsub hεK using fun k => hthin k (δ₀ k) (hδ₀ k)
  -- the tubes high above the frontiers
  let C : Set X.carrier :=
    ⋃ k, Φ k '' ({x : ℂ | x ∈ whitneyDisc ∧ δ₀ k ≤ discHeight x} ×ˢ closedBall (0 : ℂ) (ε k))
  have hC : IsCompact C := isCompact_iUnion fun k =>
    ((hεK k).prod (isCompact_closedBall _ _)).image_of_continuousOn fun z hz =>
      ((hΦ k).isLocalDiffeomorphAt z
        (hεsub k hz).1).contMDiffAt.continuousAt.continuousWithinAt
  have hCS : C ⊆ S := by
    refine iUnion_subset fun k => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ((hΦ k).mem_iff z (hεsub k hz).1).2 (hεsub k hz).2
  filter_upwards [eventually_closedWedge_subset hΦ,
    eventually_disjoint_closedWedge hΦ hC hCS] with δ ⟨hδ, hδ1, hcap⟩ hmiss
  choose ε' hε' hε'sub hε'K using fun k => hthin k (δ / 2) (half_pos hδ)
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, (r ≤ δ / 2 ∧ ∀ k, r ≤ δ₀ k ∧ r ≤ ε k ∧ r ≤ ε' k) ∧ 0 < r :=
    ((((eventually_le_nhds (half_pos hδ)).and (eventually_all.2 fun k =>
      (eventually_le_nhds (hδ₀ k)).and
        ((eventually_le_nhds (hε k)).and (eventually_le_nhds (hε' k))))).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨hrδ, hr⟩ := hr
  have hmem : ∀ k, ∀ q : P₂ × P₂, ‖q.1‖ ≤ 1 → beyondTube δ r q ∈ N k \ (sheet ∪ sheet') :=
    fun k q hq => hε'sub k ⟨⟨whitneyInterior_subset (discPoint_mem _),
      (beyondTube_excess hδ hδ1 hr0 hrδ hq).2.2⟩, mem_closedBall_zero_iff.2
        ((norm_beyondTube_snd_lt hr0 q).le.trans (hr k).2.2)⟩
  refine ⟨r, hδ, hδ1, hcap, hr0, hrδ, hmem, fun k q hq l z hz he => ?_⟩
  have hzD : (beyondTube δ r q).1 ∈ whitneyDisc := whitneyInterior_subset (discPoint_mem _)
  have hy := (norm_beyondTube_snd_lt hr0 q (δ := δ)).le
  rcases le_total (discHeight (beyondTube δ r q).1) (δ₀ k) with hh | hh
  · have hU := hlow k ⟨hzD, hh, hy.trans (hr k).1⟩
    obtain rfl : l = k := by_contra fun hlk =>
      disjoint_left.1 (hdisj hlk) ⟨z, hcap l hz, he.symm⟩ ⟨_, hU, rfl⟩
    exact ⟨rfl, (hΦ l).injOn (hcap l hz) hU he.symm⟩
  · exact absurd ⟨z, hz, he.symm⟩ (disjoint_left.1 (hmiss l)
      (mem_iUnion.2 ⟨k, _, ⟨⟨hzD, hh⟩, mem_closedBall_zero_iff.2 (hy.trans (hr k).2.1)⟩, rfl⟩))

namespace IsSmallSize

/-- The tubes go into the exterior. -/
theorem apply_mem_exterior (h : IsSmallSize Φ U N δ r)
    (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k)) (k : κ) {q : P₂ × P₂}
    (hq : ‖q.1‖ ≤ 1) : Φ k (beyondTube δ r q) ∈ exterior S Φ δ := by
  refine ⟨((hΦ k).mem_iff _ (h.mem k q hq).1).2 (h.mem k q hq).2, fun hb => ?_⟩
  obtain ⟨l, z, hz, hzq⟩ := mem_iUnion.1 hb
  obtain ⟨-, rfl⟩ := h.eq_of_apply_eq k q hq l z (wedge_subset_closedWedge δ hz) hzq.symm
  exact (beyondTube_excess h.pos h.lt_one h.tube_pos h.tube_le hq).1 hz

/-- Exactly their circles go to the spheres. -/
theorem apply_mem_spheres_iff (h : IsSmallSize Φ U N δ r) (k : κ) {q : P₂ × P₂}
    (hq : ‖q.1‖ ≤ 1) :
    Φ k (beyondTube δ r q) ∈ ⋃ l, Φ l '' (closedWedge δ \ wedge δ) ↔ ‖q.1‖ = 1 := by
  obtain ⟨h1, h2, -⟩ := beyondTube_excess h.pos h.lt_one h.tube_pos h.tube_le hq
  refine ⟨fun hb => ?_, fun he => mem_iUnion.2 ⟨k, _, ⟨h2.2 he, h1⟩, rfl⟩⟩
  obtain ⟨l, z, hz, hzq⟩ := mem_iUnion.1 hb
  obtain ⟨-, rfl⟩ := h.eq_of_apply_eq k q hq l z hz.1 hzq.symm
  exact h2.1 hz.1

/-- The circles are apart and embedded. -/
theorem eq_of_circle_eq (h : IsSmallSize Φ U N δ r) {k l : κ} {p q : P₂ × P₂}
    (hp : ‖p.1‖ = 1) (hq : ‖q.1‖ = 1)
    (he : Φ k (beyondTube δ r p) = Φ l (beyondTube δ r q)) : k = l ∧ p = q := by
  obtain ⟨hlk, hqp⟩ := h.eq_of_apply_eq k p hp.le l _
    ((beyondTube_excess h.pos h.lt_one h.tube_pos h.tube_le hq.le).2.1.2 hq) he
  exact ⟨hlk.symm, (injective_beyondTube h.pos h.lt_one h.tube_pos.ne' hqp).symm⟩

variable [ChartedSpace (EuclideanHalfSpace 4) ↥(exterior S Φ δ)]
  [IsManifold (𝓡∂ 4) ∞ ↥(exterior S Φ δ)]

/-- **A disc in the exterior.** The tube is a normal thickening of a generic disc, provided the
exterior is a manifold with boundary the spheres, immersed by the inclusion. -/
theorem exists_thickenedDisc (h : IsSmallSize Φ U N δ r)
    (hΦ : ∀ k, IsGenericModel S (F k) (G k) (Φ k) (U k) (N k))
    (hval : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val : ↥(exterior S Φ δ) → X.carrier))
    (hbij : ∀ x, Bijective
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : ↥(exterior S Φ δ) → X.carrier) x))
    (hbd : ∀ x : ↥(exterior S Φ δ), (𝓡∂ 4).IsBoundaryPoint x ↔
      (x : X.carrier) ∈ ⋃ l, Φ l '' (closedWedge δ \ wedge δ))
    (hlift : ∀ {E' H' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
      {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
      {f : Y → ↥(exterior S Φ δ)} {s : Set Y} {y : Y},
      ContMDiffWithinAt J (𝓡∂ 4) ∞ (Subtype.val ∘ f) s y → ContMDiffWithinAt J (𝓡∂ 4) ∞ f s y)
    (k : κ) :
    ∃ T : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ↥(exterior S Φ δ),
      Manifold.IsGenericDiscImmersion (fun w => T (w, 0)) ∧
      Manifold.IsNormalThickening (fun w => T (w, 0)) T ∧
      ∀ q, ‖q.1‖ ≤ 1 → (T q : X.carrier) = Φ k (beyondTube δ r q) := by
  classical
  have hF := fun k => (hΦ k).toIsFullModel
  have hm : ∀ q : P₂ × P₂, ‖q.1‖ ≤ 1 → Φ k (beyondTube δ r q) ∈ exterior S Φ δ :=
    fun q => h.apply_mem_exterior hF k
  let T : P₂ × P₂ → ↥(exterior S Φ δ) := fun q =>
    if hq : ‖q.1‖ ≤ 1 then ⟨_, hm q hq⟩ else ⟨_, hm (0, 0) (by simp)⟩
  have hT : ∀ q, ‖q.1‖ ≤ 1 → (T q : X.carrier) = Φ k (beyondTube δ r q) := fun q hq => by
    simp only [T, dif_pos hq]
  set D : Set (P₂ × P₂) := DiscEmbedding.unitDisc ×ˢ univ
  have hD1 : ∀ {q}, q ∈ D → ‖q.1‖ ≤ 1 := fun {q} hq => mem_closedBall_zero_iff.1 hq.1
  have hval' : EqOn (fun q => (T q : X.carrier)) (fun q => Φ k (beyondTube δ r q)) D :=
    fun q hq => hT q (hD1 hq)
  have hloc : ∀ q ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) ∞
      (Φ k ∘ beyondTube δ r) q := fun q hq =>
    IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_beyondTube h.pos h.lt_one h.tube_pos h.tube_le q)
      ((hF k).isLocalDiffeomorphAt _ (h.mem k q (hD1 hq)).1)
  have hTs : ContMDiffOn 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) ∞ T D := fun q hq =>
    hlift ((hloc q hq).contMDiffAt.contMDiffWithinAt.congr (fun z hz => hval' hz) (hval' hq))
  have hv : ∀ x, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4)
      (Subtype.val : ↥(exterior S Φ δ) → X.carrier) x :=
    fun x => (hval x).mdifferentiableAt (by simp)
  have hN : Manifold.IsNormalThickening (fun w => T (w, 0)) T := by
    refine ⟨?_, fun x hx v => ?_, fun x _ => rfl, fun x hx v => ?_⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hTs
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      have hq : ((x, v) : P₂ × P₂) ∈ D := ⟨hx, mem_univ _⟩
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, P₂ × P₂) D (x, v) :=
        uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (DiscEmbedding.uniqueDiffOn_disc_prod _ hq)
      have hc := ((hv (T (x, v))).hasMFDerivAt.comp_hasMFDerivWithinAt (x, v)
        ((hTs _ hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mfderivWithin hu
      have hc' := (((hloc _ hq).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt.hasMFDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun z hz => hval' hz) (hval' hq)).mfderivWithin hu
      have he := hc.symm.trans hc'
      have hb : Bijective (mfderiv 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) (Φ k ∘ beyondTube δ r) (x, v)) :=
        ((hloc _ hq).mfderivToContinuousLinearEquiv (by simp)).bijective
      have hb' : Bijective
          (⇑(mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : ↥(exterior S Φ δ) → X.carrier) (T (x, v))) ∘
            ⇑(mfderivWithin 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) T D (x, v))) := by
        rw [← ContinuousLinearMap.coe_comp, he]
        exact hb
      exact (Bijective.of_comp_iff' (hbij _) _).1 hb'
    · show (𝓡∂ 4).IsBoundaryPoint (T (x, v)) ↔ _
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
      rw [hbd, hT (x, v) hx1, h.apply_mem_spheres_iff k (q := (x, v)) hx1, mem_sphere_zero_iff_norm]
  -- the core
  let c : P₂ → ℂ := fun w => discPoint (beyondRadius δ 0 • toC w)
  have hR := beyondRadius_pos h.pos h.lt_one (0 : ℂ)
  have hcd : ∀ w, HasFDerivAt c ((fderiv ℝ discPoint (beyondRadius δ 0 • toC w)).comp
      (beyondRadius δ 0 • (toC.toContinuousLinearEquiv : P₂ →L[ℝ] ℂ))) w := fun w =>
    ((contDiff_discPoint.differentiable (by simp)) _).hasFDerivAt.comp w
      (f := fun w => beyondRadius δ 0 • toC w)
      (beyondRadius δ 0 • (toC.toContinuousLinearEquiv : P₂ →L[ℝ] ℂ)).hasFDerivAt
  have hci : Injective c := fun a b hab => by
    have := congrArg discCoordinate hab
    simp only [c, discCoordinate_discPoint] at this
    exact toC.injective (smul_right_injective ℂ hR.ne' this)
  have hTc : ∀ w ∈ DiscEmbedding.unitDisc, (T (w, 0) : X.carrier) = Φ k (c w, 0) := fun w hw => by
    rw [hT _ (mem_closedBall_zero_iff.1 hw : ‖(w, (0 : P₂)).1‖ ≤ 1), beyondTube_zero]
  have hdisc : ∀ w, (c w, (0 : ℂ)) ∈ whitneyDisc ×ˢ ({0} : Set ℂ) :=
    fun w => ⟨whitneyInterior_subset (discPoint_mem _), rfl⟩
  have hd : ∀ w ∈ ball (0 : P₂) 1, ∀ u,
      (show EuclideanSpace ℝ (Fin 4) from
        mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : ↥(exterior S Φ δ) → X.carrier) (T (w, 0))
          (mfderiv (𝓡 2) (𝓡∂ 4) (fun w => T (w, 0)) w u)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun z : ℂ => Φ k (z, 0)) (c w) (fderiv ℝ c w u) := by
    intro w hw u
    have hι : ContMDiffWithinAt (𝓡 2) 𝓘(ℝ, P₂ × P₂) ∞ (fun z : P₂ => (z, (0 : P₂)))
        DiscEmbedding.unitDisc w :=
      (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞
        fun z : P₂ => (z, (0 : P₂))).contMDiff.contMDiffAt.contMDiffWithinAt
    have hwD : (w, (0 : P₂)) ∈ D := ⟨ball_subset_closedBall hw, mem_univ _⟩
    have hTw : ContMDiffWithinAt (𝓡 2) (𝓡∂ 4) ∞ (T ∘ fun z : P₂ => (z, (0 : P₂)))
        DiscEmbedding.unitDisc w :=
      (hTs _ hwD).comp w hι fun z hz => mk_mem_prod hz (mem_univ _)
    have hTd : MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun w => T (w, 0)) w :=
      (hTw.contMDiffAt (closedBall_mem_nhds_of_mem hw)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (g := (Subtype.val : ↥(exterior S Φ δ) → X.carrier)) w (hv _) hTd
    have heq : ((Subtype.val : ↥(exterior S Φ δ) → X.carrier) ∘ fun w => T (w, 0)) =ᶠ[𝓝 w]
        (fun z : ℂ => Φ k (z, 0)) ∘ c := by
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz using hTc z (ball_subset_closedBall hz)
    have hz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun z : ℂ => Φ k (z, 0)) (c w) :=
      (((hF k).isLocalDiffeomorphAt _ ((hF k).disc_subset (hdisc w))).contMDiffAt.comp (c w)
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    rw [heq.mfderiv_eq, mfderiv_comp w hz (hcd w).differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv] at h1
    exact (congrArg (fun L => L u) h1).symm
  refine ⟨T, DiscEmbedding.isGenericDiscImmersion_of_isNormalThickening hN ?_ ⟨fun p => ?_, ?_⟩,
    hN, hT⟩
  · intro a ha b hb hab
    rw [mem_sphere_zero_iff_norm] at ha hb
    have := congrArg Subtype.val hab
    rw [hT (a, 0) ha.le, hT (b, 0) hb.le] at this
    exact congrArg Prod.fst (h.eq_of_circle_eq (p := (a, 0)) (q := (b, 0)) ha hb this).2
  · by_contra hlt
    obtain ⟨t, hts, ht⟩ := exists_subset_encard_eq (k := 3) (Order.add_one_le_of_lt (not_le.1 hlt))
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 ht
    obtain ⟨⟨hx, hxp⟩, ⟨hy, hyp⟩, ⟨hz, hzp⟩⟩ : _ ∧ _ ∧ _ :=
      ⟨hts (mem_insert x _), hts (mem_insert_of_mem x (mem_insert y _)),
        hts (mem_insert_of_mem x (mem_insert_of_mem y rfl))⟩
    have e1 := congrArg Subtype.val ((mem_singleton_iff.1 hxp).trans (mem_singleton_iff.1 hzp).symm)
    have e2 := congrArg Subtype.val ((mem_singleton_iff.1 hyp).trans (mem_singleton_iff.1 hzp).symm)
    simp only [hTc x (ball_subset_closedBall hx), hTc y (ball_subset_closedBall hy),
      hTc z (ball_subset_closedBall hz)] at e1 e2
    exact (hΦ k).not_triple _ (discPoint_mem _) _ (discPoint_mem _) _ (discPoint_mem _)
      (hci.ne hxy) (hci.ne hxz) (hci.ne hyz) e1 e2
  intro x hx y hy hne he
  have he' : T (x, 0) = T (y, 0) := he
  have he'' : Φ k (c x, 0) = Φ k (c y, 0) := by
    rw [← hTc x (ball_subset_closedBall hx), ← hTc y (ball_subset_closedBall hy), he']
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ huv
  have hdx := hd x hx u
  have hdy := hd y hy (-v)
  set A : P₂ → P₂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    mfderiv (𝓡 2) (𝓡∂ 4) (fun w => T (w, 0)) z with hA
  have hsum : A x u + A y v = 0 := huv
  have hxy : (show EuclideanSpace ℝ (Fin 4) from A x u) = A y (-v) := by
    rw [map_neg, eq_neg_iff_add_eq_zero]; exact hsum
  obtain ⟨hu, hv'⟩ := (hΦ k).transverse _ (discPoint_mem _) _ (discPoint_mem _) (hci.ne hne) he''
    (fderiv ℝ c x u) (fderiv ℝ c y (-v)) (hdx.symm.trans (Eq.trans
      (congrArg₂ (fun (p : ↥(exterior S Φ δ)) (a : EuclideanSpace ℝ (Fin 4)) =>
        (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡∂ 4) (𝓡∂ 4)
          (Subtype.val : ↥(exterior S Φ δ) → X.carrier) p a)) he' hxy) hdy))
  have hinj : ∀ w, Injective (fderiv ℝ c w) := fun w => by
    rw [(hcd w).fderiv]
    exact fun a b hab => toC.injective (smul_right_injective ℂ hR.ne'
      (injective_fderiv_discPoint _ hab))
  rw [hinj x (hu.trans (map_zero _).symm), neg_eq_zero.1 (hinj y (hv'.trans (map_zero _).symm))]
  rfl

end IsSmallSize

end SimplyConnectedFour
