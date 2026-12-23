import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Capping
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# The capped regions off a simple diagram

A component of the complement of a simple diagram on a closed oriented surface becomes, when
each side of a curve bordering it is capped with a disc, a closed connected surface: the region
is this surface without the centres of finitely many plane charts, and on each chart it is read
as a side of a band about a curve of the diagram.

## Main definitions

* `Canon.CappedRegion P R`: a capping of a region.

## Main results

* `Canon.SimpleDiagram.exists_bands`: disjoint bands about the curves;
* `Canon.SimpleDiagram.exists_cappedRegion`, `nonempty_cappedRegion`: every region can be
  capped, the bands being halves of given ones.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A capping of the set `R` off a simple diagram: a closed connected surface with plane charts,
whose centres left out give `R`; off the centre each chart is a side of a band about a curve of
the diagram. -/
structure CappedRegion (P : SimpleDiagram (𝓡 2) F) (R : Set F) where
  /-- The closed surface. -/
  surface : ClosedOrientedManifold 2
  connectedSpace : ConnectedSpace surface.carrier
  /-- The number of sides of curves that border the region. -/
  numEnds : ℕ
  /-- The charts about the centres. -/
  chart : Fin numEnds → EuclideanSpace ℝ (Fin 2) → surface.carrier
  isLocalDiffeomorph_chart : ∀ k, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (chart k)
  injective_chart : ∀ k, Injective (chart k)
  disjoint_chart : Pairwise (Disjoint on fun k => Set.range (chart k))
  /-- The bands, with their upper sides in the region. -/
  band : Fin numEnds → ℝ × ℝ → F
  isAnnularBand_band : ∀ k, IsAnnularBand (𝓡 2) (band k)
  /-- The curve at each end. -/
  curve : Fin numEnds → Fin P.numComponents
  band_core : ∀ k t, band k (t, 0) = P.component (curve k) t
  band_neg : ∀ k l, k ≠ l → curve k = curve l → ∀ t s, band l (t, s) = band k (t, -s)
  closure_subset : closure R ⊆ R ∪ ⋃ k, (P.component (curve k)).range
  /-- The map to the surface, outside the centres. -/
  toRegion : surface.carrier → F
  isLocalDiffeomorphAt_toRegion : ∀ w, (∀ k, w ≠ chart k 0) →
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ toRegion w
  injOn_toRegion : InjOn toRegion (Set.range fun k => chart k 0)ᶜ
  image_toRegion : toRegion '' (Set.range fun k => chart k 0)ᶜ = R
  toRegion_chart : ∀ k v, v ≠ 0 → toRegion (chart k v) = bandPolar (band k) v

namespace SimpleDiagram

variable (P : SimpleDiagram (𝓡 2) F)

/-- The points of a simple diagram form a compact set. -/
theorem isCompact_support : IsCompact P.support :=
  isCompact_iUnion fun i => (P.component i).isCompact_range

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- The curves of a simple diagram have disjoint bands. -/
theorem exists_bands (o : ManifoldOrientation (𝓡 2) F) :
    ∃ b : Fin P.numComponents → ℝ × ℝ → F,
      (∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t) ∧
      Pairwise (Disjoint on fun i => Set.range (b i)) := by
  obtain ⟨O, hO, hOd⟩ := exists_pairwise_disjoint_open
    (K := fun i => (P.component i).range) (fun i => (P.component i).isCompact_range) P.disjoint
  choose b hb hcore hsub using fun i => (P.component i).exists_band_subset o (hO i).1 (hO i).2
  exact ⟨b, fun i => ⟨hb i, hcore i⟩, fun i j hij => (hOd hij).mono (hsub i) (hsub j)⟩

end SimpleDiagram

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- An annular band into an open set, as a band of that set. -/
lemma IsAnnularBand.codRestrict {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b) {U : Opens F}
    {e : ℝ × ℝ → U} (he : ∀ q, (e q : F) = b q) : IsAnnularBand (𝓡 2) e := by
  have hfun : Subtype.val ∘ e = b := funext he
  have hec : Continuous e :=
    IsInducing.subtypeVal.continuous_iff.2 (hfun ▸ hb.contMDiff.continuous)
  have hld : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e := fun q =>
    (U.isLocalDiffeomorph_val _).of_comp hec.continuousAt (hfun ▸ hb.isLocalDiffeomorph q)
  refine ⟨hld.contMDiff, fun x s => Subtype.ext ?_, fun p q h => ?_, fun q =>
    ((hld q).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  · rw [he, he, hb.periodic]
  · exact hb.injective_mod p q (by rw [← he, ← he, h])

/-- In polar form the punctured plane of band coordinates is a side of a band. -/
lemma turnPolar_eq_planeBandPoint (q : ℝ × ℝ) :
    turnPolar (q.1, Real.exp (-(2 * Real.pi * q.2))) =
      Complex.orthonormalBasisOneI.repr (planeBandPoint q) := by
  rw [turnPolar, planeBandPoint, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination -(2 * (Real.pi : ℂ) * (q.2 : ℂ)) * Complex.I_sq

/-- A positive multiple of a point is read on the same ray of a band. -/
lemma bandPolar_smul {M : Type*} (e : ℝ × ℝ → M) {r : ℝ} (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin 2)) :
    bandPolar e (r • v) = e ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi),
      r * ‖v‖) := by
  rw [bandPolar, map_smul, norm_smul, Real.norm_of_nonneg hr.le, Complex.real_smul,
    Complex.arg_real_mul _ hr]

/-- The derivative of the height of the standard chart of the disc. -/
lemma hasDerivAt_discHeight (s : ℝ) :
    HasDerivAt (fun s : ℝ => (√(1 + s ^ 2))⁻¹ * s) (√(1 + s ^ 2) ^ 3)⁻¹ s := by
  have h0 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hu : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  refine (((hu.sqrt h0.ne').fun_inv (Real.sqrt_pos.2 h0).ne').fun_mul
    (hasDerivAt_id' s)).congr_deriv ?_
  have h2 := Real.sq_sqrt h0.le
  field_simp
  linear_combination h2

/-- The height of the standard chart of the disc is strictly increasing. -/
lemma injective_discHeight : Injective fun s : ℝ => (√(1 + s ^ 2))⁻¹ * s :=
  (strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_discHeight s).deriv]
    positivity).injective

/-- Every component of the complement of a nonempty simple diagram on a closed connected oriented
surface can be capped, each band being a half of a given band about the curve, squeezed. -/
theorem SimpleDiagram.exists_cappedRegion [CompactSpace F] [ConnectedSpace F]
    (P : SimpleDiagram (𝓡 2) F) (o : ManifoldOrientation (𝓡 2) F) (hP : 0 < P.numComponents)
    {x : F} (hx : x ∉ P.support) {b : Fin P.numComponents → ℝ × ℝ → F}
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    (hbd : Pairwise (Disjoint on fun i => Set.range (b i))) :
    ∃ (C : CappedRegion P (connectedComponentIn P.supportᶜ x)) (s : Fin C.numEnds → Bool),
      ∀ l t u, C.band l (t, u) =
        b (C.curve l) (t, (bif s l then 1 else -1) * ((√(1 + u ^ 2))⁻¹ * u)) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  -- the region and the sides in it
  let R : Opens F := ⟨connectedComponentIn P.supportᶜ x,
    P.isCompact_support.isClosed.isOpen_compl.connectedComponentIn⟩
  have hRP : ∀ y ∈ R, y ∉ P.support := fun y hy => connectedComponentIn_subset _ _ hy
  have hxR : x ∈ R := mem_connectedComponentIn hx
  let sgn : Bool → ℝ := fun s => bif s then 1 else -1
  have hsgn : ∀ s, sgn s ≠ 0 := fun s => by cases s <;> simp [sgn]
  let B : Fin P.numComponents × Bool → ℝ × ℝ → F := fun p q => b p.1 (q.1, sgn p.2 * q.2)
  have hB : ∀ p, IsAnnularBand (𝓡 2) (B p) := fun p =>
    (hb p.1).1.comp_height (contDiff_const.mul contDiff_id) (mul_right_injective₀ (hsgn p.2))
      fun s => by simpa using hsgn p.2
  have hBcore : ∀ p t, B p (t, 0) = P.component p.1 t := fun p t => by
    simp [B, (hb p.1).2]
  have hsupp : ∀ i (q : ℝ × ℝ), q.2 ≠ 0 → b i q ∉ P.support := fun i q hq h => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
    have hij : j = i := by_contra fun hne => disjoint_left.1 (hbd hne)
      ⟨(t, 0), (hb j).2 t⟩ ⟨q, ht.symm⟩
    subst hij
    exact hq (((hb j).1.injective_mod _ _ (((hb j).2 t).trans ht)).1.symm)
  have hBsupp : ∀ p (q : ℝ × ℝ), q.2 ≠ 0 → B p q ∉ P.support := fun p q hq =>
    hsupp p.1 _ (mul_ne_zero (hsgn p.2) hq)
  let E := {p : Fin P.numComponents × Bool // B p '' (univ ×ˢ Ioi 0) ⊆ R}
  have hside : ∀ i (q : ℝ × ℝ), q.2 ≠ 0 → b i q ∈ R →
      ∃ p : E, p.1.1 = i ∧ 0 < sgn p.1.2 * q.2 := fun i q hq hqR => by
    obtain ⟨s, hs⟩ : ∃ s : Bool, 0 < sgn s * q.2 := hq.lt_or_gt.elim
      (fun h => ⟨false, by simpa [sgn] using h⟩) fun h => ⟨true, by simpa [sgn] using h⟩
    have hR : (R : Set F) = connectedComponentIn P.supportᶜ (b i q) := connectedComponentIn_eq hqR
    refine ⟨⟨(i, s), ?_⟩, rfl, hs⟩
    rw [hR]
    refine ((hB (i, s)).isConnected_image_prod isConnected_Ioi).isPreconnected
      |>.subset_connectedComponentIn ⟨(q.1, sgn s * q.2), ⟨trivial, hs⟩, ?_⟩ ?_
    · simp only [B]
      rw [show sgn s * (sgn s * q.2) = q.2 by cases s <;> simp [sgn]]
    · rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
      exact hBsupp _ r (ne_of_gt hr)
  have hRcl : closure (R : Set F) ⊆ R ∪ ⋃ p : E, (P.component p.1.1).range := fun y hy => by
    refine or_iff_not_imp_left.2 fun hyR => ?_
    by_cases hyP : y ∈ P.support
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hyP
      obtain ⟨_, ⟨q, rfl⟩, hqR⟩ := mem_closure_iff.1 hy _ (hb i).1.isLocalDiffeomorph.isOpen_range
        ⟨(t, 0), ((hb i).2 t).trans ht⟩
      obtain ⟨p, rfl, -⟩ := hside i q (fun h0 => hRP _ hqR (mem_iUnion.2 ⟨i, q.1, by
        rw [← (hb i).2, show q = (q.1, 0) from Prod.ext rfl h0]⟩)) hqR
      exact mem_iUnion.2 ⟨p, t, ht⟩
    · refine absurd ?_ hyR
      obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.1 hy _
        P.isCompact_support.isClosed.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hyP)
      show y ∈ connectedComponentIn P.supportᶜ x
      rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hzy]
      exact mem_connectedComponentIn hyP
  have : Nonempty E := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have huniv := IsClopen.eq_univ
      ⟨isClosed_of_closure_subset (hRcl.trans (by simp)), R.isOpen⟩ ⟨x, hxR⟩
    exact hRP _ (huniv.ge (mem_univ (P.component ⟨0, hP⟩ 0))) (mem_iUnion.2 ⟨⟨0, hP⟩, 0, rfl⟩)
  -- the coordinates at the ends
  have hmem : ∀ (p : E) (v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 → bandPolar (B p.1) v ∈ R :=
    fun p v hv => p.2 ⟨(_, ‖v‖), ⟨trivial, norm_pos_iff.2 hv⟩, rfl⟩
  let q : E → {z : ℂ // z ≠ 0} → R := fun p z =>
    ⟨bandPolar (B p.1) (L z), hmem p _ ((map_ne_zero_iff L L.injective).2 z.2)⟩
  have hqB : ∀ p (x : ℝ × ℝ), (q p ⟨planeBandPoint x, planeBandPoint_ne_zero x⟩ : F) =
      B p.1 (x.1, Real.exp (-(2 * Real.pi * x.2))) := fun p x => by
    show bandPolar (B p.1) (L (planeBandPoint x)) = _
    rw [← turnPolar_eq_planeBandPoint, (hB p.1).bandPolar_turnPolar (Real.exp_pos _)]
  have hqi : ∀ p, Injective (q p) := fun p a c h => Subtype.ext (L.injective
    ((hB p.1).injOn_bandPolar ((map_ne_zero_iff L L.injective).2 a.2)
      ((map_ne_zero_iff L L.injective).2 c.2) (congrArg Subtype.val h)))
  have hqo : ∀ p, IsOpenEmbedding (q p) := fun p => by
    have hcont : ContinuousOn (fun z => bandPolar (B p.1) (L z)) {z : ℂ | z ≠ 0} := fun z hz =>
      (((hB p.1).contMDiffAt_bandPolar ((map_ne_zero_iff L L.injective).2 hz)).1.continuousAt.comp
        L.continuous.continuousAt).continuousWithinAt
    refine .of_continuous_injective_isOpenMap
      ((hcont.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _) (hqi p)
      fun U hU => ?_
    refine R.isOpen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.2 ?_
    rw [image_image]
    have hsub : Subtype.val '' U ⊆ {z : ℂ | z ≠ 0} := by
      rintro _ ⟨z, -, rfl⟩; exact z.2
    have := isOpen_image_of_planeCharts hasPlaneCharts_plane
      (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace)
      (isOpen_ne.isOpenEmbedding_subtypeVal.isOpenMap _ hU) (hcont.mono hsub)
      (((hB p.1).injOn_bandPolar.comp L.injective.injOn
        fun z hz => (map_ne_zero_iff L L.injective).2 hz).mono hsub)
    rwa [image_image] at this
  have hqd : Pairwise (Disjoint on fun p => Set.range (q p)) := fun p p' hpp => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h' : bandPolar (B p'.1) (L w) = bandPolar (B p.1) (L z) := congrArg Subtype.val hw
    obtain ⟨⟨i, s⟩, hp⟩ := p
    obtain ⟨⟨j, s'⟩, hp'⟩ := p'
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hbd hij) ⟨_, h'.symm⟩ ⟨_, rfl⟩
    have h2 := ((hb i).1.injective_mod _ _ h').1
    have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2
    have hw : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 w.2
    have hss : s ≠ s' := fun h => hpp (by simp [h])
    cases s <;> cases s' <;> simp [sgn] at h2 hss <;> linarith
  have hqclosed : ∀ p (r : ℝ), IsClosed (q p '' {z | ‖(z : ℂ)‖ ≤ r}) := fun p r => by
    have heq : q p '' {z | ‖(z : ℂ)‖ ≤ r} =
        Subtype.val ⁻¹' (B p.1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) r)) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(Int.fract ((L.symm (L z)).arg / (2 * Real.pi)), ‖L z‖),
          ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, norm_nonneg _,
            (L.norm_map _).trans_le hz⟩, ?_⟩
        rw [← (hB p.1).apply_add_int _ _ ⌊(L.symm (L z)).arg / (2 * Real.pi)⌋,
          Int.fract_add_floor]
        rfl
      · rintro ⟨⟨t, s⟩, ⟨-, (hs0 : 0 ≤ s), (hsr : s ≤ r)⟩, hy⟩
        have hs : 0 < s := hs0.lt_of_ne fun h => hRP _ y.2 (mem_iUnion.2 ⟨p.1.1, t, by
          rw [← hy, ← h, hBcore]⟩)
        refine ⟨⟨L.symm (turnPolar (t, s)), fun h => ?_⟩, ?_, Subtype.ext ?_⟩
        · have := congrArg (fun z => ‖z‖) h
          simp [norm_turnPolar, hs.ne'] at this
        · show ‖L.symm _‖ ≤ r
          rwa [LinearIsometryEquiv.norm_map, norm_turnPolar, abs_of_pos hs]
        · show bandPolar (B p.1) (L (L.symm _)) = _
          rw [L.apply_symm_apply, (hB p.1).bandPolar_turnPolar hs, hy]
    rw [heq]
    exact ((isCompact_Icc.prod isCompact_Icc).image (hB p.1).contMDiff.continuous).isClosed.preimage
      continuous_subtype_val
  let bnd : E → ℝ × ℝ → R := fun p x => q p ⟨planeBandPoint x, planeBandPoint_ne_zero x⟩
  have hbnd : ∀ p, IsAnnularBand (𝓡 2) (bnd p) := fun p =>
    ((hB p.1).comp_height (φ := fun s => Real.exp (-(2 * Real.pi * s)))
      ((contDiff_const.mul contDiff_id).neg.exp)
      (fun a c h => by simpa [Real.pi_ne_zero] using h)
      fun s => by
        have h : HasDerivAt (fun s : ℝ => Real.exp (-(2 * Real.pi * s))) _ s :=
          (((hasDerivAt_id' s).const_mul (2 * Real.pi)).fun_neg).exp
        rw [h.deriv]
        simp [Real.exp_ne_zero, Real.pi_ne_zero]).codRestrict (hqB p)
  have hendset : ∀ p (S : Set ℂ), endSet (q p) id S = q p '' (Subtype.val ⁻¹' S) := fun p S => by
    rw [endSet, image_id]
  have hEB : ∀ p, IsEndBand (q p) (bnd p) id := fun p =>
    { isAnnularBand := hbnd p
      range_subset := range_comp_subset_range _ (q p)
      continuousOn := continuousOn_id
      injOn := injective_id.injOn
      apply_zero := rfl
      isOpen_image_ball := by rw [image_id]; exact isOpen_ball
      image_core := by
        rw [hendset]
        ext y
        constructor
        · rintro ⟨x, hx : x.2 = 0, rfl⟩
          exact ⟨_, mem_sphere_zero_iff_norm.2 (by simp [norm_planeBandPoint, hx]), rfl⟩
        · rintro ⟨z, hz, rfl⟩
          refine ⟨planeBandCoord z, ?_, congrArg (q p) (Subtype.ext (planeBandPoint_bandCoord z.2))⟩
          simp [planeBandCoord_snd, mem_sphere_zero_iff_norm.1 hz]
      image_upper := by
        rw [hendset]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, mem_ball_zero_iff.2 (EndSystem.norm_planeBandPoint_lt_one hx), rfl⟩
      disjoint_lower := by
        rw [hendset]
        refine disjoint_left.2 ?_
        rintro _ ⟨x, hx : x.2 < 0, rfl⟩ ⟨z, hz, hzx⟩
        have := congrArg (fun z : {z : ℂ // z ≠ 0} => ‖(z : ℂ)‖) (hqi p hzx)
        simp only [norm_planeBandPoint] at this
        have h1 : 1 < Real.exp (-(2 * Real.pi * x.2)) :=
          Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])
        linarith [mem_closedBall_zero_iff.1 hz] }
  have hcore : IsCompact (⋃ p, endSet (q p) id (ball 0 1))ᶜ := by
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    set V := ⋃ i, b i '' (univ ×ˢ Ioo (-1 : ℝ) 1)
    have hV : IsOpen V := isOpen_iUnion fun i =>
      (hb i).1.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    convert (isClosed_closure (s := (R : Set F))).isCompact.diff hV using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨subset_closure z.2, fun hzV => ?_⟩
      obtain ⟨i, ⟨t, s⟩, ⟨-, hs⟩, hts⟩ := mem_iUnion.1 hzV
      have hs0 : s ≠ 0 := fun h0 => hRP _ z.2 (mem_iUnion.2 ⟨i, t, by rw [← (hb i).2, ← h0, hts]⟩)
      obtain ⟨p, rfl, hp⟩ := hside i (t, s) hs0 (hts ▸ z.2)
      refine hz (mem_iUnion.2 ⟨p, ?_⟩)
      rw [hendset]
      refine ⟨⟨L.symm (turnPolar (t, sgn p.1.2 * s)), fun h => ?_⟩, ?_, Subtype.ext ?_⟩
      · have := congrArg (fun z => ‖z‖) h
        simp [norm_turnPolar] at this
        exact this.elim (hsgn _) hs0
      · show L.symm _ ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_turnPolar, abs_of_pos hp]
        have := abs_lt.2 hs
        cases h : p.1.2 <;> simp [sgn, h] at hp ⊢ <;> linarith [hs.1, hs.2]
      · show bandPolar (B p.1) (L (L.symm _)) = _
        rw [L.apply_symm_apply, (hB p.1).bandPolar_turnPolar hp, ← hts]
        simp only [B]
        rw [show sgn p.1.2 * (sgn p.1.2 * s) = s by cases p.1.2 <;> simp [sgn]]
    · rintro ⟨hy, hyV⟩
      have hyR : y ∈ R := (hRcl hy).resolve_right fun h => by
        obtain ⟨p, t, ht⟩ := mem_iUnion.1 h
        exact hyV (mem_iUnion.2 ⟨p.1.1, (t, 0), ⟨trivial, by norm_num⟩, ((hb _).2 t).trans ht⟩)
      refine ⟨⟨y, hyR⟩, fun h => ?_, rfl⟩
      obtain ⟨p, hp⟩ := mem_iUnion.1 h
      rw [hendset] at hp
      obtain ⟨z, hz, hzy⟩ := hp
      refine hyV (mem_iUnion.2 ⟨p.1.1, (_, sgn p.1.2 * ‖L z‖), ⟨trivial, ?_⟩,
        congrArg Subtype.val hzy⟩)
      have : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 hz
      cases p.1.2 <;> simp [sgn] <;> constructor <;> linarith [norm_nonneg (z : ℂ)]
  let D : EndSystem R E :=
    { coord := q
      band := bnd
      param := fun _ => id
      isEndCoordinate := fun p => ⟨hqo p, hqclosed p⟩
      isEndBand := hEB
      disjoint := hqd
      isCompact_core := hcore }
  have hinner : ∀ y : R, y ∈ D.inner := fun y => by
    by_cases h : ∃ p, y ∈ endSet (q p) id (closedBall 0 1)
    · obtain ⟨p, hp⟩ := h
      obtain ⟨z, -, rfl⟩ := hendset p _ ▸ hp
      exact .inr (mem_iUnion.2 ⟨p, planeBandCoord z,
        congrArg (q p) (Subtype.ext (planeBandPoint_bandCoord z.2))⟩)
    · exact .inl (by simpa [D] using h)
  -- the capped surface
  have := D.t2Space_capped
  have := D.compactSpace_capped
  let W : ClosedOrientedManifold 2 :=
    { carrier := D.Capped, orientation := D.orientation (o.restrict R) }
  let k := Fintype.equivFin E
  let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hu : ∀ v, u v = (√(1 + ‖v‖ ^ 2))⁻¹ • v := fun v => by
    simp only [u, OpenPartialHomeomorph.univBall]
    rw [dif_pos one_pos]
    show (1 : ℝ) • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) + 0 = _
    rw [one_smul, add_zero]
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hu1 : ∀ v, ‖L.symm (u v)‖ < 1 := fun v => by
    have := u.map_source (hus ▸ mem_univ v)
    rw [OpenPartialHomeomorph.univBall_target _ one_pos, mem_ball_zero_iff] at this
    rwa [LinearIsometryEquiv.norm_map]
  let disc : Fin (Fintype.card E) → EuclideanSpace ℝ (Fin 2) → EndSystem.discs E := fun l v =>
    EndSystem.discPoint (k.symm l) (hu1 v)
  let chart : Fin (Fintype.card E) → EuclideanSpace ℝ (Fin 2) → W.carrier := fun l v =>
    OpenGluing.right (EndSystem.gluingMap D) (disc l v)
  have hdiscl : ∀ l, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (disc l) := fun l v => by
    let A : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
      { toEquiv := Equiv.addRight (L (3 * ((Fintype.equivFin E (k.symm l) : ℕ) : ℂ)))
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
    have hAu : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (A ∘ u) v :=
      (isLocalDiffeomorph_univBall one_pos v).comp (g := A) (hg := A.isLocalDiffeomorph _)
    have hval : Subtype.val ∘ disc l = A ∘ u := funext fun w => by
      show L (L.symm (u w) + 3 * ((Fintype.equivFin E (k.symm l) : ℕ) : ℂ)) = _
      rw [map_add, L.apply_symm_apply]
      rfl
    exact ((EndSystem.discs E).isLocalDiffeomorph_val _).of_comp
      (IsInducing.subtypeVal.continuousAt_iff.2 (hval ▸ hAu.contMDiffAt.continuousAt))
      (hval ▸ hAu)
  have hindex : ∀ l v, EndSystem.index (disc l v) = k.symm l := fun l v =>
    EndSystem.index_discPoint _ _
  have hcentre : (Set.range fun l => chart l 0) = Set.range D.centre := by
    have h0 : ∀ l, chart l 0 = D.centre (k.symm l) := fun l =>
      congrArg (OpenGluing.right _) (Subtype.ext (by simp [disc, EndSystem.discPoint, u]))
    simp only [h0]
    exact k.symm.surjective.range_comp D.centre
  have houtl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ D.outer := OpenGluing.isLocalDiffeomorph_left
  let T : W.carrier → F := extend D.outer (fun a => a.val.val) fun _ => x
  have hT : ∀ a : D.inner, T (D.outer a) = a.val.val := fun a =>
    Injective.extend_apply (OpenGluing.left_injective (Φ := EndSystem.gluingMap D)) _ _ a
  have hTc : ∀ w, w ∉ Set.range (fun l => chart l 0) → ∃ a, D.outer a = w := fun w hw => by
    rw [hcentre, ← mem_compl_iff, ← D.range_outer] at hw
    exact hw
  have hTloc : ∀ w, w ∉ Set.range (fun l => chart l 0) →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ T w := fun w hw => by
    obtain ⟨a, rfl⟩ := hTc w hw
    refine (houtl a).of_comp_right ?_
    rw [show T ∘ D.outer = fun a => a.val.val from funext hT]
    exact (D.inner.isLocalDiffeomorph_val a).comp (K := 𝓡 2) (P := F)
      (R.isLocalDiffeomorph_val _)
  have hW : ConnectedSpace W.carrier := by
    have : ConnectedSpace R := isConnected_iff_connectedSpace.1
      (isConnected_connectedComponentIn_iff.2 hx)
    have hc : IsConnected (Set.range D.outer) := by
      have : (Set.range fun y : R => D.outer ⟨y, hinner y⟩) = Set.range D.outer :=
        Subset.antisymm (range_comp_subset_range _ _) fun _ ⟨a, ha⟩ => ⟨a, ha⟩
      rw [← this]
      exact isConnected_range (houtl.contMDiff.continuous.comp
        (continuous_id.subtype_mk hinner))
    have hdense : Dense (Set.range D.outer) := by
      rw [D.range_outer]
      intro w
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨e, hew⟩ := hasPlaneCharts_of_manifoldInterior_eq_univ
        manifoldInterior_eq_univ_of_chartedSpace w
      by_contra hne
      have hsub : U ∩ e.source ⊆ Set.range D.centre := fun y hy => by_contra fun h =>
        hne ⟨y, hy.1, h⟩
      have hin : e '' (U ∩ e.source) ∈ 𝓝 (e w) :=
        e.image_mem_nhds hew (inter_mem hU (e.open_source.mem_nhds hew))
      exact infinite_of_mem_nhds _ hin (((finite_range D.centre).subset hsub).image e)
    exact connectedSpace_iff_univ.2 (hdense.closure_eq ▸ hc.closure)
  let f : ℝ → ℝ := fun s => (√(1 + s ^ 2))⁻¹ * s
  have hfe : ∀ s, f s = (√(1 + s ^ 2))⁻¹ * s := fun _ => rfl
  have hfi : Injective f := injective_discHeight
  have hfd : ∀ s, deriv f s ≠ 0 := fun s => by
    rw [show deriv f s = _ from (hasDerivAt_discHeight s).deriv]
    positivity
  have hfs : ContDiff ℝ ∞ f :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => by positivity).inv
      (fun s => (Real.sqrt_pos.2 (by positivity)).ne') |>.mul contDiff_id
  refine ⟨{ surface := W
            connectedSpace := hW
            numEnds := Fintype.card E
            chart := chart
            isLocalDiffeomorph_chart := fun l v => (hdiscl l v).comp (K := 𝓡 2) (P := W.carrier)
              (OpenGluing.isLocalDiffeomorph_right _)
            injective_chart := fun l v w h => ?_
            disjoint_chart := fun l l' hll => disjoint_left.2 ?_
            band := fun l x => B (k.symm l).1 (x.1, f x.2)
            isAnnularBand_band := fun l => (hB _).comp_height hfs hfi hfd
            curve := fun l => (k.symm l).1.1
            band_core := fun l t => by simp [hfe, hBcore]
            band_neg := fun l l' hll hcur t s => ?_
            closure_subset := hRcl.trans (union_subset_union_right _ (iUnion_subset fun p =>
              subset_iUnion_of_subset (k p) (by rw [k.symm_apply_apply])))
            toRegion := T
            isLocalDiffeomorphAt_toRegion := fun w hw => hTloc w fun ⟨l, hl⟩ => hw l hl.symm
            injOn_toRegion := fun w hw w' hw' h => ?_
            image_toRegion := ?_
            toRegion_chart := fun l v hv => ?_ }, fun l => (k.symm l).1.2, fun l t u => rfl⟩
  · have := congrArg Subtype.val (OpenGluing.right_injective h)
    simp only [disc, EndSystem.discPoint, EmbeddingLike.apply_eq_iff_eq, add_left_inj] at this
    exact (u.isOpenEmbedding hus).injective this
  · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    refine hll (k.symm.injective ?_)
    rw [← hindex l v, ← hindex l' w, OpenGluing.right_injective hw]
  · have hne : (k.symm l).1.2 ≠ (k.symm l').1.2 := fun h =>
      hll (k.symm.injective (Subtype.ext (Prod.ext hcur h)))
    show b _ _ = b _ _
    rw [hcur]
    congr 2
    rw [hfe, hfe]
    cases h1 : (k.symm l).1.2 <;> cases h2 : (k.symm l').1.2 <;> simp_all [sgn]
  · obtain ⟨a, rfl⟩ := hTc w hw
    obtain ⟨a', rfl⟩ := hTc w' hw'
    rw [hT, hT] at h
    exact congrArg D.outer (Subtype.ext (Subtype.ext h))
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, rfl⟩ := hTc w hw
      rw [hT]
      exact a.val.2
    · intro hy
      refine ⟨D.outer ⟨⟨y, hy⟩, hinner _⟩, ?_, hT _⟩
      rw [hcentre, ← D.range_outer]
      exact mem_range_self _
  · have hz : L.symm (u v) ≠ 0 := by
      rw [map_ne_zero_iff _ L.symm.injective, hu]
      exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') hv
    have hd : EndSystem.discCoord (disc l v) = L.symm (u v) := EndSystem.discCoord_discPoint _ _
    show T (OpenGluing.right _ (disc l v)) = _
    rw [OpenGluing.right_of_mem (Φ := EndSystem.gluingMap D)
      (show EndSystem.discCoord (disc l v) ≠ 0 from hd.symm ▸ hz)]
    refine (hT _).trans ?_
    show ((q (EndSystem.index (disc l v)) ⟨planeBandPoint (planeBandCoord (EndSystem.discCoord
      (disc l v))), planeBandPoint_ne_zero _⟩ : R) : F) = _
    simp only [q]
    rw [planeBandPoint_bandCoord (hd.symm ▸ hz), hd, hindex, L.apply_symm_apply, hu,
      bandPolar_smul _ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))]
    show _ = B _ (_, f ‖v‖)
    rw [hfe]

/-- Every component of the complement of a nonempty simple diagram on a closed connected oriented
surface can be capped. -/
theorem SimpleDiagram.nonempty_cappedRegion [CompactSpace F] [ConnectedSpace F]
    (P : SimpleDiagram (𝓡 2) F) (o : ManifoldOrientation (𝓡 2) F) (hP : 0 < P.numComponents)
    {x : F} (hx : x ∉ P.support) :
    Nonempty (CappedRegion P (connectedComponentIn P.supportᶜ x)) :=
  let ⟨_, hb, hbd⟩ := P.exists_bands o
  ⟨(P.exists_cappedRegion o hP hx hb hbd).choose⟩

end Canon

end
