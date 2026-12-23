import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveSegment
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelLongitudes
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery

/-!
# Tubes about the model link of a Seifert decomposition

A framed link on the points of the model, with the framings of the model, is isotopic to one whose
tubes in the sphere are given by formulas: a tube of the round circle outside all blocks, the
turned tubes of the chains and the tubes of the handles in the solid tori of their blocks.

## Main definitions

* `Canon.pieceIndex`, `Canon.innerTube`, `Canon.pieceTube`: the tubes of the pieces;
* `Canon.IsModelTubes`: open tubes whose closed unit tubes are those of the model.

## Main results

* `Canon.exists_modelTubes`.
-/

noncomputable section

open Set Metric Complex Function Topology
open scoped ComplexConjugate Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open Link Link.IsOpenTubeFamily

variable {cs : List (List ℤ)} {h : ℕ}

/-- Open tubes whose closed unit tubes are the one about the first coordinate circle and those of
the chains and the handles in the blocks. -/
structure IsModelTubes {cs : List (List ℤ)} {h : ℕ} (y : Fin (cs.length + 1 + h) → ℂ) (ρ R : ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (L : SpatialFramedLink)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (π : SeifertPiece cs h ≃ Fin L.numComponents) : Prop where
  hasTubeFramings : L.toLink.HasTubeFramings τ L.framingNumber
  pos : 0 < R
  lt_one : R < 1
  subset_ball : ∀ i, closedBall (y i) (2 * ρ) ⊆ ball 0 R
  firstCoord_centre : ∀ p, SphereThree.firstCoord (closedTube τ (π (.inl ())) p) =
    (√(1 - (1 - R ^ 2) * ‖(p.2 : ℂ)‖ ^ 2) : ℝ) * (p.1 : ℂ)
  secondCoord_centre : ∀ p, SphereThree.secondCoord (closedTube τ (π (.inl ())) p) =
    (√(1 - R ^ 2) : ℝ) * (p.2 : ℂ)
  chain : ∀ (x : Σ i : Fin cs.length, Fin (cs.get i).length) (p : SolidTorus),
    closedTube τ (π (.inr (.inl x))) p =
      toSphereThree (blockTube (y (Fin.castAdd h x.1.castSucc)) ρ
        ((chainTubes (cs.get x.1) x.2 p).1, (chainTubes (cs.get x.1) x.2 p).2))
  handle : ∀ (x : Fin h × Fin 2) (p : SolidTorus),
    closedTube τ (π (.inr (.inr x))) p =
      toSphereThree (blockTube (y (Fin.natAdd (cs.length + 1) x.1)) ρ
        ((SeifertHandle.closedHandleTube hr hr' x.2 p).1,
          (SeifertHandle.closedHandleTube hr hr' x.2 p).2))

/-- The disc over which a member of a chain or a handle lies. -/
def pieceIndex :
    (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin h × Fin 2 → Fin (cs.length + 1 + h) :=
  Sum.elim (fun x => Fin.castAdd h x.1.castSucc) fun x => Fin.natAdd (cs.length + 1) x.1

/-- The tube of a member of a chain or of a handle in the solid torus of its block. -/
def innerTube (r : ℝ) :
    (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin h × Fin 2 → Circle × ℂ → Circle × ℂ :=
  Sum.elim (fun x => chainTube x.2) fun x => SeifertHandle.handleTube r x.2

/-- The untwisted tube of a piece of the model in space. -/
def pieceTube (y : Fin (cs.length + 1 + h) → ℂ) (ρ r c : ℝ) :
    SeifertPiece cs h → Circle × ℂ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun _ q => UnknotTube.tube (q.1, centreDisc c q.2))
    fun x => blockTube (y (pieceIndex x)) ρ ∘ innerTube r x ∘ squeezeTorus

variable {y : Fin (cs.length + 1 + h) → ℂ} {ρ r c R : ℝ}

theorem norm_innerTube_snd_lt (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (x : (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin h × Fin 2) (q : Circle × ℂ) :
    ‖(innerTube r x (squeezeTorus q)).2‖ < 1 := by
  rcases x with x | x
  · exact norm_chainTube_snd_lt _ (norm_squeezeTorus_snd_lt q).le
  · exact SeifertHandle.norm_handleTube_snd_lt hr (by linarith) _ (norm_squeezeTorus_snd_lt q)

theorem pieceTube_inr_eq (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (x : (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin h × Fin 2) :
    pieceTube y ρ r c (.inr x) =
      (blockTube (y (pieceIndex x)) ρ ∘ squeezeTorus) ∘ innerTube r x ∘ squeezeTorus := by
  funext q
  simp only [pieceTube, Sum.elim_inr, comp_apply,
    squeezeTorus_of_le (norm_innerTube_snd_lt hr hr' x q).le]

theorem isLocalDiffeomorph_pieceTube (hy : IsBlockPlacing y ρ) (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (hc : 0 < c) (hc' : 2 * c ≤ 1) (x : SeifertPiece cs h) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (pieceTube y ρ r c x) := by
  rcases x with u | x
  · exact fun p => (SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (isLocalDiffeomorph_centreDisc hc hc' p.2)).comp _ _ (UnknotTube.isLocalDiffeomorph_tube _)
  · rw [pieceTube_inr_eq hr hr']
    refine fun p => IsLocalDiffeomorphAt.comp _ _ ?_
      (hy.isLocalDiffeomorph_blockTube_squeezeTorus _ _)
    rcases x with x | x
    · exact isLocalDiffeomorph_chainTube_squeezeTorus _ p
    · exact SeifertHandle.isLocalDiffeomorph_handleTube_squeezeTorus hr hr' _ p

/-- In the sphere the tube of the round circle has second coordinate linear in the squeezed disc. -/
theorem toSphereThree_centreTube (hc : 0 < c) (hc' : 2 * c ≤ 1) (q : Circle × ℂ) :
    SphereThree.firstCoord (toSphereThree (UnknotTube.tube (q.1, centreDisc c q.2))) =
        (√(1 - c ^ 2 * ‖discSqueeze 2 q.2‖ ^ 2) : ℝ) * q.1 ∧
      SphereThree.secondCoord (toSphereThree (UnknotTube.tube (q.1, centreDisc c q.2))) =
        c * discSqueeze 2 q.2 := by
  set b := (c : ℂ) * discSqueeze 2 q.2 with hb
  have hn : ‖b‖ ^ 2 = c ^ 2 * ‖discSqueeze 2 q.2‖ ^ 2 := by
    rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : 0 < 1 - ‖b‖ ^ 2 := by
    have := norm_discSqueeze_lt two_pos q.2 (ε := 2)
    rw [hn]
    have h2 : c * ‖discSqueeze 2 q.2‖ < 1 := by nlinarith
    nlinarith [mul_nonneg hc.le (norm_nonneg (discSqueeze 2 q.2))]
  have hw : centreDisc c q.2 = ((√(1 - ‖b‖ ^ 2))⁻¹ : ℝ) * b := by
    rw [centreDisc, OpenPartialHomeomorph.univUnitBall_symm_apply]; rfl
  have hsq : √(1 + normSq (centreDisc c q.2)) = (√(1 - ‖b‖ ^ 2))⁻¹ := by
    rw [hw, normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, Real.sq_sqrt h1.le, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  have hne : ((√(1 - ‖b‖ ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne'
  rw [toSphereThree_tube, SphereThree.firstCoord_standardTubeMap,
    SphereThree.secondCoord_standardTubeMap, hsq, ← hn, hw]
  constructor <;> push_cast <;> field_simp

/-- The pieces have disjoint tubes, each embedded. -/
theorem pieceTube_eq_imp (hy : IsBlockPlacing y ρ) (hr : 0 < r) (hr' : r ≤ 1 / 20) (hc : 0 < c)
    (hc' : 2 * c ≤ 1) (hR : ∀ i, closedBall (y i) (2 * ρ) ⊆ ball 0 R) (hcR : R ^ 2 + 4 * c ^ 2 ≤ 1)
    {x x' : SeifertPiece cs h} {p q : Circle × ℂ}
    (e : pieceTube y ρ r c x p = pieceTube y ρ r c x' q) : x = x' ∧ p = q := by
  have key : ∀ (z : (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin h × Fin 2)
      (p q : Circle × ℂ),
      pieceTube y ρ r c (.inl ()) p ≠ pieceTube y ρ r c (.inr z) q := fun z p q e => by
    have hb := hR _ (hy.mem_closedBall (pieceIndex z)
      ((norm_innerTube_snd_lt hr hr' z q).le.trans one_le_two))
    have h1 := (toSphereThree_centreTube hc hc' p).1
    rw [show UnknotTube.tube (p.1, centreDisc c p.2) = _ from e] at h1
    simp only [pieceTube, Sum.elim_inr, comp_apply] at h1
    rw [hy.firstCoord_blockTube _ ((norm_innerTube_snd_lt hr hr' z q).le.trans one_le_two)] at h1
    rw [mem_ball_zero_iff, h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hb
    have hs := norm_discSqueeze_lt two_pos p.2 (ε := 2)
    have h2 := Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hb) |>.1 hb
    have h3 : ‖discSqueeze 2 p.2‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (discSqueeze 2 p.2)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg c)]
  rcases x with ⟨⟨⟩⟩ | z <;> rcases x' with ⟨⟨⟩⟩ | z'
  · have h' := UnknotTube.isOpenEmbedding_tube.injective e
    exact ⟨rfl, Prod.ext (congrArg Prod.fst h' :)
      (injective_centreDisc hc hc' (congrArg Prod.snd h' :))⟩
  · exact (key z' p q e).elim
  · exact (key z q p e.symm).elim
  · obtain ⟨hi, hpq⟩ := hy.eq_of_blockTube_eq
      ((norm_innerTube_snd_lt hr hr' z p).le.trans one_le_two)
      ((norm_innerTube_snd_lt hr hr' z' q).le.trans one_le_two) e
    rcases z with ⟨i, k⟩ | ⟨j, a⟩ <;> rcases z' with ⟨i', k'⟩ | ⟨j', a'⟩
    · obtain rfl : i = i' := Fin.castSucc_injective _ (Fin.castAdd_injective _ _ hi)
      obtain ⟨hk, heq⟩ := chainTube_squeezeTorus_eq hpq
      obtain rfl := Fin.ext hk
      exact ⟨rfl, heq⟩
    · exact absurd (congrArg Fin.val hi) (by simp [pieceIndex]; omega)
    · exact absurd (congrArg Fin.val hi) (by simp [pieceIndex]; omega)
    · obtain rfl : j = j' := Fin.natAdd_injective _ _ hi
      obtain ⟨rfl, heq⟩ := SeifertHandle.handleTube_squeezeTorus_eq hr hr' hpq
      exact ⟨rfl, heq⟩

/-- The points of a piece are those of the core of its tube. -/
theorem range_pieceTube_zero (x : SeifertPiece cs h) :
    range (fun t : ℝ => pieceTube y ρ r c x (tubeCover (t, 0))) = pieceCore y ρ x := by
  have hz : range (fun t : ℝ => pieceTube y ρ r c x (tubeCover (t, 0))) =
      range fun z : Circle => pieceTube y ρ r c x (z, 0) := Set.ext fun v =>
    ⟨fun ⟨t, e⟩ => ⟨(tubeCover (t, 0)).1, e⟩, fun ⟨z, e⟩ => ⟨(z : ℂ).arg / (2 * Real.pi), by
      rw [← e]; exact congrArg (pieceTube y ρ r c x) (tubeCover_arg z 0)⟩⟩
  rw [hz]
  have hs : ∀ z : Circle, squeezeTorus (z, 0) = (z, 0) := fun z => squeezeTorus_of_le (by simp)
  rcases x with u | ⟨i, k⟩ | ⟨j, a⟩
  · refine congrArg range (funext fun z => ?_)
    ext i
    fin_cases i <;>
      simp [pieceTube, centreDisc_zero, UnknotTube.tube, UnknotTube.tubeMap, UnknotTube.den,
        UnknotTube.point]
  · simp only [pieceTube, pieceCore, pieceIndex, innerTube, Sum.elim_inr, Sum.elim_inl, comp_apply,
      hs]
  · simp only [pieceTube, pieceCore, pieceIndex, innerTube, Sum.elim_inr, comp_apply, hs,
      SeifertHandle.handleTube, SeifertHandle.curve, mul_zero]

/-- The untwisted longitude of a piece does not link it. -/
theorem linkingNumber_pieceTube (hy : IsBlockPlacing y ρ) (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (hc : 0 < c) (hc' : 2 * c ≤ 1) : ∀ (x : SeifertPiece cs h)
    (hd : AreDisjointLoops (fun t => pieceTube y ρ r c x (tubeCover (t, 0)))
      (fun t => pieceTube y ρ r c x (tubeCover (t, 1)))), Canon.linkingNumber hd = 0
  | .inl _, hd => linkingNumber_centreTube hc hc' hd
  | .inr (.inl _), hd => linkingNumber_chainTube hy _ _ hd
  | .inr (.inr _), hd => linkingNumber_handleTube hy _ hr hr' _ hd

/-- A framed link on the points of the model with the framings of the model is isotopic to one
whose tubes in the sphere are given by the formulas of the model. -/
theorem exists_modelTubes (hy : IsBlockPlacing y ρ) (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (L : SpatialFramedLink) (π : SeifertPiece cs h ≃ Fin L.numComponents)
    (hL : ∀ x, range (L.curve (π x)) = pieceCore y ρ x ∧
      L.framingNumber (π x) = pieceFraming x) :
    ∃ (R : ℝ) (L' : SpatialFramedLink)
      (τ : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (π' : SeifertPiece cs h ≃ Fin L'.numComponents),
      L.IsIsotopicUnoriented L' ∧ IsModelTubes y ρ R hr (hr'.trans (by norm_num)) L' τ π' := by
  obtain ⟨R₀, ⟨hR0, hR1⟩, hsub⟩ := exists_pos_lt_subset_ball (s := ⋃ i, closedBall (y i) (2 * ρ))
    one_pos (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    (iUnion_subset hy.subset_ball)
  set c := √(1 - R₀ ^ 2) / 2 with hcdef
  have hc : 0 < c := by
    have : 0 < 1 - R₀ ^ 2 := by nlinarith
    positivity
  have hc4 : R₀ ^ 2 + 4 * c ^ 2 = 1 := by
    rw [hcdef, div_pow, Real.sq_sqrt (by nlinarith)]; ring
  have hc' : 2 * c ≤ 1 := by nlinarith
  have hball : ∀ i, closedBall (y i) (2 * ρ) ⊆ ball 0 R₀ := iUnion_subset_iff.1 hsub
  have hRc : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  -- the untwisted and the twisted tubes
  let B : Fin L.numComponents → Circle × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i => pieceTube y ρ r c (π.symm i)
  let k : Fin L.numComponents → ℤ := fun i => pieceFraming (π.symm i)
  let B' : Fin L.numComponents → Circle × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i => B i ∘ discTwist (k i)
  have hBd : ∀ i j p q, B i p = B j q → i = j ∧ p = q := fun i j p q e => by
    obtain ⟨hij, hpq⟩ := pieceTube_eq_imp hy hr hr' hc hc' hball hc4.le e
    exact ⟨π.symm.injective hij, hpq⟩
  have hsys : IsTubeSystem fun i => B i ∘ tubeCover :=
    isTubeSystem_comp_tubeCover (fun i => isLocalDiffeomorph_pieceTube hy hr hr' hc hc' _)
      (fun i p q e => (hBd i i p q e).2) fun i j p q e => (hBd i j p q e).1
  have hsys' : IsTubeSystem fun i => B' i ∘ tubeCover :=
    isTubeSystem_comp_tubeCover
      (fun i p => ((discTwist (k i)).isLocalDiffeomorph p).comp _ _
        (isLocalDiffeomorph_pieceTube hy hr hr' hc hc' _ _))
      (fun i p q e => (discTwist (k i)).injective (hBd i i _ _ e).2) fun i j p q e =>
        (hBd i j _ _ e).1
  -- the framings carried over
  have hcore : ∀ i : Fin L.numComponents, range (hsys.coreLink.curve i) = range (L.curve i) :=
    fun i => (range_pieceTube_zero (π.symm i)).trans
      ((hL (π.symm i)).1.symm.trans (by rw [π.apply_symm_apply]))
  choose rv g hg using fun i : Fin L.numComponents =>
    exists_circleReparam (hsys.coreLink.smooth i) (L.smooth i) (hsys.coreLink.periodic i)
      (L.periodic i) (hsys.coreLink.deriv_ne_zero i) (L.deriv_ne_zero i)
      (fun s t e => (hsys.coreLink.eq_imp i i s t e).2) (fun s t e => (L.eq_imp i i s t e).2)
      (hcore i).subset
  let σ : Fin L.numComponents → ℝ → ℝ := fun i t => (g i).toFun (if rv i then -t else t)
  have hσ : ∀ i t, hsys.coreLink.curve i t = L.curve i (σ i t) := fun i t => by
    rw [← hg i]
    cases rv i <;> simp
  have hσs : ∀ i, ContDiff ℝ ∞ (σ i) := fun i => (g i).smooth.comp (by
    cases rv i <;> simp <;> fun_prop)
  have hσp : ∀ i t, ∃ m : ℤ, σ i (t + 1) = σ i t + m := fun i t => by
    simp only [σ]
    cases rv i
    · exact ⟨1, by simp [(g i).map_add_one]⟩
    · exact ⟨-1, by simpa [neg_add, add_comm] using (g i).map_add_int (-t) (-1)⟩
  let L' : SpatialFramedLink :=
    { toLink := hsys.coreLink
      framing := fun i t => L.framing i (σ i t)
      isFraming := fun i => by
        refine ⟨(L.isFraming i).smooth.comp (hσs i), fun t => ?_, fun t d e => ?_⟩
        · obtain ⟨m, hm⟩ := hσp i t
          show L.framing i _ = _
          rw [hm]
          simpa using (L.isFraming i).periodic.int_mul m (σ i t)
        · refine (L.isFraming i).ne_smul_deriv (σ i t) (d * deriv (σ i) t) (e.trans ?_)
          rw [mul_smul, funext (hσ i)]
          exact congrArg (d • ·) (((L.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
            ((hσs i).differentiable (by simp) t).hasDerivAt).deriv }
  obtain ⟨rev, ⟨ψ, g', hψ, hK⟩, -⟩ :=
    SpatialFramedLink.exists_isIsotopicVia_of_range_eq (F := L) (G := L')
      (Equiv.refl (Fin L.numComponents)) (fun i => (hcore i).symm.subset) fun i s t e => by
        refine ⟨1, one_pos, ?_⟩
        obtain ⟨m, hm⟩ := (L.eq_imp i i s (σ i t) (e.trans (hσ i t))).2
        show L.framing i (σ i t) = _
        rw [one_smul, hm]
        simpa using (L.isFraming i).periodic.int_mul m s
  have hiso : L.IsIsotopicUnoriented L' := ⟨rev, Equiv.refl _, ψ, g', hψ, hK⟩
  have hfr : ∀ i, L'.framingNumber i = k i := fun i =>
    (SpatialFramedLink.framingNumber_eq_of_isotopy (F := L.reverseComponents rev) (G := L')
      (Equiv.refl _) ψ g' hψ hK i).trans
      ((L.framingNumber_reverseComponents rev i).trans (by
        conv_lhs => rw [← π.apply_symm_apply i]
        exact (hL _).2))
  -- the tubes in the sphere
  have hsphere : ∀ (C : Fin L.numComponents → Circle × ℂ → EuclideanSpace ℝ (Fin 3)) i q,
      sphereTube (L := L'.toLink) (fun i => C i ∘ tubeCover) i q = toSphereThree (C i q) :=
    fun C i q => congrArg toSphereThree (congrArg (C i) (tubeCover_arg q.1 q.2))
  have hT₀ : L'.toLink.IsOpenTubeFamily fun i => B i ∘ tubeCover := hsys.isOpenTubeFamily
  have hT : L'.toLink.IsOpenTubeFamily fun i => B' i ∘ tubeCover :=
    { smooth := hsys'.contDiff
      periodic := hsys'.periodic
      deriv_bijective := hsys'.bijective_fderiv
      eq_imp := hsys'.eq_imp
      core := fun i t => congrArg (B i) (by simp [discTwist_apply, tubeCover]) }
  have hturn : ∀ i t, B' i (tubeCover (t, 1)) = B i (tubeCover (t, unitPoint ((k i : ℝ) * t))) :=
    fun i t => congrArg (B i) (by
      rw [discTwist_apply, tubeCover, tubeCover, mul_one]
      refine Prod.ext rfl ?_
      rw [unitPoint, ← Circle.exp_zsmul, zsmul_eq_mul, mul_left_comm (k i : ℝ)])
  have hpiece : ∀ x (q : Circle × ℂ),
      sphereTube (L := L'.toLink) (fun i => B' i ∘ tubeCover) (π x) q =
        toSphereThree (pieceTube y ρ r c x (discTwist (pieceFraming x) q)) := fun x q => by
    refine (hsphere B' _ q).trans ?_
    show toSphereThree (pieceTube y ρ r c (π.symm (π x))
      (discTwist (pieceFraming (π.symm (π x))) q)) = _
    rw [π.symm_apply_apply]
  refine ⟨√(1 - c ^ 2), L', fun i => B' i ∘ tubeCover, π, hiso, ⟨hT, fun i => ?_⟩,
    Real.sqrt_pos.2 (by nlinarith), by rw [Real.sqrt_lt' one_pos]; nlinarith,
    fun i => (hball i).trans (ball_subset_ball (Real.le_sqrt_of_sq_le (by nlinarith))),
    fun p => ?_, fun p => ?_, fun x p => ?_, fun x p => ?_⟩
  · have hloop := hT₀.areDisjointLoops_turned i i (k i)
    have hd : AreDisjointLoops (L'.curve i) (fun t => (B i ∘ tubeCover) (t, 1)) := by
      have h0 := (hT₀.areDisjointLoops_turned i i 0).symm
      simpa [unitPoint] using h0
    have hl0 : Canon.linkingNumber hd = 0 :=
      linkingNumber_pieceTube hy hr hr' hc hc' (π.symm i) hd
    have e : (fun t => (B' i ∘ tubeCover) (t, 1)) =
        fun t => (B i ∘ tubeCover) (t, unitPoint ((k i : ℝ) * t)) := funext (hturn i)
    rw [hfr]
    by_cases hk : k i = 0
    · have e' : (fun t => (B' i ∘ tubeCover) (t, 1)) = fun t => (B i ∘ tubeCover) (t, 1) := by
        rw [e]; simp [hk, unitPoint]
      simp only [e', hk]
      exact ⟨hd, hl0⟩
    · obtain ⟨x, hx⟩ : ∃ x, π.symm i = .inr (.inl x) := by
        rcases hc : π.symm i with u | x | x
        · exact absurd (by simp [k, hc, pieceFraming]) hk
        · exact ⟨x, rfl⟩
        · exact absurd (by simp [k, hc, pieceFraming]) hk
      have ho : IsOrientedTube (ManifoldOrientation.sphere 3)
          (coreCircle (sphereTube (L := L'.toLink) (fun i => B i ∘ tubeCover) i))
          (sphereTube (L := L'.toLink) (fun i => B i ∘ tubeCover) i) := by
        rw [show sphereTube (L := L'.toLink) (fun i => B i ∘ tubeCover) i =
          (toSphereThree ∘ blockTube (y (pieceIndex (.inl x))) ρ ∘ squeezeTorus) ∘
            chainTube x.2 ∘ squeezeTorus from funext fun q => (hsphere B i q).trans (by
              show toSphereThree (pieceTube y ρ r c (π.symm i) q) = _
              rw [hx, pieceTube_inr_eq hr hr']
              rfl)]
        exact isOrientedTube_comp_chainTube (hy.isOrientedTube_blockTube _) _
      simp only [e]
      refine ⟨hloop.symm, ?_⟩
      rw [linkingNumber_comm hloop, hT₀.linkingNumber_turned i ho (k i) i hloop hd.symm,
        linkingNumber_comm hd, hl0, if_pos rfl, zero_add]
  all_goals rw [Link.IsOpenTubeFamily.closedTube]
  all_goals erw [hpiece]
  all_goals simp only [pieceFraming, Sum.elim_inl, Sum.elim_inr, discTwist_apply, zpow_zero,
    Circle.coe_one, one_mul]
  · have h1 := (toSphereThree_centreTube hc hc' (p.1, (p.2 : ℂ))).1
    rw [discSqueeze_eq_self two_pos
      (show ‖(p.2 : ℂ)‖ ≤ 2 / 2 by simpa using mem_closedBall_zero_iff.1 p.2.2)] at h1
    rw [hRc, sub_sub_cancel]
    exact h1
  · have h2 := (toSphereThree_centreTube hc hc' (p.1, (p.2 : ℂ))).2
    rw [discSqueeze_eq_self two_pos
      (show ‖(p.2 : ℂ)‖ ≤ 2 / 2 by simpa using mem_closedBall_zero_iff.1 p.2.2)] at h2
    rw [hRc, sub_sub_cancel, Real.sqrt_sq hc.le]
    exact h2
  · simp only [pieceTube, pieceIndex, innerTube, Sum.elim_inr, Sum.elim_inl, comp_apply]
    rw [squeezeTorus_of_le (by simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 p.2.2)]
    rfl
  · simp only [pieceTube, pieceIndex, innerTube, Sum.elim_inr, comp_apply]
    rw [squeezeTorus_of_le (mem_closedBall_zero_iff.1 p.2.2)]
    rfl

end Canon

end
