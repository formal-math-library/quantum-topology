import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereBalls
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.BandPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesFlow
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard

/-!
# Extension of diffeomorphisms over sides of the three-sphere

A side with a collar in the three-sphere is a regular side all whose spheres bound balls; a
diffeomorphism of two surfaces gives a germ along two of them, and a cut curve bounding a smooth
disc gives a band map on the round annulus with a disc on its core. So a diffeomorphism carrying a
maximal cut system of curves null in one closed side to curves null in another extends over the
sides.

## Main results

* `IsSideCollar.exists_regularSide`, `IsSideCollar.exists_sideGerm`,
  `IsSideCollar.homTwoCard_level`, `IsSideCollar.exists_extension_sphere`.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

namespace IsSideCollar

variable {S S' : ClosedOrientedManifold 2} {C : S.carrier × ℝ → SphereThree}
  {C' : S'.carrier × ℝ → SphereThree} {V V' : Set SphereThree}

/-- A side of the three-sphere is where a function is positive, minus the time near the frontier,
and its closure is a regular side whose spheres bound balls. -/
theorem exists_regularSide [ConnectedSpace S.carrier] (h : IsSideCollar C V) :
    ∃ k : SphereThree → ℝ, Chartwise.IsRegularSide k ∧ Chartwise.SpheresBoundBalls {x | 0 < k x} ∧
      {x | 0 ≤ k x} = closure V ∧ {x | 0 < k x} = V ∧ {x | k x = 0} = range (fun p => C (p, 0)) ∧
      ∀ p t, |t| ≤ 1 / 2 → k (C (p, t)) = -t := by
  have : ConnectedSpace SphereThree := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨k, hk, hneg, hpos, hnear⟩ := h.exists_height
  have hfr : frontier V = range (fun p => C (p, 0)) := by
    rw [h.frontier_eq]
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact mem_range_self p
    · rintro ⟨p, rfl⟩
      exact mem_image_of_mem C ⟨mem_univ _, rfl⟩
  have h0 : {x | -k x = 0} = range fun p => C (p, 0) := by
    rw [← hfr, h.isOpen.frontier_eq]
    ext x
    rw [mem_ofPred_eq, neg_eq_zero, Set.mem_sdiff, ← hneg, ← not_not (a := x ∈ closure V),
      ← mem_compl_iff, ← hpos]
    exact ⟨fun e => ⟨e.le.not_gt, e.ge.not_gt⟩, fun e => le_antisymm (not_lt.1 e.1) (not_lt.1 e.2)⟩
  have hcl : {x | 0 ≤ -k x} = closure V := by
    ext x
    rw [mem_ofPred_eq, neg_nonneg, ← not_lt, hpos, mem_compl_iff, not_not]
  have hV : {x | 0 < -k x} = V := by
    ext x
    rw [mem_ofPred_eq, neg_pos, hneg]
  refine ⟨fun x => -k x, ⟨hk.neg, fun x hx => ?_, ?_, ?_, ?_⟩, ?_, hcl, hV, h0,
    fun p t ht => congrArg Neg.neg (hnear p t ht)⟩
  · obtain ⟨p, rfl⟩ : x ∈ range fun p => C (p, 0) := h0 ▸ hx
    intro hd
    have hC : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0) :=
      (h.isLocalDiffeomorph (p, 0)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (p, (0 : ℝ)) (hk.neg.mdifferentiableAt (by simp)) hC
    rw [hd] at hc
    have hev : (fun y => -k y) ∘ C =ᶠ[𝓝 (p, (0 : ℝ))] fun z => -z.2 := by
      filter_upwards [(continuous_snd.tendsto (p, (0 : ℝ))).eventually
        (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
      show -k (C (z.1, z.2)) = -z.2
      rw [hnear z.1 z.2 (abs_le.2 ⟨hz.1.le, hz.2.le⟩)]
    rw [hev.mfderiv_eq] at hc
    have hsnd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) (fun z : S.carrier × ℝ => -z.2) (p, 0)
        (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := (hasMFDerivAt_snd _).neg
    rw [hsnd.mfderiv, ContinuousLinearMap.zero_comp] at hc
    have e : -(1 : ℝ) = 0 := DFunLike.congr_fun hc ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
    norm_num at e
  · rw [hcl]
    exact isClosed_closure.isCompact
  · rw [h0]
    exact isConnected_range (h.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
  · rw [hcl]
    exact h.isConnected_closure
  · rw [hV]
    refine Chartwise.spheresBoundBalls_sphereThree ?_
    have e : closure (closure V)ᶜ = Vᶜ :=
      IsSideCollar.closure_compl_closure (N := orientedSphereThree) h
    exact e ▸ h.turn.isConnected_closure

/-- A diffeomorphism of the surfaces gives a side germ in the coordinates of the collars. -/
theorem exists_sideGerm [Nonempty S.carrier] (h : IsSideCollar C V) (h' : IsSideCollar C' V')
    (α : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.carrier) {k k' : SphereThree → ℝ}
    (hk0 : {x | k x = 0} = range fun p => C (p, 0))
    (hk0' : {x | k' x = 0} = range fun p => C' (p, 0))
    (hk : ∀ p t, |t| ≤ 1 / 2 → k (C (p, t)) = -t)
    (hk' : ∀ p t, |t| ≤ 1 / 2 → k' (C' (p, t)) = -t) :
    ∃ φ : OpenPartialHomeomorph SphereThree SphereThree, Chartwise.IsSideGerm k k' φ ∧
      ∀ p t, |t| < 1 / 2 → C (p, t) ∈ φ.source ∧ φ (C (p, t)) = C' (α p, t) := by
  have : Nonempty S'.carrier := ⟨α (Classical.arbitrary _)⟩
  set e := h.isLocalDiffeomorph.toPartialDiffeomorphOfInjective h.injective
  set e' := h'.isLocalDiffeomorph.toPartialDiffeomorphOfInjective h'.injective
  set P := e.symm.trans (((α.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).toPartialDiffeomorph).trans e')
  set O := C '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))
  have hO : IsOpen O := h.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  set φ := P.toOpenPartialHomeomorph.restrOpen O hO
  have happ : ∀ p t, φ (C (p, t)) = C' (α p, t) := fun p t => by
    change C' (α (invFun C (C (p, t))).1, (invFun C (C (p, t))).2) = _
    rw [leftInverse_invFun h.injective]
  have hsrc : φ.source = O := by
    have hP : P.source = range C := by
      simp [P, e, e', PartialDiffeomorph.trans, PartialDiffeomorph.symm,
        IsLocalDiffeomorph.toPartialDiffeomorphOfInjective, Diffeomorph.toPartialDiffeomorph,
        OpenPartialHomeomorph.trans]
    change P.source ∩ O = O
    exact inter_eq_right.2 (hP ▸ image_subset_range _ _)
  refine ⟨φ, ⟨P.contMDiffOn.mono inter_subset_left, P.symm.contMDiffOn.mono inter_subset_left,
    ?_, ?_, ?_⟩, fun p t ht => ⟨hsrc ▸ ⟨(p, t), ⟨mem_univ _, abs_lt.1 ht⟩, rfl⟩, happ p t⟩⟩
  · rw [hk0, hsrc]
    rintro _ ⟨p, rfl⟩
    exact ⟨(p, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  · rw [hk0, hk0', ← range_comp]
    exact (congrArg range (funext fun p => happ p 0)).trans
      (α.surjective.range_comp fun p => C' (p, 0))
  · intro x hx
    obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hsrc ▸ hx
    have ht' : |t| ≤ 1 / 2 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
    rw [happ, hk _ _ ht', hk' _ _ ht']

/-- The homomorphisms to `ℤ/2` of the level zero count the curves of a maximal cut system. -/
theorem homTwoCard_level [ConnectedSpace S.carrier] {g : ℕ} (h : IsSideCollar C V)
    (v : CutVertex g S.carrier) :
    homTwoCard (range fun p => C (p, 0)) = 2 ^ (2 * g) := by
  obtain ⟨e, -⟩ := v.exists_diffeomorph_standardSurface
  have hc : IsEmbedding fun p => C (p, 0) :=
    (((h.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun p => C (p, (0 : ℝ)))).isClosedEmbedding
        fun p q e => congrArg Prod.fst (h.injective e)).isEmbedding
  rw [← homTwoCard_congr hc.toHomeomorph, homTwoCard_congr e.toHomeomorph]
  exact StandardSurface.homTwoCard_surface g

/-- A diffeomorphism of two surfaces carrying a maximal cut system of curves null-homotopic in
one closed side to curves null-homotopic in another extends over the closed sides. -/
theorem exists_extension_sphere
    [ConnectedSpace S.carrier] [ConnectedSpace S'.carrier]
    {g : ℕ} (h : IsSideCollar C V) (h' : IsSideCollar C' V')
    (α : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.carrier) (x : CutVertex g S.carrier)
    (hd : ∀ i, ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure V) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = C (x.curve i t, 0))
    (hd' : ∀ i, ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure V') ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = C' (α (x.curve i t), 0)) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) SphereThree SphereThree ∞) (δ : ℝ), 0 < δ ∧
      closure V ⊆ Ψ.source ∧ Ψ '' closure V = closure V' ∧
      ∀ p t, |t| < δ → C (p, t) ∈ Ψ.source ∧ Ψ (C (p, t)) = C' (α p, t) := by
  obtain ⟨k, hk, hkb, hk1, -, hk0, hkn⟩ := h.exists_regularSide
  obtain ⟨k', hk', hkb', hk1', -, hk0', hkn'⟩ := h'.exists_regularSide
  obtain ⟨φ, hφ, hφC⟩ := h.exists_sideGerm h' α hk0 hk0' hkn hkn'
  choose b hb hbt hbs hbi hbl using
    fun i => h.exists_bandMap S.orientation (x.curve i)
  have hne : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_trans (by norm_num) hz.1)
  have hexp : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * t) = z :=
    fun z hz => by
      refine ⟨z.arg / (2 * Real.pi), ?_⟩
      have hz' := Complex.norm_mul_exp_arg_mul_I z
      rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at hz'
      refine Eq.trans (congrArg Complex.exp ?_) hz'
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
  have hkzero : ∀ p, k (C (p, 0)) = 0 := fun p => hk0.superset (mem_range_self p)
  have hcirc : ∀ i, (fun z => C (b i z, 0)) '' sphere 0 1 =
      (fun p => C (p, 0)) '' (x.curve i).range := fun i => by rw [← hb i, image_image]
  have hCi : Injective fun p => C (p, (0 : ℝ)) := fun p q e => congrArg Prod.fst (h.injective e)
  have hCc : Continuous fun p => C (p, (0 : ℝ)) :=
    h.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨Ψ, hΨ, hΨ', hsrc, himg, heq⟩ := Chartwise.exists_extension_side hk hk' hkb hkb' hφ
    (r := 1 / 2) (R := 2)
    (by norm_num) (by norm_num) (by norm_num) (fun i z => C (b i z, 0))
    (fun i => (hbs i).mono hne) (fun i => (hbi i).mono hne) (fun i z hz => hbl i z (hne z hz))
    (fun i z _ => hkzero _)
    (fun i j hij => by
      simp only [hcirc]
      exact (disjoint_image_iff hCi).2 (x.isCutSystem.1 hij))
    (by
      simp only [hcirc]
      rw [hk0, ← image_iUnion, ← image_univ (f := fun p => C (p, 0)),
        ← image_sdiff hCi, ← compl_eq_univ_sdiff]
      exact x.isCutSystem.2.image _ hCc.continuousOn)
    ((congrArg (fun A : Set SphereThree => homTwoCard A) hk0).trans (h.homTwoCard_level x)).le
    (fun i => by
      obtain ⟨D, hD, hin, heq⟩ := hd i
      refine ⟨D, hD, fun z hz => hk1.superset (hin z hz), fun z hz => ?_⟩
      obtain ⟨t, rfl⟩ := hexp z (mem_sphere_zero_iff_norm.2 hz)
      simp only [hbt, heq])
    (fun i => by
      obtain ⟨D, hD, hin, heq⟩ := hd' i
      refine ⟨D, hD, fun z hz => hk1'.superset (hin z hz), fun z hz => ?_⟩
      obtain ⟨t, rfl⟩ := hexp z (mem_sphere_zero_iff_norm.2 hz)
      rw [heq, (hφC (b i _) 0 (by norm_num)).2, hbt])
  obtain ⟨O, hO, hlev, hOeq⟩ := (eventually_nhdsSet_iff_exists.1 heq)
  -- a band of the collar in which all holds
  set G := {z : S.carrier × ℝ | C z ∈ O ∩ Ψ.source ∧ |z.2| < 1 / 2}
  have hG : IsOpen G := ((hO.inter Ψ.open_source).preimage
    h.isLocalDiffeomorph.contMDiff.continuous).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  obtain ⟨u, v, -, hv, hu0, hv0, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) hG (fun ⟨p, t⟩ hpt => by
      obtain rfl : t = 0 := hpt.2
      exact ⟨⟨hlev (hkzero p), hsrc (hkzero p).ge⟩, by norm_num⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨⟨Ψ.toPartialEquiv, Ψ.open_source, Ψ.open_target, hΨ, hΨ'⟩, δ, hδ, hk1 ▸ hsrc, ?_,
    fun p t ht => ?_⟩
  · rw [← hk1, ← hk1']
    exact himg
  · obtain ⟨⟨hpO, hps⟩, hp2⟩ := huv (mk_mem_prod (hu0 (mem_univ p)) (hball
      (by simpa [Real.dist_eq] using ht : t ∈ ball (0 : ℝ) δ)))
    exact ⟨hps, (hOeq _ hpO).trans (hφC p t hp2).2⟩

end IsSideCollar

end Canon
