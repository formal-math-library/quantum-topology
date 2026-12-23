import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleNormalise
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps

/-!
# Duality between the complexes of a diagram and of its mirror image

`mirrorDual` is the signed reindexing along the matching of a diagram with its mirror image, so
chain maps between two diagrams correspond to chain maps between the mirror images in the opposite
direction, and homotopic ones to homotopic ones.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator LinearMap

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- The generator of a diagram that a generator of its mirror image is dual to. -/
noncomputable def mirrorGenerator (D : LinkDiagram) :
    KhovanovGenerator D.mirror.toUnorientedDiagram ≃ KhovanovGenerator D.toUnorientedDiagram :=
  (SlotMatch.ofMirror D).generatorEquiv exchangeLabel

variable (R) in
/-- `mirrorDual` as a linear equivalence. -/
noncomputable def mirrorEquiv (D : LinkDiagram) :
    (KhovanovGenerator D.toUnorientedDiagram → R) ≃ₗ[R]
      (KhovanovGenerator D.mirror.toUnorientedDiagram → R) :=
  (signedReindex R (mirrorGenerator D) fun g => SlotMatch.laterCount g.state).symm

theorem laterCount_eq {D : UnorientedDiagram} (B : Finset (Fin D.numCrossings)) :
    SlotMatch.laterCount B = ∑ c ∈ B, (D.numCrossings - 1 - c.val) :=
  Finset.sum_congr rfl fun c _ => by
    rw [← Fin.card_Ioi]
    exact congrArg _ (Finset.ext fun x => by simp)

theorem mirrorGenerator_state (g : KhovanovGenerator D.mirror.toUnorientedDiagram) :
    (mirrorGenerator D g).state = (g.stateᶜ : Finset (Fin D.mirror.numCrossings)) := by
  refine Finset.ext fun c => ?_
  have h := (SlotMatch.ofMirror D).mem_stateEquiv g.state c
  rw [show (SlotMatch.ofMirror D).flips = true from rfl] at h
  refine h.trans (Iff.trans ?_ (Finset.mem_compl (s := g.state) (a := c)).symm)
  exact ⟨fun h' hc => absurd (h'.1 hc) (by decide), fun hc => iff_of_false hc (by decide)⟩

theorem mirrorDual_apply (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (g' : KhovanovGenerator D.mirror.toUnorientedDiagram) :
    mirrorDual R D v g' = (-1) ^ SlotMatch.laterCount g'.state * v (mirrorGenerator D g') := by
  simp only [mirrorDual, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (mirrorGenerator D g'), if_pos, laterCount_eq]
  · rfl
  · refine ⟨?_, fun p => ?_⟩
    · exact (compl_compl g'.state).symm.trans (congrArg compl (mirrorGenerator_state g').symm)
    · exact ((congrArg exchangeLabel ((SlotMatch.ofMirror D).generatorEquiv_label exchangeLabel
        g' p)).trans (Equiv.swap_apply_self _ _ _)).symm
  · intro g _ hg
    rw [if_neg, zero_mul]
    rintro ⟨hs, hl⟩
    refine hg (generator_ext ?_ fun q => ?_)
    · exact ((compl_compl g.state).symm.trans (congrArg compl hs.symm)).trans
        (mirrorGenerator_state g').symm
    · obtain ⟨p, rfl⟩ := (SlotMatch.ofMirror D).point.surjective q
      refine Eq.trans ?_ ((SlotMatch.ofMirror D).generatorEquiv_label exchangeLabel g' p).symm
      exact ((congrArg exchangeLabel (hl p)).trans (Equiv.swap_apply_self _ _ _)).symm
  · simp

theorem mirrorGenerator_label (g : KhovanovGenerator D.mirror.toUnorientedDiagram)
    (p : MarkedPoint D.mirror.toUnorientedDiagram) :
    (mirrorGenerator D g).label (markedCircle (mirrorPoint D p) (mirrorGenerator D g).state) =
      exchangeLabel (g.label (markedCircle p g.state)) :=
  (SlotMatch.ofMirror D).generatorEquiv_label exchangeLabel g p

theorem mirrorPoint_surjective (D : LinkDiagram) : Function.Surjective (mirrorPoint D) :=
  (SlotMatch.ofMirror D).point.surjective

theorem mirrorEquiv_single (g : KhovanovGenerator D.mirror.toUnorientedDiagram) :
    mirrorEquiv R D (Pi.single (mirrorGenerator D g) 1) =
      (-1 : R) ^ SlotMatch.laterCount g.state • Pi.single g 1 := by
  funext z
  show (-1 : R) ^ SlotMatch.laterCount z.state * _ = _
  by_cases hz : z = g
  · subst hz; simp
  · simp [hz]

theorem mirrorEquiv_symm_single (g : KhovanovGenerator D.mirror.toUnorientedDiagram) :
    (mirrorEquiv R D).symm (Pi.single g 1) =
      (-1 : R) ^ SlotMatch.laterCount g.state • Pi.single (mirrorGenerator D g) 1 := by
  funext z
  obtain ⟨z, rfl⟩ := (mirrorGenerator D).surjective z
  show signedReindex R (mirrorGenerator D) (fun g => SlotMatch.laterCount g.state) _ _ = _
  rw [signedReindex_apply]
  by_cases hz : z = g
  · subst hz; simp
  · simp [hz]

theorem mirrorDual_eq : mirrorDual R D = (mirrorEquiv R D).toLinearMap :=
  LinearMap.ext fun v => funext fun g' => mirrorDual_apply v g'

theorem mirrorEquiv_differential (hD : D.IsPlanar)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    mirrorEquiv R D (khovanovDifferential R D v) =
      transposeMap (khovanovDifferential R D.mirror) (mirrorEquiv R D v) := by
  obtain ⟨u, rfl⟩ := (mirrorEquiv R D).symm.surjective v
  rw [LinearEquiv.apply_symm_apply]
  refine (mirrorEquiv R D).symm.injective ?_
  rw [LinearEquiv.symm_apply_apply]
  refine (signedReindex_intertwines (mirrorGenerator D)
    (fun g => SlotMatch.laterCount g.state) (fun g k => ?_) u).symm
  rw [khovanovDifferential, khovanovDifferential, bracketDifferential_single, transposeMap_single,
    bracketDifferential_single]
  exact (SlotMatch.ofMirror D).differentialCoeff_of_flips rfl strictMono_id
    ((D.isPlanar_rotate_iff _).2 hD) hD g k

theorem dotProduct_transposeMap {E E' : UnorientedDiagram}
    (T : (KhovanovGenerator E → R) →ₗ[R] (KhovanovGenerator E' → R))
    (a : KhovanovGenerator E' → R) (b : KhovanovGenerator E → R) :
    transposeMap T a ⬝ᵥ b = a ⬝ᵥ T b := by
  rw [transposeMap_eq, Matrix.toLin'_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    LinearMap.toMatrix'_mulVec]

/-- The map of diagrams that is dual to a map of their mirror images. -/
noncomputable def mirrorAdjoint
    (T : (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.mirror.toUnorientedDiagram → R)) :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  (mirrorEquiv R D').symm.toLinearMap ∘ₗ transposeMap T ∘ₗ (mirrorEquiv R D).toLinearMap

/-- The map of mirror images that is dual to a map of diagrams. -/
noncomputable def mirrorCoadjoint
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)) :
    (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.mirror.toUnorientedDiagram → R) :=
  transposeMap ((mirrorEquiv R D').toLinearMap ∘ₗ φ ∘ₗ (mirrorEquiv R D).symm.toLinearMap)

theorem mirrorAdjoint_pairing
    (T : (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.mirror.toUnorientedDiagram → R))
    (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D'.mirror.toUnorientedDiagram → R) :
    mirrorDual R D' (mirrorAdjoint T v) ⬝ᵥ w = mirrorDual R D v ⬝ᵥ T w := by
  simp [mirrorDual_eq, mirrorAdjoint, dotProduct_transposeMap]

theorem transposeMap_transposeMap {E E' : UnorientedDiagram}
    (T : (KhovanovGenerator E → R) →ₗ[R] (KhovanovGenerator E' → R)) :
    transposeMap (transposeMap T) = T :=
  (Pi.basisFun R _).ext fun x => funext fun y => by
    simp [transposeMap_single]

theorem mirrorAdjoint_coadjoint
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)) :
    mirrorAdjoint (mirrorCoadjoint φ) = φ := by
  rw [mirrorAdjoint, mirrorCoadjoint, transposeMap_transposeMap]
  exact LinearMap.ext fun v => by simp

theorem mirrorCoadjoint_pairing
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R))
    (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D'.mirror.toUnorientedDiagram → R) :
    mirrorDual R D' (φ v) ⬝ᵥ w = mirrorDual R D v ⬝ᵥ mirrorCoadjoint φ w := by
  conv_lhs => rw [← mirrorAdjoint_coadjoint φ]
  exact mirrorAdjoint_pairing _ v w

theorem mirrorAdjoint_comp {D'' : LinkDiagram}
    (T : (KhovanovGenerator D''.mirror.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.mirror.toUnorientedDiagram → R))
    (U : (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.mirror.toUnorientedDiagram → R)) :
    mirrorAdjoint (U ∘ₗ T) = mirrorAdjoint T ∘ₗ mirrorAdjoint (D := D) U := by
  refine LinearMap.ext fun v => ?_
  simp [mirrorAdjoint, transposeMap_comp]

theorem mirrorAdjoint_id :
    mirrorAdjoint (LinearMap.id : (KhovanovGenerator D.mirror.toUnorientedDiagram → R) →ₗ[R] _) =
      LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp [mirrorAdjoint, transposeMap_id]

theorem mirrorAdjoint_differential (hD : D.IsPlanar) :
    mirrorAdjoint (khovanovDifferential R D.mirror) = khovanovDifferential R D := by
  refine LinearMap.ext fun v => (mirrorEquiv R D).injective ?_
  rw [mirrorEquiv_differential hD]
  simp [mirrorAdjoint]

/-- Homotopic maps of mirror images have homotopic duals. -/
theorem AreChainHomotopic.mirrorAdjoint (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {T U : (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.mirror.toUnorientedDiagram → R)}
    (h : AreChainHomotopic R D'.mirror D.mirror T U) :
    AreChainHomotopic R D D' (mirrorAdjoint T) (mirrorAdjoint U) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨LinkHomology.mirrorAdjoint l, ?_⟩
  conv_rhs => rw [← mirrorAdjoint_differential hD, ← mirrorAdjoint_differential hD',
    ← mirrorAdjoint_comp, ← mirrorAdjoint_comp]
  refine LinearMap.ext fun v => ?_
  have := congr(transposeMap $hl (mirrorEquiv R D v))
  simp [LinkHomology.mirrorAdjoint, transposeMap_sub, transposeMap_add] at this ⊢
  rw [← map_sub, this, map_add, add_comm]

theorem mirrorGenerator_degrees (g : KhovanovGenerator D.mirror.toUnorientedDiagram) :
    (mirrorGenerator D g).homologicalDegree = -g.homologicalDegree ∧
      (mirrorGenerator D g).quantumDegree = -g.quantumDegree := by
  have hc : ((mirrorGenerator D g).state.card : ℤ) = D.numCrossings - g.state.card := by
    have hle : g.state.card ≤ D.numCrossings := g.state.card_le_univ.trans (Fintype.card_fin _).le
    exact (congrArg Nat.cast ((congrArg Finset.card (mirrorGenerator_state g)).trans
      ((Finset.card_compl _).trans (congrArg (· - _) (Fintype.card_fin _))))).trans
        (Nat.cast_sub hle)
  have hn : D.numPositive + D.numNegative = D.numCrossings := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin D.numCrossings))) (fun c => D.isPositive c = true)
    simpa [LinkDiagram.numPositive, LinkDiagram.numNegative] using this
  have hp : D.mirror.numPositive = D.numNegative ∧ D.mirror.numNegative = D.numPositive := by
    constructor
    · show (Finset.univ.filter fun c : Fin D.numCrossings => (!D.isPositive c) = true).card =
        (Finset.univ.filter fun c : Fin D.numCrossings => D.isPositive c = false).card
      exact congrArg Finset.card (Finset.filter_congr fun c _ => by simp)
    · show (Finset.univ.filter fun c : Fin D.numCrossings => (!D.isPositive c) = false).card =
        (Finset.univ.filter fun c : Fin D.numCrossings => D.isPositive c = true).card
      exact congrArg Finset.card (Finset.filter_congr fun c _ => by simp)
  have hdeg : ∑ C, ((mirrorGenerator D g).label C).degree = -∑ C, (g.label C).degree := by
    refine ((SlotMatch.ofMirror D).sum_degree_label exchangeLabel g).trans ?_
    simp only [exchangeLabel_degree, Finset.sum_neg_distrib]
  simp only [homologicalDegree, quantumDegree, bracketHeight, bracketDegree, hc, hdeg, hp]
  omega

theorem isKhovanovChainMap_iff_single
    {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)} :
    IsKhovanovChainMap R D D' 0 φ ↔
      (∀ g g', (g'.homologicalDegree ≠ g.homologicalDegree ∨
        g'.quantumDegree ≠ g.quantumDegree) → φ (Pi.single g 1) g' = 0) ∧
      khovanovDifferential R D' ∘ₗ φ = φ ∘ₗ khovanovDifferential R D := by
  refine and_congr_left' ⟨fun h g g' hne => ?_, fun h i j => ?_⟩
  · refine h g.homologicalDegree g.quantumDegree
      (Submodule.mem_map_of_mem (single_mem_supportedChains ⟨rfl, rfl⟩ 1)) g' ?_
    rw [add_zero]
    tauto
  · rintro _ ⟨v, hv, rfl⟩
    refine map_mem_of_mem_supportedChains (T := φ) (fun g hg => ?_) hv
    intro g' hg'
    refine h g g' ?_
    rw [hg.1, hg.2]
    rw [add_zero] at hg'
    tauto

/-- The dual of a chain map of mirror images is a chain map. -/
theorem isKhovanovChainMap_mirrorAdjoint (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {T : (KhovanovGenerator D'.mirror.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.mirror.toUnorientedDiagram → R)}
    (hT : IsKhovanovChainMap R D'.mirror D.mirror 0 T) :
    IsKhovanovChainMap R D D' 0 (mirrorAdjoint T) := by
  refine isKhovanovChainMap_iff_single.2 ⟨fun g g' hne => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (mirrorGenerator D).surjective g
    obtain ⟨y, rfl⟩ := (mirrorGenerator D').surjective g'
    show (signedReindex R (mirrorGenerator D') fun g => SlotMatch.laterCount g.state)
      (transposeMap T (mirrorEquiv R D _)) (mirrorGenerator D' y) = 0
    rw [mirrorEquiv_single, map_smul, signedReindex_apply, Pi.smul_apply, transposeMap_single,
      (isKhovanovChainMap_iff_single.1 hT).1, smul_zero, mul_zero]
    rw [(mirrorGenerator_degrees x).1, (mirrorGenerator_degrees x).2,
      (mirrorGenerator_degrees y).1, (mirrorGenerator_degrees y).2] at hne
    omega
  · rw [← mirrorAdjoint_differential hD, ← mirrorAdjoint_differential hD', ← mirrorAdjoint_comp,
      ← mirrorAdjoint_comp, hT.2]

/-- The dual of a chain map is a chain map of mirror images. -/
theorem isKhovanovChainMap_mirrorCoadjoint (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hφ : IsKhovanovChainMap R D D' 0 φ) :
    IsKhovanovChainMap R D'.mirror D.mirror 0 (mirrorCoadjoint φ) := by
  refine isKhovanovChainMap_iff_single.2 ⟨fun y x hne => ?_, ?_⟩
  · rw [mirrorCoadjoint, transposeMap_single]
    show mirrorEquiv R D' (φ ((mirrorEquiv R D).symm (Pi.single x 1))) y = 0
    rw [mirrorEquiv_symm_single, map_smul, map_smul, Pi.smul_apply]
    show _ • ((-1 : R) ^ SlotMatch.laterCount y.state * φ _ (mirrorGenerator D' y)) = 0
    rw [(isKhovanovChainMap_iff_single.1 hφ).1, mul_zero, smul_zero]
    rw [(mirrorGenerator_degrees x).1, (mirrorGenerator_degrees x).2,
      (mirrorGenerator_degrees y).1, (mirrorGenerator_degrees y).2]
    omega
  · refine LinearMap.ext fun w => funext fun x => ?_
    obtain ⟨v, hv⟩ := (mirrorEquiv R D).surjective (Pi.single x 1)
    rw [← single_one_dotProduct x (LinearMap.comp _ _ w), ← single_one_dotProduct x
      (LinearMap.comp (mirrorCoadjoint φ) _ w), ← hv]
    have e : ∀ u, mirrorEquiv R D v ⬝ᵥ khovanovDifferential R D.mirror u =
        mirrorEquiv R D (khovanovDifferential R D v) ⬝ᵥ u := fun u => by
      rw [mirrorEquiv_differential hD, dotProduct_transposeMap]
    have e' : ∀ z u, mirrorEquiv R D' z ⬝ᵥ khovanovDifferential R D'.mirror u =
        mirrorEquiv R D' (khovanovDifferential R D' z) ⬝ᵥ u := fun z u => by
      rw [mirrorEquiv_differential hD', dotProduct_transposeMap]
    have p : ∀ z u, mirrorEquiv R D z ⬝ᵥ mirrorCoadjoint φ u = mirrorEquiv R D' (φ z) ⬝ᵥ u :=
      fun z u => by simpa [mirrorDual_eq] using (mirrorCoadjoint_pairing φ z u).symm
    simp only [LinearMap.comp_apply, e, p, e',
      hφ.differential_apply]

end Canon.LinkHomology
