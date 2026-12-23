import Canon.Other.Proofs.Lemmas.LinkHomology.BracketSymmetry
import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# Relabellings, births and deaths give chain maps

A relabelling of planar diagrams gives a chain map of degree `0`; the birth and the death of a
circle give chain maps of degree `1` on every code.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- A map is a chain map of degree `s` if it is one on each generator. -/
theorem isKhovanovChainMap_of_single {s : ℤ}
    {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hdeg : ∀ g g', φ (Pi.single g 1) g' ≠ 0 →
      g'.homologicalDegree = g.homologicalDegree ∧ g'.quantumDegree = g.quantumDegree + s)
    (hd : ∀ g, khovanovDifferential R D' (φ (Pi.single g 1)) =
      φ (khovanovDifferential R D (Pi.single g 1))) :
    IsKhovanovChainMap R D D' s φ := by
  refine ⟨fun i j => ?_, LinearMap.ext fun v => eqOn_supportedChains (P := fun _ => True)
    (T := khovanovDifferential R D' ∘ₗ φ) (T' := φ ∘ₗ khovanovDifferential R D)
    (fun g _ => hd g) fun _ hg => absurd trivial hg⟩
  rintro _ ⟨v, hv, rfl⟩
  refine map_mem_of_mem_supportedChains (T := φ) (fun g hg => ?_) hv
  intro g' hg'
  by_contra hne
  obtain ⟨h₁, h₂⟩ := hdeg g g' hne
  exact hg' ⟨h₁.trans hg.1, h₂.trans (by rw [hg.2])⟩

section Relabelling

variable (M : D.Relabelling D')

/-- A relabelling as a match of slots. -/
def _root_.Canon.LinkDiagram.Relabelling.slotMatch :
    SlotMatch D.toUnorientedDiagram D'.toUnorientedDiagram where
  crossing := M.crossing
  shift _ := 0
  free := M.circle
  flips := false
  shift_mod _ := rfl
  edge_eq x := by simpa [Prod.map] using M.edge_eq x

theorem slotMatch_point : ⇑M.slotMatch.point = M.point := by
  funext z
  rcases z with ⟨c, v⟩ | i <;>
    simp [SlotMatch.point, SlotMatch.slot_apply, LinkDiagram.Relabelling.point,
      LinkDiagram.Relabelling.slotMatch]

/-- The image of a generator under a relabelling, entry by entry. -/
theorem relabelChains_single (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator D'.toUnorientedDiagram) :
    relabelChains R M (Pi.single g 1) g' =
      (-1) ^ inversionsOn M.crossing g.state *
        transferChains R ∅ ∅ ∅ ∅ M.crossing M.point (Pi.single g 1) g' := by
  have h : ∀ f : KhovanovGenerator D.toUnorientedDiagram → R,
      (LinearMap.pi fun k => f k • LinearMap.proj k : _ →ₗ[R] _) (Pi.single g 1) =
        f g • (Pi.single g 1 : KhovanovGenerator D.toUnorientedDiagram → R) := by
    intro f
    ext k
    by_cases hk : k = g <;> simp [hk]
  rw [relabelChains, LinearMap.comp_apply, h, map_smul, Pi.smul_apply, smul_eq_mul]

variable (R) in
/-- The chain map of a relabelling permutes the generators with signs. -/
theorem relabelChains_eq : relabelChains R M = (signedReindex R
    (M.slotMatch.generatorEquiv (Equiv.refl _))
      fun g => inversionsOn M.crossing g.state).toLinearMap := by
  set G := M.slotMatch.generatorEquiv (Equiv.refl _)
  have hstate : ∀ g, (G g).state = g.state.image M.crossing := fun g => by
    simp [G, SlotMatch.generatorEquiv_state, SlotMatch.stateEquiv,
      LinkDiagram.Relabelling.slotMatch, Finset.map_eq_image]
  have hlabel : ∀ g p, (G g).label (markedCircle (M.point p) (G g).state) =
      g.label (markedCircle p g.state) := fun g p => by
    have h := M.slotMatch.generatorEquiv_label (Equiv.refl _) g p
    rw [slotMatch_point] at h
    exact h
  refine LinearMap.ext fun v => funext fun g' => ?_
  obtain ⟨g, rfl⟩ := G.surjective g'
  rw [LinearEquiv.coe_coe, signedReindex_apply]
  simp only [relabelChains, transferChains, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.inter_empty, Finset.sdiff_empty, true_and,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single g]
  · rw [if_pos ⟨hstate g, hlabel g⟩]
    simp
  · rintro k - hk
    refine if_neg fun ⟨hs, hl⟩ => hk (generator_ext ?_ fun p => ?_)
    · rw [hstate] at hs
      exact (Finset.image_injective M.crossing.injective hs).symm
    · rw [← hl p, hlabel]
  · exact fun h => absurd (Finset.mem_univ g) h

include M in
theorem numPositive_eq_of_relabelling : D'.numPositive = D.numPositive := by
  rw [LinkDiagram.numPositive, LinkDiagram.numPositive,
    ← Finset.card_map M.crossing.toEmbedding]
  congr 1
  ext c
  obtain ⟨c, rfl⟩ := M.crossing.surjective c
  simp [M.isPositive_eq]

include M in
theorem numNegative_eq_of_relabelling : D'.numNegative = D.numNegative := by
  rw [LinkDiagram.numNegative, LinkDiagram.numNegative,
    ← Finset.card_map M.crossing.toEmbedding]
  congr 1
  ext c
  obtain ⟨c, rfl⟩ := M.crossing.surjective c
  simp [M.isPositive_eq]

/-- The chain map of a relabelling of planar diagrams has degree zero and commutes with the
differentials on the nose. -/
theorem isKhovanovChainMap_relabelChains (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    IsKhovanovChainMap R D D' 0 (relabelChains R M) := by
  set G := M.slotMatch.generatorEquiv (Equiv.refl _) with hG
  have hf : M.slotMatch.flips = false := rfl
  refine isKhovanovChainMap_of_single (fun g g' hne => ?_) fun g => ?_
  · rw [relabelChains_eq, LinearEquiv.coe_coe, ← hG] at hne
    obtain ⟨k, rfl⟩ := G.surjective g'
    rw [signedReindex_apply] at hne
    obtain rfl : k = g := by_contra fun e => hne (by simp [e])
    have hc : (G k).state.card = k.state.card := by
      simp [G, SlotMatch.generatorEquiv_state, SlotMatch.stateEquiv, hf]
    have hdeg : (G k).bracketDegree = k.bracketDegree :=
      congrArg₂ (· + ·) (M.slotMatch.sum_degree_label _ k) (congrArg _ hc)
    simp [homologicalDegree, quantumDegree, bracketHeight, hc, hdeg,
      numPositive_eq_of_relabelling M, numNegative_eq_of_relabelling M]
  · rw [relabelChains_eq, LinearEquiv.coe_coe, khovanovDifferential, khovanovDifferential]
    refine (signedReindex_intertwines _ _ (fun g k => ?_) _).symm
    rw [bracketDifferential_single, bracketDifferential_single]
    exact M.slotMatch.differentialCoeff_of_not_flips 0 0 hf hD hD' g k

end Relabelling

section NewCircle

/-- The generator with the label `ℓ` on the new circle and the labels of `g` elsewhere. -/
def extendLabel (g : KhovanovGenerator D.toUnorientedDiagram) (ℓ : KhovanovLabel) :
    KhovanovGenerator D.addCircle.toUnorientedDiagram :=
  ⟨g.state, Sum.elim (fun C => g.label (.inl C))
    (Fin.lastCases ℓ fun i : Fin D.numFreeCircles => g.label (.inr i))⟩

theorem extendLabel_last (g : KhovanovGenerator D.toUnorientedDiagram) (ℓ : KhovanovLabel) :
    (extendLabel g ℓ).label (.inr (Fin.last D.numFreeCircles)) = ℓ :=
  show Fin.lastCases (motive := fun _ => KhovanovLabel) ℓ
    (fun i : Fin D.numFreeCircles => g.label (.inr i)) (Fin.last _) = ℓ from Fin.lastCases_last

theorem extendLabel_castSucc (g : KhovanovGenerator D.toUnorientedDiagram) (ℓ : KhovanovLabel)
    (i : Fin D.numFreeCircles) :
    (extendLabel g ℓ).label (.inr i.castSucc) = g.label (.inr i) :=
  show Fin.lastCases (motive := fun _ => KhovanovLabel) ℓ
    (fun i : Fin D.numFreeCircles => g.label (.inr i)) i.castSucc = g.label (.inr i) from
    Fin.lastCases_castSucc i

/-- A generator of the diagram with one more circle is one of the diagram with a label. -/
def extendEquiv (D : LinkDiagram) :
    KhovanovGenerator D.toUnorientedDiagram × KhovanovLabel ≃
      KhovanovGenerator D.addCircle.toUnorientedDiagram where
  toFun p := extendLabel p.1 p.2
  invFun g' := (⟨g'.state, Sum.elim (fun C => g'.label (.inl C))
    fun i => g'.label (.inr i.castSucc)⟩, g'.label (.inr (Fin.last D.numFreeCircles)))
  left_inv := by
    rintro ⟨⟨B, l⟩, ℓ⟩
    refine Prod.ext ?_ (extendLabel_last _ _)
    refine congrArg (KhovanovGenerator.mk B) (funext fun C => ?_)
    rcases C with C | i
    · rfl
    · exact extendLabel_castSucc ⟨B, l⟩ ℓ i
  right_inv := by
    rintro ⟨B, l⟩
    refine congrArg (KhovanovGenerator.mk B) (funext fun C => ?_)
    rcases C with C | i
    · rfl
    · induction i using Fin.lastCases with
      | last => exact extendLabel_last _ _
      | cast i => exact extendLabel_castSucc _ _ i

theorem agreeOffNewCircle_extendLabel_iff (g k : KhovanovGenerator D.toUnorientedDiagram)
    (ℓ : KhovanovLabel) : AgreeOffNewCircle D g (extendLabel k ℓ) ↔ g = k := by
  constructor
  · rintro ⟨hs, hl⟩
    refine (generator_ext (g := k) hs fun p => ?_).symm
    rw [← hl p]
    rcases p with x | i
    · rfl
    · exact (extendLabel_castSucc k ℓ i).symm
  · rintro rfl
    refine ⟨rfl, fun p => ?_⟩
    rcases p with x | i
    · rfl
    · exact extendLabel_castSucc g ℓ i

/-- A birth puts the unit on the new circle. -/
theorem birthChains_apply (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (g : KhovanovGenerator D.toUnorientedDiagram) (ℓ : KhovanovLabel) :
    birthChains R D v (extendLabel g ℓ) = frobeniusUnit ℓ * v g := by
  simp only [birthChains, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp [agreeOffNewCircle_extendLabel_iff, extendLabel_last, ite_mul]

/-- A death reads off the chains with `x` on the circle that dies. -/
theorem deathChains_apply (w : KhovanovGenerator D.addCircle.toUnorientedDiagram → R)
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    deathChains R D w g = w (extendLabel g .x) := by
  simp only [deathChains, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← (extendEquiv D).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single g]
  · simp [extendEquiv, agreeOffNewCircle_extendLabel_iff, extendLabel_last, sum_label,
      frobeniusCounit]
  · intro k _ hk
    simp [extendEquiv, agreeOffNewCircle_extendLabel_iff, Ne.symm hk]
  · simp

theorem differentialCoeff_extendLabel (h t : R) (g k : KhovanovGenerator D.toUnorientedDiagram)
    (a b : KhovanovLabel) :
    differentialCoeff h t (extendLabel g a) (extendLabel k b) =
      if a = b then differentialCoeff h t g k else 0 := by
  by_cases hab : a = b
  · subst hab
    have hlab : ∀ (u : KhovanovGenerator D.toUnorientedDiagram) p,
        (extendLabel u a).label (markedCircle (keptPoint D p) (extendLabel u a).state) =
          u.label (markedCircle p u.state) := fun u p =>
      ((agreeOffNewCircle_extendLabel_iff u u a).2 rfl).2 p
    have hcircles : ∀ B : Finset (Fin D.numCrossings), CirclesAgree (keptPoint D) B B := by
      rintro B (x | i) (y | j)
      · exact ⟨fun h => congrArg Sum.inl (Sum.inl.inj h), fun h => congrArg Sum.inl (Sum.inl.inj h)⟩
      · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
      · exact ⟨fun h => absurd h Sum.inr_ne_inl, fun h => absurd h Sum.inr_ne_inl⟩
      · exact ⟨fun h => congrArg Sum.inr (Fin.castSucc_injective _ (Sum.inr.inj h)),
          fun h => congrArg Sum.inr (congrArg Fin.castSucc (Sum.inr.inj h))⟩
    have hcover : ∀ q : MarkedPoint D.addCircle.toUnorientedDiagram,
        (∃ p, markedCircle q g.state = markedCircle (keptPoint D p) g.state ∧
          markedCircle q k.state = markedCircle (keptPoint D p) k.state) ∨
        (extendLabel g a).label (markedCircle q (extendLabel g a).state) =
          (extendLabel k a).label (markedCircle q (extendLabel k a).state) := by
      rintro (x | i)
      · exact .inl ⟨.inl x, rfl, rfl⟩
      · revert i
        show ∀ i : Fin (D.numFreeCircles + 1), _
        intro i
        induction i using Fin.lastCases with
        | last => exact .inr ((extendLabel_last g a).trans (extendLabel_last k a).symm)
        | cast i => exact .inl ⟨.inr i, rfl, rfl⟩
    rw [if_pos rfl]
    unfold differentialCoeff
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    exact edgeCoeff_transport (φ := keptPoint D) (c := c) (hcircles g.state) (hcircles k.state)
      (hlab g) (hlab k) (fun _ => rfl) hcover
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun c _ => ite_eq_right_iff.2 fun _ => ?_
    rw [show edgeCoeff h t c (extendLabel g a) (extendLabel k b) = 0 from
      if_neg fun he => hab (((extendLabel_last g a).symm.trans
        (he.2 (Fin.last D.numFreeCircles))).trans (extendLabel_last k b)), mul_zero]

theorem differential_extendLabel (h t : R)
    (w : KhovanovGenerator D.addCircle.toUnorientedDiagram → R)
    (k : KhovanovGenerator D.toUnorientedDiagram) (b : KhovanovLabel) :
    bracketDifferential R D.addCircle.toUnorientedDiagram h t w (extendLabel k b) =
      bracketDifferential R D.toUnorientedDiagram h t (fun g => w (extendLabel g b)) k := by
  simp only [bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  rw [← (extendEquiv D).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [extendEquiv, differentialCoeff_extendLabel, ite_mul]

theorem quantumDegree_extendLabel (g : KhovanovGenerator D.toUnorientedDiagram)
    (ℓ : KhovanovLabel) : (extendLabel g ℓ).quantumDegree = g.quantumDegree + ℓ.degree := by
  have hsum : ∑ C, ((extendLabel g ℓ).label C).degree = (∑ C, (g.label C).degree) + ℓ.degree := by
    simp only [Fintype.sum_sum_type]
    erw [Fin.sum_univ_castSucc (n := D.numFreeCircles)]
    simp only [extendLabel_castSucc, extendLabel_last, add_assoc]
    rfl
  show (∑ C, ((extendLabel g ℓ).label C).degree) + (g.state.card : ℤ) + D.numPositive -
      2 * D.numNegative = (∑ C, (g.label C).degree) + g.state.card + D.numPositive -
      2 * D.numNegative + ℓ.degree
  rw [hsum]
  ring

/-- A birth commutes with the differential deformed by any parameters. -/
theorem bracketDifferential_comp_birthChains (h t : R) :
    bracketDifferential R D.addCircle.toUnorientedDiagram h t ∘ₗ birthChains R D =
      birthChains R D ∘ₗ bracketDifferential R D.toUnorientedDiagram h t := by
  refine LinearMap.ext fun v => funext fun g' => ?_
  obtain ⟨⟨k, ℓ⟩, rfl⟩ := (extendEquiv D).surjective g'
  show bracketDifferential R _ h t (birthChains R D v) (extendLabel k ℓ) =
    birthChains R D (bracketDifferential R _ h t v) (extendLabel k ℓ)
  rw [differential_extendLabel, birthChains_apply]
  simp only [birthChains_apply]
  exact congrFun ((bracketDifferential R _ h t).map_smul (frobeniusUnit ℓ) v) k

/-- A death commutes with the differential deformed by any parameters. -/
theorem bracketDifferential_comp_deathChains (h t : R) :
    bracketDifferential R D.toUnorientedDiagram h t ∘ₗ deathChains R D =
      deathChains R D ∘ₗ bracketDifferential R D.addCircle.toUnorientedDiagram h t := by
  refine LinearMap.ext fun w => funext fun g => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, deathChains_apply, differential_extendLabel]
  exact congrFun (congrArg _ (funext fun k => deathChains_apply _ k)) g

/-- The birth of a circle is a chain map of degree `1`, on every code. -/
theorem isKhovanovChainMap_birthChains :
    IsKhovanovChainMap R D D.addCircle 1 (birthChains R D) := by
  refine isKhovanovChainMap_of_single (fun g g' hne => ?_) fun g => funext fun g' => ?_
  · obtain ⟨⟨k, ℓ⟩, rfl⟩ := (extendEquiv D).surjective g'
    replace hne : birthChains R D (Pi.single g 1) (extendLabel k ℓ) ≠ 0 := hne
    rw [birthChains_apply] at hne
    obtain rfl : k = g := by_contra fun e => hne (by simp [e])
    cases ℓ
    · exact ⟨rfl, quantumDegree_extendLabel k _⟩
    · simp [frobeniusUnit] at hne
  · exact congrFun (LinearMap.congr_fun (bracketDifferential_comp_birthChains 0 0) _) g'

/-- The death of a circle is a chain map of degree `1`, on every code. -/
theorem isKhovanovChainMap_deathChains :
    IsKhovanovChainMap R D.addCircle D 1 (deathChains R D) := by
  refine isKhovanovChainMap_of_single (fun g' g hne => ?_) fun g' => funext fun g => ?_
  · rw [deathChains_apply] at hne
    obtain rfl : g' = extendLabel g .x := by_contra fun e => hne (Pi.single_eq_of_ne' e 1)
    exact ⟨rfl, by rw [quantumDegree_extendLabel]; simp [KhovanovLabel.degree]⟩
  · exact congrFun (LinearMap.congr_fun (bracketDifferential_comp_deathChains 0 0) _) g

end NewCircle

end Canon.LinkHomology
