import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Equivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Knot
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.MarkedFlip

/-!
# Filtered isomorphisms that permute the canonical classes

The canonical classes of a planar diagram are the non-zero multiples of the classes of the
surviving coloured states. They are the common eigenvectors of the multiplications by `x` at the
marked points, so an isomorphism induced by a chain map that intertwines enough marked points
carries canonical classes to canonical classes. Unlike a tracking of each class, this needs no
comparison of orientations, and it is what the genus bound needs of the Reidemeister moves.
-/

open Finset

namespace Canon.LinkHomology

open UnorientedDiagram

/-- A non-zero multiple of the class of a surviving coloured state. -/
def IsCanonicalClass (D : LinkDiagram) (a : leeHomology D) : Prop :=
  ∃ (hD : D.IsPlanar) (i : D.SurvivingState) (c : ℚ),
    c ≠ 0 ∧ a = c • planarSurvivorEquiv hD (Pi.single i 1)

/-- The Lee homologies are isomorphic as filtered spaces by a map that carries canonical classes
to canonical classes, and no others to them. -/
def MonomialEquivalent (D D' : LinkDiagram) : Prop :=
  ∃ e : leeHomology D ≃ₗ[ℚ] leeHomology D',
    (∀ a j, e a ∈ leeHomologyFiltration D' j ↔ a ∈ leeHomologyFiltration D j) ∧
    ∀ a, IsCanonicalClass D' (e a) ↔ IsCanonicalClass D a

namespace MonomialEquivalent

variable {D D' D'' : LinkDiagram}

/-- Every diagram is monomially equivalent to itself. -/
theorem refl (D : LinkDiagram) : MonomialEquivalent D D :=
  ⟨.refl ℚ _, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- The relation is symmetric. -/
theorem symm (h : MonomialEquivalent D D') : MonomialEquivalent D' D := by
  obtain ⟨e, he, hc⟩ := h
  exact ⟨e.symm, fun a j => by rw [← he, e.apply_symm_apply],
    fun a => by rw [← hc, e.apply_symm_apply]⟩

/-- The relation is transitive. -/
theorem trans (h : MonomialEquivalent D D') (h' : MonomialEquivalent D' D'') :
    MonomialEquivalent D D'' := by
  obtain ⟨e, he, hc⟩ := h
  obtain ⟨e', he', hc'⟩ := h'
  exact ⟨e.trans e', fun a j => (he' _ j).trans (he a j), fun a => (hc' _).trans (hc a)⟩

/-- A monomial equivalence is an equivalence of filtered Lee homology. -/
theorem leeEquivalent (h : MonomialEquivalent D D') : LeeEquivalent D D' :=
  let ⟨e, he, _⟩ := h
  ⟨e, he⟩

/-- Between planar diagrams the class of each surviving state goes to a multiple of one. -/
theorem exists_map_single (h : MonomialEquivalent D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    ∃ e : leeHomology D ≃ₗ[ℚ] leeHomology D',
      (∀ a j, e a ∈ leeHomologyFiltration D' j ↔ a ∈ leeHomologyFiltration D j) ∧
      ∀ i, ∃ j, ∃ k : ℚ, k ≠ 0 ∧ e (planarSurvivorEquiv hD (Pi.single i 1)) =
        k • planarSurvivorEquiv hD' (Pi.single j 1) := by
  obtain ⟨e, he, hc⟩ := h
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨_, j, k, hk, hj⟩ := (hc _).2 ⟨hD, i, 1, one_ne_zero, (one_smul ℚ _).symm⟩
  exact ⟨j, k, hk, hj⟩

end MonomialEquivalent

/-- The colour of a surviving state at a marked point. -/
def SurvivingState.colourAt {D : UnorientedDiagram} (i : D.SurvivingState) (p : MarkedPoint D) :
    Bool :=
  Sum.elim i.1.key.1 i.1.key.2 p

/-- A surviving state is known from its colours at all marked points. -/
theorem SurvivingState.ext_colourAt {D : UnorientedDiagram} {i j : D.SurvivingState}
    (h : ∀ p, SurvivingState.colourAt i p = SurvivingState.colourAt j p) : i = j :=
  SurvivingState.key_injective
    (Prod.ext (funext fun x => h (.inl x)) (funext fun k => h (.inr k)))

/-- The colours at a set of points with one of any two opposite slots and every free circle
determine a surviving state. -/
theorem SurvivingState.ext_of_opposite {D : UnorientedDiagram} {i j : D.SurvivingState}
    (P : MarkedPoint D → Prop) (hslot : ∀ c r, P (.inl (c, r)) ∨ P (.inl (c, r + 2)))
    (hfree : ∀ k, P (.inr k))
    (h : ∀ p, P p → SurvivingState.colourAt i p = SurvivingState.colourAt j p) : i = j := by
  refine SurvivingState.ext_colourAt ?_
  rintro (⟨c, r⟩ | k)
  · rcases hslot c r with hr | hr
    · exact h _ hr
    · have hi : i.1.key.1 (c, r + 2) = !i.1.key.1 (c, r) :=
        (i.1.isAlternatingColouring i.2).2 (c, r)
      have hj : j.1.key.1 (c, r + 2) = !j.1.key.1 (c, r) :=
        (j.1.isAlternatingColouring j.2).2 (c, r)
      have he : i.1.key.1 (c, r + 2) = j.1.key.1 (c, r + 2) := h _ hr
      rw [hi, hj] at he
      exact Bool.not_inj he
  · exact h _ (hfree k)

/-- A map intertwining the marked multiplications carries the class of a surviving state to a
combination of those states that have the same colours at the corresponding points. -/
theorem colourAt_eq_of_intertwines {D D' : LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {f : (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D'.toUnorientedDiagram → ℚ)}
    {e : leeHomology D ≃ₗ[ℚ] leeHomology D'}
    (hef : ∀ z : LinearMap.ker (leeDifferential D), ∃ z' : LinearMap.ker (leeDifferential D'),
      (z' : KhovanovGenerator D'.toUnorientedDiagram → ℚ) = f z.1 ∧
      e (leeClass D z) = leeClass D' z')
    {p : MarkedPoint D.toUnorientedDiagram} {q : MarkedPoint D'.toUnorientedDiagram}
    (hpq : Intertwines f p q) {i : D.SurvivingState} {j : D'.SurvivingState}
    (hij : (planarSurvivorEquiv hD').symm (e (planarSurvivorEquiv hD (Pi.single i 1))) j ≠ 0) :
    SurvivingState.colourAt j q = SurvivingState.colourAt i p := by
  set w := (planarSurvivorEquiv hD').symm (e (planarSurvivorEquiv hD (Pi.single i 1))) with hw
  obtain ⟨z', hz', he⟩ := hef (stateCycle hD i)
  rw [planarSurvivorEquiv_single, he] at hw
  -- the image is an eigenvector with the eigenvalue of `i`
  have heig : markedClassMap hD' q (leeClass D' z') = markedSign p i.1 • leeClass D' z' := by
    obtain ⟨y, hy, hF⟩ := leeHomologyMap_leeClass _ (leeDifferential_markedMul hD' q) z'
    rw [markedClassMap, hF, ← map_smul]
    refine congrArg _ (Subtype.ext ?_)
    rw [hy, markedMul_eq, SetLike.val_smul, hz', ← hpq, ← map_smul, ← markedMul_eq]
    refine congrArg f ?_
    rw [coe_stateCycle]
    funext g
    have h := congrFun (congrFun
      (leeBasisMatrix_mul_markedMulMatrix (D := D.toUnorientedDiagram) p) i.1) g
    rw [Matrix.mul_apply, Matrix.diagonal_mul] at h
    exact h
  have hz : leeClass D' z' = ∑ k, w k • planarSurvivorEquiv hD' (Pi.single k 1) := by
    conv_lhs => rw [← (planarSurvivorEquiv hD').apply_symm_apply (leeClass D' z'), ← hw,
      pi_eq_sum_univ' w]
    simp only [map_sum, map_smul]
  rw [hz] at heig
  have h := congrArg (fun a => (planarSurvivorEquiv hD').symm a j) heig
  simp only [map_sum, map_smul, planarSurvivorEquiv_single, markedClassMap_stateCycle] at h
  simp only [← planarSurvivorEquiv_single, LinearEquiv.symm_apply_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h
  have hs : markedSign q j.1 = markedSign p i.1 := mul_left_cancel₀ hij (h.trans (mul_comm _ _))
  revert hs
  unfold markedSign SurvivingState.colourAt
  cases Sum.elim j.1.key.1 j.1.key.2 q <;> cases Sum.elim i.1.key.1 i.1.key.2 p <;>
    simp [colourSign] <;> norm_num

/-- Chain maps inverse on homology give a monomial equivalence when the first one intertwines
pairs of points whose colours tell the surviving states of the first diagram apart. -/
theorem MonomialEquivalent.of_chainMaps {D D' : LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (f : (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D'.toUnorientedDiagram → ℚ))
    (g : (KhovanovGenerator D'.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D.toUnorientedDiagram → ℚ))
    {c c' : ℚ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hfd : ∀ v, leeDifferential D' (f v) = c • f (leeDifferential D v))
    (hgd : ∀ v, leeDifferential D (g v) = c' • g (leeDifferential D' v))
    (hf : ∀ j v, v ∈ leeFiltration D j → f v ∈ leeFiltration D' j)
    (hg : ∀ j v, v ∈ leeFiltration D' j → g v ∈ leeFiltration D j)
    (hgf : ∀ z, leeDifferential D z = 0 → ∃ y, z - g (f z) = leeDifferential D y)
    (hfg : ∀ z, leeDifferential D' z = 0 → ∃ y, z - f (g z) = leeDifferential D' y)
    (hsep : ∀ i j : D.SurvivingState, (∀ p, (∃ q, Intertwines f p q) →
      SurvivingState.colourAt i p = SurvivingState.colourAt j p) → i = j) :
    MonomialEquivalent D D' := by
  classical
  obtain ⟨e, hfil, hef⟩ :=
    LeeEquivalent.exists_equiv_of_chainMaps f g hc hc' hfd hgd hf hg hgf hfg
  refine ⟨e, hfil, ?_⟩
  let w : D.SurvivingState → D'.SurvivingState → ℚ := fun i =>
    (planarSurvivorEquiv hD').symm (e (planarSurvivorEquiv hD (Pi.single i 1)))
  have hne : ∀ i, ∃ j, w i j ≠ 0 := fun i => by
    by_contra! h
    have h0 : w i = 0 := funext h
    simp only [w, LinearEquiv.map_eq_zero_iff] at h0
    simpa using congrFun h0 i
  choose σ hσ using hne
  have huniq : ∀ i i' j, w i j ≠ 0 → w i' j ≠ 0 → i = i' := fun i i' j h h' =>
    hsep i i' fun p ⟨q, hq⟩ => (colourAt_eq_of_intertwines hD hD' hef hq h).symm.trans
      (colourAt_eq_of_intertwines hD hD' hef hq h')
  have hinj : Function.Injective σ := fun i i' h => huniq i i' _ (hσ i) (h ▸ hσ i')
  have hcard : Fintype.card D.SurvivingState = Fintype.card D'.SurvivingState := by
    have := ((planarSurvivorEquiv hD).trans (e.trans (planarSurvivorEquiv hD').symm)).finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at this
  have hbij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).2 ⟨hinj, hcard⟩
  have hsupp : ∀ i, e (planarSurvivorEquiv hD (Pi.single i 1)) =
      w i (σ i) • planarSurvivorEquiv hD' (Pi.single (σ i) 1) := fun i => by
    rw [← LinearEquiv.map_smul, ← LinearEquiv.symm_apply_eq]
    show w i = _
    funext j
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
      by_contra hj
      obtain ⟨i', rfl⟩ := hbij.2 j
      exact h (congrArg σ (huniq i' i (σ i') (hσ i') hj))
  intro a
  constructor
  · rintro ⟨_, j, c, hc, ha⟩
    obtain ⟨i, rfl⟩ := hbij.2 j
    refine ⟨hD, i, c * (w i (σ i))⁻¹, mul_ne_zero hc (inv_ne_zero (hσ i)), e.injective ?_⟩
    rw [map_smul, hsupp, smul_smul, mul_assoc, inv_mul_cancel₀ (hσ i), mul_one, ha]
  · rintro ⟨_, i, c, hc, rfl⟩
    exact ⟨hD', σ i, c * w i (σ i), mul_ne_zero hc (hσ i),
      by rw [map_smul, hsupp, smul_smul]⟩

end Canon.LinkHomology
