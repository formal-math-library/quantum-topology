import Canon.Other.Proofs.Knot.Sphere.TorusKnot
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Knot.TorusLinkSymmetry
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertOpen
import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume

/-!
# Complements of torus knots are Seifert fibred

The complement of a torus knot in the three-sphere is fibred by the orbits of a circle action, so
its geometric decomposition needs no torus and its total hyperbolic volume is zero.
-/

noncomputable section

open Set Topology Real

namespace Canon

namespace SphereThree

/-- The sphere reflected by conjugation of the second coordinate. -/
def conjSecond : SphereThree ≃ₜ SphereThree where
  toFun x := ofCoords (firstCoord x) (starRingEnd ℂ (secondCoord x))
    (by simp [normSq_firstCoord_add])
  invFun x := ofCoords (firstCoord x) (starRingEnd ℂ (secondCoord x))
    (by simp [normSq_firstCoord_add])
  left_inv x := ext_coord (by simp) (by simp)
  right_inv x := ext_coord (by simp) (by simp)
  continuous_toFun := continuous_ofCoords continuous_firstCoord
    (g := fun x => starRingEnd ℂ (secondCoord x))
    (Complex.continuous_conj.comp continuous_secondCoord)
    fun x => by simp [normSq_firstCoord_add]
  continuous_invFun := continuous_ofCoords continuous_firstCoord
    (g := fun x => starRingEnd ℂ (secondCoord x))
    (Complex.continuous_conj.comp continuous_secondCoord)
    fun x => by simp [normSq_firstCoord_add]

lemma conjSecond_image_weightedOrbit (p : ℤ) (q : ℕ) (x : SphereThree) :
    conjSecond '' weightedOrbit p q x = weightedOrbit (-p) q (conjSecond x) := by
  rw [weightedOrbit, ← range_comp]
  refine congrArg range (funext fun u => ext_coord ?_ ?_)
  · simp [conjSecond, weightedRotation]
  · simp [conjSecond, weightedRotation, ← Circle.coe_inv_eq_conj]

/-- The complement of an orbit of coprime weights, both non-zero, is Seifert fibred. -/
theorem isSeifertFibred_compl_weightedOrbit {p : ℤ} {q : ℕ} (hp : p ≠ 0) (hq : 0 < q)
    (hpq : IsCoprime p (q : ℤ)) (x : SphereThree) (hne : (weightedOrbit p q x)ᶜ.Nonempty) :
    IsSeifertFibred ↥(weightedOrbit p q x)ᶜ := by
  have key : ∀ {m : ℕ}, 0 < m → IsCoprime (m : ℤ) (q : ℤ) → ∀ y : SphereThree,
      (weightedOrbit (m : ℤ) q y)ᶜ.Nonempty → IsSeifertFibred ↥(weightedOrbit (m : ℤ) q y)ᶜ := by
    intro m hm hmq y hne
    have : Nonempty ↥(weightedOrbit (m : ℤ) q y)ᶜ := hne.to_subtype
    have hc : IsClosed (weightedOrbit (m : ℤ) q y) := by
      refine (isCompact_range ?_).isClosed
      have h1 : Continuous fun u : Circle => ((u ^ q : Circle) : ℂ) * firstCoord y :=
        (continuous_subtype_val.comp (continuous_pow (M := Circle) q)).mul continuous_const
      have h2 : Continuous fun u : Circle => ((u ^ (m : ℤ) : Circle) : ℂ) * secondCoord y :=
        (continuous_subtype_val.comp (continuous_zpow (G := Circle) (m : ℤ))).mul continuous_const
      exact continuous_ofCoords h1 h2 fun u => by simp [Complex.normSq_mul, normSq_firstCoord_add]
    refine isSeifertFibred_of_isOpen_invariant hm hq hmq hc.isOpen_compl fun z hz w hw hwy => hz ?_
    rw [← weightedOrbit_eq_of_mem hwy, weightedOrbit_eq_of_mem hw]
    exact self_mem_weightedOrbit _ _ _
  rcases hp.lt_or_gt with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = -(m : ℤ) := ⟨p.natAbs, by omega⟩
    obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image conjSecond
      (conjSecond_image_weightedOrbit (-(m : ℤ)) q x)
    rw [neg_neg] at e
    exact (key (by omega) (by simpa using hpq.neg_left) _
      (let ⟨z, hz⟩ := hne; ⟨e ⟨z, hz⟩, (e ⟨z, hz⟩).2⟩)).of_homeomorph e.symm
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = (m : ℤ) := ⟨p.natAbs, by omega⟩
    exact key (by omega) hpq _ hne

end SphereThree

/-- The complement of an unknot, given as a link in space, is Seifert fibred. -/
theorem Link.IsUnknot.isSeifertFibred_compl {L : Link} (h : L.IsUnknot) :
    IsSeifertFibred ↥(L.sphereImage)ᶜ := by
  obtain ⟨g, -, hg⟩ := h.areAmbientIsotopic_sphereImage
  obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image g
    (hg.trans (Knot.sphereImage_unknot : (unlink 1).sphereImage = standardCircle))
  exact isSeifertFibred_circle_prod_complex.of_homeomorph
    (standardCircleComplHomeomorph.trans e.symm)

/-- The torus link of coprime type is carried onto the orbit of `(√3 / 2, 1 / 2)`. -/
theorem Link.exists_homeomorph_image_torusLink {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hpq : IsCoprime (p : ℤ) q) {x₀ : SphereThree}
    (h₁ : SphereThree.firstCoord x₀ = ((√3 / 2 : ℝ) : ℂ))
    (h₂ : SphereThree.secondCoord x₀ = ((1 / 2 : ℝ) : ℂ)) :
    ∃ Ψ : SphereThree ≃ₜ SphereThree,
      Ψ '' (torusLink p q).sphereImage = SphereThree.weightedOrbit q p x₀ := by
  obtain ⟨h, -, hh⟩ := areAmbientIsotopic_image_toSphereThree_smul
    (show (0 : ℝ) < 1 / √3 by positivity) (torusLink p q).image
  refine ⟨h.trans SphereThree.torusTwist, (image_comp SphereThree.torusTwist h _).trans ?_⟩
  rw [sphereImage, hh, torusTwist_image_torusLink hp hpq]
  ext y
  rw [mem_ofPred_eq, torusKnotEquation_eq_zero_iff hp hpq, SphereThree.mem_weightedOrbit, h₁, h₂]
  constructor <;> rintro ⟨u, e₁, e₂⟩
  · exact ⟨u, (mul_comm _ _).trans e₁.symm, (mul_comm _ _).trans e₂.symm⟩
  · exact ⟨u, e₁.symm.trans (mul_comm _ _), e₂.symm.trans (mul_comm _ _)⟩

/-- The complement of a torus link of coprime type with `p ≥ 0` is Seifert fibred. -/
theorem Link.isSeifertFibred_compl_torusLink_natCast {p : ℕ} {q : ℤ}
    (hpq : IsCoprime (p : ℤ) q) : IsSeifertFibred ↥((torusLink p q).sphereImage)ᶜ := by
  rcases p.eq_zero_or_pos with rfl | hp
  · rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 (by simpa using hpq)) with rfl | rfl
    · exact torusLink_zero_one_isUnknot.isSeifertFibred_compl
    · obtain ⟨g, -, hg⟩ := (torusLink_isIsotopic_neg 0 1).areAmbientIsotopic_sphereImage
      obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image g hg
      simpa using torusLink_zero_one_isUnknot.isSeifertFibred_compl.of_homeomorph e
  rcases eq_or_ne q 0 with rfl | hq
  · obtain rfl : p = 1 := by
      rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq) with h | h <;> omega
    exact torusLink_one_zero_isUnknot.isSeifertFibred_compl
  let x₀ : SphereThree := SphereThree.ofCoords ((√3 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_image_torusLink hp hpq (x₀ := x₀)
    (SphereThree.firstCoord_ofCoords ..) (SphereThree.secondCoord_ofCoords ..)
  obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image Ψ hΨ
  refine (SphereThree.isSeifertFibred_compl_weightedOrbit hq hp hpq.symm x₀ ?_).of_homeomorph e.symm
  obtain ⟨z⟩ : Nonempty ↥((torusLink p q).sphereImage)ᶜ :=
    ⟨⟨SphereThree.northPole, northPole_notMem_sphereImage _⟩⟩
  exact ⟨e z, (e z).2⟩

/-- The complement of a torus knot in the sphere is Seifert fibred. -/
theorem Link.IsTorusKnot.isSeifertFibred_compl {L : Link} (h : L.IsTorusKnot) :
    IsSeifertFibred ↥(L.sphereImage)ᶜ := by
  obtain ⟨p, q, hpq, hiso⟩ := h
  obtain ⟨g, -, hg⟩ := hiso.areAmbientIsotopic_sphereImage
  obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image g hg
  suffices hs : IsSeifertFibred ↥((torusLink p q).sphereImage)ᶜ from hs.of_homeomorph e.symm
  rcases le_total 0 p with hp | hp
  · lift p to ℕ using hp
    exact isSeifertFibred_compl_torusLink_natCast hpq
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = -(m : ℤ) := ⟨p.natAbs, by omega⟩
    obtain ⟨g', -, hg'⟩ := (torusLink_isIsotopic_neg (-(m : ℤ)) q).areAmbientIsotopic_sphereImage
    obtain ⟨e'⟩ := nonempty_compl_homeomorph_of_image g' hg'
    rw [neg_neg] at e'
    exact (isSeifertFibred_compl_torusLink_natCast (by simpa using hpq.neg_neg)).of_homeomorph
      e'.symm

/-- The complement of a torus knot, given as a subset of the sphere, is Seifert fibred. -/
theorem IsTameTorusKnot.isSeifertFibred_compl {K : Set SphereThree} (h : IsTameTorusKnot K) :
    IsSeifertFibred ↥Kᶜ := by
  obtain ⟨p, q, hpq, g, -, hg⟩ := h
  obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image g hg
  exact (Link.IsTorusKnot.isSeifertFibred_compl
    ⟨p, q, hpq, Link.isIsotopicUnoriented_refl _⟩).of_homeomorph e

/-- A connected Seifert fibred space has total hyperbolic volume zero. -/
theorem hasJSJVolume_zero_of_isSeifertFibred {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (h : IsSeifertFibred M) : HasJSJVolume M 0 := by
  have hu : IsSeifertFibred (univ : Set M) := h.of_homeomorph (Homeomorph.Set.univ M).symm
  have hp : decompositionPieces (∅ : Set (Set M)) = {univ} := by
    simp [decompositionPieces, connectedComponentIn_univ]
  refine ⟨∅, ⟨⟨finite_empty, pairwiseDisjoint_empty, by simp, by simp [hp, hu]⟩,
    fun T _ _ => empty_subset T⟩, {univ}, fun _ => 0, by simp [hp], fun _ _ _ => rfl,
    fun P hP hs => absurd hu (by obtain rfl : P = univ := by simpa using hP
                                 exact hs), by simp⟩

/-- The complement of a torus knot has total hyperbolic volume zero. -/
theorem Knot.hasJSJVolume_compl_of_isTorusKnot (K : Knot) (h : K.1.IsTorusKnot) :
    HasJSJVolume ↥(K.1.sphereImage)ᶜ 0 := by
  have := K.1.pathConnectedSpace_compl_sphereImage
  exact hasJSJVolume_zero_of_isSeifertFibred h.isSeifertFibred_compl

end Canon
