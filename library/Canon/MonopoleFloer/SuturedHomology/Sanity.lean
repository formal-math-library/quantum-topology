/-
Tests for the value of the first Chern class on dual surfaces and for sutured monopole homology.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.TwiceDegree
import Canon.Lemmas.GaugeAnalysis.Closure.Discs
import Canon.Lemmas.HeegaardFloer.ChernPairingUnique
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.MonopoleFloer.ModelDegrees
import Canon.Lemmas.MonopoleFloer.ProductClosure
import Canon.Lemmas.FurtherNotions.InstantonFloer.Admissible.Models.KnotTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Connected
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernEven
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Unique
import Canon.Lemmas.SeibergWitten.DegreeConj
import Canon.Lemmas.Surface.SphereType
import Canon.Lemmas.Sutured.ClosureSurface
import Canon.Models.GaugeAnalysis.PreferredClosure.GenusTwoClosure
import Canon.MonopoleFloer.SuturedHomology
import Canon.Sutured.Closure.Sanity
import Canon.Sutured.Models.FlatTorusClosure
import Canon.Sutured.Models.SphereCircleClosure
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold.TorusHelix
import Canon.Lemmas.SeibergWitten.TorusZeroClass
import Canon.Lemmas.SingularHomology.EulerBranchedCover
import Canon.Sutured.Basic.Sanity
import Canon.Lemmas.InstantonFloer.Admissible.BallSurface

/-!
# Tests for sutured monopole homology

* The value of the first Chern class is unique, even, additive in the surface, opposite for the
  reversed surface and for the conjugate structure, and agrees with the pairing of Heegaard Floer
  theory.
  It is two on the sphere for the radial class of `S² × S¹`, zero for a class of a frame, and four
  times the third frequency for the pillowcase class of the three-torus.
* The homology `HM(Y | R)` is unique.  It is `ℤ` for a level `R` of genus at least two in a product
  with the circle, and trivial for a surface of genus at least two in the three-sphere.  Spheres and
  tori have none.
* In the closure of genus zero on `S² × S¹` the radial class has the opposite of `2g - 2`, so it
  does not enter.  In closures of genus one on the three-torus the pillowcase class enters, in
  degree six for a capped Seifert surface of the unknot.
* In genus at least two no structure has torsion Chern class.  For a balanced manifold the surface
  `R̄` is connected.  So for the closures of the source the homology is the sum of the groups, with no
  other condition, and it is `ℤ` for one of the exterior of the unknot.
* For each closure of the exterior of a knot every structure lies in one degree, and the homology is
  the sum of the groups `KHM(K, i)`.
* In a closure of genus two of the exterior of the unknot the homology is `ℤ`, and it lies in degree
  zero.  A structure that has the value zero on the surface of the closure does not enter.
-/

noncomputable section

namespace MonopoleFloer.SuturedHomologySanity

open scoped Manifold ContDiff Polynomial DirectSum
open Set Manifold Manifold.FlatTorus Module
open InstantonFloer.Admissible (FibreSurface)

section General

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- The value depends on no frame and no field. -/
theorem hasChernValue_unique {θ : Y → ℂ} {k k' : ℤ} (h : HasChernValue o s θ k)
    (h' : HasChernValue o s θ k') : k = k' :=
  FurtherProofs.MonopoleKnot.hasChernValue_unique h h'

/-- The value is even. -/
theorem even_of_hasChernValue {θ : Y → ℂ} {k : ℤ} (h : HasChernValue o s θ k) : Even k :=
  FurtherProofs.MonopoleKnot.even_of_hasChernValue h

/-- The value is additive: the product of two maps to the circle is dual to the sum of the
surfaces. -/
theorem hasChernValue_mul {θ θ' : Y → ℂ} {k k' : ℤ} (h : HasChernValue o s θ k)
    (h' : HasChernValue o s θ' k') : HasChernValue o s (fun x => θ x * θ' x) (k + k') :=
  FurtherProofs.MonopoleKnot.hasChernValue_mul h h'

/-- On the reversed surface, dual to the conjugate map, the value is the opposite one. -/
theorem hasChernValue_conj_iff {θ : Y → ℂ} {k : ℤ} :
    HasChernValue o s (fun x => (starRingEnd ℂ) (θ x)) k ↔ HasChernValue o s θ (-k) := by
  have key : ∀ {θ : Y → ℂ} {k : ℤ}, HasChernValue o s θ k →
      HasChernValue o s (fun x => (starRingEnd ℂ) (θ x)) (-k) := by
    rintro θ k ⟨e, he, u, hu, ho, hs, hus, hθ, hθ1, hk⟩
    refine ⟨e, he, u, hu, ho, hs, hus, Complex.conjCLE.contDiff.comp_contMDiff hθ,
      fun x => (Complex.norm_conj _).trans (hθ1 x), ?_⟩
    rw [SeibergWitten.degree_conj o he hθ, Int.cast_neg, hk, mul_neg]
  exact ⟨fun h => by simpa using key h, fun h => by simpa using key h⟩

/-- The conjugate structure has the opposite value. -/
theorem hasChernValue_conj_class [TopologicalSpace.MetrizableSpace Y] {θ : Y → ℂ} {k : ℤ}
    (h : HasChernValue o s θ k) : HasChernValue o (SmoothEulerStructure.conj s) θ (-k) := by
  obtain ⟨e, he, u, hu, ho, rfl, hus, hθ, hθ1, hk⟩ := h
  refine ⟨e, he, fun x => -u x, hu.neg, ho, (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm,
    hus.neg_section, hθ, hθ1, ?_⟩
  rw [SeibergWitten.degree_neg_field, Int.cast_neg, hk, mul_neg]

/-- The pairing of Heegaard Floer theory with a periodic domain is the value on a map dual to
the domain. -/
theorem hasChernPairing_iff {g : ℕ} (H₁ H₂ : Set Y) (α β : Fin g → Circle → Y) (φ : Y → ℤ)
    (k : ℤ) : HeegaardFloer.HasChernPairing o H₁ H₂ α β φ s k ↔
      ∃ θ, HeegaardFloer.HasChernPairing.IsDual H₁ H₂ α β φ θ ∧ HasChernValue o s θ k := by
  constructor
  · rintro ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, hd, hk⟩
    exact ⟨θ, hd, e, he, u, hu, ho, hs, hus, hθ, hθ1, hk⟩
  · rintro ⟨θ, hd, e, he, u, hu, ho, hs, hus, hθ, hθ1, hk⟩
    exact ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, hd, hk⟩

/-- A class with torsion Chern class has no value but zero. -/
theorem eq_zero_of_hasTorsionChernClass (h : FloerAnalysis.HasTorsionChernClass o s) {θ : Y → ℂ}
    {k : ℤ} (hk : HasChernValue o s θ k) : k = 0 := by
  obtain ⟨e, he, u, hu, ho, hs, hus, hθ, hθ1, hk⟩ := hk
  rw [h e he u hu θ ho hs hus hθ hθ1, mul_zero] at hk
  exact_mod_cast hk

/-- The value is zero if the map lifts to the line. -/
theorem eq_zero_of_exp {F : Y → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F) {k : ℤ}
    (hk : HasChernValue o s (fun x => Complex.exp (2 * Real.pi * F x * .I)) k) : k = 0 := by
  obtain ⟨e, he, u, hu, ho, -, hus, hθ, -, hk⟩ := hk
  rw [SeibergWitten.degree_exp_eq_zero o he ho hF hθ hus hu.2.1, mul_zero] at hk
  exact_mod_cast hk

/-- A partition of the structures splits the sum. -/
theorem exists_directSum_equiv {S : Set (Manifold.VectorFieldClass (𝓡 3) Y)}
    {T : ℤ → Set (Manifold.VectorFieldClass (𝓡 3) Y)} (hT : ∀ i, T i ⊆ S)
    (h : ∀ s ∈ S, ∃! i, s ∈ T i) {V : ModuleCat.{0} ℤ} (hV : IsHomologySum o S V) :
    ∃ W : ℤ → ModuleCat.{0} ℤ, (∀ i, IsHomologySum o (T i) (W i)) ∧
      Nonempty ((⨁ i, W i) ≃ₗ[ℤ] V) := by
  classical
  obtain ⟨A, hA, ⟨e⟩⟩ := hV
  refine ⟨fun i => .of ℤ (⨁ t : T i, A ⟨t, hT i t.2⟩), fun i => ⟨fun t => A ⟨t, hT i t.2⟩,
    fun t => hA ⟨t, hT i t.2⟩, ⟨.refl ℤ _⟩⟩, ?_⟩
  let f : (Σ i, T i) ≃ S := Equiv.ofBijective (fun x => ⟨x.2, hT _ x.2.2⟩)
    ⟨fun ⟨i, t, ht⟩ ⟨j, t', ht'⟩ hxy => by
      obtain rfl : t = t' := congrArg Subtype.val hxy
      obtain rfl := (h t (hT i ht)).unique ht ht'
      rfl, fun s => let ⟨i, hi, _⟩ := h s s.2; ⟨⟨i, s, hi⟩, rfl⟩⟩
  exact ⟨((DirectSum.lequivCongrLeft ℤ f.symm).trans
    (DirectSum.sigmaLcurryEquiv ℤ (δ := fun i (t : T i) => A ⟨t, hT i t.2⟩))).symm.trans e⟩

/-- The sum is unique where no Chern class is torsion. -/
theorem nonempty_linearEquiv [ConnectedSpace Y] {S : Set (Manifold.VectorFieldClass (𝓡 3) Y)}
    {θ : Y → ℂ} {k : ℤ} (hk : k ≠ 0) (hS : ∀ s ∈ S, HasChernValue o s θ k) {V V' : ModuleCat.{0} ℤ}
    (hV : IsHomologySum o S V) (hV' : IsHomologySum o S V') : Nonempty (V ≃ₗ[ℤ] V') := by
  obtain ⟨A, hA, ⟨e⟩⟩ := hV
  obtain ⟨A', hA', ⟨e'⟩⟩ := hV'
  have f (s : S) := (nonempty_linearEquiv_of_hasChernValue hk (hS s s.2) (hA s) (hA' s)).some
  exact ⟨(e.symm.trans (DFinsupp.mapRange.linearEquiv fun s =>
    (f s).toAddEquiv.toIntLinearEquiv)).trans e'⟩

variable {R : FibreSurface (𝓡 3) Y}

/-- The homology of a surface is unique. -/
theorem isCheckHomologySum_unique [ConnectedSpace Y] {V V' : ModuleCat.{0} ℤ}
    (h : IsCheckHomologySum o R V) (h' : IsCheckHomologySum o R V') : Nonempty (V ≃ₗ[ℤ] V') :=
  nonempty_linearEquiv (by have := h.2.1; omega) (fun _ hs => hs) h.2.2 h'.2.2

/-- The group of each structure with the value `2g - 2` on the surface embeds in its homology. -/
theorem exists_injective_of_hasChernValue {V : ModuleCat.{0} ℤ} (h : IsCheckHomologySum o R V)
    (hs : HasChernValue o s R.map (2 * R.genus - 2)) :
    ∃ (A : ModuleCat.{0} ℤ[X]) (f : A →+ V), IsCheckHomology o s A ∧ Function.Injective f := by
  classical
  obtain ⟨-, -, A, hA, ⟨e⟩⟩ := h
  exact ⟨A ⟨s, hs⟩, e.toAddMonoidHom.comp (DirectSum.of (fun t => A t) ⟨s, hs⟩), hA ⟨s, hs⟩,
    e.injective.comp (DirectSum.of_injective _)⟩

/-- Value: the homology of a connected surface of genus at least two whose dual map lifts to the
line is trivial. -/
theorem isCheckHomologySum_iff_of_exp {F : Y → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F)
    (hR : R.map = fun x => Complex.exp (2 * Real.pi * F x * .I)) (V : ModuleCat.{0} ℤ) :
    IsCheckHomologySum o R V ↔ IsConnected R.carrier ∧ 1 < R.genus ∧ Subsingleton V := by
  refine and_congr_right fun _ => and_congr_right fun hg => ?_
  have hn (s : spincStructures o R) : False := by
    have h : HasChernValue o s.1 R.map (2 * R.genus - 2) := s.2
    rw [hR] at h
    have := eq_zero_of_exp hF h
    omega
  constructor
  · rintro ⟨A, -, ⟨e⟩⟩
    have : Subsingleton (⨁ s, A s) := ⟨fun _ _ => DFinsupp.ext fun s => (hn s).elim⟩
    exact e.symm.toEquiv.subsingleton
  · intro
    have : Subsingleton (⨁ _ : spincStructures o R, (ModuleCat.of ℤ[X] PUnit : ModuleCat.{0} _)) :=
      ⟨fun _ _ => DFinsupp.ext fun s => (hn s).elim⟩
    exact ⟨fun _ => .of ℤ[X] PUnit, fun s => (hn s).elim, ⟨.ofSubsingleton _ _⟩⟩

/-- **The product of a surface and the circle**: the homology of a level of genus at least two is
`ℤ`, and nothing else. -/
theorem isCheckHomologySum_iff_of_product {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) {c : Circle}
    {Φ : (Circle × S) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y} (hΦ : ∀ a p, R.map (Φ (a, p)) = c * a)
    (V : ModuleCat.{0} ℤ) : IsCheckHomologySum o R V ↔ Nonempty (V ≃ₗ[ℤ] ℤ) := by
  have := hS.connectedSpace
  have : ConnectedSpace Y := Φ.surjective.connectedSpace Φ.continuous
  have h := ProductClosure.isCheckHomologySum (oY := o) hS hg hΦ
  refine ⟨fun h' => isCheckHomologySum_unique h' h, fun ⟨e⟩ => ?_⟩
  obtain ⟨h1, h2, A, hA, ⟨f⟩⟩ := h
  exact ⟨h1, h2, A, hA, ⟨f.trans e.symm⟩⟩

end General

section Torus

open FurtherNotions.KnotTorus

theorem contMDiff_torusPhase' (n : Fin 3 → ℤ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase n) :=
  (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)

/-- Value: the pillowcase class has four times the third frequency on the fibres of a
character. -/
theorem hasChernValue_pillow (n : Fin 3 → ℤ) :
    HasChernValue (FlatTorus.orientation 3) pillowClass (torusPhase n) (4 * n 2) := by
  refine ⟨torusFrame, isLocalFrameOn_torusFrame, SeibergWitten.pillowField, _,
    orientation_torusFrame 3, rfl, SeibergWitten.contMDiff_pillowField, contMDiff_torusPhase' n,
    norm_torusPhase n, ?_⟩
  rw [degree_pillowClass isLocalFrameOn_torusFrame (orientation_torusFrame 3)
    isRelativeVectorField_pillowField rfl SeibergWitten.contMDiff_pillowField n]
  push_cast
  ring

/-- Value: the class of a coordinate field has the value zero. -/
theorem hasChernValue_frame (n : Fin 3 → ℤ) :
    HasChernValue (FlatTorus.orientation 3) frameClass (torusPhase n) 0 := by
  refine ⟨torusFrame, isLocalFrameOn_torusFrame, torusFrame 0, _, orientation_torusFrame 3,
    rfl, contMDiff_torusFrame 0, contMDiff_torusPhase' n, norm_torusPhase n, ?_⟩
  rw [degree_of_homologous_frame isLocalFrameOn_torusFrame (orientation_torusFrame 3)
    (contMDiff_torusPhase' n) (norm_torusPhase n) (contMDiff_torusFrame 0)
    (SmoothEulerStructure.isRelativeVectorField_frame isLocalFrameOn_torusFrame 0).2.1 0
    (SmoothEulerStructure.Homologous.of_isRelativeVectorField
      (SmoothEulerStructure.isRelativeVectorField_frame isLocalFrameOn_torusFrame 0))]
  simp

/-- Non-example: on the third coordinate torus the pillowcase class does not have the value
two. -/
theorem not_hasChernValue_pillow_two :
    ¬ HasChernValue (FlatTorus.orientation 3) pillowClass (torusPhase (Pi.single 2 1)) 2 :=
  fun h => by
    have := hasChernValue_unique h (hasChernValue_pillow _)
    simp at this

/-- Example: a closure of genus one on the three-torus with the class of the frame and the
pillowcase class among those of `R̄`. -/
theorem exists_closure_classes :
    ∃ C : Sutured.SolidTorus.sutures.Closure (FlatTorus.orientation 3),
      C.genus = 1 ∧ C.dual = torusPhase (Pi.single 0 1) ∧ frameClass ∈ C.spincStructures ∧
        pillowClass ∈ C.spincStructures := by
  obtain ⟨C, hd, hg⟩ := Sutured.SolidTorus.exists_flatClosure
  refine ⟨C, hg, hd, ?_, ?_⟩ <;> rw [C.mem_spincStructures_iff, hd, hg]
  · simpa using hasChernValue_frame (Pi.single 0 1)
  · simpa using hasChernValue_pillow (Pi.single 0 1)

/-- A change of coordinates on the three-torus. -/
def shear : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![0, 0, 1; 3, 1, 0; -1, 0, 0], by simp [Matrix.det_fin_three]⟩

/-- Example: in a closure of genus one of the exterior of the unknot a structure with the value
twelve on the capped Seifert surface enters in degree six only. -/
theorem exists_knotClosure_degree :
    ∃ (C : Sutured.KnotClosure Knot.SphereTube.greatCircle)
      (s : Manifold.VectorFieldClass (𝓡 3) C.Y), C.closure.genus = 1 ∧
        HasChernValue C.orientation s C.closure.dual 0 ∧
          HasChernValue C.orientation s C.cappedDual 12 ∧ s ∈ C.closure.spincStructures ∧
            ∀ i, s ∈ C.summandStructures i ↔ i = 6 := by
  have key {n m : Fin 3 → ℤ} (h : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ j, (n j : ℂ) * x j = ∑ j, (m j : ℂ) * latticeMap shear.1 x j) :
      torusPhase n ∘ (matrixDiffeo shear).symm = torusPhase m := by
    funext q
    obtain ⟨q, rfl⟩ := (matrixDiffeo shear).surjective q
    obtain ⟨x, rfl⟩ := proj_surjective q
    refine (congrArg (torusPhase n) ((matrixDiffeo shear).symm_apply_apply _)).trans ?_
    refine Eq.trans ?_ (congrArg _ (matrixDiffeo_proj shear x)).symm
    rw [torusPhase_proj, torusPhase_proj, h]
  let C := carriedClosure flatClosure (matrixDiffeo shear) (preserves_matrixDiffeo shear)
  have hg : C.closure.genus = 1 :=
    (flatClosure.closure.genus_transport _ (preserves_matrixDiffeo shear)).trans genus_flatClosure
  have h0 : HasChernValue (FlatTorus.orientation 3) pillowClass C.closure.dual 0 := by
    have h : C.closure.dual = torusPhase (Pi.single 0 1) :=
      (congrArg (· ∘ (matrixDiffeo shear).symm) dual_flatClosure).trans
        (key fun x => by simp [latticeMap_apply, shear, Fin.sum_univ_three])
    exact h ▸ hasChernValue_pillow _
  have h12 : HasChernValue (FlatTorus.orientation 3) pillowClass C.cappedDual 12 := by
    have h : C.cappedDual = torusPhase ![0, 1, 3] :=
      (congrArg (· ∘ (matrixDiffeo shear).symm) cappedDual_flatClosure).trans
        (key fun x => by simp [latticeMap_apply, shear, Fin.sum_univ_three])
    exact h ▸ hasChernValue_pillow _
  have hs := C.closure.mem_spincStructures_iff.2 (hg ▸ h0 :
    HasChernValue (FlatTorus.orientation 3) pillowClass C.closure.dual (2 * C.closure.genus - 2))
  refine ⟨C, pillowClass, hg, h0, h12, hs, fun i => ⟨fun h => ?_, ?_⟩⟩
  · have := hasChernValue_unique h.2 h12
    omega
  · rintro rfl
    exact ⟨hs, h12⟩

/-- Non-example: in a closure of genus one of the exterior of the unknot a structure enters in
degree zero, but there is no homology and there are no summands. -/
theorem exists_not_isMonopoleSummand :
    ∃ C : Sutured.KnotClosure Knot.SphereTube.greatCircle, C.closure.genus = 1 ∧
      (C.summandStructures 0).Nonempty ∧ (∀ V, ¬ C.closure.IsMonopoleHomology V) ∧
        ∀ i V, ¬ C.IsMonopoleSummand i V := by
  refine ⟨flatClosure, genus_flatClosure, ⟨frameClass, flatClosure.closure.mem_spincStructures_iff.2
    ?_, ?_⟩, fun _ h => ?_, fun _ _ h => (genus_flatClosure ▸ h.1).false⟩
  · rw [dual_flatClosure, genus_flatClosure]
    exact hasChernValue_frame (Pi.single 2 1)
  · change HasChernValue _ _ flatClosure.cappedDual _
    rw [cappedDual_flatClosure]
    exact hasChernValue_frame (Pi.single 1 1)
  · exact (genus_flatClosure ▸ ((flatClosure.closure.isMonopoleHomology_iff _).1 h).2.1).false

end Torus

section Closure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} (C : γ.Closure oY)

/-- In genus at least two every structure of the closure has non-torsion Chern class, so the
completed groups of the source are the “to” groups. -/
theorem not_hasTorsionChernClass_of_mem (hg : 2 ≤ C.genus)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : s ∈ C.spincStructures) :
    ¬ FloerAnalysis.HasTorsionChernClass oY s := fun h => by
  have := eq_zero_of_hasTorsionChernClass h (C.mem_spincStructures_iff.1 hs)
  omega

/-- The source's case: for a balanced manifold and an auxiliary surface of large genus `R̄` is
connected, and no structure of the closure has torsion Chern class. -/
theorem isConnected_surface_and_not_hasTorsionChernClass (hγ : γ.IsBalanced)
    (hT : AlgebraicTopology.eulerCharacteristic γ.rPlus + 4 ≤ 2 * (C.genusT : ℤ) + γ.numAnnuli) :
    IsConnected C.surface ∧ ∀ s ∈ C.spincStructures, ¬ FloerAnalysis.HasTorsionChernClass oY s :=
  ⟨C.isConnected_surface hγ.2.2,
    fun _ hs => not_hasTorsionChernClass_of_mem C (C.two_le_genus hT) hs⟩

/-- **The closures of the source**: for `n = 2` the surface `R̄` is connected of genus at least two,
so the homology is the sum of the groups, with no other condition. -/
theorem isMonopoleHomology_iff_of_two (C : γ.Closure oY 2) (V : ModuleCat.{0} ℤ) :
    C.IsMonopoleHomology V ↔ ∃ A : C.spincStructures → ModuleCat.{0} ℤ[X],
      (∀ s, IsCheckHomology oY s.1 (A s)) ∧ Nonempty ((⨁ s, A s) ≃ₗ[ℤ] V) := by
  have h := (Sutured.Test.relax C).isConnected_surface (C.balanced two_pos).2.2
  have h' : 2 ≤ (Sutured.Test.relax C).genus := C.le_genus two_pos
  rw [← (Sutured.Test.relax C).carrier_fibreSurface] at h
  rw [← (Sutured.Test.relax C).genus_fibreSurface] at h'
  exact ⟨fun h => h.2.2, fun hV => ⟨h, h', hV⟩⟩

/-- The sutured monopole homology of a closure is unique. -/
theorem isMonopoleHomology_unique [ConnectedSpace Y] {V V' : ModuleCat.{0} ℤ}
    (h : C.IsMonopoleHomology V) (h' : C.IsMonopoleHomology V') : Nonempty (V ≃ₗ[ℤ] V') :=
  isCheckHomologySum_unique h h'

end Closure

section Knot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}
  (C : Sutured.KnotClosure K oZ)

/-- The function dual to the capped surface is a smooth map to the circle, whether or not the knot
bounds a surface. -/
theorem contMDiff_cappedDual :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ C.cappedDual ∧ ∀ y, ‖C.cappedDual y‖ = 1 := by
  by_cases hK : ∃ F, Knot.IsSeifertSurface K F
  · have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
    obtain ⟨-, -, -, -, -, ⟨h, h', -⟩, -⟩ := C.isSeifertCapping
    exact ⟨h, h'⟩
  · have h := (C.eq_empty (not_exists.1 hK)).2
    exact ⟨funext h ▸ contMDiff_const, fun y => by simp [h]⟩

/-- Each structure of the closure has one degree. -/
theorem existsUnique_mem_summandStructures {s : Manifold.VectorFieldClass (𝓡 3) C.Y}
    (hs : s ∈ C.closure.spincStructures) : ∃! i : ℤ, s ∈ C.summandStructures i := by
  obtain ⟨e, he, u, hu, ho, hus, hu', -⟩ := id hs
  obtain ⟨hθ, hθ1⟩ := contMDiff_cappedDual C
  obtain ⟨k, hk⟩ := FloerAnalysis.SpinAdmissible.exists_int_two_mul_degree _ he ho hθ hθ1 hu' hu.2.1
  have h : HasChernValue C.orientation s C.cappedDual k :=
    ⟨e, he, u, hu, ho, hus, hu', hθ, hθ1, hk⟩
  obtain ⟨i, rfl⟩ := FurtherProofs.MonopoleKnot.even_of_hasChernValue h
  refine ⟨i, ⟨hs, two_mul i ▸ h⟩, fun j hj => ?_⟩
  have := hasChernValue_unique hj.2 h
  omega

/-- **The decomposition of the homology of a knot**: it is the direct sum of the summands
`KHM(K, i)`. -/
theorem exists_isMonopoleSummand {V : ModuleCat.{0} ℤ} (h : C.closure.IsMonopoleHomology V) :
    ∃ W : ℤ → ModuleCat.{0} ℤ, (∀ i, C.IsMonopoleSummand i (W i)) ∧
      Nonempty ((⨁ i, W i) ≃ₗ[ℤ] V) := by
  obtain ⟨-, hg, hV⟩ := h
  obtain ⟨W, hW, e⟩ := exists_directSum_equiv (T := C.summandStructures)
    (fun _ => inter_subset_left) (fun _ => existsUnique_mem_summandStructures C) hV
  exact ⟨W, fun i => ⟨C.closure.genus_fibreSurface ▸ hg, hW i⟩, e⟩

/-- The summands of a closure are unique. -/
theorem isMonopoleSummand_unique [ConnectedSpace C.Y] {i : ℤ} {V V' : ModuleCat.{0} ℤ}
    (h : C.IsMonopoleSummand i V) (h' : C.IsMonopoleSummand i V') : Nonempty (V ≃ₗ[ℤ] V') :=
  nonempty_linearEquiv (k := 2 * C.closure.genus - 2) (by have := h.1; omega)
    (fun _ hs => C.closure.mem_spincStructures_iff.1 hs.1) h.2 h'.2

open GaugeAnalysis.GenusTwoModel

/-- A closure of genus two of the exterior of the unknot is the product of the circle and a surface,
and a capped Seifert surface in it is the product of the circle and a curve. -/
theorem exists_product :
    ∃ Φ : (Circle × Surface.standard 2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ genusTwo.Y,
      (∀ a p, genusTwo.closure.dual (Φ (a, p)) = (-1 : Circle) * a) ∧
        ∀ a p, genusTwo.cappedDual (Φ (a, p)) = genusTwo.cappedDual (Φ (1, p)) := by
  let Ψ : (Circle × Surface.standard 2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡∂ 3⟯ Times :=
    { toFun := mk
      invFun := coord
      left_inv := coord_mk
      right_inv := mk_coord
      contMDiff_toFun := contMDiff_mk
      contMDiff_invFun := contMDiff_coord }
  refine ⟨Ψ.trans toFlat, fun a p => ?_, fun a p => ?_⟩
  · show -((coord (mk (a, p))).1 : ℂ) = _
    simp
  · show bandDual (coord (mk (a, p))).2 = bandDual (coord (mk (1, p))).2
    simp

/-- The map dual to the capped Seifert surface is a smooth map to the circle. -/
theorem isCircleMap_cappedDual :
    FurtherProofs.PropertyP.IsCircleMap genusTwo.cappedDual :=
  ⟨contMDiff_angleDual.comp toFlat.symm.contMDiff, fun _ => norm_bandDual _⟩

/-- Example and non-example: in a closure of genus two of the exterior of the unknot one structure
enters, in degree zero and in no other degree, and another one, with the value zero on both
surfaces, does not. -/
theorem exists_knotClosure_mem :
    ∃ C : Sutured.KnotClosure Knot.SphereTube.greatCircle, C.closure.genus = 2 ∧
      (∃ s ∈ C.closure.spincStructures, ∀ i, s ∈ C.summandStructures i ↔ i = 0) ∧
      ∃ s, HasChernValue C.orientation s C.closure.dual 0 ∧
        HasChernValue C.orientation s C.cappedDual 0 ∧ s ∉ C.closure.spincStructures ∧
          ∀ i, s ∉ C.summandStructures i := by
  obtain ⟨Φ, h1, h2⟩ := exists_product
  have hg : genusTwo.closure.genus = 2 := genus_flatClosure
  obtain ⟨s, hs, h0, -⟩ := ProductClosure.exists_structure (oY := genusTwo.orientation)
    (R := genusTwo.closure.fibreSurface) (GaugeAnalysis.Closure.isOfType_standard 2) le_rfl h1
  obtain ⟨t, ht⟩ := ProductClosure.exists_hasChernValue_zero (oY := genusTwo.orientation)
    (R := genusTwo.closure.fibreSurface) (GaugeAnalysis.Closure.isOfType_standard 2) h1
  have h0 := h0 _ isCircleMap_cappedDual h2
  have ht' := ht _ ⟨genusTwo.closure.contMDiff_dual, genusTwo.closure.norm_dual⟩
  have hn : t ∉ genusTwo.closure.spincStructures := fun h => by
    have := hasChernValue_unique (genusTwo.closure.mem_spincStructures_iff.1 h) ht'
    omega
  refine ⟨genusTwo, hg, ⟨s, hs, fun i => ⟨fun h => ?_, ?_⟩⟩, t, ht', ht _ isCircleMap_cappedDual,
    hn, fun _ h => hn h.1⟩
  · have := hasChernValue_unique h.2 h0
    omega
  · rintro rfl
    exact ⟨hs, h0⟩

/-- Computed value: in a closure of genus two of the exterior of the unknot the sutured monopole
homology is `ℤ` and nothing else, and it lies in degree zero. -/
theorem exists_knotClosure_homology :
    ∃ C : Sutured.KnotClosure Knot.SphereTube.greatCircle, C.closure.genus = 2 ∧
      C.closure.IsMonopoleHomology (.of ℤ ℤ) ∧ ¬ C.closure.IsMonopoleHomology (.of ℤ PUnit) ∧
      C.IsMonopoleSummand 0 (.of ℤ ℤ) ∧ ¬ C.IsMonopoleSummand 0 (.of ℤ PUnit) ∧
      ∀ i ≠ 0, C.IsMonopoleSummand i (.of ℤ PUnit) ∧ ¬ C.IsMonopoleSummand i (.of ℤ ℤ) := by
  obtain ⟨Φ, h1, h2⟩ := exists_product
  have hg : genusTwo.closure.genus = 2 := genus_flatClosure
  have : ConnectedSpace genusTwo.Y :=
    FurtherProofs.InstantonKnot.connectedSpace_knotClosure genusTwo
  have hZ : genusTwo.closure.IsMonopoleHomology (.of ℤ ℤ) :=
    ProductClosure.isCheckHomologySum (GaugeAnalysis.Closure.isOfType_standard 2) le_rfl h1
  obtain ⟨h0, hi⟩ := ProductClosure.isHomologySum (oY := genusTwo.orientation)
    (R := genusTwo.closure.fibreSurface) (GaugeAnalysis.Closure.isOfType_standard 2) le_rfl h1
    isCircleMap_cappedDual h2
  replace h0 : genusTwo.IsMonopoleSummand 0 (.of ℤ ℤ) := ⟨hg.ge, h0⟩
  replace hi i h : genusTwo.IsMonopoleSummand i (.of ℤ PUnit) := ⟨hg.ge, hi i h⟩
  refine ⟨genusTwo, hg, hZ, fun h => ?_, h0, fun h => ?_, fun i h => ⟨hi i h, fun h' => ?_⟩⟩
  · obtain ⟨f⟩ := isMonopoleHomology_unique genusTwo.closure hZ h
    exact not_subsingleton ℤ f.toEquiv.subsingleton
  · obtain ⟨f⟩ := isMonopoleSummand_unique genusTwo h0 h
    exact not_subsingleton ℤ f.toEquiv.subsingleton
  · obtain ⟨f⟩ := isMonopoleSummand_unique genusTwo h' (hi i h)
    exact not_subsingleton ℤ f.toEquiv.subsingleton

/-- Computed value for a closure of the source, `n = 2`: it is `ℤ` for one of the exterior of the
unknot. -/
theorem exists_closure_two_homology :
    ∃ (G : Sutured.KnotClosure Knot.SphereTube.greatCircle) (C : G.sutures.Closure G.orientation 2),
      C.IsMonopoleHomology (.of ℤ ℤ) ∧ ¬ C.IsMonopoleHomology (.of ℤ PUnit) := by
  obtain ⟨G, hg, h, h', -⟩ := exists_knotClosure_homology
  obtain ⟨C, hC⟩ := (Sutured.Test.exists_relax_eq_iff G.closure two_pos).2
    ⟨Sutured.Test.isBalanced_of_isKnotExterior G.closure G.isKnotExterior, hg.ge,
      G.hasNonseparatingCurve⟩
  rw [← hC] at h h'
  exact ⟨G, C, h, h'⟩

end Knot

section Sphere

open HeegaardFloer Manifold3.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Value: the Euler characteristic of the sphere. -/
theorem hasChernValue_radial :
    HasChernValue SphereCircleModel.orientation SphereCircleModel.radialClass
      (SphereCircleModel.circlePow 1) 2 := by
  refine ⟨SphereCircleModel.frame, SphereCircleModel.isLocalFrameOn_frame,
    SphereCircleModel.radialField, _, fun _ => rfl, rfl,
    SphereCircleModel.contMDiff_radialField, SphereCircleModel.contMDiff_circlePow 1,
    fun p => Circle.norm_coe _, ?_⟩
  rw [FloerAnalysis.SpinAdmissible.degree_circlePow_radialField]
  norm_num

/-- Example and non-example: in a closure of genus zero on `S² × S¹` the radial class has the
value `2 - 2g` and does not enter. -/
theorem exists_closure_not_mem :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : Sutured.SuturedManifold o)
      (C : γ.Closure SphereCircleModel.orientation),
      C.genus = 0 ∧ C.dual = SphereCircleModel.circlePow 1 ∧
        HasChernValue SphereCircleModel.orientation SphereCircleModel.radialClass C.dual
          (2 - 2 * C.genus) ∧
        SphereCircleModel.radialClass ∉ C.spincStructures := by
  obtain ⟨C, hd, hg⟩ := Sutured.Test.exists_sphereModelClosure
  have h2 : HasChernValue SphereCircleModel.orientation SphereCircleModel.radialClass C.dual
      (2 - 2 * C.genus) := by
    rw [hd, hg]
    simpa using hasChernValue_radial
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, C, hg, hd, h2, fun h => ?_⟩
  have := hasChernValue_unique (C.mem_spincStructures_iff.1 h) h2
  rw [hg] at this
  norm_num at this

end Sphere

section ThreeSphere

/-- Example and non-example: in the three-sphere there is a connected surface of every genus with
the value zero for all structures.  Its homology is trivial in genus at least two.  In smaller genus
no group is its homology. -/
theorem exists_isCheckHomologySum_trivial (g : ℕ) :
    ∃ R : FibreSurface (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), R.genus = g ∧
      IsConnected R.carrier ∧ (∀ s k, HasChernValue (sphereOrientation 3) s R.map k → k = 0) ∧
      ∀ V : ModuleCat.{0} ℤ,
        IsCheckHomologySum (sphereOrientation 3) R V ↔ 1 < g ∧ Subsingleton V := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨R, F, hF, hR, ⟨e⟩⟩ := FibreSurface.exists_exp_of_chart g
    (c := (⟨.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (stereographic'_target _)
  have hS := GaugeAnalysis.Closure.isOfType_standard g
  have := hS.connectedSpace
  have hc : IsConnected R.carrier :=
    isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  have hg : R.genus = g := by
    rw [FibreSurface.genus, AlgebraicTopology.eulerCharacteristic_congr e,
      hS.eulerCharacteristic_eq_of_compact.2]
    omega
  refine ⟨R, hg, hc, fun s k h => eq_zero_of_exp hF (hR ▸ h), fun V => ?_⟩
  rw [isCheckHomologySum_iff_of_exp hF hR, hg]
  simp [hc]

end ThreeSphere

end MonopoleFloer.SuturedHomologySanity

end
