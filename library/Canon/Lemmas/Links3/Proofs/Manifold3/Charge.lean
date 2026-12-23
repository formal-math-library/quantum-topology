import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Main
import Canon.Lemmas.Links3.Proofs.Manifold3.ChargeTwist
import Canon.Lemmas.Links3.Proofs.Manifold3.ChargeUnique

/-!
# Charges of fields and the Euler structures presented by charges

The charges of a nonsingular field on a surgery presentation are read off an adapted field and the
zeros of a transverse one. They are exactly the charges that present the smooth Euler structure of
the field in the official sense. Such a charge presents the structure by the construction of the
exterior field. Conversely the charges of one structure differ by twice the image of the linking
matrix, and twisted fields have all of these.

## Main definitions and results

* `Published3.Links.ChargeStructure.ofField`: the smooth Euler structure of a nonsingular field.
* `Published3.Links.ChargeStructure.hasCharge_iff`: the charges agree for positive tubes.
* `Published3.Links.ChargeStructure.hasCharge_iff_signed`: the charges agree for all tubes.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Canon Matrix
open Manifold3.IsChargeStructure Knot.Tube SmoothEulerStructure CGP.IsQuadraticLinkingValue

namespace Published3.Links.ChargeStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The identity carries a field to itself. -/
theorem pushField_refl (v : ∀ x : M, TangentSpace (𝓡 3) x) :
    pushField (Diffeomorph.refl (𝓡 3) M ∞) v = v := funext fun x => by
  refine (pushField_apply (Diffeomorph.refl (𝓡 3) M ∞) v x).trans ?_
  rw [Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- A nonsingular vector field on a closed manifold is a relative one. -/
theorem isRelativeVectorField (u : NonsingularVectorField 3 M) :
    IsRelativeVectorField (𝓡 3) u.toFun := by
  have h := isRelativeVectorField_pushField (Diffeomorph.refl (𝓡 3) M ∞) u
  rwa [pushField_refl] at h

/-- The smooth Euler structure of a nonsingular vector field. -/
def ofField (u : NonsingularVectorField 3 M) : _root_.SmoothEulerStructure (𝓡 3) M :=
  mk u.toFun (isRelativeVectorField u)

/-- Homologous fields have one structure. -/
theorem ofField_eq [T2Space M] [ConnectedSpace M] {u v : NonsingularVectorField 3 M}
    (h : u.IsHomologous v) : ofField u = ofField v := by
  have e : pullField (Diffeomorph.refl (𝓡 3) M ∞) u.toFun (isRelativeVectorField u) = u :=
    NonsingularVectorField.ext (funext fun x => by
      have h := mfderiv_pullField (Diffeomorph.refl (𝓡 3) M ∞) u.toFun (isRelativeVectorField u) x
      rw [Diffeomorph.coe_refl, mfderiv_id] at h
      exact h)
  rw [← e] at h
  refine (mk_pushField_eq _ _ h).symm.trans ?_
  unfold ofField
  congr 1
  exact pushField_refl _

variable {L : Canon.Link} {o : Manifold.Orientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A link of space as a link of the 3-sphere. -/
abbrev sphereLink (L : Canon.Link) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) L.numComponents :=
  (Knot.Link.ofPeriodOne L (Equiv.refl _)).toSphere

/-- The tube of the link of the 3-sphere whose solid tori are those of radius `1 / 2` in the tubes
of a link of space. -/
abbrev sphereTube (h : L.IsOpenTubeFamily τ) : Knot.Tube (sphereLink L) :=
  (ofPeriodOne h (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num)

/-- A charge of a field on a surgery presentation by positive tubes presents its structure. -/
theorem isChargeStructure_of_hasCharge [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : L.IsSurgeryGluing o.toOther τ ψ σ) (hpos : ∀ i p, PreservesOrientationAt
      SolidTorus.coverManifoldOrientation (standardOrientation 3) (τ i) p)
    {u : NonsingularVectorField 3 M} {k : Fin L.numComponents → ℤ}
    (hk : L.HasCharge o.toOther τ ψ σ u k) :
    Manifold3.IsChargeStructure o (sphereTube g.tubes) ψ k (ofField u) := by
  classical
  let F : SpatialFramedLink := ⟨L, Canon.Link.normalField τ 1, g.tubes.isFraming_normalField⟩
  have gF : F.toLink.IsSurgeryGluing o.toOther τ ψ σ := g
  obtain ⟨-, v, w, C, h, hhom, hcf, hkC⟩ := id hk
  obtain ⟨uE, huE, hu', hu''⟩ := CGP.exists_exteriorField g v w C h hpos hcf
  have hmap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (sphereTube g.tubes) 0 1 o ψ :=
    (SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing gF hpos).scale (by norm_num)
  obtain ⟨K, T₀, hT₀, hT₀'⟩ := g.isTubeSystem_solid.exists_directedTube
  have hcompl : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∈ (sphereLink L).complement ↔
      y ∉ L.sphereImage := fun y => by
    rw [Knot.sphereImage_eq_carrier_ofPeriodOne L (Equiv.refl _)]
    rfl
  have hψd : ∀ y ∈ (sphereLink L).complement, MDifferentiableAt (𝓡 3) (𝓡 3) ψ y := fun y hy =>
    (g.exterior_localDiffeomorph y ((hcompl y).1 hy)).mdifferentiableAt (by simp)
  have hdir : IsDirectedTube (sphereTube g.tubes) ψ T₀ := by
    refine ⟨fun _ => 0, fun j t a θ => ?_⟩
    have hexp : ∀ b : ℝ, ((1 / 2 : ℝ) : ℂ) * Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I) =
        ((Real.exp a / 2 : ℝ) : ℂ) * unitPoint ((2 * π)⁻¹ * b) := fun b => by
      rw [Complex.exp_add, unitPoint, Circle.coe_exp, mul_inv_cancel_left₀ (by positivity),
        ← Complex.ofReal_exp]
      push_cast
      ring
    have hconj : starRingEnd ℂ (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
        Complex.exp ((a : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I]
      push_cast
      ring_nf
    rw [hT₀, directedChange_apply]
    dsimp only
    rw [hconj, hexp, g.gluing j _ _ _ (by positivity), Knot.toSphereThree_eq_stereoInv]
    simp only [Int.cast_zero, zero_mul, sub_zero, Knot.Tube.scale_apply, hexp]
    rfl
  set A : Fin L.numComponents → ℝ := fun _ => 2 * π
  set B : Fin L.numComponents → ℝ := fun _ => 0
  have hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → v.toFun (T₀ i p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T₀ i) p (-A i, (B i : ℂ) * Complex.I * p.2) := by
    intro i p hp
    refine Eq.trans ?_ (hT₀' i p _).symm
    rw [hT₀]
    refine (hcf.2.1 i (directedChange p)
      (by rw [norm_directedChange_snd]; linarith)).trans ?_
    rw [g.tubes.tubeSign_eq_one hpos i]
    have e1 : directedChange (-A i, (B i : ℂ) * Complex.I * p.2) = -((1 : ℝ), (0 : ℂ)) := by
      have hπ : (2 * π) ≠ 0 := by positivity
      simp [directedChange_apply, A, B]
      field_simp
    rw [e1]
    exact (neg_one_smul ℝ _).trans (map_neg _ _).symm
  obtain ⟨u₁, G, hG, hdist, hglue, hmk⟩ :=
    T₀.exists_isGluedField (isRelativeVectorField v) (fun _ => by positivity) hvT
  have hcore : ∀ i t, T₀ i (t, 0) ∉
      ψ '' ((sphereLink L).complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rintro i t ⟨y, hy, he⟩
    refine g.core_notMem i ((2 * π)⁻¹ * t) ⟨y, (hcompl y).1 hy, ?_⟩
    rw [← directedChange_axis, ← hT₀]
    exact he
  have hext : ∀ y ∈ (sphereTube g.tubes).exterior,
      T₀.outerField A B v.toFun (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (uE y) := fun y hy =>
    outerField_eq_mfderiv hdir hmap.injOn hψd hcore hvT hu' hu'' hy
  have hsum : ∀ j, ∑ i, (sphereLink L).sphereLinkingNumber j i =
      ∑ i ∈ Finset.univ.erase j, F.linkingMatrix j i := fun j => by
    rw [← Finset.sum_erase Finset.univ (f := fun i => (sphereLink L).sphereLinkingNumber j i)
      (a := j) (by simp [Knot.Link.sphereLinkingNumber, Knot.Link.linkingNumber])]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [SpatialFramedLink.linkingMatrix, dif_neg (Finset.ne_of_mem_erase hi).symm]
    exact Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne L (Equiv.refl _)
      (Finset.ne_of_mem_erase hi).symm
  have hcharge : IsCharge (sphereLink L) k := fun j => by
    obtain ⟨a, ha⟩ := SpatialFramedLink.two_dvd_of_hasCharge (F := F) hk j
    exact ⟨k j - a, by rw [hsum]; linarith⟩
  refine ⟨hmap, hcharge, uE, K, T₀, _, u₁, G, hG, ?_, hdir, hext, hdist, hglue,
    hmk.trans (ofField_eq hhom).symm⟩
  rw [show k = fun j => Canon.Link.locusCharge L C h j from funext hkC]
  exact huE

/-- The charges of one structure agree up to twice the image of the linking matrix. -/
theorem exists_eq_add [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
    {S : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube S}
    {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {k k' : Fin n → ℤ} {u : NonsingularVectorField 3 M}
    (h : Manifold3.IsChargeStructure o Tb φ k (ofField u))
    (h' : Manifold3.IsChargeStructure o Tb φ k' (ofField u)) :
    ∃ d : Fin n → ℤ, ∀ j, k j = k' j + 2 * (framedLinkingMatrix Tb *ᵥ d) j := by
  let v : NonsingularVectorField 3 M := -u
  have e : (fun x => -v x) = u.toFun := funext fun x => neg_neg (u x)
  have hv : IsRelativeVectorField (𝓡 3) fun x => -v x := e ▸ isRelativeVectorField u
  have hu : SmoothEulerStructure.mk (fun x => -v x) hv = ofField u := by
    unfold ofField
    congr 1
  obtain ⟨l, V, hl⟩ := ChargeUnique.exists_knot_forall_hasCharge v hv (hu ▸ h)
  obtain ⟨l', V', hl'⟩ := ChargeUnique.exists_knot_forall_hasCharge v hv (hu ▸ h')
  obtain ⟨S, hS, hS'⟩ := ChargeUnique.exists_avoiding Tb V V'
  obtain ⟨hmap, -, -, K, T', -, -, -, -, -, hdir, -⟩ := h
  obtain ⟨s, hs, g⟩ := S.exists_isSurgeryGluing hmap hdir
  obtain ⟨kv, hkv⟩ := g.exists_hasCharge v
  obtain ⟨d, hd⟩ := hl S hS _ kv hkv
  obtain ⟨d', hd'⟩ := hl' S hS' _ kv hkv
  refine ⟨d - d', fun j => ?_⟩
  rw [hd, hd', mulVec_sub, Pi.sub_apply]
  ring

/-- The framed linking matrix of the tube in the sphere is the linking matrix of the link of
space. -/
theorem framedLinkingMatrix_sphereTube {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) :
    framedLinkingMatrix (sphereTube hτ.1) = F.linkingMatrix := by
  have hd : ∀ j, ((sphereTube hτ.1).corePair j).sphereLinkingNumber 0 1 = F.framingNumber j :=
    fun j => by
      refine Eq.trans ?_ (sphereLinkingNumber_corePair_ofPeriodOne
        (hτ.scale (c := 1 / 2) (by norm_num)) (Equiv.refl _) j)
      congr 1
  have h := Knot.Link.linkingMatrix_toSphere_ofPeriodOne F (Equiv.refl _)
  rw [framedLinkingMatrix, funext hd]
  exact h

/-- **Charges agree**: on a surgery presentation by positive tubes the charges of a nonsingular
field are those that present its smooth Euler structure in the official sense. -/
theorem hasCharge_iff [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : L.IsSurgeryGluing o.toOther τ ψ σ) (hpos : ∀ i, tubeSign (τ i) = 1)
    {u : NonsingularVectorField 3 M} {k : Fin L.numComponents → ℤ} :
    L.HasCharge o.toOther τ ψ σ u k ↔
      Manifold3.IsChargeStructure o (sphereTube g.tubes) ψ k (ofField u) := by
  have hpos' : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τ i) p := fun i => by
    rcases g.tubes.preservesOrientationAt_of_tubeSign i with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hpos i] at h
      norm_num at h
  refine ⟨isChargeStructure_of_hasCharge g hpos', fun h => ?_⟩
  let F : SpatialFramedLink := ⟨L, Canon.Link.normalField τ 1, g.tubes.isFraming_normalField⟩
  have hτ : F.toLink.HasTubeFramings τ F.framingNumber :=
    Canon.Link.hasTubeFramings_of_hasPushOffLinking g.tubes fun i =>
      F.hasPushOffLinking_framingNumber i
  obtain ⟨k₀, hk₀⟩ := (g.scale (c := 3) (by norm_num)).exists_hasCharge u
  have key := ChargeTwist.hasCharge_add (F := F) hτ g hpos hk₀
  have h0 := isChargeStructure_of_hasCharge g hpos' (key 0)
  obtain ⟨d, hd⟩ := exists_eq_add h h0
  have h1 := key d
  refine (congrArg (L.HasCharge o.toOther τ ψ σ u) (funext fun i => ?_)).mpr h1
  rw [hd]
  have h2 : framedLinkingMatrix (sphereTube g.tubes) = F.linkingMatrix :=
    framedLinkingMatrix_sphereTube hτ
  simp only [h2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mulVec, dotProduct,
    F.isSymm_linkingMatrix.apply]
  rfl

/-- Adapted fields do not see whether the discs of a tube are conjugated together with a reversal
of its new core. -/
theorem isChargeField_signed_iff (g : L.IsSurgeryGluing o.toOther τ ψ σ)
    {ε : Fin L.numComponents → ℤˣ} (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i))
    (hpos : ∀ i, tubeSign (τ i ∘ signedDisc (ε i)) = 1) {v : NonsingularVectorField 3 M}
    {w : ∀ x : M, TangentSpace (𝓡 3) x} {C : Canon.Link} :
    L.IsChargeField τ ψ σ v w C ↔ L.IsChargeField (fun i => τ i ∘ signedDisc (ε i)) ψ
      (fun i => σ i ∘ signedCore (ε i)) v w C := by
  have hd : ∀ i (p a : ℝ × ℂ), differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i ∘ signedCore (ε i)) p a =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (signedCore (ε i) p) (signedCore (ε i) a) := fun i p a =>
    congrArg (fun T => T a) ((((g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt
      (by simp)).hasMFDerivAt).comp p (signedCore (ε i)).hasFDerivAt.hasMFDerivAt).mfderiv
  have h2 : ∀ i (p : ℝ × ℂ), (signedCore (ε i) p).2 = p.2 := fun i p => by
    rw [show p = (p.1, p.2) from rfl, signedCore_apply]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => ?_) (and_congr
    (forall_congr' fun i => ?_) (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun q => imp_congr_left (forall_congr' fun i => ?_)) Iff.rfl)))))
  · refine (signedCore (ε i)).surjective.forall.trans (forall_congr' fun p => ?_)
    rw [h2, hpos, hd, ← hε i, show signedCore (ε i) (1, 0) = ((ε i : ℤ) : ℝ) • ((1 : ℝ), (0 : ℂ)) by
      simp [signedCore_apply], map_smul, neg_smul, neg_smul, one_smul]
    rfl
  · refine (signedCore (ε i)).surjective.forall.trans (forall_congr' fun p => ?_)
    rw [h2, hd, show signedCore (ε i) (0, p.2) = (0, p.2) by simp [signedCore_apply]]
    rfl
  · refine ⟨fun h t => ?_, fun h t => ?_⟩
    · show q ≠ σ i (signedCore (ε i) (t, 0))
      rw [signedCore_apply]
      exact h _
    · have h3 : q ≠ σ i (signedCore (ε i) (((ε i : ℤ) : ℝ) * t, 0)) := h _
      rwa [signedCore_apply, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
        one_mul] at h3

/-- **Charges agree**: the charges of a nonsingular field on a surgery presentation are those that
present its smooth Euler structure in the official sense, for the tube of the link of the 3-sphere
in which the discs of the negative tubes are conjugated. -/
theorem hasCharge_iff_signed [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : L.IsSurgeryGluing o.toOther τ ψ σ) {ε : Fin L.numComponents → ℤˣ}
    (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i))
    (h : L.IsOpenTubeFamily fun i => τ i ∘ signedDisc (ε i)) {u : NonsingularVectorField 3 M}
    {k : Fin L.numComponents → ℤ} :
    L.HasCharge o.toOther τ ψ σ u k ↔
      Manifold3.IsChargeStructure o (sphereTube h) ψ k (ofField u) := by
  let F : SpatialFramedLink := ⟨L, Canon.Link.normalField τ 1, g.tubes.isFraming_normalField⟩
  obtain ⟨-, g', hpos⟩ := g.signed (Canon.Link.hasTubeFramings_of_hasPushOffLinking g.tubes fun i =>
    F.hasPushOffLinking_framingNumber i) hε
  have hpos' : ∀ i, tubeSign (τ i ∘ signedDisc (ε i)) = 1 := h.tubeSign_eq_one hpos
  refine Iff.trans ?_ (hasCharge_iff g' hpos')
  simp only [Canon.Link.HasCharge, isChargeField_signed_iff g hε hpos', g, g', true_and]

end Published3.Links.ChargeStructure
