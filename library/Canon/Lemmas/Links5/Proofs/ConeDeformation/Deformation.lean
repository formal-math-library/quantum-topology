import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Lemmas.DehnSurgeryCompleteness.CompleteNear
import Canon.Lemmas.Links5.Proofs.ConeDeformation.CuspEnd
import Canon.Other.Proofs.Manifold.Hyperbolic.DeformedVolume
import Canon.Published5.ConeDeformation

/-!
# Deformations to cone structures

Let `M` be a manifold with one boundary torus whose interior has a complete hyperbolic structure.
The library has deformations of this structure to a cone structure as paths of developing pairs,
`Published5.IsDeformationToCone`, and as families of developing maps, `Canon.IsConeDeformation`.

Both ask for complex lengths of the meridian and the longitude that vary continuously from `0`, and
for the same end of the last structure. They differ in the structures in between: there the path has
an end with these complex lengths, which is a cusp or has an axis that the developing map avoids
near the end, while in the family only the holonomies have them.

## Main results

* `exists_path` and `exists_family`: a path of developing pairs is the same as a family of
  developing maps.
* `hasDehnSurgeryCoefficient_iff`: the two forms of the generalized Dehn surgery coefficient agree,
  if the coefficient `∞` is given to cusps alone.
* `isDeformationToCone_iff`: a path deforms the complete structure to a cone structure exactly when
  its family does and the end has at all times complex lengths, which vary continuously.
* `isDeformationToCone_of_forall`: this is so if the end is at all times a cusp or a tube about a
  geodesic.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups unitInterval

namespace Links5.ConeDeformation

/-! ### Paths and families -/

section Path

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- Every homeomorphism to the orbit space of a uniformizing group is that of a complete hyperbolic
structure. -/
theorem otherHomeomorph_induction
    {C : ∀ Δ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3),
      (X ≃ₜ MulAction.orbitRel.Quotient Δ Canon.UpperHalfSpace3) → Prop}
    (h : ∀ S : CompleteStructure X, C (otherGroup S.Γ) S.otherHomeomorph)
    {Δ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
    (hΔ : Canon.IsUniformizingGroup Δ X)
    (φ : X ≃ₜ MulAction.orbitRel.Quotient Δ Canon.UpperHalfSpace3) : C Δ φ := by
  obtain ⟨S, rfl⟩ := CompleteStructure.exists_otherGroup_eq hΔ
  let S' : CompleteStructure X :=
    { S with homeomorph := φ.trans (otherQuotientHomeomorph S.Γ).symm }
  have h1 : S'.otherHomeomorph = φ := Homeomorph.ext fun x =>
    (otherQuotientHomeomorph S.Γ).apply_symm_apply (φ x)
  exact h1 ▸ h S'

/-- A family of developing maps that starts at the complete structure is a path of developing
pairs. -/
theorem exists_path {F : I → Canon.HyperbolicDevelopingPair (otherGroup S.Γ)}
    (hF : Canon.IsDeformationOfComplete F) :
    ∃ φ : Path S.developingPair (DevelopingPair.ofOther S (F 1)),
      ∀ t, φ t = DevelopingPair.ofOther S (F t) :=
  ⟨{ toFun t := DevelopingPair.ofOther S (F t)
     continuous_toFun := by
      rw [← continuousOn_univ]
      refine DevelopingPair.continuousOn_ofOther S ?_
      rw [univ_prod_univ, continuousOn_univ]
      exact hF.1
     source' := DevelopingPair.ofOther_eq_developingPair S hF.2
     target' := rfl }, fun _ => rfl⟩

/-- A path of developing pairs that starts at the complete structure is a family of developing maps.
These determine the holonomies, and so the complex lengths and the coefficients of the ends. -/
theorem exists_family {P : DevelopingPair S.homeomorph} (φ : Path S.developingPair P) :
    ∃ F : I → Canon.HyperbolicDevelopingPair (otherGroup S.Γ), Canon.IsDeformationOfComplete F ∧
      ∀ t, (φ t).dev = (DevelopingPair.ofOther S (F t)).dev := by
  have hS := S.isUniformizingGroup
  have h0 : Continuous fun x : I × UpperHalfSpace => (φ x.1).dev x.2 :=
    continuous_eval.comp
      (((continuous_induced_dom.comp φ.continuous).comp continuous_fst).prodMk continuous_snd)
  refine ⟨fun t =>
    { developingMap q := UpperHalfSpace.toOther ((φ t).dev (UpperHalfSpace.toOther.symm q))
      holonomy := (isometryGroupEquiv.toMonoidHom.comp (φ t).hol).comp
        (otherGroupEquiv S.Γ).symm.toMonoidHom
      isUniformizingGroup := ⟨hS.properlyDiscontinuous, hS.eq_one_of_smul_eq, ⟨Homeomorph.refl _⟩⟩
      isLocalHomeomorph := (UpperHalfSpace.toOther.toHomeomorph.isLocalHomeomorph.comp
        (isLocalHomeomorph_dev (φ t))).comp
          UpperHalfSpace.toOther.symm.toHomeomorph.isLocalHomeomorph
      map_smul γ' q := ?_ }, ⟨?_, ?_⟩, fun t => ?_⟩
  · obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ'
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    rw [otherGroupEquiv_smul, IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply]
    show _ = isometryGroupEquiv ((φ t).hol ((otherGroupEquiv S.Γ).symm (otherGroupEquiv S.Γ γ))) _
    rw [MulEquiv.symm_apply_apply, isometryGroupEquiv_apply]
    exact congrArg _ ((φ t).dev_apply γ p)
  · exact UpperHalfSpace.toOther.continuous.comp (h0.comp (continuous_fst.prodMk
      (UpperHalfSpace.toOther.symm.continuous.comp continuous_snd)))
  · refine funext fun q => ?_
    show UpperHalfSpace.toOther ((φ 0).dev (UpperHalfSpace.toOther.symm q)) = q
    rw [φ.source]
    exact UpperHalfSpace.toOther.apply_symm_apply q
  · refine funext fun p => ?_
    rw [DevelopingPair.ofOther_dev]
    simp only [IsometryEquiv.symm_apply_apply]

/-- The holonomy depends on the developing map alone. -/
theorem hol_eq_of_dev_eq {P P' : DevelopingPair S.homeomorph} (h : P.dev = P'.dev) :
    P.hol = P'.hol := by
  refine MonoidHom.ext fun γ => UpperHalfSpace.isometryEquiv_eq_of_eqOn
    (isLocalHomeomorph_dev P).isOpenMap.isOpen_range (range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  rw [← P.dev_apply, h, P'.dev_apply]

/-- Complex lengths of the end depend on the developing map alone. -/
theorem isComplexLength_congr {P P' : DevelopingPair S.homeomorph} (h : P.dev = P'.dev) {m l : S.Γ}
    {g : SL(2, ℂ)} {L : ℝ × ℝ →ₗ[ℝ] ℂ} :
    P.IsComplexLength m l g L ↔ P'.IsComplexLength m l g L := by
  simp only [DevelopingPair.IsComplexLength, DevelopingPair.IsCuspEnd,
    DevelopingPair.IsAxialEndAlong, h, hol_eq_of_dev_eq h]

/-- Whether the end is a cusp depends on the developing map alone. -/
theorem isCuspEnd_congr {P P' : DevelopingPair S.homeomorph} (h : P.dev = P'.dev) {m l : S.Γ} :
    P.IsCuspEnd m l ↔ P'.IsCuspEnd m l := by
  simp only [DevelopingPair.IsCuspEnd, h]

/-- The generalized Dehn surgery coefficient depends on the developing map alone. -/
theorem hasDehnSurgeryCoefficient_congr {P P' : DevelopingPair S.homeomorph} (h : P.dev = P'.dev)
    {m l : S.Γ} {d : OnePoint (ℝ × ℝ)} :
    P.HasDehnSurgeryCoefficient m l d ↔ P'.HasDehnSurgeryCoefficient m l d := by
  simp only [DevelopingPair.HasDehnSurgeryCoefficient, DevelopingPair.IsCompleteNear,
    DevelopingPair.hyperbolicEDist, DevelopingPair.IsTubeEnd, h, hol_eq_of_dev_eq h]

end Path

/-! ### Complex lengths -/

section Length

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {m l : S.Γ}

/-- The complex lengths of an end are complex lengths of the holonomies. -/
theorem hasComplexLengths_of_isComplexLength (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ))
    {g₀ : SL(2, ℂ)} {a b : ℂ} (hc : IsCuspFrame S m l g₀ a b) {g : SL(2, ℂ)} {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (hL : (DevelopingPair.ofOther S D).IsComplexLength m l g L) :
    Canon.HasComplexLengths (D.holonomy (otherGroupEquiv S.Γ m))
      (D.holonomy (otherGroupEquiv S.Γ l)) (L (1, 0)) (L (0, 1)) := by
  have hhol : ∀ γ p, D.holonomy (otherGroupEquiv S.Γ γ) (UpperHalfSpace.toOther p) =
      UpperHalfSpace.toOther ((DevelopingPair.ofOther S D).hol γ p) := fun γ p => by
    rw [DevelopingPair.ofOther_hol, ← isometryGroupEquiv_apply, MulEquiv.apply_symm_apply]
  rcases hL.2 with ⟨rfl, h⟩ | ⟨-, h⟩
  · obtain ⟨g', u, v, d, ψ, hψ, -⟩ := exists_isCuspChart_of_isCuspEnd hc h
    refine Or.inr ⟨rfl, rfl, g', u, v, fun q => ?_⟩
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    rw [← UpperHalfSpace.toOther_shift, ← UpperHalfSpace.toOther_shift,
      ← UpperHalfSpace.toOther_smul, ← UpperHalfSpace.toOther_smul, ← UpperHalfSpace.toOther_smul,
      hhol, hhol, hψ.hol_left, hψ.hol_right]
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, _, hs⟩ := h
    have hm : ∀ p, (DevelopingPair.ofOther S D).hol m (g • p) =
        g • UpperHalfSpace.axial (L (1, 0)) p := fun p => by simpa using (hs 1 0).1 p
    have hl : ∀ p, (DevelopingPair.ofOther S D).hol l (g • p) =
        g • UpperHalfSpace.axial (L (0, 1)) p := fun p => by simpa using (hs 0 1).1 p
    refine Or.inl ⟨g, fun r w => ?_, fun r w => ?_⟩
    · rw [← toOther_tubePoint, ← toOther_tubePoint, ← UpperHalfSpace.toOther_smul,
        ← UpperHalfSpace.toOther_smul, hhol, hm, axial_tubePoint]
    · rw [← toOther_tubePoint, ← toOther_tubePoint, ← UpperHalfSpace.toOther_smul,
        ← UpperHalfSpace.toOther_smul, hhol, hl, axial_tubePoint]

/-- An end with the coefficient of a cone structure is a tube end on which the meridian rotates. -/
theorem exists_isTubeEnd_of_coneCoefficient {P : DevelopingPair S.homeomorph} {a : ℝ} (ha : a ≠ 0)
    (h : P.HasDehnSurgeryCoefficient m l (Published5.coneCoefficient a)) :
    ∃ v : ℂ, P.IsTubeEnd m l (2 * Real.pi * a * Complex.I) v := by
  rw [Published5.coneCoefficient, if_neg ha] at h
  obtain ⟨-, ⟨h, -⟩ | ⟨x, y, u, v, hd, -, ht, he⟩⟩ := h
  · exact absurd h (OnePoint.coe_ne_infty _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OnePoint.coe_injective hd)
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    push_cast at he
    field_simp at he
    exact ⟨v, by rwa [show 2 * Real.pi * a * Complex.I = u by linear_combination -he]⟩

end Length

/-! ### The comparison -/

section Cone

/-- **The coefficient of a cone structure.** -/
theorem coneCoefficient_eq : Published5.coneCoefficient = Canon.coneCoefficient :=
  funext fun a => by rw [Published5.coneCoefficient, Canon.coneCoefficient, one_div]

variable {M : Type*} [TopologicalSpace M] {e : Unit → Canon.Torus → M}
  {S : CompleteStructure (Canon.manifoldInterior 3 M)} {m l : S.Γ}

/-- **The two forms of the generalized Dehn surgery coefficient agree.** At an end near which the
structure is complete, the coefficient of `Canon.HasSurgeryCoefficient` asks for a cusp. -/
theorem hasDehnSurgeryCoefficient_iff (hM : Canon.IsCuspedHyperbolicManifold M e)
    (hml : Canon.IsPeripheralPair e S.otherHomeomorph () (otherGroupEquiv S.Γ m)
      (otherGroupEquiv S.Γ l)) (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ))
    {d : OnePoint (ℝ × ℝ)} :
    (DevelopingPair.ofOther S D).HasDehnSurgeryCoefficient m l d ∧
        (d = OnePoint.infty → (DevelopingPair.ofOther S D).IsCuspEnd m l) ↔
      ∃ u v : ℂ, Canon.HasSurgeryCoefficient e S.otherHomeomorph D () (otherGroupEquiv S.Γ m)
        (otherGroupEquiv S.Γ l) u v d := by
  obtain ⟨g₀, b, c, hc, -⟩ := exists_isCuspFrame_of_isPeripheralPair hM S hml
  have hg := hc.isCuspGenerators
  induction d using OnePoint.rec with
  | infty =>
    refine ⟨fun h => ⟨0, 0, rfl, rfl, (hasCuspEnd_iff hM hml D).2 (h.2 rfl)⟩,
      fun ⟨_, _, _, _, h⟩ => ?_⟩
    have h1 := (hasCuspEnd_iff hM hml D).1 h
    exact ⟨⟨hg, Or.inl ⟨rfl, h1.isCompleteNear hg⟩⟩, fun _ => h1⟩
  | coe d =>
    constructor
    · rintro ⟨⟨-, ⟨h, -⟩ | ⟨x, y, u, v, hd, -, ht, he⟩⟩, -⟩
      · exact absurd h (OnePoint.coe_ne_infty _)
      · obtain rfl := OnePoint.coe_injective hd
        exact ⟨u, v, (hasSurgeryEnd_iff hM hml D u v).2 ht, he⟩
    · rintro ⟨u, v, h, he⟩
      have ht := (hasSurgeryEnd_iff hM hml D u v).1 h
      exact ⟨⟨hg, Or.inr ⟨d.1, d.2, u, v, rfl, hol_ne_one_of_isTubeEnd hc ht, ht, he⟩⟩,
        fun h => absurd h (OnePoint.coe_ne_infty _)⟩

variable {P : DevelopingPair S.homeomorph} {φ : Path S.developingPair P}
  {F : I → Canon.HyperbolicDevelopingPair (otherGroup S.Γ)} {a : ℝ}

/-- A deformation to a cone structure is one for its family of developing maps. -/
theorem isConeDeformation_of_isDeformationToCone (hM : Canon.IsCuspedHyperbolicManifold M e)
    (hml : Canon.IsPeripheralPair e S.otherHomeomorph () (otherGroupEquiv S.Γ m)
      (otherGroupEquiv S.Γ l)) (hF : Canon.IsDeformationOfComplete F)
    (hφ : ∀ t, (φ t).dev = (DevelopingPair.ofOther S (F t)).dev)
    (h : Published5.IsDeformationToCone m l a φ) :
    Canon.IsConeDeformation e S.otherHomeomorph F (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l)
      a := by
  have hP : P.dev = (DevelopingPair.ofOther S (F 1)).dev := by rw [← hφ 1, φ.target]
  obtain ⟨g₀, b, c, hc, -⟩ := exists_isCuspFrame_of_isPeripheralPair hM S hml
  have hg := hc.isCuspGenerators
  obtain ⟨⟨u, v, hu0, hv0, hu1, hL⟩, hPa, hcusp⟩ := h
  refine ⟨hF, hml, ⟨fun t => (u t, v t), u.continuous.prodMk v.continuous⟩, Prod.ext hu0 hv0,
    fun t => ?_, ?_⟩
  · obtain ⟨g, Λ, hΛ, h1, h2⟩ := hL t
    show Canon.HasComplexLengths _ _ (u t) (v t)
    rw [← h1, ← h2]
    exact hasComplexLengths_of_isComplexLength (F t) hc ((isComplexLength_congr (hφ t)).1 hΛ)
  obtain ⟨g, Λ, hΛ, h1, h2⟩ := hL 1
  rw [φ.target, isComplexLength_congr hP] at hΛ
  rw [hasDehnSurgeryCoefficient_congr hP] at hPa
  show Canon.HasSurgeryCoefficient e S.otherHomeomorph (F 1) () _ _ (u 1) (v 1) _
  rcases eq_or_ne a 0 with rfl | ha
  · have h3 := (isCuspEnd_congr hP).1 (hcusp rfl)
    have h4 := eq_zero_of_isCuspEnd hc h3 hΛ
    rw [Canon.coneCoefficient, if_pos rfl]
    exact ⟨by rw [← h1, h4, LinearMap.zero_apply], by rw [← h2, h4, LinearMap.zero_apply],
      (hasCuspEnd_iff hM hml _).2 h3⟩
  · obtain ⟨w, ht⟩ := exists_isTubeEnd_of_coneCoefficient ha hPa
    obtain ⟨g', Λ', hΛ', h3, h4⟩ := exists_isComplexLength_of_isTubeEnd hc ht
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    have h5 := ((eq_or_eq_neg_of_isComplexLength hc hΛ hΛ').resolve_right fun h => by
      rw [h.1, h1, hu1, neg_eq_self] at h3
      simp [ha', Real.pi_ne_zero] at h3).2
    rw [Canon.coneCoefficient, if_neg ha]
    refine ⟨(hasSurgeryEnd_iff hM hml _ _ _).2 ?_, ?_⟩
    · rwa [hu1, ← h2, ← h5, h4]
    · rw [hu1]
      push_cast
      field_simp
      ring

/-- **The two forms of deformations to cone structures.** A path of hyperbolic structures deforms
the complete one to a cone structure exactly when its family of developing maps does and the end has
at all times complex lengths, which vary continuously. -/
theorem isDeformationToCone_iff (hM : Canon.IsCuspedHyperbolicManifold M e)
    (hml : Canon.IsPeripheralPair e S.otherHomeomorph () (otherGroupEquiv S.Γ m)
      (otherGroupEquiv S.Γ l)) (hF : Canon.IsDeformationOfComplete F)
    (hφ : ∀ t, (φ t).dev = (DevelopingPair.ofOther S (F t)).dev) :
    Published5.IsDeformationToCone m l a φ ↔
      Canon.IsConeDeformation e S.otherHomeomorph F (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l)
        a ∧
      ∃ u v : C(I, ℂ), ∀ t, ∃ (g : SL(2, ℂ)) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
        (φ t).IsComplexLength m l g L ∧ L (1, 0) = u t ∧ L (0, 1) = v t := by
  refine ⟨fun h => ⟨isConeDeformation_of_isDeformationToCone hM hml hF hφ h,
    let ⟨⟨u, v, _, _, _, hL⟩, _⟩ := h
    ⟨u, v, hL⟩⟩, fun ⟨h, u, v, hL⟩ => ?_⟩
  obtain ⟨g₀, b, c, hc, -⟩ := exists_isCuspFrame_of_isPeripheralPair hM S hml
  have hPa : P.HasDehnSurgeryCoefficient m l (Published5.coneCoefficient a) ∧
      (a = 0 → P.IsCuspEnd m l) := by
    obtain ⟨-, -, L, -, -, ha⟩ := h
    rw [← φ.target, hasDehnSurgeryCoefficient_congr (hφ 1), isCuspEnd_congr (hφ 1),
      coneCoefficient_eq]
    have h1 := (hasDehnSurgeryCoefficient_iff hM hml _).2 ⟨_, _, ha⟩
    exact ⟨h1.1, fun h => h1.2 (if_pos h)⟩
  -- the complete structure has a cusp
  have h0 : u 0 = 0 ∧ v 0 = 0 := by
    obtain ⟨g, L, h, h1, h2⟩ := hL 0
    rw [φ.source] at h
    rw [← h1, ← h2, eq_zero_of_isCuspEnd hc (isCuspEnd_developingPair hc) h]
    exact ⟨rfl, rfl⟩
  -- the meridian of the cone structure rotates
  have h1 : u 1 = 2 * Real.pi * a * Complex.I ∨ u 1 = -(2 * Real.pi * a * Complex.I) := by
    obtain ⟨g, L, hΛ, h1, -⟩ := hL 1
    rw [φ.target] at hΛ
    rcases eq_or_ne a 0 with rfl | ha
    · left
      rw [← h1, eq_zero_of_isCuspEnd hc (hPa.2 rfl) hΛ]
      simp
    · obtain ⟨w, ht⟩ := exists_isTubeEnd_of_coneCoefficient ha hPa.1
      obtain ⟨g', L', h', h3, -⟩ := exists_isComplexLength_of_isTubeEnd hc ht
      rw [← h1, ← h3]
      exact (eq_or_eq_neg_of_isComplexLength hc h' hΛ).imp And.left And.left
  rcases h1 with h1 | h1
  · exact ⟨⟨u, v, h0.1, h0.2, h1, hL⟩, hPa⟩
  · refine ⟨⟨-u, -v, by simp [h0.1], by simp [h0.2], by simp [h1], fun t => ?_⟩, hPa⟩
    obtain ⟨g, L, h, h1, h2⟩ := hL t
    exact ⟨_, _, isComplexLength_neg h, by simp [h1], by simp [h2]⟩

/-- **Ends with generalized Dehn surgery coefficients.** A family of developing maps that deforms
the complete structure to a cone structure is such a path if the end has at all times a generalized
Dehn surgery coefficient, with complex lengths that vary continuously. -/
theorem isDeformationToCone_of_forall (hM : Canon.IsCuspedHyperbolicManifold M e)
    (hφ : ∀ t, (φ t).dev = (DevelopingPair.ofOther S (F t)).dev)
    (h : Canon.IsConeDeformation e S.otherHomeomorph F (otherGroupEquiv S.Γ m)
      (otherGroupEquiv S.Γ l) a) (u v : C(I, ℂ))
    (huv : ∀ t, ∃ d, Canon.HasSurgeryCoefficient e S.otherHomeomorph (F t) ()
      (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l) (u t) (v t) d) :
    Published5.IsDeformationToCone m l a φ := by
  have hml := h.2.1
  refine (isDeformationToCone_iff hM hml h.1 hφ).2 ⟨h, u, v, fun t => ?_⟩
  obtain ⟨g₀, b, c, hc, -⟩ := exists_isCuspFrame_of_isPeripheralPair hM S hml
  have hg := hc.isCuspGenerators
  simp only [isComplexLength_congr (hφ t)]
  obtain ⟨d, hd⟩ := huv t
  induction d using OnePoint.rec with
  | infty =>
    exact ⟨1, 0, ⟨hc.isCuspGenerators, Or.inl ⟨rfl, (hasCuspEnd_iff hM hml _).1 hd.2.2⟩⟩,
      hd.1.symm, hd.2.1.symm⟩
  | coe d =>
    exact exists_isComplexLength_of_isTubeEnd hc ((hasSurgeryEnd_iff hM hml _ _ _).1 hd.1)

end Cone

end Links5.ConeDeformation

end
