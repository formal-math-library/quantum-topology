import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.AxisCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.DevelopedCount
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure
import Canon.Other.Proofs.Manifold.Hyperbolic.DeformedVolume

/-!
# Developing pairs moved by isometries

Let `Γ' = e Γ e⁻¹`. A developing pair `D` of `Γ` becomes one of `Γ'` with developing map
`k ∘ D ∘ e⁻¹`, whatever the isometry `k`; peripheral pairs and the developed volume are kept, and
so are surgery coefficients, the complex lengths changing to `s u`, `s v` with `s` the identity,
or `u ↦ -conj u` if `k` reverses orientation.

## Main results

* `Canon.HyperbolicDevelopingPair.conjugate`, `Canon.HasDevelopedVolume.conjugate`
* `Canon.exists_lengths_conjugate`
-/

noncomputable section

open MeasureTheory OnePoint Topology
open scoped MatrixGroups ComplexConjugate ENNReal

namespace Canon

open UpperHalfSpace3

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)

/-- The conjugate by `e` of an element of `Γ`, in `Γ' = e Γ e⁻¹`. -/
def conjugateElement (he : ∀ g, g ∈ Γ' ↔ e⁻¹ * g * e ∈ Γ) : Γ →* Γ' :=
  ((MulAut.conj e).toMonoidHom.comp Γ.subtype).codRestrict Γ' fun γ => (he _).2 (by
    show e⁻¹ * (e * γ * e⁻¹) * e ∈ Γ
    rw [show e⁻¹ * (e * γ * e⁻¹) * e = (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) by group]
    exact γ.2)

/-- The element of `Γ` whose conjugate by `e` is a given one of `Γ' = e Γ e⁻¹`. -/
def conjugatePreimage (he : ∀ g, g ∈ Γ' ↔ e⁻¹ * g * e ∈ Γ) : Γ' →* Γ :=
  ((MulAut.conj e⁻¹).toMonoidHom.comp Γ'.subtype).codRestrict Γ fun γ => by
    show e⁻¹ * γ * e⁻¹⁻¹ ∈ Γ
    rw [inv_inv]
    exact (he _).1 γ.2

variable (he : ∀ g, g ∈ Γ' ↔ e⁻¹ * g * e ∈ Γ)

theorem conjugatePreimage_conjugateElement (γ : Γ) :
    conjugatePreimage e he (conjugateElement e he γ) = γ :=
  Subtype.ext (show e⁻¹ * (e * γ * e⁻¹) * e⁻¹⁻¹ = (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) by group)

/-- The conjugate acts on moved points as the element on the points. -/
theorem conjugateElement_smul (γ : Γ) (p : UpperHalfSpace3) :
    conjugateElement e he γ • e p = e (γ • p) :=
  congrArg (fun q => e ((γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) q))
    (IsometryEquiv.inv_apply_self e p)

/-- The preimage acts on the preimages of points. -/
theorem conjugatePreimage_smul (γ : Γ') (p : UpperHalfSpace3) :
    conjugatePreimage e he γ • e.symm p = e.symm (γ • p) := by
  show e.symm ((γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (e⁻¹⁻¹ (e.symm p))) = _
  rw [inv_inv, IsometryEquiv.apply_symm_apply]
  rfl

include he in
/-- Two moved points are in one orbit exactly when the points are. -/
theorem mem_orbit_apply_iff (p q : UpperHalfSpace3) :
    e p ∈ MulAction.orbit Γ' (e q) ↔ p ∈ MulAction.orbit Γ q := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨conjugatePreimage e he γ, ?_⟩
    show conjugatePreimage e he γ • q = p
    have h := conjugatePreimage_smul e he γ (e q)
    rwa [show γ • e q = e p from hγ, IsometryEquiv.symm_apply_apply,
      IsometryEquiv.symm_apply_apply] at h
  · rintro ⟨γ, rfl⟩
    exact ⟨conjugateElement e he γ, conjugateElement_smul e he γ q⟩

/-- The orbit spaces of conjugate groups are homeomorphic by the conjugating isometry. -/
def orbitHomeomorph :
    MulAction.orbitRel.Quotient Γ UpperHalfSpace3 ≃ₜ
      MulAction.orbitRel.Quotient Γ' UpperHalfSpace3 where
  toEquiv := Quotient.congr e.toEquiv fun p q => (mem_orbit_apply_iff e he p q).symm
  continuous_toFun := Continuous.quotient_map' e.continuous fun _ _ h =>
    (mem_orbit_apply_iff e he _ _).2 h
  continuous_invFun := Continuous.quotient_map' e.symm.continuous fun p q h =>
    (mem_orbit_apply_iff e he _ _).1 (by
      rw [IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply]
      exact h)

theorem orbitHomeomorph_mk (p : UpperHalfSpace3) :
    orbitHomeomorph e he (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p) =
      Quotient.mk (MulAction.orbitRel Γ' UpperHalfSpace3) (e p) :=
  rfl

variable (h' : IsUniformizingGroup Γ' (MulAction.orbitRel.Quotient Γ' UpperHalfSpace3))
  (k : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)

/-- The developing pair of `e Γ e⁻¹` with developing map `k ∘ D ∘ e⁻¹`. -/
def HyperbolicDevelopingPair.conjugate (D : HyperbolicDevelopingPair Γ) :
    HyperbolicDevelopingPair Γ' where
  developingMap p := k (D.developingMap (e.symm p))
  holonomy := ((MulAut.conj k).toMonoidHom.comp D.holonomy).comp (conjugatePreimage e he)
  isUniformizingGroup := h'
  isLocalHomeomorph := k.toHomeomorph.isLocalHomeomorph.comp
    (D.isLocalHomeomorph.comp e.symm.toHomeomorph.isLocalHomeomorph)
  map_smul γ p := by
    show k (D.developingMap (e.symm (γ • p))) =
      k (D.holonomy (conjugatePreimage e he γ) (k⁻¹ (k (D.developingMap (e.symm p)))))
    rw [← conjugatePreimage_smul e he, D.map_smul, IsometryEquiv.inv_apply_self]

/-- The holonomy of the moved pair at a conjugate. -/
theorem holonomy_conjugate (D : HyperbolicDevelopingPair Γ) (γ : Γ) :
    (D.conjugate e he h' k).holonomy (conjugateElement e he γ) = k * D.holonomy γ * k⁻¹ := by
  show k * D.holonomy (conjugatePreimage e he (conjugateElement e he γ)) * k⁻¹ = _
  rw [conjugatePreimage_conjugateElement]

/-- Moving a developing pair keeps its developed volume. -/
theorem HasDevelopedVolume.conjugate {D : HyperbolicDevelopingPair Γ} {v : ℝ}
    (h : HasDevelopedVolume D v) : HasDevelopedVolume (D.conjugate e he h' k) v := by
  obtain ⟨hv, s, hs, hs', hsv⟩ := h
  refine ⟨hv, e '' s, ?_, fun p => ?_, ?_⟩
  · rw [show e '' s = e.symm ⁻¹' s from e.toEquiv.image_eq_preimage_symm s]
    exact hs.preimage e.symm.continuous.measurable
  · obtain ⟨γ, hγ, huniq⟩ := hs' (e.symm p)
    refine ⟨conjugateElement e he γ, ⟨_, hγ, ?_⟩, fun δ hδ => ?_⟩
    · rw [← conjugateElement_smul e he, IsometryEquiv.apply_symm_apply]
    · have h1 : conjugatePreimage e he δ • e.symm p ∈ s := by
        obtain ⟨q, hq, hqe⟩ := hδ
        rw [conjugatePreimage_smul, ← show e q = δ • p from hqe, IsometryEquiv.symm_apply_apply]
        exact hq
      refine Subtype.ext ?_
      rw [← huniq _ h1]
      show _ = e * (e⁻¹ * δ * e⁻¹⁻¹) * e⁻¹
      group
  · rw [← hsv]
    refine Eq.trans ?_ (MeasurePreserving.lintegral_comp
      (measurePreserving_isometryEquiv k.symm) (measurable_fiberCount D.isLocalHomeomorph hs))
    refine lintegral_congr fun y => ?_
    show _ = ((s ∩ D.developingMap ⁻¹' {k.symm y}).encard : ℝ≥0∞)
    rw [← e.injective.encard_image (s ∩ _)]
    congr 2
    ext p
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      refine ⟨q, ⟨hq, k.injective ?_⟩, rfl⟩
      have hp' : k (D.developingMap (e.symm (e q))) = y := hp
      rwa [IsometryEquiv.symm_apply_apply, ← IsometryEquiv.apply_symm_apply k y] at hp'
    · rintro ⟨q, ⟨hq, hqy⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, ?_⟩
      show k (D.developingMap (e.symm (e q))) = y
      rw [IsometryEquiv.symm_apply_apply, show D.developingMap q = k.symm y from hqy,
        IsometryEquiv.apply_symm_apply]

/-- Complex conjugation conjugates cylindrical coordinates about the vertical axis. -/
theorem conjugation_axisCoordinates (r : ℝ) (w : ℂ) :
    conjugation (axisCoordinates r w) = axisCoordinates r (conj w) := by
  ext1
  · simp [conjugation, axisCoordinates, ← Complex.exp_conj, Complex.conj_ofReal,
      -Complex.ofReal_tanh]
  · simp [conjugation, axisCoordinates]

/-- How an isometry moves frames: an axis frame goes to one with the coordinate `c + s w`, and a
frame at infinity to one in which translations are changed by `t`. -/
theorem exists_frames :
    ∃ (c : ℂ) (s t : ℂ ≃L[ℝ] ℂ) (i : UpperHalfSpace3 ≃ₜ UpperHalfSpace3),
      s (2 * Real.pi * Complex.I) = 2 * Real.pi * Complex.I ∧
      (∀ p, (i p).height = p.height) ∧
      (∀ a p, i (translationMatrix a • p) = translationMatrix (t a) • i p) ∧
      ∀ g : SL(2, ℂ), (∃ g' : SL(2, ℂ), ∀ r w,
          k (g • axisCoordinates r w) = g' • axisCoordinates r (c + s w)) ∧
        ∃ g' : SL(2, ℂ), ∀ p, k (g • p) = g' • i p := by
  obtain ⟨h, hk | hk⟩ := exists_eq_smul_or_eq_smul_conjugation k.isometry
  · refine ⟨0, .refl ℝ ℂ, .refl ℝ ℂ, .refl _, rfl, fun _ => rfl, fun _ _ => rfl,
      fun g => ⟨⟨h * g, fun r w => ?_⟩, h * g, fun p => ?_⟩⟩
    · rw [hk, ← mul_smul]
      simp
    · rw [hk, ← mul_smul]
      rfl
  · refine ⟨Real.pi * Complex.I, Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ),
      Complex.conjCLE, conjugation.toHomeomorph, ?_, fun _ => rfl, fun a p => ?_, fun g => ⟨⟨h *
        Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g * inversionMatrix, fun r w => ?_⟩,
        h * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g, fun p => ?_⟩⟩
    · simp [Complex.conj_ofReal, map_ofNat]
    · ext1
      · show conj (translationMatrix a • p).base = _
        simp [translationMatrix_smul_base, conjugation]
      · show (translationMatrix a • p).height = _
        rw [translationMatrix_smul_height, translationMatrix_smul_height]
        rfl
    · rw [hk, conjugation_smul, conjugation_axisCoordinates, mul_smul, mul_smul,
        inversionMatrix_smul_axisCoordinates]
      congr 3
      simp
    · rw [hk, conjugation_smul, ← mul_smul]
      rfl

variable {ι M : Type*} [TopologicalSpace M] {U : Set M} {E : ι → Torus → M}
  {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {i : ι}

/-- Moving keeps peripheral pairs. -/
theorem IsPeripheralPair.conjugate {m l : Γ} (h : IsPeripheralPair E φ i m l) :
    IsPeripheralPair E (φ.trans (orbitHomeomorph e he)) i (conjugateElement e he m)
      (conjugateElement e he l) := by
  obtain ⟨H, w, h0, hw, hH⟩ := h
  refine ⟨H, (⟨e, e.continuous⟩ : C(_, _)).comp w, h0, fun s t => ⟨?_, ?_⟩, fun s t => ?_⟩
  · show e (w (s + 1, t)) = conjugateElement e he l • e (w (s, t))
    rw [(hw s t).1, conjugateElement_smul]
  · show e (w (s, t + 1)) = conjugateElement e he m • e (w (s, t))
    rw [(hw s t).2, conjugateElement_smul]
  · rw [hH]
    simp [← orbitHomeomorph_mk e he]

/-- Moving keeps the neighbourhoods of the end. -/
theorem cuspRegion_conjugate (B : ι → Set UpperHalfSpace3) :
    cuspRegion E (φ.trans (orbitHomeomorph e he)) (fun j => e '' B j) i = cuspRegion E φ B i := by
  simp only [cuspRegion]
  congr 2
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, hp, (orbitHomeomorph e he).injective hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨e p, ⟨p, hp, rfl⟩, (orbitHomeomorph_mk e he p).symm.trans
      (congrArg (orbitHomeomorph e he) hx)⟩

/-- Moving by `k` changes complex lengths by one fixed map and keeps surgery coefficients. -/
theorem exists_lengths_conjugate :
    ∃ s : C(ℂ, ℂ), s 0 = 0 ∧
      (∀ f h u v, HasComplexLengths f h u v →
        HasComplexLengths (k * f * k⁻¹) (k * h * k⁻¹) (s u) (s v)) ∧
      ∀ (D : HyperbolicDevelopingPair Γ) (m l : Γ) (u v : ℂ) (d : OnePoint (ℝ × ℝ)),
        HasSurgeryCoefficient E φ D i m l u v d →
          HasSurgeryCoefficient E (φ.trans (orbitHomeomorph e he)) (D.conjugate e he h' k) i
            (conjugateElement e he m) (conjugateElement e he l) (s u) (s v) d := by
  obtain ⟨c, s, t, j, hs, hj, hjt, hframe⟩ := exists_frames k
  have hindep : ∀ (L : ℂ ≃L[ℝ] ℂ) (a b : ℂ), LinearIndependent ℝ ![a, b] →
      LinearIndependent ℝ ![L a, L b] := fun L a b h =>
    LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1 h x y
      (L.injective (by rw [map_add, map_smul, map_smul, hxy, map_zero]))
  refine ⟨⟨s, s.continuous⟩, map_zero s, fun f h u v hl => ?_, fun D m l u v d hd => ?_⟩
  · rcases hl with ⟨g, hf, hh⟩ | ⟨rfl, rfl, g, a, b, hab⟩
    · obtain ⟨⟨g', hg⟩, -⟩ := hframe g
      have key : ∀ f u, HasComplexLengthAlong g f u →
          HasComplexLengthAlong g' (k * f * k⁻¹) (s u) := fun f u hf r w => by
        obtain ⟨w, rfl⟩ : ∃ w', w = c + s w' := ⟨s.symm (w - c), by simp⟩
        rw [← hg, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
          IsometryEquiv.inv_apply_self, hf, hg, map_add, add_assoc]
      exact Or.inl ⟨g', key f u hf, key h v hh⟩
    · obtain ⟨-, g', hg⟩ := hframe g
      refine Or.inr ⟨map_zero s, map_zero s, g', t a, t b, fun p => ?_⟩
      obtain ⟨p, rfl⟩ := j.surjective p
      rw [← hg, ← hjt, ← hjt, ← hg, ← hg, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        IsometryEquiv.inv_apply_self, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        IsometryEquiv.inv_apply_self, (hab p).1, (hab p).2]
      exact ⟨rfl, rfl⟩
  · cases d with
    | infty =>
      obtain ⟨rfl, rfl, g, R, a, b, ψ, hR, hab, hψc, hψ, horb, hnhds⟩ := hd
      obtain ⟨-, g', hg⟩ := hframe g
      have hh : ∀ p, R < p.height → R < (j.symm p).height := fun p hp => by
        rwa [← hj, Homeomorph.apply_symm_apply]
      have htr : ∀ a p, j.symm (translationMatrix (t a) • p) = translationMatrix a • j.symm p :=
        fun a p => j.injective (by rw [hjt, Homeomorph.apply_symm_apply,
          Homeomorph.apply_symm_apply])
      refine ⟨map_zero s, map_zero s, g', R, t a, t b, fun p => e (ψ (j.symm p)), hR,
        hindep t a b hab, e.continuous.comp_continuousOn
          (hψc.comp j.symm.continuous.continuousOn hh), fun p hp => ?_, fun p q hp hq hpq => ?_, ?_⟩
      · obtain ⟨hD, hm, hl⟩ := hψ _ (hh p hp)
        refine ⟨?_, ?_, ?_⟩
        · show k (D.developingMap (e.symm (e (ψ (j.symm p))))) = _
          rw [IsometryEquiv.symm_apply_apply, hD, hg, Homeomorph.apply_symm_apply]
        · simp only [htr, hm, conjugateElement_smul]
        · simp only [htr, hl, conjugateElement_smul]
      · obtain ⟨n, n', hn⟩ := horb _ _ (hh p hp) (hh q hq) ((mem_orbit_apply_iff e he _ _).1 hpq)
        refine ⟨n, n', j.symm.injective ?_⟩
        rw [hn, ← htr]
        congr 3
        simp only [map_add, ← zsmul_eq_mul, map_zsmul]
      · intro T hT
        have hset : (fun p => e (ψ (j.symm p))) '' {p | T < p.height} =
            e '' (ψ '' {p | T < p.height}) := by
          rw [Set.image_image]
          ext x
          constructor
          · rintro ⟨p, hp, rfl⟩
            exact ⟨j.symm p, show T < (j.symm p).height by
              rwa [← hj, Homeomorph.apply_symm_apply], rfl⟩
          · rintro ⟨p, hp, rfl⟩
            exact ⟨j p, show T < (j p).height by rwa [hj], by simp⟩
        rw [hset, cuspRegion_conjugate e he (fun _ => ψ '' {p | T < p.height})]
        exact hnhds T hT
    | coe d =>
      obtain ⟨⟨g, R, ψ, hR, huv, hψc, hψ, horb, hnhds⟩, hd⟩ := hd
      obtain ⟨⟨g', hg⟩, -⟩ := hframe g
      set J : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, s.symm (x.2 - c)) with hJ
      have hJc : Continuous J := by fun_prop
      have hmem : ∀ x ∈ Set.Ioo 0 R ×ˢ (Set.univ : Set ℂ), J x ∈ Set.Ioo 0 R ×ˢ Set.univ :=
        fun x hx => ⟨hx.1, trivial⟩
      refine ⟨⟨g', R, fun x => e (ψ (J x)), hR, hindep s u v huv,
        e.continuous.comp_continuousOn (hψc.comp hJc.continuousOn hmem),
        fun r hr w => ?_, fun x hx y hy hxy => ?_, ?_⟩, ?_⟩
      · obtain ⟨hD, hm, hl⟩ := hψ r hr (s.symm (w - c))
        refine ⟨?_, ?_, ?_⟩
        · show k (D.developingMap (e.symm (e (ψ (r, s.symm (w - c)))))) = _
          rw [IsometryEquiv.symm_apply_apply, hD, hg, ContinuousLinearEquiv.apply_symm_apply,
            add_sub_cancel]
        · simp only [hJ, ContinuousMap.coe_mk, add_sub_right_comm, map_add,
            ContinuousLinearEquiv.symm_apply_apply, hm, conjugateElement_smul]
        · simp only [hJ, ContinuousMap.coe_mk, add_sub_right_comm, map_add,
            ContinuousLinearEquiv.symm_apply_apply, hl, conjugateElement_smul]
      · obtain ⟨n, n', hn⟩ := horb _ (hmem x hx) _ (hmem y hy)
          ((mem_orbit_apply_iff e he _ _).1 hxy)
        simp only [hJ, Prod.ext_iff] at hn
        refine ⟨n, n', Prod.ext hn.1 ?_⟩
        have h2 := congrArg s hn.2
        simp only [← zsmul_eq_mul, map_add, map_zsmul,
          ContinuousLinearEquiv.apply_symm_apply] at h2 ⊢
        show x.2 = y.2 + n • s u + n' • s v
        linear_combination h2
      · intro r hr
        have hset : (fun x => e (ψ (J x))) '' (Set.Ioo 0 r ×ˢ Set.univ) =
            e '' (ψ '' (Set.Ioo 0 r ×ˢ Set.univ)) := by
          rw [Set.image_image]
          ext x
          constructor
          · rintro ⟨p, hp, rfl⟩
            exact ⟨J p, ⟨hp.1, trivial⟩, rfl⟩
          · rintro ⟨p, hp, rfl⟩
            exact ⟨(p.1, c + s p.2), ⟨hp.1, trivial⟩, by simp [hJ]⟩
        rw [hset, cuspRegion_conjugate e he (fun _ => ψ '' (Set.Ioo 0 r ×ˢ Set.univ))]
        exact hnhds r hr
      · show (d.1 : ℂ) * s u + (d.2 : ℂ) * s v = _
        rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add,
          Complex.real_smul, Complex.real_smul, hd, hs]

end Canon

end
