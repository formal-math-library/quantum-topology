/-
The change of a glued field with the field of an exterior piece.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree.Cut
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GluedFields
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ExteriorDifference

/-!
# The exterior piece of a glued field

Let a piece of a closed cut manifold with necks be the exterior piece of a surgery, embedded as
in the cut.  The inclusion carries the constant field of the ends to the field of the necks on
the collars of the seams, and a pushed field is a positive multiple of the glued one.  So two
glued fields which differ on this piece alone are images of fields of the piece with constant
direction on the ends, whose degrees differ as those of the glued pieces, and a map of the
structures which reads charges in meridians changes by the image of the difference of the
classes on the piece.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.field_incl_eq`: the collar.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_mfderiv_pushed_eq`: pushed fields.
* `SeibergWitten.TorsionSide.TorusCut.Neck.sub_eq_apply_fieldClass_sub_of_exterior`: the change.
-/

open scoped Manifold ContDiff Matrix
open Set Function Module Manifold AlgebraicTopology SingularHomology

noncomputable section

/-- On a piece the exhaustion is not positive on the image of the push. -/
theorem SeibergWitten.TorsionSide.TorusManifold.Data.exhaustion_push_nonpos
    {P : SeibergWitten.TorsionSide.TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}
    (d : P.Data b) (z : P.carrier) : d.exhaustion (d.push z) ≤ 0 := by
  refine not_lt.1 fun hz => ?_
  obtain ⟨i, p, hp, hpz⟩ := (d.exhaustion_pos_iff _).1 hz
  have hmem : d.push z ∈ P.inner := d.range_push ▸ mem_range_self z
  rw [← hpz, P.torusEnd_mem_inner_iff] at hmem
  linarith

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder
open Canon (differential)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

/-- **The collar of an end in the manifold**: the inclusion carries the first constant field of
the end below height one to the field of the necks. -/
theorem field_incl_eq (h : C.IsMatched d r) (a : ι) {x : (P a).carrier}
    (h0 : 0 < (d a).exhaustion x) (h1 : (d a).exhaustion x < 1) :
    C.incl a x ∈ C.seamRegion d 1 ∧ (N.field (C.incl a x) : E3) =
      mfderiv (𝓡 3) (𝓡 3) (C.incl a) x
        (∑ l, direction (d a).isFrame (d a).endField x l • (d a).frame l x) := by
  obtain ⟨i, y, hy, rfl⟩ := (d a).exists_endMap_eq h0
  rw [(d a).exhaustion_endMap i hy] at h1
  have hflat : ∑ l, direction (d a).isFrame (d a).endField
      ((P a).endMap i ((d a).endCoord i) y) l •
        (d a).frame l ((P a).endMap i ((d a).endCoord i) y) =
        flatField (d a).isFrame (d a).endField 0 ((P a).endMap i ((d a).endCoord i) y) := by
    simp [flatField, axisTurn, Fin.sum_univ_three, (d a).direction_two _ h0]
  rw [hflat, ← (d a).mfderiv_endMap i y hy 0]
  suffices H : ∀ σ : Σ a, Fin (P a).numEnds, ∀ s, C.side s = σ →
      C.incl σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) y) ∈ C.seamRegion d 1 ∧
      (N.field (C.incl σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) y)) : E3) =
        mfderiv (𝓡 3) (𝓡 3) (C.incl σ.1) ((P _).endMap σ.2 ((d _).endCoord σ.2) y)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ((P _).endMap σ.2 ((d _).endCoord σ.2)) y
            (Pi.single 0 1)) from H ⟨a, i⟩ _ (C.side.apply_symm_apply _)
  rintro σ ⟨k, c⟩ rfl
  have hys : y ∈ slab 1 := mem_slab.2 (abs_lt.2 ⟨by linarith, h1⟩)
  have hE : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3)
      ((P (C.side (k, c)).1).endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2)) y :=
    (((P _).isTorusCollar_endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2)
      ((d _).endCoord_two _) 1).contMDiffAt hys).mdifferentiableAt (by simp)
  have hcomp : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) y (Pi.single 0 1) : E3) =
      mfderiv (𝓡 3) (𝓡 3) (C.incl (C.side (k, c)).1)
        ((P _).endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2) y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3)
          ((P _).endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2)) y
            (Pi.single 0 1)) :=
    DFunLike.congr_fun (mfderiv_comp y
      ((C.isLocalDiffeomorph_incl (C.side (k, c)).1).mdifferentiable (by simp) _) hE)
      (Pi.single 0 1)
  rw [← hcomp]
  show C.sideMap d (k, c) y ∈ _ ∧ (N.field (C.sideMap d (k, c) y) : E3) = _
  cases c
  · exact ⟨mem_iUnion.2 ⟨k, mem_image_of_mem _ hys⟩, N.field_seamCollar k y hys⟩
  · set F : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
      ![ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 2]
    have hF : ⇑F = seamFlip := funext fun v => funext fun j => by
      fin_cases j <;> simp [F, seamFlip]
    have hys' : F y ∈ slab 1 := by simpa [hF, mem_slab, seamFlip] using hys
    have hcol : C.sideMap d (k, true) = C.seamCollar d k ∘ F := funext fun v => by
      show _ = C.seamCollar d k (F v)
      rw [hF, h.seamCollar_eq_sideMap_true, seamFlip_seamFlip]
    have hk : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) (F y) :=
      ((IsMatched.isTorusCollar_seamCollar k 1).contMDiffAt hys').mdifferentiableAt (by simp)
    have hFe : F (Pi.single 0 1) = Pi.single 0 1 := by
      rw [hF]
      funext l
      fin_cases l <;> simp [seamFlip]
    rw [hcol, mfderiv_comp y hk F.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, F.fderiv]
    refine ⟨mem_iUnion.2 ⟨k, mem_image_of_mem _ hys'⟩, (N.field_seamCollar k _ hys').trans ?_⟩
    show _ = mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) (F y) (F (Pi.single 0 1))
    rw [hFe]

variable {N}

/-- **The pushed field of a piece** is a positive multiple of the glued field of the directions. -/
theorem exists_mfderiv_pushed_eq {w : ∀ a, (P a).Field} {v : M.Field}
    (hv : N.IsGluedField w v) {u : M.Field}
    (hu : ∀ x, (u x : E3) = ∑ i, direction N.isFrame v x i • (N.frame i x : E3)) (a : ι)
    (z : (P a).carrier) :
    ∃ c : ℝ, 0 < c ∧ (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z (w a z) : E3) =
      c • (u (C.pushed d a z) : E3) := by
  set he := N.isFrame_piece a
  set k := Real.sqrt (∑ j, he.coeff j z (w a z) ^ 2)
  have hk : 0 < k := Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (sum_sq_coeff_ne_zero he ((hv.isEndField a).ne_zero z)).symm)
  refine ⟨k, hk, ?_⟩
  have hwz : w a z = ∑ i, (k * direction he (w a) z i) • N.pieceFrame a i z := by
    conv_lhs => rw [he.coeff_sum_eq (w a) (mem_univ z)]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = (k * (k⁻¹ * _)) • _
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  have hfac : ∀ i, stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i
      (C.pushed d a z) * direction he (w a) z i = direction he (w a) z i := fun i => by
    unfold stretchFactor
    split_ifs with hi
    · by_cases hU : C.pushed d a z ∈ C.seamRegion d 1
      · have h2 : direction he (w a) z i = 0 := by
          rw [hi, ← hv.direction_pushed, hv.direction_seamRegion _ hU]
          exact N.isRotatedFlatRegion.direction_two _ hU
        rw [h2, mul_zero]
      · simp [neckScale, indicator_of_notMem hU]
    · rw [one_mul]
  set L := mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z
  refine ((congrArg L hwz).trans (map_sum L _ _)).trans
    (Eq.trans (b := ∑ i, k • (direction he (w a) z i • (N.frame i (C.pushed d a z) : E3)))
      (Finset.sum_congr rfl fun i _ => ?_) ?_)
  · refine (map_smul L _ _).trans ?_
    show (k * direction he (w a) z i) • (L (N.pieceFrame a i z) : E3) = _
    rw [show (L (N.pieceFrame a i z) : E3) = _ from N.mfderiv_pushed a z i, smul_smul, smul_smul,
      mul_assoc, mul_comm (direction he (w a) z i), hfac]
  · rw [← Finset.smul_sum, hu, hv.direction_pushed]

section Exterior

variable [ConnectedSpace M.carrier]
  {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M.carrier}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : Canon.SphereThree → M.carrier} {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}
  {A : Type*} [AddCommGroup A] {D : SmoothEulerStructure (𝓡 3) M.carrier → A}
  {J : integralH1 M.carrier →+ A} {μ : Fin L.numComponents → A}

/-- **The change with the field of the exterior piece.** -/
theorem sub_eq_apply_fieldClass_sub_of_exterior (h : C.IsMatched d r) {a : ι}
    [ConnectedSpace (P a).carrier]
    (hp : IsExteriorPiece L o σ (d a).frame (C.incl a)) (g : L.IsSurgeryGluing o τ ψ σ)
    {r₀ : Fin L.numComponents → ℝ}
    (hE : IsTubeEnds σ (d a).isFrame (C.incl a) (d a).exhaustion
      (direction (d a).isFrame (d a).endField) r₀)
    (hcharge : ∀ (G₁ G₂ : Canon.NonsingularVectorField 3 M.carrier)
      (k₁ k₂ : Fin L.numComponents → ℤ),
      L.HasCharge o τ ψ σ G₁ k₁ → L.HasCharge o τ ψ σ G₂ k₂ →
        ∃ m : Fin L.numComponents → ℤ, (∀ j, k₁ j = k₂ j + 2 * m j) ∧
          D (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁)) -
            D (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂)) =
              ∑ j, m j • μ j)
    (hlocal : ∀ (W K : Set M.carrier), IsOpen W → IsClosed K → K ⊆ W →
      ∀ {a a' b b' : (q : M.carrier) → TangentSpace (𝓡 3) q}
        (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a)
        (ha' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a')
        (hb : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
        (hb' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b'),
        (∀ q ∉ K, a q = a' q) → (∀ q ∉ K, b q = b' q) → EqOn a b W → EqOn a' b' W →
          D (SmoothEulerStructure.mk a ha) - D (SmoothEulerStructure.mk a' ha') =
            D (SmoothEulerStructure.mk b hb) - D (SmoothEulerStructure.mk b' hb'))
    {κ : integralH1 (P a).carrier →+ Fin L.numComponents → ℤ} (hκb : Bijective κ)
    (hκ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hl : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
      (γ : C(stdSimplex ℝ (Fin 2), (P a).carrier)),
      (∀ s, C.incl a (γ s) = ψ (Canon.toSphereThree (δ (s.1 1)))) →
        ∀ i, κ (cycleClass ℤ (singularChainComplexB ℤ (P a).carrier) 1
          (singularChainComplexB.ofSimplex ℤ 1 γ)) i = Canon.linkingNumber (hl i))
    (hμ : ∀ x, J (integralH1.map (C.incl a) x) = ∑ i, κ x i • μ i)
    {m : (P a).H} (hm : (P a).IsCentre m) {inclA : (P a).H →+ A}
    (hincl : ∀ x, inclA ((P a).classMap x) = J (integralH1.map (C.incl a) x))
    {w w' : ∀ a, (P a).Field} {v v' : M.Field} (hv : N.IsGluedField w v)
    (hv' : N.IsGluedField w' v') (heq : ∀ c, c ≠ a → w c = w' c) :
    D (SmoothEulerStructure.mk v hv.isRelative) - D (SmoothEulerStructure.mk v' hv'.isRelative) =
      inclA ((d a).fieldClass m (w a) - (d a).fieldClass m (w' a)) := by
  classical
  let : MeasurableSpace M.carrier := borel _
  have : BorelSpace M.carrier := ⟨rfl⟩
  let : MeasurableSpace (P a).carrier := borel _
  have : BorelSpace (P a).carrier := ⟨rfl⟩
  set e := d a
  obtain ⟨v₁, hv₁, hv₁e, hv₁m⟩ := hv.exists_normalised
  obtain ⟨v₁', hv₁', hv₁'e, hv₁'m⟩ := hv'.exists_normalised
  rw [← hv₁m, ← hv₁'m]
  have hveq : ∀ q, (∀ z, C.pushed d a z = q → 1 < e.exhaustion z) → v₁ q = v₁' q := fun q hq => by
    refine (hv₁e q).trans (Eq.trans ?_ (hv₁'e q).symm)
    rw [hv.direction_eq_of_eq hv' q fun c z hcz hz => ?_]
    by_cases hc : c = a
    · subst hc
      exact absurd hz (not_le.2 (hq z hcz))
    · exact heq c hc
  -- the fields of the piece
  obtain ⟨uh, huh, huh0, huhv⟩ := hp.exists_pullback v₁ hv₁.contMDiff hv₁.ne_zero
  obtain ⟨uh', huh', huh'0, huh'v⟩ := hp.exists_pullback v₁' hv₁'.contMDiff hv₁'.ne_zero
  set n₀ := direction e.isFrame e.endField
  let ξ : (P a).Field := fun x => ∑ l, n₀ x l • e.frame l x
  have hξs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, ξ x⟩ : TangentBundle (𝓡 3) (P a).carrier) :=
    ContMDiff.sum_section fun l _ =>
      ((contMDiff_pi_space.1 (SeibergWitten.contMDiff_direction e.isFrame e.endField
        e.isEndField.contMDiff e.isEndField.ne_zero)) l).smul_section fun x =>
          (e.isFrame.contMDiffOn l).contMDiffAt Filter.univ_mem
  have hξn : ∀ x, direction e.isFrame ξ x = n₀ x := fun x =>
    direction_sum_direction_smul e.isFrame e.isFrame e.endField x rfl
  have hξ0 : ∀ x, ξ x ≠ 0 := fun x h0 => by
    have h1 := hξn x
    have h2 : direction e.isFrame ξ x = 0 := by
      funext i
      simp [direction, h0]
    have h3 := sum_sq_direction e.isFrame e.endField (e.isEndField.ne_zero x)
    rw [show direction e.isFrame e.endField x = 0 from h1.symm.trans h2] at h3
    simp at h3
  have hcol : ∀ {w₁ : ∀ a, (P a).Field} {v₀ v₂ : M.Field}, N.IsGluedField w₁ v₀ →
      (∀ x, (v₂ x : E3) = ∑ i, direction N.isFrame v₀ x i • (N.frame i x : E3)) →
      ∀ {u : (P a).Field},
      (∀ x, differential (𝓡 3) (𝓡 3) (C.incl a) x (u x) = (v₂ (C.incl a x) : E3)) →
      ∀ x, 0 < e.exhaustion x → e.exhaustion x < 1 →
        C.incl a x ∈ C.seamRegion d 1 ∧ ∃ c : ℝ, 0 < c ∧ u x = c • ξ x := by
    intro w₁ v₀ v₂ hv₀ hv₂ u hu x hx0 hx1
    obtain ⟨hU, hfield⟩ := N.field_incl_eq h a hx0 hx1
    refine ⟨hU, ?_⟩
    set q := C.incl a x
    set k := Real.sqrt (∑ j, N.isFrame.coeff j q (N.field q) ^ 2)
    have hfq : N.field q ≠ 0 := fun h0 => hξ0 x ((hp.bijective_differential x).1
      ((hfield.symm.trans h0).trans (map_zero (differential (𝓡 3) (𝓡 3) (C.incl a) x)).symm))
    have hk : 0 < k := Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (sum_sq_coeff_ne_zero N.isFrame hfq).symm)
    refine ⟨k⁻¹, inv_pos.2 hk, (hp.bijective_differential x).1 ((hu x).trans ?_)⟩
    refine ((hv₂ q).trans ?_).trans
      (map_smul (differential (𝓡 3) (𝓡 3) (C.incl a) x) k⁻¹ (ξ x)).symm
    rw [hv₀.direction_seamRegion q hU]
    refine Eq.trans ?_ (congrArg (fun t : E3 => k⁻¹ • t) hfield)
    show (∑ i, direction N.isFrame N.field q i • N.frame i q) = k⁻¹ • N.field q
    conv_rhs => rw [N.isFrame.coeff_sum_eq N.field (mem_univ q), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm
  let s : (P a).carrier → ℝ := fun x => Real.smoothTransition (4 * e.exhaustion x - 1)
  have hss : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).contMDiff.comp e.contMDiff_exhaustion
  have hs0 : ∀ x, e.exhaustion x ≤ 1 / 4 → s x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs1 : ∀ x, 1 / 2 ≤ e.exhaustion x → s x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  let T : (P a).Field → (P a).Field := fun u x => (1 - s x) • u x + s x • ξ x
  have hTlow : ∀ u x, e.exhaustion x ≤ 1 / 4 → T u x = u x := fun u x hx => by
    simp [T, hs0 x hx]
  -- beyond height zero the direction is the constant one
  have hTξ : ∀ {u : (P a).Field},
      (∀ x, 0 < e.exhaustion x → e.exhaustion x < 1 → ∃ c : ℝ, 0 < c ∧ u x = c • ξ x) →
      ∀ x, 0 < e.exhaustion x → ∃ c : ℝ, 0 < c ∧ T u x = c • ξ x := by
    intro u hu x hx
    rcases lt_or_ge (e.exhaustion x) (1 / 2) with h2 | h2
    · obtain ⟨c, hc, hux⟩ := hu x hx (by linarith)
      refine ⟨(1 - s x) * c + s x, ?_, by simp only [T, hux, smul_smul, ← add_smul]⟩
      rcases (Real.smoothTransition.le_one (4 * e.exhaustion x - 1)).eq_or_lt with h3 | h3
      · simp only [s, h3]
        norm_num
      · nlinarith [mul_pos (sub_pos.2 h3) hc,
          Real.smoothTransition.nonneg (4 * e.exhaustion x - 1)]
    · exact ⟨1, one_pos, by simp [T, hs1 x h2]⟩
  have hTs : ∀ {u : (P a).Field},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (P a).carrier)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, T u x⟩ : TangentBundle (𝓡 3) (P a).carrier) := fun hu =>
    ((contMDiff_const.sub hss).smul_section hu).add_section (hss.smul_section hξs)
  have hT0 : ∀ {u : (P a).Field}, (∀ x, u x ≠ 0) →
      (∀ x, 0 < e.exhaustion x → e.exhaustion x < 1 → ∃ c : ℝ, 0 < c ∧ u x = c • ξ x) →
      ∀ x, T u x ≠ 0 := fun {u} hu0 hu x => by
    rcases le_or_gt (e.exhaustion x) 0 with hx | hx
    · rw [hTlow u x (by linarith)]
      exact hu0 x
    · obtain ⟨c, hc, hcx⟩ := hTξ hu x hx
      rw [hcx]
      exact smul_ne_zero hc.ne' (hξ0 x)
  have huhξ := fun x hx hx' => (hcol hv hv₁e huhv x hx hx').2
  have huh'ξ := fun x hx hx' => (hcol hv' hv₁'e huh'v x hx hx').2
  have hdir : ∀ {u : (P a).Field},
      (∀ x, 0 < e.exhaustion x → e.exhaustion x < 1 → ∃ c : ℝ, 0 < c ∧ u x = c • ξ x) →
      ∀ x, 0 < e.exhaustion x → direction e.isFrame (T u) x = n₀ x := fun {u} hu x hx => by
    obtain ⟨c, hc, hcx⟩ := hTξ hu x hx
    refine (direction_eq_of_coeff_eq_mul e.isFrame e.isFrame hc fun i => ?_).trans (hξn x)
    rw [hcx, map_smul, smul_eq_mul]
  have huu : ∀ x, 0 < e.exhaustion x → T uh' x = T uh x := fun x hx => by
    rcases lt_or_ge (e.exhaustion x) (1 / 2) with h2 | h2
    · have hq := (hcol hv hv₁e huhv x hx (by linarith)).1
      have hvv : v₁ (C.incl a x) = v₁' (C.incl a x) := by
        refine (hv₁e _).trans (Eq.trans ?_ (hv₁'e _).symm)
        rw [hv.direction_seamRegion _ hq, hv'.direction_seamRegion _ hq]
      have huu0 : uh' x = uh x := (hp.bijective_differential x).1
        ((huh'v x).trans ((congrArg (fun t => (t : E3)) hvv).symm.trans (huhv x).symm))
      simp only [T, huu0]
    · simp [T, hs1 x h2]
  have hpush : ∀ z, C.pushed d a z = C.incl a (e.push z) := fun z => rfl
  have heqK : ∀ q ∉ C.incl a '' {x | e.exhaustion x ≤ 0}, v₁ q = v₁' q := fun q hq =>
    hveq q fun z hz => absurd ⟨e.push z, e.exhaustion_push_nonpos z, (hpush z).symm.trans hz⟩ hq
  obtain ⟨x, hx, hxdeg⟩ := hE.exists_sub_eq_of_eqOn hp g hcharge hκ hlocal hκb
    (C.incl a).continuous hμ (P a).orientation e.orientation_eq hv₁.isRelative hv₁'.isRelative
    (hTs huh) (hT0 huh0 huhξ) (hTs huh') (hT0 huh'0 huh'ξ) le_rfl (η := 1 / 4) (by norm_num)
    (fun y hy => by rw [hTlow uh y (by linarith)]; exact huhv y)
    (fun y hy => by rw [hTlow uh' y (by linarith)]; exact huh'v y)
    (hdir huhξ) huu heqK
  rw [hx]
  refine (hincl x).symm.trans (congrArg inclA ((b a).ext_elem fun j => ?_))
  -- the degrees on the piece
  have hα := e.isWindingHom_circleMap j
  have hpushα : IsWindingHom (e.circleMap j ∘ e.push)
      ((((b a).coord j).toAddMonoidHom).comp (P a).classMap) := by
    have hid : integralH1.map e.push = LinearMap.id :=
      (integralH1.map_eq_of_homotopic e.homotopic_push).symm.trans integralH1.map_id
    have h1 : IsWindingHom (e.circleMap j ∘ e.push)
        (((((b a).coord j).toAddMonoidHom).comp (P a).classMap).comp
          (integralH1.map e.push).toAddMonoidHom) := hα.comp_continuousMap e.push
    rw [hid] at h1
    exact h1
  have hdeg : ∀ {u : (P a).Field}, IsEndField e.isFrame e.endField u →
      IsTuraevClass.degree (P a).orientation e.isFrame (e.circleMap j ∘ e.push) u =
        e.degree u j := fun hu => by
    rw [e.degree_eq_sum_coord hu
      ((e.contMDiff_circleMap j).comp e.isLocalDiffeomorph_push.contMDiff) hpushα,
      Finset.sum_eq_single j]
    · simp [Basis.coord_apply]
    · intro l _ hl
      simp [Basis.coord_apply, hl]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have hbig : ∀ {w₁ : ∀ a, (P a).Field} {v₀ : M.Field}, N.IsGluedField w₁ v₀ →
      ∀ z ∉ {z | e.exhaustion z ≤ 1}, direction e.isFrame (w₁ a) z 2 = 0 := fun hv₀ z hz => by
    have hz' : 1 < e.exhaustion z := not_le.1 hz
    rw [hv₀.direction_end a z hz']
    exact e.direction_two z (by linarith)
  have hup : ∀ {w₁ : ∀ a, (P a).Field} {v₀ v₂ : M.Field}, N.IsGluedField w₁ v₀ →
      (∀ x, (v₂ x : E3) = ∑ i, direction N.isFrame v₀ x i • (N.frame i x : E3)) →
      ∀ {u : (P a).Field},
      (∀ x, differential (𝓡 3) (𝓡 3) (C.incl a) x (u x) = (v₂ (C.incl a x) : E3)) →
      ∀ z, ∃ c : ℝ, 0 < c ∧
        mfderiv (𝓡 3) (𝓡 3) e.push z (w₁ a z) = c • T u (e.push z) := by
    intro w₁ v₀ v₂ hv₀ hv₂ u hu z
    obtain ⟨c, hc, hcz⟩ := exists_mfderiv_pushed_eq hv₀ hv₂ a z
    refine ⟨c, hc, (hp.bijective_differential (e.push z)).1 ?_⟩
    rw [hTlow u _ ((e.exhaustion_push_nonpos z).trans (by norm_num))]
    refine Eq.trans ?_ (map_smul (differential (𝓡 3) (𝓡 3) (C.incl a) (e.push z)) c _).symm
    rw [hu]
    refine Eq.trans (DFunLike.congr_fun (mfderiv_comp z
      ((C.isLocalDiffeomorph_incl a).mdifferentiable (by simp) _)
      (e.isLocalDiffeomorph_push.mdifferentiable (by simp) z)) (w₁ a z)).symm hcz
  have hK : ∀ {u : (P a).Field},
      (∀ x, 0 < e.exhaustion x → e.exhaustion x < 1 → ∃ c : ℝ, 0 < c ∧ u x = c • ξ x) →
      ∀ y ∉ {y | e.exhaustion y ≤ 0}, direction e.isFrame (T u) y 2 = 0 := fun hu y hy => by
    rw [hdir hu y (not_le.1 hy)]
    exact e.direction_two y (not_le.1 hy)
  have hoff : ∀ y ∉ e.push '' {z | e.exhaustion z ≤ 1}, T uh y = T uh' y := fun y hy => by
    rcases lt_or_ge 0 (e.exhaustion y) with hy0 | hy0
    · exact (huu y hy0).symm
    · rw [hTlow uh y (by linarith), hTlow uh' y (by linarith)]
      refine (hp.bijective_differential y).1 ((huhv y).trans (Eq.trans ?_ (huh'v y).symm))
      refine congrArg (fun t => (t : E3)) (hveq _ fun z hz => not_le.1 fun hz1 => hy ⟨z, hz1, ?_⟩)
      exact (C.isOpenEmbedding_incl a).injective ((hpush z).symm.trans hz)
  have hrel := Cylinder.degree_sub_eq_of_isOpenEmbedding (P a).orientation (P a).orientation
    e.isFrame e.orientation_eq e.isFrame e.orientation_eq e.isLocalDiffeomorph_push.contMDiff
    e.isOpenEmbedding_push (fun z => e.preservesAt_push z) (e.contMDiff_circleMap j) hα.2.1
    (hTs huh) (hT0 huh0 huhξ) (hTs huh') (hT0 huh'0 huh'ξ) (e.isCompact_le 0) (hK huhξ) (hK huh'ξ)
    (hv.isEndField a).contMDiff (hv.isEndField a).ne_zero (hv'.isEndField a).contMDiff
    (hv'.isEndField a).ne_zero (e.isCompact_le 1) (hbig hv) (hbig hv')
    (hup hv hv₁e huhv) (hup hv' hv₁'e huh'v) (e.isCompact_le 1) hoff
  have key := (hxdeg _ (e.contMDiff_circleMap j) _ hα).symm.trans hrel
  rw [hdeg (hv.isEndField a), hdeg (hv'.isEndField a)] at key
  simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast
  rw [← Basis.coord_apply, ← Basis.coord_apply, ← Basis.coord_apply,
    hm.coord_fieldClass e (hv.isEndField a), hm.coord_fieldClass e (hv'.isEndField a)]
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe] at key
  linarith

end Exterior

end SeibergWitten.TorsionSide.TorusCut.Neck

end
