/-
Fillings along slopes carry centres, with the class of the core, to centres.
-/
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.CollarImage
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.CoreMeridian
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SlopeFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CapCentre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Centre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame

/-!
# Centres under fillings

A frame of the filled manifold is adapted to its ends and to the boundary of the solid torus, and
pulls back to a frame of the piece adapted to all of its ends.  The two centres read off them
differ by the term of the filled end, the number of turns of the angle along the meridian times
the core, and that number is odd.  So the image of a centre, with the class of the core, is a
centre.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.exists_isCentre_add_core`: one pair of centres.
* `SeibergWitten.TorsionSide.TorusFilling.isCentre_inclH_add_core`: every centre.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Manifold Module SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The linear map of the torus coordinates under a change of slope, with the meridian an
angle. -/
private theorem exists_slopeCoordinates {p q r s : ℤ} (h : s * p - q * r = 1) {σ : ℝ}
    (hσ : σ ≠ 0) :
    ∃ B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), ∀ y, B y =
      ![s * (σ * y 0) + q * (y 1 / (2 * Real.pi)), r * (σ * y 0) + p * (y 1 / (2 * Real.pi)),
        y 2] := by
  have hd : (s : ℝ) * σ * ((p : ℝ) / (2 * Real.pi)) - r * σ * ((q : ℝ) / (2 * Real.pi)) ≠ 0 := by
    have h' : (s : ℝ) * p - q * r = 1 := by exact_mod_cast h
    rw [show (s : ℝ) * σ * (p / (2 * Real.pi)) - r * σ * (q / (2 * Real.pi)) =
      σ / (2 * Real.pi) * (s * p - q * r) by ring, h', mul_one]
    exact div_ne_zero hσ (by positivity)
  obtain ⟨T, hT0, hT1, hT2, -, -⟩ := exists_planeEquiv ![(s : ℝ) * σ, r * σ, 0]
    ![(q : ℝ) / (2 * Real.pi), p / (2 * Real.pi), 0] (by simp) (by simp) (by simpa using hd)
  refine ⟨T, fun y => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' y]
  funext c
  fin_cases c <;> simp [Fin.sum_univ_three, hT0, hT1, hT2] <;> ring

/-- An integral horizontal vector is a period of the torus. -/
private theorem vec_mem_torusPeriods (a b : ℤ) : ![(a : ℝ), b, 0] ∈ torusPeriods :=
  mem_torusPeriods.2 ⟨![a, b], by funext c; fin_cases c <;> simp⟩

namespace TorusFilling

variable {E M : TorusManifold} (f : TorusFilling E M)

/-- The two circles of the filled torus go to `p` and `-q` times the core. -/
theorem inclH_slot_torusLoop {p q r s : ℤ} {h : s * p - q * r = 1}
    (hstd : ∀ x : Torus × ℝ, f.incl (E.torusEnd f.slot (slopeDiffeomorph p q r s h x.1, x.2)) =
      f.solidTorus (coreCoordinates x)) :
    f.inclH (E.classMap (integralH1.map (E.torus f.slot) (torusLoop 0))) = p • f.core ∧
      f.inclH (E.classMap (integralH1.map (E.torus f.slot) (torusLoop 1))) = (-q) • f.core := by
  have key : ∀ (γ : C(Circle, Torus)) (a b : ℤ),
      (∀ z : Circle, slopeDiffeomorph p q r s h (z ^ a, z ^ b) = γ z) →
      f.inclH (E.classMap (integralH1.map (E.torus f.slot)
        (integralH1.map γ integralH1.circleGenerator))) = a • f.core := by
    intro γ a b hγ
    let L : C(Circle, Circle × ℂ) :=
      ⟨fun z => coreCoordinates ((z ^ a, z ^ b), 0), by fun_prop⟩
    have hfac : (f.incl.comp (E.torus f.slot)).comp γ = f.solidTorus.comp L :=
      ContinuousMap.ext fun z => by
        show f.incl (E.torusEnd f.slot (γ z, 0)) = _
        rw [← hγ z]
        exact hstd ((z ^ a, z ^ b), 0)
    rw [inclH, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply, hfac,
      integralH1.map_eq_of_homotopic
        ((ContinuousMap.Homotopic.refl f.solidTorus).comp (homotopic_zeroSection L)),
      show f.solidTorus.comp ((zeroSection Circle ℂ).comp (ContinuousMap.fst.comp L)) =
        (f.solidTorus.comp (zeroSection Circle ℂ)).comp (Circle.zpowMap a) from rfl,
      integralH1.map_comp_apply, integralH1.map_zpowMap_circleGenerator, map_zsmul, map_zsmul]
    rfl
  have hval : ∀ (a b : ℤ) (z : Circle), slopeDiffeomorph p q r s h (z ^ a, z ^ b) =
      (z ^ (q * b + s * a), z ^ (p * b + r * a)) := fun a b z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, slopeDiffeomorph_exp,
      ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul]
    push_cast
    ring_nf
  constructor
  · refine key ⟨fun z => (z, 1), by fun_prop⟩ p (-r) fun z => ?_
    rw [hval, show q * -r + s * p = 1 by linarith, show p * -r + r * p = 0 by ring, zpow_one,
      zpow_zero]
    rfl
  · refine key ⟨fun z => (1, z), by fun_prop⟩ (-q) s fun z => ?_
    rw [hval, show q * s + s * -q = 0 by ring, show p * s + r * -q = 1 by linarith, zpow_one,
      zpow_zero]
    rfl

/-- **A pair of centres.**  Some centre of the piece goes, with the class of the core, to a
centre. -/
theorem exists_isCentre_add_core (hf : f.IsSlopeStandard) [ConnectedSpace E.carrier] :
    ∃ m : E.H, E.IsCentre m ∧ M.IsCentre (f.inclH m + f.core) := by
  classical
  obtain ⟨p, q, r, s, h, hstd⟩ := hf
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) E.carrier
  have : PathConnectedSpace E.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := f.pathConnectedSpace
  obtain ⟨e₀, he₀, ho₀⟩ := M.exists_positiveFrame
  -- the coordinates of the ends and of the core
  choose σ T hσ hT hTpos using fun j : Fin M.numEnds =>
    exists_flip_positive he₀ (fun ℓ => M.isTorusCollar_endCollar j ℓ)
  obtain ⟨B₁, hB₁⟩ := exists_slopeCoordinates h (one_ne_zero (α := ℝ))
  have hB₁2 : ∀ y, B₁ y 2 = y 2 := fun y => by simp [hB₁]
  have hc₁ : ∀ ℓ, IsTorusCollar (𝓡 3) (f.incl ∘ E.endMap f.slot B₁)
      (torusPeriods.map (B₁.symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) ℓ := fun ℓ =>
    (E.isTorusCollar_endMap f.slot _ hB₁2 ℓ).comp_injective f.isLocalDiffeomorph_incl
      f.isOpenEmbedding_incl.injective
  obtain ⟨τ, U, hτ, hU, hUpos⟩ := exists_flip_positive he₀ hc₁
  have hτ0 : (τ : ℝ) ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  set Bc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := U.trans B₁ with hBc
  have hBc' : ∀ y, Bc y = ![s * (τ * y 0) + q * (y 1 / (2 * Real.pi)),
      r * (τ * y 0) + p * (y 1 / (2 * Real.pi)), y 2] := fun y => by
    rw [hBc, ContinuousLinearEquiv.trans_apply, hB₁, hU]
    simp
  have hcore : ∀ y, f.incl (E.endMap f.slot Bc y) = coreCollar f.solidTorus τ y := fun y => by
    have hrw : ∀ (a b : ℝ), slopeDiffeomorph p q r s h
        (Circle.exp (2 * Real.pi * a), Circle.exp (2 * Real.pi * b)) =
        (Circle.exp (2 * Real.pi * (s * a + q * b)), Circle.exp (2 * Real.pi * (r * a + p * b))) :=
      fun a b => by
        rw [slopeDiffeomorph_exp]
        congr 2 <;> ring
    rw [TorusManifold.endMap, TorusManifold.endCollar, hBc', coreCollar]
    refine Eq.trans ?_ (hstd (torusCover ![τ * y 0, y 1 / (2 * Real.pi), y 2]))
    simp [torusCover, hrw]
  set BM : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := T with hBM
  have hBM2 : ∀ j y, BM j y 2 = y 2 := fun j y => by simp [hT]
  set BE : Fin E.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    fun i => if hi : i = f.slot then Bc else BM (f.endEquiv ⟨i, hi⟩) with hBE
  have hBEs : BE f.slot = Bc := dif_pos rfl
  have hBEo : ∀ i : {i // i ≠ f.slot}, BE i.1 = BM (f.endEquiv i) := fun i => dif_neg i.2
  have hBE2 : ∀ i y, BE i y 2 = y 2 := fun i y => by
    by_cases hi : i = f.slot
    · subst hi
      simp [hBEs, hBc']
    · rw [hBEo ⟨i, hi⟩, hBM2]
  -- one frame adapted to the middles
  let Ψ : Option (Fin M.numEnds) → (Fin 3 → ℝ) → M.carrier :=
    fun o => o.elim (f.incl ∘ E.endMap f.slot Bc) fun j => M.endMap j (BM j)
  let LL : Option (Fin M.numEnds) → AddSubgroup (Fin 3 → ℝ) :=
    fun o => o.elim (torusPeriods.map (Bc.symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)))
      fun j => torusPeriods.map ((BM j).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))
  have hBc2 : ∀ y, Bc y 2 = y 2 := fun y => by simp [hBc']
  have hΨ : ∀ o ℓ, IsTorusCollar (𝓡 3) (Ψ o) (LL o) ℓ := fun o ℓ => by
    cases o with
    | none =>
      exact (E.isTorusCollar_endMap f.slot _ hBc2 ℓ).comp_injective f.isLocalDiffeomorph_incl
        f.isOpenEmbedding_incl.injective
    | some j => exact M.isTorusCollar_endMap j _ (hBM2 j) ℓ
  have hrange : ∀ j, range (M.endMap j (BM j)) ⊆ range (M.torusEnd j) := fun j =>
    (range_comp_subset_range _ (M.endCollar j)).trans (M.range_endCollar j).subset
  have hdis : ∀ j, Disjoint (range (f.incl ∘ E.endMap f.slot Bc))
      (range (M.endMap j (BM j))) := fun j => by
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ hy
    obtain ⟨x, hx⟩ := hrange j hy
    obtain ⟨i, rfl⟩ := f.endEquiv.surjective j
    rw [← f.incl_torusEnd i x] at hx
    exact Set.disjoint_left.1 (E.disjoint_torusEnd i.2) (mem_range_self x)
      ⟨_, (f.isOpenEmbedding_incl.injective hx).symm⟩
  obtain ⟨e₁, he₁, hpos₁, -, had⟩ := exists_isAdaptedFrame (Φ := Ψ) (L := LL)
    (fun _ => one_pos) (fun o => hΨ o 1) (fun o o' hoo => by
      refine Disjoint.mono (image_subset_range _ _) (image_subset_range _ _) ?_
      match o, o' with
      | none, none => exact absurd rfl hoo
      | none, some j => exact hdis j
      | some j, none => exact (hdis j).symm
      | some j, some j' =>
        exact (M.disjoint_torusEnd fun hj => hoo (congrArg some hj)).mono (hrange j) (hrange j'))
    he₀ (fun o y _ => by
      cases o with
      | none => exact hUpos y
      | some j => exact hTpos j y)
  choose φ hφ using had
  have ho₁ : ∀ x, ((he₁.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x := fun x =>
    (orientation_eq_of_det_frameMatrix_pos _ he₀ he₁ (hpos₁ x)).trans (ho₀ x)
  -- the frame of the filled manifold
  have hclM : ∀ j, IsClosed (M.endMap j (BM j) '' {y | 0 ≤ y 2}) := fun j =>
    M.isClosed_image_endMap j (hBM2 j)
  obtain ⟨eM, heM, hposM, -, hframeM⟩ := exists_isAdaptedFrame_extend
    (Ψ := fun j => M.endMap j (BM j)) (fun j ℓ => M.isTorusCollar_endMap j _ (hBM2 j) ℓ)
    (fun j j' hj => (M.disjoint_torusEnd hj).mono (hrange j) (hrange j')) hclM he₁
    (φ := fun j => φ (some j)) fun j => hφ (some j)
  have hoM : ∀ x, ((heM.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x := fun x =>
    (orientation_eq_of_det_frameMatrix_pos _ he₁ heM (hposM x)).trans (ho₁ x)
  -- the frame of the piece
  obtain ⟨e₂, he₂, hmap⟩ := exists_scaledPullbackFrame f.isLocalDiffeomorph_incl he₁
    (a := fun _ _ => (1 : ℝ)) (fun _ => contMDiff_const) (fun _ _ => one_ne_zero)
  simp only [one_smul] at hmap
  have ho₂ : ∀ x, ((he₂.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E.orientation.toFun x := fun x =>
    orientation_of_scaledPullback f.preserves_incl he₁ ho₁ he₂ (a := fun _ => (1 : ℝ)) (by simp)
      fun i => by rw [one_smul]; exact hmap x i
  let φE : Fin E.numEnds → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i => if hi : i = f.slot then φ none else φ (some (f.endEquiv ⟨i, hi⟩))
  have hφEs : φE f.slot = φ none := dif_pos rfl
  have hφEo : ∀ i : {i // i ≠ f.slot}, φE i.1 = φ (some (f.endEquiv i)) := fun i => dif_neg i.2
  have hadE : ∀ i, IsAdaptedFrame (𝓡 3) (E.endMap i (BE i))
      (torusPeriods.map ((BE i).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) (1 / 2) e₂ (φE i) := by
    intro i
    refine IsAdaptedFrame.of_comp ?_ (E.isTorusCollar_endMap i _ (hBE2 i) _)
      f.isLocalDiffeomorph_incl hmap
    by_cases hi : i = f.slot
    · subst hi
      rw [hBEs, hφEs]
      exact hφ none
    · rw [hBEo ⟨i, hi⟩, hφEo ⟨i, hi⟩, show f.incl ∘ E.endMap i (BM (f.endEquiv ⟨i, hi⟩)) =
        M.endMap (f.endEquiv ⟨i, hi⟩) (BM (f.endEquiv ⟨i, hi⟩)) from
          funext fun y => f.incl_torusEnd ⟨i, hi⟩ _]
      exact hφ (some _)
  have hclE : ∀ i, IsClosed (E.endMap i (BE i) '' {y | 0 ≤ y 2}) := fun i =>
    E.isClosed_image_endMap i (hBE2 i)
  have hrangeE : ∀ i, range (E.endMap i (BE i)) ⊆ range (E.torusEnd i) := fun i =>
    (range_comp_subset_range _ (E.endCollar i)).trans (E.range_endCollar i).subset
  obtain ⟨eE, heE, hposE, -, hframeE⟩ := exists_isAdaptedFrame_extend
    (Ψ := fun i => E.endMap i (BE i)) (fun i ℓ => E.isTorusCollar_endMap i _ (hBE2 i) ℓ)
    (fun i i' hi => (E.disjoint_torusEnd hi).mono (hrangeE i) (hrangeE i')) hclE he₂ hadE
  have hoE : ∀ x, ((heE.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E.orientation.toFun x := fun x =>
    (orientation_eq_of_det_frameMatrix_pos _ he₂ heE (hposE x)).trans (ho₂ x)
  -- the windings
  have hper : ∀ (o : Option (Fin M.numEnds)) (B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)),
      LL o = torusPeriods.map (B.symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)) → ∀ a : Fin 2,
      ∃ N : ℤ, φ o (B.symm (Pi.single a.castSucc 1)) = N * (2 * Real.pi) := fun o B hB a => by
    refine (hφ o).angle_period _ (hB ▸ ⟨_, mem_torusPeriods.2 ⟨Pi.single a 1, ?_⟩, rfl⟩)
    funext c
    fin_cases a <;> fin_cases c <;> simp
  choose NM hNM using fun j => hper (some j) (BM j) rfl
  choose Nc hNc using hper none Bc rfl
  let NE : Fin E.numEnds → Fin 2 → ℤ :=
    fun i => if hi : i = f.slot then Nc else NM (f.endEquiv ⟨i, hi⟩)
  have hNEs : NE f.slot = Nc := dif_pos rfl
  have hNEo : ∀ i : {i // i ≠ f.slot}, NE i.1 = NM (f.endEquiv i) := fun i => dif_neg i.2
  have hNEval : ∀ i (a : Fin 2),
      φE i ((BE i).symm (Pi.single a.castSucc 1)) = NE i a * (2 * Real.pi) := fun i a => by
    by_cases hi : i = f.slot
    · subst hi
      rw [hBEs, hφEs, hNEs]
      exact hNc a
    · rw [hBEo ⟨i, hi⟩, hφEo ⟨i, hi⟩, hNEo ⟨i, hi⟩]
      exact hNM _ a
  have hcE : E.IsCentre (E.capClass NE) :=
    E.isCentre_capClass heE hoE hBE2 (fun i => (hadE i).angle_across)
      (fun i => hNEval i 0) (fun i => hNEval i 1) hframeE
  have hcM : M.IsCentre (M.capClass NM) :=
    M.isCentre_capClass heM hoM hBM2 (fun j => (hφ (some j)).angle_across)
      (fun j => hNM j 0) (fun j => hNM j 1) hframeM
  -- the meridian
  have hodd : Odd (q * Nc 0 + p * Nc 1) := by
    refine odd_angle_coreMeridian f.isLocalDiffeomorph_solidTorus he₁ hτ0
      (show (0 : ℝ) < 1 / 2 by norm_num) (L := LL none) (φ := φ none) ?_ ?_
    · have hfun : f.incl ∘ E.endMap f.slot Bc = coreCollar f.solidTorus τ := funext hcore
      exact hfun ▸ hφ none
    · have hB : Bc (Pi.single 1 (2 * Real.pi)) =
          (q : ℝ) • Pi.single 0 1 + (p : ℝ) • Pi.single 1 1 := by
        rw [hBc']
        funext c
        fin_cases c <;> simp [Real.pi_ne_zero]
      rw [← Bc.symm_apply_apply (Pi.single 1 (2 * Real.pi)), hB, map_add, map_add, map_smul,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h0 : φ none (Bc.symm (Pi.single 0 1)) = Nc 0 * (2 * Real.pi) := hNc 0
      have h1 : φ none (Bc.symm (Pi.single 1 1)) = Nc 1 * (2 * Real.pi) := hNc 1
      rw [h0, h1]
      push_cast
      ring
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨hl₀, hl₁⟩ := f.inclH_slot_torusLoop hstd
  refine ⟨E.capClass NE, hcE, ?_⟩
  have hkey : f.inclH (E.capClass NE) + f.core =
      M.capClass NM + 2 • ((t + 1 - q * Nc 0) • f.core) := by
    simp only [TorusManifold.capClass, map_sum, map_add, map_zsmul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f.slot),
      Finset.sum_subtype (Finset.univ.erase f.slot) (p := fun i => i ≠ f.slot) (by simp),
      ← f.endEquiv.sum_comp]
    have hterm : ∀ i : {i // i ≠ f.slot}, ∀ a : Fin 2,
        f.inclH (E.classMap (integralH1.map (E.torus i.1) (torusLoop a))) =
          M.classMap (integralH1.map (M.torus (f.endEquiv i)) (torusLoop a)) := fun i a => by
      rw [inclH, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply, f.inclH_torus]
    simp only [hterm, hNEo, hNEs, hl₀, hl₁, smul_smul]
    rw [two_nsmul, ← add_smul (t + 1 - q * Nc 0)]
    rw [show (t + 1 - q * Nc 0) + (t + 1 - q * Nc 0) = Nc 0 * -q + Nc 1 * p + 1 by linarith]
    simp only [add_smul, one_smul]
    abel
  rw [hkey]
  intro n b d u hu j
  exact hcM.add_two_nsmul _ b d u hu j

/-- **Fillings along slopes carry centres to centres**, with the class of the core, when the
centres of the piece differ by even classes. -/
theorem isCentre_inclH_add_core (hf : f.IsSlopeStandard) [ConnectedSpace E.carrier] {m : E.H}
    (hm : E.IsCentre m)
    (heven : ∀ m' : E.H, E.IsCentre m' → ∃ s : E.H, m = m' + 2 • s) :
    M.IsCentre (f.inclH m + f.core) := by
  obtain ⟨m', hm', hM⟩ := f.exists_isCentre_add_core hf
  obtain ⟨s, rfl⟩ := heven m' hm'
  rw [map_add, map_nsmul, add_right_comm]
  intro n b d u hu j
  exact hM.add_two_nsmul _ b d u hu j

/-- Where the piece has a datum, fillings along slopes carry centres to centres. -/
theorem isCentre_inclH_add_core_of_data (hf : f.IsSlopeStandard) [ConnectedSpace E.carrier]
    {n : ℕ} {b : Basis (Fin n) ℤ E.H} (d : E.Data b) {m : E.H} (hm : E.IsCentre m) :
    M.IsCentre (f.inclH m + f.core) :=
  f.isCentre_inclH_add_core hf hm fun _ hm' => hm'.exists_eq_add_two_nsmul d hm

end TorusFilling

end SeibergWitten.TorsionSide

end
