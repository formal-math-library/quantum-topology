import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.TorusBundle.Classification
import Canon.Lemmas.TorusBundle.TorusProj
import Canon.Lemmas.Topology.LocalDegreeBoundedPerturbation

/-!
# The torus bundle of a quarter turn has no orientation-reversing diffeomorphism

Let `B` be the quarter turn of the lattice `ℤ²`.  A diffeomorphism of the mapping torus of the
automorphism of `B` lifts to a map of `ℝ² × ℝ` that differs from a linear map `(x, t) ↦ (P x, k t)`
by a bounded map, where `k` is `1` or `-1` and `P B = B ^ k P`.  This forces `0 < k * det P`, so
the lift has local degree one and the diffeomorphism preserves orientation.
-/

open Matrix Module Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace TorusBundle

/-- An injective integral matrix that carries the quarter turn to its power `k`, `k` being `1`
or `-1`, has determinant of the sign of `k`. -/
theorem mul_det_pos_of_quarterTurn {B : SL(2, ℤ)}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0]) {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hinj : Function.Injective (P *ᵥ ·)) {k : ℤ} (hk : k = 1 ∨ k = -1)
    (h : P * (B : Matrix (Fin 2) (Fin 2) ℤ) = ((B ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * P) :
    0 < k * P.det := by
  have hne : P 0 0 ≠ 0 ∨ P 1 0 ≠ 0 := by
    by_contra! hcon
    have h0 := congrFun (hinj (a₁ := Pi.single 0 1) (a₂ := 0) (funext fun i => by
      fin_cases i <;> simp [hcon.1, hcon.2])) 0
    simp at h0
  have hpos : 0 < P 0 0 * P 0 0 + P 1 0 * P 1 0 := by
    rcases hne with h' | h' <;>
      nlinarith [mul_self_pos.2 h', mul_self_nonneg (P 0 0), mul_self_nonneg (P 1 0)]
  rw [det_fin_two]
  rcases hk with rfl | rfl
  · rw [zpow_one, hB] at h
    have h00 := congrFun (congrFun h 0) 0
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
    rw [one_mul, show P 0 1 = -P 1 0 by linarith, show P 1 1 = P 0 0 by linarith]
    linarith
  · rw [_root_.zpow_neg, zpow_one] at h
    change P * (B : Matrix (Fin 2) (Fin 2) ℤ) = adjugate (B : Matrix (Fin 2) (Fin 2) ℤ) * P at h
    rw [hB, adjugate_fin_two] at h
    have h00 := congrFun (congrFun h 0) 0
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
    rw [show P 0 1 = P 1 0 by linarith, show P 1 1 = -P 0 0 by linarith]
    linarith

/-- The fourth power of the quarter turn is the identity, and the sum of its first four powers is
zero. -/
theorem quarterTurn_pow_four {B : SL(2, ℤ)}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0]) : B ^ (4 : ℤ) = 1 := by
  have h : ((B * B * (B * B) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    change ((B : Matrix (Fin 2) (Fin 2) ℤ) * B) * ((B : Matrix (Fin 2) (Fin 2) ℤ) * B) = 1
    rw [hB]
    decide
  rw [show (4 : ℤ) = 1 + 1 + (1 + 1) by norm_num]
  simp only [_root_.zpow_add, zpow_one]
  exact Subtype.ext h

/-- The translation part of the fourth power of an element of odd degree `1` or `-1`. -/
theorem Deck.vec_pow_four {B : SL(2, ℤ)}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0]) (g : Deck B)
    (hk : g.deg = 1 ∨ g.deg = -1) : ((g * g) * (g * g)).vec = 0 := by
  rw [Deck.vec_mul (g * g) (g * g), Deck.deg_mul, Deck.vec_mul g g]
  have h2 : ((B ^ (g.deg + g.deg) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    rcases hk with e | e <;> rw [e]
    · rw [_root_.zpow_add, zpow_one]
      change (B : Matrix (Fin 2) (Fin 2) ℤ) * B = -1
      rw [hB]
      decide
    · rw [_root_.zpow_add, _root_.zpow_neg_one]
      change adjugate (B : Matrix (Fin 2) (Fin 2) ℤ) * adjugate (B : Matrix (Fin 2) (Fin 2) ℤ) = -1
      rw [hB, adjugate_fin_two]
      decide
  rw [h2, neg_mulVec, one_mulVec, add_neg_cancel]

/-- The scaling `(x, t) ↦ ((2π x₀, 2π x₁), t)` from the coordinates of the lattice to those of
the angles. -/
def angleScaling : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
  ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity)))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The covering of the torus times the line by the angles. -/
def angleCover : (ℝ × ℝ) × ℝ → (Circle × Circle) × ℝ :=
  Prod.map (Prod.map Circle.exp Circle.exp) id

/-- In the coordinates of the lattice the covering by the angles is the projection of the
torus. -/
theorem angleCover_angleScaling (e : (Fin 2 → ℝ) × ℝ) :
    angleCover (angleScaling e) = Prod.map torusProj id e := rfl

/-- The product orientation of the angles and the line. -/
abbrev angleOrientation :
    Manifold.Orientation ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ) :=
  (Manifold3.realLine.prod Manifold3.realLine).prod Manifold3.realLine

/-- The covering by the angles preserves the product orientations. -/
theorem preserves_angleCover :
    angleOrientation.Preserves (Surface.torusOrientation.prod Manifold3.realLine) angleCover :=
  fun a => Manifold.Orientation.PreservesAt.prodMap (Surface.preserves_torusCover a.1)
    (Manifold3.realLine.preservesAt_id a.2) (Manifold.mdifferentiableAt_torusCover a.1)
    mdifferentiableAt_id

/-- The covering by the angles is a local diffeomorphism. -/
theorem isLocalDiffeomorph_angleCover :
    IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ angleCover :=
  (Manifold.isLocalDiffeomorph_circleExp.prodMap Manifold.isLocalDiffeomorph_circleExp).prodMap
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A map of the angles and the line has the same derivative on the product manifold as on the
vector space. -/
theorem hasMFDerivAt_angles_iff {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} {y : (ℝ × ℝ) × ℝ}
    {D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ} :
    HasMFDerivAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      G y D ↔ HasFDerivAt G D y := by
  constructor
  · intro h
    have h2 := h.2
    simp [writtenInExtChartAt, extChartAt, Function.comp_def, chartAt_self_eq] at h2
    exact hasFDerivWithinAt_univ.1 h2
  · intro hG
    refine ⟨hG.continuousAt, ?_⟩
    simp [writtenInExtChartAt, extChartAt, Function.comp_def, chartAt_self_eq]
    exact hasFDerivWithinAt_univ.2 hG

/-- A lift between projections that carry the product orientation to opposite orientations has a
derivative of negative determinant. -/
theorem exists_hasFDerivAt_det_neg {q₁ q₂ : (Circle × Circle) × ℝ → M}
    (hq₁ : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ q₁)
    (hq₂ : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ q₂)
    (ho₁ : (Surface.torusOrientation.prod Manifold3.realLine).Preserves o q₁)
    (ho₂ : (Surface.torusOrientation.prod Manifold3.realLine).Preserves (-o) q₂)
    {G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hG : Continuous G)
    (hGq : ∀ y, q₂ (angleCover (G y)) = q₁ (angleCover y)) (y : (ℝ × ℝ) × ℝ) :
    ∃ D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ, HasFDerivAt G D y ∧
      LinearMap.det (D : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) < 0 := by
  set J := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)
  have hp₂ : IsLocalDiffeomorphAt J I ∞ (q₂ ∘ angleCover) (G y) :=
    IsLocalDiffeomorphAt.comp (K := I) (P := M) (isLocalDiffeomorph_angleCover (G y))
      (hq₂ (angleCover (G y)))
  have hd₁ : ∀ z, MDifferentiableAt J I (q₁ ∘ angleCover) z := fun z =>
    ((hq₁.contMDiff _).mdifferentiableAt (by simp)).comp z
      ((isLocalDiffeomorph_angleCover.contMDiff z).mdifferentiableAt (by simp))
  -- `G` is differentiable: near `y` it is the local inverse of `q₂ ∘ angleCover` after
  -- `q₁ ∘ angleCover`
  have hGd : MDifferentiableAt J J G y := by
    let Φ := hp₂.localInverse
    have hev : G =ᶠ[𝓝 y] fun z => Φ (q₁ (angleCover z)) := by
      filter_upwards [hG.continuousAt.eventually hp₂.localInverse_eventuallyEq_left] with z hz
      simpa [Φ, ← hGq] using hz.symm
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine MDifferentiableAt.comp (g := Φ) y ?_ (hd₁ y)
    change MDifferentiableAt I J Φ ((q₁ ∘ angleCover) y)
    rw [show (q₁ ∘ angleCover) y = (q₂ ∘ angleCover) (G y) from (hGq y).symm]
    exact hp₂.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  have hD : DifferentiableAt ℝ G y :=
    HasFDerivAt.differentiableAt (f' := mfderiv J J G y)
      (hasMFDerivAt_angles_iff.1 hGd.hasMFDerivAt)
  have hmf : mfderiv J J G y = fderiv ℝ G y :=
    (hasMFDerivAt_angles_iff.2 hD.hasFDerivAt).mfderiv
  refine ⟨fderiv ℝ G y, hD.hasFDerivAt, ?_⟩
  -- the orientations: `G` carries the product orientation to its opposite
  have h1 : (-angleOrientation).PreservesAt (-o) (q₁ ∘ angleCover) y :=
    Manifold.Orientation.preservesAt_neg_neg_iff.2
      (Manifold.Orientation.PreservesAt.comp (ho₁ _) (preserves_angleCover y)
        ((hq₁.contMDiff _).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_angleCover.contMDiff y).mdifferentiableAt (by simp)))
  rw [show q₁ ∘ angleCover = (q₂ ∘ angleCover) ∘ G from funext fun z => (hGq z).symm] at h1
  have h2 : angleOrientation.PreservesAt (-o) (q₂ ∘ angleCover) (G y) :=
    Manifold.Orientation.PreservesAt.comp (ho₂ _) (preserves_angleCover (G y))
      ((hq₂.contMDiff _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_angleCover.contMDiff _).mdifferentiableAt (by simp))
  have hGo : (-angleOrientation).PreservesAt angleOrientation G y :=
    Manifold.Orientation.PreservesAt.of_comp_left h2 h1
      (hp₂.mdifferentiableAt (by simp)) hGd
  obtain ⟨A, hA, -⟩ := id hGo
  have hne : LinearMap.det (fderiv ℝ G y : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) ≠ 0 := by
    let A' : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ := A
    have e : (fderiv ℝ G y : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) =
        (A' : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) :=
      LinearMap.ext fun v => ((hA v).trans (DFunLike.congr_fun hmf v)).symm
    rw [e]
    exact A'.isUnit_det'.ne_zero
  rcases hne.lt_or_gt with h | h
  · exact h
  · have hpp : angleOrientation.PreservesAt angleOrientation G y :=
      Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl hmf h
    refine absurd ?_ (Manifold.Orientation.preservesAt_neg_neg_iff.2 hpp).not_neg
    rwa [Manifold.Orientation.neg_neg]

/-- The linear map `(x, t) ↦ (P x, k t)`. -/
def deckLinearPart (P : Matrix (Fin 2) (Fin 2) ℤ) (k : ℤ) :
    ((Fin 2 → ℝ) × ℝ) →L[ℝ] (Fin 2 → ℝ) × ℝ :=
  (LinearMap.toContinuousLinearMap (toLin' (P.map (Int.cast : ℤ → ℝ)))).prodMap
    ((k : ℝ) • ContinuousLinearMap.id ℝ ℝ)

/-- The value of the linear part. -/
theorem deckLinearPart_apply (P : Matrix (Fin 2) (Fin 2) ℤ) (k : ℤ) (e : (Fin 2 → ℝ) × ℝ) :
    deckLinearPart P k e = (P.map (Int.cast : ℤ → ℝ) *ᵥ e.1, (k : ℝ) * e.2) := by
  refine Prod.ext ?_ ?_ <;> simp [deckLinearPart, toLin'_apply]

/-- The determinant of the linear part is `det P * k`. -/
theorem det_deckLinearPart (P : Matrix (Fin 2) (Fin 2) ℤ) (k : ℤ) :
    LinearMap.det (deckLinearPart P k : ((Fin 2 → ℝ) × ℝ) →ₗ[ℝ] (Fin 2 → ℝ) × ℝ) =
      ((P.det * k : ℤ) : ℝ) := by
  change LinearMap.det ((toLin' (P.map (Int.cast : ℤ → ℝ))).prodMap
    ((k : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) = _
  rw [LinearMap.det_prodMap, LinearMap.det_toLin', LinearMap.det_smul, LinearMap.det_id]
  simp [det_fin_two, finrank_self]

/-- For the quarter turn, a homeomorphism that is equivariant along an automorphism of the deck
group is at bounded distance from a linear map of positive determinant. -/
theorem exists_bounded_sub_deckLinearPart {B : SL(2, ℤ)}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0])
    (H : (Fin 2 → ℝ) × ℝ ≃ₜ (Fin 2 → ℝ) × ℝ) (φ : Deck B ≃* Deck B)
    (hH : ∀ g e, H (g • e) = φ g • H e) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℤ) (k : ℤ) (C : ℝ), 0 < k * P.det ∧
      ∀ e, ‖H e - deckLinearPart P k e‖ ≤ C := by
  have htr : Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2 := by
    rw [hB]; simp [trace_fin_two]
  obtain ⟨P, hP⟩ := Deck.exists_matrix_of_hom htr φ.toMonoidHom
  have hP' : ∀ v, φ ⟨v, 0⟩ = ⟨P *ᵥ v, 0⟩ := hP
  set u := φ ⟨0, 1⟩ with hu
  have hinj : Function.Injective (P *ᵥ ·) := fun v w (hvw : P *ᵥ v = P *ᵥ w) => by
    have := φ.injective ((hP' v).trans (by rw [hvw, ← hP' w]) : φ ⟨v, 0⟩ = φ ⟨w, 0⟩)
    exact congrArg Deck.vec this
  have hk := Deck.deg_map_generator φ hP'
  refine ⟨P, u.deg, ?_⟩
  have hpos := mul_det_pos_of_quarterTurn hB hinj hk (Deck.matrix_mul_eq_of_hom φ.toMonoidHom hP)
  -- the image of a multiple of four of the generator
  have hgen : ∀ n : ℤ, ((⟨0, 1⟩ : Deck B) ^ n).deg = n := fun n => by
    rw [Deck.deg_zpow]; simp
  have h4 : φ ((⟨0, 1⟩ : Deck B) ^ (4 : ℤ)) = (⟨0, 1⟩ : Deck B) ^ (4 * u.deg) := by
    have e : φ ((⟨0, 1⟩ : Deck B) ^ (4 : ℤ)) = (u * u) * (u * u) := by
      rw [map_zpow, ← hu, show (4 : ℤ) = 1 + 1 + (1 + 1) by norm_num]
      simp only [_root_.zpow_add, zpow_one]
    rw [e, Deck.eq_translation_mul_zpow (u * u * (u * u)), Deck.vec_pow_four hB u hk]
    simp only [Deck.deg_mul]
    rw [show u.deg + u.deg + (u.deg + u.deg) = 4 * u.deg by ring]
    exact one_mul _
  have hmap : ∀ (v : Fin 2 → ℤ) (n : ℤ),
      φ ⟨v, 4 * n⟩ = ⟨P *ᵥ v, 4 * (u.deg * n)⟩ := fun v n => by
    rw [Deck.eq_translation_mul_zpow ⟨v, 4 * n⟩, map_mul, hP', _root_.zpow_mul, map_zpow, h4,
      ← _root_.zpow_mul, mul_assoc, ← Deck.eq_translation_mul_zpow ⟨P *ᵥ v, 4 * (u.deg * n)⟩]
  have hact : ∀ (v : Fin 2 → ℤ) (n : ℤ) (e : (Fin 2 → ℝ) × ℝ),
      (⟨v, 4 * n⟩ : Deck B) • e = e + (fun i => (v i : ℝ), 4 * (n : ℝ)) := fun v n e => by
    rw [Deck.smul_def, _root_.zpow_mul, quarterTurn_pow_four hB, _root_.one_zpow, map_one,
      Int.cast_mul]
    change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e.1 + _, _) = _
    rw [one_mulVec]
    exact Prod.ext rfl (by norm_num)
  -- the difference is periodic, so it takes all its values on a box
  set d : (Fin 2 → ℝ) × ℝ → (Fin 2 → ℝ) × ℝ := fun e => H e - deckLinearPart P u.deg e
  have hd : Continuous d := H.continuous.sub (deckLinearPart P u.deg).continuous
  obtain ⟨C, hC⟩ := ((isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 4))).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨C, hpos, fun e => ?_⟩
  let v : Fin 2 → ℤ := fun i => ⌊e.1 i⌋
  let n : ℤ := ⌊e.2 / 4⌋
  let e' : (Fin 2 → ℝ) × ℝ := e - (fun i => (v i : ℝ), 4 * (n : ℝ))
  have he' : (⟨v, 4 * n⟩ : Deck B) • e' = e := by rw [hact]; simp [e']
  have hmem : e' ∈ (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 4 := by
    refine ⟨fun i _ => ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [e', v]
    · have := Int.lt_floor_add_one (e.1 i)
      simp only [e', v, Prod.fst_sub, Pi.sub_apply]
      linarith
    · have := Int.floor_le (e.2 / 4)
      simp only [e', n, Prod.snd_sub]
      linarith
    · have := Int.lt_floor_add_one (e.2 / 4)
      simp only [e', n, Prod.snd_sub]
      linarith
  have hper : d e = d e' := by
    simp only [d]
    rw [← he', hH, hmap, hact, hact, map_add,
      deckLinearPart_apply P u.deg (fun i => (v i : ℝ), _)]
    have hv : P.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (v i : ℝ)) =
        fun i => (((P *ᵥ v) i : ℤ) : ℝ) := by
      funext i
      simp [mulVec, dotProduct]
    rw [hv, Int.cast_mul, mul_left_comm (4 : ℝ)]
    abel
  exact (congrArg (‖·‖) hper).trans_le (hC e' hmem)

/-- **The torus bundle of the quarter turn is chiral.**  The mapping torus of the automorphism
covered by the quarter turn is not, with the opposite orientation, a mapping torus of the same
automorphism. -/
theorem not_isMappingTorusMap_neg {B : SL(2, ℤ)}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0])
    {f : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)}
    (hf : ∀ x, f.toHomeomorph (torusProj x) =
      torusProj (((realMatrix B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
    {q₁ q₂ : (Circle × Circle) × ℝ → M}
    (h₁ : Manifold3.IsMappingTorusMap Surface.torusOrientation f o q₁) :
    ¬ Manifold3.IsMappingTorusMap Surface.torusOrientation f (-o) q₂ := by
  intro h₂
  obtain ⟨H, φ, hq, hH⟩ := exists_equivariant_homeomorph_of_isQuotientCoveringMap
    (isQuotientCoveringMap_deck isOpenQuotientMap_torusProj torusProj_eq_iff hf h₁.isPresentation)
    (isQuotientCoveringMap_deck isOpenQuotientMap_torusProj torusProj_eq_iff hf h₂.isPresentation)
  obtain ⟨P, k, C, hpos, hC⟩ := exists_bounded_sub_deckLinearPart hB H φ hH
  -- in the angles, the derivative has negative determinant
  let G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun y => angleScaling (H (angleScaling.symm y))
  have hGc : Continuous G :=
    angleScaling.continuous.comp (H.continuous.comp angleScaling.symm.continuous)
  obtain ⟨D, hD, hDdet⟩ := exists_hasFDerivAt_det_neg h₁.isLocalDiffeomorph
    h₂.isLocalDiffeomorph h₁.preserves h₂.preserves hGc (fun y => by
      simpa [G, angleCover_angleScaling, ← angleCover_angleScaling (angleScaling.symm y)]
        using hq (angleScaling.symm y)) 0
  -- in a Euclidean space, the lift is at bounded distance from a map of degree one
  let Λ : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let Ω : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := angleScaling.trans Λ
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => Ω (H (Ω.symm y))
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Ω : ((Fin 2 → ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      ((deckLinearPart P k).comp (Ω.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) × ℝ))
  have hL : 0 < L.det := by
    change 0 < LinearMap.det ((Ω.toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
      (deckLinearPart P k : ((Fin 2 → ℝ) × ℝ) →ₗ[ℝ] (Fin 2 → ℝ) × ℝ) ∘ₗ
        (Ω.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 2 → ℝ) × ℝ))
    rw [LinearMap.det_conj, det_deckLinearPart]
    exact_mod_cast (mul_comm k P.det) ▸ hpos
  have hg : IsOrientationPreservingAt g 0 :=
    LocalDegree.isOrientationPreservingAt_zero_of_norm_sub_le
      (Ω.continuous.comp (H.continuous.comp Ω.symm.continuous))
      (Ω.injective.comp (H.injective.comp Ω.symm.injective)) hL
      (C := ‖(Ω : ((Fin 2 → ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ * C) fun y => by
        change ‖Ω (H (Ω.symm y)) - Ω (deckLinearPart P k (Ω.symm y))‖ ≤ _
        rw [← map_sub]
        exact ((Ω : ((Fin 2 → ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hD' : HasFDerivAt g ((Λ : _ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (D.comp (Λ.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ))) 0 := by
    have h0 : HasFDerivAt G D (Λ.symm 0) := by rwa [map_zero]
    exact (Λ : _ →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp 0
      (h0.comp 0 (Λ.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ).hasFDerivAt)
  refine not_isOrientationPreservingAt_of_hasFDerivAt hD' ?_ hg
  change LinearMap.det ((Λ.toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
    (D : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) ∘ₗ
      (Λ.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℝ × ℝ) × ℝ)) < 0
  rwa [LinearMap.det_conj]

end TorusBundle
