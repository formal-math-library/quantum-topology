/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Stadium
import Canon.Lemmas.Skein.MullerPosition.ShadowPosition
import Canon.Lemmas.Skein.RelFibred.StadiumInverse
import Canon.Lemmas.Skein.Wall.FramingFlip

/-!
# Normal fields along the shadows of a tangle

Along an immersed curve of an oriented surface which stays in the interior there is a field of
directions transverse to the curve: a smooth map `Φ` of the plane into the surface with
`Φ (s, 0)` the curve and with injective differential along it.  It is obtained by pushing the
band `(s, t) ↦ (γ s, t)` of the thickened surface off itself
(`Skein.KRel.exists_transverse_push`); for an arc the band is first closed up along a stadium.

## Main definitions and results

* `Skein.KRel.midDom δ k`: the line for a closed core, `(δ, 1 - δ)` for an arc.
* `Skein.KRel.IsNormalField γ M Φ`: the map `Φ` is such a field along `γ` over the parameters
  in `M`, with all its values over `M` in the interior.
* `Skein.KRel.IsTangleGerm.exists_normalField`: the shadows of a germ with immersed shadows
  have normal fields.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- The parameters away from the ends: the line for a closed core, `(δ, 1 - δ)` for an arc. -/
def midDom {n m : ℕ} (δ : ℝ) : Fin n ⊕ Fin m → Set ℝ :=
  Sum.elim (fun _ => univ) (fun _ => Ioo δ (1 - δ))

/-- The parameters away from the ends form an open set. -/
theorem isOpen_midDom {n m : ℕ} (δ : ℝ) (k : Fin n ⊕ Fin m) :
    IsOpen (midDom (n := n) (m := m) δ k) := by
  cases k with
  | inl i => exact isOpen_univ
  | inr j => exact isOpen_Ioo

/-- The parameters away from the ends are inner parameters. -/
theorem midDom_subset_innerDom {n m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (k : Fin n ⊕ Fin m) :
    midDom (n := n) (m := m) δ k ⊆ innerDom k := by
  cases k with
  | inl i => exact subset_rfl
  | inr j => exact Ioo_subset_Ioo hδ (by linarith)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A *normal field* along the curve `γ` of the surface over the parameters in `M`. -/
structure IsNormalField (γ : ℝ → S) (M : Set ℝ) (Φ : ℝ × ℝ → S) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ
  /-- Its middle line is the curve. -/
  core : ∀ s ∈ M, Φ (s, 0) = γ s
  /-- It is transverse to the curve. -/
  injective : ∀ s ∈ M, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0))
  /-- Its values are interior points. -/
  interior : ∀ s ∈ M, ∀ u, Φ (s, u) ∉ (𝓡∂ 2).boundary S

variable [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **A push of a band over an immersed curve is transverse on the surface.**  Let a band `f` of
the thickened surface be, to first order at `(σ, 0)`, the band `(γ ∘ A, B)` with the velocity of
`A` nonzero along the core and that of `B` nonzero across it only, and let a band `g` with the
same core be transverse to it.  Then the shadow of `g` is immersed at `(σ, 0)`. -/
theorem injective_mfderiv_fst_of_transverse {γ : ℝ → S} {A B : ℝ × ℝ → ℝ}
    {g : ℝ × ℝ → S × ℝ} {σ l w : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (A (σ, 0)))
    (hγ0 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (A (σ, 0)) (1 : ℝ) ≠ 0)
    (hA : HasFDerivAt A (l • ContinuousLinearMap.fst ℝ ℝ ℝ) (σ, 0))
    (hB : HasFDerivAt B (w • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, 0)) (hl : l ≠ 0) (hw : w ≠ 0)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (σ, 0))
    (hcore : ∀ s, g (s, 0) = (γ (A (s, 0)), B (s, 0)))
    (htr : ∀ α β : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (σ, 0) (0, 1) ≠
      α • mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun q => (γ (A q), B q)) (σ, 0) (1, 0) +
        β • mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun q => (γ (A q), B q)) (σ, 0) (0, 1)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) (σ, 0)) := by
  have h1 := hγ.hasMFDerivAt.comp (σ, (0 : ℝ)) hA.hasMFDerivAt
  have hfd := h1.prodMk hB.hasMFDerivAt
  have hfmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun q => (γ (A q), B q)) (σ, 0) := hfd.mdifferentiableAt
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (σ, 0) with hLdef
  set F : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun q => (γ (A q), B q)) (σ, 0) with hFdef
  set d : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (A (σ, 0)) (1 : ℝ) with hddef
  set Γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (A (σ, 0)) with hΓdef
  have hF : ∀ v : ℝ × ℝ, F v = ((l * v.1) • d, w * v.2) := by
    intro v
    rw [show F = (Γ.comp (l • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (w • ContinuousLinearMap.snd ℝ ℝ ℝ) from hfd.mfderiv]
    refine Prod.ext ?_ ?_
    · show Γ (l • v.1) = (l * v.1) • d
      rw [show l • v.1 = (l * v.1) • (1 : ℝ) by simp, Γ.map_smul]
      rfl
    · show w • v.2 = w * v.2
      rw [smul_eq_mul]
  have hT : L (1, 0) = F (1, 0) :=
    mfderiv_apply_eq_of_core_eq hfmd hg fun s => hcore s
  have hP : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) (σ, 0) =
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp L := by
    have h2 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (Prod.fst : S × ℝ → S) (g (σ, 0))
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := hasMFDerivAt_fst _
    exact (h2.comp (σ, (0 : ℝ)) hg.hasMFDerivAt).mfderiv
  rw [hP]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : (L v).1 = 0 := hv
  have hlin : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hlin, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hT, hF] at hv'
  have hy : v.2 = 0 := by
    by_contra hy
    refine htr (-(v.1 / v.2)) ((L (0, 1)).2 / w) ?_
    show L (0, 1) = (-(v.1 / v.2)) • F (1, 0) + ((L (0, 1)).2 / w) • F (0, 1)
    rw [hF, hF]
    refine Prod.ext ?_ ?_
    · have h3 : (L (0, 1)).1 = v.2⁻¹ • (v.2 • (L (0, 1)).1) := by
        rw [smul_smul, inv_mul_cancel₀ hy, one_smul]
      rw [h3, eq_neg_of_add_eq_zero_right hv']
      simp only [Prod.fst_add, Prod.smul_fst, mul_zero, zero_smul, smul_zero, add_zero,
        smul_neg, smul_smul, neg_smul, mul_one, div_eq_inv_mul, Prod.fst_neg, mul_assoc]
    · simp only [Prod.smul_mk, Prod.mk_add_mk, mul_zero, smul_eq_mul, mul_one, zero_add]
      field_simp
  rw [hy, zero_smul, add_zero, mul_one, smul_smul] at hv'
  have hx : v.1 = 0 := by
    rcases smul_eq_zero.1 hv' with h | h
    · exact (mul_eq_zero.1 h).resolve_right hl
    · exact absurd h hγ0
  exact Prod.ext hx hy

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A change of the parameters of the plane keeps the differential of a map injective. -/
theorem injective_mfderiv_comp_param {G : ℝ × ℝ → S} {R : ℝ × ℝ → ℝ × ℝ} {x y : ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hR : HasFDerivAt R L x) (hL : Injective L) (hxy : R x = y)
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G y)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G y)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (G ∘ R) x) := by
  subst hxy
  rw [(hG.hasMFDerivAt.comp x hR.hasMFDerivAt).mfderiv]
  exact hinj.comp hL

/-- A field which is transverse to a curve over a compact set of parameters becomes one with
interior values when its second variable is compressed. -/
theorem exists_isNormalField_compress [T2Space S] {γ : ℝ → S} {M K : Set ℝ} {Φ : ℝ × ℝ → S}
    (hK : IsCompact K) (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ)
    (hcore : ∀ s ∈ M, Φ (s, 0) = γ s)
    (hinj : ∀ s ∈ M, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0)))
    (hint : ∀ s ∈ K, Φ (s, 0) ∉ (𝓡∂ 2).boundary S)
    (hMK : ∀ s ∈ M, ∃ s' ∈ K, ∀ u, Φ (s, u) = Φ (s', u)) :
    ∃ r : ℝ, 0 < r ∧ IsNormalField γ M fun q => Φ (q.1, r * bandClamp q.2) := by
  have hopen : IsOpen {q : ℝ × ℝ | Φ q ∉ (𝓡∂ 2).boundary S} :=
    ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)).isOpen_compl.preimage hΦ.continuous
  obtain ⟨U, V, -, hV, hKU, h0V, hUV⟩ := generalized_tube_lemma hK isCompact_singleton hopen
    (by rintro ⟨s, u⟩ ⟨hs, rfl⟩; exact hint s hs)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : ℝ × ℝ => (q.1, r / 2 * bandClamp q.2) :=
    (contDiff_fst.prodMk
      (contDiff_const.mul (contDiff_bandClamp.comp contDiff_snd))).contMDiff
  refine ⟨r / 2, half_pos hr, ⟨hΦ.comp hι, fun s hs => ?_, fun s hs => ?_, fun s hs u => ?_⟩⟩
  · show Φ (s, r / 2 * bandClamp 0) = γ s
    rw [bandClamp_zero, mul_zero, hcore s hs]
  · have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, r / 2 * bandClamp q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((r / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (s, 0) := by
      refine hasFDerivAt_fst.prodMk (HasFDerivAt.const_mul ?_ _)
      have h0 : HasDerivAt bandClamp 1 0 :=
        (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq bandClamp_eventuallyEq
      have h := h0.hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.2) ((s, 0) : ℝ × ℝ) hasFDerivAt_snd
      refine h.congr_fderiv ?_
      ext <;> simp
    refine injective_mfderiv_comp_param hd (fun v v' h => ?_) (by simp [bandClamp_zero])
      (hΦ.mdifferentiable (by simp) _) (hinj s hs)
    have h' : ((v.1, r / 2 * v.2) : ℝ × ℝ) = (v'.1, r / 2 * v'.2) := h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h'
    exact Prod.ext e1 (mul_left_cancel₀ (half_pos hr).ne' e2)
  · obtain ⟨s', hs', he⟩ := hMK s hs
    show Φ (s, r / 2 * bandClamp u) ∉ _
    rw [he]
    refine hUV (a := (s', r / 2 * bandClamp u)) ⟨hKU hs', hball ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr)]
    calc r / 2 * |bandClamp u| ≤ r / 2 * 1 :=
          mul_le_mul_of_nonneg_left (abs_bandClamp_le u) (half_pos hr).le
      _ < r := by linarith

/-- **Normal fields of closed curves.**  An immersed closed curve in the interior of an oriented
surface has a periodic normal field. -/
theorem exists_normalField_loop [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : ∀ s, γ (s + 1) = γ s)
    (himm : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ) ≠ 0)
    (hint : ∀ s, γ s ∉ (𝓡∂ 2).boundary S) :
    ∃ Φ : ℝ × ℝ → S, IsNormalField γ univ Φ ∧ ∀ s u, Φ (s + 1, u) = Φ (s, u) := by
  set f : ℝ × ℝ → S × ℝ := fun q => (γ q.1, q.2) with hfdef
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f :=
    (hγ.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
  have hfinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (s, 0)) := by
    intro s
    have h := injective_mfderivWithin_verticalRibbon (I := 𝓡∂ 2) (P := γ) (h := fun _ => 0)
      (mem_univ s) uniqueDiffOn_univ (hγ.mdifferentiable (by simp) s).mdifferentiableWithinAt
      (differentiableWithinAt_const _) (by rw [mfderivWithin_univ]; exact himm s)
    rw [univ_prod_univ, mfderivWithin_univ,
      show (fun q : ℝ × ℝ => (γ q.1, (fun _ : ℝ => (0 : ℝ)) q.1 + q.2)) = f by
        funext q; simp [hfdef]] at h
    exact h
  have hfint : ∀ s, ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (f (s, 0)) := fun s =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      hint s (TangleStack.mem_boundary_prod_real_iff.1 hb)
  obtain ⟨g, hg, hgper, hgcore, hgtr⟩ := exists_transverse_push
    (Fibred.isFibred_fst (by simp) o) hf (fun s t => by simp [hfdef, hper]) hfinj hfint
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun q => (g q).1 := contMDiff_fst.comp hg
  have hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) (s, 0)) := fun s =>
    injective_mfderiv_fst_of_transverse (A := Prod.fst) (B := Prod.snd) (l := 1) (w := 1)
      (hγ.mdifferentiable (by simp) _) (himm _) (by rw [one_smul]; exact hasFDerivAt_fst)
      (by rw [one_smul]; exact hasFDerivAt_snd) one_ne_zero one_ne_zero
      (hg.mdifferentiable (by simp) _) hgcore (hgtr s)
  have hc : ∀ s, (g (s, 0)).1 = γ s := fun s => congrArg Prod.fst (hgcore s)
  have hz : ∀ (z : ℤ) s u, g (s + z, u) = g (s, u) := fun z s u => by
    have hp : Function.Periodic (fun s => g (s, u)) (1 : ℝ) := fun s => hgper s u
    simpa using hp.int_mul z s
  obtain ⟨r, -, hN⟩ := exists_isNormalField_compress (γ := γ) (M := univ)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hΦ
    (fun s _ => hc s) (fun s _ => hinj s) (fun s _ => by rw [hc]; exact hint s)
    fun s _ => ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun u => by
      rw [Int.fract, ← hz ⌊s⌋ (s - ⌊s⌋) u]
      ring_nf⟩
  exact ⟨_, hN, fun s u => congrArg Prod.fst (hgper s _)⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The band over a curve run through by a map of the plane which is immersed has injective
differential where the curve is immersed. -/
theorem injective_mfderiv_bandOver {γ : ℝ → S} {Z : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Z x).1)
    (hne : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Z x).1 (1 : ℝ) ≠ 0) (hZ : DifferentiableAt ℝ Z x)
    (hinj : Injective (fderiv ℝ Z x)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun q => (γ (Z q).1, (Z q).2)) x) := by
  set Γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Z x).1 with hΓ
  have h1 := hγ.hasMFDerivAt.comp x
    ((hasFDerivAt_fst.comp x hZ.hasFDerivAt).hasMFDerivAt)
  have h2 := h1.prodMk (hasFDerivAt_snd.comp x hZ.hasFDerivAt).hasMFDerivAt
  erw [h2.mfderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set D : ℝ × ℝ := fderiv ℝ Z x v with hD
  have e1 : Γ D.1 = 0 := congrArg Prod.fst hv
  have e2 : D.2 = 0 := congrArg Prod.snd hv
  have e3 : D.1 = 0 := by
    by_contra hd
    have : Γ (1 : ℝ) = D.1⁻¹ • Γ D.1 := by
      rw [← Γ.map_smul, smul_eq_mul, inv_mul_cancel₀ hd]
    exact hne (this.trans (e1.symm ▸ smul_zero D.1⁻¹))
  exact (injective_iff_map_eq_zero _).1 hinj v (Prod.ext e3 e2)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differential of the stadium on the first half of its period. -/
theorem hasFDerivAt_stadium_half {δ w σ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hσ : σ ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasFDerivAt (fun q => (Real.stadium δ w q).1)
        (deriv (Real.stadiumLam δ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ) (σ, 0) ∧
      HasFDerivAt (fun q => (Real.stadium δ w q).2)
        (w • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, 0) := by
  have hev : Real.stadium δ w =ᶠ[𝓝 (σ, (0 : ℝ))]
      fun q => (Real.stadiumLam δ q.1, w * q.2 / (1 + q.2 ^ 2)) := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds hσ.1 hσ.2) Filter.univ_mem] with q hq
    exact Real.stadium_of_mem_Icc hδ hδ' w (Ioo_subset_Icc_self hq.1) q.2
  refine ⟨?_, ?_⟩
  · -- the first coordinate
    have h := ((Real.contDiff_stadiumLam δ).differentiable (by simp) σ).hasDerivAt.hasFDerivAt
      |>.comp (f := fun q : ℝ × ℝ => q.1) ((σ, 0) : ℝ × ℝ) hasFDerivAt_fst
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (hev.mono fun q hq => congrArg Prod.fst hq)
    ext <;> simp [mul_comm]
  · -- the second coordinate
    have h0 : HasDerivAt (fun t : ℝ => w * t / (1 + t ^ 2)) w 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul w).div
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)) (by norm_num)
      exact this.congr_deriv (by simp)
    have h := h0.hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.2) ((σ, 0) : ℝ × ℝ) hasFDerivAt_snd
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (hev.mono fun q hq => congrArg Prod.snd hq)
    ext <;> simp [mul_comm]

/-- **Normal fields of arcs.**  An arc of the surface which is immersed and interior on `(0, 1)`
has a normal field over the parameters in `(δ, 1 - δ)`. -/
theorem exists_normalField_arc [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) {γ : ℝ → S}
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Ioo 0 1))
    (himm : ∀ s ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ) ≠ 0)
    (hint : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ (𝓡∂ 2).boundary S) :
    ∃ Φ : ℝ × ℝ → S, IsNormalField γ (Ioo δ (1 - δ)) Φ := by
  set w : ℝ := δ / 4 with hw
  have hw0 : 0 < w := by positivity
  set A : ℝ × ℝ → ℝ := fun q => (Real.stadium δ w q).1 with hA
  set B : ℝ × ℝ → ℝ := fun q => (Real.stadium δ w q).2 with hB
  set f : ℝ × ℝ → S × ℝ := fun q => (γ (A q), B q) with hfdef
  have hAmem : ∀ q, A q ∈ Ioo (0 : ℝ) 1 := fun q => by
    obtain ⟨⟨h1, h2⟩, -⟩ := Real.stadium_mem hδ hδ' hw0 le_rfl q
    exact ⟨by linarith, by linarith⟩
  have hst := Real.contDiff_stadium hδ hδ' hw0
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f :=
    (hγ.comp_contMDiff (contDiff_fst.comp hst).contMDiff hAmem).prodMk
      (contDiff_snd.comp hst).contMDiff
  have hmd : ∀ s ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s := fun s hs =>
    ((hγ s hs).contMDiffAt (Ioo_mem_nhds hs.1 hs.2)).mdifferentiableAt (by simp)
  have hfinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (s, 0)) := fun s =>
    injective_mfderiv_bandOver (hmd _ (hAmem (s, 0))) (himm _ (hAmem (s, 0)))
      (hst.differentiable (by simp) (s, 0)) (Real.injective_fderiv_stadium hδ hδ' hw0 s)
  have hfint : ∀ s, ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (f (s, 0)) := fun s =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      hint _ (hAmem (s, 0)) (TangleStack.mem_boundary_prod_real_iff.1 hb)
  obtain ⟨g, hg, -, hgcore, hgtr⟩ := exists_transverse_push (Fibred.isFibred_fst (by simp) o) hf
    (fun s t => by simp [hfdef, hA, hB, Real.stadium_add_one]) hfinj hfint
  obtain ⟨ι, hι, hιl⟩ := Real.exists_contDiff_leftInverse_stadiumLam hδ hδ'
  set Φ : ℝ × ℝ → S := fun q => (g (ι q.1, q.2)).1 with hΦdef
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ :=
    contMDiff_fst.comp (hg.comp ((hι.comp contDiff_fst).prodMk contDiff_snd).contMDiff)
  -- the inner parameters are values of the centre line
  have hsurj : ∀ s ∈ Icc δ (1 - δ), ∃ σ ∈ Ioo (0 : ℝ) (1 / 2), Real.stadiumLam δ σ = s := by
    intro s hs
    have h := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (Real.contDiff_stadiumLam δ).continuous.continuousOn
    rw [Real.stadiumLam_zero, Real.stadiumLam_half] at h
    obtain ⟨σ, hσ, rfl⟩ := @h s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨σ, ⟨lt_of_le_of_ne hσ.1 fun h0 => ?_, lt_of_le_of_ne hσ.2 fun h1 => ?_⟩, rfl⟩
    · rw [← h0, Real.stadiumLam_zero] at hs
      linarith [hs.1]
    · rw [h1, Real.stadiumLam_half] at hs
      linarith [hs.2]
  have hcore : ∀ s ∈ Icc δ (1 - δ), Φ (s, 0) = γ s := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := hsurj s hs
    show (g (ι (Real.stadiumLam δ σ), 0)).1 = _
    rw [hιl σ (Ioo_subset_Icc_self hσ), hgcore]
    show γ (Real.stadium δ w (σ, 0)).1 = _
    rw [Real.stadium_apply_zero]
  have hinj : ∀ s ∈ Ioo δ (1 - δ), Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0)) := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := hsurj s (Ioo_subset_Icc_self hs)
    set l := deriv (Real.stadiumLam δ) σ with hl
    have hl0 : 0 < l := Real.deriv_stadiumLam_pos hδ hδ' (Ioo_subset_Icc_self hσ)
    obtain ⟨hdA, hdB⟩ := hasFDerivAt_stadium_half (w := w) hδ hδ' hσ
    have h1 := injective_mfderiv_fst_of_transverse (A := A) (B := B) (l := l) (w := w)
      (hmd _ (hAmem (σ, 0))) (himm _ (hAmem (σ, 0))) hdA hdB hl0.ne' hw0.ne'
      (hg.mdifferentiable (by simp) _) hgcore (hgtr σ)
    -- the reparametrisation by `ι`
    have hι1 : deriv ι (Real.stadiumLam δ σ) ≠ 0 := by
      intro h0
      have hd : HasDerivAt (fun x => ι (Real.stadiumLam δ x)) (0 * l) σ :=
        HasDerivAt.comp σ (h0 ▸ (hι.differentiable (by simp) _).hasDerivAt)
          ((Real.contDiff_stadiumLam δ).differentiable (by simp) σ).hasDerivAt
      have hid : HasDerivAt (fun x => ι (Real.stadiumLam δ x)) 1 σ :=
        (hasDerivAt_id σ).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with x hx
          exact hιl x (Ioo_subset_Icc_self hx))
      simpa using hd.unique hid
    have hR : HasFDerivAt (fun q : ℝ × ℝ => (ι q.1, q.2))
        ((deriv ι (Real.stadiumLam δ σ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (Real.stadiumLam δ σ, 0) := by
      refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
      have h := (hι.differentiable (by simp) (Real.stadiumLam δ σ)).hasDerivAt.hasFDerivAt.comp
        (f := fun q : ℝ × ℝ => q.1) ((Real.stadiumLam δ σ, 0) : ℝ × ℝ) hasFDerivAt_fst
      refine h.congr_fderiv ?_
      ext <;> simp [mul_comm]
    refine injective_mfderiv_comp_param (G := fun q => (g q).1) (y := (σ, 0)) hR
      (fun v v' h => ?_) (by simp [hιl σ (Ioo_subset_Icc_self hσ)])
      ((contMDiff_fst.comp hg).mdifferentiable (by simp) _) h1
    have h' : ((deriv ι (Real.stadiumLam δ σ) * v.1, v.2) : ℝ × ℝ) =
        (deriv ι (Real.stadiumLam δ σ) * v'.1, v'.2) := h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h'
    exact Prod.ext (mul_left_cancel₀ hι1 e1) e2
  obtain ⟨r, -, hN⟩ := exists_isNormalField_compress (γ := γ) (M := Ioo δ (1 - δ))
    (isCompact_Icc (a := δ) (b := 1 - δ)) hΦ
    (fun s hs => hcore s (Ioo_subset_Icc_self hs)) hinj
    (fun s hs => by rw [hcore s hs]; exact hint s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    fun s hs => ⟨s, Ioo_subset_Icc_self hs, fun _ => rfl⟩
  exact ⟨_, hN⟩

variable {n m : ℕ} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- At inner parameters the velocity of a shadow is its derivative. -/
theorem shadowDeriv_eq_mfderiv {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ innerDom k) :
    shadowDeriv c a k s = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (coreShadow c a k) s (1 : ℝ) := by
  rw [shadowDeriv, mfderivWithin_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_innerDom k).mem_nhds hs) (innerDom_subset k))]

/-- **Normal fields of the shadows of a germ.**  Immersed shadows of a germ of a tangle of an
oriented surface have normal fields away from the ends, periodic for closed cores. -/
theorem IsTangleGerm.exists_normalField [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (k : Fin n ⊕ Fin m) (himm : ∀ s ∈ innerDom k, shadowDeriv c a k s ≠ 0) :
    ∃ Φ : ℝ × ℝ → S, IsNormalField (coreShadow c a k) (midDom δ k) Φ ∧
      (k.isLeft → ∀ s u, Φ (s + 1, u) = Φ (s, u)) := by
  have hsm := (hg.contMDiffOn_coreShadow k).mono (innerDom_subset k)
  have himm' : ∀ s ∈ innerDom (n := n) (m := m) k,
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (coreShadow c a k) s (1 : ℝ) ≠ 0 := fun s hs => by
    rw [← shadowDeriv_eq_mfderiv hs]
    exact himm s hs
  cases k with
  | inl i =>
    obtain ⟨Φ, hΦ, hper⟩ := exists_normalField_loop o (contMDiffOn_univ.1 hsm)
      (fun s => congrArg Prod.fst (hg.closed.2.1 i s 0)) (fun s => himm' s (mem_univ s))
      fun s => hg.notMem_boundary_of_mem_innerDom (k := Sum.inl i) (mem_univ s)
    exact ⟨Φ, hΦ, fun _ => hper⟩
  | inr j =>
    obtain ⟨Φ, hΦ⟩ := exists_normalField_arc o hδ hδ' hsm himm'
      fun s hs => hg.notMem_boundary_of_mem_innerDom (k := Sum.inr j) hs
    exact ⟨Φ, hΦ, fun h => absurd h (by simp)⟩

end Skein.KRel
