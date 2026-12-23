/-
The action of `U` between neighbouring eigenvectors over one connection.
-/
import Canon.Lemmas.Manifold.CapDomain
import Canon.Lemmas.MonopoleFloer.Reducible.CutLines
import Canon.Lemmas.MonopoleFloer.Reducible.LineSigns
import Canon.Lemmas.MonopoleFloer.Signs.NormalPoints
import Canon.Lemmas.MonopoleFloer.Signs.TrajectorySigns

/-!
# The action of `U` over one connection

Over a connection, the trajectories of the blow-up between the eigenvectors of two neighbouring
positive eigenvalues of the Dirac operator are a plane without its origin.  A section of the line
bundle of the basepoint has one zero on it, counted with signs, and the signs of the trajectories
are those of the zeros up to one common sign.  So the entry of `U` is a unit.

## Main results

* `MonopoleFloer.isUnit_integralCutReducible`: **the entry of `U`**.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold MeasureTheory Filter MonopoleFloer
open FurtherProofs.MonopoleKnot
open AdditionalLemmas (hasFewestUnknowns_of_m_eq_zero)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- The signed count of a set which a finite set of parameters describes. -/
private theorem signedCount_eq_finsum {α β : Type*} {S : Set α} {R : α → ℤ → Prop} {Z : Set β}
    {F : β → α} (hF : BijOn F Z S) (hZ : Z.Finite) {v : β → ℤ} (h : ∀ z ∈ Z, ∃! s, R (F z) s)
    (hv : ∀ z ∈ Z, ∀ t, R (F z) t → t = v z) : signedCount S R = ∑ᶠ z ∈ Z, v z := by
  rw [signedCount, if_pos (hF.image_eq ▸ hZ.image F)]
  refine (finsum_mem_eq_of_bijOn F hF fun z hz => ?_).symm
  rw [dif_pos (h z hz)]
  exact (hv z hz _ (h z hz).choose_spec.1).symm

section Signs

variable {D : SliceDatum} (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : CriticalClass D.isLocalFrameOn D.field D.perturbation} {A : D.Slice → Fin 3 → ℝ}
  {φ ψ : D.Slice → ℍ[ℝ]}
  (hac : a.IsRepresentedBy D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)
  (hbc : b.IsRepresentedBy D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩)
  (h0 : 0 < rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)
  (hlt : rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩ <
    rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)
  (hgap : ∀ c, IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c → c.radius = 0 →
    c.form = A → rate D.isLocalFrameOn D.field D.perturbation c ≤
        rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩ ∨
      rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩ ≤
        rate D.isLocalFrameOn D.field D.perturbation c) {δ : ℝ}
  (hδ : rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩ -
    rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩ = δ)
  {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
  (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ)
  (d : OrientationData D.isLocalFrameOn D.field D.perturbation)

include hD hac hbc h0 hlt hgap hδ hσ

/-- The signs of the trajectories at the zeros of a section. -/
private theorem exists_forall_isSignOf (hd : d.representative a = ⟨A, 0, φ⟩) :
    ∃ ε : ℤ, ε * ε = 1 ∧ ∀ {z : ℂ}, σ (sumPoint D.isLocalFrameOn D.field A φ ψ z) = 0 →
      ∀ {t : ℤ}, d.IsSignOf (fun γ β =>
          IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ γ β ∧ β.m = 0) a b
        (gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field
          (linePath D.isLocalFrameOn D.field A φ ψ δ z)) t →
        t = SignType.sign
          (fderiv ℝ (fun z => σ (sumPoint D.isLocalFrameOn D.field A φ ψ z)) z).det * ε := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hδ0 : 0 < δ := hδ ▸ sub_pos.2 hlt
  obtain ⟨ρ, hρ⟩ := SliceDatum.exists_isPointLine hD
  obtain ⟨μ, hμ, hμ'⟩ := SliceDatum.exists_isGluingSign_point hD d hρ
  obtain ⟨ε, hε, hε'⟩ := SliceDatum.exists_forall_hasLineSign_eq hD hac hbc h0 hlt hgap hδ hρ
  refine ⟨μ a * μ b * ε, ?_, fun {z} hz {t} ht => ?_⟩
  · linear_combination (μ b * μ b * ε * ε) * hμ a + (ε * ε) * hμ b + hε
  obtain ⟨hz0, hdet⟩ := (finsum_sign_sumPoint hu hu0 hq hD hac hbc hlt hgap hσ).1 z hz
  have hγ := isTrajectory_linePath hu hu0 hq hac.1 hbc.1 hlt hac hbc hz0
  rw [hδ] at hγ
  have h₀ : TendsToPoint D.frame atBot (linePath D.isLocalFrameOn D.field A φ ψ δ z) ⟨A, 0, φ⟩ :=
    tendsToPoint_linePath_atBot hu hu0 hac.1.1.1.2 hbc.1.1.1.2 hδ0
  have h₁ := tendsToPoint_linePath_atTop (he := D.isLocalFrameOn) (a := A) hu hu0 hac.1.1.1.2
    hbc.1.1.1.2 hδ0 hz0
  have hζ : (fun _ => ‖z‖⁻¹ • z) ∈ gaugeGroup D.Slice := const_mem_gaugeGroup (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)])
  let x : D.Point := ⟨_, hac.1⟩
  let y : D.Point := ⟨_, (hbc.gauge hu hu0 hq hζ).1⟩
  -- the member which starts at the representative
  obtain ⟨_, ⟨k, hk, rfl⟩, g, hg, h1, h2, β, ⟨⟨hβ, hn2, w, hw, hpos, hI⟩, hm⟩, ht⟩ := ht
  replace ht := (ht.1.isTrajectorySign_iff (hasFewestUnknowns_of_m_eq_zero hβ hm)).1 ht
  rw [hd] at h1
  obtain rfl := eq_of_gauge_eq hu0 hac.1.1 hk (const_mem_gaugeGroup norm_one)
    (((h₀.gauge hn hk (fun t => (hγ.2.1 t).1) hac.1.1.1).unique h1).trans
      (BlownUp.gauge_one _).symm)
  simp only [BlownUp.gauge_one] at h1 h2 hβ hw hI ht
  let g' : D.turns := ⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩
  have hψ (j : Fin β.m) : β.ψ j ∈ decayingPaths D.Slice := (Fin.cast hm j).elim0
  obtain ⟨s, hs⟩ := SliceDatum.exists_hasLineSign hD hγ (x := x) (y := y) h₀ h₁ hψ hβ
    (ρ (.inl y) (.inl x))
  have h3 := (hμ' (x := x) (y := y) (g := g') hγ h₀ h₁ hd.symm (h₁.unique h2) hβ hs t).1 ht
  rw [hm, pow_zero, one_mul] at h3
  choose v f hf hv hv' using fun j => exists_toTangent_eq_lineVariation hu hu0 hq hD hac hbc h0 hlt
    hgap hδ hz0 (hw j).1 (hw j).2
  have hw' (j : Fin 2) : w j ∈ decayingPaths D.Slice :=
    gains_decayingPaths hu hu0 hq hγ (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁ _ (hw j).1
      ((hw j).2 ▸ zero_mem _)
  have h4 (j : Fin 2) := hσ.sectionDeriv_linePath hu hu0 hq hac hbc hlt hz (hf j)
    (w := fun t => toTangent D.frame (linePath D.isLocalFrameOn D.field A φ ψ δ z t) (w j t).2)
    (hv' j)
  rw [h4, h4] at hI
  set L := fderiv ℝ (fun z => σ (sumPoint D.isLocalFrameOn D.field A φ ψ z)) z
  have h5 (v w : ℂ) : (conj v * w).im = complexCross v w := by
    simp [complexCross, sub_eq_add_neg]
  rw [h5, complexCross_map] at hI
  have h6 (i : Fin 2 → Fin 2) := hε' hz0 (x := x) (y := y) rfl rfl hn2 hm hs
    (w := fun j => ⟨w (i j), hw' (i j)⟩) (v := fun j => v (i j)) (fun j => (hw (i j)).2)
    (fun j => hf (i j)) (fun j => hv' (i j))
  suffices h7 : s = SignType.sign L.det * ε by
    rw [h3, h7]
    ring
  rcases hdet.lt_or_gt with hL | hL
  · rw [h6 ![1, 0] ((h5 _ _).symm ▸ ?_), sign_neg hL, sign_neg]
    · rw [Matrix.det_fin_two] at hpos ⊢
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos ⊢
      linarith
    · have h8 := neg_of_mul_pos_right hI hL.le
      simp only [complexCross, Matrix.cons_val_zero, Matrix.cons_val_one] at h8 ⊢
      linarith
  · rw [h6 id ((h5 _ _).symm ▸ pos_of_mul_pos_right hI hL.le), sign_pos hL]
    exact congrArg (fun x : SignType => (x : ℤ) * ε) (sign_pos hpos)

/-- The count for orientations at the eigenvector. -/
private theorem isUnit_signedCount (hd : d.representative a = ⟨A, 0, φ⟩)
    (h1 : 0 < rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩) : IsUnit (signedCount
      (cutReducibleTrajectories D.isLocalFrameOn D.field D.perturbation σ a b)
      (d.IsSignOf (fun γ β =>
        IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ γ β ∧ β.m = 0) a b)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨ε, hε, h⟩ := exists_forall_isSignOf hD hac hbc h0 hlt hgap hδ hσ d hd
  obtain ⟨-, hf, hsum⟩ := finsum_sign_sumPoint hu hu0 hq hD hac hbc hlt hgap hσ
  have hB := hσ.bijOn_gaugeOrbit_linePath hu hu0 hq hac hbc hlt hD hgap hδ
  rw [signedCount_eq_finsum hB hf (fun z hz =>
    (existsUnique_isSignOf_of_mem_cutReducibleTrajectories hq hD d ⟨σ, hσ⟩ (hB.mapsTo hz)).2.2
      ⟨fun _ => ⟨_, hbc, rfl, h1⟩, fun _ => ⟨_, hac, rfl, h0⟩⟩) fun z hz t => h hz,
    ← finsum_mem_mul, hsum, one_mul]
  exact .of_mul_eq_one ε hε

end Signs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The entry of `U`** between the eigenvectors of two neighbouring positive eigenvalues of the
Dirac operator of one connection is a unit. -/
theorem isUnit_integralCutReducible
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) (d : OrientationData he u q) {p : Y}
    (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) {a b : CriticalClass he u q}
    {c c' : BlownUp Y} (hac : a.IsRepresentedBy he u q c) (hbc : b.IsRepresentedBy he u q c')
    (hr : c.radius = 0) (hr' : c'.radius = 0) (hcc : c'.form = c.form) (h0 : 0 < rate he u q c')
    (hlt : rate he u q c' < rate he u q c)
    (hgap : ∀ c'', IsCriticalPoint he u q c'' → c''.radius = 0 → c''.form = c.form →
      rate he u q c'' ≤ rate he u q c' ∨ rate he u q c ≤ rate he u q c'') :
    IsUnit (integralCutReducible d σ a b) := by
  have hua : a ∉ unstableClasses he u q := by
    rintro ⟨c'', hc'', -, h⟩
    linarith [(hac.rate_eq hu hu0 hq hc'').2]
  have hub : b ∉ unstableClasses he u q := by
    rintro ⟨c'', hc'', -, h⟩
    linarith [(hbc.rate_eq hu hu0 hq hc'').2]
  rw [integralCutReducible, if_neg fun h => hub h.2, if_neg fun h => hua h.1]
  -- the representative of `a` and the point over the same connection
  obtain ⟨g, hg, h1⟩ := hac.exists_gauge hu0 (d.isOrientation a).1
  have hac' := hac.gauge hu hu0 hq hg
  have hbc' := hbc.gauge hu hu0 hq hg
  have hra := (hac.rate_eq hu hu0 hq hac').2
  have hrb := (hbc.rate_eq hu hu0 hq hbc').2
  have hgap' (c'' : BlownUp Y) (h2 : IsCriticalPoint he u q c'') (h3 : c''.radius = 0)
      (h4 : c''.form = (c.gauge (e := e) he u g).form) :
      rate he u q c'' ≤ rate he u q (c'.gauge (e := e) he u g) ∨
        rate he u q (c.gauge (e := e) he u g) ≤ rate he u q c'' := by
    have hg' := inv_mem_gaugeGroup hg
    rw [hra, hrb, ← rate_gauge hu hu0 hq hg' h2.1.1]
    refine hgap _ (CriticalClass.IsRepresentedBy.gauge hu hu0 hq hg' ⟨h2, rfl⟩).1 h3 ?_
    refine Eq.trans ?_ (congrArg BlownUp.form (gauge_inv_gauge (he := he) hu0 hg c))
    simp only [BlownUp.gauge, gaugeField] at h4 ⊢
    rw [h4]
  obtain ⟨A, r, φ⟩ := c
  obtain ⟨A', r', ψ⟩ := c'
  obtain rfl : r = 0 := hr
  obtain rfl : r' = 0 := hr'
  obtain rfl : A' = A := hcc
  rw [← hra] at hlt
  rw [← hrb] at h0 hlt
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact isUnit_signedCount
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) ha hac' hbc' (h0.trans hlt)
    hlt hgap' rfl σ.2 d h1 h0

end MonopoleFloer
