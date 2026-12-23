import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PhasedTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery

/-!
# Surgery on a link with a twisted unit circle

A twist of the sphere along the unit circle carries surgery on a link to surgery on the twisted
link with the circle added, framed by the sign of the twist.

## Main results

* `Canon.Link.IsSurgeryGluing.add_twistedCircle`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Canon.SphereThree

namespace Canon

open CircleSurgery

theorem norm_wCoord_circleTube_le (f : ℤ) (p : ℝ × ℂ) :
    ‖(toSphereThree (circleTube f p)).wCoord‖ ≤ ‖p.2‖ := by
  rw [show (toSphereThree (circleTube f p)).wCoord = _ from
    congrArg Prod.snd (coords_toSphereThree_circleTube f p), norm_smul]
  have h1 : 1 ≤ √(1 + Complex.normSq p.2) := by
    rw [Real.one_le_sqrt]; linarith [Complex.normSq_nonneg p.2]
  have h2 : ‖(twistCoord f p).2‖ = ‖p.2‖ := by simp [twistCoord, Complex.norm_exp]
  rw [h2, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

namespace Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- If a phased twist carries tubes of a link outside the unit circle, away from that circle, to
the tubes of a surgery gluing, then the exterior map followed by the twist is a gluing on the link
with the circle framed by the sign of the twist. -/
theorem IsSurgeryGluing.add_twistedCircle {A B : Link}
    (e : Option (Fin B.numComponents) ≃ Fin A.numComponents)
    (hnone : A.curve (e none) = HopfPair.horizontalCircle) {b : Bool} {α : ℂ → ℝ}
    (hα : ContDiff ℝ ∞ α)
    (hN : ∀ᶠ w in 𝓝 Complex.I, w / (‖w‖ : ℂ) * Complex.exp (α w * Complex.I) = 1)
    {T₀ : Fin A.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {f : Fin A.numComponents → ℤ} (hT₀ : A.HasTubeFramings T₀ f)
    (hf : f (e none) = twistFraming b) {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ k p, δ < ‖(toSphereThree (T₀ (e (some k)) p)).wCoord‖)
    {τ : Fin B.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : ∀ k p, phasedTwist b hα (toSphereThree (T₀ (e (some k)) p)) = toSphereThree (τ k p))
    {ψ : SphereThree → M} {σ : Fin B.numComponents → ℝ × ℂ → M}
    (g : B.IsSurgeryGluing o τ ψ σ) :
    ∃ T S, A.HasTubeFramings T f ∧ A.IsSurgeryGluing o T (ψ ∘ phasedTwist b hα) S ∧
      ∀ q ∉ A.sphereImage, phasedTwist b hα q ∉ B.sphereImage := by
  have hu : ∀ _ : Fin (Link.unlink 1).numComponents, (0 : ℝ) < δ := fun _ => hδ
  let i₀ : Fin (Link.unlink 1).numComponents := ⟨0, Nat.zero_lt_one⟩
  set c := fun p : ℝ × ℂ => circleTube (twistFraming b) (p.1, squeeze δ p.2)
  have gu := (isSurgeryGluing_twist b).shrink hu
  have hclow : ∀ p, ‖(toSphereThree (c p)).wCoord‖ < δ := fun p =>
    (norm_wCoord_circleTube_le _ _).trans_lt (norm_squeeze_lt hδ p.2)
  have hslow : ∀ t z, ‖(phasedSolid b hα (t, squeeze δ z)).wCoord‖ < δ := fun t z =>
    (norm_wCoord_phasedSolid_le b hα _).trans_lt (norm_squeeze_lt hδ z)
  have hne : ∀ k p, (toSphereThree (T₀ (e (some k)) p)).wCoord ≠ 0 := fun k p h => by
    have := hfar k p
    rw [h, norm_zero] at this
    exact lt_asymm hδ this
  have hB : ∀ k p, δ < ‖(toSphereThree (τ k p)).wCoord‖ := fun k p => by
    rw [← hτ, show (phasedTwist b hα _).wCoord = _ from
      congrArg Prod.snd (coords_phasedTwist b hα (hne k p))]
    exact hfar k p
  have hsB : ∀ t z, phasedSolid b hα (t, squeeze δ z) ∉ B.sphereImage := by
    rintro t z ⟨x, hx, hxe⟩
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hx
    have h1 := hB k (s, 0)
    rw [g.tubes.core, hxe] at h1
    exact lt_asymm h1 (hslow t z)
  have hcore : ∀ t, phasedSolid b hα (t, 0) ∉ B.sphereImage := fun t => by
    simpa [squeeze_zero] using hsB t 0
  have hA : ∀ q, q ∈ A.sphereImage ↔
      q.wCoord = 0 ∨ ∃ k t, toSphereThree (T₀ (e (some k)) (t, 0)) = q := fun q => by
    simp only [hT₀.1.core]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨_ | k, rfl⟩ := e.surjective i
      · refine Or.inl ?_
        show toSphereThree _ ∈ {q : SphereThree | q.wCoord = 0}
        rw [← sphereImage_unlink_one]
        exact ⟨_, mem_iUnion.2 ⟨i₀, t, by rw [curve_unlink_one, hnone]⟩, rfl⟩
      · exact Or.inr ⟨k, t, rfl⟩
    · rintro (hq | ⟨k, t, rfl⟩)
      · have hq' : q ∈ (Link.unlink 1).sphereImage := by rwa [sphereImage_unlink_one]
        obtain ⟨x, hx, rfl⟩ := hq'
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        obtain rfl : i = i₀ := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨_, mem_iUnion.2 ⟨e none, t, by rw [hnone, curve_unlink_one]⟩, rfl⟩
      · exact ⟨_, mem_iUnion.2 ⟨e (some k), t, rfl⟩, rfl⟩
  have hkey : ∀ q ∉ A.sphereImage, q.wCoord ≠ 0 ∧ phasedTwist b hα q ∉ B.sphereImage := by
    refine fun q hq => ⟨fun h => hq ((hA q).2 (.inl h)), ?_⟩
    rintro ⟨x, hx, hxe⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    rw [← g.tubes.core k t, ← hτ] at hxe
    exact hq ((hA q).2 (.inr ⟨k, t, injOn_phasedTwist b hα (hne k _)
      (fun h => hq ((hA q).2 (.inl h))) hxe⟩))
  -- the tubes and the new solid tori of the larger link
  let T : Fin A.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i => (e.symm i).elim c fun k => T₀ (e (some k))
  let S : Fin A.numComponents → ℝ × ℂ → M := fun i =>
    (e.symm i).elim (fun p => ψ (phasedSolid b hα (p.1, squeeze δ p.2))) σ
  have hT0 : T (e none) = c := by simp [T]
  have hTk : ∀ k, T (e (some k)) = T₀ (e (some k)) := fun k => by simp [T]
  have hS0 : S (e none) = fun p => ψ (phasedSolid b hα (p.1, squeeze δ p.2)) := by simp [S]
  have hSk : ∀ k, S (e (some k)) = σ k := fun k => by simp [S]
  have htubes : A.IsOpenTubeFamily T :=
    { smooth := fun i => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i
        · rw [hT0]; exact gu.tubes.smooth i₀
        · rw [hTk]; exact hT₀.1.smooth _
      periodic := fun i t z => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i
        · rw [hT0]; exact gu.tubes.periodic i₀ t z
        · rw [hTk]; exact hT₀.1.periodic _ t z
      deriv_bijective := fun i p => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i
        · rw [hT0]; exact gu.tubes.deriv_bijective i₀ p
        · rw [hTk]; exact hT₀.1.deriv_bijective _ p
      eq_imp := fun i j p q hpq => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i <;> obtain ⟨_ | l, rfl⟩ := e.surjective j <;>
          simp only [hT0, hTk] at hpq
        · exact ⟨rfl, (gu.tubes.eq_imp i₀ i₀ p q hpq).2⟩
        · exact absurd (hclow p) (by rw [hpq]; exact (hfar l q).not_gt)
        · exact absurd (hclow q) (by rw [← hpq]; exact (hfar k p).not_gt)
        · exact hT₀.1.eq_imp _ _ p q hpq
      core := fun i t => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i
        · rw [hT0, hnone, ← curve_unlink_one]; exact gu.tubes.core i₀ t
        · rw [hTk]; exact hT₀.1.core _ t }
  refine ⟨T, S, ⟨htubes, fun i => ?_⟩, ?_, fun q hq => (hkey q hq).2⟩
  · obtain ⟨_ | k, rfl⟩ := e.surjective i
    · obtain ⟨hd, hl⟩ :=
        (HasTubeFramings.shrink (f := fun _ => twistFraming b)
          ⟨isOpenTubeFamily_circleTube _, fun i => by
            obtain rfl : i = i₀ := Subsingleton.elim (α := Fin 1) _ _
            rw [curve_unlink_one]
            exact linkingNumber_circleTube (by cases b <;> simp [twistFraming])⟩ hu).2 i₀
      simp only [hT0, hnone, hf, ← curve_unlink_one]
      exact ⟨hd, hl⟩
    · simp only [hTk]
      exact hT₀.2 _
  have hloc : ∀ q ∉ A.sphereImage,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ phasedTwist b hα) q :=
    fun q hq => (isLocalDiffeomorphAt_phasedTwist b hα (hkey q hq).1).comp _ _
      (g.exterior_localDiffeomorph _ (hkey q hq).2)
  refine
    { tubes := htubes
      exterior_localDiffeomorph := hloc
      exterior_injective := fun p hp q hq h =>
        injOn_phasedTwist b hα (hkey p hp).1 (hkey q hq).1
          (g.exterior_injective (hkey p hp).2 (hkey q hq).2 h)
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun i p => ?_
      solid_periodic := fun i t z => ?_
      gluing := fun i t u r hr => ?_
      core_eq_imp := fun i j s t hst => ?_
      core_notMem := fun i t => ?_
      cover := fun x => ?_ }
  · have hx' : toSphereThree x ∉ A.sphereImage := fun h =>
      hx (toSphereThree_injective.mem_set_image.1 h)
    exact isPositiveFrame_differential_single
      (((g.preservesOrientationAt_exterior (hkey _ hx').2 B.isClosed_sphereImage).comp
        (preservesOrientationAt_phasedTwist b hα hN (hkey _ hx').1)
        ((g.exterior_localDiffeomorph _ (hkey _ hx').2).mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_phasedTwist b hα (hkey _ hx').1).mdifferentiableAt (by simp))).comp
        (preservesOrientationAt_toSphereThree x) ((hloc _ hx').mdifferentiableAt (by simp))
        ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
  · obtain ⟨_ | k, rfl⟩ := e.surjective i
    · rw [hS0]
      exact ((isLocalDiffeomorphAt_squeeze hδ p).comp
        (hg := isLocalDiffeomorphAt_phasedSolid b hα _)).comp
          (hg := g.exterior_localDiffeomorph _ (hsB p.1 p.2))
    · rw [hSk]; exact g.solid_localDiffeomorph k p
  · obtain ⟨_ | k, rfl⟩ := e.surjective i
    · simp only [hS0, phasedSolid, twistSolid_add_one]
    · rw [hSk]; exact g.solid_periodic k t z
  · obtain ⟨_ | k, rfl⟩ := e.surjective i
    · simp only [hS0, hT0, Function.comp_apply, phasedSolid, phasedTwist]
      exact congrArg (fun y => ψ (phaseCorrection b hα y)) (gu.gluing i₀ t u r hr)
    · simp only [hSk, hTk, Function.comp_apply]
      rw [g.gluing k t u r hr, hτ]
  · obtain ⟨_ | k, rfl⟩ := e.surjective i <;> obtain ⟨_ | l, rfl⟩ := e.surjective j <;>
      simp only [hS0, hSk, squeeze_zero] at hst
    · exact ⟨rfl, exists_int_of_twistSolid_core_eq
        ((phaseCorrection b hα).injective (g.exterior_injective (hcore s) (hcore t) hst))⟩
    · exact (g.core_notMem l t ⟨_, hcore s, hst⟩).elim
    · exact (g.core_notMem k s ⟨_, hcore t, hst.symm⟩).elim
    · obtain ⟨rfl, hr⟩ := g.core_eq_imp k l s t hst
      exact ⟨rfl, hr⟩
  · obtain ⟨_ | k, rfl⟩ := e.surjective i
    · simp only [hS0, squeeze_zero]
      rintro ⟨q, hq, hqe⟩
      exact twist_ne_twistSolid_core b (hkey q hq).1 t
        ((phaseCorrection b hα).injective (g.exterior_injective (hkey q hq).2 (hcore t) hqe))
    · simp only [hSk]
      rintro ⟨q, hq, hqe⟩
      exact g.core_notMem k t ⟨_, (hkey q hq).2, hqe⟩
  · rcases g.cover x with ⟨p, hp, rfl⟩ | ⟨k, t, rfl⟩
    · obtain ⟨y, rfl⟩ := (phaseCorrection b hα).surjective p
      rcases exists_twist_eq_or_twistSolid_core_eq b y with ⟨q, hq, rfl⟩ | ⟨t, rfl⟩
      · refine Or.inl ⟨q, fun hm => ?_, rfl⟩
        rcases (hA q).1 hm with hm | ⟨k, t, rfl⟩
        · exact hq hm
        · exact hp ⟨_, mem_iUnion.2 ⟨k, t, rfl⟩,
            (congrArg toSphereThree (g.tubes.core k t)).symm.trans (hτ k (t, 0)).symm⟩
      · exact Or.inr ⟨e none, t, by simp [hS0, squeeze_zero, phasedSolid]⟩
    · exact Or.inr ⟨e (some k), t, by rw [hSk]⟩

end Link

end Canon
