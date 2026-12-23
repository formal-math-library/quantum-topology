/-
Images of systems of orientations with the absolute signs.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.CarriedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.AbsoluteSystems

/-!
# Images of systems with the absolute signs

A biholomorphism of surfaces carries two families of circles to two others, and a system of
orientations of discs to its image.  Then the system has the absolute signs, up to signs of the
generators and a character of classes, exactly when its image does.  It is enough to compare one
pair of paths of almost complex structures when any two paths of a system are joined.

## Main definitions

* `RefinedNotions.SignedNaturality.AreJoinedPaths`: any two paths are joined.

## Main results

* `RefinedNotions.SignedNaturality.HasCarriedSigns.hasAbsoluteSigns_iff`,
  `RefinedNotions.SignedNaturality.HasCarriedSigns.exists_hasAbsoluteSigns_iff`: images of systems.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FarFloer.ContactIndependence FloerAnalysis
open FloerAnalysis.Orientation
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Any two paths of almost complex structures in `𝒥` are joined in `𝒥`. -/
def AreJoinedPaths {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)) : Prop :=
  ∀ J₀ ∈ 𝒥, ∀ J₁ ∈ 𝒥, ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M,
    (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {a b : Fin d → Circle → S} {ha : IsSmoothFamily a} {hb : IsSmoothFamily b} {hab : Crosses a b}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))} {χ : ClassCharacter S d}
  {G : Set (Gen a b)} {ε : Gen a b → ℤˣ}

/-- The ratio of a system to the absolute one over a class. -/
theorem exists_absoluteRatio (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b)
    (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)))
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) (hj : AreJoinedPaths 𝒥)
    {x y : Gen a b} (φ : Cls a b x y) :
    ∃ δ : ℤˣ, HasSignRatio (restrictPaths (discOrientation ha hb hab) h𝒥) o φ δ := by
  obtain ⟨F, hF⟩ := exists_framedTori ha.1 hb.1 hab ha.2 hb.2
  exact exists_hasSignRatio (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2)
    (hasTransports_of_tamed hF h𝒥) (fun J hJ => (h𝒥 J hJ).1) hj _ _ φ

/-- **Images of systems with the absolute signs** are such systems, and conversely. -/
theorem HasCarriedSigns.hasAbsoluteSigns_iff {a' b' : Fin d' → Circle → S'}
    {χ' : ClassCharacter S' d'} {h : S → S'} {η : Gen a b → ℤˣ}
    (H : HasCarriedSigns h a b χ η a' b' χ') {ha' : IsSmoothFamily a'} {hb' : IsSmoothFamily b'}
    {hab' : Crosses a' b'}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    {o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b'))}
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯
      SymmetricProductSpace S' d'} (hΦ : ∀ x, Carries h x (Φ x))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
    (hi : IsImageOrientation Φ J J' o o')
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) (hj : AreJoinedPaths 𝒥)
    (h𝒥' : ∀ J ∈ 𝒥', IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J)
    (hj' : AreJoinedPaths 𝒥') {G' : Set (Gen a' b')} {ε' : Gen a' b' → ℤˣ}
    (hG : ∀ x x', Carries h x.1 x'.1 → (x ∈ G ↔ x' ∈ G') ∧ ε' x' = η x * ε x) :
    HasAbsoluteSigns ha hb hab o χ G ε ↔ HasAbsoluteSigns ha' hb' hab' o' χ' G' ε' := by
  obtain @⟨a', b', χ', τ, rfl, H₁, H₂, hα, hβ, hε⟩ := H
  have hcar : ∀ q q', Carries τ q q' ↔ q' = Transport.symMap (d := d) τ q := fun q q' =>
    (Conjugation.carries_iff_eq τ.toHomeomorph q q').trans eq_comm
  obtain rfl : Φ = realDiffeomorph (Transport.symMap (d := d) τ) :=
    Diffeomorph.ext fun q => (hcar q _).1 (hΦ q)
  have hK : EqOn (pullbackPath (realDiffeomorph (Transport.symMap τ)) J') J (Icc 0 1) :=
    fun s hs => funext fun q => ContinuousLinearMap.ext fun v => mfderiv_injective _ q
      ((intertwines_pullbackPath _ J' s q v).trans (hi.intertwines s hs q v).symm)
  have hJ := h𝒥 J hi.mem
  have hJ' := h𝒥' J' hi.mem'
  have hK' := isTamedPath_congr hK.symm hJ
  obtain ⟨F, hF⟩ := exists_framedTori ha.1 hb.1 hab ha.2 hb.2
  -- the two ratios over a class and its image
  have key : ∀ {x y : Gen a b} (φ : Cls a b x y) {δ δ' : ℤˣ},
      HasSignRatio (restrictPaths (discOrientation ha hb hab) h𝒥) o φ δ →
      HasSignRatio (restrictPaths (discOrientation ha' hb' hab') h𝒥') o' (hα.cls hβ x y φ) δ' →
      δ = δ' * (η x * η y * (χ.disc φ * χ'.disc (hα.cls hβ x y φ))) := fun {x y} φ δ δ' hδ hδ' => by
    obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static
      (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2) hF x.2 y.2 φ 0
    obtain ⟨β, hb⟩ := hJ.exists_framing hF hr
    have hr' := isOver_pushRep hα.image_torus hβ.image_torus rfl rfl hr
    have hop := operator_imageRep hi.intertwines r
    have e₁ := hi.sign_eq (x' := hα.gen hβ x) (y' := hα.gen hβ y) φ _ r β hr hr' hb
    have e₂ := hδ J r hi.mem hr β hb
    have e₃ := hδ' J' (pushRep _ r) hi.mem' hr' β (hop.symm ▸ hb)
    have e₄ := hε φ hK' hJ' (intertwines_pullbackPath _ J') r hr β
      ((operator_congr_path hK r).symm ▸ hb)
    have e₅ := sign_congr_path (discOrientation H₁.1 H₁.2.1 H₁.2.2) hK.symm hJ hK' hr hb
    have e := (congrArg (_ * ·) (e₄.trans (congrArg (_ * ·) e₅))).symm.trans
      (e₃.symm.trans (e₁.trans e₂))
    rw [← mul_assoc, ← Units.val_mul] at e
    have h0 := (discOrientation H₁.1 H₁.2.1 H₁.2.2).sign_eq_one_or φ J r β hJ hr hb
    exact (Units.ext (mul_right_cancel₀ (by rcases h0 with h0 | h0 <;> simp [h0]) e)).symm
  have hG' : ∀ x, (x ∈ G ↔ hα.gen hβ x ∈ G') ∧ ε' (hα.gen hβ x) = η x * ε x := fun x =>
    hG x _ ((hcar _ _).2 rfl)
  refine ⟨fun ho x' hx y' hy φ' J₁ hJ₁ r β hr hβ₁ => ?_,
    fun ho x hx y hy φ J₁ hJ₁ r β hr hβ₁ => ?_⟩
  · obtain ⟨x, rfl⟩ := (hα.gen hβ).surjective x'
    obtain ⟨y, rfl⟩ := (hα.gen hβ).surjective y'
    obtain ⟨φ, rfl⟩ := (hα.cls hβ x y).surjective φ'
    obtain ⟨δ, hδ⟩ := exists_absoluteRatio ha' hb' hab' o' h𝒥' hj' (hα.cls hβ x y φ)
    have e := key φ (fun J r hJ hr β hβ =>
      ho x ((hG' x).1.2 hx) y ((hG' y).1.2 hy) φ J hJ r β hr hβ) hδ
    refine (hδ J₁ r hJ₁ hr β hβ₁).trans (congrArg (fun u : ℤˣ => (u : ℤ) * _) ?_)
    rw [(hG' x).2, (hG' y).2]
    exact (by decide : ∀ p q u v c c' δ : ℤˣ, p * q * c = δ * (u * v * (c * c')) →
      δ = u * p * (v * q) * c') _ _ _ _ _ _ _ e
  · obtain ⟨δ, hδ⟩ := exists_absoluteRatio ha hb hab o h𝒥 hj φ
    have e := key φ hδ fun J r hJ hr β hβ =>
      ho _ ((hG' x).1.1 hx) _ ((hG' y).1.1 hy) _ J hJ r β hr hβ
    refine (hδ J₁ r hJ₁ hr β hβ₁).trans (congrArg (fun u : ℤˣ => (u : ℤ) * _) (e.trans ?_))
    rw [(hG' x).2, (hG' y).2]
    exact (by decide : ∀ p q u v c c' : ℤˣ, u * p * (v * q) * c' * (u * v * (c * c')) = p * q * c)
      _ _ _ _ _ _

/-- **Images of systems with the absolute signs**, up to signs of the generators. -/
theorem HasCarriedSigns.exists_hasAbsoluteSigns_iff {a' b' : Fin d' → Circle → S'}
    {χ' : ClassCharacter S' d'} {h : S → S'} {η : Gen a b → ℤˣ}
    (H : HasCarriedSigns h a b χ η a' b' χ') {ha' : IsSmoothFamily a'} {hb' : IsSmoothFamily b'}
    {hab' : Crosses a' b'}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    {o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b'))}
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯
      SymmetricProductSpace S' d'} (hΦ : ∀ x, Carries h x (Φ x))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
    (hi : IsImageOrientation Φ J J' o o')
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) (hj : AreJoinedPaths 𝒥)
    (h𝒥' : ∀ J ∈ 𝒥', IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J)
    (hj' : AreJoinedPaths 𝒥') {G' : Set (Gen a' b')}
    (hG : ∀ x x', Carries h x.1 x'.1 → (x ∈ G ↔ x' ∈ G')) :
    (∃ ε, HasAbsoluteSigns ha hb hab o χ G ε) ↔
      ∃ ε', HasAbsoluteSigns ha' hb' hab' o' χ' G' ε' := by
  obtain ⟨g, hg⟩ := H.exists_equiv
  refine ⟨fun ⟨ε, ho⟩ => ⟨fun x' => η (g.symm x') * ε (g.symm x'),
    (H.hasAbsoluteSigns_iff hΦ hi h𝒥 hj h𝒥' hj' fun x x' hx => ⟨hG x x' hx, ?_⟩).1 ho⟩,
    fun ⟨ε', ho⟩ => ⟨fun x => η x * ε' (g x),
      (H.hasAbsoluteSigns_iff hΦ hi h𝒥 hj h𝒥' hj' fun x x' hx => ⟨hG x x' hx, ?_⟩).2 ho⟩⟩
  · rw [← (hg x x').1 hx, g.symm_apply_apply]
  · rw [(hg x x').1 hx, ← mul_assoc, Int.units_mul_self, one_mul]

end RefinedNotions.SignedNaturality

end
