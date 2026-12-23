/-
Signed counts of strips for joinings that a biholomorphism carries.
-/
import Canon.Lemmas.FloerApplications.Signs.MemberSign
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckScaling
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.ChangedPaths.Strips
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedData

/-!
# Strips for carried joinings

A biholomorphism of surfaces carries two families of circles and a joining of paths of almost
complex structures to those of another surface, and there are signs of the common points with which
the signs of discs are carried.  Then the numbers of strips agree up to the signs at the ends.

## Main results

* `RefinedNotions.SignedNaturality.HasCarriedSigns.strips_eq`: the numbers of strips.
-/

open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

section Representatives

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'} {Ta Tb : Set X} {Ta' Tb' : Set X'}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}

variable (Φ K K') in
/-- The diffeomorphism `Φ` carries the paths `K t` to the paths `K' t`. -/
def CarriesPaths : Prop :=
  ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : Fin d → ℂ), diffeoDeriv Φ x (K t s x v) =
    K' t s (Φ x) (diffeoDeriv Φ x v)

/-- **The operators of carried representatives** are equal. -/
theorem fieldOperator_pushRep (hi : CarriesPaths Φ K K') (r : StripRep d X) :
    fieldOperator (familyLead (pushRep Φ r) K') (pushRep Φ r).potential =
      fieldOperator (familyLead r K) r.potential := by
  funext ξ p
  by_cases hp : p ∈ strip
  · rw [fieldOperator_apply _ _ ξ hp, fieldOperator_apply _ _ ξ hp]
    refine congrArg (fun v => _ + v + r.potential p (ξ p)) ?_
    show r.coframe p (diffeoDeriv Φ.symm (Φ (r.map p)) (K' p.2 p.1 (Φ (r.map p))
      (diffeoDeriv Φ (r.map p) (r.frame p _)))) = r.coframe p (K p.2 p.1 (r.map p) (r.frame p _))
    rw [← hi p.2 p.1 hp.1]
    exact congrArg (r.coframe p) (diffeoDeriv_symm_diffeoDeriv Φ _ _)
  · rw [fieldOperator_of_notMem _ _ ξ hp, fieldOperator_of_notMem _ _ ξ hp]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- Scaled paths are carried. -/
theorem CarriesPaths.scaled (hi : CarriesPaths Φ K K') (hK : ∀ t, IsTamedPath Ta Tb (K t))
    (hΦ : ∀ (x : X) (v : Fin d → ℂ), diffeoDeriv Φ x (Complex.I • v) =
      Complex.I • diffeoDeriv Φ x v) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    CarriesPaths Φ (fun t => Scaling.scaledPath (fun _ _ => c) (K t))
      fun t => Scaling.scaledPath (fun _ _ => c) (K' t) := fun t s hs x v => by
  obtain ⟨β, hβ, -⟩ := (hK t).exists_form x
  obtain ⟨h₁, h₂⟩ := (hβ s hs).isUnit hc
  exact (scaleToI_comp (T := diffeoDeriv Φ x) ⟨mfderiv_injective Φ x, mfderiv_surjective Φ x⟩
    (hΦ x) (B := Scaling.modelMap (K' t s (Φ x))) (fun v => (hi t s hs x v).symm) h₁ h₂ v).symm

variable {hα : Φ '' Ta = Ta'} {hβ : Φ '' Tb = Tb'}
  {o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X | IsTamedPath Ta Tb J} Ta Tb}
  {o' : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X' | IsTamedPath Ta' Tb' J}
    Ta' Tb'}
  {x y : ↥(Ta ∩ Tb)} {φ : WhitneyClass Ta Tb (x : X) y} {ε : ℤˣ}
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] {T T' : ℝ}
  {F : FramedTori (d := d) Ta Tb} {F' : FramedTori (d := d) Ta' Tb'} {r : StripRep d X}
  {b : StripBorder d}

/-- **The signs of a family of paths.** -/
theorem HasImageRatio.familySign_eq (h : HasImageRatio hα hβ o o' φ ε)
    (hΦ : ∀ (x : X) (v : Fin d → ℂ), diffeoDeriv Φ x (Complex.I • v) =
      Complex.I • diffeoDeriv Φ x v) (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally)
    (hK : IsTamedJoining Ta Tb K T) (hK' : IsTamedJoining Ta' Tb' K' T')
    (hi : CarriesPaths Φ K K') (hr : r.IsOver φ) :
    familySign (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y) o'
      (classImage hα hβ rfl rfl φ) (pushRep Φ r) K' b = ε * familySign o φ r K b := by
  have hC := (hK.tamed 0).complex
  have hC' := (hK'.tamed 0).complex
  obtain ⟨f, hf⟩ := hC.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := hK.exists_transportSign_familyScaling hF hr f b
  have hI : Intertwines Φ (complexPath d X) (complexPath d X') := fun s x v => hΦ x v
  have hf' : f.IsFraming ((pushRep Φ r).operator (complexPath d X')) (stripSections d)
      (stripTargets d) (stripForms d) := by rwa [operator_pushRep hI]
  have hσ' := transportSign_congr (D' := familyScaling (pushRep Φ r) K') (fun c hc u _ =>
    (congrFun (fieldOperator_pushRep (hi.scaled hK.tamed hΦ hc) r) u).symm) hσ
  have hr' := isOver_pushRep hα hβ (rfl : Φ x = _) (rfl : Φ y = _) hr
  rw [Orientation.familySign_eq hC hF hK hr hf hσ,
    Orientation.familySign_eq (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y)
      hC' hF' hK' hr' hf' hσ', h hC hC' hI r hr f hf]
  ring

end Representatives

section Members

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Ta Tb : Set X} {Ta' Tb' : Set X'} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} (hα : Φ '' Ta = Ta') (hβ : Φ '' Tb = Tb')
  {x y : X} {φ : WhitneyClass Ta Tb x y} {u : C(closedBall (0 : ℂ) 1, X)}
  (hi : CarriesPaths Φ K K') (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) fun s t => K t s)
  (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) fun s t => K' t s)

include hi hK hK'

/-- **Strips and their images.** -/
theorem mem_discs_classImage_iff :
    compEquiv Φ u ∈ Continuation.discs K' Ta' Tb' (Φ x) (Φ y) (classImage hα hβ rfl rfl φ) ↔
      u ∈ Continuation.discs K Ta Tb x y φ := by
  constructor
  · intro hu
    obtain ⟨φ₀, h₀⟩ := FurtherProofs.FloerNaturality.exists_image_continuationModuli hK hK' hi
      hα hβ rfl rfl (classImage hα hβ (rfl : Φ x = _) (rfl : Φ y = _) φ)
    obtain ⟨u₀, hu₀, e⟩ := h₀.ge hu
    obtain rfl : u₀ = u := (compEquiv Φ).injective e
    obtain ⟨-, hw', h', -⟩ := id hu
    obtain ⟨-, hw, rfl, -⟩ := id hu₀
    obtain rfl : Quot.mk _ ⟨u₀, hw⟩ = φ := (classImage hα hβ rfl rfl).injective h'
    exact hu₀
  · rintro hu
    have h := conjDisk_mem_continuationModuli
      (FurtherProofs.FloerNaturality.intertwinesConjugateFamily_reflectedFamily hi) hK' hα hβ
      (conjDisk_mem_continuationModuli
        (FurtherProofs.FloerNaturality.intertwinesConjugateFamily_refl _)
        (FurtherProofs.FloerNaturality.isAlmostComplexFamily_reflectedFamily hK) (image_id Tb)
        (image_id Ta) hu)
    obtain ⟨-, hw, rfl, -⟩ := hu
    have e : diskEquiv Φ.toHomeomorph
        (diskEquiv (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞).toHomeomorph u) = compEquiv Φ u :=
      ContinuousMap.ext fun z => by simp [diskEquiv_apply, conjDisk_apply]
    rw [e] at h
    obtain ⟨h₁, h₂, -, h₃⟩ := h
    exact ⟨h₁, h₂, rfl, h₃⟩

/-- **Linearisations are carried.** -/
theorem isMemberRep_pushRep {r : StripRep d X} (hu : u ∈ Continuation.discs K Ta Tb x y φ)
    (h : IsMemberRep K φ u 0 r) :
    IsMemberRep K' (classImage hα hβ rfl rfl φ) (compEquiv Φ u) 0 (pushRep Φ r) where
  isOver := isOver_pushRep hα hβ rfl rfl h.isOver
  map_eq p hp := (congrArg Φ (h.map_eq p hp)).trans
    (congrFun (stripForm_comp (Φ.toHomeomorph : C(X, X')) u) _).symm
  linearization := by
    have h₀ := isFamilyLinearization_conjRep
      (FurtherProofs.FloerNaturality.intertwinesConjugateFamily_refl _)
      (FurtherProofs.FloerNaturality.isAlmostComplexFamily_reflectedFamily hK) hu h.isOver
      (fun p hp => by
        rw [h.map_eq p hp, add_zero, Transverse.diskExtension_stripPoint])
      (by simpa only [add_zero] using h.linearization)
    have h₁ := isFamilyLinearization_conjRep
      (FurtherProofs.FloerNaturality.intertwinesConjugateFamily_reflectedFamily hi) hK'
      (conjDisk_mem_continuationModuli
        (FurtherProofs.FloerNaturality.intertwinesConjugateFamily_refl _)
        (FurtherProofs.FloerNaturality.isAlmostComplexFamily_reflectedFamily hK) (image_id Tb)
        (image_id Ta) hu)
      (isOver_conjRep (Φ := Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) (image_id Tb) (image_id Ta)
        h.isOver) (fun p hp => ?_) h₀
    · rw [← pushRep_eq_conjRep_conjRep] at h₁
      simpa only [add_zero] using h₁
    · show r.map (reflectStrip p) = _
      rw [h.map_eq _ (reflectStrip_mem_strip_iff.2 hp), add_zero,
        ← Transverse.diskExtension_stripPoint, stripPoint_reflectStrip, diskEquiv_apply,
        diskExtension_conjDisk]
      rfl

end Members

section Signs

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Ta Tb : Set X} {Ta' Tb' : Set X'} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} {hα : Φ '' Ta = Ta'} {hβ : Φ '' Tb = Tb'}
  {o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X | IsTamedPath Ta Tb J} Ta Tb}
  {o' : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X' | IsTamedPath Ta' Tb' J}
    Ta' Tb'}
  {x y : ↥(Ta ∩ Tb)} {φ : WhitneyClass Ta Tb (x : X) y} {ε : ℤˣ} {T T' : ℝ}
  {F : FramedTori (d := d) Ta Tb} {F' : FramedTori (d := d) Ta' Tb'} {r : StripRep d X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **The signs of strips.** -/
theorem HasImageRatio.memberSign_eq (h : HasImageRatio hα hβ o o' φ ε)
    (hΦ : ∀ (x : X) (v : Fin d → ℂ), diffeoDeriv Φ x (Complex.I • v) =
      Complex.I • diffeoDeriv Φ x v) (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally)
    (hK : IsTamedJoining Ta Tb K T) (hK' : IsTamedJoining Ta' Tb' K' T')
    (hi : CarriesPaths Φ K K') (hJ' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) fun s t => K' t s)
    (hu : u ∈ Continuation.discs K Ta Tb (x : X) y φ) (hr : IsMemberRep K φ u 0 r)
    (hb : (noBorder d).IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    memberSign (a := intersectionImage hα hβ x) (b := intersectionImage hα hβ y) o' K'
      (classImage hα hβ rfl rfl φ) (compEquiv Φ u) = ε * memberSign o K φ u := by
  have e : (fun t => K (t + 0)) = K := funext fun t => congrArg K (add_zero t)
  have e' : (fun t => K' (t + 0)) = K' := funext fun t => congrArg K' (add_zero t)
  have hr' := isMemberRep_pushRep hα hβ hi hu.1 hJ' hu hr
  rw [FarFloer.Signs.memberSign_eq (hK.tamed 0).complex hF hK hr (by rwa [e]),
    FarFloer.Signs.memberSign_eq (a := intersectionImage hα hβ x)
      (b := intersectionImage hα hβ y) (hK'.tamed 0).complex hF' hK' hr'
      (by rwa [e', fieldOperator_pushRep hi]), e, e']
  exact h.familySign_eq hΦ hF hF' hK hK' hi hr.isOver

end Signs

section Strips

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

/-- The strips of index zero and their images. -/
def CarriesCircles.stripEquiv {d : ℕ} {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Circle → S}
    {a' b' : Fin d → Circle → S'} (ha : CarriesCircles τ a a') (hb : CarriesCircles τ b b')
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hi : CarriesPaths (realDiffeomorph (Transport.symMap τ)) K K')
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) fun s t => K t s)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) fun s t => K' t s) (x y : Gen a b) :
    Strip a b K x y ≃ Strip a' b' K' (ha.gen hb x) (ha.gen hb y) :=
  Equiv.sigmaCongr ((ha.cls hb x y).subtypeEquiv fun φ => by
    obtain ⟨π, h⟩ := ha
    obtain ⟨ρ, h'⟩ := hb
    exact (Transport.isMaslovIndex_classMap_iff h h' φ 0).symm)
    fun φ => (compEquiv (realDiffeomorph (Transport.symMap τ))).subtypeEquiv fun u =>
      (mem_discs_classImage_iff ha.image_torus hb.image_torus hi hK hK').symm

/-- **The numbers of strips** are carried with the signs. -/
theorem HasCarriedSigns.strips_eq {d d' : ℕ} {a b : Fin d → Circle → S}
    {a' b' : Fin d' → Circle → S'} {χ : ClassCharacter S d} {χ' : ClassCharacter S' d'}
    {h : S → S'} {ε : Gen a b → ℤˣ}
    (H : HasCarriedSigns h a b χ ε a' b' χ')
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')} {T T' : ℝ}
    (hK : IsTamedJoining (torus (range ∘ a)) (torus (range ∘ b)) K T)
    (hK' : IsTamedJoining (torus (range ∘ a')) (torus (range ∘ b')) K' T')
    (hJ : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) fun s t => K t s)
    (hJ' : IsAlmostComplexFamily 𝓘(ℝ, Fin d' → ℂ) fun s t => K' t s)
    (hi : ∀ t, IntertwinesPaths h (K t) (K' t)) {x y : Gen a b} {x' y' : Gen a' b'}
    (hx : Carries h x.1 x'.1) (hy : Carries h y.1 y'.1) {w : S} {w' : S'} (hw : h w = w')
    (hreg : ∀ t : Strip a b K x y, IsClassMultiplicity (range ∘ a) (range ∘ b) w t.1.1 0 →
      ∃ r, IsMemberRep K t.1.1 t.2.1 0 r ∧ (noBorder d).IsFraming
        (fieldOperator (familyLead r K) r.potential) (stripSections d) (stripTargets d)
          (stripForms d)) :
    strips χ' K' w' x' y' = ε x * ε y * strips χ K w x y := by
  obtain @⟨a', b', χ', τ, rfl, H₁, H₂, hα, hβ, hε⟩ := H
  subst hw
  have hcar : ∀ q q', Carries τ q q' → q' = Transport.symMap (d := d) τ q := fun q q' hq =>
    ((Conjugation.carries_iff_eq τ.toHomeomorph q q').1 hq).symm
  obtain rfl : x' = hα.gen hβ x := Subtype.ext (hcar _ _ hx)
  obtain rfl : y' = hα.gen hβ y := Subtype.ext (hcar _ _ hy)
  have hi' : CarriesPaths (realDiffeomorph (Transport.symMap τ)) K K' := fun t => by
    obtain ⟨F, hF, hFJ⟩ := hi t
    obtain rfl : F = Transport.symMap (d := d) τ := funext fun q => hcar q _ (hF q)
    exact hFJ
  obtain ⟨F, hF⟩ := exists_framedTori H₁.1.1 H₁.2.1.1 H₁.2.2 H₁.1.2 H₁.2.1.2
  obtain ⟨F', hF'⟩ := exists_framedTori H₂.1.1 H₂.2.1.1 H₂.2.2 H₂.1.2 H₂.2.1.2
  rw [← Units.val_mul, strips, strips, dif_pos H₁, dif_pos H₂]
  have key : ∀ t : {t : Strip a b K x y // IsClassMultiplicity (range ∘ a) (range ∘ b) w t.1.1 0},
      χ'.disc (hα.cls hβ x y t.1.1.1) * memberSign (a := hα.gen hβ x) (b := hα.gen hβ y)
          (discOrientation H₂.1 H₂.2.1 H₂.2.2) K' (hα.cls hβ x y t.1.1.1)
            (compEquiv (realDiffeomorph (Transport.symMap τ)) t.1.2.1) =
        (ε x * ε y : ℤˣ) * (χ.disc t.1.1.1 * memberSign (a := x) (b := y)
          (discOrientation H₁.1 H₁.2.1 H₁.2.2) K t.1.1.1 t.1.2.1) := fun t => by
    obtain ⟨r, hr, hb⟩ := hreg t.1 t.2
    have e := (hε t.1.1.1).memberSign_eq (fun q v => intertwines_smul_I (Transport.symMap τ) 0 q v)
      hF hF' hK hK' hi' hJ' t.1.2.2 hr hb
    refine (congrArg (_ * ·) e).trans ?_
    have alg : ∀ (p q r : ℤˣ) (z : ℤ), (r : ℤ) * ((p * (q * r) : ℤˣ) * z) = p * (q * z) :=
      fun p q r z => by
        push_cast
        linear_combination p * q * z * Int.units_coe_mul_self r
    exact alg _ _ _ _
  refine levelCount_eq_mul (hα.stripEquiv hβ hi' hJ hJ' x y) _ (fun t ht => key ⟨t, ht⟩) fun t => ?_
  obtain ⟨π, h⟩ := hα
  obtain ⟨ρ, h'⟩ := hβ
  exact Transport.isClassMultiplicity_classMap_iff h h' w t.1.1 0

end Strips

end RefinedNotions.SignedNaturality
