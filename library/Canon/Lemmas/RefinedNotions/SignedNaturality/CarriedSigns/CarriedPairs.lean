/-
Signs of the generators of two pairs of families of circles that are carried to each other.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenPiece
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.ImageRatios
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter

/-!
# Carried signs

A biholomorphism of surfaces carries two families of circles to two others, where the order, the
directions and the parameters of the circles may change.  Then the absolute orientations of discs
are carried up to signs of the ends, and so are those multiplied by characters of classes.  These
signs of the generators are unique up to signs that are constant on the generators joined by discs.

## Main definitions

* `RefinedNotions.SignedNaturality.CarriesCircles`: the circles are carried as sets.
* `RefinedNotions.SignedNaturality.HasCarriedSigns`: the signs of the generators.

## Main results

* `RefinedNotions.SignedNaturality.HasCarriedSigns.mul_eq_mul`: uniqueness.
* `RefinedNotions.SignedNaturality.HasCarriedSigns.comp`: composites.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  [TopologicalSpace S''] [ChartedSpace ℂ S''] [RiemannSurface S''] [Nonempty S'']

section Circles

variable {d : ℕ} {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Circle → S} {a' b' : Fin d → Circle → S'}

variable (τ a a') in
/-- The biholomorphism `τ` carries the circles `a`, in some order, to the circles `a'`. -/
def CarriesCircles : Prop :=
  ∃ π : Equiv.Perm (Fin d), ∀ k, range (a' k) = τ '' range (a (π k))

/-- The torus is carried to the torus. -/
theorem CarriesCircles.image_torus (h : CarriesCircles τ a a') :
    realDiffeomorph (Transport.symMap (d := d) τ) '' torus (range ∘ a) = torus (range ∘ a') := by
  obtain ⟨π, h⟩ := h
  exact (mapsTo_iff_image_subset.1 (Transport.mapsTo_symMap h)).antisymm fun x hx =>
    ⟨_, Transport.mapsTo_symMap_symm h hx, (Transport.symMap τ).apply_symm_apply x⟩

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] [RiemannSurface S'']
  [Nonempty S''] in
/-- Circles that are carried twice. -/
theorem CarriesCircles.trans {τ' : S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S''} {a'' : Fin d → Circle → S''}
    (h : CarriesCircles τ a a') (h' : CarriesCircles τ' a' a'') :
    CarriesCircles (τ.trans τ') a a'' := by
  obtain ⟨π, h⟩ := h
  obtain ⟨π', h'⟩ := h'
  exact ⟨π'.trans π, fun k => (h' k).trans ((congrArg _ (h _)).trans (image_image _ _ _))⟩

variable (ha : CarriesCircles τ a a') (hb : CarriesCircles τ b b')

/-- The common points of the tori are carried. -/
def CarriesCircles.gen : Gen a b ≃ Gen a' b' :=
  intersectionImage ha.image_torus hb.image_torus

/-- The classes of discs are carried. -/
def CarriesCircles.cls (x y : Gen a b) : Cls a b x y ≃ Cls a' b' (ha.gen hb x) (ha.gen hb y) :=
  classImage ha.image_torus hb.image_torus rfl rfl

end Circles

section Paths

variable {d : ℕ} {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {Ta Tb : Set (SymmetricProductSpace S d)}
  {Ta' Tb' : Set (SymmetricProductSpace S' d)}

/-- Tamed paths are pulled back along biholomorphisms of the surfaces. -/
theorem isTamedPath_pullbackPath
    (hα : realDiffeomorph (Transport.symMap (d := d) τ) '' Ta = Ta')
    (hβ : realDiffeomorph (Transport.symMap (d := d) τ) '' Tb = Tb')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ : IsTamedPath Ta' Tb' J) :
    IsTamedPath Ta Tb (pullbackPath (realDiffeomorph (Transport.symMap τ)) J) := by
  have h := intertwines_pullbackPath (realDiffeomorph (Transport.symMap (d := d) τ)) J
  exact isTamedPath_of_intertwines
    (Φ := (realDiffeomorph (Transport.symMap τ)).toHomeomorph.toOpenPartialHomeomorph)
    ((Transport.symMap τ).mdifferentiable (by simp)).mdifferentiableOn
    (mapsTo_iff_image_subset.2 hα.le) (mapsTo_iff_image_subset.2 hβ.le) (fun s p _ v => h s p v)
    ((isAlmostComplexPath_iff h).1 hJ.1) hJ rfl
    (realDiffeomorph (Transport.symMap τ)).contMDiff.contMDiffOn
    (realDiffeomorph (Transport.symMap τ)).symm.contMDiff.contMDiffOn

end Paths

/-- The map `h` of surfaces is a biholomorphism that carries the circles of `a` and `b`, in any
order, to those of `a'` and `b'`.  Over each class of discs the absolute orientation, multiplied by
the character `χ`, is carried to the one multiplied by `χ'`, up to the signs `ε` of the ends. -/
inductive HasCarriedSigns (h : S → S') {d : ℕ} (a b : Fin d → Circle → S) (χ : ClassCharacter S d)
    (ε : Gen a b → ℤˣ) : ∀ {d' : ℕ} (_ _ : Fin d' → Circle → S'), ClassCharacter S' d' → Prop
  | intro {a' b' : Fin d → Circle → S'} {χ' : ClassCharacter S' d} (τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
      (hτ : ⇑τ = h) (H : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b)
      (H' : IsSmoothFamily a' ∧ IsSmoothFamily b' ∧ Crosses a' b')
      (ha : CarriesCircles τ a a') (hb : CarriesCircles τ b b')
      (hε : ∀ ⦃x y : Gen a b⦄ (φ : Cls a b x y), HasImageRatio ha.image_torus hb.image_torus
        (discOrientation H.1 H.2.1 H.2.2) (discOrientation H'.1 H'.2.1 H'.2.2) φ
          (ε x * ε y * (χ.disc φ * χ'.disc (ha.cls hb x y φ)))) :
      HasCarriedSigns h a b χ ε a' b' χ'

namespace HasCarriedSigns

variable {d d' d'' : ℕ} {a b : Fin d → Circle → S} {a' b' : Fin d' → Circle → S'}
  {a'' b'' : Fin d'' → Circle → S''} {χ : ClassCharacter S d} {χ' : ClassCharacter S' d'}
  {χ'' : ClassCharacter S'' d''} {h : S → S'} {h' : S' → S''} {ε ε₁ : Gen a b → ℤˣ}
  {ε' : Gen a' b' → ℤˣ}

/-- **The common points are carried.** -/
theorem exists_equiv (H : HasCarriedSigns h a b χ ε a' b' χ') :
    ∃ e : Gen a b ≃ Gen a' b', ∀ x y, Carries h x.1 y.1 ↔ e x = y := by
  obtain @⟨a', b', χ', τ, rfl, -, -, hα, hβ, -⟩ := H
  exact ⟨hα.gen hβ, fun x y => (Conjugation.carries_iff_eq τ.toHomeomorph _ _).trans
    (Subtype.ext_iff (a1 := hα.gen hβ x)).symm⟩

/-- Two characters differ on discs by the signs with which they are carried to one character. -/
theorem disc_eq {χ₁ : ClassCharacter S d} (H : HasCarriedSigns h a b χ ε a' b' χ')
    (H₁ : HasCarriedSigns h a b χ₁ ε₁ a' b' χ')
    {J : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
    (hJ : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J) {x y : Gen a b}
    (φ : Cls a b x y) : χ₁.disc φ = ε x * ε₁ x * (ε y * ε₁ y) * χ.disc φ := by
  obtain ⟨τ, hτ, ⟨ha, hb, hab⟩, H', hα, hβ, hε⟩ := H
  obtain ⟨τ₁, hτ₁, _, _, _, _, hε₁⟩ := H₁
  obtain rfl : τ = τ₁ := DFunLike.coe_injective (hτ.trans hτ₁.symm)
  obtain ⟨F, hF⟩ := exists_framedTori ha.1 hb.1 hab ha.2 hb.2
  have hJ₁ := isTamedPath_pullbackPath hα.image_torus hβ.image_torus hJ
  have e := (hε φ).unique (hε₁ φ) hF (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2) hJ₁ hJ
    (intertwines_pullbackPath _ J)
  have alg : ∀ p q r s t u v : ℤˣ, p * q * (t * v) = r * s * (u * v) → u = p * r * (q * s) * t := by
    decide
  exact alg _ _ _ _ _ _ _ e

/-- **The signs are unique** up to one sign for the generators that are joined by discs. -/
theorem mul_eq_mul (H : HasCarriedSigns h a b χ ε a' b' χ')
    (H₁ : HasCarriedSigns h a b χ ε₁ a' b' χ')
    {J : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
    (hJ : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J) {x y : Gen a b}
    (φ : Cls a b x y) : ε x * ε₁ x = ε y * ε₁ y :=
  (by decide : ∀ p q r : ℤˣ, r = p * q * r → p = q) _ _ _ (H.disc_eq H₁ hJ φ)

/-- **Composites.** -/
theorem comp {g : Gen a b → Gen a' b'} (hg : ∀ x, Carries h x.1 (g x).1)
    (H : HasCarriedSigns h a b χ ε a' b' χ') (H' : HasCarriedSigns h' a' b' χ' ε' a'' b'' χ'') :
    HasCarriedSigns (h' ∘ h) a b χ (fun x => ε x * ε' (g x)) a'' b'' χ'' := by
  obtain @⟨a', b', χ', τ, rfl, H₁, H₂, hα, hβ, hε⟩ := H
  obtain @⟨a'', b'', χ'', τ', rfl, _, H₃, hα', hβ', hε'⟩ := H'
  refine ⟨τ.trans τ', rfl, H₁, H₃, hα.trans hα', hβ.trans hβ', fun x y φ => ?_⟩
  have hg' : ∀ x, g x = hα.gen hβ x := fun x =>
    Subtype.ext ((Conjugation.carries_iff_eq τ.toHomeomorph _ _).1 (hg x)).symm
  have key : ∀ Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S'' d, Φ = realDiffeomorph (Transport.symMap (τ.trans τ')) →
      ∀ h₁ h₂ ε, HasImageRatio (Φ := Φ) h₁ h₂ (discOrientation H₁.1 H₁.2.1 H₁.2.2)
        (discOrientation H₃.1 H₃.2.1 H₃.2.2) φ (ε * (χ.disc φ * χ''.disc
          (x := intersectionImage h₁ h₂ x) (x' := intersectionImage h₁ h₂ y)
          (classImage h₁ h₂ rfl rfl φ))) →
      HasImageRatio (hα.trans hα').image_torus (hβ.trans hβ').image_torus
        (discOrientation H₁.1 H₁.2.1 H₁.2.2) (discOrientation H₃.1 H₃.2.1 H₃.2.2) φ
          (ε * (χ.disc φ * χ''.disc ((hα.trans hα').cls (hβ.trans hβ') x y φ))) := by
    rintro _ rfl _ _ ε h
    exact h
  have e : (realDiffeomorph (Transport.symMap (d := d) τ)).trans
      (realDiffeomorph (Transport.symMap τ')) = realDiffeomorph (Transport.symMap (τ.trans τ')) :=
    Diffeomorph.ext fun q => SymmetricProductSpace.map_map _ _ _
  have him : ∀ {T : Set (SymmetricProductSpace S d)} {T' : Set (SymmetricProductSpace S' d)}
      {T'' : Set (SymmetricProductSpace S'' d)},
      realDiffeomorph (Transport.symMap (d := d) τ) '' T = T' →
      realDiffeomorph (Transport.symMap (d := d) τ') '' T' = T'' →
      (realDiffeomorph (Transport.symMap (d := d) τ)).trans
        (realDiffeomorph (Transport.symMap τ')) '' T = T'' := by
    rintro T _ _ rfl rfl
    exact image_comp (realDiffeomorph (Transport.symMap τ')) _ T
  have h₁ := him hα.image_torus hα'.image_torus
  have h₂ := him hβ.image_torus hβ'.image_torus
  refine key _ e h₁ h₂ _ ?_
  have h3 := (hε φ).trans (hε' (hα.cls hβ x y φ)) (fun J hJ =>
    ⟨_, isTamedPath_pullbackPath hα'.image_torus hβ'.image_torus hJ,
      intertwines_pullbackPath _ J⟩) h₁ h₂
  have alg : ∀ p q r s t u v w : ℤˣ, w = v →
      p * r * (q * s) * (t * w) = p * q * (t * u) * (r * s * (u * v)) := by
    rintro p q r s t u _ v rfl
    revert p q r s t u v
    decide
  rw [hg', hg']
  convert h3 using 1
  refine alg _ _ _ _ _ _ _ _ (congrArg _ ?_)
  induction φ using Quot.ind
  rfl

end HasCarriedSigns

end RefinedNotions.SignedNaturality
