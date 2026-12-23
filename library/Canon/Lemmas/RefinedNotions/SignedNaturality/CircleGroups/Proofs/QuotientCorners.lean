/-
Morphisms by hat tops that are monomorphisms since they are so in a quotient.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.CarriedComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms

/-!
# Hat tops over a quotient

The points of three families of circles are carried to those of three other families, and the signed
numbers of triangles are the same up to signs of the corners.  If the carried points of the last
pair make a quotient of its complex, then the morphism of a hat top in the second corner is a
monomorphism as soon as it is one for the first three families.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.HasMonoUpperHom`: the morphism of a hat top is a
  monomorphism.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.hasMonoUpperHom`: the statement.
-/

open CategoryTheory Function HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N N' : ℕ} {D : MultiDiagram N} {D' : MultiDiagram N'} {σ : SignRule D.Surface D.d}
  {σ' : SignRule D'.Surface D'.d} {m : Fin D.k} {m' : Fin D'.k} {K : D.FamilyOn} {L : D'.FamilyOn}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {i j l : Fin N} {i' j' l' : Fin N'} {J : Fin N → Fin N → D.PathOn}
  {J' : Fin N' → Fin N' → D'.PathOn} {Δ : MultiAnalyticData D} {Δ' : MultiAnalyticData D'} {κ : ℤˣ}

/-- The morphism of a hat top in the second corner is a monomorphism. -/
def HasMonoUpperHom (σ : SignRule D.Surface D.d) (Δ : MultiAnalyticData D) (m : Fin D.k)
    (hjl : j ≠ l) (S₁ : Set (D.Generator i j)) (S₃ : Set (D.Generator i l)) (P R : D.PathOn) :
    Prop :=
  ∃ φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₃).group,
    σ.IsUpperHom Δ m hjl P R φ ∧ Mono φ

/-- **Carried triangles to a quotient**: the morphism of a hat top is a monomorphism if it is one
for the first three families. -/
theorem hasMonoUpperHom (hσ : σ.IsLawful m) (hσ' : σ'.IsLawful m') {S₁ : Set (D.Generator i j)}
    {S₃ : Set (D.Generator i l)} {S₁' : Set (D'.Generator i' j')} {S₃' : Set (D'.Generator i' l')}
    (H : IsUpperCorner D m S₁ S₃) (H' : IsUpperCorner D' m' S₁' S₃')
    (h₁ : Δ.IsRegularPath 3 i j H.product.ne.1 (J i j))
    (h₂ : Δ.IsRegularPath 3 j l H.product.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.product.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (h₁' : Δ'.IsRegularPath 3 i' j' H'.product.ne.1 (J' i' j'))
    (h₂' : Δ'.IsRegularPath 3 j' l' H'.product.ne.2.1 (J' j' l'))
    (h₃' : Δ'.IsRegularPath 3 i' l' H'.product.ne.2.2 (J' i' l'))
    (hL : Δ'.IsRegularFamily 3 J' i' j' l' L) {ι₁ : S₁ → S₁'}
    {ι₂ : torsionGenerators D m j l → torsionGenerators D' m' j' l'} {ι₃ : S₃ → S₃'}
    {ε₁ : S₁ → ℤˣ} {ε₂ : torsionGenerators D m j l → ℤˣ} {ε₃ : S₃ → ℤˣ}
    (h : ∀ x y v, σ'.triangles m' L (ι₁ x).1 (ι₂ y).1 (ι₃ v).1 =
      κ * (ε₁ x * ε₂ y * ε₃ v) * σ.triangles m K x.1 y.1 v.1)
    (k₁ : (σ.pathComplex m (J i j) S₁).IsCarriedBy (σ'.pathComplex m' (J' i' j') S₁') ι₁ ε₁)
    (hι₁ : Surjective ι₁) {hι₃ : Injective ι₃}
    (k₃ : (σ'.pathComplex m' (J' i' l') S₃').IsMap (σ.pathComplex m (J i l) S₃)
      (ClassComplex.partChains hι₃ ε₃)) {θ : torsionGenerators D m j l →₀ ℤ}
    (hθ : σ.IsHatTop m (J j l) θ) (hθ' : σ'.IsHatTop m' (J' j' l') (signedChains ι₂ ε₂ θ))
    (hmono : ∀ φ : (σ.pathComplex m (J i j) S₁).group ⟶ (σ.pathComplex m (J i l) S₃).group,
      σ.IsUpperHom Δ m H.product.ne.2.1 (J i j) (J i l) φ → Mono φ) :
    σ'.HasMonoUpperHom Δ' m' H'.product.ne.2.1 S₁' S₃' (J' i' j') (J' i' l') := by
  have : Finite (D.Generator i l) := (D.pair i l H.product.ne.2.2).finite_generator
  have : Finite (D'.Generator i' l') := (D'.pair i' l' H'.product.ne.2.2).finite_generator
  have f := hσ.isMap_upperMap H h₁ h₂ h₃ hK hθ.hasOneTorsionClass hθ.map_eq_zero
  have f' := hσ'.isMap_upperMap H' h₁' h₂' h₃' hL hθ'.hasOneTorsionClass hθ'.map_eq_zero
  have := hmono _ ⟨J j l, K, θ, f, h₂, isRegularFamily_congr
    (trianglePaths_fst _ _ _ H.product.ne.2.1).symm (trianglePaths_snd _ _ _ H.product.ne.1).symm
      (trianglePaths_top _ _ _).symm hK, hθ, rfl⟩
  have := k₁.isIso_hom hι₁
  refine ⟨_, ⟨J' j' l', L, _, f', h₂', isRegularFamily_congr
    (trianglePaths_fst _ _ _ H'.product.ne.2.1).symm (trianglePaths_snd _ _ _ H'.product.ne.1).symm
      (trianglePaths_top _ _ _).symm hL, hθ', rfl⟩, ?_⟩
  have key : (ClassComplex.hom _ k₁.isMap ≫ ClassComplex.hom _ f') ≫ ClassComplex.hom _ k₃ =
      ClassComplex.hom _ f := by
    refine (congrArg (· ≫ _) (ClassComplex.hom_comp k₁.isMap f')).trans ((ClassComplex.hom_comp
      (f'.comp k₁.isMap) k₃).trans (ClassComplex.hom_eq_of_sub_mem_range κ fun s _ =>
        ⟨0, (map_zero _).trans (sub_eq_zero.2 (Finsupp.ext fun v => ?_)).symm⟩))
    have e := productMap_signedChains_apply (c' := fun (x : S₁')
      (y : torsionGenerators D' m' j' l') (v : S₃') => σ'.triangles m' L x.1 y.1 v.1) h s θ v
    refine Eq.trans ?_ (congrArg (fun r : ℤ => (κ : ℤ) * r)
      ((ClassComplex.partChains_apply hι₃ ε₃ _ v).trans (congrArg (_ * ·) e))).symm
    change σ.upperMap m K S₁ S₃ θ s v = κ * (ε₃ v * (κ * ε₃ v * σ.upperMap m K S₁ S₃ θ s v))
    linear_combination -σ.upperMap m K S₁ S₃ θ s v * (ε₃ v * ε₃ v * Int.units_coe_mul_self κ +
      Int.units_coe_mul_self (ε₃ v))
  have h1 := mono_of_mono_fac key
  have h2 := mono_comp (inv (ClassComplex.hom _ k₁.isMap))
    (ClassComplex.hom _ k₁.isMap ≫ ClassComplex.hom _ f')
  rwa [IsIso.inv_hom_id_assoc] at h2

end RefinedNotions.SignedNaturality.SignRule
