/-
The morphisms of hat tops do not depend on the data of a multi-diagram.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.ChangedFamilies

/-!
# Morphisms of hat tops for two data

For paths that are regular for two data of a multi-diagram, the morphisms of the signed triangles
with a hat top in a corner are the same for both data, if for all data they are unique.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsUpperHom.eq_of_common`: hat tops in the second corner.
* `RefinedNotions.SignedNaturality.SignRule.IsLowerHom.eq_of_common`: hat tops in the first corner.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k} {i j l : Fin N}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ Δ' : MultiAnalyticData D} {P Q R : D.PathOn} {K : D.FamilyOn}
  (hσ : σ.IsLawful m)
include hσ

/-- **The morphism of a hat top** in the second corner of a regular family. -/
theorem IsLawful.exists_isUpperHom_hom {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (H : IsUpperCorner D m S₁ S₃) (hP : Δ.IsRegularPath 3 i j H.product.ne.1 P)
    (hQ : Δ.IsRegularPath 3 j l H.product.ne.2.1 Q) (hR : Δ.IsRegularPath 3 i l H.product.ne.2.2 R)
    (hK : Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K)
    {θ : torsionGenerators D m j l →₀ ℤ} (hθ : σ.IsHatTop m Q θ) :
    ∃ h : (σ.pathComplex m P S₁).IsMap (σ.pathComplex m R S₃) (σ.upperMap m K S₁ S₃ θ),
      σ.IsUpperHom Δ m H.product.ne.2.1 P R (ClassComplex.hom _ h) := by
  obtain ⟨J, e⟩ : ∃ J, J = trianglePaths (D := D) i l P Q R := ⟨_, rfl⟩
  have e₁ : J i j = P := e ▸ trianglePaths_fst P Q R H.product.ne.2.1
  have e₂ : J j l = Q := e ▸ trianglePaths_snd P Q R H.product.ne.1
  have e₃ : J i l = R := e ▸ trianglePaths_top P Q R
  rw [← e] at hK
  subst e₁ e₂ e₃
  exact ⟨hσ.isMap_upperMap H hP hQ hR hK hθ.hasOneTorsionClass hθ.map_eq_zero, _, K, θ, _, hQ,
    e ▸ hK, hθ, rfl⟩

/-- **Hat tops in the second corner** have the same morphisms for two data. -/
theorem IsUpperHom.eq_of_common {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (H : IsUpperCorner D m S₁ S₃)
    (htop : ∀ Q, Δ.IsRegularPath 3 j l H.product.ne.2.1 Q → σ.HasHatTop m j l Q)
    (huniq : ∀ B : MultiAnalyticData D, B.IsRegularPath 3 i j H.product.ne.1 P →
      B.IsRegularPath 3 i l H.product.ne.2.2 R →
      ∀ φ φ' : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₃).group,
        σ.IsUpperHom B m H.product.ne.2.1 P R φ → σ.IsUpperHom B m H.product.ne.2.1 P R φ' → φ = φ')
    (hP : Δ.IsRegularPath 3 i j H.product.ne.1 P) (hR : Δ.IsRegularPath 3 i l H.product.ne.2.2 R)
    (hP' : Δ'.IsRegularPath 3 i j H.product.ne.1 P)
    (hR' : Δ'.IsRegularPath 3 i l H.product.ne.2.2 R)
    {φ φ' : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₃).group}
    (hφ : σ.IsUpperHom Δ m H.product.ne.2.1 P R φ)
    (hφ' : σ.IsUpperHom Δ' m H.product.ne.2.1 P R φ') : φ = φ' := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_isRegularPath_common Δ Δ' H.product.ne.2.1
  obtain ⟨θ, hθ⟩ := htop Q hQ
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨K', hK'⟩ := exists_trianglePaths hP' hQ' hR'
  obtain ⟨h, hψ⟩ := hσ.exists_isUpperHom_hom H hP hQ hR hK hθ
  obtain ⟨h', hψ'⟩ := hσ.exists_isUpperHom_hom H hP' hQ' hR' hK' hθ
  have key := eq_of_isRegularFamily_common (fun K => {ψ : (σ.pathComplex m P S₁).group ⟶
      (σ.pathComplex m R S₃).group | ∃ h, ψ = ClassComplex.hom (σ.upperMap m K S₁ S₃ θ) h})
    (fun B hP hQ hR K K' hK hK' => by
      obtain ⟨h, hψ⟩ := hσ.exists_isUpperHom_hom H hP hQ hR hK hθ
      obtain ⟨h', hψ'⟩ := hσ.exists_isUpperHom_hom H hP hQ hR hK' hθ
      have e := huniq B hP hR _ _ hψ hψ'
      exact ext fun ψ => ⟨fun ⟨_, hq⟩ => ⟨h', hq.trans e⟩, fun ⟨_, hq⟩ => ⟨h, hq.trans e.symm⟩⟩)
    hP hQ hR hP' hQ' hR' hK hK'
  obtain ⟨_, e⟩ := (Set.ext_iff.1 key _).1 ⟨h, rfl⟩
  exact (huniq Δ hP hR _ _ hφ hψ).trans (e.trans (huniq Δ' hP' hR' _ _ hψ' hφ'))

/-- **The morphism of a hat top** in the first corner of a regular family. -/
theorem IsLawful.exists_isLowerHom_hom {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsLowerCorner D m S₂ S₃) (hP : Δ.IsRegularPath 3 i j H.product.ne.1 P)
    (hQ : Δ.IsRegularPath 3 j l H.product.ne.2.1 Q) (hR : Δ.IsRegularPath 3 i l H.product.ne.2.2 R)
    (hK : Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K)
    {θ : torsionGenerators D m i j →₀ ℤ} (hθ : σ.IsHatTop m P θ) {n : ℕ}
    (hn : σ.HasParity m P θ n) :
    ∃ h : (σ.pathComplex m Q S₂).IsMap (σ.pathComplex m R S₃) (σ.lowerMap m K S₂ S₃ n θ),
      σ.IsLowerHom Δ m H.product.ne.1 Q R (ClassComplex.hom _ h) := by
  obtain ⟨J, e⟩ : ∃ J, J = trianglePaths (D := D) i l P Q R := ⟨_, rfl⟩
  have e₁ : J i j = P := e ▸ trianglePaths_fst P Q R H.product.ne.2.1
  have e₂ : J j l = Q := e ▸ trianglePaths_snd P Q R H.product.ne.1
  have e₃ : J i l = R := e ▸ trianglePaths_top P Q R
  rw [← e] at hK
  subst e₁ e₂ e₃
  exact ⟨hσ.isMap_lowerMap H hP hQ hR hK hθ.hasOneTorsionClass hθ.map_eq_zero n, _, K, θ, n, _, hP,
    e ▸ hK, hθ, hn, rfl⟩

/-- **Hat tops in the first corner** have the same morphisms for two data. -/
theorem IsLowerHom.eq_of_common {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsLowerCorner D m S₂ S₃)
    (htop : ∀ P, Δ.IsRegularPath 3 i j H.product.ne.1 P → σ.HasHatTop m i j P)
    (huniq : ∀ B : MultiAnalyticData D, B.IsRegularPath 3 j l H.product.ne.2.1 Q →
      B.IsRegularPath 3 i l H.product.ne.2.2 R →
      ∀ φ φ' : (σ.pathComplex m Q S₂).group ⟶ (σ.pathComplex m R S₃).group,
        σ.IsLowerHom B m H.product.ne.1 Q R φ → σ.IsLowerHom B m H.product.ne.1 Q R φ' → φ = φ')
    (hQ : Δ.IsRegularPath 3 j l H.product.ne.2.1 Q) (hR : Δ.IsRegularPath 3 i l H.product.ne.2.2 R)
    (hQ' : Δ'.IsRegularPath 3 j l H.product.ne.2.1 Q)
    (hR' : Δ'.IsRegularPath 3 i l H.product.ne.2.2 R)
    {φ φ' : (σ.pathComplex m Q S₂).group ⟶ (σ.pathComplex m R S₃).group}
    (hφ : σ.IsLowerHom Δ m H.product.ne.1 Q R φ) (hφ' : σ.IsLowerHom Δ' m H.product.ne.1 Q R φ') :
    φ = φ' := by
  obtain ⟨P, hP, hP'⟩ := exists_isRegularPath_common Δ Δ' H.product.ne.1
  obtain ⟨θ, hθ⟩ := htop P hP
  obtain ⟨n, hn⟩ : ∃ n, σ.HasParity m P θ n :=
    hθ.exists_hasParity (J := fun _ _ => P) hσ hP
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨K', hK'⟩ := exists_trianglePaths hP' hQ' hR'
  obtain ⟨h, hψ⟩ := hσ.exists_isLowerHom_hom H hP hQ hR hK hθ hn
  obtain ⟨h', hψ'⟩ := hσ.exists_isLowerHom_hom H hP' hQ' hR' hK' hθ hn
  have key := eq_of_isRegularFamily_common (fun K => {ψ : (σ.pathComplex m Q S₂).group ⟶
      (σ.pathComplex m R S₃).group | ∃ h, ψ = ClassComplex.hom (σ.lowerMap m K S₂ S₃ n θ) h})
    (fun B hP hQ hR K K' hK hK' => by
      obtain ⟨h, hψ⟩ := hσ.exists_isLowerHom_hom H hP hQ hR hK hθ hn
      obtain ⟨h', hψ'⟩ := hσ.exists_isLowerHom_hom H hP hQ hR hK' hθ hn
      have e := huniq B hQ hR _ _ hψ hψ'
      exact ext fun ψ => ⟨fun ⟨_, hq⟩ => ⟨h', hq.trans e⟩, fun ⟨_, hq⟩ => ⟨h, hq.trans e.symm⟩⟩)
    hP hQ hR hP' hQ' hR' hK hK'
  obtain ⟨_, e⟩ := (Set.ext_iff.1 key _).1 ⟨h, rfl⟩
  exact (huniq Δ hQ hR _ _ hφ hψ).trans (e.trans (huniq Δ' hQ' hR' _ _ hψ' hφ'))

end RefinedNotions.SignedNaturality.SignRule
