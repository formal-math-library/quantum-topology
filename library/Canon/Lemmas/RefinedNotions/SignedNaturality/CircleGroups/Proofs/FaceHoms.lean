/-
Morphisms of hat tops for some of the families of a multi-diagram and for smaller data.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.SmallerData

/-!
# Morphisms of hat tops for faces and for smaller data

Some families of a multi-diagram, in any order, make a face.  The morphisms of the signed triangles
with a hat top in a corner are the same for both.  They are such morphisms for data with a smaller
open set about the diagonal, too.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.isUpperHom_face_iff`,
  `RefinedNotions.SignedNaturality.SignRule.isLowerHom_face_iff`: faces.
* `RefinedNotions.SignedNaturality.SignRule.IsUpperHom.of_subset`,
  `RefinedNotions.SignedNaturality.SignRule.IsLowerHom.of_subset`: smaller data.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

section Face

variable {n N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k}
  {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n) {a b c : Fin n} {P Q R : D.PathOn}

/-- Hat tops of two families of a face. -/
theorem isHatTop_face_iff {θ : torsionGenerators D m (e a) (e b) →₀ ℤ} :
    IsHatTop (D := D.face e he hn) (i := a) (j := b) σ m P θ ↔ σ.IsHatTop m P θ :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {hab : a ≠ b} {hbc : b ≠ c}
  {K : D.FamilyOn}

include hab hbc in
/-- Regular families over a triangle of a face. -/
theorem isRegularFamily_face_iff : MultiAnalyticData.IsRegularFamily (D := D.face e he hn)
    (Δ.face e he hn) 3 (trianglePaths a c P Q R) a b c K ↔
      Δ.IsRegularFamily 3 (trianglePaths (e a) (e c) P Q R) (e a) (e b) (e c) K := by
  rw [MultiAnalyticData.IsRegularFamily, MultiAnalyticData.IsRegularFamily,
    trianglePaths_fst _ _ _ (he.ne hbc), trianglePaths_snd _ _ _ (he.ne hab), trianglePaths_top,
    trianglePaths_fst _ _ _ hbc, trianglePaths_snd _ _ _ hab, trianglePaths_top]
  rfl

include hab in
/-- **Hat tops in the second corner** have the same morphisms for a face. -/
theorem isUpperHom_face_iff {S₁ : Set (D.Generator (e a) (e b))}
    {S₃ : Set (D.Generator (e a) (e c))}
    {φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₃).group} :
    IsUpperHom (D := D.face e he hn) (i := a) (l := c) σ (Δ.face e he hn) m hbc (S₁ := S₁)
      (S₃ := S₃) P R φ ↔ σ.IsUpperHom Δ m (he.ne hbc) P R φ := by
  have k := fun Q K =>
    isRegularFamily_face_iff he hn (Δ := Δ) (hab := hab) (hbc := hbc) (P := P) (Q := Q) (R := R)
      (K := K)
  exact ⟨fun ⟨Q, K, θ, h, hQ, hK, hθ, hφ⟩ => ⟨Q, K, θ, h, (isRegularPath_face he hn hbc).1 hQ,
      (k Q K).1 hK, (isHatTop_face_iff he hn).1 hθ, hφ⟩,
    fun ⟨Q, K, θ, h, hQ, hK, hθ, hφ⟩ => ⟨Q, K, θ, h, (isRegularPath_face he hn hbc).2 hQ,
      (k Q K).2 hK, (isHatTop_face_iff he hn).2 hθ, hφ⟩⟩

include hbc in
/-- **Hat tops in the first corner** have the same morphisms for a face. -/
theorem isLowerHom_face_iff {S₂ : Set (D.Generator (e b) (e c))}
    {S₃ : Set (D.Generator (e a) (e c))}
    {φ : (σ.pathComplex m Q S₂).group ⟶ (σ.pathComplex m R S₃).group} :
    IsLowerHom (D := D.face e he hn) (j := b) (l := c) σ (Δ.face e he hn) m hab (S₂ := S₂)
      (S₃ := S₃) Q R φ ↔ σ.IsLowerHom Δ m (he.ne hab) Q R φ := by
  have k := fun P K =>
    isRegularFamily_face_iff he hn (Δ := Δ) (hab := hab) (hbc := hbc) (P := P) (Q := Q) (R := R)
      (K := K)
  exact ⟨fun ⟨P, K, θ, r, h, hP, hK, hθ, hr, hφ⟩ => ⟨P, K, θ, r, h,
      (isRegularPath_face he hn hab).1 hP, (k P K).1 hK, (isHatTop_face_iff he hn).1 hθ, hr, hφ⟩,
    fun ⟨P, K, θ, r, h, hP, hK, hθ, hr, hφ⟩ => ⟨P, K, θ, r, h,
      (isRegularPath_face he hn hab).2 hP, (k P K).2 hK, (isHatTop_face_iff he hn).2 hθ, hr, hφ⟩⟩

end Face

section Smaller

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k}
  {Δ Δ' : MultiAnalyticData D} (hg : Δ'.metric = Δ.metric) (hV : Δ'.nearDiagonal ⊆ Δ.nearDiagonal)
  [Fact (1 ≤ (3 : ℝ≥0∞))] {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {P Q R : D.PathOn}
include hg hV

/-- **Hat tops in the second corner** have these morphisms for smaller data. -/
theorem IsUpperHom.of_subset {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₃).group}
    (hφ : σ.IsUpperHom Δ m hjl P R φ) : σ.IsUpperHom Δ' m hjl P R φ := by
  obtain ⟨Q, K, θ, h, hQ, hK, hθ, hφ⟩ := hφ
  exact ⟨Q, K, θ, h, isRegularPath_of_subset hg hV hQ, isRegularFamily_of_subset hg hV
    (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_snd _ _ _ hij])
    (by rwa [trianglePaths_top]) hK, hθ, hφ⟩

/-- **Hat tops in the first corner** have these morphisms for smaller data. -/
theorem IsLowerHom.of_subset {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (σ.pathComplex m Q S₂).group ⟶ (σ.pathComplex m R S₃).group}
    (hφ : σ.IsLowerHom Δ m hij Q R φ) : σ.IsLowerHom Δ' m hij Q R φ := by
  obtain ⟨P, K, θ, r, h, hP, hK, hθ, hr, hφ⟩ := hφ
  exact ⟨P, K, θ, r, h, isRegularPath_of_subset hg hV hP, isRegularFamily_of_subset hg hV
    (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_snd _ _ _ hij])
    (by rwa [trianglePaths_top]) hK, hθ, hr, hφ⟩

end Smaller

end RefinedNotions.SignedNaturality.SignRule
