/-
Morphisms by hat tops in a corner of triangles, for other triangles with the same signed numbers.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.CarriedComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms

/-!
# Carried corners

The points of three families of circles are carried to those of three other families, and the signed
numbers of triangles are the same up to signs of the corners.  Then so are the maps by cycles in a
corner, when the cycle is carried with its signs.  In the maps by cycles in the first corner the
parities of the points absorb one more sign change of the odd points.  So the morphisms of hat tops
commute with the maps of the complexes.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.HasUpperSquare`,
  `RefinedNotions.SignedNaturality.SignRule.HasLowerSquare`: the squares.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.upperMap_signedChains`,
  `RefinedNotions.SignedNaturality.SignRule.lowerMap_signedChains`: the maps.
* `RefinedNotions.SignedNaturality.SignRule.hasUpperSquare`,
  `RefinedNotions.SignedNaturality.SignRule.hasLowerSquare`: carried triangles have the squares.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N N' : ℕ} {D : MultiDiagram N} {D' : MultiDiagram N'} {σ : SignRule D.Surface D.d}
  {σ' : SignRule D'.Surface D'.d} {m : Fin D.k} {m' : Fin D'.k} {K : D.FamilyOn} {L : D'.FamilyOn}

section Upper

variable {i j l : Fin N} {i' j' l' : Fin N'} {S₁ : Set (D.Generator i j)}
  {S₃ : Set (D.Generator i l)} {S₁' : Set (D'.Generator i' j')} {S₃' : Set (D'.Generator i' l')}
  {ι₁ : S₁ → S₁'} {ι₂ : torsionGenerators D m j l → torsionGenerators D' m' j' l'}
  {ι₃ : S₃ → S₃'} {ε₁ : S₁ → ℤˣ} {ε₂ : torsionGenerators D m j l → ℤˣ} {ε₃ : S₃ → ℤˣ} {κ : ℤˣ}

/-- **Maps by cycles in the second corner**, for carried points. -/
theorem upperMap_signedChains [Finite S₃'] (hι : Bijective ι₃)
    (h : ∀ x y v, σ'.triangles m' L (ι₁ x).1 (ι₂ y).1 (ι₃ v).1 =
      κ * (ε₁ x * ε₂ y * ε₃ v) * σ.triangles m K x.1 y.1 v.1) (θ : torsionGenerators D m j l →₀ ℤ)
    (s : S₁ →₀ ℤ) : σ'.upperMap m' L S₁' S₃' (signedChains ι₂ ε₂ θ) (signedChains ι₁ ε₁ s) =
      κ • signedChains ι₃ ε₃ (σ.upperMap m K S₁ S₃ θ s) :=
  productMap_signedChains hι h s θ

end Upper

section Lower

variable {i j l : Fin N} {i' j' l' : Fin N'} {S₂ : Set (D.Generator j l)}
  {S₃ : Set (D.Generator i l)} {S₂' : Set (D'.Generator j' l')} {S₃' : Set (D'.Generator i' l')}
  {ι₁ : torsionGenerators D m i j → torsionGenerators D' m' i' j'} {ι₂ : S₂ → S₂'}
  {ι₃ : S₃ → S₃'} {ε₁ : torsionGenerators D m i j → ℤˣ} {ε₂ : S₂ → ℤˣ} {ε₃ : S₃ → ℤˣ} {κ : ℤˣ}
  {e : ZMod 2}

/-- One more sign change of the odd points, for carried points. -/
theorem involution_pow_signedChains (he : ∀ y, σ'.parity _ _ (ι₂ y).1 = σ.parity _ _ y.1 + e)
    (n : ℕ) (s : S₂ →₀ ℤ) : (σ'.involution S₂' ^ (n + 1)) (signedChains ι₂ ε₂ s) =
      ((-1 : ℤˣ) ^ (((n + 1 : ℕ) : ZMod 2) * e).val) •
        signedChains ι₂ (fun y => ε₂ y * (-1) ^ (σ.parity _ _ y.1).val)
          ((σ.involution S₂ ^ n) s) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, smul_add]
  | single y r =>
    have key : (((n + 1 : ℕ) : ZMod 2) * (σ.parity _ _ y.1 + e) : ZMod 2) =
        ((n + 1 : ℕ) : ZMod 2) * e + (n * σ.parity _ _ y.1 + σ.parity _ _ y.1) := by
      push_cast
      ring
    rw [signedChains_single, involution_pow_single, involution_pow_single, signedChains_single, he,
      key, neg_one_pow_val_add, neg_one_pow_val_add, Units.smul_def, Finsupp.smul_single]
    congr 1
    push_cast
    ring

/-- **Maps by cycles in the first corner**, for carried points and one more sign change. -/
theorem lowerMap_signedChains [Finite S₃'] (hι : Bijective ι₃)
    (he : ∀ y, σ'.parity _ _ (ι₂ y).1 = σ.parity _ _ y.1 + e)
    (h : ∀ x y v, σ'.triangles m' L (ι₁ x).1 (ι₂ y).1 (ι₃ v).1 =
      κ * (ε₁ x * (ε₂ y * (-1) ^ (σ.parity _ _ y.1).val) * ε₃ v) * σ.triangles m K x.1 y.1 v.1)
    (n : ℕ) (θ : torsionGenerators D m i j →₀ ℤ) (s : S₂ →₀ ℤ) :
    σ'.lowerMap m' L S₂' S₃' (n + 1) (signedChains ι₁ ε₁ θ) (signedChains ι₂ ε₂ s) =
      ((-1) ^ (((n + 1 : ℕ) : ZMod 2) * e).val * κ) •
        signedChains ι₃ ε₃ (σ.lowerMap m K S₂ S₃ n θ s) := by
  rw [lowerMap, LinearMap.comp_apply, involution_pow_signedChains he, Units.smul_def, map_smul,
    mul_smul, Units.smul_def (_ ^ _)]
  exact congrArg _ (productMap_signedChains hι (fun x y v => (h x y v).trans (by push_cast; rfl)) θ
    ((σ.involution S₂ ^ n) s))

end Lower

/-- Multiplication by a sign as a change of the signs of the basis vectors. -/
theorem smul_signedChains {A A' B : Type*} {ι : A → A'} {ε : A → ℤˣ} (μ : ℤˣ)
    (f : (B →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ)) (s : B →₀ ℤ) :
    μ • signedChains ι ε (f s) = signedChains ι ε (f (signChange (fun _ => μ) s)) := by
  have e : signChange (fun _ => μ) s = (μ : ℤ) • s := Finsupp.ext fun x => signChange_apply s x
  rw [e, map_smul, map_smul, Units.smul_def]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {i j l : Fin N} {i' j' l' : Fin N'} {J : Fin N → Fin N → D.PathOn}
  {J' : Fin N' → Fin N' → D'.PathOn} {Δ : MultiAnalyticData D} {Δ' : MultiAnalyticData D'}

/-- The maps `ι₁` and `ι₃` of generators, with their signs, carry the complexes of the paths `P` and
`R` to those of `P'` and `R'`, and morphisms of hat tops in the second corner commute with them. -/
def HasUpperSquare (σ : SignRule D.Surface D.d) (σ' : SignRule D'.Surface D'.d) (m : Fin D.k)
    (m' : Fin D'.k) (hjl : j ≠ l) (hjl' : j' ≠ l') {S₁ : Set (D.Generator i j)}
    {S₃ : Set (D.Generator i l)} {S₁' : Set (D'.Generator i' j')} {S₃' : Set (D'.Generator i' l')}
    (ι₁ : S₁ → S₁') (ι₃ : S₃ → S₃') (ε₁ : S₁ → ℤˣ) (ε₃ : S₃ → ℤˣ) (Δ : MultiAnalyticData D)
    (Δ' : MultiAnalyticData D') (P R : D.PathOn) (P' R' : D'.PathOn) : Prop :=
  ∃ (k₁ : (σ.pathComplex m P S₁).IsCarriedBy (σ'.pathComplex m' P' S₁') ι₁ ε₁)
    (k₃ : (σ.pathComplex m R S₃).IsCarriedBy (σ'.pathComplex m' R' S₃') ι₃ ε₃),
    ∃ φ φ', σ.IsUpperHom Δ m hjl P R φ ∧ σ'.IsUpperHom Δ' m' hjl' P' R' φ' ∧
      φ ≫ ClassComplex.hom _ k₃.isMap = ClassComplex.hom _ k₁.isMap ≫ φ'

/-- The maps `ι₂` and `ι₃` of generators, with their signs, carry the complexes of the paths `Q` and
`R` to those of `Q'` and `R'`, and morphisms of hat tops in the first corner commute with them. -/
def HasLowerSquare (σ : SignRule D.Surface D.d) (σ' : SignRule D'.Surface D'.d) (m : Fin D.k)
    (m' : Fin D'.k) (hij : i ≠ j) (hij' : i' ≠ j') {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} {S₂' : Set (D'.Generator j' l')} {S₃' : Set (D'.Generator i' l')}
    (ι₂ : S₂ → S₂') (ι₃ : S₃ → S₃') (ε₂ : S₂ → ℤˣ) (ε₃ : S₃ → ℤˣ) (Δ : MultiAnalyticData D)
    (Δ' : MultiAnalyticData D') (Q R : D.PathOn) (Q' R' : D'.PathOn) : Prop :=
  ∃ (k₂ : (σ.pathComplex m Q S₂).IsCarriedBy (σ'.pathComplex m' Q' S₂') ι₂ ε₂)
    (k₃ : (σ.pathComplex m R S₃).IsCarriedBy (σ'.pathComplex m' R' S₃') ι₃ ε₃),
    ∃ φ φ', σ.IsLowerHom Δ m hij Q R φ ∧ σ'.IsLowerHom Δ' m' hij' Q' R' φ' ∧
      φ ≫ ClassComplex.hom _ k₃.isMap = ClassComplex.hom _ k₂.isMap ≫ φ'

/-- The signs with other words for them. -/
theorem HasUpperSquare.of_eq {hjl : j ≠ l} {hjl' : j' ≠ l'} {S₁ : Set (D.Generator i j)}
    {S₃ : Set (D.Generator i l)} {S₁' : Set (D'.Generator i' j')} {S₃' : Set (D'.Generator i' l')}
    {ι₁ : S₁ → S₁'} {ι₃ : S₃ → S₃'} {ε₁ ε₁' : S₁ → ℤˣ} {ε₃ ε₃' : S₃ → ℤˣ} {P R : D.PathOn}
    {P' R' : D'.PathOn} (h : HasUpperSquare σ σ' m m' hjl hjl' ι₁ ι₃ ε₁ ε₃ Δ Δ' P R P' R')
    (h₁ : ∀ x, ε₁' x = ε₁ x) (h₃ : ∀ x, ε₃' x = ε₃ x) :
    HasUpperSquare σ σ' m m' hjl hjl' ι₁ ι₃ ε₁' ε₃' Δ Δ' P R P' R' := by
  obtain rfl : ε₁' = ε₁ := funext h₁
  obtain rfl : ε₃' = ε₃ := funext h₃
  exact h

/-- The signs with other words for them. -/
theorem HasLowerSquare.of_eq {hij : i ≠ j} {hij' : i' ≠ j'} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} {S₂' : Set (D'.Generator j' l')} {S₃' : Set (D'.Generator i' l')}
    {ι₂ : S₂ → S₂'} {ι₃ : S₃ → S₃'} {ε₂ ε₂' : S₂ → ℤˣ} {ε₃ ε₃' : S₃ → ℤˣ} {Q R : D.PathOn}
    {Q' R' : D'.PathOn} (h : HasLowerSquare σ σ' m m' hij hij' ι₂ ι₃ ε₂ ε₃ Δ Δ' Q R Q' R')
    (h₂ : ∀ x, ε₂' x = ε₂ x) (h₃ : ∀ x, ε₃' x = ε₃ x) :
    HasLowerSquare σ σ' m m' hij hij' ι₂ ι₃ ε₂' ε₃' Δ Δ' Q R Q' R' := by
  obtain rfl : ε₂' = ε₂ := funext h₂
  obtain rfl : ε₃' = ε₃ := funext h₃
  exact h

variable {κ : ℤˣ} (hσ : σ.IsLawful m) (hσ' : σ'.IsLawful m')
include hσ hσ'

/-- **Carried triangles** have the squares of the second corner, when the hat top is carried. -/
theorem hasUpperSquare {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    {S₁' : Set (D'.Generator i' j')} {S₃' : Set (D'.Generator i' l')} (H : IsUpperCorner D m S₁ S₃)
    (H' : IsUpperCorner D' m' S₁' S₃') (h₁ : Δ.IsRegularPath 3 i j H.product.ne.1 (J i j))
    (h₂ : Δ.IsRegularPath 3 j l H.product.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.product.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (h₁' : Δ'.IsRegularPath 3 i' j' H'.product.ne.1 (J' i' j'))
    (h₂' : Δ'.IsRegularPath 3 j' l' H'.product.ne.2.1 (J' j' l'))
    (h₃' : Δ'.IsRegularPath 3 i' l' H'.product.ne.2.2 (J' i' l'))
    (hL : Δ'.IsRegularFamily 3 J' i' j' l' L) {ι₁ : S₁ → S₁'}
    {ι₂ : torsionGenerators D m j l → torsionGenerators D' m' j' l'} {ι₃ : S₃ → S₃'}
    (hι : Bijective ι₃) {ε₁ : S₁ → ℤˣ} {ε₂ : torsionGenerators D m j l → ℤˣ} {ε₃ : S₃ → ℤˣ}
    (h : ∀ x y v, σ'.triangles m' L (ι₁ x).1 (ι₂ y).1 (ι₃ v).1 =
      κ * (ε₁ x * ε₂ y * ε₃ v) * σ.triangles m K x.1 y.1 v.1)
    (k₁ : (σ.pathComplex m (J i j) S₁).IsCarriedBy (σ'.pathComplex m' (J' i' j') S₁') ι₁ ε₁)
    (k₃ : (σ.pathComplex m (J i l) S₃).IsCarriedBy (σ'.pathComplex m' (J' i' l') S₃') ι₃ ε₃)
    {θ : torsionGenerators D m j l →₀ ℤ} (hθ : σ.IsHatTop m (J j l) θ)
    (hθ' : σ'.IsHatTop m' (J' j' l') (signedChains ι₂ ε₂ θ)) :
    HasUpperSquare σ σ' m m' H.product.ne.2.1 H'.product.ne.2.1 ι₁ ι₃ ε₁ ε₃ Δ Δ' (J i j) (J i l)
      (J' i' j') (J' i' l') := by
  have : Finite (D'.Generator i' l') := (D'.pair i' l' H'.product.ne.2.2).finite_generator
  have f := hσ.isMap_upperMap H h₁ h₂ h₃ hK hθ.hasOneTorsionClass hθ.map_eq_zero
  have f' := hσ'.isMap_upperMap H' h₁' h₂' h₃' hL hθ'.hasOneTorsionClass hθ'.map_eq_zero
  exact ⟨k₁, k₃, _, _, ⟨J j l, K, θ, f, h₂, isRegularFamily_congr
      (trianglePaths_fst _ _ _ H.product.ne.2.1).symm (trianglePaths_snd _ _ _ H.product.ne.1).symm
        (trianglePaths_top _ _ _).symm hK, hθ, rfl⟩,
    ⟨J' j' l', L, _, f', h₂', isRegularFamily_congr
      (trianglePaths_fst _ _ _ H'.product.ne.2.1).symm
        (trianglePaths_snd _ _ _ H'.product.ne.1).symm (trianglePaths_top _ _ _).symm hL, hθ', rfl⟩,
    k₁.hom_comp_eq k₃ f f' (μ := fun _ => κ) (fun _ _ _ => rfl) fun s _ => ⟨0, (map_zero _).trans
      (sub_eq_zero.2 ((upperMap_signedChains hι h θ s).trans (smul_signedChains _ _ _))).symm⟩⟩

/-- **Carried triangles** have the squares of the first corner, when the hat top is carried and its
parity changes. -/
theorem hasLowerSquare {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    {S₂' : Set (D'.Generator j' l')} {S₃' : Set (D'.Generator i' l')} (H : IsLowerCorner D m S₂ S₃)
    (H' : IsLowerCorner D' m' S₂' S₃') (h₁ : Δ.IsRegularPath 3 i j H.product.ne.1 (J i j))
    (h₂ : Δ.IsRegularPath 3 j l H.product.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.product.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (h₁' : Δ'.IsRegularPath 3 i' j' H'.product.ne.1 (J' i' j'))
    (h₂' : Δ'.IsRegularPath 3 j' l' H'.product.ne.2.1 (J' j' l'))
    (h₃' : Δ'.IsRegularPath 3 i' l' H'.product.ne.2.2 (J' i' l'))
    (hL : Δ'.IsRegularFamily 3 J' i' j' l' L)
    {ι₁ : torsionGenerators D m i j → torsionGenerators D' m' i' j'} {ι₂ : S₂ → S₂'} {ι₃ : S₃ → S₃'}
    (hι : Bijective ι₃) {ε₁ : torsionGenerators D m i j → ℤˣ} {ε₂ : S₂ → ℤˣ} {ε₃ : S₃ → ℤˣ}
    {e : ZMod 2} (he : ∀ y, σ'.parity _ _ (ι₂ y).1 = σ.parity _ _ y.1 + e)
    (h : ∀ x y v, σ'.triangles m' L (ι₁ x).1 (ι₂ y).1 (ι₃ v).1 =
      κ * (ε₁ x * (ε₂ y * (-1) ^ (σ.parity _ _ y.1).val) * ε₃ v) * σ.triangles m K x.1 y.1 v.1)
    (k₂ : (σ.pathComplex m (J j l) S₂).IsCarriedBy (σ'.pathComplex m' (J' j' l') S₂') ι₂ ε₂)
    (k₃ : (σ.pathComplex m (J i l) S₃).IsCarriedBy (σ'.pathComplex m' (J' i' l') S₃') ι₃ ε₃)
    {θ : torsionGenerators D m i j →₀ ℤ} (hθ : σ.IsHatTop m (J i j) θ) {n : ℕ}
    (hn : σ.HasParity m (J i j) θ n) (hθ' : σ'.IsHatTop m' (J' i' j') (signedChains ι₁ ε₁ θ))
    (hn' : σ'.HasParity m' (J' i' j') (signedChains ι₁ ε₁ θ) (n + 1)) :
    HasLowerSquare σ σ' m m' H.product.ne.1 H'.product.ne.1 ι₂ ι₃ ε₂ ε₃ Δ Δ' (J j l) (J i l)
      (J' j' l') (J' i' l') := by
  have : Finite (D'.Generator i' l') := (D'.pair i' l' H'.product.ne.2.2).finite_generator
  have f := hσ.isMap_lowerMap H h₁ h₂ h₃ hK hθ.hasOneTorsionClass hθ.map_eq_zero n
  have f' := hσ'.isMap_lowerMap H' h₁' h₂' h₃' hL hθ'.hasOneTorsionClass hθ'.map_eq_zero (n + 1)
  exact ⟨k₂, k₃, _, _, ⟨J i j, K, θ, n, f, h₁, isRegularFamily_congr
      (trianglePaths_fst _ _ _ H.product.ne.2.1).symm (trianglePaths_snd _ _ _ H.product.ne.1).symm
        (trianglePaths_top _ _ _).symm hK, hθ, hn, rfl⟩,
    ⟨J' i' j', L, _, n + 1, f', h₁', isRegularFamily_congr
      (trianglePaths_fst _ _ _ H'.product.ne.2.1).symm
        (trianglePaths_snd _ _ _ H'.product.ne.1).symm (trianglePaths_top _ _ _).symm hL, hθ', hn',
          rfl⟩,
    k₂.hom_comp_eq k₃ f f' (μ := fun _ => (-1) ^ (((n + 1 : ℕ) : ZMod 2) * e).val * κ)
      (fun _ _ _ => rfl) fun s _ => ⟨0, (map_zero _).trans (sub_eq_zero.2
        ((lowerMap_signedChains hι he h n θ s).trans (smul_signedChains _ _ _))).symm⟩⟩

end RefinedNotions.SignedNaturality.SignRule
