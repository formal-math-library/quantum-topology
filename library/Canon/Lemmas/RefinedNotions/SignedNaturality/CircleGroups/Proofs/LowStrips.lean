/-
The strips of families of paths that are regular in low index commute with the differentials.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PartnerTriangles

/-!
# Strips of families that are regular in low index

The strips of a regular family of paths between the times `-1` and `1` are a chain map.  So are
those of a family that is regular in low index only, and of any length in time, if the two ends are
regular.  For followed by these strips the triangles of a small translate are triangles again, and
they make a chain map onto the complex of the first end.

## Main results

* `RefinedNotions.SignedNaturality.exists_surjective_upperMap`: the triangles of a small translate.
* `RefinedNotions.SignedNaturality.differential_stripMap_of_isLowRegularJoining`: the chain map.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (topPoint)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {χ : ClassCharacter D.Surface D.d}
  {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ} (W : IsWaveTranslate D G v v' i j l)
  {θ : torsionGenerators D m j l} (hθ : θ.1.1 = SymmetricProductSpace.mk (topPoint G v v'))
  {S : Set (D.Generator i j)} {S' : Set (D.Generator i l)} (hSS : MatchesAlong θ.1 S S')
  (H : IsUpperCorner D m S S') (htop : ∀ Q, Δ.IsRegularPath 3 j l H.product.ne.2.1 Q →
    ((absoluteRule _ _).twist χ).HasHatTop m j l Q) {R R' : D.PathOn}
  (hR : Δ.IsRegularPath 3 i l H.product.ne.2.2 R) (hR' : Δ.IsRegularPath 3 i l H.product.ne.2.2 R')
include W hθ hSS htop hR

/-- **The triangles of a small translate** make a map onto the complex of any regular path, for some
regular paths in the other corners. -/
theorem exists_surjective_upperMap :
    ∃ P Q F, Δ.IsRegularPath 3 i j H.product.ne.1 P ∧ Δ.IsRegularPath 3 j l H.product.ne.2.1 Q ∧
      Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l F ∧
      ((absoluteRule _ _).twist χ).IsHatTop m Q (Finsupp.single θ 1) ∧
      Surjective (((absoluteRule _ _).twist χ).upperMap m F S S' (Finsupp.single θ 1)) := by
  obtain ⟨hij, hjl, hil⟩ := id H.product.ne
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨P, Q, R₀, F, hP, hQ, hR₀, hF, -, -, hpart⟩ :=
    exists_bijective_of_isWaveTranslate W hθ hSS Δ m hjl hil H.product.one H.product.fst
  obtain ⟨K, hK⟩ := exists_isRegularJoining hR₀ hR
  obtain ⟨F', hF', e⟩ := exists_product_eq H.product hP hQ (hK.isLowRegularJoining S') hF χ
  refine ⟨P, Q, F', hP, hQ, hF', isHatTop_single_of_isWaveTranslate W H.product.one hQ
    H.product.snd hθ (htop Q hQ), ?_⟩
  have e' : ⇑(((absoluteRule _ _).twist χ).upperMap m F' S S' (Finsupp.single θ 1)) =
      stripMap χ m K S' ∘ ((absoluteRule _ _).twist χ).upperMap m F S S' (Finsupp.single θ 1) :=
    funext fun s => e s _
  rw [e']
  refine (hK.hasUnitDiagonal_strips χ H.product.one H.product.top).bijective.surjective.comp ?_
  have e₁ := trianglePaths_fst (D := D) (i := i) P Q R₀ hjl
  have e₂ := trianglePaths_snd (D := D) (l := l) P Q R₀ hij
  have e₃ := trianglePaths_top (D := D) (i := i) (l := l) P Q R₀
  have hb := (hasUnitDiagonal_triangles (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃]) hF χ
    hpart).bijective.surjective
  convert hb using 2
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, matrixMap_single_apply, one_mul,
    SignRule.upperMap, LinearMap.flip_apply, SignRule.product, productMap_single, one_smul]

include hR' in
/-- **The strips are a chain map.** -/
theorem differential_stripMap_of_isLowRegularJoining {K : ℝ → D.PathOn} {T : ℝ}
    (h : IsLowRegularJoining (Δ.pairData i l H.product.ne.2.2) 3 S' K R R' T) (s : S' →₀ ℤ) :
    ((absoluteRule _ _).twist χ).differential m R' S' (stripMap χ m K S' s) =
      stripMap χ m K S' (((absoluteRule _ _).twist χ).differential m R S' s) := by
  have hσ := isLawful_twist_absoluteRule χ m
  obtain ⟨P, Q, F, hP, hQ, hF, hT, hsurj⟩ := exists_surjective_upperMap W hθ hSS H htop hR
  obtain ⟨F', hF', e⟩ := exists_product_eq H.product hP hQ h hF χ
  obtain ⟨s, rfl⟩ := hsurj s
  have hd := fun {R F} (hR : Δ.IsRegularPath 3 i l H.product.ne.2.2 R)
      (hF : Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l F) (s : S →₀ ℤ) => by
    have e₁ := trianglePaths_fst (D := D) (i := i) P Q R H.product.ne.2.1
    have e₂ := trianglePaths_snd (D := D) (l := l) P Q R H.product.ne.1
    have e₃ := trianglePaths_top (D := D) (i := i) (l := l) P Q R
    have := hσ.differential_upperMap H.product (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃]) hF
      (θ := Finsupp.single θ 1) (by rw [e₂]; exact hT.map_eq_zero) s
    rwa [e₁, e₃] at this
  exact (congrArg _ (e s _).symm).trans ((hd hR' hF' s).trans ((e _ _).trans
    (congrArg _ (hd hR hF s).symm)))

end RefinedNotions.SignedNaturality
