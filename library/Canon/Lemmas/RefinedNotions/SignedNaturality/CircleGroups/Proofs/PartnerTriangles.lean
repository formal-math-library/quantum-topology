/-
Signed triangles through the top of a small translate.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PathChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TranslateTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.HatTranslates
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TurnedFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.LowerTranslates

/-!
# Signed triangles of a small translate

For a small translate of a family of circles there is one triangle through the top from each
generator to its partner, and the other triangles make no cycle.  One triangle counts a unit.  So
for some regular paths the hat top of the translate gives isomorphisms of groups with signs, of the
upper and of the lower circles.

## Main results

* `RefinedNotions.SignedNaturality.exists_isIso_isUpperHom`: upper circles.
* `RefinedNotions.SignedNaturality.exists_isIso_isLowerHom`: lower circles.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (topPoint)
open FurtherProofs.ContactClass (exists_isRegularFamily_turn)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **The transposed matrix** of a triangular one with units on the diagonal, in other names. -/
theorem HasUnitDiagonal.transpose {R G G' H H' : Type*} [CommRing R] {c : G → G' → R}
    (h : HasUnitDiagonal c) (f : H ≃ G') (g : H' ≃ G) :
    HasUnitDiagonal fun y v => c (g v) (f y) := by
  obtain ⟨e, hu, hc⟩ := h
  refine ⟨f.trans (e.symm.trans g.symm), fun y => ?_, fun y hy => hc (e.symm (f y)) ?_⟩
  · simpa using hu (e.symm (f y))
  · refine Relation.transGen_swap.1 (Relation.TransGen.lift (fun y => e.symm (f y)) ?_ _ _ hy)
    exact fun y z h => ⟨fun h' => h.1 (f.injective (e.symm.injective h').symm), by simpa using h.2⟩

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}

/-- The triangles to partners and the others make a triangular matrix with units on the diagonal. -/
theorem hasUnitDiagonal_triangles {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (χ : ClassCharacter D.Surface D.d) {θ : D.Generator j l} {S : Set (D.Generator i j)}
    {S' : Set (D.Generator i l)} (h : HasPartnerTriangles m K θ S S') :
    HasUnitDiagonal fun (x : S) (v : S') => ((absoluteRule _ _).twist χ).triangles m K x.1 θ v.1 :=
  have ⟨e, hcard, hc⟩ := h
  ⟨e, fun x => isUnit_triangles_of_natCard h₁ h₂ h₃ hK χ (hcard x), fun x hx => hc x
    (Relation.TransGen.mono (fun y z hyz => ⟨hyz.1.symm, by
      by_contra h0
      have := not_nonempty_iff.1 h0
      exact hyz.2 (finsum_of_isEmpty _)⟩) _ _ hx)⟩

/-- **Changes of the upper circles to a small translate** are isomorphisms for some paths. -/
theorem exists_isIso_isUpperHom (Δ : MultiAnalyticData D) (χ : ClassCharacter D.Surface D.d)
    (W : IsWaveTranslate D G v v' i j l) {θ : torsionGenerators D m j l}
    (hθ : θ.1.1 = SymmetricProductSpace.mk (topPoint G v v')) {S : Set (D.Generator i j)}
    {S' : Set (D.Generator i l)} (hSS : MatchesAlong θ.1 S S') (H : IsUpperCorner D m S S')
    (htop : ∀ Q, Δ.IsRegularPath 3 j l H.product.ne.2.1 Q →
      ((absoluteRule _ _).twist χ).HasHatTop m j l Q) :
    ∃ P R φ, Δ.IsRegularPath 3 i j H.product.ne.1 P ∧ Δ.IsRegularPath 3 i l H.product.ne.2.2 R ∧
      ((absoluteRule _ _).twist χ).IsUpperHom Δ m H.product.ne.2.1 (S₁ := S) (S₃ := S') P R φ ∧
        IsIso φ := by
  obtain ⟨hij, hjl, hil⟩ := id H.product.ne
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hσ := isLawful_twist_absoluteRule χ m
  obtain ⟨P, Q, R, K, hP, hQ, hR, hK, -, -, hpart⟩ :=
    exists_bijective_of_isWaveTranslate W hθ hSS Δ m hjl hil H.product.one H.product.fst
  have hT := isHatTop_single_of_isWaveTranslate W H.product.one hQ H.product.snd hθ (htop Q hQ)
  obtain ⟨J, e⟩ : ∃ J, J = trianglePaths (D := D) i l P Q R := ⟨_, rfl⟩
  have e₁ : J i j = P := e ▸ trianglePaths_fst P Q R hjl
  have e₂ : J j l = Q := e ▸ trianglePaths_snd P Q R hij
  have e₃ : J i l = R := e ▸ trianglePaths_top P Q R
  rw [← e] at hK
  subst e₁ e₂ e₃
  have hone := hT.hasOneTorsionClass
  have hf := hσ.isMap_upperMap H hP hQ hR hK hone hT.map_eq_zero
  refine ⟨_, _, ClassComplex.hom _ hf, hP, hR, ⟨_, K, _, hf, hQ, e ▸ hK, hT, rfl⟩,
    ClassComplex.isIso_hom_of_bijective (u := 1) hf ?_ (fun s => ?_)
      fun {x x' v v'} hv hx hx' => ?_⟩
  · have e' : ((absoluteRule _ _).twist χ).upperMap m K S S' (Finsupp.single θ 1) =
        matrixMap fun (x : S) (v : S') =>
          ((absoluteRule _ _).twist χ).triangles m K x.1 θ.1 v.1 := by
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, matrixMap_single_apply, one_mul,
        SignRule.upperMap, LinearMap.flip_apply, SignRule.product, productMap_single, one_smul]
    rw [e']
    exact (hasUnitDiagonal_triangles hP hQ hR hK χ hpart).bijective
  · exact (hσ.differential_upperMap H.product hP hQ hR hK hT.map_eq_zero s).trans
      (one_smul _ _).symm
  · obtain ⟨y, ⟨ψ⟩⟩ := SignRule.exists_triClass_of_upperMap_ne_zero hx
    obtain ⟨y', ⟨ψ'⟩⟩ := SignRule.exists_triClass_of_upperMap_ne_zero hx'
    exact (joinedPoints_iff_upper H.product.one hij hjl hil (windingSpan_eq_of_isWaveTranslate W)
      (joinedPoints_of_hasOneTorsionClass hone y y') ψ ψ').2 hv

/-- Triangles whose signed number is not zero are finitely many and exist. -/
theorem natCard_ne_zero_of_triangles_ne_zero {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    {χ : ClassCharacter D.Surface D.d} {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (h : ((absoluteRule _ _).twist χ).triangles m K x y v ≠ 0) :
    Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
      0) ≠ 0 := fun h0 => by
  rcases Nat.card_eq_zero.1 h0 with h' | h'
  · exact h (finsum_of_isEmpty _)
  · refine h (finsum_of_infinite_support (infinite_univ.mono fun t _ => ?_))
    exact ((χ.triangle t.1.1.1).isUnit.mul (isUnit_absoluteRule_triangle h₁ h₂ h₃ hK t.1)).ne_zero

/-- **Changes of the lower circles to a small translate** are isomorphisms for some paths. -/
theorem exists_isIso_isLowerHom (Δ : MultiAnalyticData D) (χ : ClassCharacter D.Surface D.d)
    (W : IsWaveTranslate D G v v' l i j) {θ : torsionGenerators D m i j}
    (hθ : θ.1.1 = SymmetricProductSpace.mk (topPoint G v v')) {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)}
    (hSS : MatchesAlong θ.1 (swapGenerator ⁻¹' S₃ : Set (D.Generator l i))
      (swapGenerator ⁻¹' S₂ : Set (D.Generator l j))) (H : IsLowerCorner D m S₂ S₃)
    (htop : ∀ P, Δ.IsRegularPath 3 i j H.product.ne.1 P →
      ((absoluteRule _ _).twist χ).HasHatTop m i j P) :
    ∃ Q R φ, Δ.IsRegularPath 3 j l H.product.ne.2.1 Q ∧ Δ.IsRegularPath 3 i l H.product.ne.2.2 R ∧
      ((absoluteRule _ _).twist χ).IsLowerHom Δ m H.product.ne.1 (S₂ := S₂) (S₃ := S₃) Q R φ ∧
        IsIso φ := by
  obtain ⟨hij, hjl, hil⟩ := id H.product.ne
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hσ := isLawful_twist_absoluteRule χ m
  obtain ⟨P₀, Q₀, R₀, K, hP₀, hQ₀, hR₀, hK, -, -, e, hcard, hacyc⟩ :=
    exists_bijective_of_isWaveTranslate W hθ hSS Δ m hij hjl.symm H.product.one H.product.top.swap
  have hQ₁ := isRegularPath_reverse hR₀
  have hR₁ := isRegularPath_reverse hP₀
  obtain ⟨J, hJ⟩ : ∃ J, J = trianglePaths (D := D) i l Q₀ (fun s => R₀ (1 - s))
    fun s => P₀ (1 - s) := ⟨_, rfl⟩
  have e₁ : J i j = Q₀ := hJ ▸ trianglePaths_fst _ _ _ hjl
  have e₂ : J j l = fun s => R₀ (1 - s) := hJ ▸ trianglePaths_snd _ _ _ hij
  have e₃ : J i l = fun s => P₀ (1 - s) := hJ ▸ trianglePaths_top _ _ _
  have hset := H.product.isTriangleSetting (J := J) hp hp' (e₁ ▸ hQ₀) (e₂ ▸ hQ₁) (e₃ ▸ hR₁)
  have hK' : Δ.IsRegularFamily 3 (turnPaths J l) l i j K := SignRule.isRegularFamily_congr
    (by simp only [turnPaths_self, e₃, trianglePaths_fst _ _ _ hij, sub_sub_cancel])
    (by simp only [turnPaths_of_ne _ hil, e₁, trianglePaths_snd _ _ _ hil.symm])
    (by simp only [turnPaths_self, e₂, trianglePaths_top, sub_sub_cancel]) hK
  obtain ⟨L₁, hL₁, c₁⟩ := exists_isRegularFamily_turn (m := m) hset.turn hp hp' hK'
  obtain ⟨L, hL, c₂⟩ := exists_isRegularFamily_turn (m := m) hset.turn.turn hp hp' hL₁
  obtain ⟨t₁, t₂, t₃⟩ := turnPaths_turnPaths_turnPaths J hij hjl hil
  replace hL := SignRule.isRegularFamily_congr t₁ t₂ t₃ hL
  subst e₁
  rw [← e₂] at hQ₁
  rw [← e₃] at hR₁
  -- the numbers of triangles
  have key : ∀ (x : (swapGenerator ⁻¹' S₃ : Set (D.Generator l i)))
      (w : (swapGenerator ⁻¹' S₂ : Set (D.Generator l j))),
      Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) L θ.1
        (swapGenerator w.1) (swapGenerator x.1) 0) = Nat.card (MinusTriangle.LevelTriangle
          (D.curve l) (D.curve i) (D.curve j) (D.w m) K x.1 θ.1 w.1 0) := fun x w =>
    (c₂ (swapGenerator w.1) w.2 x.1 x.2 (swapGenerator θ.1) θ.2).trans (c₁ x.1 x.2 θ.1 θ.2 w.1 w.2)
  have hdiag : HasUnitDiagonal fun (x : (swapGenerator ⁻¹' S₃ : Set (D.Generator l i)))
      (w : (swapGenerator ⁻¹' S₂ : Set (D.Generator l j))) =>
        ((absoluteRule _ _).twist χ).triangles m L θ.1 (swapGenerator w.1) (swapGenerator x.1) :=
    ⟨e, fun x => isUnit_triangles_of_natCard hQ₀ hQ₁ hR₁ hL χ ((key x _).trans (hcard x)),
      fun x hx => hacyc x (Relation.TransGen.mono (fun y z hyz => ⟨hyz.1.symm,
        (Nat.card_ne_zero.1 (key y _ ▸ natCard_ne_zero_of_triangles_ne_zero hQ₀ hQ₁ hR₁ hL
          hyz.2)).1⟩) _ _ hx)⟩
  have hT := isHatTop_single_of_isWaveTranslate W H.product.one hQ₀ H.product.fst hθ (htop _ hQ₀)
  have hone := hT.hasOneTorsionClass
  obtain ⟨n, hn⟩ := hT.exists_hasParity hσ hQ₀
  have hf := hσ.isMap_lowerMap H hQ₀ hQ₁ hR₁ hL hone hT.map_eq_zero n
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, ((absoluteRule _ _).twist χ).involution _ (Finsupp.single θ 1) =
      (u : ℤ) • Finsupp.single θ 1 := ⟨(-1) ^ (((absoluteRule _ _).twist χ).parity _ _ θ.1).val, by
    rw [SignRule.involution_single, Finsupp.smul_single]
    simp⟩
  have hd : ∀ s : S₂ →₀ ℤ, ((absoluteRule _ _).twist χ).differential m (J i l) S₃
      (((absoluteRule _ _).twist χ).lowerMap m L S₂ S₃ n (Finsupp.single θ 1) s) = ((-1) ^ n * u) •
        ((absoluteRule _ _).twist χ).lowerMap m L S₂ S₃ n (Finsupp.single θ 1)
          (((absoluteRule _ _).twist χ).differential m (J j l) S₂ s) := fun s => by
    have h1 : (((-1) ^ n * u : ℤˣ) : ℤ) * ((-1) ^ n * u) = 1 := by
      push_cast
      rw [mul_mul_mul_comm, ← mul_pow, Int.units_coe_mul_self]
      simp
    rw [← hσ.differential_lowerMap H.product hQ₀ hQ₁ hR₁ hL hT.map_eq_zero, hu]
    simp only [SignRule.lowerMap, LinearMap.comp_apply, map_smul, LinearMap.smul_apply,
      Units.smul_def, smul_smul, h1, one_smul]
  refine ⟨_, _, ClassComplex.hom _ hf, hQ₁, hR₁, ⟨_, L, _, n, hf, hQ₀,
    SignRule.isRegularFamily_congr (trianglePaths_fst _ _ _ hjl).symm
      (trianglePaths_snd _ _ _ hij).symm (trianglePaths_top _ _ _).symm hL, hT, hn, rfl⟩,
    ClassComplex.isIso_hom_of_bijective (u := (-1) ^ n * u) hf ?_ (fun s => hd s)
      fun {x x' v v'} hv hx hx' => ?_⟩
  · have e' : ((absoluteRule _ _).twist χ).product m L (torsionGenerators D m i j) S₂ S₃
        (Finsupp.single θ 1) = matrixMap fun (y : S₂) (v : S₃) =>
          ((absoluteRule _ _).twist χ).triangles m L θ.1 y.1 v.1 := by
      rw [SignRule.product, productMap_single, one_smul]
    have hb := (hdiag.transpose (swapGeneratorEquiv.subtypeEquiv fun _ => Iff.rfl : S₂ ≃ _)
      (swapGeneratorEquiv.subtypeEquiv fun _ => Iff.rfl : S₃ ≃ _)).bijective
    rw [SignRule.lowerMap, e']
    exact hb.comp (Function.Involutive.bijective (SignRule.involution_pow_involution_pow n))
  · obtain ⟨y, ⟨ψ⟩⟩ := SignRule.exists_triClass_of_lowerMap_ne_zero hx
    obtain ⟨y', ⟨ψ'⟩⟩ := SignRule.exists_triClass_of_lowerMap_ne_zero hx'
    exact (joinedPoints_iff_lower H.product.one hij hjl hil (windingSpan_eq_of_isWaveTranslate W)
      (joinedPoints_of_hasOneTorsionClass hone y y') ψ ψ').2 hv

end RefinedNotions.SignedNaturality
