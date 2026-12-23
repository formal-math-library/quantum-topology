/-
Changes of the paths of two families of circles, as isomorphisms of groups with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CornerStrips.Proofs.AbsoluteSplice

/-!
# Changes of paths

The signed strips between two regular paths of two families of circles make an isomorphism of the
groups of the paths.  A morphism of a hat top in a corner of triangles, followed by the isomorphism
of a change of the path of the last two families, is such a morphism for the other path.

## Main definitions

* `RefinedNotions.SignedNaturality.IsPathChange`: the isomorphisms of strips.

## Main results

* `RefinedNotions.SignedNaturality.exists_isPathChange`: any two regular paths have one.
* `RefinedNotions.SignedNaturality.SignRule.IsUpperHom.comp_change`,
  `RefinedNotions.SignedNaturality.SignRule.IsLowerHom.comp_change`: composites.
* `RefinedNotions.SignedNaturality.SignRule.IsUpperHom.comp_strips`: composites with strips of other
  families.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality (IsLowRegularJoining)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N}

/-- The map of the signed strips of the paths `K t` between points of `S` that avoid the
basepoint. -/
def stripMap (χ : ClassCharacter D.Surface D.d) (m : Fin D.k) (K : ℝ → D.PathOn)
    (S : Set (D.Generator i j)) : (S →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ) :=
  matrixMap fun x y : S => strips χ K (D.w m) x.1 y.1

variable {χ : ClassCharacter D.Surface D.d} {K : ℝ → D.PathOn}

/-- Points that strips join. -/
theorem joinedPoints_of_strips_ne_zero {x y : D.Generator i j}
    (h : strips χ K (D.w m) x y ≠ 0) : joinedPoints (D.curve i) (D.curve j) x y :=
  have ⟨t, _⟩ := exists_strip_of_strips_ne_zero h
  ⟨t.1.1⟩

/-- Points that the map of the strips joins. -/
theorem joinedPoints_of_stripMap_ne_zero [Finite (D.Generator i j)] {S : Set (D.Generator i j)}
    {x v : S} (hv : stripMap χ m K S (.single x 1) v ≠ 0) :
    joinedPoints (D.curve i) (D.curve j) x.1 v.1 := by
  rw [stripMap, matrixMap_single_apply, one_mul] at hv
  exact joinedPoints_of_strips_ne_zero hv

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {f : Flavour} {P Q R R' : D.PathOn}

namespace IsRegularJoining

section Strips

variable {hij : i ≠ j} (h : IsRegularJoining Δ i j hij P Q K) (hk : D.k = 1)
  {S : Set (D.Generator i j)} (hS : IsDiscSetting (D.pair i j hij) f S)
include h hk hS

/-- **The strips commute with the differentials.** -/
theorem differential_stripMap (s : S →₀ ℤ) :
    ((absoluteRule _ _).twist χ).differential m Q S (stripMap χ m K S s) =
      stripMap χ m K S (((absoluteRule _ _).twist χ).differential m P S s) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | single x r =>
    refine Finsupp.ext fun z => ?_
    rw [SignRule.differential, SignRule.differential, stripMap, matrixMap_apply, matrixMap_apply]
    simp only [matrixMap_single_apply, mul_assoc]
    rw [← mul_finsum, ← mul_finsum, SignRule.finsum_coe_eq (f := fun y => strips χ K (D.w m) x y *
        ((absoluteRule _ _).twist χ).discs m Q y z) fun y hy => (hS.closed _ _
          (joinedPoints_of_strips_ne_zero (left_ne_zero_of_mul hy))).1 x.2,
      SignRule.finsum_coe_eq (f := fun y => ((absoluteRule _ _).twist χ).discs m P x y *
        strips χ K (D.w m) y z) fun y hy => (SignRule.mem_iff_of_discs_ne_zero hS.closed
          (left_ne_zero_of_mul hy)).1 x.2, h.finsum_discs_mul_strips χ hk hS x.2 z.2]

/-- The strips are a map of class complexes. -/
theorem isMap_stripMap : (((absoluteRule _ _).twist χ).pathComplex m P S).IsMap
    (((absoluteRule _ _).twist χ).pathComplex m Q S) (stripMap χ m K S) := by
  have hd := h.differential_stripMap (m := m) (χ := χ) hk hS
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  refine ⟨⟨fun _ _ => trivial, fun {s} _ hs => ?_, ?_⟩, fun {x x' v v'} hx hv hv' => ?_⟩
  · exact (hd s).trans ((congrArg _ hs).trans (map_zero _))
  · rintro _ - - ⟨b, rfl⟩
    exact ⟨_, hd b⟩
  · exact (joinedPoints (D.curve i) (D.curve j)).trans ((joinedPoints _ _).symm
      (joinedPoints_of_stripMap_ne_zero hv)) ((joinedPoints _ _).trans hx
        (joinedPoints_of_stripMap_ne_zero hv'))

/-- **The strips are an isomorphism.** -/
theorem isIso_stripMap : IsIso (ClassComplex.hom _ (h.isMap_stripMap (m := m) (χ := χ) hk hS)) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  refine ClassComplex.isIso_hom_of_bijective (u := 1) _
    (h.hasUnitDiagonal_strips χ hk hS).bijective (fun s => ?_) fun {x x' v v'} hv hx hx' => ?_
  · exact (h.differential_stripMap hk hS s).trans (one_smul _ _).symm
  · exact (joinedPoints (D.curve i) (D.curve j)).trans (joinedPoints_of_stripMap_ne_zero hx)
      ((joinedPoints _ _).trans hv ((joinedPoints _ _).symm
        (joinedPoints_of_stripMap_ne_zero hx')))

end Strips

end IsRegularJoining

/-- **Products followed by strips** are products of another regular family. -/
theorem exists_product_eq {f₁ f₂ f₃ : Flavour} {S₁ : Set (D.Generator i j)}
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f₃ S₁ S₂ S₃) (hP : Δ.IsRegularPath 3 i j H.ne.1 P)
    (hQ : Δ.IsRegularPath 3 j l H.ne.2.1 Q) {T : ℝ}
    (h : IsLowRegularJoining (Δ.pairData i l H.ne.2.2) 3 S₃ K R R' T) {F : D.FamilyOn}
    (hF : Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l F)
    (χ : ClassCharacter D.Surface D.d) :
    ∃ F', Δ.IsRegularFamily 3 (trianglePaths i l P Q R') i j l F' ∧ ∀ s t,
      ((absoluteRule _ _).twist χ).product m F' S₁ S₂ S₃ s t =
        stripMap χ m K S₃ (((absoluteRule _ _).twist χ).product m F S₁ S₂ S₃ s t) := by
  have : Finite (D.Generator i j) := (D.pair i j H.ne.1).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l H.ne.2.1).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l H.ne.2.2).finite_generator
  have e₁ := fun R => trianglePaths_fst (D := D) (i := i) P Q R H.ne.2.1
  have e₂ := fun R => trianglePaths_snd (D := D) (l := l) P Q R H.ne.1
  have e₃ := fun R => trianglePaths_top (D := D) (i := i) (l := l) P Q R
  obtain ⟨F', hF', e⟩ := exists_isRegularFamily_top (J' := trianglePaths i l P Q R') H
    (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃, e₃]) (by rw [e₁, e₁]) (by rw [e₂, e₂]) hF χ
  refine ⟨F', hF', fun s t => ?_⟩
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | single x r =>
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | single y q =>
    refine Finsupp.ext fun v => ?_
    rw [stripMap, matrixMap_apply, SignRule.product, SignRule.product, productMap_single,
      productMap_single, LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.smul_apply,
      matrixMap_single_apply, e x x.2 y y.2 v v.2]
    simp only [Finsupp.smul_apply, matrixMap_single_apply, smul_eq_mul, mul_assoc]
    rw [← mul_finsum, ← mul_finsum, SignRule.finsum_coe_eq (f := fun v' =>
      ((absoluteRule _ _).twist χ).triangles m F x.1 y.1 v' * strips χ K (D.w m) v' v) fun v' hv' =>
        (H.top.closed _ _ (joinedPoints_of_strips_ne_zero (right_ne_zero_of_mul hv'))).2 v.2]

/-- The morphism `φ` is the class of the signed strips of a regular family of paths from `P` to
`Q`. -/
def IsPathChange (χ : ClassCharacter D.Surface D.d) (Δ : MultiAnalyticData D) (m : Fin D.k)
    (hij : i ≠ j) {S : Set (D.Generator i j)} (P Q : D.PathOn)
    (φ : (((absoluteRule _ _).twist χ).pathComplex m P S).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m Q S).group) : Prop :=
  ∃ K, IsRegularJoining Δ i j hij P Q K ∧
    ∃ h : (((absoluteRule _ _).twist χ).pathComplex m P S).IsMap
      (((absoluteRule _ _).twist χ).pathComplex m Q S) (stripMap χ m K S), φ = ClassComplex.hom _ h

section Change

variable {hij : i ≠ j} (hk : D.k = 1) {S : Set (D.Generator i j)}
  (hS : IsDiscSetting (D.pair i j hij) f S)
include hk hS

/-- **Any two regular paths** have the isomorphism of a change. -/
theorem exists_isPathChange (χ : ClassCharacter D.Surface D.d) (m : Fin D.k)
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 i j hij Q) :
    ∃ φ, IsPathChange χ Δ m hij (S := S) P Q φ :=
  have ⟨K, hK⟩ := exists_isRegularJoining hP hQ
  ⟨_, K, hK, hK.isMap_stripMap hk hS, rfl⟩

/-- Changes of paths are isomorphisms. -/
theorem IsPathChange.isIso {φ : (((absoluteRule _ _).twist χ).pathComplex m P S).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m Q S).group} (h : IsPathChange χ Δ m hij P Q φ) :
    IsIso φ := by
  obtain ⟨K, hK, _, rfl⟩ := h
  exact hK.isIso_stripMap hk hS

end Change

namespace SignRule

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {f₁ f₂ f₃ : Flavour}

/-- Hat tops in the second corner, followed by the strips of any family that is regular in low
index. -/
theorem IsUpperHom.comp_strips {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f₃ S₁ (torsionGenerators D m j l) S₃)
    (hP : Δ.IsRegularPath 3 i j hij P)
    {φ : (((absoluteRule _ _).twist χ).pathComplex m P S₁).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R S₃).group}
    (hφ : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P R φ) {T : ℝ}
    (hK : IsLowRegularJoining (Δ.pairData i l hil) 3 S₃ K R R' T)
    (h' : (((absoluteRule _ _).twist χ).pathComplex m R S₃).IsMap
      (((absoluteRule _ _).twist χ).pathComplex m R' S₃) (stripMap χ m K S₃)) :
    ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P R' (φ ≫ ClassComplex.hom _ h') := by
  obtain ⟨Q, F, θ, h, hQ, hF, hθ, rfl⟩ := hφ
  obtain ⟨F', hF', e⟩ := exists_product_eq H hP hQ hK hF χ
  have e' : stripMap χ m K S₃ ∘ₗ ((absoluteRule _ _).twist χ).upperMap m F S₁ S₃ θ =
      ((absoluteRule _ _).twist χ).upperMap m F' S₁ S₃ θ := LinearMap.ext fun s => (e s θ).symm
  exact ⟨Q, F', θ, e' ▸ h'.comp h, hQ, hF', hθ,
    (ClassComplex.hom_comp h h').trans (ClassComplex.hom_congr e')⟩

/-- **The other path at the top**, for hat tops in the second corner. -/
theorem IsUpperHom.comp_change {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f₃ S₁ (torsionGenerators D m j l) S₃)
    (hP : Δ.IsRegularPath 3 i j hij P)
    {φ : (((absoluteRule _ _).twist χ).pathComplex m P S₁).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R S₃).group}
    {ψ : (((absoluteRule _ _).twist χ).pathComplex m R S₃).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R' S₃).group}
    (hφ : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P R φ)
    (hψ : IsPathChange χ Δ m hil R R' ψ) :
    ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P R' (φ ≫ ψ) := by
  obtain ⟨K, hK, h', rfl⟩ := hψ
  exact hφ.comp_strips H hP (hK.isLowRegularJoining S₃) h'

/-- **The other path at the top**, for hat tops in the first corner. -/
theorem IsLowerHom.comp_change {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f₃ (torsionGenerators D m i j) S₂ S₃)
    (hQ : Δ.IsRegularPath 3 j l hjl Q)
    {φ : (((absoluteRule _ _).twist χ).pathComplex m Q S₂).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R S₃).group}
    {ψ : (((absoluteRule _ _).twist χ).pathComplex m R S₃).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R' S₃).group}
    (hφ : ((absoluteRule _ _).twist χ).IsLowerHom Δ m hij Q R φ)
    (hψ : IsPathChange χ Δ m hil R R' ψ) :
    ((absoluteRule _ _).twist χ).IsLowerHom Δ m hij Q R' (φ ≫ ψ) := by
  obtain ⟨P, F, θ, n, h, hP, hF, hθ, hn, rfl⟩ := hφ
  obtain ⟨K, hK, h', rfl⟩ := hψ
  obtain ⟨F', hF', e⟩ := exists_product_eq H hP hQ (hK.isLowRegularJoining S₃) hF χ
  have e' : stripMap χ m K S₃ ∘ₗ ((absoluteRule _ _).twist χ).lowerMap m F S₂ S₃ n θ =
      ((absoluteRule _ _).twist χ).lowerMap m F' S₂ S₃ n θ := LinearMap.ext fun s => (e θ _).symm
  exact ⟨P, F', θ, n, e' ▸ h'.comp h, hP, hF', hθ, hn,
    (ClassComplex.hom_comp h h').trans (ClassComplex.hom_congr e')⟩

end SignRule

end RefinedNotions.SignedNaturality
