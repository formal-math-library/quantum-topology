/-
Uniqueness of the changes of circles when the lower families count for the twist.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CircleChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.ReadComplexes

/-!
# Uniqueness of changes of circles

The signs of discs and triangles are twisted by a map to the circle, for which the edges on some
families count.  Other families than those of the discs and triangles do not matter.  So changes of
circles are unique isomorphisms when the lower families count and the upper ones do not.

## Main results

* `RefinedNotions.SignedNaturality.eq_upper_of_isSideSetting`,
  `RefinedNotions.SignedNaturality.eq_lower_of_isSideSetting`: uniqueness.
* `RefinedNotions.SignedNaturality.isIso_upper_of_isSideSetting`,
  `RefinedNotions.SignedNaturality.isIso_lower_of_isSideSetting`: isomorphisms.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis
open FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality
open FloerAnalysis.Degeneration (Gen)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A square with three isomorphisms. -/
theorem isIso_of_comp_eq {C : Type*} [Category* C] {A A' B B' : C} {f : A ⟶ B} {g : A' ⟶ B'}
    {k : A ⟶ A'} {k' : B ⟶ B'} [IsIso f] [IsIso k] [IsIso k'] (h : f ≫ k' = k ≫ g) : IsIso g :=
  have : IsIso (k ≫ g) := h ▸ inferInstance
  IsIso.of_isIso_comp_left k g

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N}

/-- Of the families that count only those of the triangle matter. -/
theorem triangle_classTwist_congr {S : Type*} [TopologicalSpace S] {d : ℕ}
    {a b c : Fin d → Circle → S} {W : C(S, Circle)} {A B : Set (Fin d → Circle → S)}
    (ha : a ∈ A ↔ a ∈ B) (hb : b ∈ A ↔ b ∈ B) (hc : c ∈ A ↔ c ∈ B) {x : Gen a b} {y : Gen b c}
    {v : Gen a c} (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x.1 y.1 v.1) : (classTwist W A).triangle (x := x) (y := y) (v := v) ψ =
        (classTwist W B).triangle (x := x) (y := y) (v := v) ψ := by
  simp only [classTwist, edgeCharacter, EdgeSigns.edgeMap_congr ha, EdgeSigns.edgeMap_congr hb,
    EdgeSigns.edgeMap_congr hc]

namespace SignRule

variable {σ σ' : SignRule D.Surface D.d}

/-- Rules with the same signed discs have the same complexes. -/
theorem isCarriedBy_pathComplex {P : D.PathOn} {S : Set (D.Generator i j)}
    (h : σ.differential m P S = σ'.differential m P S) :
    (σ.pathComplex m P S).IsCarriedBy (σ'.pathComplex m P S) id 1 where
  injective _ _ h := h
  classes_iff := Iff.rfl
  exists_eq _ := ⟨_, rfl⟩
  entry x y := by
    rw [Pi.one_apply, Pi.one_apply, Units.val_one, one_mul, one_mul]
    exact congrArg (· (Finsupp.single x 1) y) h.symm

/-- Two rules have the same signed discs and triangles of the families `i`, `j` and `l`, and the
same parities. -/
structure HaveSameCounts (σ σ' : SignRule D.Surface D.d) (m : Fin D.k) (i j l : Fin N) : Prop where
  /-- Discs of the first corner. -/
  first (P : D.PathOn) (S : Set (D.Generator i j)) :
    σ.differential m P S = σ'.differential m P S
  /-- Discs of the second corner. -/
  second (P : D.PathOn) (S : Set (D.Generator j l)) :
    σ.differential m P S = σ'.differential m P S
  /-- Discs of the third corner. -/
  third (P : D.PathOn) (S : Set (D.Generator i l)) :
    σ.differential m P S = σ'.differential m P S
  /-- Triangles. -/
  product (K : D.FamilyOn) (S₁ : Set (D.Generator i j)) (S₂ : Set (D.Generator j l))
    (S₃ : Set (D.Generator i l)) : σ.product m K S₁ S₂ S₃ = σ'.product m K S₁ S₂ S₃
  /-- Parities. -/
  parity {a b : Fin N} (x : D.Generator a b) : σ.parity _ _ x = σ'.parity _ _ x

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {P Q R : D.PathOn}

namespace HaveSameCounts

variable (h : HaveSameCounts σ σ' m i j l)
include h

/-- **Morphisms of hat tops in the second corner** for such rules. -/
theorem exists_isUpperHom {hjl : j ≠ l} {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    {φ : (σ'.pathComplex m P S₁).group ⟶ (σ'.pathComplex m R S₃).group}
    (hφ : σ'.IsUpperHom Δ m hjl P R φ) : ∃ ψ, σ.IsUpperHom Δ m hjl P R ψ ∧
      ψ ≫ ClassComplex.hom _ (isCarriedBy_pathComplex (h.third R S₃)).isMap =
        ClassComplex.hom _ (isCarriedBy_pathComplex (h.first P S₁)).isMap ≫ φ := by
  obtain ⟨Q, K, θ, f, hQ, hK, hθ, rfl⟩ := hφ
  have e : σ.upperMap m K S₁ S₃ θ = σ'.upperMap m K S₁ S₃ θ :=
    congrArg (·.flip θ) (h.product K S₁ _ S₃)
  have k₁ := isCarriedBy_pathComplex (h.first P S₁)
  have k₃ := isCarriedBy_pathComplex (h.third R S₃)
  have hff : ∀ (x : S₁) (v : S₃), σ'.upperMap m K S₁ S₃ θ (.single (id x) 1) (id v) =
      ((1 : S₁ → ℤˣ) x : ℤ) * ((1 : S₃ → ℤˣ) v : ℤ) * σ.upperMap m K S₁ S₃ θ (.single x 1) v :=
    fun x v => by
      rw [e]
      simp
  have hm := k₁.isMap_of k₃ hff (fun _ v _ => ⟨v, rfl⟩) f
  refine ⟨_, ⟨Q, K, θ, hm, hQ, hK, ⟨hθ.1, ?_⟩, rfl⟩,
    k₁.hom_comp_hom_of k₃ hff (fun _ v _ => ⟨v, rfl⟩) hm f⟩
  rw [h.second]
  exact hθ.2

/-- **Morphisms of hat tops in the first corner** for such rules. -/
theorem exists_isLowerHom {hij : i ≠ j} {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    {φ : (σ'.pathComplex m Q S₂).group ⟶ (σ'.pathComplex m R S₃).group}
    (hφ : σ'.IsLowerHom Δ m hij Q R φ) : ∃ ψ, σ.IsLowerHom Δ m hij Q R ψ ∧
      ψ ≫ ClassComplex.hom _ (isCarriedBy_pathComplex (h.third R S₃)).isMap =
        ClassComplex.hom _ (isCarriedBy_pathComplex (h.second Q S₂)).isMap ≫ φ := by
  obtain ⟨P, K, θ, n, f, hP, hK, hθ, hn, rfl⟩ := hφ
  have hs : ∀ {a b : Fin N} (S : Set (D.Generator a b)), σ.involution S = σ'.involution S :=
    fun S => congrArg (Finsupp.linearCombination ℤ) (funext fun x => by rw [h.parity])
  have e : σ.lowerMap m K S₂ S₃ n θ = σ'.lowerMap m K S₂ S₃ n θ :=
    congrArg₂ (fun f g => LinearMap.comp (f θ) (g ^ n)) (h.product K _ S₂ S₃) (hs S₂)
  have k₂ := isCarriedBy_pathComplex (h.second Q S₂)
  have k₃ := isCarriedBy_pathComplex (h.third R S₃)
  have hff : ∀ (y : S₂) (v : S₃), σ'.lowerMap m K S₂ S₃ n θ (.single (id y) 1) (id v) =
      ((1 : S₂ → ℤˣ) y : ℤ) * ((1 : S₃ → ℤˣ) v : ℤ) * σ.lowerMap m K S₂ S₃ n θ (.single y 1) v :=
    fun y v => by
      rw [e]
      simp
  have hm := k₂.isMap_of k₃ hff (fun _ v _ => ⟨v, rfl⟩) f
  refine ⟨_, ⟨P, K, θ, n, hm, hP, hK, ⟨hθ.1, ?_⟩, ?_, rfl⟩,
    k₂.hom_comp_hom_of k₃ hff (fun _ v _ => ⟨v, rfl⟩) hm f⟩
  · rw [h.first]
    exact hθ.2
  · rw [HasParity, h.first, hs]
    exact hn

end HaveSameCounts

end SignRule

variable {W : C(D.Surface, Circle)} {A B : Set (Fin D.d → Circle → D.Surface)}

/-- Of the families that count for the twist only those of the discs and triangles matter. -/
theorem haveSameCounts_classTwist (hi : D.curve i ∈ A ↔ D.curve i ∈ B)
    (hj : D.curve j ∈ A ↔ D.curve j ∈ B) (hl : D.curve l ∈ A ↔ D.curve l ∈ B) (σ : SignRule _ _) :
    SignRule.HaveSameCounts (σ.twist (classTwist W A)) (σ.twist (classTwist W B)) m i j l where
  first _ _ := congrArg matrixMap (funext₂ fun _ _ => finsum_congr fun t =>
    congrArg (fun s : ℤˣ => (s : ℤ) * σ.disc t.1) (disc_classTwist_congr hi hj t.1.1.1))
  second _ _ := congrArg matrixMap (funext₂ fun _ _ => finsum_congr fun t =>
    congrArg (fun s : ℤˣ => (s : ℤ) * σ.disc t.1) (disc_classTwist_congr hj hl t.1.1.1))
  third _ _ := congrArg matrixMap (funext₂ fun _ _ => finsum_congr fun t =>
    congrArg (fun s : ℤˣ => (s : ℤ) * σ.disc t.1) (disc_classTwist_congr hi hl t.1.1.1))
  product _ _ _ _ := congrArg productMap (funext fun _ => funext₂ fun _ _ => finsum_congr fun t =>
    congrArg (fun s : ℤˣ => (s : ℤ) * σ.triangle t.1) (triangle_classTwist_congr hi hj hl t.1.1.1))
  parity _ := rfl

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}
  (H : IsSideSetting D m .hat T T' S) {P Q R : D.PathOn}
include H

/-- **Changes of the upper circles** are unique. -/
theorem eq_upper_of_isSideSetting (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (hiA : D.curve i ∈ A)
    (hjA : D.curve j ∉ A) (hlA : D.curve l ∉ A) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R φ') : φ = φ' := by
  have h := haveSameCounts_classTwist (W := W) (m := m) (A := {D.curve i}) (B := A)
    (iff_of_true rfl hiA) (iff_of_false (curve_ne D hij) hjA) (iff_of_false (curve_ne D hil) hlA)
    (absoluteRule _ _)
  obtain ⟨ψ, hψ, e⟩ := h.exists_isUpperHom hφ
  obtain ⟨ψ', hψ', e'⟩ := h.exists_isUpperHom hφ'
  obtain rfl := eq_upper (fun a ha b hb => iff_of_false ha hb) (H.halfUpper hi) hj hl
    (H.matches_upper hi hj hl hjl) (H.matches_upper hi hl hj hjl.symm) hP hR hψ hψ'
  have := (SignRule.isCarriedBy_pathComplex (h.first P (S i j))).isIso_hom fun x => ⟨x, rfl⟩
  exact (cancel_epi _).1 (e.symm.trans e')

/-- **Changes of the upper circles** are isomorphisms. -/
theorem isIso_upper_of_isSideSetting (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (hiA : D.curve i ∈ A)
    (hjA : D.curve j ∉ A) (hlA : D.curve l ∉ A) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R φ) : IsIso φ := by
  have h := haveSameCounts_classTwist (W := W) (m := m) (A := {D.curve i}) (B := A)
    (iff_of_true rfl hiA) (iff_of_false (curve_ne D hij) hjA) (iff_of_false (curve_ne D hil) hlA)
    (absoluteRule _ _)
  obtain ⟨ψ, hψ, e⟩ := h.exists_isUpperHom hφ
  have : IsIso ψ := isIso_upper (fun a ha b hb => iff_of_false ha hb) (H.halfUpper hi) hj hl
    (H.matches_upper hi hj hl hjl) (H.matches_upper hi hl hj hjl.symm) hP hR hψ
  have := (SignRule.isCarriedBy_pathComplex (h.first P (S i j))).isIso_hom fun x => ⟨x, rfl⟩
  have := (SignRule.isCarriedBy_pathComplex (h.third R (S i l))).isIso_hom fun x => ⟨x, rfl⟩
  exact isIso_of_comp_eq e

/-- **Changes of the lower circles** are unique. -/
theorem eq_lower_of_isSideSetting (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (hiA : D.curve i ∈ A)
    (hjA : D.curve j ∈ A) (hlA : D.curve l ∉ A) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S j l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hij Q R φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hij Q R φ') : φ = φ' := by
  have h := haveSameCounts_classTwist (W := W) (m := m) (A := {D.curve l}ᶜ) (B := A)
    (iff_of_true (curve_ne D hil.symm) hiA) (iff_of_true (curve_ne D hjl.symm) hjA)
    (iff_of_false (fun h => h rfl) hlA) (absoluteRule _ _)
  obtain ⟨ψ, hψ, e⟩ := h.exists_isLowerHom hφ
  obtain ⟨ψ', hψ', e'⟩ := h.exists_isLowerHom hφ'
  obtain rfl := eq_lower (fun a ha b hb => iff_of_true ha hb) (H.halfLower hl) hj hi
    (H.matches_lower hj hi hl hij.symm) (H.matches_lower hi hj hl hij) hQ hR hψ hψ'
  have := (SignRule.isCarriedBy_pathComplex (h.second Q (S j l))).isIso_hom fun x => ⟨x, rfl⟩
  exact (cancel_epi _).1 (e.symm.trans e')

/-- **Changes of the lower circles** are isomorphisms. -/
theorem isIso_lower_of_isSideSetting (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (hiA : D.curve i ∈ A)
    (hjA : D.curve j ∈ A) (hlA : D.curve l ∉ A) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S j l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i l)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hij Q R φ) : IsIso φ := by
  have h := haveSameCounts_classTwist (W := W) (m := m) (A := {D.curve l}ᶜ) (B := A)
    (iff_of_true (curve_ne D hil.symm) hiA) (iff_of_true (curve_ne D hjl.symm) hjA)
    (iff_of_false (fun h => h rfl) hlA) (absoluteRule _ _)
  obtain ⟨ψ, hψ, e⟩ := h.exists_isLowerHom hφ
  have : IsIso ψ := isIso_lower (fun a ha b hb => iff_of_true ha hb) (H.halfLower hl) hj hi
    (H.matches_lower hj hi hl hij.symm) (H.matches_lower hi hj hl hij) hQ hR hψ
  have := (SignRule.isCarriedBy_pathComplex (h.second Q (S j l))).isIso_hom fun x => ⟨x, rfl⟩
  have := (SignRule.isCarriedBy_pathComplex (h.third R (S i l))).isIso_hom fun x => ⟨x, rfl⟩
  exact isIso_of_comp_eq e

end RefinedNotions.SignedNaturality
