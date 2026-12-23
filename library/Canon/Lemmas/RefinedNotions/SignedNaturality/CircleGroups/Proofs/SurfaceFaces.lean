/-
Changes of circles over marked surfaces for some of the families.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideUniqueness
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.TripleHoms

/-!
# Changes of circles for some of the families

The signs of triangles are twisted by a map to the circle for which the edges on some families
count.  For a change of circles only the three families of its triangles matter, and it is such a
change for each choice of some of the families with these three.

## Main results

* `RefinedNotions.SignedNaturality.IsSurfaceUpperHom.congr`,
  `RefinedNotions.SignedNaturality.IsSurfaceLowerHom.congr`: other families that count.
* `RefinedNotions.SignedNaturality.IsSurfaceUpperHom.face`,
  `RefinedNotions.SignedNaturality.IsSurfaceLowerHom.face`: some of the families.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Composites of carried complexes without signs. -/
theorem ClassComplex.IsCarriedBy.hom_comp_hom_one {A B C : ClassComplex} {ι : A.basis → B.basis}
    {κ : B.basis → C.basis} (h : A.IsCarriedBy B ι 1) (h' : B.IsCarriedBy C κ 1)
    (h'' : A.IsCarriedBy C (κ ∘ ι) 1) :
    hom _ h.isMap ≫ hom _ h'.isMap = hom _ h''.isMap := by
  rw [h.hom_comp_hom h']
  congr 1

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {W : C(M.Surface, Circle)} {T T' : Set (Fin N)} {m : Fin M.k}
  {X : MarkedSurface M.Surface}

/-- Of the families that count only those of the triangles matter. -/
theorem haveSameCounts_sideRule (hi : i ∈ T ↔ i ∈ T') (hj : j ∈ T ↔ j ∈ T') (hl : l ∈ T ↔ l ∈ T') :
    SignRule.HaveSameCounts (D := markedMulti M X) (sideRule W T X) (sideRule W T' X) m i j l :=
  have h := injective_curve (markedMulti M X)
  haveSameCounts_classTwist (D := markedMulti M X)
    (h.mem_set_image.trans (hi.trans h.mem_set_image.symm))
    (h.mem_set_image.trans (hj.trans h.mem_set_image.symm))
    (h.mem_set_image.trans (hl.trans h.mem_set_image.symm)) _

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData M}

/-- Changes of the upper circles depend on the families of the triangles only. -/
theorem IsSurfaceUpperHom.congr {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}
    (hi : i ∈ T) (hj : j ∉ T) (hl : l ∉ T) (hi' : i ∈ T') (hj' : j ∉ T') (hl' : l ∉ T')
    {P R : MarkedPath (M := M) X} {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ) :
    IsSurfaceUpperHom W T' m hij hjl hil S₁ S₃ Δ P R φ := by
  obtain ⟨ψ, h, h', hψ, e⟩ := hφ
  have hc := haveSameCounts_sideRule (M := M) (W := W) (m := m) (X := X) (iff_of_true hi' hi)
    (iff_of_false hj' hj) (iff_of_false hl' hl)
  obtain ⟨ψ', hψ', e'⟩ := hc.exists_isUpperHom (D := markedMulti M X) hψ
  have k := isCarriedBy_surfaceComplex (W := W) (m := m) hij hi' hj' P S₁
  have k' := isCarriedBy_surfaceComplex (W := W) (m := m) hil hi' hl' R S₃
  refine ⟨ψ', k, k', hψ', ?_⟩
  have c₃ := SignRule.isCarriedBy_pathComplex (D := markedMulti M X)
    (hc.third R (markedPoint M X i l '' S₃))
  have c₁ := SignRule.isCarriedBy_pathComplex (D := markedMulti M X)
    (hc.first P (markedPoint M X i j '' S₁))
  have := c₃.mono_hom
  rw [← cancel_mono (ClassComplex.hom _ c₃.isMap), Category.assoc, Category.assoc, e',
    k'.hom_comp_hom_one c₃ h', ← Category.assoc, k.hom_comp_hom_one c₁ h]
  exact e

/-- Changes of the lower circles depend on the families of the triangles only. -/
theorem IsSurfaceLowerHom.congr {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}
    (hi : i ∈ T) (hj : j ∈ T) (hl : l ∉ T) (hi' : i ∈ T') (hj' : j ∈ T') (hl' : l ∉ T')
    {Q R : MarkedPath (M := M) X} {φ : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q R φ) :
    IsSurfaceLowerHom W T' m hij hjl hil S₂ S₃ Δ Q R φ := by
  obtain ⟨ψ, h, h', hψ, e⟩ := hφ
  have hc := haveSameCounts_sideRule (M := M) (W := W) (m := m) (X := X) (iff_of_true hi' hi)
    (iff_of_true hj' hj) (iff_of_false hl' hl)
  obtain ⟨ψ', hψ', e'⟩ := hc.exists_isLowerHom (D := markedMulti M X) hψ
  have k := isCarriedBy_surfaceComplex (W := W) (m := m) hjl hj' hl' Q S₂
  have k' := isCarriedBy_surfaceComplex (W := W) (m := m) hil hi' hl' R S₃
  refine ⟨ψ', k, k', hψ', ?_⟩
  have c₃ := SignRule.isCarriedBy_pathComplex (D := markedMulti M X)
    (hc.third R (markedPoint M X i l '' S₃))
  have c₂ := SignRule.isCarriedBy_pathComplex (D := markedMulti M X)
    (hc.second Q (markedPoint M X j l '' S₂))
  have := c₃.mono_hom
  rw [← cancel_mono (ClassComplex.hom _ c₃.isMap), Category.assoc, Category.assoc, e',
    k'.hom_comp_hom_one c₃ h', ← Category.assoc, k.hom_comp_hom_one c₂ h]
  exact e

section Face

variable {n : ℕ} {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n) {a b c : Fin n}
  {hab : a ≠ b} {hbc : b ≠ c} {hac : a ≠ c} {B : Set (Fin n)}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The signs for some of the families. -/
theorem sideRule_face : sideRule (M := M.face e he hn) W B X = sideRule (M := M) W (e '' B) X := by
  rw [sideRule, sideRule, image_image]

include he hn in
/-- Regular paths are regular for some of the families. -/
theorem isRegularPath_marked_face {P : MarkedPath (M := M) X}
    (h : (markedMultiData X Δ).IsRegularPath 3 (e a) (e b) (he.ne hab) P) :
    (markedMultiData (M := M.face e he hn) X (Δ.face e he hn)).IsRegularPath 3 a b hab P := by
  rw [markedMultiData_face]
  exact (isRegularPath_face he hn hab).2 h

/-- **Changes of the upper circles** are such for some of the families. -/
theorem IsSurfaceUpperHom.face {S₁ : Set (M.Generator (e a) (e b))}
    {S₃ : Set (M.Generator (e a) (e c))} {P R : MarkedPath (M := M) X}
    {φ : (surfaceComplex (M.pair (e a) (e b) (he.ne hab)) W m S₁ P).group ⟶
      (surfaceComplex (M.pair (e a) (e c) (he.ne hac)) W m S₃ R).group}
    (hφ : IsSurfaceUpperHom (M := M) W (e '' B) m (he.ne hab) (he.ne hbc) (he.ne hac) S₁ S₃ Δ P R
      φ) : IsSurfaceUpperHom (M := M.face e he hn) (i := a) (j := b) (l := c) W B m hab hbc hac S₁
        S₃ (Δ.face e he hn) P R φ := by
  obtain ⟨ψ, h, h', hψ, hh⟩ := hφ
  have key : ∀ σ : SignRule X.Carrier M.d, σ = sideRule (M := M) W (e '' B) X →
      ∃ (ψ : (SignRule.pathComplex (D := markedMulti M X) σ m P
          (markedPoint M X (e a) (e b) '' S₁)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
            σ m R (markedPoint M X (e a) (e c) '' S₃)).group)
        (h : (surfaceComplex (M.pair (e a) (e b) (he.ne hab)) W m S₁ P).IsCarriedBy
          (SignRule.pathComplex (D := markedMulti M X) σ m P (markedPoint M X (e a) (e b) '' S₁))
          ((markedPoint M X (e a) (e b)).image S₁) 1)
        (h' : (surfaceComplex (M.pair (e a) (e c) (he.ne hac)) W m S₃ R).IsCarriedBy
          (SignRule.pathComplex (D := markedMulti M X) σ m R (markedPoint M X (e a) (e c) '' S₃))
          ((markedPoint M X (e a) (e c)).image S₃) 1),
        SignRule.IsUpperHom (D := (markedMulti M X).face e he hn) (i := a) (l := c) σ
            ((markedMultiData X Δ).face e he hn) m hbc P R ψ ∧
          φ ≫ ClassComplex.hom _ h'.isMap = ClassComplex.hom _ h.isMap ≫ ψ := by
    rintro _ rfl
    exact ⟨ψ, h, h', (SignRule.isUpperHom_face_iff he hn (D := markedMulti M X)
      (hab := hab)).2 hψ, hh⟩
  rw [IsSurfaceUpperHom, markedMultiData_face]
  exact key _ (sideRule_face he hn)

/-- **Changes of the lower circles** are such for some of the families. -/
theorem IsSurfaceLowerHom.face {S₂ : Set (M.Generator (e b) (e c))}
    {S₃ : Set (M.Generator (e a) (e c))} {Q R : MarkedPath (M := M) X}
    {φ : (surfaceComplex (M.pair (e b) (e c) (he.ne hbc)) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair (e a) (e c) (he.ne hac)) W m S₃ R).group}
    (hφ : IsSurfaceLowerHom (M := M) W (e '' B) m (he.ne hab) (he.ne hbc) (he.ne hac) S₂ S₃ Δ Q R
      φ) : IsSurfaceLowerHom (M := M.face e he hn) (i := a) (j := b) (l := c) W B m hab hbc hac S₂
        S₃ (Δ.face e he hn) Q R φ := by
  obtain ⟨ψ, h, h', hψ, hh⟩ := hφ
  have key : ∀ σ : SignRule X.Carrier M.d, σ = sideRule (M := M) W (e '' B) X →
      ∃ (ψ : (SignRule.pathComplex (D := markedMulti M X) σ m Q
          (markedPoint M X (e b) (e c) '' S₂)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
            σ m R (markedPoint M X (e a) (e c) '' S₃)).group)
        (h : (surfaceComplex (M.pair (e b) (e c) (he.ne hbc)) W m S₂ Q).IsCarriedBy
          (SignRule.pathComplex (D := markedMulti M X) σ m Q (markedPoint M X (e b) (e c) '' S₂))
          ((markedPoint M X (e b) (e c)).image S₂) 1)
        (h' : (surfaceComplex (M.pair (e a) (e c) (he.ne hac)) W m S₃ R).IsCarriedBy
          (SignRule.pathComplex (D := markedMulti M X) σ m R (markedPoint M X (e a) (e c) '' S₃))
          ((markedPoint M X (e a) (e c)).image S₃) 1),
        SignRule.IsLowerHom (D := (markedMulti M X).face e he hn) (j := b) (l := c) σ
            ((markedMultiData X Δ).face e he hn) m hab Q R ψ ∧
          φ ≫ ClassComplex.hom _ h'.isMap = ClassComplex.hom _ h.isMap ≫ ψ := by
    rintro _ rfl
    exact ⟨ψ, h, h', (SignRule.isLowerHom_face_iff he hn (D := markedMulti M X)
      (hbc := hbc)).2 hψ, hh⟩
  rw [IsSurfaceLowerHom, markedMultiData_face]
  exact key _ (sideRule_face he hn)

end Face

end RefinedNotions.SignedNaturality
