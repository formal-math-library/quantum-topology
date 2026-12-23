/-
Changes of circles are isomorphisms of groups with signs and respect changes of paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FaceHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TranslateInverses
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TamedLabels
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SideTops

/-!
# Changes of circles

Let some families of circles be related by isotopies and handleslides, and let the triangles of two
of them respect closed sets of generators of their pairs with one more family.  Each two regular
paths of these pairs have exactly one morphism of hat tops.  It is an isomorphism, its inverse is
the morphism back, and composites with changes of the first path are the morphisms of other paths.
This holds for the absolute signs twisted by a map to the circle for which all other families count,
or none of them.

## Main results

* `RefinedNotions.SignedNaturality.exists_upper`, `RefinedNotions.SignedNaturality.exists_lower`: the
  morphisms.
* `RefinedNotions.SignedNaturality.comp_eq_id_upper`, `RefinedNotions.SignedNaturality.comp_eq_id_lower`:
  there and back.
* `RefinedNotions.SignedNaturality.isIso_upper`, `RefinedNotions.SignedNaturality.isIso_lower`:
  isomorphisms.
* `RefinedNotions.SignedNaturality.eq_upper`, `RefinedNotions.SignedNaturality.eq_lower`: uniqueness.
* `RefinedNotions.SignedNaturality.change_comp_upper`,
  `RefinedNotions.SignedNaturality.change_comp_lower`: changes of paths.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis
open FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The families of a multi-diagram are different. -/
theorem curve_ne {N : ℕ} (D : MultiDiagram N) {i j : Fin N} (hij : i ≠ j) :
    D.curve j ≠ D.curve i :=
  upper_notMem (D.pair i j hij)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- Related families have hat tops for the twisted signs. -/
theorem hasTops_of_isHalfSetting {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
    {m : Fin D.k} {f : Flavour} {T : Set (Fin N)} {i : Fin N}
    {S : ∀ b : Fin N, Set (D.Generator i b)} (H : IsHalfSetting D m f i T S)
    (W : C(D.Surface, Circle)) {A : Set (Fin D.d → Circle → D.Surface)}
    (hA : ∀ a, a ≠ D.curve i → ∀ b, b ≠ D.curve i → (a ∈ A ↔ b ∈ A)) :
    HasTops ((absoluteRule _ _).twist (classTwist W A)) Δ m T :=
  (hasTops_of_isSide D Δ m T H.one H.side).twist W fun a ha b hb =>
    hA _ (curve_ne D (H.ne a ha)) _ (curve_ne D (H.ne b hb))

section Three

variable {M : MultiDiagram 3} {m : Fin M.k} {S : ∀ b : Fin 3, Set (M.Generator 0 b)}
  {Δ : MultiAnalyticData M} {W : C(M.Surface, Circle)} {A : Set (Fin M.d → Circle → M.Surface)}
  (hA : ∀ a, a ≠ M.curve 0 → ∀ b, b ≠ M.curve 0 → (a ∈ A ↔ b ∈ A))
  (H : IsHalfSetting M m .hat 0 {1, 2} S)
  (h₁ : ∀ y ∈ torsionGenerators M m 1 2, MatchesAlong y (S 1) (S 2))
  (h₂ : ∀ y ∈ torsionGenerators M m 2 1, MatchesAlong y (S 2) (S 1))
  {h01 : (0 : Fin 3) ≠ 1} {h02 : (0 : Fin 3) ≠ 2} {h12 : (1 : Fin 3) ≠ 2} {P R : M.PathOn}
include hA H h₁ h₂

/-- Changes of the upper circles of three families. -/
theorem comp_eq_id_upper_three (hP : Δ.IsRegularPath 3 0 1 h01 P)
    (hR : Δ.IsRegularPath 3 0 2 h02 R)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S 1)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S 2)).group}
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S 2)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S 1)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m h12 P R φ)
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m h12.symm R P ψ) :
    φ ≫ ψ = 𝟙 _ := by
  obtain ⟨c, h, Δ', S', hg, hV, -, W', H'⟩ := H.exists_addTranslate Δ
  obtain ⟨Q, K, θ, f, hQ, hK, hθ, rfl⟩ := hφ.of_subset hg hV hP hR
  obtain ⟨Q', K', θ', f', hQ', hK', hθ', rfl⟩ := hψ.of_subset hg hV hR hP
  replace hP := isRegularPath_of_subset hg hV hP
  replace hR := isRegularPath_of_subset hg hV hR
  exact comp_eq_id_upper_of_isTranslatePair (D := M.addFamily h) (Δ := Δ') (i := 0) (j := 1)
    (l := 2) (o := 3) (hij := by decide) (hil := by decide) (hjl := by decide) H'
    (hasTops_of_isHalfSetting Δ' H' W hA) (by simp) (by simp) (by simp) (by decide) h₁ h₂
    (by decide) W' ⟨hP.path, hP.regular, hP.regular_reverse⟩
    ⟨hR.path, hR.regular, hR.regular_reverse⟩
    ⟨Q, K, θ, f, ⟨hQ.path, hQ.regular, hQ.regular_reverse⟩, hK, ⟨hθ.1, hθ.2⟩, rfl⟩
    ⟨Q', K', θ', f', ⟨hQ'.path, hQ'.regular, hQ'.regular_reverse⟩, hK', ⟨hθ'.1, hθ'.2⟩, rfl⟩

/-- Changes of the lower circles of three families. -/
theorem comp_eq_id_lower_three (hP : Δ.IsRegularPath 3 1 0 h01.symm P)
    (hR : Δ.IsRegularPath 3 2 0 h02.symm R)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (swapSet (S 1))).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (swapSet (S 2))).group}
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (swapSet (S 2))).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (swapSet (S 1))).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m h12.symm P R φ)
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m h12 R P ψ) :
    φ ≫ ψ = 𝟙 _ := by
  obtain ⟨c, h, Δ', S', hg, hV, W', -, H'⟩ := H.exists_addTranslate Δ
  obtain ⟨Q, K, θ, n, f, hQ, hK, hθ, hn, rfl⟩ := hφ.of_subset hg hV hP hR
  obtain ⟨Q', K', θ', n', f', hQ', hK', hθ', hn', rfl⟩ := hψ.of_subset hg hV hR hP
  replace hP := isRegularPath_of_subset hg hV hP
  replace hR := isRegularPath_of_subset hg hV hR
  exact comp_eq_id_lower_of_isTranslatePair (D := M.addFamily h) (Δ := Δ') (i := 0) (j := 1)
    (l := 2) (o := 3) (hij := by decide) (hil := by decide) (hjl := by decide) H'
    (hasTops_of_isHalfSetting Δ' H' W hA) (by simp) (by simp) (by simp) (by decide) h₁ h₂
    (by decide) W' ⟨hP.path, hP.regular, hP.regular_reverse⟩
    ⟨hR.path, hR.regular, hR.regular_reverse⟩
    ⟨Q, K, θ, n, f, ⟨hQ.path, hQ.regular, hQ.regular_reverse⟩, hK, ⟨hθ.1, hθ.2⟩, hn, rfl⟩
    ⟨Q', K', θ', n', f', ⟨hQ'.path, hQ'.regular, hQ'.regular_reverse⟩, hK', ⟨hθ'.1, hθ'.2⟩, hn',
      rfl⟩

end Three

section General

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {T : Set (Fin N)}
  {i j l : Fin N} {W : C(D.Surface, Circle)} {A : Set (Fin D.d → Circle → D.Surface)}
  (hA : ∀ a, a ≠ D.curve i → ∀ b, b ≠ D.curve i → (a ∈ A ↔ b ∈ A))
  {S : ∀ b : Fin N, Set (D.Generator i b)} (H : IsHalfSetting D m .hat i T S) (hj : j ∈ T)
  (hl : l ∈ T) {hij : i ≠ j} {hji : j ≠ i} {hil : i ≠ l} {hli : l ≠ i} {hjl : j ≠ l}
  {hlj : l ≠ j} {P P' R R' : D.PathOn}
include hA H hj hl

/-- **Changes of the upper circles** exist. -/
theorem exists_upper (hjl : j ≠ l) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) : ∃ φ, ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom
      Δ m hjl (S₁ := S j) (S₃ := S l) P R φ :=
  have ⟨_, hQ⟩ := exists_regularPath Δ hjl
  SignRule.exists_isUpperHom (isLawful_twist_absoluteRule _ m) (isUpperCorner H Δ hj hl hjl) hP hR
    hQ ((hasTops_of_isHalfSetting Δ H W hA).hasHatTop hj hl hQ)

/-- **Changes of the lower circles** exist. -/
theorem exists_lower (hjl : j ≠ l) (hP : Δ.IsRegularPath 3 l i hli P)
    (hR : Δ.IsRegularPath 3 j i hji R) :
    ∃ φ, ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hjl (S₂ := swapSet (S l))
      (S₃ := swapSet (S j)) P R φ :=
  have ⟨_, hQ⟩ := exists_regularPath Δ hjl
  SignRule.exists_isLowerHom (isLawful_twist_absoluteRule _ m) (isLowerCorner H Δ hj hl hjl) hP hR
    hQ ((hasTops_of_isHalfSetting Δ H W hA).hasHatTop hj hl hQ)

variable (h₁ : ∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l))
  (h₂ : ∀ y ∈ torsionGenerators D m l j, MatchesAlong y (S l) (S j))
include h₁ h₂

section Upper

variable (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
  {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S j)).group ⟶
    (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S l)).group}
  (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R φ)
include hP hR hφ

/-- **Changes of the upper circles** there and back. -/
theorem comp_eq_id_upper
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S j)).group}
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl.symm R P ψ) :
    φ ≫ ψ = 𝟙 _ := by
  have hn : 2 ≤ 3 := by norm_num
  have he := injective_vec₃ hij hjl hil
  have hT' : ∀ a ∈ ({1, 2} : Set (Fin 3)), ![i, j, l] a ∈ T := by
    rintro a (rfl | rfl)
    exacts [hj, hl]
  exact comp_eq_id_upper_three (M := D.face ![i, j, l] he hn) (Δ := Δ.face _ he hn) hA
    (IsHalfSetting.face he hn hT' (a := 0) H) h₁ h₂ (h01 := by decide) (h02 := by decide)
    (h12 := by decide) ((isRegularPath_face he hn _).2 hP) ((isRegularPath_face he hn _).2 hR)
    ((SignRule.isUpperHom_face_iff he hn (a := 0) (b := 1) (c := 2) (hab := by decide)).2 hφ)
    ((SignRule.isUpperHom_face_iff he hn (a := 0) (b := 2) (c := 1) (hab := by decide)).2 hψ)

/-- **Changes of the upper circles** are isomorphisms. -/
theorem isIso_upper : IsIso φ :=
  have ⟨ψ, hψ⟩ := exists_upper hA H hl hj hjl.symm hR hP
  ⟨ψ, comp_eq_id_upper hA H hj hl h₁ h₂ hP hR hφ hψ,
    comp_eq_id_upper hA H hl hj h₂ h₁ hR hP hψ hφ⟩

/-- **Changes of the upper circles** are unique. -/
theorem eq_upper {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S l)).group}
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P R φ') : φ = φ' := by
  obtain ⟨ψ, hψ⟩ := exists_upper hA H hl hj hjl.symm hR hP
  rw [← Category.comp_id φ, ← comp_eq_id_upper hA H hl hj h₂ h₁ hR hP hψ hφ', ← Category.assoc,
    comp_eq_id_upper hA H hj hl h₁ h₂ hP hR hφ hψ, Category.id_comp]

/-- **Changes of the upper circles** after changes of paths. -/
theorem change_comp_upper (hP' : Δ.IsRegularPath 3 i j hij P')
    {κ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S j)).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (S j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S l)).group}
    (hκ : IsPathChange (classTwist W A) Δ m hij P' P κ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P' R φ') :
    κ ≫ φ = φ' := by
  obtain ⟨ψ, hψ⟩ := exists_upper hA H hl hj hjl.symm hR hP'
  have h := comp_eq_id_upper hA H hl hj h₂ h₁ hR hP
    (hψ.comp_change (isUpperCorner H Δ hl hj hjl.symm).product hR hκ) hφ
  have h' := comp_eq_id_upper hA H hj hl h₁ h₂ hP' hR hφ' hψ
  rw [← Category.comp_id φ', ← h, ← Category.assoc φ', ← Category.assoc φ', h', Category.id_comp]

end Upper

section Lower

variable (hP : Δ.IsRegularPath 3 j i hji P) (hR : Δ.IsRegularPath 3 l i hli R)
  {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (swapSet (S j))).group ⟶
    (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (swapSet (S l))).group}
  (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hlj P R φ)
include hP hR hφ

/-- **Changes of the lower circles** there and back. -/
theorem comp_eq_id_lower
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (swapSet (S l))).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (swapSet (S j))).group}
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hjl R P ψ) :
    φ ≫ ψ = 𝟙 _ := by
  have hn : 2 ≤ 3 := by norm_num
  have he := injective_vec₃ hji.symm hlj.symm hli.symm
  have hT' : ∀ a ∈ ({1, 2} : Set (Fin 3)), ![i, j, l] a ∈ T := by
    rintro a (rfl | rfl)
    exacts [hj, hl]
  exact comp_eq_id_lower_three (M := D.face ![i, j, l] he hn) (Δ := Δ.face _ he hn) hA
    (IsHalfSetting.face he hn hT' (a := 0) H) h₁ h₂ (h01 := by decide) (h02 := by decide)
    (h12 := by decide) ((isRegularPath_face he hn _).2 hP) ((isRegularPath_face he hn _).2 hR)
    ((SignRule.isLowerHom_face_iff he hn (a := 2) (b := 1) (c := 0) (hbc := by decide)).2 hφ)
    ((SignRule.isLowerHom_face_iff he hn (a := 1) (b := 2) (c := 0) (hbc := by decide)).2 hψ)

/-- **Changes of the lower circles** are isomorphisms. -/
theorem isIso_lower : IsIso φ :=
  have ⟨ψ, hψ⟩ := exists_lower hA H hj hl hlj.symm hR hP
  ⟨ψ, comp_eq_id_lower hA H hj hl h₁ h₂ hP hR hφ hψ,
    comp_eq_id_lower hA H hl hj h₂ h₁ hR hP hψ hφ⟩

/-- **Changes of the lower circles** are unique. -/
theorem eq_lower
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (swapSet (S j))).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (swapSet (S l))).group}
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hlj P R φ') :
    φ = φ' := by
  obtain ⟨ψ, hψ⟩ := exists_lower hA H hj hl hlj.symm hR hP
  rw [← Category.comp_id φ, ← comp_eq_id_lower hA H hl hj h₂ h₁ hR hP hψ hφ', ← Category.assoc,
    comp_eq_id_lower hA H hj hl h₁ h₂ hP hR hφ hψ, Category.id_comp]

/-- **Changes of the lower circles** after changes of paths. -/
theorem change_comp_lower (hP' : Δ.IsRegularPath 3 j i hji P')
    {κ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (swapSet (S j))).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (swapSet (S j))).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P' (swapSet (S j))).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (swapSet (S l))).group}
    (hκ : IsPathChange (classTwist W A) Δ m hji P' P κ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hlj P' R φ') :
    κ ≫ φ = φ' := by
  obtain ⟨ψ, hψ⟩ := exists_lower hA H hj hl hlj.symm hR hP'
  have h := comp_eq_id_lower hA H hl hj h₂ h₁ hR hP
    (hψ.comp_change (isLowerCorner H Δ hj hl hlj.symm).product hR hκ) hφ
  have h' := comp_eq_id_lower hA H hj hl h₁ h₂ hP' hR hφ' hψ
  rw [← Category.comp_id φ', ← h, ← Category.assoc φ', ← Category.assoc φ', h', Category.id_comp]

end Lower

end General

end RefinedNotions.SignedNaturality
