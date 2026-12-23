/-
The factor of a product of hat tops depends on the families of circles alone.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PathChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopParities
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.OddFactors
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.TranslateBlocks
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses

/-!
# Factors of products of hat tops

On a block the product of two free tops over a triangle is a multiple of a free top.  For four
families the products of the factors of either bracketing agree up to a sign, and strips at the top
vertex keep the factor.  So the factor depends neither on the paths at the vertices of the triangle,
nor on the family over it, nor on the data: a small translate serves as fourth family.

## Main definitions

* `RefinedNotions.SignedNaturality.IsTopFactor`: the factors.

## Main results

* `RefinedNotions.SignedNaturality.IsTopFactor.exists_top`: the other path at the top vertex.
* `RefinedNotions.SignedNaturality.IsTopFactor.associated_mul`: the two bracketings.
* `RefinedNotions.SignedNaturality.IsTopFactor.of_isFamilyOver`: the factor depends on the families of
  circles alone.
-/

open Set Function HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (HasProductDegree isTorsionAt_iff_isTorsionGenerator
  exists_isMarkedTranslate)
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree hasDegreeDifference_of_class)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N} {δ : PointedDegree}

/-- With the absolute signs, the products of free tops over the family `K` over the triangle of the
paths `P`, `Q`, `R` are `q` times a free top. -/
def IsTopFactor (δ : PointedDegree) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (P Q R : D.PathOn) (K : D.FamilyOn) : ℤ → Prop :=
  HasFactor ((absoluteRule _ _).differential m P _) (degreeChains δ m hij (D.d / 2))
    ((absoluteRule _ _).differential m Q _) (degreeChains δ m hjl (D.d / 2))
    ((absoluteRule _ _).differential m R _) (degreeChains δ m hil (D.d / 2))
    ((absoluteRule _ _).product m K _ _ (torsionGenerators D m i l))

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} (hδ : IsMoveDegree δ)
  (hp : HasProductDegree δ) (hB : IsBlock D)

/-- The absolute signs are lawful. -/
theorem isLawful_absoluteRule (m : Fin D.k) : (absoluteRule D.Surface D.d).IsLawful m :=
  SignRule.twist_one (absoluteRule D.Surface D.d) ▸ isLawful_twist_absoluteRule 1 m

section Three

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {P Q R R' : D.PathOn} {K : D.FamilyOn} {q : ℤ}
  (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
  (hR : Δ.IsRegularPath 3 i l hil R) (hK : IsFamilyOver Δ i j l P Q R K)
include hB hP hQ hR hK

include hp in
/-- The products over a triangle are products of marked cycles. -/
theorem isMarkedProduct_of_isFamilyOver : IsMarkedProduct ((absoluteRule _ _).differential m P _)
    (degreeChains δ m hij (D.d / 2)) ((absoluteRule _ _).differential m Q _)
    (degreeChains δ m hjl (D.d / 2)) ((absoluteRule _ _).differential m R _)
    (degreeChains δ m hil (D.d / 2))
    ((absoluteRule _ _).product m K _ _ (torsionGenerators D m i l)) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  exact (isLawful_absoluteRule m).isMarkedProduct hB hp hP hQ hR hK

include hδ hp

/-- There is a factor. -/
theorem exists_isTopFactor : ∃ q, IsTopFactor δ m hij hjl hil P Q R K q := by
  obtain ⟨s, hs⟩ := exists_isFreeTop_half hδ hB.k_eq (hB.isAdmissible.pair hij) (hB.joined i j) hP
    (m := m)
  obtain ⟨t, ht⟩ := exists_isFreeTop_half hδ hB.k_eq (hB.isAdmissible.pair hjl) (hB.joined j l) hQ
    (m := m)
  obtain ⟨w, hw⟩ := exists_isFreeTop_half hδ hB.k_eq (hB.isAdmissible.pair hil) (hB.joined i l) hR
    (m := m)
  exact (isMarkedProduct_of_isFamilyOver hp hB hP hQ hR hK).exists_hasFactor hs ht hw

/-- **The factor** is not zero. -/
theorem IsTopFactor.ne_zero (h : IsTopFactor δ m hij hjl hil P Q R K q) : q ≠ 0 := by
  rintro rfl
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  obtain ⟨s, t, w, hs, ht, hw, h⟩ := h
  rw [zero_smul, sub_zero] at h
  exact product_notMem_range hB hP hQ hR hK hδ hp hs ht h

omit hp in
/-- **The other path at the top vertex**: some family has the same factor. -/
theorem IsTopFactor.exists_top (h : IsTopFactor δ m hij hjl hil P Q R K q)
    (hR' : Δ.IsRegularPath 3 i l hil R') :
    ∃ K', IsFamilyOver Δ i j l P Q R' K' ∧ IsTopFactor δ m hij hjl hil P Q R' K' q := by
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have cl := fun {i j : Fin N} (hij : i ≠ j) => isClassClosed_torsionGenerators (D := D) m hij
  have hS := isDiscSetting_hat hB.isAdmissible (cl hil)
  obtain ⟨k, hk⟩ := exists_isRegularJoining hR hR'
  have e := fun R => trianglePaths_fst (D := D) (i := i) P Q R hjl
  have e' := fun R => trianglePaths_snd (D := D) (l := l) P Q R hij
  have e'' := fun R => trianglePaths_top (D := D) (i := i) (l := l) P Q R
  have hF : ∀ {R K}, Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K ↔
      IsFamilyOver Δ i j l P Q R K := fun {R K} => by
    change IsFamilyOver Δ i j l (trianglePaths i l P Q R i j) (trianglePaths i l P Q R j l)
      (trianglePaths i l P Q R i l) K ↔ _
    rw [e, e', e'']
  obtain ⟨K', hK', h'⟩ := exists_product_eq (isProductSetting_hat hB.k_eq hB.isAdmissible (cl hij)
    (cl hjl) (cl hil)) hP hQ (hk.isLowRegularJoining _) (hF.2 hK) 1
  have hd := hk.differential_stripMap (χ := 1) (m := m) hB.k_eq hS
  rw [SignRule.twist_one] at h' hd
  have hb := (hk.hasUnitDiagonal_strips 1 hB.k_eq hS (m := m)).bijective
  refine ⟨K', hF.1 hK', HasFactor.comp h hb hd (fun s => ?_) h'⟩
  refine matrixMap_mem_supported_iff hb.1 fun x v hne => ?_
  obtain ⟨t, ht⟩ := exists_strip_of_strips_ne_zero hne
  have := hδ.classes (D.pair i l hil) hB.k_eq x.1 v.1 _ ((isTorsionAt_iff_isTorsionGenerator
    (E := D.pair i l hil) hB.k_eq m x.1).2 x.2) (hasDegreeDifference_of_class (D := D.pair i l hil)
      hB.k_eq m t.1.1 t.1.2 ht)
  rw [mul_zero, sub_zero, Int.cast_zero, sub_eq_zero] at this
  rw [mem_ofPred_eq, mem_ofPred_eq, this]

end Three

include hδ hp hB

section Four

variable {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o} {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o}

/-- **The two bracketings** of a product have the same factor, up to a sign. -/
theorem IsTopFactor.associated_mul {P R V Q₁ Q₂ Q₃ : D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
    {q₁ q₂ q₃ q₄ : ℤ} (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hV : Δ.IsRegularPath 3 i o hio V) (hQ₁ : Δ.IsRegularPath 3 j l hjl Q₁)
    (hQ₂ : Δ.IsRegularPath 3 l o hlo Q₂) (hQ₃ : Δ.IsRegularPath 3 j o hjo Q₃)
    (hK₁ : IsFamilyOver Δ i j l P Q₁ R K₁) (hK₂ : IsFamilyOver Δ i l o R Q₂ V K₂)
    (hK₃ : IsFamilyOver Δ j l o Q₁ Q₂ Q₃ K₃) (hK₄ : IsFamilyOver Δ i j o P Q₃ V K₄)
    (h₁ : IsTopFactor δ m hij hjl hil P Q₁ R K₁ q₁) (h₂ : IsTopFactor δ m hil hlo hio R Q₂ V K₂ q₂)
    (h₃ : IsTopFactor δ m hjl hlo hjo Q₁ Q₂ Q₃ K₃ q₃)
    (h₄ : IsTopFactor δ m hij hjo hio P Q₃ V K₄ q₄) : Associated (q₁ * q₂) (q₃ * q₄) := by
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo P R V Q₁ Q₂ Q₃
  have hσ := isLawful_absoluteRule m
  obtain ⟨μ, hμ⟩ := hσ.exists_assoc hB hP hQ₁ hQ₂ hR hQ₃ hV hK₁ hK₂ hK₃ hK₄
  refine HasFactor.associated_mul (isMarkedProduct_of_isFamilyOver hp hB hP hQ₁ hR hK₁)
    (isMarkedProduct_of_isFamilyOver hp hB hR hQ₂ hV hK₂)
    (isMarkedProduct_of_isFamilyOver hp hB hQ₁ hQ₂ hQ₃ hK₃)
    (isMarkedProduct_of_isFamilyOver hp hB hP hQ₃ hV hK₄) (fun s t r hs ht hr => ?_) h₁ h₂ h₃ h₄
  have key := fun {r} => isHatTop_iff hδ hB.k_eq (hB.isAdmissible.pair hlo) (hB.joined l o) hQ₂
    (m := m) (θ := r)
  refine ⟨-μ, _, key.1 ((key.2 hr).involution_pow hσ hQ₂ D.d), ?_⟩
  rw [Units.neg_smul, sub_neg_eq_add]
  exact hμ s t r hs.map_eq_zero ht.map_eq_zero hr.map_eq_zero

variable {P P' Q Q' R R' : D.PathOn} {K K' : D.FamilyOn} {q : ℤ}

/-- **The other path at the first vertex**, when there is a fourth family `o`. -/
theorem IsTopFactor.fst_of_four (hio : i ≠ o) (hjo : j ≠ o) (hlo : l ≠ o)
    (hP : Δ.IsRegularPath 3 i j hij P) (hP' : Δ.IsRegularPath 3 i j hij P')
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    (hK : IsFamilyOver Δ i j l P Q R K) (hK' : IsFamilyOver Δ i j l P' Q R K')
    (h : IsTopFactor δ m hij hjl hil P Q R K q) : IsTopFactor δ m hij hjl hil P' Q R K' q := by
  obtain ⟨A, hA⟩ := exists_regularPath Δ hio
  obtain ⟨B, hB₁⟩ := exists_regularPath Δ hjo.symm
  obtain ⟨C, hC⟩ := exists_regularPath Δ hlo.symm
  obtain ⟨K₁, hK₁⟩ := IsBlock.exists_isFamilyOver Δ hio hjo.symm hij hA hB₁ hP
  obtain ⟨K₃, hK₃⟩ := IsBlock.exists_isFamilyOver Δ hjo.symm hjl hlo.symm hB₁ hQ hC
  obtain ⟨K₄, hK₄⟩ := IsBlock.exists_isFamilyOver Δ hio hlo.symm hil hA hC hR
  obtain ⟨q₁, h₁⟩ := exists_isTopFactor hδ hp hB hA hB₁ hP hK₁ (m := m)
  obtain ⟨q₃, h₃⟩ := exists_isTopFactor hδ hp hB hB₁ hQ hC hK₃ (m := m)
  obtain ⟨q₄, h₄⟩ := exists_isTopFactor hδ hp hB hA hC hR hK₄ (m := m)
  obtain ⟨q', h'⟩ := exists_isTopFactor hδ hp hB hP' hQ hR hK' (m := m)
  obtain ⟨K₁', hK₁', h₁'⟩ := h₁.exists_top hδ hB hA hB₁ hP hK₁ hP'
  have e := IsTopFactor.associated_mul hδ hp hB hA hP hR hB₁ hQ hC hK₁ hK hK₃ hK₄ h₁ h h₃ h₄
  have e' := IsTopFactor.associated_mul hδ hp hB hA hP' hR hB₁ hQ hC hK₁' hK' hK₃ hK₄ h₁' h' h₃ h₄
  exact h'.of_associated (((e.trans e'.symm).of_mul_left (.refl _)
    (h₁.ne_zero hδ hp hB hA hB₁ hP hK₁)).symm)

/-- **The other path at the second vertex**, when there is a fourth family `o`. -/
theorem IsTopFactor.snd_of_four (hio : i ≠ o) (hjo : j ≠ o) (hlo : l ≠ o)
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
    (hQ' : Δ.IsRegularPath 3 j l hjl Q') (hR : Δ.IsRegularPath 3 i l hil R)
    (hK : IsFamilyOver Δ i j l P Q R K) (hK' : IsFamilyOver Δ i j l P Q' R K')
    (h : IsTopFactor δ m hij hjl hil P Q R K q) : IsTopFactor δ m hij hjl hil P Q' R K' q := by
  obtain ⟨A, hA⟩ := exists_regularPath Δ hio
  obtain ⟨B, hB₁⟩ := exists_regularPath Δ hjo
  obtain ⟨C, hC⟩ := exists_regularPath Δ hlo.symm
  obtain ⟨K₁, hK₁⟩ := IsBlock.exists_isFamilyOver Δ hij hjo hio hP hB₁ hA
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ hio hlo.symm hil hA hC hR
  obtain ⟨K₃, hK₃⟩ := IsBlock.exists_isFamilyOver Δ hjo hlo.symm hjl hB₁ hC hQ
  obtain ⟨q₁, h₁⟩ := exists_isTopFactor hδ hp hB hP hB₁ hA hK₁ (m := m)
  obtain ⟨q₂, h₂⟩ := exists_isTopFactor hδ hp hB hA hC hR hK₂ (m := m)
  obtain ⟨q₃, h₃⟩ := exists_isTopFactor hδ hp hB hB₁ hC hQ hK₃ (m := m)
  obtain ⟨q', h'⟩ := exists_isTopFactor hδ hp hB hP hQ' hR hK' (m := m)
  obtain ⟨K₃', hK₃', h₃'⟩ := h₃.exists_top hδ hB hB₁ hC hQ hK₃ hQ'
  have e := IsTopFactor.associated_mul hδ hp hB hP hA hR hB₁ hC hQ hK₁ hK₂ hK₃ hK h₁ h₂ h₃ h
  have e' := IsTopFactor.associated_mul hδ hp hB hP hA hR hB₁ hC hQ' hK₁ hK₂ hK₃' hK' h₁ h₂ h₃' h'
  exact h'.of_associated (((e.symm.trans e').of_mul_left (.refl _)
    (h₃.ne_zero hδ hp hB hB₁ hC hQ hK₃)).symm)

/-- **All families over the triangle**, when there is a fourth family `o`. -/
theorem IsTopFactor.of_four (hio : i ≠ o) (hjo : j ≠ o) (hlo : l ≠ o)
    (hP : Δ.IsRegularPath 3 i j hij P) (hP' : Δ.IsRegularPath 3 i j hij P')
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hQ' : Δ.IsRegularPath 3 j l hjl Q')
    (hR : Δ.IsRegularPath 3 i l hil R) (hR' : Δ.IsRegularPath 3 i l hil R')
    (hK : IsFamilyOver Δ i j l P Q R K) (hK' : IsFamilyOver Δ i j l P' Q' R' K')
    (h : IsTopFactor δ m hij hjl hil P Q R K q) : IsTopFactor δ m hij hjl hil P' Q' R' K' q := by
  obtain ⟨K₁, hK₁, h₁⟩ := h.exists_top hδ hB hP hQ hR hK hR'
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ hij hjl hil hP' hQ hR'
  exact (h₁.fst_of_four hδ hp hB hio hjo hlo hP hP' hQ hR' hK₁ hK₂).snd_of_four hδ hp hB hio hjo hlo
    hP' hQ hQ' hR' hK₂ hK'

end Four

omit hB

section Three

variable {M : MultiDiagram 3} {Δ : MultiAnalyticData M} {h01 : (0 : Fin 3) ≠ 1}
  {h12 : (1 : Fin 3) ≠ 2} {h02 : (0 : Fin 3) ≠ 2} {P P' Q Q' R R' : M.PathOn} {K K' : M.FamilyOn}

/-- **All families over the triangle** of three families. -/
theorem IsTopFactor.of_three {m : Fin M.k} {q : ℤ} (hB : IsBlock M)
    (hP : Δ.IsRegularPath 3 0 1 h01 P) (hP' : Δ.IsRegularPath 3 0 1 h01 P')
    (hQ : Δ.IsRegularPath 3 1 2 h12 Q) (hQ' : Δ.IsRegularPath 3 1 2 h12 Q')
    (hR : Δ.IsRegularPath 3 0 2 h02 R) (hR' : Δ.IsRegularPath 3 0 2 h02 R')
    (hK : IsFamilyOver Δ 0 1 2 P Q R K) (hK' : IsFamilyOver Δ 0 1 2 P' Q' R' K')
    (h : IsTopFactor δ m h01 h12 h02 P Q R K q) : IsTopFactor δ m h01 h12 h02 P' Q' R' K' q := by
  obtain ⟨G, u, hF, Δ', hM, -, hg, hV⟩ := exists_isMarkedTranslate M 0 Δ
  have reg := fun {a b : Fin 3} {hab : a ≠ b} {P : M.PathOn} (h : Δ.IsRegularPath 3 a b hab P) =>
    isRegularPath_of_subset (Δ' := forgetFamily Δ') hg hV h
  have fam := fun {P Q R : M.PathOn} {K : M.FamilyOn} (hP : Δ.IsRegularPath 3 0 1 h01 P)
    (hQ : Δ.IsRegularPath 3 1 2 h12 Q) (hR : Δ.IsRegularPath 3 0 2 h02 R)
    (hK : IsFamilyOver Δ 0 1 2 P Q R K) => show IsFamilyOver (forgetFamily Δ') 0 1 2 P Q R K by
      obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq h01 h12 P Q R
      exact isRegularFamily_of_subset hg hV hP hQ hR hK
  replace hK := fam hP hQ hR hK
  replace hK' := fam hP' hQ' hR' hK'
  replace hP := reg hP
  replace hP' := reg hP'
  replace hQ := reg hQ
  replace hQ' := reg hQ'
  replace hR := reg hR
  replace hR' := reg hR'
  exact IsTopFactor.of_four (D := M.addFamily hF) (Δ := Δ') (i := 0) (j := 1) (l := 2) (o := 3)
    (hij := by decide) (hjl := by decide) (hil := by decide) hδ hp (isBlock_addTranslate hM hF hB)
    (by decide) (by decide) (by decide) ⟨hP.path, hP.regular, hP.regular_reverse⟩
    ⟨hP'.path, hP'.regular, hP'.regular_reverse⟩ ⟨hQ.path, hQ.regular, hQ.regular_reverse⟩
    ⟨hQ'.path, hQ'.regular, hQ'.regular_reverse⟩ ⟨hR.path, hR.regular, hR.regular_reverse⟩
    ⟨hR'.path, hR'.regular, hR'.regular_reverse⟩ hK hK' h

end Three

section General

variable (hB : IsBlock D) {Δ' : MultiAnalyticData D} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {P P' Q Q' R R' : D.PathOn} {K K' : D.FamilyOn} (hP : Δ.IsRegularPath 3 i j hij P)
  (hP' : Δ'.IsRegularPath 3 i j hij P') (hQ : Δ.IsRegularPath 3 j l hjl Q)
  (hQ' : Δ'.IsRegularPath 3 j l hjl Q') (hR : Δ.IsRegularPath 3 i l hil R)
  (hR' : Δ'.IsRegularPath 3 i l hil R') (hK : IsFamilyOver Δ i j l P Q R K)
  (hK' : IsFamilyOver Δ' i j l P' Q' R' K')
include hB hP hP' hQ hQ' hR hR' hK hK'

/-- **The factor depends on the families of circles alone.** -/
theorem IsTopFactor.of_isFamilyOver {q : ℤ} (h : IsTopFactor δ m hij hjl hil P Q R K q) :
    IsTopFactor δ m hij hjl hil P' Q' R' K' q := by
  have he := injective_vec₃ hij hjl hil
  have hn : 2 ≤ 3 := by norm_num
  have key := fun {Δ : MultiAnalyticData D} {P P' Q Q' R R' : D.PathOn} {K K' : D.FamilyOn}
      (hP : Δ.IsRegularPath 3 i j hij P) (hP' : Δ.IsRegularPath 3 i j hij P')
      (hQ : Δ.IsRegularPath 3 j l hjl Q) (hQ' : Δ.IsRegularPath 3 j l hjl Q')
      (hR : Δ.IsRegularPath 3 i l hil R) (hR' : Δ.IsRegularPath 3 i l hil R')
      (hK : IsFamilyOver Δ i j l P Q R K) (hK' : IsFamilyOver Δ i j l P' Q' R' K')
      (h : IsTopFactor δ m hij hjl hil P Q R K q) =>
    IsTopFactor.of_three (M := D.face ![i, j, l] he hn) (Δ := Δ.face _ he hn) (h01 := by decide)
      (h12 := by decide) (h02 := by decide) hδ hp (hB.face he hn)
      ((isRegularPath_face he hn _).2 hP) ((isRegularPath_face he hn _).2 hP')
      ((isRegularPath_face he hn _).2 hQ) ((isRegularPath_face he hn _).2 hQ')
      ((isRegularPath_face he hn _).2 hR) ((isRegularPath_face he hn _).2 hR') hK hK' h
  obtain ⟨A, hA, hA'⟩ := exists_isRegularPath_common Δ Δ' hij
  obtain ⟨B, hB, hB'⟩ := exists_isRegularPath_common Δ Δ' hjl
  obtain ⟨C, hC, hC'⟩ := exists_isRegularPath_common Δ Δ' hil
  obtain ⟨K₁, hK₁⟩ := IsBlock.exists_isFamilyOver Δ hij hjl hil hA hB hC
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ' hij hjl hil hA' hB' hC'
  exact key hA' hP' hB' hQ' hC' hR' hK₂ hK' ((iff_of_isFamilyOver
    (fun Δ K K' h₁ h₂ h₃ hK hK' => key h₁ h₁ h₂ h₂ h₃ h₃ hK hK') hA hB hC hA' hB' hC' hK₁ hK₂).1
      (key hP hA hQ hB hR hC hK hK₁ h))

end General

end RefinedNotions.SignedNaturality
