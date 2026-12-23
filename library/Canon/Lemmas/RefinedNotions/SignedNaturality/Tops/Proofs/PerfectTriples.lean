/-
Triples of families of circles whose products of hat tops are hat tops.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.FactorChanges

/-!
# Perfect triples of families of circles

Three families of circles of a block form a perfect triple when, with the absolute signs, the
products of hat tops are hat tops.  One regular family over the triangle of three regular paths
decides this.

## Main definitions

* `RefinedNotions.SignedNaturality.IsPerfectTriple E a b c`: perfect triples.

## Main results

* `RefinedNotions.SignedNaturality.isPerfectTriple_iff_hasTopProducts`: any data decide.
* `RefinedNotions.SignedNaturality.isPerfectTriple_iff`: one family over the triangle decides.
* `RefinedNotions.SignedNaturality.isPerfectTriple_and_iff`: the four triples of four families.
-/

open Set Function HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (HasProductDegree exists_hasProductDegree)
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {δ : PointedDegree} (hδ : IsMoveDegree δ)
  (hp : HasProductDegree δ)
include hδ hp

/-- **Products of hat tops are hat tops** when the factor of one family over the triangle is a unit.
-/
theorem IsTopFactor.hasTopProducts_iff {N : ℕ} {D : MultiDiagram N} (hB : IsBlock D) {m : Fin D.k}
    {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {Δ : MultiAnalyticData D}
    {P Q R : D.PathOn} {K : D.FamilyOn} {q : ℤ} (h₁ : Δ.IsRegularPath 3 i j hij P)
    (h₂ : Δ.IsRegularPath 3 j l hjl Q) (h₃ : Δ.IsRegularPath 3 i l hil R)
    (hK : IsFamilyOver Δ i j l P Q R K) (hq : IsTopFactor δ m hij hjl hil P Q R K q)
    (Δ' : MultiAnalyticData D) : (absoluteRule _ _).HasTopProducts Δ' m i j l ↔ IsUnit q := by
  have top := fun {a b : Fin N} {hab : a ≠ b} {P : D.PathOn} (hP : Δ'.IsRegularPath 3 a b hab P)
    {θ} => isHatTop_iff hδ hB.k_eq (hB.isAdmissible.pair hab) (hB.joined a b) hP (m := m) (θ := θ)
  constructor
  · obtain ⟨A, hA⟩ := exists_regularPath Δ' hij
    obtain ⟨B, hB'⟩ := exists_regularPath Δ' hjl
    obtain ⟨C, hC⟩ := exists_regularPath Δ' hil
    obtain ⟨L, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl A B C
    obtain ⟨K', hK'⟩ := IsBlock.exists_isFamilyOver Δ' hij hjl hil hA hB' hC
    exact fun h => ((hq.of_isFamilyOver hδ hp hB h₁ hA h₂ hB' h₃ hC hK hK').isPerfect_iff
      (isMarkedProduct_of_isFamilyOver hp hB hA hB' hC hK')).1 fun s t hs ht =>
        (top hC).1 (h hA hB' hC hK' ((top hA).2 hs) ((top hB').2 ht))
  · intro hu L K' _ _ _ hA hB' hC hK' s t hs ht
    exact (top hC).2 (((hq.of_isFamilyOver hδ hp hB h₁ hA h₂ hB' h₃ hC hK hK').isPerfect_iff
      (isMarkedProduct_of_isFamilyOver hp hB hA hB' hC hK')).2 hu s t ((top hA).1 hs)
        ((top hB').1 ht))

omit hδ hp

/-- **One product of hat tops decides** whether products of hat tops are hat tops. -/
theorem hasTopProducts_of_isHatTop {N : ℕ} {D : MultiDiagram N} (hB : IsBlock D) {m : Fin D.k}
    {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {Δ : MultiAnalyticData D}
    {P Q R : D.PathOn} {K : D.FamilyOn} (h₁ : Δ.IsRegularPath 3 i j hij P)
    (h₂ : Δ.IsRegularPath 3 j l hjl Q) (h₃ : Δ.IsRegularPath 3 i l hil R)
    (hK : IsFamilyOver Δ i j l P Q R K) {s : torsionGenerators D m i j →₀ ℤ}
    {t : torsionGenerators D m j l →₀ ℤ} (hs : (absoluteRule _ _).IsHatTop m P s)
    (ht : (absoluteRule _ _).IsHatTop m Q t) (hst : (absoluteRule _ _).IsHatTop m R
      ((absoluteRule _ _).product m K _ _ (torsionGenerators D m i l) s t))
    (Δ' : MultiAnalyticData D) : (absoluteRule _ _).HasTopProducts Δ' m i j l := by
  obtain ⟨δ, hδ, hp⟩ := exists_hasProductDegree
  obtain ⟨q, hq⟩ := exists_isTopFactor hδ hp hB h₁ h₂ h₃ hK (m := m)
  have hm := isMarkedProduct_of_isFamilyOver hp hB h₁ h₂ h₃ hK (m := m)
  rw [hq.hasTopProducts_iff hδ hp hB h₁ h₂ h₃ hK, ← hq.isPerfect_iff hm]
  exact hm.isPerfect_of_isFreeTop
    ((isHatTop_iff hδ hB.k_eq (hB.isAdmissible.pair hij) (hB.joined i j) h₁).1 hs)
    ((isHatTop_iff hδ hB.k_eq (hB.isAdmissible.pair hjl) (hB.joined j l) h₂).1 ht)
    ((isHatTop_iff hδ hB.k_eq (hB.isAdmissible.pair hil) (hB.joined i l) h₃).1 hst)

variable {E : PointedDiagram}

/-- The three families of a block form a *perfect triple*: with the absolute signs the products of
hat tops are hat tops, for all data. -/
def ArePerfect (E : PointedDiagram) (c : Fin 3 → Fin E.d → Circle → E.Surface) : Prop :=
  ∃ h : AreFamilies E c, IsBlock h.multi ∧ ∀ (m : Fin E.k) (Δ : MultiAnalyticData h.multi),
    (absoluteRule _ _).HasTopProducts (D := h.multi) Δ m 0 1 2

/-- The families `a`, `b` and `c` form a perfect triple. -/
abbrev IsPerfectTriple (E : PointedDiagram) (a b c : Fin E.d → Circle → E.Surface) : Prop :=
  ArePerfect E ![a, b, c]

include hδ hp

section Families

variable {n : ℕ} {c : Fin n → Fin E.d → Circle → E.Surface} (h : AreFamilies E c)
  (hB : IsBlock h.multi) {i j l : Fin n} {m : Fin E.k} {Δ : MultiAnalyticData h.multi}
include hB

/-- **Any data decide** whether three families of a block form a perfect triple. -/
theorem isPerfectTriple_iff_hasTopProducts (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (Δ : MultiAnalyticData h.multi) : IsPerfectTriple E (c i) (c j) (c l) ↔
      (absoluteRule _ _).HasTopProducts (D := h.multi) Δ m i j l := by
  have he := injective_vec₃ hij hjl hil
  have hn : 2 ≤ 3 := by norm_num
  have e : ![c i, c j, c l] = c ∘ ![i, j, l] := funext fun a => by fin_cases a <;> rfl
  have : Subsingleton (Fin E.k) := by
    rw [show E.k = 1 from hB.k_eq]
    infer_instance
  obtain ⟨P, h₁⟩ := exists_regularPath Δ hij
  obtain ⟨Q, h₂⟩ := exists_regularPath Δ hjl
  obtain ⟨R, h₃⟩ := exists_regularPath Δ hil
  obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ hij hjl hil h₁ h₂ h₃
  obtain ⟨q, hq⟩ := exists_isTopFactor hδ hp hB h₁ h₂ h₃ hK (m := m)
  have key := IsTopFactor.hasTopProducts_iff hδ hp (D := (h.comp he hn).multi) (hB.face he hn)
    (i := 0) (j := 1) (l := 2) (hij := by decide) (hjl := by decide) (hil := by decide)
    (Δ := Δ.face _ he hn) ((isRegularPath_face he hn _).2 h₁) ((isRegularPath_face he hn _).2 h₂)
    ((isRegularPath_face he hn _).2 h₃) hK hq
  rw [hq.hasTopProducts_iff hδ hp hB h₁ h₂ h₃ hK, IsPerfectTriple, e]
  exact ⟨fun ⟨_, _, H⟩ => (key _).1 (H m (Δ.face _ he hn)), fun H => ⟨h.comp he hn, hB.face he hn,
    fun m' Δ' => Subsingleton.elim m m' ▸ (key Δ').2 H⟩⟩

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

/-- **Perfect triples** are those whose factor is a unit. -/
theorem isPerfectTriple_iff_isUnit {P Q R : h.multi.PathOn} {K : h.multi.FamilyOn} {q : ℤ}
    (h₁ : Δ.IsRegularPath 3 i j hij P) (h₂ : Δ.IsRegularPath 3 j l hjl Q)
    (h₃ : Δ.IsRegularPath 3 i l hil R) (hK : IsFamilyOver Δ i j l P Q R K)
    (hq : IsTopFactor δ (D := h.multi) m hij hjl hil P Q R K q) :
    IsPerfectTriple E (c i) (c j) (c l) ↔ IsUnit q :=
  (isPerfectTriple_iff_hasTopProducts hδ hp h hB hij hjl hil Δ).trans
    (hq.hasTopProducts_iff hδ hp hB h₁ h₂ h₃ hK Δ)

/-- **One family of structures decides** whether three families of a block form a perfect triple. -/
theorem isPerfectTriple_iff (m : Fin E.k) {J : Fin n → Fin n → h.multi.PathOn}
    {K : h.multi.FamilyOn} (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
    (hK : Δ.IsRegularFamily 3 J i j l K) : IsPerfectTriple E (c i) (c j) (c l) ↔
      IsPerfect ((absoluteRule _ _).differential (D := h.multi) m (J i j) _)
        (degreeChains δ m hij (E.d / 2))
        ((absoluteRule _ _).differential (D := h.multi) m (J j l) _)
        (degreeChains δ m hjl (E.d / 2))
        ((absoluteRule _ _).differential (D := h.multi) m (J i l) _)
        (degreeChains δ m hil (E.d / 2))
        ((absoluteRule _ _).product (D := h.multi) m K _ _ (torsionGenerators h.multi m i l)) := by
  obtain ⟨q, hq⟩ := exists_isTopFactor hδ hp hB h₁ h₂ h₃ hK (m := m)
  exact (isPerfectTriple_iff_isUnit hδ hp h hB h₁ h₂ h₃ hK hq).trans
    (hq.isPerfect_iff (isMarkedProduct_of_isFamilyOver hp hB h₁ h₂ h₃ hK)).symm

end Families

/-- **The four triples** of four families. -/
theorem isPerfectTriple_and_iff {c : Fin 4 → Fin E.d → Circle → E.Surface} (h : AreFamilies E c)
    (hB : IsBlock h.multi) :
    IsPerfectTriple E (c 0) (c 1) (c 2) ∧ IsPerfectTriple E (c 0) (c 2) (c 3) ↔
      IsPerfectTriple E (c 1) (c 2) (c 3) ∧ IsPerfectTriple E (c 0) (c 1) (c 3) := by
  obtain ⟨Δ⟩ := h.multi.nonempty_multiAnalyticData
  let m : Fin h.multi.k := ⟨0, hB.k_eq ▸ one_pos⟩
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  obtain ⟨P, hP⟩ := exists_regularPath Δ h01
  obtain ⟨R, hR⟩ := exists_regularPath Δ h02
  obtain ⟨V, hV⟩ := exists_regularPath Δ h03
  obtain ⟨Q₁, hQ₁⟩ := exists_regularPath Δ h12
  obtain ⟨Q₂, hQ₂⟩ := exists_regularPath Δ h23
  obtain ⟨Q₃, hQ₃⟩ := exists_regularPath Δ h13
  obtain ⟨K₁, hK₁⟩ := IsBlock.exists_isFamilyOver Δ h01 h12 h02 hP hQ₁ hR
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ h02 h23 h03 hR hQ₂ hV
  obtain ⟨K₃, hK₃⟩ := IsBlock.exists_isFamilyOver Δ h12 h23 h13 hQ₁ hQ₂ hQ₃
  obtain ⟨K₄, hK₄⟩ := IsBlock.exists_isFamilyOver Δ h01 h13 h03 hP hQ₃ hV
  obtain ⟨q₁, h₁⟩ := exists_isTopFactor hδ hp hB hP hQ₁ hR hK₁ (m := m)
  obtain ⟨q₂, h₂⟩ := exists_isTopFactor hδ hp hB hR hQ₂ hV hK₂ (m := m)
  obtain ⟨q₃, h₃⟩ := exists_isTopFactor hδ hp hB hQ₁ hQ₂ hQ₃ hK₃ (m := m)
  obtain ⟨q₄, h₄⟩ := exists_isTopFactor hδ hp hB hP hQ₃ hV hK₄ (m := m)
  rw [isPerfectTriple_iff_isUnit hδ hp h hB hP hQ₁ hR hK₁ h₁,
    isPerfectTriple_iff_isUnit hδ hp h hB hR hQ₂ hV hK₂ h₂,
    isPerfectTriple_iff_isUnit hδ hp h hB hQ₁ hQ₂ hQ₃ hK₃ h₃,
    isPerfectTriple_iff_isUnit hδ hp h hB hP hQ₃ hV hK₄ h₄, ← IsUnit.mul_iff, ← IsUnit.mul_iff]
  exact (IsTopFactor.associated_mul hδ hp hB hP hR hV hQ₁ hQ₂ hQ₃ hK₁ hK₂ hK₃ hK₄ h₁ h₂ h₃
    h₄).isUnit_iff

end RefinedNotions.SignedNaturality
