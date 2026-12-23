/-
Morphisms of groups with signs by hat tops in a corner of triangles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerComposites
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopParities
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Composition

/-!
# Hat tops in a corner

The signed triangles with a hat top in the second or first corner make morphisms of groups with
signs.  In the first corner the signs of the odd points change as often as the parity of the hat top
says.  If the product of hat tops is a hat top, up to a boundary, then the composite of two such
morphisms is any third one.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.IsUpperHom`,
  `RefinedNotions.SignedNaturality.SignRule.IsLowerHom`: the morphisms.
* `RefinedNotions.SignedNaturality.SignRule.HasTopProducts`,
  `RefinedNotions.SignedNaturality.SignRule.HasTopCycles`: products of hat tops.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsUpperHom.comp_eq`,
  `RefinedNotions.SignedNaturality.SignRule.IsLowerHom.comp_eq`: composites.
* `RefinedNotions.SignedNaturality.SignRule.exists_comp_eq_comp`: both corners.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k} {i j l o : Fin N}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}

/-- Regular families depend on the paths of their three pairs only. -/
theorem isRegularFamily_congr {J' : Fin N → Fin N → D.PathOn} (h₁ : J i j = J' i j)
    (h₂ : J j l = J' j l) (h₃ : J i l = J' i l) (hK : Δ.IsRegularFamily 3 J i j l K) :
    Δ.IsRegularFamily 3 J' i j l K := by
  rwa [MultiAnalyticData.IsRegularFamily, h₁, h₂, h₃] at hK

/-- For all regular paths and families the products of hat tops of the families `i`, `j` and of the
families `j`, `l` are hat tops. -/
def HasTopProducts (σ : SignRule D.Surface D.d) (Δ : MultiAnalyticData D) (m : Fin D.k)
    (i j l : Fin N) : Prop :=
  ∀ {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l},
    Δ.IsRegularPath 3 i j hij (J i j) → Δ.IsRegularPath 3 j l hjl (J j l) →
    Δ.IsRegularPath 3 i l hil (J i l) → Δ.IsRegularFamily 3 J i j l K →
    ∀ {t : torsionGenerators D m i j →₀ ℤ} {u : torsionGenerators D m j l →₀ ℤ},
      σ.IsHatTop m (J i j) t → σ.IsHatTop m (J j l) u →
        σ.IsHatTop m (J i l) (σ.product m K _ _ (torsionGenerators D m i l) t u)

/-- The chain `s` is a cycle and, up to a boundary, a hat top for the path `P`. -/
def IsTopCycle (σ : SignRule D.Surface D.d) (m : Fin D.k) (P : D.PathOn)
    (s : torsionGenerators D m i j →₀ ℤ) : Prop :=
  σ.differential m P (torsionGenerators D m i j) s = 0 ∧ ∃ θ, σ.IsHatTop m P θ ∧
    s - θ ∈ LinearMap.range (σ.differential m P (torsionGenerators D m i j))

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Hat tops are such cycles. -/
theorem IsHatTop.isTopCycle {P : D.PathOn} {θ : torsionGenerators D m i j →₀ ℤ}
    (h : σ.IsHatTop m P θ) : σ.IsTopCycle m P θ :=
  ⟨h.map_eq_zero, θ, h, by rw [sub_self]; exact zero_mem _⟩

/-- For all regular paths and families the products of hat tops of the families `i`, `j` and of the
families `j`, `l` are hat tops, up to boundaries. -/
def HasTopCycles (σ : SignRule D.Surface D.d) (Δ : MultiAnalyticData D) (m : Fin D.k)
    (i j l : Fin N) : Prop :=
  ∀ {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l},
    Δ.IsRegularPath 3 i j hij (J i j) → Δ.IsRegularPath 3 j l hjl (J j l) →
    Δ.IsRegularPath 3 i l hil (J i l) → Δ.IsRegularFamily 3 J i j l K →
    ∀ {t : torsionGenerators D m i j →₀ ℤ} {u : torsionGenerators D m j l →₀ ℤ},
      σ.IsHatTop m (J i j) t → σ.IsHatTop m (J j l) u →
        σ.IsTopCycle m (J i l) (σ.product m K _ _ (torsionGenerators D m i l) t u)

/-- The morphism `φ` is the class of the signed triangles with a hat top in the second corner, the
paths `P` and `R` being at the two others. -/
def IsUpperHom (σ : SignRule D.Surface D.d) (Δ : MultiAnalyticData D) (m : Fin D.k) (hjl : j ≠ l)
    {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)} (P R : D.PathOn)
    (φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₃).group) : Prop :=
  ∃ Q K θ, ∃ h : (σ.pathComplex m P S₁).IsMap (σ.pathComplex m R S₃) (σ.upperMap m K S₁ S₃ θ),
    Δ.IsRegularPath 3 j l hjl Q ∧ Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K ∧
      σ.IsHatTop m Q θ ∧ φ = ClassComplex.hom _ h

/-- The morphism `φ` is the class of the signed triangles with a hat top in the first corner, after
as many sign changes of the odd points as its parity says, the paths `Q` and `R` being at the two
other corners. -/
def IsLowerHom (σ : SignRule D.Surface D.d) (Δ : MultiAnalyticData D) (m : Fin D.k) (hij : i ≠ j)
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)} (Q R : D.PathOn)
    (φ : (σ.pathComplex m Q S₂).group ⟶ (σ.pathComplex m R S₃).group) : Prop :=
  ∃ P K θ n, ∃ h : (σ.pathComplex m Q S₂).IsMap (σ.pathComplex m R S₃) (σ.lowerMap m K S₂ S₃ n θ),
    Δ.IsRegularPath 3 i j hij P ∧ Δ.IsRegularFamily 3 (trianglePaths i l P Q R) i j l K ∧
      σ.IsHatTop m P θ ∧ σ.HasParity m P θ n ∧ φ = ClassComplex.hom _ h

variable (hσ : σ.IsLawful m)
include hσ

section Upper

variable {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)} {S₃ : Set (D.Generator i o)}

/-- Cycles that differ by a unit and a boundary have one morphism. -/
theorem IsLawful.hom_upperMap_eq {f₁ f₂ f₃ : Flavour}
    (H : IsProductSetting D m f₁ f₂ f₃ S₁ (torsionGenerators D m j l) S₂)
    (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    {t u : torsionGenerators D m j l →₀ ℤ} {μ : ℤˣ}
    (h : t - μ • u ∈ LinearMap.range (σ.differential m (J j l) (torsionGenerators D m j l)))
    {ht : (σ.pathComplex m (J i j) S₁).IsMap (σ.pathComplex m (J i l) S₂) (σ.upperMap m K S₁ S₂ t)}
    {hu : (σ.pathComplex m (J i j) S₁).IsMap (σ.pathComplex m (J i l) S₂)
      (σ.upperMap m K S₁ S₂ u)} : ClassComplex.hom _ ht = ClassComplex.hom _ hu := by
  obtain ⟨b, hb⟩ := h
  refine (ClassComplex.hom_eq_of_sub_mem_range μ (show ∀ s : S₁ →₀ ℤ, σ.differential m _ _ s = 0 →
    σ.upperMap m K S₁ S₂ t s - μ • σ.upperMap m K S₁ S₂ u s ∈
      LinearMap.range (σ.differential m (J i l) S₂) from fun s hs =>
        ⟨σ.product m K _ _ _ (σ.involution _ s) b, ?_⟩)).symm
  rw [hσ.differential_product H h₁ h₂ h₃ hK, hσ.differential_involution h₁, hs,
    involution_involution, hb, upperMap, upperMap, LinearMap.flip_apply, LinearMap.flip_apply,
    Units.smul_def, Units.smul_def, map_sub, map_smul]
  simp

/-- **Morphisms of hat tops in the second corner** exist. -/
theorem exists_isUpperHom (H : IsUpperCorner D m S₁ S₂) {P R : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j H.product.ne.1 P) (hR : Δ.IsRegularPath 3 i l H.product.ne.2.2 R)
    {Q : D.PathOn} (hQ : Δ.IsRegularPath 3 j l H.product.ne.2.1 Q) (htop : σ.HasHatTop m j l Q) :
    ∃ φ, σ.IsUpperHom Δ m H.product.ne.2.1 (S₁ := S₁) (S₃ := S₂) P R φ := by
  obtain ⟨θ, hθ⟩ := htop
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨J, e⟩ : ∃ J, J = trianglePaths (D := D) i l P Q R := ⟨_, rfl⟩
  have e₁ : J i j = P := e ▸ trianglePaths_fst P Q R H.product.ne.2.1
  have e₂ : J j l = Q := e ▸ trianglePaths_snd P Q R H.product.ne.1
  have e₃ : J i l = R := e ▸ trianglePaths_top P Q R
  rw [← e] at hK
  subst e₁ e₂ e₃
  exact ⟨_, _, K, θ, hσ.isMap_upperMap H hP hQ hR hK hθ.hasOneTorsionClass hθ.map_eq_zero, hQ,
    e ▸ hK, hθ, rfl⟩

/-- **Composites of the morphisms of hat tops in the second corner** are any such morphism, when
products of hat tops are hat tops up to boundaries. -/
theorem IsUpperHom.comp_eq_of_hasTopCycles {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o} {hil : i ≠ l}
    {hjo : j ≠ o} (H : IsRectangleSetting D S₁ (torsionGenerators D m j l)
      (torsionGenerators D m l o) S₂ (torsionGenerators D m j o) S₃) (H₃ : IsUpperCorner D m S₁ S₃)
    (hT : σ.HasTopCycles Δ m j l o) {P R V : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o H₃.product.ne.2.2 V)
    {φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₂).group}
    {ψ : (σ.pathComplex m R S₂).group ⟶ (σ.pathComplex m V S₃).group}
    {χ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m V S₃).group}
    (hφ : σ.IsUpperHom Δ m hjl P R φ) (hψ : σ.IsUpperHom Δ m hlo R V ψ)
    (hχ : σ.IsUpperHom Δ m hjo P V χ) : φ ≫ ψ = χ := by
  obtain ⟨Q₁, K₁, t, f₁, q₁, k₁, ht, rfl⟩ := hφ
  obtain ⟨Q₂, K₂, u, f₂, q₂, k₂, hu, rfl⟩ := hψ
  obtain ⟨Q₃, K₄, w, f₃, q₃, k₄, hw, rfl⟩ := hχ
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo P R V Q₁ Q₂ Q₃
  obtain ⟨K₃, k₃⟩ := exists_regularFamily q₁ q₂ q₃
  replace k₁ := isRegularFamily_congr (trianglePaths_fst _ _ _ hjl) (trianglePaths_snd _ _ _ hij)
    (trianglePaths_top _ _ _) k₁
  replace k₂ := isRegularFamily_congr (trianglePaths_fst _ _ _ hlo) (trianglePaths_snd _ _ _ hil)
    (trianglePaths_top _ _ _) k₂
  replace k₄ := isRegularFamily_congr (trianglePaths_fst _ _ _ hjo) (trianglePaths_snd _ _ _ hij)
    (trianglePaths_top _ _ _) k₄
  obtain ⟨h₀, v, hv, e⟩ := hT q₁ q₂ q₃ k₃ ht (hu.involution_pow hσ q₂ D.d)
  obtain ⟨μ, hμ⟩ := hv.exists_unit hw
  replace hμ := add_mem e hμ
  rw [sub_add_sub_cancel] at hμ
  have Q : IsRegularQuadruple Δ J i j l o K₁ K₂ K₃ K₄ :=
    ⟨⟨_, hP⟩, ⟨_, q₁⟩, ⟨_, q₂⟩, ⟨_, hR⟩, ⟨_, q₃⟩, ⟨_, hV⟩, k₁, k₂, k₃, k₄⟩
  exact (hσ.hom_upperMap_comp Q H ht.map_eq_zero hu.map_eq_zero (h₃ := hσ.isMap_upperMap H₃ hP q₃ hV
    k₄ hw.hasOneTorsionClass h₀)).trans (hσ.hom_upperMap_eq H₃.product hP q₃ hV k₄ hμ)

/-- **Composites of the morphisms of hat tops in the second corner** are any such morphism. -/
theorem IsUpperHom.comp_eq {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o} {hil : i ≠ l} {hjo : j ≠ o}
    (H : IsRectangleSetting D S₁ (torsionGenerators D m j l) (torsionGenerators D m l o) S₂
      (torsionGenerators D m j o) S₃) (H₃ : IsUpperCorner D m S₁ S₃)
    (hT : σ.HasTopProducts Δ m j l o) {P R V : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o H₃.product.ne.2.2 V)
    {φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₂).group}
    {ψ : (σ.pathComplex m R S₂).group ⟶ (σ.pathComplex m V S₃).group}
    {χ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m V S₃).group}
    (hφ : σ.IsUpperHom Δ m hjl P R φ) (hψ : σ.IsUpperHom Δ m hlo R V ψ)
    (hχ : σ.IsUpperHom Δ m hjo P V χ) : φ ≫ ψ = χ :=
  hφ.comp_eq_of_hasTopCycles hσ H H₃
    (fun h₁ h₂ h₃ hK _ _ ht hu => (hT h₁ h₂ h₃ hK ht hu).isTopCycle) hP hR hV hψ hχ

end Upper

section Lower

variable {S₁ : Set (D.Generator l o)} {S₂ : Set (D.Generator j o)} {S₃ : Set (D.Generator i o)}

/-- Cycles that differ by a unit and a boundary have one morphism. -/
theorem IsLawful.hom_lowerMap_eq {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    {f₁ f₂ f₃ : Flavour} (H : IsProductSetting D m f₁ f₂ f₃ (torsionGenerators D m i j) S₂ S₃)
    (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    {t u : torsionGenerators D m i j →₀ ℤ} {μ : ℤˣ}
    (h : t - μ • u ∈ LinearMap.range (σ.differential m (J i j) (torsionGenerators D m i j)))
    {n n' : ℕ} (hn : (-1 : ℤˣ) ^ n = (-1) ^ n')
    {ht : (σ.pathComplex m (J j l) S₂).IsMap (σ.pathComplex m (J i l) S₃)
      (σ.lowerMap m K S₂ S₃ n t)}
    {hu : (σ.pathComplex m (J j l) S₂).IsMap (σ.pathComplex m (J i l) S₃)
      (σ.lowerMap m K S₂ S₃ n' u)} : ClassComplex.hom _ ht = ClassComplex.hom _ hu := by
  obtain ⟨b, hb⟩ := h
  refine (ClassComplex.hom_eq_of_sub_mem_range μ (show ∀ s : S₂ →₀ ℤ, σ.differential m _ _ s = 0 →
    σ.lowerMap m K S₂ S₃ n t s - μ • σ.lowerMap m K S₂ S₃ n' u s ∈
      LinearMap.range (σ.differential m (J i l) S₃) from fun s hs =>
        ⟨σ.product m K _ _ _ b ((σ.involution _ ^ n) s), ?_⟩)).symm
  rw [hσ.differential_product H h₁ h₂ h₃ hK, hσ.differential_involution_pow h₂, hs, hb, lowerMap,
    lowerMap, ← involution_pow_eq hn, LinearMap.comp_apply, LinearMap.comp_apply, Units.smul_def,
    Units.smul_def, map_sub, map_smul]
  simp

/-- **Morphisms of hat tops in the first corner** exist. -/
theorem exists_isLowerHom {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsLowerCorner D m S₂ S₃) {Q R : D.PathOn} (hQ : Δ.IsRegularPath 3 j l H.product.ne.2.1 Q)
    (hR : Δ.IsRegularPath 3 i l H.product.ne.2.2 R) {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j H.product.ne.1 P) (htop : σ.HasHatTop m i j P) :
    ∃ φ, σ.IsLowerHom Δ m H.product.ne.1 (S₂ := S₂) (S₃ := S₃) Q R φ := by
  obtain ⟨θ, hθ⟩ := htop
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  obtain ⟨J, e⟩ : ∃ J, J = trianglePaths (D := D) i l P Q R := ⟨_, rfl⟩
  have e₁ : J i j = P := e ▸ trianglePaths_fst P Q R H.product.ne.2.1
  have e₂ : J j l = Q := e ▸ trianglePaths_snd P Q R H.product.ne.1
  have e₃ : J i l = R := e ▸ trianglePaths_top P Q R
  rw [← e] at hK
  subst e₁ e₂ e₃
  obtain ⟨n, hn⟩ := hθ.exists_hasParity hσ hP
  exact ⟨_, _, K, θ, n, hσ.isMap_lowerMap H hP hQ hR hK hθ.hasOneTorsionClass hθ.map_eq_zero n, hP,
    e ▸ hK, hθ, hn, rfl⟩

/-- **Composites of the morphisms of hat tops in the first corner** are any such morphism. -/
theorem IsLowerHom.comp_eq {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {hlo : l ≠ o} {hjo : j ≠ o}
    (H : IsRectangleSetting D (torsionGenerators D m i j) (torsionGenerators D m j l) S₁
      (torsionGenerators D m i l) S₂ S₃) {f₁ f₂ f₃ : Flavour}
    (H₁ : IsProductSetting D m f₁ f₂ f₃ (torsionGenerators D m i j) (torsionGenerators D m j l)
      (torsionGenerators D m i l)) (H₃ : IsLowerCorner D m S₁ S₃)
    (hT : σ.HasTopProducts Δ m i j l) {P R V : D.PathOn} (hP : Δ.IsRegularPath 3 l o hlo P)
    (hR : Δ.IsRegularPath 3 j o hjo R) (hV : Δ.IsRegularPath 3 i o H₃.product.ne.2.2 V)
    {φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₂).group}
    {ψ : (σ.pathComplex m R S₂).group ⟶ (σ.pathComplex m V S₃).group}
    {χ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m V S₃).group}
    (hφ : σ.IsLowerHom Δ m hjl P R φ) (hψ : σ.IsLowerHom Δ m hij R V ψ)
    (hχ : σ.IsLowerHom Δ m hil P V χ) : φ ≫ ψ = χ := by
  have hio := H₃.product.ne.2.2
  obtain ⟨Q₂, K₃, u, q, -, q₂, k₃, hu, hq, rfl⟩ := hφ
  obtain ⟨Q₁, K₄, t, p, -, q₁, k₄, ht, hp, rfl⟩ := hψ
  obtain ⟨Q₃, K₂, w, n, -, q₃, k₂, hw, hn, rfl⟩ := hχ
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo Q₁ Q₃ V Q₂ P R
  obtain ⟨K₁, k₁⟩ := exists_regularFamily q₁ q₂ q₃
  replace k₂ := isRegularFamily_congr (trianglePaths_fst _ _ _ hlo) (trianglePaths_snd _ _ _ hil)
    (trianglePaths_top _ _ _) k₂
  replace k₃ := isRegularFamily_congr (trianglePaths_fst _ _ _ hlo) (trianglePaths_snd _ _ _ hjl)
    (trianglePaths_top _ _ _) k₃
  replace k₄ := isRegularFamily_congr (trianglePaths_fst _ _ _ hjo) (trianglePaths_snd _ _ _ hij)
    (trianglePaths_top _ _ _) k₄
  have hu' := hu.involution_pow hσ q₂ p
  have htu := hT q₁ q₂ q₃ k₁ ht hu'
  obtain ⟨μ, hμ⟩ := htu.exists_unit hw
  have Q : IsRegularQuadruple Δ J i j l o K₁ K₂ K₃ K₄ :=
    ⟨⟨_, q₁⟩, ⟨_, q₂⟩, ⟨_, hP⟩, ⟨_, q₃⟩, ⟨_, hR⟩, ⟨_, hV⟩, k₁, k₂, k₃, k₄⟩
  exact (hσ.hom_lowerMap_comp Q H ht.map_eq_zero hu.map_eq_zero (h₃ := hσ.isMap_lowerMap H₃ q₃ hP hV
    k₂ hw.hasOneTorsionClass htu.map_eq_zero _)).trans (hσ.hom_lowerMap_eq H₃.product q₃ hP hV k₂ hμ
      (htu.neg_one_pow_eq hσ q₃ (hp.product hσ H₁ q₁ q₂ q₃ k₁ ht.map_eq_zero hu'.map_eq_zero
        (hq.involution_pow hσ q₂ p)) hw hn))

end Lower

/-- **The morphisms of hat tops in the first and in the second corner** commute for some paths. -/
theorem exists_comp_eq_comp {S₁ : Set (D.Generator j l)} {S₂ : Set (D.Generator i l)}
    {S₃ : Set (D.Generator j o)} {S₄ : Set (D.Generator i o)} {hij : i ≠ j} {hjl : j ≠ l}
    {hlo : l ≠ o} {hil : i ≠ l} {hjo : j ≠ o}
    (H : IsRectangleSetting D (torsionGenerators D m i j) S₁ (torsionGenerators D m l o) S₂ S₃ S₄)
    (H₂ : IsUpperCorner D m S₂ S₄) (H₄ : IsLowerCorner D m S₃ S₄) {P R R' V : D.PathOn}
    (hP : Δ.IsRegularPath 3 j l hjl P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hR' : Δ.IsRegularPath 3 j o hjo R') (hV : Δ.IsRegularPath 3 i o H₂.product.ne.2.2 V)
    {φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₂).group}
    {φ' : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R' S₃).group}
    (hφ : σ.IsLowerHom Δ m hij P R φ) (hφ' : σ.IsUpperHom Δ m hlo P R' φ') :
    ∃ (ψ : (σ.pathComplex m R S₂).group ⟶ (σ.pathComplex m V S₄).group)
      (ψ' : (σ.pathComplex m R' S₃).group ⟶ (σ.pathComplex m V S₄).group),
      σ.IsUpperHom Δ m hlo R V ψ ∧ σ.IsLowerHom Δ m hij R' V ψ' ∧ φ ≫ ψ = φ' ≫ ψ' := by
  obtain ⟨Q₁, K₁, t, n, -, q₁, k₁, ht, hn, rfl⟩ := hφ
  obtain ⟨Q₂, K₃, u, -, q₂, k₃, hu, rfl⟩ := hφ'
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo Q₁ R V P Q₂ R'
  obtain ⟨K₂, k₂⟩ := exists_regularFamily hR q₂ hV
  obtain ⟨K₄, k₄⟩ := exists_regularFamily q₁ hR' hV
  replace k₁ := isRegularFamily_congr (trianglePaths_fst _ _ _ hjl) (trianglePaths_snd _ _ _ hij)
    (trianglePaths_top _ _ _) k₁
  replace k₃ := isRegularFamily_congr (trianglePaths_fst _ _ _ hlo) (trianglePaths_snd _ _ _ hjl)
    (trianglePaths_top _ _ _) k₃
  have Q : IsRegularQuadruple Δ J i j l o K₁ K₂ K₃ K₄ :=
    ⟨⟨_, q₁⟩, ⟨_, hP⟩, ⟨_, q₂⟩, ⟨_, hR⟩, ⟨_, hR'⟩, ⟨_, hV⟩, k₁, k₂, k₃, k₄⟩
  have hu' := hu.involution_pow hσ q₂ (D.d + n)
  exact ⟨_, _, ⟨_, K₂, _, hσ.isMap_upperMap H₂ hR q₂ hV k₂ hu.hasOneTorsionClass hu'.map_eq_zero,
      q₂, isRegularFamily_congr (trianglePaths_fst _ _ _ hlo).symm
        (trianglePaths_snd _ _ _ hil).symm (trianglePaths_top _ _ _).symm k₂, hu', rfl⟩,
    ⟨_, K₄, t, n, hσ.isMap_lowerMap H₄ q₁ hR' hV k₄ ht.hasOneTorsionClass ht.map_eq_zero n, q₁,
      isRegularFamily_congr (trianglePaths_fst _ _ _ hjo).symm (trianglePaths_snd _ _ _ hij).symm
        (trianglePaths_top _ _ _).symm k₄, ht, hn, rfl⟩,
    hσ.hom_lowerMap_comp_upperMap Q H ht.map_eq_zero hu.map_eq_zero⟩

end RefinedNotions.SignedNaturality.SignRule
