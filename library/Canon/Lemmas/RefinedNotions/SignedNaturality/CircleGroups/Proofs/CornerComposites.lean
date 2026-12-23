/-
Composites of the maps of signed complexes by cycles in a corner of triangles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerMaps

/-!
# Composites of maps by cycles in a corner

The products of signed triangles are associative up to one sign.  So the composite of the maps of
two cycles in the second corner is the map of their product, the same holds for the first corner,
and maps of the first and of the second corner commute.

## Main definitions

* `RefinedNotions.SignedNaturality.IsRectangleSetting`: what associativity needs.
* `RefinedNotions.SignedNaturality.IsRegularQuadruple`: regular paths and families of four families.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsLawful.hom_upperMap_comp`,
  `RefinedNotions.SignedNaturality.SignRule.IsLawful.hom_lowerMap_comp`: composites.
* `RefinedNotions.SignedNaturality.SignRule.IsLawful.hom_lowerMap_comp_upperMap`: both corners.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality.Associativity (HasRectangleAntichain)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N}

/-- Sets of generators of the six pairs of four families: the triangles between sets of the sides
lead to those of the diagonals, and the domains of rectangles make antichains. -/
structure IsRectangleSetting (D : MultiDiagram N) {i j l o : Fin N} (S₁ : Set (D.Generator i j))
    (S₂ : Set (D.Generator j l)) (S₃ : Set (D.Generator l o)) (T : Set (D.Generator i l))
    (T' : Set (D.Generator j o)) (S : Set (D.Generator i o)) : Prop where
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- The set of the first side is closed. -/
  closed₁ (h : i ≠ j) : IsClassClosed (D.pair i j h) S₁
  /-- The set of the second side is closed. -/
  closed₂ (h : j ≠ l) : IsClassClosed (D.pair j l h) S₂
  /-- The set of the third side is closed. -/
  closed₃ (h : l ≠ o) : IsClassClosed (D.pair l o h) S₃
  /-- The set of the last side is closed. -/
  closed (h : i ≠ o) : IsClassClosed (D.pair i o h) S
  /-- Triangles lead to the first diagonal. -/
  mem {x y z v p} : x ∈ S₁ → y ∈ S₂ → z ∈ S₃ → v ∈ S → D.TriClass x y p → D.TriClass p z v → p ∈ T
  /-- Triangles lead to the second diagonal. -/
  mem' {x y z v q} : x ∈ S₁ → y ∈ S₂ → z ∈ S₃ → v ∈ S → D.TriClass y z q → D.TriClass x q v →
    q ∈ T'
  /-- The antichains. -/
  antichain {x y z v} : x ∈ S₁ → y ∈ S₂ → z ∈ S₃ → v ∈ S → HasRectangleAntichain x y z v

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- Regular paths of the six pairs of four families and regular families of their four triples. -/
structure IsRegularQuadruple (Δ : MultiAnalyticData D) (J : Fin N → Fin N → D.PathOn)
    (i j l o : Fin N) (K₁ K₂ K₃ K₄ : D.FamilyOn) : Prop where
  /-- The path of `i` and `j`. -/
  path_ij : ∃ h, Δ.IsRegularPath 3 i j h (J i j)
  /-- The path of `j` and `l`. -/
  path_jl : ∃ h, Δ.IsRegularPath 3 j l h (J j l)
  /-- The path of `l` and `o`. -/
  path_lo : ∃ h, Δ.IsRegularPath 3 l o h (J l o)
  /-- The path of `i` and `l`. -/
  path_il : ∃ h, Δ.IsRegularPath 3 i l h (J i l)
  /-- The path of `j` and `o`. -/
  path_jo : ∃ h, Δ.IsRegularPath 3 j o h (J j o)
  /-- The path of `i` and `o`. -/
  path_io : ∃ h, Δ.IsRegularPath 3 i o h (J i o)
  /-- The triangles of `i`, `j` and `l`. -/
  family_ijl : Δ.IsRegularFamily 3 J i j l K₁
  /-- The triangles of `i`, `l` and `o`. -/
  family_ilo : Δ.IsRegularFamily 3 J i l o K₂
  /-- The triangles of `j`, `l` and `o`. -/
  family_jlo : Δ.IsRegularFamily 3 J j l o K₃
  /-- The triangles of `i`, `j` and `o`. -/
  family_ijo : Δ.IsRegularFamily 3 J i j o K₄

namespace SignRule.IsLawful

variable {σ : SignRule D.Surface D.d} {Δ : MultiAnalyticData D} {J : Fin N → Fin N → D.PathOn}
  {K₁ K₂ K₃ K₄ : D.FamilyOn} (hσ : σ.IsLawful m) (Q : IsRegularQuadruple Δ J i j l o K₁ K₂ K₃ K₄)

include hσ Q

/-- Products of cycles are associative up to boundaries and one sign. -/
theorem exists_sub_smul_mem_range {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator l o)} {T : Set (D.Generator i l)} {T' : Set (D.Generator j o)}
    {S : Set (D.Generator i o)} (H : IsRectangleSetting D S₁ S₂ S₃ T T' S) :
    ∃ μ : ℤˣ, ∀ s t u, σ.differential m (J i j) S₁ s = 0 → σ.differential m (J j l) S₂ t = 0 →
      σ.differential m (J l o) S₃ u = 0 → σ.product m K₂ T S₃ S (σ.product m K₁ S₁ S₂ T s t) u -
        μ • σ.product m K₄ S₁ T' S s (σ.product m K₃ S₂ S₃ T' t ((σ.involution S₃ ^ D.d) u)) ∈
          LinearMap.range (σ.differential m (J i o) S) := by
  obtain ⟨hij, p₁⟩ := Q.path_ij
  obtain ⟨hjl, p₂⟩ := Q.path_jl
  obtain ⟨hlo, p₃⟩ := Q.path_lo
  obtain ⟨hil, p₄⟩ := Q.path_il
  obtain ⟨hjo, p₅⟩ := Q.path_jo
  obtain ⟨hio, p₆⟩ := Q.path_io
  obtain ⟨μ, hμ⟩ := hσ.exists_add_smul_mem_range H.one hij hjl hlo hil hjo hio p₁ p₂ p₃ p₄ p₅ p₆
    Q.family_ijl Q.family_ilo Q.family_jlo Q.family_ijo (H.closed₁ _) (H.closed₂ _) (H.closed₃ _)
    (H.closed _) (fun x hx y hy z hz v hv p ⟨ψ⟩ ⟨ψ'⟩ => H.mem hx hy hz hv ψ ψ')
    (fun x hx y hy z hz v hv p ⟨ψ⟩ ⟨ψ'⟩ => H.mem' hx hy hz hv ψ ψ')
    fun x hx y hy z hz v hv => H.antichain hx hy hz hv
  refine ⟨-μ, fun s t u hs ht hu => ?_⟩
  rw [Units.neg_smul, sub_neg_eq_add]
  exact hμ s t u hs ht hu

/-- **Composites of maps by cycles in the second corner.** -/
theorem hom_upperMap_comp {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)}
    {S₃ : Set (D.Generator i o)}
    (H : IsRectangleSetting D S₁ (torsionGenerators D m j l) (torsionGenerators D m l o) S₂
      (torsionGenerators D m j o) S₃)
    {t : torsionGenerators D m j l →₀ ℤ} (ht : σ.differential m (J j l) _ t = 0)
    {u : torsionGenerators D m l o →₀ ℤ} (hu : σ.differential m (J l o) _ u = 0)
    {h₁ : (σ.pathComplex m (J i j) S₁).IsMap (σ.pathComplex m (J i l) S₂) (σ.upperMap m K₁ S₁ S₂ t)}
    {h₂ : (σ.pathComplex m (J i l) S₂).IsMap (σ.pathComplex m (J i o) S₃) (σ.upperMap m K₂ S₂ S₃ u)}
    {h₃ : (σ.pathComplex m (J i j) S₁).IsMap (σ.pathComplex m (J i o) S₃) (σ.upperMap m K₄ S₁ S₃
      (σ.product m K₃ _ _ _ t ((σ.involution _ ^ D.d) u)))} :
    ClassComplex.hom _ h₁ ≫ ClassComplex.hom _ h₂ = ClassComplex.hom _ h₃ := by
  obtain ⟨μ, hμ⟩ := hσ.exists_sub_smul_mem_range Q H
  exact (ClassComplex.hom_comp h₁ h₂).trans
    (ClassComplex.hom_eq_of_sub_mem_range μ fun s hs => hμ s t u hs ht hu).symm

/-- **Composites of maps by cycles in the first corner.** -/
theorem hom_lowerMap_comp {S₁ : Set (D.Generator l o)} {S₂ : Set (D.Generator j o)}
    {S₃ : Set (D.Generator i o)}
    (H : IsRectangleSetting D (torsionGenerators D m i j) (torsionGenerators D m j l) S₁
      (torsionGenerators D m i l) S₂ S₃) {p q : ℕ}
    {t : torsionGenerators D m i j →₀ ℤ} (ht : σ.differential m (J i j) _ t = 0)
    {u : torsionGenerators D m j l →₀ ℤ} (hu : σ.differential m (J j l) _ u = 0)
    {h₁ : (σ.pathComplex m (J l o) S₁).IsMap (σ.pathComplex m (J j o) S₂)
      (σ.lowerMap m K₃ S₁ S₂ q u)}
    {h₂ : (σ.pathComplex m (J j o) S₂).IsMap (σ.pathComplex m (J i o) S₃)
      (σ.lowerMap m K₄ S₂ S₃ p t)}
    {h₃ : (σ.pathComplex m (J l o) S₁).IsMap (σ.pathComplex m (J i o) S₃)
      (σ.lowerMap m K₂ S₁ S₃ (D.d + (p + q)) (σ.product m K₁ _ _ _ t ((σ.involution _ ^ p) u)))} :
    ClassComplex.hom _ h₁ ≫ ClassComplex.hom _ h₂ = ClassComplex.hom _ h₃ := by
  obtain ⟨μ, hμ⟩ := hσ.exists_sub_smul_mem_range Q H
  obtain ⟨hjl, p₂⟩ := Q.path_jl
  obtain ⟨hlo, p₃⟩ := Q.path_lo
  obtain ⟨hjo, -⟩ := Q.path_jo
  have key : ∀ s : S₁ →₀ ℤ, σ.differential m (J l o) S₁ s = 0 →
      σ.lowerMap m K₂ S₁ S₃ (D.d + (p + q)) (σ.product m K₁ _ _ _ t ((σ.involution _ ^ p) u)) s -
        (μ * ((-1 : ℤˣ) ^ D.d) ^ p) • σ.lowerMap m K₄ S₂ S₃ p t (σ.lowerMap m K₃ S₁ S₂ q u s) ∈
          LinearMap.range (σ.differential m (J i o) S₃) := fun s hs => by
    have h := hμ t ((σ.involution _ ^ p) u) ((σ.involution _ ^ (D.d + (p + q))) s) ht
      (by rw [hσ.differential_involution_pow p₂, hu, map_zero, smul_zero])
      (by rw [hσ.differential_involution_pow p₃, hs, map_zero, smul_zero])
    rw [pow_add _ D.d, Module.End.mul_apply, involution_pow_involution_pow, pow_add,
      Module.End.mul_apply] at h
    rwa [lowerMap, lowerMap, lowerMap, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hσ.involution_pow_product hjl hlo hjo Q.family_jlo,
      Units.smul_def (((-1 : ℤˣ) ^ D.d) ^ p), map_smul, ← Units.smul_def, smul_smul, mul_assoc,
      Int.units_mul_self, mul_one, pow_add _ D.d, Module.End.mul_apply, pow_add,
      Module.End.mul_apply]
  exact (ClassComplex.hom_comp h₁ h₂).trans (ClassComplex.hom_eq_of_sub_mem_range _ key)

/-- **Maps by cycles in the first and in the second corner** commute. -/
theorem hom_lowerMap_comp_upperMap {S₁ : Set (D.Generator j l)} {S₂ : Set (D.Generator i l)}
    {S₃ : Set (D.Generator j o)} {S₄ : Set (D.Generator i o)}
    (H : IsRectangleSetting D (torsionGenerators D m i j) S₁ (torsionGenerators D m l o) S₂ S₃ S₄)
    {n : ℕ} {t : torsionGenerators D m i j →₀ ℤ} (ht : σ.differential m (J i j) _ t = 0)
    {u : torsionGenerators D m l o →₀ ℤ} (hu : σ.differential m (J l o) _ u = 0)
    {h₁ : (σ.pathComplex m (J j l) S₁).IsMap (σ.pathComplex m (J i l) S₂)
      (σ.lowerMap m K₁ S₁ S₂ n t)}
    {h₂ : (σ.pathComplex m (J i l) S₂).IsMap (σ.pathComplex m (J i o) S₄)
      (σ.upperMap m K₂ S₂ S₄ ((σ.involution _ ^ (D.d + n)) u))}
    {h₃ : (σ.pathComplex m (J j l) S₁).IsMap (σ.pathComplex m (J j o) S₃) (σ.upperMap m K₃ S₁ S₃ u)}
    {h₄ : (σ.pathComplex m (J j o) S₃).IsMap (σ.pathComplex m (J i o) S₄)
      (σ.lowerMap m K₄ S₃ S₄ n t)} :
    ClassComplex.hom _ h₁ ≫ ClassComplex.hom _ h₂ =
      ClassComplex.hom _ h₃ ≫ ClassComplex.hom _ h₄ := by
  obtain ⟨μ, hμ⟩ := hσ.exists_sub_smul_mem_range Q H
  obtain ⟨hjl, p₂⟩ := Q.path_jl
  obtain ⟨hlo, p₃⟩ := Q.path_lo
  obtain ⟨hjo, -⟩ := Q.path_jo
  have key : ∀ s : S₁ →₀ ℤ, σ.differential m (J j l) S₁ s = 0 →
      σ.upperMap m K₂ S₂ S₄ ((σ.involution _ ^ (D.d + n)) u) (σ.lowerMap m K₁ S₁ S₂ n t s) -
        (μ * ((-1 : ℤˣ) ^ D.d) ^ n) • σ.lowerMap m K₄ S₃ S₄ n t (σ.upperMap m K₃ S₁ S₃ u s) ∈
          LinearMap.range (σ.differential m (J i o) S₄) := fun s hs => by
    have h := hμ t ((σ.involution _ ^ n) s) ((σ.involution _ ^ (D.d + n)) u) ht
      (by rw [hσ.differential_involution_pow p₂, hs, map_zero, smul_zero])
      (by rw [hσ.differential_involution_pow p₃, hu, map_zero, smul_zero])
    rw [pow_add, Module.End.mul_apply, involution_pow_involution_pow] at h
    rwa [lowerMap, lowerMap, upperMap, upperMap, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.flip_apply,
      hσ.involution_pow_product hjl hlo hjo Q.family_jlo, Units.smul_def (((-1 : ℤˣ) ^ D.d) ^ n),
      map_smul, ← Units.smul_def, smul_smul, mul_assoc, Int.units_mul_self, mul_one, pow_add,
      Module.End.mul_apply]
  exact (ClassComplex.hom_comp h₁ h₂).trans ((ClassComplex.hom_eq_of_sub_mem_range _ key).symm.trans
    (ClassComplex.hom_comp h₃ h₄).symm)

end SignRule.IsLawful

end RefinedNotions.SignedNaturality
