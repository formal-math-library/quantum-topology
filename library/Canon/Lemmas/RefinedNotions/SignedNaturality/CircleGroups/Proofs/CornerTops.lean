/-
Hat tops and isomorphisms of signed triangles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.UnitDiagonal
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TriangleDegrees

/-!
# Products of hat tops in a corner

Let the signed triangles with a hat top in the second or first corner make an isomorphism between
the groups of torsion generators of two pairs of families.  Then the product of this hat top with a
hat top of the first pair is a hat top of the second one.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.mem_range_iff_of_isIso`,
  `RefinedNotions.SignedNaturality.ClassComplex.exists_sub_mem_range_of_isIso`: maps whose morphism is
  an isomorphism are bijective on classes.
* `RefinedNotions.SignedNaturality.SignRule.IsHatTop.upperMap`,
  `RefinedNotions.SignedNaturality.SignRule.IsHatTop.lowerMap`: the products.
* `RefinedNotions.SignedNaturality.SignRule.hasTopProducts_upper`,
  `RefinedNotions.SignedNaturality.SignRule.hasTopProducts_lower`: all products of two hat tops.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerTheory.AbsoluteGrading (IsMoveDegree)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Homomorphisms whose morphism is an isomorphism** are bijective. -/
theorem SignedGroup.bijective_of_isIso {A B : SignedGroup} {f : A.carrier →+ B.carrier}
    {hf : SignedGroup.IsSigned A B f} (h : IsIso (homMk f hf)) : Function.Bijective f := by
  obtain ⟨g, hg, e⟩ := exists_homMk (inv (homMk f hf))
  have h₁ : homMk f hf ≫ homMk g hg = homMk (.id _) A.isSigned_id := e ▸ IsIso.hom_inv_id _
  have h₂ : homMk g hg ≫ homMk f hf = homMk (.id _) B.isSigned_id := e ▸ IsIso.inv_hom_id _
  obtain ⟨δ, hδ, h₁⟩ := homMk_eq_iff.1 h₁
  obtain ⟨ε, -, h₂⟩ := homMk_eq_iff.1 h₂
  refine ⟨fun x y hxy => ?_, fun y => ⟨_, (h₂ y).symm⟩⟩
  have key : ∀ x, δ x = g (f x) := fun x =>
    (h₁ (δ x)).trans (congrArg (fun z => g (f z)) (A.apply_apply δ hδ x))
  rw [← A.apply_apply δ hδ x, key x, hxy, ← key y, A.apply_apply δ hδ y]

namespace ClassComplex

variable {C C' : ClassComplex} {f : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)} {hf : C.IsMap C' f}
  (h : IsIso (hom f hf))
include h

/-- **Isomorphisms** are injective on the classes of cycles. -/
theorem mem_range_iff_of_isIso {s : C.basis →₀ ℤ} (hs : C.differential s = 0) :
    f s ∈ LinearMap.range C'.differential ↔ s ∈ LinearMap.range C.differential := by
  refine ⟨fun hr => ?_, hf.mem_range trivial hs⟩
  have h0 := map_zero C.differential
  have e : cycleClass s hs = cycleClass 0 h0 := (SignedGroup.bijective_of_isIso h).1
    ((cycleClass_eq_iff (s := f s) (t := f 0) (hs := hf.map_eq_zero trivial hs)
      (ht := hf.map_eq_zero trivial h0)).2 (by rwa [map_zero, sub_zero]))
  exact sub_zero s ▸ cycleClass_eq_iff.1 e

/-- **Isomorphisms** are surjective on the classes of cycles. -/
theorem exists_sub_mem_range_of_isIso {v : C'.basis →₀ ℤ} (hv : C'.differential v = 0) :
    ∃ s, C.differential s = 0 ∧ v - f s ∈ LinearMap.range C'.differential := by
  obtain ⟨x, hx⟩ := (SignedGroup.bijective_of_isIso h).2 (cycleClass v hv)
  obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
  exact ⟨s, hs, (cycleClass_eq_iff (ht := hf.map_eq_zero trivial hs)).1 hx.symm⟩

end ClassComplex

namespace SignRule

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k}
  {i j l a b : Fin N}

/-- **Isomorphisms that shift the degree** take hat tops to hat tops. -/
theorem IsHatTop.map_of_isIso {δ : FloerTheory.AbsoluteGrading.PointedDegree} (hδ : IsMoveDegree δ)
    (hk : D.k = 1) (hij : i ≠ j) (hab : a ≠ b) (hone : HasOneTorsionClass D m a b)
    {P R : D.PathOn}
    {f : (torsionGenerators D m i j →₀ ℤ) →ₗ[ℤ] (torsionGenerators D m a b →₀ ℤ)} {κ : ℚ}
    (hdeg : ∀ x v, f (.single x 1) v ≠ 0 →
      δ (D.pair a b hab) v.1 = δ (D.pair i j hij) x.1 + κ)
    {hf : (σ.pathComplex m P (torsionGenerators D m i j)).IsMap
      (σ.pathComplex m R (torsionGenerators D m a b)) f} (h : IsIso (ClassComplex.hom _ hf))
    {θ : torsionGenerators D m i j →₀ ℤ} (hθ : σ.IsHatTop m P θ) : σ.IsHatTop m R (f θ) := by
  obtain ⟨hspin, M, e, hM, ht⟩ := hθ
  obtain ⟨M', hM', hMM⟩ := exists_isTorsionDegree hδ hk hij hab hspin hone hM
    (F := fun x v n => n = 0 ∧ f (.single x 1) v ≠ 0) (κ := κ) (by
      rintro x v _ ⟨rfl, h⟩
      simpa using hdeg x v h)
  refine ⟨hone, M', e, hM', add_zero e ▸ ht.map_of_bijective (fun x => ?_)
    (shiftsDegree_differential hM hij) (shiftsDegree_differential hM' hab)
    (fun s hs => hf.map_eq_zero trivial hs) (fun s hs => ClassComplex.mem_range_iff_of_isIso h hs)
    fun v hv => ClassComplex.exists_sub_mem_range_of_isIso h hv⟩
  refine (Finsupp.mem_supported' _ _).2 fun v hv => ?_
  by_contra hne
  exact hv (by simpa using hMM x v 0 ⟨rfl, hne⟩)

/-- **The points of a hat top** have one degree. -/
theorem IsHatTop.exists_degree {δ : FloerTheory.AbsoluteGrading.PointedDegree} (hδ : IsMoveDegree δ)
    (hk : D.k = 1) (hij : i ≠ j) {P : D.PathOn} {θ : torsionGenerators D m i j →₀ ℤ}
    (h : σ.IsHatTop m P θ) : ∃ κ, ∀ x, θ x ≠ 0 → δ (D.pair i j hij) x.1 = κ := by
  obtain ⟨hspin, M, e, hM, ht⟩ := h
  have he : ∀ x, θ x ≠ 0 → M x.1 = e := fun x hx => by
    by_contra hne
    exact hx ((Finsupp.mem_supported' _ _).1 ht.isFreeTop.mem x hne)
  by_cases h0 : ∃ x, θ x ≠ 0
  · obtain ⟨y, hy⟩ := h0
    refine ⟨_, fun x hx =>
      sub_eq_zero.1 ((sub_eq_of_isTorsionDegree hδ hk hij hspin hM x y).trans ?_)⟩
    rw [he x hx, he y hy, sub_self, Int.cast_zero]
  · exact ⟨0, fun x hx => (h0 ⟨x, hx⟩).elim⟩

section Related

variable {l : Fin N} {T : Set (Fin N)} (hs : IsSide D m T) (hk : D.k = 1) (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) (hone : HasOneTorsionClass D m i l) {P Q R : D.PathOn}
  {K : D.FamilyOn}
  {t : torsionGenerators D m i j →₀ ℤ} {u : torsionGenerators D m j l →₀ ℤ}
include hs hk hij hjl hil hone

/-- **The product with a hat top of related upper families** is a hat top when the product with it
is an isomorphism. -/
theorem IsHatTop.upperMap (hj : j ∈ T) (hl : l ∈ T) (ht : σ.IsHatTop m P t) (hu : σ.IsHatTop m Q u)
    {hf : (σ.pathComplex m P (torsionGenerators D m i j)).IsMap
      (σ.pathComplex m R (torsionGenerators D m i l)) (σ.upperMap m K _ _ u)}
    (h : IsIso (ClassComplex.hom _ hf)) : σ.IsHatTop m R (σ.upperMap m K _ _ u t) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨δ, hδ, hδ'⟩ := exists_hasProductDegree
  obtain ⟨κ, hκ⟩ := hu.exists_degree hδ hk hjl
  refine ht.map_of_isIso hδ hk hij hil hone (κ := κ - (D.d : ℚ) / 2) (fun x v hne => ?_) h
  rw [SignRule.upperMap, LinearMap.flip_apply, SignRule.product, productMap_single, one_smul,
    matrixMap_apply] at hne
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_finsum_mem_ne_zero ((finsum_mem_univ _).trans_ne hne)
  obtain ⟨_, ψ, hw, hμ, -⟩ := nonempty_rigidTriangles hk hij hjl hil (right_ne_zero_of_mul hy)
  have e := degree_of_triangle_right hδ' hk m hij hjl hil ψ ((hμ 0).2 rfl) ((hw m 0).2 rfl)
    (hs.isBlock j hj l hl) x.2 y.2
  rw [hκ y (left_ne_zero_of_mul hy)] at e
  push_cast at e
  linarith

/-- **The product with a hat top of related lower families** is a hat top when the product with it
is an isomorphism. -/
theorem IsHatTop.lowerMap (hi : i ∈ T) (hj : j ∈ T) (ht : σ.IsHatTop m P t) (hu : σ.IsHatTop m Q u)
    {n : ℕ} {hf : (σ.pathComplex m Q (torsionGenerators D m j l)).IsMap
      (σ.pathComplex m R (torsionGenerators D m i l)) (σ.lowerMap m K _ _ n t)}
    (h : IsIso (ClassComplex.hom _ hf)) : σ.IsHatTop m R (σ.lowerMap m K _ _ n t u) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨δ, hδ, hδ'⟩ := exists_hasProductDegree
  obtain ⟨κ, hκ⟩ := ht.exists_degree hδ hk hij
  refine hu.map_of_isIso hδ hk hjl hil hone (κ := κ - (D.d : ℚ) / 2) (fun y v hne => ?_) h
  rw [SignRule.lowerMap, LinearMap.comp_apply, involution_pow_single, SignRule.product,
    productMap_apply] at hne
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_finsum_mem_ne_zero ((finsum_mem_univ _).trans_ne hne)
  rw [matrixMap_single_apply] at hx
  obtain ⟨_, ψ, hw, hμ, -⟩ := nonempty_rigidTriangles hk hij hjl hil
    (right_ne_zero_of_mul (right_ne_zero_of_mul hx))
  have e := degree_of_triangle_left hδ' hk m hij hjl hil ψ ((hμ 0).2 rfl) ((hw m 0).2 rfl) hδ
    (hs.isBlock i hi j hj) x.2 y.2 v.2
  rw [hκ x (left_ne_zero_of_mul hx)] at e
  push_cast at e
  linarith

end Related

variable {l : Fin N} {T : Set (Fin N)} [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}
  (hσ : σ.IsLawful m) (hs : IsSide D m T)
include hσ hs

/-- **Products with hat tops of related upper families** are hat tops when their morphisms are
isomorphisms. -/
theorem hasTopProducts_upper {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} (hj : j ∈ T) (hl : l ∈ T)
    (H : IsUpperCorner D m (torsionGenerators D m i j) (torsionGenerators D m i l))
    (hone : HasOneTorsionClass D m i l) (h : ∀ {P R : D.PathOn}, Δ.IsRegularPath 3 i j hij P →
      Δ.IsRegularPath 3 i l hil R → ∀ {φ : (σ.pathComplex m P (torsionGenerators D m i j)).group ⟶
        (σ.pathComplex m R (torsionGenerators D m i l)).group},
      σ.IsUpperHom Δ m hjl P R φ → IsIso φ) : σ.HasTopProducts Δ m i j l := by
  intro J K _ _ _ hP hQ hR hK t u ht hu
  have hf := hσ.isMap_upperMap H hP hQ hR hK hu.hasOneTorsionClass hu.map_eq_zero
  exact ht.upperMap hs H.product.one hij hjl hil hone hj hl hu (h hP hR ⟨_, K, u, hf, hQ,
    isRegularFamily_congr (trianglePaths_fst _ _ _ hjl).symm (trianglePaths_snd _ _ _ hij).symm
      (trianglePaths_top _ _ _).symm hK, hu, rfl⟩)

/-- **Products with hat tops of related lower families** are hat tops when their morphisms are
isomorphisms. -/
theorem hasTopProducts_lower {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} (hi : i ∈ T) (hj : j ∈ T)
    (H : IsLowerCorner D m (torsionGenerators D m j l) (torsionGenerators D m i l))
    (hone : HasOneTorsionClass D m i l) (h : ∀ {Q R : D.PathOn}, Δ.IsRegularPath 3 j l hjl Q →
      Δ.IsRegularPath 3 i l hil R → ∀ {φ : (σ.pathComplex m Q (torsionGenerators D m j l)).group ⟶
        (σ.pathComplex m R (torsionGenerators D m i l)).group},
      σ.IsLowerHom Δ m hij Q R φ → IsIso φ) : σ.HasTopProducts Δ m i j l := by
  intro J K _ _ _ hP hQ hR hK t u ht hu
  obtain ⟨n, hn⟩ := ht.exists_hasParity hσ hP
  have hf := hσ.isMap_lowerMap H hP hQ hR hK ht.hasOneTorsionClass ht.map_eq_zero n
  have key := ht.lowerMap hs H.product.one hij hjl hil hone hi hj (hu.involution_pow hσ hQ n)
    (h hQ hR ⟨_, K, t, n, hf, hP, isRegularFamily_congr (trianglePaths_fst _ _ _ hjl).symm
      (trianglePaths_snd _ _ _ hij).symm (trianglePaths_top _ _ _).symm hK, ht, hn, rfl⟩)
  rwa [SignRule.lowerMap, LinearMap.comp_apply, involution_pow_involution_pow] at key

end SignRule

end RefinedNotions.SignedNaturality
