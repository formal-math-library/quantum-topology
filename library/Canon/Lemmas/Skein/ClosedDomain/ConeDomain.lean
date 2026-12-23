/-
Leading terms of lifts for the skein algebra of a surface: the curves in normal position on the
surface without finitely many points.
-/
import Canon.Lemmas.Algebra.LeadingLiftTensor
import Canon.Lemmas.Skein.ClosedDomain.FiltrationImage
import Canon.Lemmas.Skein.ClosedDomain.NormalClass
import Canon.Lemmas.Skein.ClosedDomain.ProductLeading
import Canon.Lemmas.Skein.FillPunctures.Surjective

/-!
# Leading terms in the skein algebra of a filled surface

Let `S` be an oriented surface without boundary and `U` an open subset with finite complement,
with a smooth ideal triangulation `lam`.  The inclusion induces a homomorphism from the skein
algebra of `U` onto the skein algebra of `S`, which sends the class of a curve in normal
position to the class of the same subset of `S`: a power of `-A² - A⁻²` times the class of a
smooth multicurve of `S`, in normal position with edge numbers at most those of the curve.

## Main results

* `Skein.exists_curveClass_image_val_mul_sub_smul_mem_span`: in the skein algebra of `S` at
  `A = w⁻²`, the product of the classes of two curves in normal position with the edge numbers
  `k` and `k'` is an invertible multiple of the class of a curve in normal position with the
  edge numbers `k + k'`, plus a combination of classes of smooth multicurves of `S` in normal
  position with smaller edge numbers.
* `Skein.SkeinAlgebra.nonempty_leadingLift_of_leading_isNormalCurve`: the skein algebra of `S`
  has the data `Skein.GradedDomain.LeadingLift`, so has no zero divisors over a domain, if the edge
  numbers carry a degree which is additive and strictly monotone,
  a set `M` of edge numbers closed under addition consists of edge numbers of smooth multicurves
  of `S` that realise the least degree of their isotopy class and are classified up to isotopy
  by an additive key, the class in the skein algebra of the curves with edge numbers in a
  larger set `M'` is determined by the key, adding a fixed member of `M` often enough brings
  `M'` into `M`, and every finite set of isotopy classes is carried into the classes with edge
  numbers in `M'` by an automorphism of the algebra that permutes the classes of the
  multicurves.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Surface

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F : Type v} {E : Type t}
  [Fintype F]

/-- **The leading term of a product of normal curves, after filling.**  Let `U` be an open
subset of an oriented surface `S` without boundary, `lam` a smooth ideal triangulation of `U`,
and `C`, `C'` subsets of `U` in normal position which meet the edge `e` in `k e` and `k' e`
points.  In the skein algebra of `S` at `A = w⁻²`, the product of the classes of `C` and `C'`
is an invertible multiple of the class of a subset in normal position with the edge numbers
`k + k'`, plus a combination of classes of smooth multicurves of `S` in normal position whose
edge numbers are at most `k + k'` on every edge and smaller on some edge. -/
theorem exists_curveClass_image_val_mul_sub_smul_mem_span {R : Type*} [CommRing R]
    [Nontrivial R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S) {U : Opens S}
    (lam : IdealTriangulation U F E) (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U))
    {C C' : Set U} {k k' : E → ℤ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k') :
    ∃ (C'' : Set U) (a : R), lam.IsNormalCurve C'' (k + k') ∧ IsUnit a ∧
      curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C : Set S) *
            curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C') -
          a • curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C'') ∈
        Submodule.span R {z | ∃ (D : Set U) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
          IsSmoothMulticurve (Subtype.val '' D : Set S) ∧
          z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)} := by
  obtain ⟨C'', a, hC'', ha, hmem⟩ :=
    exists_curveClass_mul_sub_smul_mem_span w (o.restrictOpens U) lam h hC hC'
  refine ⟨C'', a, hC'', ha, ?_⟩
  have hπ := Submodule.mem_map_of_mem
    (f := (SkeinAlgebra.inclOpens o R (w⁻¹ ^ 2) U).toLinearMap) hmem
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_smul,
    SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R _ hC,
    SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R _ hC',
    SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R _ hC'', Submodule.map_span] at hπ
  refine Submodule.span_le.2 ?_ hπ
  rintro _ ⟨_, ⟨D, m, hD, hm, rfl⟩, rfl⟩
  obtain ⟨D₀, k₀, j, hD₀, -, hle, hmc, heq⟩ :=
    exists_isNormalCurve_isSmoothMulticurve_curveClass_eq o R (w⁻¹ ^ 2) hD
  rw [SetLike.mem_coe, AlgHom.toLinearMap_apply,
    SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R _ hD, heq]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨D₀, k₀, hD₀, lt_of_le_of_lt (show k₀ ≤ m from hle) hm, hmc, rfl⟩)

omit [Fintype F] in
/-- If `U` has finite complement and a smooth ideal triangulation, the classes of the subsets
in normal position, seen in `S`, span the skein algebra of `S`. -/
theorem span_range_curveClass_image_val_eq_top {R : Type*} [CommRing R] (w : Rˣ)
    (o : Manifold.Orientation (𝓡∂ 2) S) {U : Opens S} (hU : ((U : Set S)ᶜ).Finite)
    (lam : IdealTriangulation U F E) (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) :
    Submodule.span R (Set.range fun p : {p : Set U × (E → ℤ) // lam.IsNormalCurve p.1 p.2} =>
      curveClass o R (w⁻¹ ^ 2) (Subtype.val '' p.1.1 : Set S)) = ⊤ := by
  have hsurj := SkeinAlgebra.inclOpens_surjective_of_finite_compl (by simp) o R (w⁻¹ ^ 2) hU
  obtain ⟨bU, hbU⟩ :=
    exists_basis_curveClass_smoothMulticurveClass (o.restrictOpens U) R (w⁻¹ ^ 2)
  have hrange : LinearMap.range (SkeinAlgebra.inclOpens o R (w⁻¹ ^ 2) U).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 hsurj
  rw [eq_top_iff, ← hrange, ← Submodule.map_top,
    ← bU.span_eq, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨cU, rfl⟩, rfl⟩
  obtain ⟨C, hC, k, hk⟩ := IdealTriangulation.IsNormalCurve.exists_mem h cU
  refine ⟨⟨(C, k), hk⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, hbU cU C hC]
  exact (SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R (w⁻¹ ^ 2) hk).symm

/-- **Leading terms of lifts, by normal curves.**  Let `S` be an oriented surface
without boundary, `U` an open subset with finite complement and `lam` a smooth ideal
triangulation of `U`; the subsets of `U` in normal position are seen in `S`.  Let

* `deg` be a degree of the edge numbers, in a well-ordered cancellative commutative monoid,
  additive and strictly monotone on the nonnegative edge numbers;
* `M ⊆ M'` be sets of edge numbers, `M` closed under addition, such that the subsets in normal
  position with edge numbers in `M` are smooth multicurves of `S`, and such that no subset in
  normal position that is isotopic in `S` to one with edge numbers `k` in `M` has a degree
  smaller than `deg k`;
* `κ` be an additive key of the edge numbers, in a linearly ordered cancellative commutative
  monoid, which takes equal values on isotopic subsets in normal position with edge numbers in
  `M`, and such that two subsets in normal position with edge numbers in `M'` and equal keys
  have the same class in the skein algebra;
* `k₀` be the edge numbers in `M` of a subset in normal position, such that `N • k₀ + g` is in
  `M` for every `g` in `M'` and every large `N`;
* every finite set of isotopy classes of smooth multicurves of `S` be carried, by an
  automorphism of the skein algebra that sends the class of every smooth multicurve to the
  class of a smooth multicurve, to classes of subsets in normal position with edge numbers in
  `M'`.

Then the Kauffman bracket skein algebra of `S` at `A = w⁻²` over a domain has leading terms of
lifts, so it has no zero divisors, and nor has its tensor product with another such algebra.
Nothing is asked of the subsets in normal position with edge numbers in `M'` but outside `M`:
they may have curves that bound discs of `S`. -/
theorem SkeinAlgebra.nonempty_leadingLift_of_leading_isNormalCurve {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F E : Type} [Fintype F] {R : Type*} [CommRing R]
    [IsDomain R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S) {U : Opens S}
    (hU : ((U : Set S)ᶜ).Finite) (lam : IdealTriangulation U F E)
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U))
    {D Λ : Type} [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
    [WellFoundedLT D] [AddCommMonoid Λ] [LinearOrder Λ] [IsOrderedCancelAddMonoid Λ]
    (deg : (E → ℤ) → D)
    (hdeg : ∀ k k', 0 ≤ k → 0 ≤ k' → deg (k + k') = deg k + deg k')
    (hlt : ∀ m k, 0 ≤ m → m < k → deg m < deg k)
    (M M' : Set (E → ℤ)) (hMM' : M ⊆ M') (hM : ∀ k ∈ M, ∀ k' ∈ M, k + k' ∈ M)
    (htaut : ∀ C k, lam.IsNormalCurve C k → k ∈ M →
      IsSmoothMulticurve (Subtype.val '' C : Set S))
    (hmin : ∀ C k C' k', lam.IsNormalCurve C k → k ∈ M → lam.IsNormalCurve C' k' →
      SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C') → deg k ≤ deg k')
    (κ : (E → ℤ) → Λ) (hκ : ∀ k k', κ (k + k') = κ k + κ k')
    (hκM : ∀ C k C' k', lam.IsNormalCurve C k → k ∈ M → lam.IsNormalCurve C' k' → k' ∈ M →
      SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C') → κ k = κ k')
    (hκM' : ∀ C k C' k', lam.IsNormalCurve C k → k ∈ M' → lam.IsNormalCurve C' k' → k' ∈ M' →
      κ k = κ k' → curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C : Set S) =
        curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C'))
    {C₀ : Set U} {k₀ : E → ℤ} (hC₀ : lam.IsNormalCurve C₀ k₀) (hk₀ : k₀ ∈ M)
    (hk₀M : ∀ g ∈ M', ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • k₀ + g ∈ M)
    (hT : ∀ s : Finset (SmoothMulticurveClass S),
      ∃ e : SkeinAlgebra o R (w⁻¹ ^ 2) ≃ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2),
        (∀ C, IsSmoothMulticurve C → ∃ C' : Set S, IsSmoothMulticurve C' ∧
          e (curveClass o R (w⁻¹ ^ 2) C) = curveClass o R (w⁻¹ ^ 2) C') ∧
        ∀ c ∈ s, ∀ C ∈ c, ∃ (C' : Set U) (k : E → ℤ), lam.IsNormalCurve C' k ∧ k ∈ M' ∧
          e (curveClass o R (w⁻¹ ^ 2) C) = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C')) :
    Nonempty (GradedDomain.LeadingLift R (SkeinAlgebra o R (w⁻¹ ^ 2))) := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R (w⁻¹ ^ 2)
  have hbmk : ∀ (C : Set S) (hC : IsSmoothMulticurve C),
      b (SmoothMulticurveClass.mk C hC) = curveClass o R (w⁻¹ ^ 2) C := fun C hC =>
    hb _ _ ⟨hC, rfl⟩
  -- the family of the subsets in normal position, seen in `S`; the essential members are those
  -- whose class is the class of a smooth multicurve
  let L : Type _ := {p : Set U × (E → ℤ) // lam.IsNormalCurve p.1 p.2}
  let c : L → SkeinAlgebra o R (w⁻¹ ^ 2) := fun p =>
    curveClass o R (w⁻¹ ^ 2) (Subtype.val '' p.1.1 : Set S)
  let vec : L → E → ℤ := fun p => p.1.2
  let ess : Set L := {p | ∃ C' : Set S, IsSmoothMulticurve C' ∧ c p = curveClass o R (w⁻¹ ^ 2) C'}
  let cls : L → SmoothMulticurveClass S := fun p =>
    if hp : p ∈ ess then SmoothMulticurveClass.mk hp.choose hp.choose_spec.1
    else SmoothMulticurveClass.mk ∅ isSmoothMulticurve_empty
  have hc : ∀ t ∈ ess, c t = b (cls t) := fun t ht => by
    have e1 : cls t = SmoothMulticurveClass.mk ht.choose ht.choose_spec.1 := dif_pos ht
    rw [e1, hbmk]
    exact ht.choose_spec.2
  have hmc : ∀ t : L, IsSmoothMulticurve (Subtype.val '' t.1.1 : Set S) → t ∈ ess :=
    fun t ht => ⟨_, ht, rfl⟩
  have hclsmc : ∀ (t : L) (ht : IsSmoothMulticurve (Subtype.val '' t.1.1 : Set S)),
      cls t = SmoothMulticurveClass.mk _ ht := fun t ht =>
    b.injective ((hc t (hmc t ht)).symm.trans (hbmk _ ht).symm)
  have hvec : ∀ s : L, 0 ≤ vec s := by
    rintro ⟨⟨C, k⟩, n, γ, -, -, hk⟩ e
    have hke : k e = ((C ∩ lam.edgeSet e).ncard : ℤ) := hk e
    change 0 ≤ k e
    rw [hke]
    exact Int.natCast_nonneg _
  have hle : ∀ t s : L, vec t ≤ vec s → deg (vec t) ≤ deg (vec s) := fun t s hts => by
    rcases hts.lt_or_eq with hts | hts
    · exact (hlt _ _ (hvec t) hts).le
    · rw [hts]
  -- the essential part of a subset in normal position
  have hpart : ∀ s : L, ∃ t : L, IsSmoothMulticurve (Subtype.val '' t.1.1 : Set S) ∧
      vec t ≤ vec s ∧ ∃ r : R, c s = r • c t := by
    rintro ⟨⟨C, k⟩, hC⟩
    obtain ⟨C₁, k₁, m, hC₁, -, hle, hmc, heq⟩ :=
      exists_isNormalCurve_isSmoothMulticurve_curveClass_eq o R (w⁻¹ ^ 2) hC
    exact ⟨⟨(C₁, k₁), hC₁⟩, hmc, hle, _, heq⟩
  have hess : ∀ s : L, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t := fun s => by
    obtain ⟨t, ht, hts, hr⟩ := hpart s
    exact ⟨t, hmc t ht, hts, hr⟩
  have hprod : ∀ s s' : L, ∃ s'' : L, vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈
        Submodule.span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}) := by
    rintro ⟨⟨C, k⟩, hC⟩ ⟨⟨C', k'⟩, hC'⟩
    obtain ⟨C'', a, hC'', ha, hmem⟩ :=
      exists_curveClass_image_val_mul_sub_smul_mem_span w o lam h hC hC'
    refine ⟨⟨(C'', k + k'), hC''⟩, rfl, a, ha.ne_zero, Submodule.span_mono ?_ hmem⟩
    rintro _ ⟨D, m, hD, hm, hmc', rfl⟩
    exact ⟨⟨(D, m), hD⟩, ⟨hmc ⟨(D, m), hD⟩ hmc', hm⟩, rfl⟩
  have hspan : Submodule.span R (c '' ess) = ⊤ := by
    rw [eq_top_iff, ← span_range_curveClass_image_val_eq_top w o hU lam h, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    obtain ⟨t, hte, -, r, hr⟩ := hess p
    change c p ∈ _
    rw [hr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, hte, rfl⟩)
  have hlift0 : ∀ i, ∃ t ∈ ess, cls t = i := by
    intro i
    have hsub : c '' ess ⊆ b '' (cls '' ess) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨cls t, ⟨t, ht, rfl⟩, (hc t ht).symm⟩
    have hi : b i ∈ Submodule.span R (b '' (cls '' ess)) :=
      Submodule.span_mono hsub (hspan ▸ Submodule.mem_top)
    have hsupp := b.mem_span_image.1 hi
    rw [b.repr_self] at hsupp
    obtain ⟨t, ht, e⟩ := hsupp (show i ∈ ((Finsupp.single i (1 : R)).support : Set _) by simp)
    exact ⟨t, ht, e⟩
  -- the degree of an isotopy class: the least degree of its members in normal position
  let degs : SmoothMulticurveClass S → Set D := fun i =>
    {δ | ∃ t ∈ ess, cls t = i ∧ deg (vec t) = δ}
  have hne : ∀ i, (degs i).Nonempty := fun i => by
    obtain ⟨t, ht, e⟩ := hlift0 i
    exact ⟨deg (vec t), t, ht, e, rfl⟩
  let d : SmoothMulticurveClass S → D := fun i =>
    (wellFounded_lt (α := D)).min (degs i) (hne i)
  have hd : ∀ t ∈ ess, d (cls t) ≤ deg (vec t) := fun t ht =>
    (wellFounded_lt (α := D)).min_le (show deg (vec t) ∈ degs (cls t) from ⟨t, ht, rfl, rfl⟩)
  have hlift : ∀ i, ∃ t ∈ ess, cls t = i ∧ deg (vec t) = d i := fun i =>
    (wellFounded_lt (α := D)).min_mem (degs i) (hne i)
  -- an essential member has the class of its essential part
  have hpart' : ∀ t ∈ ess, ∃ t₁ : L, ∃ ht₁ : IsSmoothMulticurve (Subtype.val '' t₁.1.1 : Set S),
      vec t₁ ≤ vec t ∧ cls t = SmoothMulticurveClass.mk _ ht₁ := by
    intro t ht
    obtain ⟨t₁, ht₁, hle₁, r, hr⟩ := hpart t
    refine ⟨t₁, ht₁, hle₁, ?_⟩
    have h1 : b (cls t) = r • b (SmoothMulticurveClass.mk _ ht₁) := by
      rw [← hc t ht, hr, hbmk]
    by_contra hne'
    have h2 := congrArg (fun z => b.repr z (cls t)) h1
    simp only [b.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      at h2
    rw [Finsupp.single_eq_of_ne hne', mul_zero] at h2
    exact one_ne_zero h2
  have hisoM : ∀ s : L, vec s ∈ M → ∀ t ∈ ess, cls t = cls s →
      ∃ t₁ : L, vec t₁ ≤ vec t ∧
        SmoothIsotopic (Subtype.val '' s.1.1 : Set S) (Subtype.val '' t₁.1.1) := by
    intro s hs t ht e
    obtain ⟨t₁, ht₁, hle₁, e₁⟩ := hpart' t ht
    have hs' : IsSmoothMulticurve (Subtype.val '' s.1.1 : Set S) := htaut _ _ s.2 hs
    rw [e, hclsmc s hs'] at e₁
    exact ⟨t₁, hle₁, (SmoothMulticurveClass.mk_eq_mk_iff hs' ht₁).1 e₁⟩
  -- the members of `M'` whose lifts are essential
  let M₁ : Set (E → ℤ) := {k | k ∈ M' ∧ ∀ s : L, vec s = k → s ∈ ess}
  have hMM₁ : M ⊆ M₁ := fun k hk =>
    ⟨hMM' hk, fun s hs => hmc s (htaut _ _ s.2 (by
      have e : s.1.2 = k := hs
      rw [e]
      exact hk))⟩
  refine ⟨{
    ι := SmoothMulticurveClass S
    L := L
    V := E → ℤ
    D := D
    K := Λ
    b := b
    c := c
    vec := vec
    ess := ess
    cls := cls
    c_eq := hc
    exists_ess := hess
    exists_prod := hprod
    deg := deg
    deg_add := fun s s' => hdeg _ _ (hvec s) (hvec s')
    deg_lt := fun t s hts => hlt _ _ (hvec t) hts
    d := d
    d_le := hd
    exists_lift := hlift
    M := M
    M' := M₁
    subset := hMM₁
    add_mem_M := hM
    mem_ess := fun s hs => hs.2 s rfl
    le_d := ?_
    key := κ
    key_add := hκ
    key_eq := ?_
    cls_eq := ?_
    pivot := ⟨(C₀, k₀), hC₀⟩
    pivot_mem := hMM₁ hk₀
    exists_nsmul_mem := fun g hg => hk₀M g hg.1
    exists_aut := ?_ }⟩
  · intro s hs
    obtain ⟨t, hte, hcl, hdt⟩ := hlift (cls s)
    obtain ⟨t₁, hle₁, hiso⟩ := hisoM s hs t hte hcl
    rw [← hdt]
    exact (hmin _ _ _ _ s.2 hs t₁.2 hiso).trans (hle t₁ t hle₁)
  · intro s s' hs hs' e
    have hs'mc : IsSmoothMulticurve (Subtype.val '' s'.1.1 : Set S) := htaut _ _ s'.2 hs'
    have hsmc : IsSmoothMulticurve (Subtype.val '' s.1.1 : Set S) := htaut _ _ s.2 hs
    rw [hclsmc s hsmc, hclsmc s' hs'mc] at e
    exact hκM _ _ _ _ s.2 hs s'.2 hs' ((SmoothMulticurveClass.mk_eq_mk_iff hsmc hs'mc).1 e)
  · intro s s' hs hs' e
    have h1 : c s = c s' := hκM' _ _ _ _ s.2 hs.1 s'.2 hs'.1 e
    rw [hc s (hs.2 s rfl), hc s' (hs'.2 s' rfl)] at h1
    exact b.injective h1
  · intro s
    obtain ⟨e, h1, h2⟩ := hT s
    have hσ : ∀ i, ∃ j, (∃ r : R, e (b i) = r • b j) ∧
        (i ∈ s → ∃ t : L, vec t ∈ M₁ ∧ cls t = j) := by
      intro i
      obtain ⟨C, hC⟩ := i.exists_mem
      obtain ⟨C₁, hC₁, he₁⟩ := h1 C (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC)
      refine ⟨SmoothMulticurveClass.mk C₁ hC₁, ⟨1, ?_⟩, fun hi => ?_⟩
      · rw [one_smul, hb i C hC, he₁, hbmk]
      · obtain ⟨C', k, hn, hk, he⟩ := h2 i hi C hC
        have hmem : ∀ s' : L, vec s' = k → s' ∈ ess := fun s' hs' => by
          refine ⟨C₁, hC₁, ?_⟩
          have e' : s'.1.2 = k := hs'
          have hn' : lam.IsNormalCurve C' s'.1.2 := by
            rw [e']
            exact hn
          have h3 : c s' = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C' : Set S) :=
            curveClass_image_val_eq_of_isNormalCurve o R (w⁻¹ ^ 2) h s'.2 hn'
          rw [h3, ← he, he₁]
        refine ⟨⟨(C', k), hn⟩, ⟨hk, hmem⟩, ?_⟩
        have h4 : b (cls ⟨(C', k), hn⟩) = b (SmoothMulticurveClass.mk C₁ hC₁) := by
          rw [← hc _ (hmem ⟨(C', k), hn⟩ rfl), hbmk, ← he₁]
          exact he.symm
        exact b.injective h4
    choose σ hσ1 hσ2 using hσ
    exact ⟨e, σ, hσ1, hσ2⟩

end Skein
