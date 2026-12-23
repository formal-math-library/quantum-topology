/-
The centre of the skein algebra of a surface inside the image of a submodule under a homomorphism,
by the leading terms of the curves in normal position on the surface without finitely many
points.
-/
import Canon.Lemmas.Algebra.LeadingCentreTop
import Canon.Lemmas.Skein.ClosedDomain.ConeCommute
import Canon.Lemmas.Surface.VertexSlide.Multicurve

/-!
# The centre of the skein algebra of a filled surface, inside the image of a submodule

This file is the companion of `Canon.Lemmas.Skein.ClosedDomain.ConeCentre` for a homomorphism
`Ch` whose values are central only on a submodule `W` of its source: at a root of unity whose
order is divisible by four the threading of the Chebyshev polynomial is central on the skeins
of even diagrams and not on all skeins.

Let `S` be an oriented surface without boundary and `U` an open subset with finite complement,
with a smooth ideal triangulation `lam`; the subsets of `U` in normal position are seen in `S`.
In the skein algebra of `S` at `A = w⁻²` the leading terms of a central element have edge
numbers which pair trivially with all edge numbers, under the commutation factors
`w ^ (ω(k, k') - ω(k', k))` of the edge form `ω`.  If each such leading term is the leading term
of `Ch x` for some `x` in `W`, the central element is reached from `W` by descent on the degree.

## Main results

* `Skein.SkeinAlgebra.center_le_map_of_leading_isNormalCurve`: under the hypotheses of
  `Skein.SkeinAlgebra.injective_and_center_le_range_of_leading_isNormalCurve` on the degree, the
  sets `M ⊆ M'` of edge numbers, the key and the leading terms of `Ch`, every central element of
  the skein algebra at `A = w⁻²` lies in the image `Ch(W)` of a submodule `W`, if `Ch` is central
  on `W`, if the edge numbers in `M'` that pair trivially with `M` have the key of the `m`-th
  multiple of the edge numbers of a subset in normal position whose class lies in `W`, and if
  the automorphisms at the source which carry the isotopy classes into normal position have
  inverses preserving `W`.  For `W = ⊤` this is the statement on the centre of that theorem.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Surface

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F : Type v} {E : Type t}
  [Fintype F]

/-- **The centre lies in the image of a submodule, by leading terms of normal curves.**  Let `S`
be an oriented surface without boundary, `U` an open subset with finite complement and `lam` a
smooth ideal triangulation of `U`; the subsets of `U` in normal position are seen in `S`.  Let
`deg`, `M ⊆ M'`, `κ`, `k₀` and `m` be as in
`Skein.SkeinAlgebra.injective_and_center_le_range_of_leading_isNormalCurve`: a degree, additive
and strictly monotone on the nonnegative edge numbers; a set `M` of edge numbers closed under
addition, whose subsets in normal position are smooth multicurves of `S` of the least degree in
their isotopy class with a key `κ` determined by the class; a larger set `M'`, stable under
multiplication by `m` and under passing to the edge numbers of a subset in normal position
contained in a given one, on which the key determines the degree and the class in the skein
algebra at `A = w⁻²`; and `N • k₀ + g` in `M` for every `g` in `M'` and every large `N`.

Let `Ch` be a homomorphism from the skein algebra at `Aε` to the skein algebra at `A` which
sends the class of a subset in normal position with edge numbers `k` in `M'` to the class of
one with the edge numbers `m • k`, a smooth multicurve of `S` if the first is one, plus a
combination of classes of subsets in normal position with smaller edge numbers in `M'`.  Let
`W` be a submodule of the skein algebra at `Aε` such that

* `Ch x` is central for every `x` in `W`;
* whenever the edge numbers `g` in `M'` of a subset in normal position satisfy
  `w ^ (ω(g, k') - ω(k', g)) = 1`, for the edge form `ω` of the triangulation, for all edge
  numbers `k'` in `M` of subsets in normal position, the key of `g` is the key of `m • g₁` for
  the edge numbers `g₁` in `M'` of a subset in normal position whose class at `Aε` lies in `W`;
* every finite set of isotopy classes of smooth multicurves of `S` is carried to subsets
  isotopic to subsets in normal position with edge numbers in `M'` by a map of subsets which
  preserves the smooth multicurves and acts on their classes as an automorphism of the skein
  algebra at `A` and as an automorphism of the skein algebra at `Aε`, the two intertwined by
  `Ch`, the inverse of the second one mapping `W` into itself.

Then every central element of the skein algebra of `S` at `A = w⁻²` over a domain is `Ch x` for
some `x` in `W`.  No injectivity of `Ch` and no positivity of `m` is needed. -/
theorem SkeinAlgebra.center_le_map_of_leading_isNormalCurve {R : Type*}
    [CommRing R] [IsDomain R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S) {U : Opens S}
    (hU : ((U : Set S)ᶜ).Finite) (lam : IdealTriangulation U F E)
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U))
    {D Λ : Type*} [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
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
    {C₀ : Set U} {k₀ : E → ℤ} (hC₀ : lam.IsNormalCurve C₀ k₀)
    (hk₀M : ∀ g ∈ M', ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • k₀ + g ∈ M)
    {m : ℕ} (hmM' : ∀ g ∈ M', m • g ∈ M')
    (hdegκ : ∀ k ∈ M', ∀ k' ∈ M', κ k = κ k' → deg k = deg k')
    (hsub : ∀ (C C₁ : Set U) (k k₁ : E → ℤ), lam.IsNormalCurve C k → k ∈ M' →
      lam.IsNormalCurve C₁ k₁ → C₁ ⊆ C → k₁ ∈ M')
    {Aε : Rˣ} (Ch : SkeinAlgebra o R Aε →ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
    (W : Submodule R (SkeinAlgebra o R Aε))
    (hcen : ∀ x ∈ W, Ch x ∈ Subalgebra.center R (SkeinAlgebra o R (w⁻¹ ^ 2)))
    (hChW : ∀ (C : Set U) (k : E → ℤ), lam.IsNormalCurve C k → k ∈ M' →
      ∃ C' : Set U, lam.IsNormalCurve C' (m • k) ∧
        (IsSmoothMulticurve (Subtype.val '' C : Set S) →
          IsSmoothMulticurve (Subtype.val '' C' : Set S)) ∧
        Ch (curveClass o R Aε (Subtype.val '' C : Set S)) -
            curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C') ∈
          Submodule.span R {z | ∃ (D : Set U) (l : E → ℤ), lam.IsNormalCurve D l ∧ l ∈ M' ∧
            l < m • k ∧ z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)})
    (hrad : ∀ (C : Set U) (g : E → ℤ), lam.IsNormalCurve C g → g ∈ M' →
      (∀ (C' : Set U) (k' : E → ℤ), lam.IsNormalCurve C' k' → k' ∈ M →
        w ^ (Surface.edgeForm lam.side g k' - Surface.edgeForm lam.side k' g) = 1) →
      ∃ (C₁ : Set U) (g₁ : E → ℤ), lam.IsNormalCurve C₁ g₁ ∧ g₁ ∈ M' ∧ κ (m • g₁) = κ g ∧
        curveClass o R Aε (Subtype.val '' C₁ : Set S) ∈ W)
    (hT : ∀ s : Finset (SmoothMulticurveClass S),
      ∃ (eζ : SkeinAlgebra o R (w⁻¹ ^ 2) ≃ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
        (eε : SkeinAlgebra o R Aε ≃ₐ[R] SkeinAlgebra o R Aε) (φ : Set S → Set S),
        (∀ C, IsSmoothMulticurve C → IsSmoothMulticurve (φ C) ∧
          eζ (curveClass o R (w⁻¹ ^ 2) C) = curveClass o R (w⁻¹ ^ 2) (φ C) ∧
          eε (curveClass o R Aε C) = curveClass o R Aε (φ C)) ∧
        (∀ y, eζ (Ch y) = Ch (eε y)) ∧ (∀ y ∈ W, eε.symm y ∈ W) ∧
        ∀ c ∈ s, ∀ C ∈ c, ∃ (C' : Set U) (k : E → ℤ), lam.IsNormalCurve C' k ∧ k ∈ M' ∧
          SmoothIsotopic (φ C) (Subtype.val '' C' : Set S))
    {z : SkeinAlgebra o R (w⁻¹ ^ 2)}
    (hz : z ∈ Subalgebra.center R (SkeinAlgebra o R (w⁻¹ ^ 2))) :
    z ∈ W.map Ch.toLinearMap := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R (w⁻¹ ^ 2)
  have hbmk : ∀ (C : Set S) (hC : IsSmoothMulticurve C),
      b (SmoothMulticurveClass.mk C hC) = curveClass o R (w⁻¹ ^ 2) C := fun C hC =>
    hb _ _ ⟨hC, rfl⟩
  -- the family of the subsets in normal position, seen in `S`; the essential members are the
  -- smooth multicurves of `S`
  let L : Type _ := {p : Set U × (E → ℤ) // lam.IsNormalCurve p.1 p.2}
  let c : L → SkeinAlgebra o R (w⁻¹ ^ 2) := fun p =>
    curveClass o R (w⁻¹ ^ 2) (Subtype.val '' p.1.1 : Set S)
  let vec : L → E → ℤ := fun p => p.1.2
  let ess : Set L := {p | IsSmoothMulticurve (Subtype.val '' p.1.1 : Set S)}
  let cls : L → SmoothMulticurveClass S := fun p =>
    if hp : p ∈ ess then SmoothMulticurveClass.mk _ hp
    else SmoothMulticurveClass.mk ∅ isSmoothMulticurve_empty
  have hcls : ∀ (t : L) (ht : t ∈ ess), cls t = SmoothMulticurveClass.mk _ ht := fun t ht =>
    dif_pos ht
  have hc : ∀ t ∈ ess, c t = b (cls t) := fun t ht => by
    rw [hcls t ht, hbmk]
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
  have hpart : ∀ s : L, ∃ t : L, t ∈ ess ∧ t.1.1 ⊆ s.1.1 ∧ vec t ≤ vec s ∧
      ∃ r : R, c s = r • c t := by
    rintro ⟨⟨C, k⟩, hC⟩
    obtain ⟨C₁, k₁, n, hC₁, hsub₁, hle₁, hmc, heq⟩ :=
      exists_isNormalCurve_isSmoothMulticurve_curveClass_eq o R (w⁻¹ ^ 2) hC
    exact ⟨⟨(C₁, k₁), hC₁⟩, hmc, hsub₁, hle₁, _, heq⟩
  have hess : ∀ s : L, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t := fun s => by
    obtain ⟨t, ht, -, hts, hr⟩ := hpart s
    exact ⟨t, ht, hts, hr⟩
  -- every isotopy class has a member in normal position
  have hspanU : Submodule.span R
      (Set.range fun p : L => curveClass (o.restrictOpens U) R (w⁻¹ ^ 2) p.1.1) = ⊤ := by
    obtain ⟨bU, hbU⟩ :=
      exists_basis_curveClass_smoothMulticurveClass (o.restrictOpens U) R (w⁻¹ ^ 2)
    rw [eq_top_iff, ← bU.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨cU, rfl⟩
    obtain ⟨C, hC, k, hk⟩ := IdealTriangulation.IsNormalCurve.exists_mem h cU
    exact ⟨⟨(C, k), hk⟩, (hbU cU C hC).symm⟩
  have hspan : Submodule.span R (c '' ess) = ⊤ := by
    have hsurj := SkeinAlgebra.inclOpens_surjective_of_finite_compl (by simp) o R (w⁻¹ ^ 2) hU
    have hrange : LinearMap.range (SkeinAlgebra.inclOpens o R (w⁻¹ ^ 2) U).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 hsurj
    rw [eq_top_iff, ← hrange, ← Submodule.map_top, ← hspanU, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨t, hte, -, r, hr⟩ := hess p
    have h1 : (SkeinAlgebra.inclOpens o R (w⁻¹ ^ 2) U).toLinearMap
        (curveClass (o.restrictOpens U) R (w⁻¹ ^ 2) p.1.1) = c p :=
      SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R (w⁻¹ ^ 2) p.2
    rw [SetLike.mem_coe, h1, hr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, hte, rfl⟩)
  have hlift0 : ∀ i, ∃ t ∈ ess, cls t = i := by
    intro i
    have hsub' : c '' ess ⊆ b '' (cls '' ess) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨cls t, ⟨t, ht, rfl⟩, (hc t ht).symm⟩
    have hi : b i ∈ Submodule.span R (b '' (cls '' ess)) :=
      Submodule.span_mono hsub' (hspan ▸ Submodule.mem_top)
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
  -- the members of `M'` whose lifts are smooth multicurves
  let M₁ : Set (E → ℤ) := {k | k ∈ M' ∧ ∀ s : L, vec s = k → s ∈ ess}
  have hM₁ : ∀ s : L, vec s ∈ M' → s ∈ ess → vec s ∈ M₁ := fun s hs hse =>
    ⟨hs, fun s' hs' => by
      have e : s'.1.2 = s.1.2 := hs'
      have hn : lam.IsNormalCurve s'.1.1 s.1.2 := e ▸ s'.2
      exact (IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_iff h hn s.2).2 hse⟩
  have hMM₁ : M ⊆ M₁ := fun k hk =>
    ⟨hMM' hk, fun s hs => htaut _ _ s.2 (by
      have e : s.1.2 = k := hs
      rw [e]
      exact hk)⟩
  have htaut₁ : ∀ s : L, vec s ∈ M₁ → s ∈ ess := fun s hs => hs.2 s rfl
  have hmin₁ : ∀ s : L, vec s ∈ M → deg (vec s) ≤ d (cls s) := by
    intro s hs
    obtain ⟨t, hte, hcl, hdt⟩ := hlift (cls s)
    have hse : s ∈ ess := htaut₁ s (hMM₁ hs)
    rw [hcls t hte, hcls s hse] at hcl
    rw [← hdt]
    exact hmin _ _ _ _ s.2 hs t.2 ((SmoothMulticurveClass.mk_eq_mk_iff hse hte).1 hcl.symm)
  have hκM₁ : ∀ s s' : L, vec s ∈ M → vec s' ∈ M → cls s = cls s' →
      κ (vec s) = κ (vec s') := by
    intro s s' hs hs' e
    have hse : s ∈ ess := htaut₁ s (hMM₁ hs)
    have hse' : s' ∈ ess := htaut₁ s' (hMM₁ hs')
    rw [hcls s hse, hcls s' hse'] at e
    exact hκM _ _ _ _ s.2 hs s'.2 hs' ((SmoothMulticurveClass.mk_eq_mk_iff hse hse').1 e)
  have hκM₁' : ∀ s s' : L, vec s ∈ M₁ → vec s' ∈ M₁ → κ (vec s) = κ (vec s') →
      cls s = cls s' := by
    intro s s' hs hs' e
    have h1 : c s = c s' := hκM' _ _ _ _ s.2 hs.1 s'.2 hs'.1 e
    rw [hc s (htaut₁ s hs), hc s' (htaut₁ s' hs')] at h1
    exact b.injective h1
  -- a class of a subset in normal position with vector in `M'` below `v` is a multiple of a
  -- member with vector in `M₁` of smaller degree
  have hlow : ∀ (v : E → ℤ) (s : L), vec s ∈ M' → vec s < v →
      c s ∈ Submodule.span R (c '' {u | vec u ∈ M₁ ∧ deg (vec u) < deg v}) := by
    intro v s hs hsv
    obtain ⟨t, hte, hts, htle, r, hr⟩ := hpart s
    have htM' : vec t ∈ M' := hsub _ _ _ _ s.2 hs t.2 hts
    rw [hr]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ⟨hM₁ t htM' hte, ?_⟩, rfl⟩)
    exact (hle t s htle).trans_lt (hlt _ _ (hvec s) hsv)
  -- the two products of two members, with the commutation factor of the edge form
  let χ : (E → ℤ) → (E → ℤ) → R := fun k k' =>
    ((w ^ (Surface.edgeForm lam.side k k' - Surface.edgeForm lam.side k' k) : Rˣ) : R)
  have hprod₂ : ∀ s s' : L, ∃ s'' : L, vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈
        Submodule.span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}) ∧
      c s' * c s - (χ (vec s) (vec s') * a) • c s'' ∈
        Submodule.span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}) := by
    rintro ⟨⟨C, k⟩, hC⟩ ⟨⟨C', k'⟩, hC'⟩
    obtain ⟨C'', a, hC'', ha, hmem, hmem'⟩ :=
      exists_curveClass_image_val_mul_sub_smul_mem_span_and_swap w o lam h hC hC'
    have hsub' : {z | ∃ (D : Set U) (m : E → ℤ), lam.IsNormalCurve D m ∧ m < k + k' ∧
        IsSmoothMulticurve (Subtype.val '' D : Set S) ∧
        z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)} ⊆
          c '' {t | t ∈ ess ∧ vec t < k + k'} := by
      rintro _ ⟨D, m, hD, hm, hmc', rfl⟩
      exact ⟨⟨(D, m), hD⟩, ⟨hmc', hm⟩, rfl⟩
    exact ⟨⟨(C'', k + k'), hC''⟩, rfl, a, ha.ne_zero, Submodule.span_mono hsub' hmem,
      Submodule.span_mono hsub' hmem'⟩
  let Z₀ : Submodule R (SkeinAlgebra o R (w⁻¹ ^ 2)) := W.map Ch.toLinearMap
  have hZ₀ : ∀ y ∈ Z₀, ∀ a, y * a = a * y := by
    rintro _ ⟨x, hx, rfl⟩ a
    exact (Subalgebra.mem_center_iff.1 (hcen x hx) a).symm
  have hZ : ∀ t : L, vec t ∈ M₁ → (∀ s' : L, vec s' ∈ M → χ (vec t) (vec s') = 1) →
      ∃ y ∈ Z₀, y - c t ∈
        Submodule.span R (c '' {u | vec u ∈ M₁ ∧ deg (vec u) < deg (vec t)}) := by
    intro t ht hχ
    obtain ⟨C₁, g₁, hC₁, hg₁, hκg, hW₁⟩ := hrad t.1.1 t.1.2 t.2 ht.1 fun C' k' hC' hk' =>
      Units.ext (hχ ⟨(C', k'), hC'⟩ hk')
    obtain ⟨C', hC', -, hspan⟩ := hChW C₁ g₁ hC₁ hg₁
    have hct : curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C' : Set S) = c t :=
      hκM' _ _ _ _ hC' (hmM' _ hg₁) t.2 ht.1 hκg
    have hdt : deg (m • g₁) = deg (vec t) := hdegκ _ (hmM' _ hg₁) _ ht.1 hκg
    refine ⟨Ch (curveClass o R Aε (Subtype.val '' C₁ : Set S)), ⟨_, hW₁, rfl⟩, ?_⟩
    rw [← hct, ← hdt]
    refine Submodule.span_le.2 ?_ hspan
    rintro _ ⟨D, l, hD, hl, hlt', rfl⟩
    exact hlow (m • g₁) ⟨(D, l), hD⟩ hl hlt'
  have hT' : ∀ s : Finset (SmoothMulticurveClass S),
      ∃ (e : SkeinAlgebra o R (w⁻¹ ^ 2) ≃ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
        (σ : SmoothMulticurveClass S → SmoothMulticurveClass S),
        (∀ i, ∃ r : R, e (b i) = r • b (σ i)) ∧ (∀ i ∈ s, ∃ t : L, vec t ∈ M₁ ∧ cls t = σ i) ∧
          ∀ y ∈ Z₀, e.symm y ∈ Z₀ := by
    intro s
    obtain ⟨eζ, eε, φ, h1, h2, hW, h3⟩ := hT s
    have hσ : ∀ i, ∃ j, (∃ r : R, eζ (b i) = r • b j) ∧
        (i ∈ s → ∃ t : L, vec t ∈ M₁ ∧ cls t = j) := by
      intro i
      obtain ⟨C, hC⟩ := i.exists_mem
      obtain ⟨hφ, he, -⟩ := h1 C (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC)
      refine ⟨SmoothMulticurveClass.mk (φ C) hφ, ⟨1, ?_⟩, fun hi => ?_⟩
      · rw [one_smul, hb i C hC, hbmk]
        exact he
      · obtain ⟨C', k, hn, hk, hiso⟩ := h3 i hi C hC
        have hmc' : IsSmoothMulticurve (Subtype.val '' C' : Set S) :=
          hiso.isSmoothMulticurve hφ
        refine ⟨⟨(C', k), hn⟩, hM₁ ⟨(C', k), hn⟩ hk hmc', ?_⟩
        rw [hcls _ hmc']
        exact (SmoothMulticurveClass.mk_eq_mk_iff hmc' hφ).2 hiso.symm
    choose σ hσ1 hσ2 using hσ
    refine ⟨eζ, σ, hσ1, hσ2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨eε.symm x, hW x hx, ?_⟩
    apply eζ.injective
    rw [AlgEquiv.apply_symm_apply]
    change eζ (Ch (eε.symm x)) = Ch x
    rw [h2, AlgEquiv.apply_symm_apply]
  exact
    GradedDomain.center_le_of_leading_lift b c vec ess cls hc hess χ hprod₂ deg
      (fun s s' => hdeg _ _ (hvec s) (hvec s')) (fun t s hts => hlt _ _ (hvec t) hts) d hd
      M M₁ hMM₁ hM htaut₁ hmin₁ κ hκ hκM₁ hκM₁' ⟨(C₀, k₀), hC₀⟩ (fun g hg => hk₀M g hg.1)
      Z₀ hZ₀ hZ hT' hz

end Skein
