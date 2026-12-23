/-
The injectivity of a homomorphism of skein algebras and the centre of the skein algebra of a
surface, by the leading terms of the curves in normal position on the surface without finitely
many points.
-/
import Canon.Lemmas.Algebra.LeadingCentreInjective
import Canon.Lemmas.Skein.ClosedDomain.ConeCentreEven

/-!
# Injectivity and the centre in the skein algebra of a filled surface, by leading terms

Let `S` be an oriented surface without boundary and `U` an open subset with finite complement,
with a smooth ideal triangulation `lam`; the subsets of `U` in normal position are seen in `S`,
as in `Canon.Lemmas.Skein.ClosedDomain.ConeDomain`.  In the skein algebra of `S` at `A = w⁻²`
the product of the classes of two subsets in normal position with the edge numbers `k` and `k'`
is led by the class of one with the edge numbers `k + k'`.  A homomorphism from the skein
algebra at another parameter which sends the class of a subset in normal position with the edge
numbers `k` to the class of one with the edge numbers `m • k`, up to classes with smaller edge
numbers, therefore sends an element with a leading term to one with a leading term, and is
injective.  When its values are central and every leading term of a central element is one of
its values up to smaller terms, its range is the whole centre, by
`Skein.SkeinAlgebra.center_le_map_of_leading_isNormalCurve` for the whole source.

## Main results

* `Skein.SkeinAlgebra.injective_of_leading_isNormalCurve`: under the hypotheses of
  `Skein.SkeinAlgebra.nonempty_leadingLift_of_leading_isNormalCurve` on the degree, the sets `M ⊆ M'`
  of edge numbers and the key, a homomorphism `Ch` from the skein algebra of `S` at another
  parameter is injective, if `Ch` sends the class of a subset in normal position with edge
  numbers `k` in `M'` to the class of one with the edge numbers `m • k`, up to classes with
  smaller edge numbers in `M'`, and if every finite set of isotopy classes of smooth multicurves
  is carried into the classes of subsets in normal position with edge numbers in `M'` by
  automorphisms of the two skein algebras which `Ch` intertwines.
* `Skein.SkeinAlgebra.injective_and_center_le_range_of_leading_isNormalCurve`: if moreover the
  values of `Ch` are central and the edge numbers in `M'` that pair trivially with `M` have the
  key of an `m`-th multiple, the range of `Ch` contains the centre of the skein algebra at
  `A = w⁻²`.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Surface

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F : Type v} {E : Type t}

/-- **Injectivity, by leading terms of normal curves.**  Let `S` be an oriented surface without
boundary, `U` an open subset with finite complement and `lam` a smooth ideal triangulation of
`U`; the subsets of `U` in normal position are seen in `S`.  Let `deg`, `M ⊆ M'` and `κ` be a
degree, two sets of edge numbers and a key: the degree is additive and strictly monotone on the
nonnegative edge numbers, the subsets in normal position with edge numbers in `M` are smooth
multicurves of `S` of the least degree in their isotopy class, with a key determined by the
class, two subsets in normal position with edge numbers in `M'` and equal keys have the same
class in the skein algebra at `A = w⁻²`, and `N • k₀ + g` is in `M` for every `g` in `M'` and
every large `N`, for the edge numbers `k₀` of a subset in normal position.  Let moreover

* `M'` be stable under multiplication by `m > 0`, and the edge numbers of a subset in normal
  position contained in one with edge numbers in `M'` be in `M'`;
* `Ch` be a homomorphism from the skein algebra at `Aε` to the skein algebra at `A` which sends
  the class of a subset in normal position with edge numbers `k` in `M'` to the class of one
  with the edge numbers `m • k`, a smooth multicurve of `S` if the first is one, plus a
  combination of classes of subsets in normal position with smaller edge numbers in `M'`;
* every finite set of isotopy classes of smooth multicurves of `S` be carried to subsets
  isotopic to subsets in normal position with edge numbers in `M'` by a map of subsets which
  preserves the smooth multicurves and acts on their classes as an automorphism of the skein
  algebra at `A` and as an automorphism of the skein algebra at `Aε`, the two intertwined by
  `Ch`.

Then `Ch` is injective, over a domain.  The values of `Ch` need not be central, and `A` is any
unit with a square root. -/
theorem SkeinAlgebra.injective_of_leading_isNormalCurve [Finite F] {R : Type*}
    [CommRing R] [IsDomain R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S) {U : Opens S}
    (hU : ((U : Set S)ᶜ).Finite) (lam : IdealTriangulation U F E)
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U))
    {D Λ : Type*} [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
    [WellFoundedLT D] [AddCommMonoid Λ] [LinearOrder Λ] [IsOrderedCancelAddMonoid Λ]
    (deg : (E → ℤ) → D)
    (hdeg : ∀ k k', 0 ≤ k → 0 ≤ k' → deg (k + k') = deg k + deg k')
    (hlt : ∀ m k, 0 ≤ m → m < k → deg m < deg k)
    (M M' : Set (E → ℤ)) (hMM' : M ⊆ M')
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
    {m : ℕ} (hm : 0 < m) (hmM' : ∀ g ∈ M', m • g ∈ M')
    (hsub : ∀ (C C₁ : Set U) (k k₁ : E → ℤ), lam.IsNormalCurve C k → k ∈ M' →
      lam.IsNormalCurve C₁ k₁ → C₁ ⊆ C → k₁ ∈ M')
    {Aε : Rˣ} (Ch : SkeinAlgebra o R Aε →ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
    (hChW : ∀ (C : Set U) (k : E → ℤ), lam.IsNormalCurve C k → k ∈ M' →
      ∃ C' : Set U, lam.IsNormalCurve C' (m • k) ∧
        (IsSmoothMulticurve (Subtype.val '' C : Set S) →
          IsSmoothMulticurve (Subtype.val '' C' : Set S)) ∧
        Ch (curveClass o R Aε (Subtype.val '' C : Set S)) -
            curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C') ∈
          Submodule.span R {z | ∃ (D : Set U) (l : E → ℤ), lam.IsNormalCurve D l ∧ l ∈ M' ∧
            l < m • k ∧ z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)})
    (hT : ∀ s : Finset (SmoothMulticurveClass S),
      ∃ (eζ : SkeinAlgebra o R (w⁻¹ ^ 2) ≃ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
        (eε : SkeinAlgebra o R Aε ≃ₐ[R] SkeinAlgebra o R Aε) (φ : Set S → Set S),
        (∀ C, IsSmoothMulticurve C → IsSmoothMulticurve (φ C) ∧
          eζ (curveClass o R (w⁻¹ ^ 2) C) = curveClass o R (w⁻¹ ^ 2) (φ C) ∧
          eε (curveClass o R Aε C) = curveClass o R Aε (φ C)) ∧
        (∀ y, eζ (Ch y) = Ch (eε y)) ∧
        ∀ c ∈ s, ∀ C ∈ c, ∃ (C' : Set U) (k : E → ℤ), lam.IsNormalCurve C' k ∧ k ∈ M' ∧
          SmoothIsotopic (φ C) (Subtype.val '' C' : Set S)) :
    Function.Injective Ch := by
  classical
  cases nonempty_fintype F
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R (w⁻¹ ^ 2)
  obtain ⟨b', hb'⟩ := exists_basis_curveClass_smoothMulticurveClass o R Aε
  have hbmk : ∀ (C : Set S) (hC : IsSmoothMulticurve C),
      b (SmoothMulticurveClass.mk C hC) = curveClass o R (w⁻¹ ^ 2) C := fun C hC =>
    hb _ _ ⟨hC, rfl⟩
  have hbmk' : ∀ (C : Set S) (hC : IsSmoothMulticurve C),
      b' (SmoothMulticurveClass.mk C hC) = curveClass o R Aε C := fun C hC =>
    hb' _ _ ⟨hC, rfl⟩
  -- the family of the subsets in normal position, seen in `S`; the essential members are the
  -- smooth multicurves of `S`
  let L : Type _ := {p : Set U × (E → ℤ) // lam.IsNormalCurve p.1 p.2}
  let c : L → SkeinAlgebra o R (w⁻¹ ^ 2) := fun p =>
    curveClass o R (w⁻¹ ^ 2) (Subtype.val '' p.1.1 : Set S)
  let vec : L → E → ℤ := fun p => p.1.2
  let ess : Set L := {p | IsSmoothMulticurve (Subtype.val '' p.1.1 : Set S)}
  let cls : L → SmoothMulticurveClass S := fun p =>
    if hp : IsSmoothMulticurve (Subtype.val '' p.1.1 : Set S) then SmoothMulticurveClass.mk _ hp
    else SmoothMulticurveClass.mk ∅ isSmoothMulticurve_empty
  have hcls : ∀ (t : L) (ht : IsSmoothMulticurve (Subtype.val '' t.1.1 : Set S)),
      cls t = SmoothMulticurveClass.mk _ ht := fun t ht => dif_pos ht
  have hc : ∀ t ∈ ess, c t = b (cls t) := fun t ht => by rw [hcls t ht, hbmk]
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
  have hpart : ∀ s : L, ∃ t ∈ ess, t.1.1 ⊆ s.1.1 ∧ vec t ≤ vec s ∧ ∃ r : R, c s = r • c t := by
    rintro ⟨⟨C, k⟩, hC⟩
    obtain ⟨C₁, k₁, j, hC₁, hsub₁, hle₁, hmc, heq⟩ :=
      exists_isNormalCurve_isSmoothMulticurve_curveClass_eq o R (w⁻¹ ^ 2) hC
    exact ⟨⟨(C₁, k₁), hC₁⟩, hmc, hsub₁, hle₁, _, heq⟩
  have hess : ∀ s : L, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t := fun s => by
    obtain ⟨t, ht, -, hts, hr⟩ := hpart s
    exact ⟨t, ht, hts, hr⟩
  -- the product of two members
  have hprod : ∀ s s' : L, ∃ s'' : L, vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈
        Submodule.span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}) := by
    rintro ⟨⟨C, k⟩, hC⟩ ⟨⟨C', k'⟩, hC'⟩
    obtain ⟨C'', a, hC'', ha, hmem⟩ :=
      exists_curveClass_image_val_mul_sub_smul_mem_span w o lam h hC hC'
    refine ⟨⟨(C'', k + k'), hC''⟩, rfl, a, ha.ne_zero, Submodule.span_mono ?_ hmem⟩
    rintro _ ⟨D, m, hD, hm, hmc', rfl⟩
    exact ⟨⟨(D, m), hD⟩, ⟨hmc', hm⟩, rfl⟩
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
      exact (IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_iff h s.2 hn).1 hse⟩
  have hMM₁ : M ⊆ M₁ := fun k hk =>
    ⟨hMM' hk, fun s hs => htaut _ _ s.2 (by
      have e : s.1.2 = k := hs
      rw [e]
      exact hk)⟩
  have htaut₁ : ∀ s : L, vec s ∈ M₁ → s ∈ ess := fun s hs => hs.2 s rfl
  have hmin₁ : ∀ s : L, vec s ∈ M → deg (vec s) ≤ d (cls s) := by
    intro s hs
    obtain ⟨t, hte, hcl, hdt⟩ := hlift (cls s)
    have hsmc : IsSmoothMulticurve (Subtype.val '' s.1.1 : Set S) := htaut _ _ s.2 hs
    rw [hcls t hte, hcls s hsmc] at hcl
    rw [← hdt]
    exact hmin _ _ _ _ s.2 hs t.2 ((SmoothMulticurveClass.mk_eq_mk_iff hsmc hte).1 hcl.symm)
  have hκM₁ : ∀ s s' : L, vec s ∈ M → vec s' ∈ M → cls s = cls s' →
      κ (vec s) = κ (vec s') := by
    intro s s' hs hs' e
    have hs'mc : IsSmoothMulticurve (Subtype.val '' s'.1.1 : Set S) := htaut _ _ s'.2 hs'
    have hsmc : IsSmoothMulticurve (Subtype.val '' s.1.1 : Set S) := htaut _ _ s.2 hs
    rw [hcls s hsmc, hcls s' hs'mc] at e
    exact hκM _ _ _ _ s.2 hs s'.2 hs' ((SmoothMulticurveClass.mk_eq_mk_iff hsmc hs'mc).1 e)
  have hκM₁' : ∀ s s' : L, vec s ∈ M₁ → vec s' ∈ M₁ → κ (vec s) = κ (vec s') →
      cls s = cls s' := by
    intro s s' hs hs' e
    have h1 : c s = c s' := hκM' _ _ _ _ s.2 hs.1 s'.2 hs'.1 e
    rw [hc s (htaut₁ s hs), hc s' (htaut₁ s' hs')] at h1
    exact b.injective h1
  have hω : ∀ g ∈ M₁, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • k₀ + g ∈ M := fun g hg => hk₀M g hg.1
  -- classes of subsets in normal position with smaller edge numbers in `M'` are combinations
  -- of members with vectors in `M₁` of smaller degree
  have hlow : ∀ v : E → ℤ, Submodule.span R {z | ∃ (D : Set U) (l : E → ℤ),
      lam.IsNormalCurve D l ∧ l ∈ M' ∧ l < v ∧ z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)} ≤
      Submodule.span R (c '' {u | vec u ∈ M₁ ∧ deg (vec u) < deg v}) := by
    intro v
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, l, hD, hl, hlv, rfl⟩
    obtain ⟨t, hte, hsubt, htl, r, hr⟩ := hpart ⟨(D, l), hD⟩
    have h1 : curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D : Set S) = r • c t := hr
    rw [SetLike.mem_coe, h1]
    refine Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨t, ⟨hM₁ t (hsub D t.1.1 l t.1.2 hD hl t.2 hsubt) hte, ?_⟩, rfl⟩)
    exact lt_of_le_of_lt (hle t ⟨(D, l), hD⟩ htl) (hlt _ _ (hvec ⟨(D, l), hD⟩) hlv)
  -- the multiples of a vector
  have hκ0 : κ 0 = 0 := by
    have h1 := hκ 0 0
    rw [add_zero] at h1
    exact (add_eq_left.1 h1.symm)
  have hκm : ∀ (n : ℕ) (k : E → ℤ), κ (n • k) = n • κ k := by
    intro n k
    induction n with
    | zero => rw [zero_nsmul, zero_nsmul, hκ0]
    | succ n ih => rw [succ_nsmul, succ_nsmul, hκ, ih]
  have hdeg0 : deg 0 = 0 := by
    have h1 := hdeg 0 0 le_rfl le_rfl
    rw [add_zero] at h1
    exact (add_eq_left.1 h1.symm)
  have hdegm : ∀ (n : ℕ) (k : E → ℤ), 0 ≤ k → deg (n • k) = n • deg k := by
    intro n k hk
    induction n with
    | zero => rw [zero_nsmul, zero_nsmul, hdeg0]
    | succ n ih => rw [succ_nsmul, succ_nsmul, hdeg _ _ (nsmul_nonneg hk n) hk, ih]
  have hinj : Function.Injective Ch.toLinearMap := by
    refine GradedDomain.injective_of_leading_lift b c vec ess cls hc hess hprod deg
      (fun s s' => hdeg _ _ (hvec s) (hvec s')) (fun t s hts => hlt _ _ (hvec t) hts) d hd
      M M₁ hMM₁ htaut₁ hmin₁ κ hκ hκM₁ hκM₁' ⟨(C₀, k₀), hC₀⟩ hω
      b' Ch.toLinearMap hm ?hE ?hT
    case hE =>
      -- the image of the class of a multicurve in normal position is led by its cable
      intro t ht
      have hte : t ∈ ess := htaut₁ t ht
      obtain ⟨C', hC', hmc, hspan⟩ := hChW t.1.1 t.1.2 t.2 ht.1
      refine ⟨⟨(C', m • t.1.2), hC'⟩, hM₁ ⟨(C', m • t.1.2), hC'⟩ (hmM' _ ht.1) (hmc hte),
        hκm m _, hdegm m _ (hvec t), ?_⟩
      rw [hcls t hte, hbmk']
      exact hlow (m • t.1.2) hspan
    case hT =>
      -- the automorphisms of a diffeomorphism that carries the classes into the cone
      intro s
      obtain ⟨eζ, eε, φ, h1, h2, h3⟩ := hT s
      have hσ : ∀ i, ∃ j, (∃ r : R, eε.toLinearEquiv (b' i) = r • b' j) ∧
          (i ∈ s → ∃ t : L, vec t ∈ M₁ ∧ cls t = j) := by
        intro i
        obtain ⟨C, hC⟩ := i.exists_mem
        obtain ⟨hφ, -, he⟩ := h1 C (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC)
        refine ⟨SmoothMulticurveClass.mk (φ C) hφ, ⟨1, ?_⟩, fun hi => ?_⟩
        · rw [one_smul, hb' i C hC, hbmk']
          exact he
        · obtain ⟨C', k, hn, hk, hiso⟩ := h3 i hi C hC
          have hmc' : IsSmoothMulticurve (Subtype.val '' C' : Set S) :=
            hiso.isSmoothMulticurve hφ
          refine ⟨⟨(C', k), hn⟩, hM₁ ⟨(C', k), hn⟩ hk hmc', ?_⟩
          rw [hcls _ hmc']
          exact (SmoothMulticurveClass.mk_eq_mk_iff hmc' hφ).2 hiso.symm
      choose σ hσ1 hσ2 using hσ
      exact ⟨eζ.toLinearEquiv, eε.toLinearEquiv, σ, hσ1, hσ2, h2⟩
  exact hinj

/-- **The centre and injectivity, by leading terms of normal curves.**  Let `S` be an oriented
surface without boundary, `U` an open subset with finite complement and `lam` a smooth ideal
triangulation of `U`; the subsets of `U` in normal position are seen in `S`.  Let `deg`,
`M ⊆ M'` and `κ` be a degree, two sets of edge numbers and a key as in
`Skein.SkeinAlgebra.nonempty_leadingLift_of_leading_isNormalCurve`: the degree is additive and
strictly monotone on the nonnegative edge numbers, `M` is closed under addition, the subsets in
normal position with edge numbers in `M` are smooth multicurves of `S` of the least degree in
their isotopy class, with a key determined by the class, two subsets in normal position with
edge numbers in `M'` and equal keys have the same class in the skein algebra at `A = w⁻²`, and
`N • k₀ + g` is in `M` for every `g` in `M'` and every large `N`.  Let moreover

* `M'` be stable under multiplication by `m > 0`, the key determine the degree on `M'`, and the
  edge numbers of a subset in normal position contained in one with edge numbers in `M'` be in
  `M'`;
* `Ch` be a homomorphism from the skein algebra at `Aε` to the skein algebra at `A`, with
  central values, which sends the class of a subset in normal position with edge numbers `k` in
  `M'` to the class of one with the edge numbers `m • k`, a smooth multicurve of `S` if the
  first is one, plus a combination of classes of subsets in normal position with smaller edge
  numbers in `M'`;
* whenever the edge numbers `g` in `M'` of a subset in normal position satisfy
  `w ^ (ω(g, k') - ω(k', g)) = 1`, for the edge form `ω` of the triangulation, for all edge
  numbers `k'` in `M` of subsets in normal position, the key of `g` be the key of `m • g₁` for
  edge numbers `g₁` in `M'` of a subset in normal position;
* every finite set of isotopy classes of smooth multicurves of `S` be carried to subsets
  isotopic to subsets in normal position with edge numbers in `M'` by a map of subsets which
  preserves the smooth multicurves and acts on their classes as an automorphism of the skein
  algebra at `A` and as an automorphism of the skein algebra at `Aε`, the two intertwined by
  `Ch`.

Then `Ch` is injective, and every central element of the skein algebra of `S` at `A = w⁻²` over
a domain is a value of `Ch`. -/
theorem SkeinAlgebra.injective_and_center_le_range_of_leading_isNormalCurve [Fintype F]
    {R : Type*} [CommRing R] [IsDomain R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S)
    {U : Opens S}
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
    {m : ℕ} (hm : 0 < m) (hmM' : ∀ g ∈ M', m • g ∈ M')
    (hdegκ : ∀ k ∈ M', ∀ k' ∈ M', κ k = κ k' → deg k = deg k')
    (hsub : ∀ (C C₁ : Set U) (k k₁ : E → ℤ), lam.IsNormalCurve C k → k ∈ M' →
      lam.IsNormalCurve C₁ k₁ → C₁ ⊆ C → k₁ ∈ M')
    {Aε : Rˣ} (Ch : SkeinAlgebra o R Aε →ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
    (hcen : ∀ x, Ch x ∈ Subalgebra.center R (SkeinAlgebra o R (w⁻¹ ^ 2)))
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
      ∃ (C₁ : Set U) (g₁ : E → ℤ), lam.IsNormalCurve C₁ g₁ ∧ g₁ ∈ M' ∧ κ (m • g₁) = κ g)
    (hT : ∀ s : Finset (SmoothMulticurveClass S),
      ∃ (eζ : SkeinAlgebra o R (w⁻¹ ^ 2) ≃ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
        (eε : SkeinAlgebra o R Aε ≃ₐ[R] SkeinAlgebra o R Aε) (φ : Set S → Set S),
        (∀ C, IsSmoothMulticurve C → IsSmoothMulticurve (φ C) ∧
          eζ (curveClass o R (w⁻¹ ^ 2) C) = curveClass o R (w⁻¹ ^ 2) (φ C) ∧
          eε (curveClass o R Aε C) = curveClass o R Aε (φ C)) ∧
        (∀ y, eζ (Ch y) = Ch (eε y)) ∧
        ∀ c ∈ s, ∀ C ∈ c, ∃ (C' : Set U) (k : E → ℤ), lam.IsNormalCurve C' k ∧ k ∈ M' ∧
          SmoothIsotopic (φ C) (Subtype.val '' C' : Set S)) :
    Function.Injective Ch ∧ Subalgebra.center R (SkeinAlgebra o R (w⁻¹ ^ 2)) ≤ Ch.range := by
  refine ⟨injective_of_leading_isNormalCurve w o hU lam h deg hdeg hlt M M' hMM' htaut hmin κ hκ
    hκM hκM' hC₀ hk₀M hm hmM' hsub Ch hChW hT, fun z hz => ?_⟩
  -- the centre, from the statement for the image of a submodule at the whole source
  have hzW : z ∈ (⊤ : Submodule R (SkeinAlgebra o R Aε)).map Ch.toLinearMap := by
    refine center_le_map_of_leading_isNormalCurve w o hU lam h deg hdeg hlt M M' hMM' hM htaut
      hmin κ hκ hκM hκM' hC₀ hk₀M hmM' hdegκ hsub Ch ⊤ (fun x _ => hcen x) hChW ?_ ?_ hz
    · intro C g hC hg hcomm
      obtain ⟨C₁, g₁, hC₁, hg₁, hκg⟩ := hrad C g hC hg hcomm
      exact ⟨C₁, g₁, hC₁, hg₁, hκg, Submodule.mem_top⟩
    · intro s
      obtain ⟨eζ, eε, φ, h1, h2, h3⟩ := hT s
      exact ⟨eζ, eε, φ, h1, h2, fun _ _ => Submodule.mem_top, h3⟩
  obtain ⟨y, -, hy⟩ := hzW
  exact ⟨y, hy⟩

end Skein
