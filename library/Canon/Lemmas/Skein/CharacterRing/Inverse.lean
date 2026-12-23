/-
The skein module at `A = -1` is the skein algebra of the fundamental group: the formal part.
-/
import Canon.CharacterVariety.GroupSkein
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.RepresentsLoopHomotopic
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.ModuleLift
import Canon.Skein.Cores
import Canon.Skein.Module
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.MvPolynomial.Basic
import Canon.Lemmas.Skein.CharacterRing.CharacterClass

/-!
# The skein module at `A = -1` and the skein algebra of the fundamental group

For a connected oriented 3-manifold `M`, the theorem of Bullock and of Przytycki and Sikora
identifies the skein module of `M` at `A = -1` with the skein algebra of the group `π₁(M, x)`:
a framed link goes to the product of the classes `-[γ]` of the elements represented by its
components.  The proof has a topological part and a formal part.  The topological part
consists of five facts:

* the trace formula is compatible with the skein relations, so that it defines a linear map
  from the skein module to the skein algebra of the group;
* every finite family of elements of the fundamental group is represented by the components
  of a framed link;
* at `A = -1` the class of a framed link depends only on the free homotopy classes of its
  components;
* a trivial component multiplies the class by `-2`;
* for elements `g`, `h` and a family `s`, framed links representing `s ∪ {g, h}`,
  `s ∪ {g h}` and `s ∪ {g h⁻¹}` form a skein triple.

This file derives the isomorphism from these five facts.  The inverse map is defined on the
polynomial ring in the elements of the group, by sending a monomial to the signed class of a
framed link whose components represent its factors, and it passes to the skein algebra of
the group because the last two facts are its defining relations.

## Main results

* `Skein.exists_linearEquiv_groupSkeinAlgebra_of`: the isomorphism of the skein module at
  `A = -1` with the skein algebra of the fundamental group, from the five facts.
-/

open scoped Manifold ContDiff

namespace Skein

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- If the class of a framed link in the skein module depends only on the free homotopy
classes of its core curves, then two framed links with the same multiset of core classes
have the same class. -/
theorem FramedLink.HasCoreClasses.mk_eq
    (hhom : ∀ (k : ℕ) (L L' : FramedLink I M) (c c' : Fin k → C(Circle, M)), L.HasCores c →
      L'.HasCores c' → (∀ i, (c i).Homotopic (c' i)) →
      SkeinModule.mk o R A L = SkeinModule.mk o R A L')
    {L L' : FramedLink I M} {x : M} {s : Multiset (FundamentalGroup M x)}
    (h : L.HasCoreClasses x s) (h' : L'.HasCoreClasses x s) :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' := by
  obtain ⟨k, c, γ, hc, hγ, rfl⟩ := h
  obtain ⟨k', c', γ', hc', hγ', hs⟩ := h'
  obtain ⟨e, he⟩ := Fintype.exists_equiv_of_map_univ_eq γ γ' hs.symm
  obtain rfl : k = k' := Fin.equiv_iff_eq.1 ⟨e⟩
  exact hhom k L L' c (fun i => c' (e i)) hc (hc'.reindex e) fun i =>
    (hγ i).homotopic (by rw [← he i]; exact hγ' (e i))

open CharacterVariety in
/-- **The skein module at `A = -1` is the skein algebra of the fundamental group, from five
facts.**  Let `M` be a connected oriented manifold.  Suppose that

* (`hΨ`) there is a linear map `Ψ` from the skein module of `M` over `ℂ` at `A = -1` to the
  skein algebra of `π₁(M, x)` sending every framed link to the product of the classes `-[γ]`
  of the elements represented by its core curves;
* (`hreal`) every finite family of elements of `π₁(M, x)` is represented by the core curves
  of a framed link;
* (`hhom`) two framed links whose core curves are freely homotopic, one by one, have the same
  class in the skein module;
* (`hO`) for every multiset `s` there are framed links with core classes `s` and `1, s` whose
  classes differ by the factor `-2`;
* (`hrel`) for every multiset `s` and elements `g`, `h` there are framed links with core
  classes `g, h, s`, then `g h, s` and `g h⁻¹, s`, whose classes satisfy the skein relation at
  `A = -1`.

Then `Ψ` is an isomorphism: there is a linear isomorphism of the skein module onto the skein
algebra of the group with the same values on framed links.  Its inverse sends a product
`[g₁] ⋯ [gₖ]` to `(-1) ^ k` times the class of a framed link with core classes
`g₁, …, gₖ`. -/
theorem exists_linearEquiv_groupSkeinAlgebra_of [ConnectedSpace M]
    (o : Manifold.Orientation I M) (x : M)
    (hΨ : ∃ Ψ : SkeinModule o ℂ (-1) →ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x),
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          Ψ (SkeinModule.mk o ℂ (-1) L) = ∏ i, -GroupSkeinAlgebra.of ℂ (γ i))
    (hreal : ∀ (k : ℕ) (γ : Fin k → FundamentalGroup M x),
      ∃ (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c ∧
        ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (hhom : ∀ (k : ℕ) (L L' : FramedLink I M) (c c' : Fin k → C(Circle, M)), L.HasCores c →
      L'.HasCores c' → (∀ i, (c i).Homotopic (c' i)) →
      SkeinModule.mk o ℂ (-1) L = SkeinModule.mk o ℂ (-1) L')
    (hO : ∀ s : Multiset (FundamentalGroup M x), ∃ L L' : FramedLink I M,
      L.HasCoreClasses x s ∧ L'.HasCoreClasses x (1 ::ₘ s) ∧
        SkeinModule.mk o ℂ (-1) L' = -(2 : ℂ) • SkeinModule.mk o ℂ (-1) L)
    (hrel : ∀ (s : Multiset (FundamentalGroup M x)) (g h : FundamentalGroup M x),
      ∃ Lp L0 Li : FramedLink I M, Lp.HasCoreClasses x (g ::ₘ h ::ₘ s) ∧
        L0.HasCoreClasses x ((g * h) ::ₘ s) ∧ Li.HasCoreClasses x ((g * h⁻¹) ::ₘ s) ∧
        SkeinModule.mk o ℂ (-1) Lp =
          -SkeinModule.mk o ℂ (-1) L0 - SkeinModule.mk o ℂ (-1) Li) :
    ∃ e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x),
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          e (SkeinModule.mk o ℂ (-1) L) = ∏ i, -GroupSkeinAlgebra.of ℂ (γ i) := by
  classical
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨Ψ, hΨ⟩ := hΨ
  -- the signed class of a framed link with given core classes
  choose Lk hLk using FramedLink.exists_hasCoreClasses hreal
  let Λ : Multiset (FundamentalGroup M x) → SkeinModule o ℂ (-1) := fun s =>
    (-1 : ℂ) ^ Multiset.card s • SkeinModule.mk o ℂ (-1) (Lk s)
  have hΛ : ∀ (s : Multiset (FundamentalGroup M x)) (L : FramedLink I M),
      L.HasCoreClasses x s →
        Λ s = (-1 : ℂ) ^ Multiset.card s • SkeinModule.mk o ℂ (-1) L :=
    fun s L hL => by
      show (-1 : ℂ) ^ Multiset.card s • _ = _
      rw [FramedLink.HasCoreClasses.mk_eq hhom (hLk s) hL]
  have hΛ1 : ∀ s, Λ (1 ::ₘ s) = (2 : ℂ) • Λ s := by
    intro s
    obtain ⟨L, L', hL, hL', h⟩ := hO s
    rw [hΛ _ L' hL', hΛ _ L hL, h, Multiset.card_cons, pow_succ]
    module
  have hΛ2 : ∀ s g h,
      Λ (g ::ₘ h ::ₘ s) = Λ ((g * h) ::ₘ s) + Λ ((g * h⁻¹) ::ₘ s) := by
    intro s g h
    obtain ⟨Lp, L0, Li, hp, h0, hi, hr⟩ := hrel s g h
    rw [hΛ _ Lp hp, hΛ _ L0 h0, hΛ _ Li hi, hr]
    simp only [Multiset.card_cons, pow_succ]
    module
  have hΨΛ : ∀ s, Ψ (Λ s) = (s.map (GroupSkeinAlgebra.of ℂ)).prod := by
    intro s
    obtain ⟨k, c, γ, hc, hγ, hs⟩ := hLk s
    show Ψ ((-1 : ℂ) ^ Multiset.card s • _) = _
    rw [map_smul, hΨ k _ c hc γ hγ, ← hs, Multiset.card_map, Multiset.map_map,
      Finset.prod_neg, Algebra.smul_def]
    simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin, map_pow, map_neg, map_one]
    rw [← mul_assoc, ← mul_pow]
    simp [Finset.prod_eq_multiset_prod]
  -- the inverse map on the polynomial ring in the elements of the group
  let lam : MvPolynomial (FundamentalGroup M x) ℂ →ₗ[ℂ] SkeinModule o ℂ (-1) :=
    (MvPolynomial.basisMonomials (FundamentalGroup M x) ℂ).constr ℂ fun m =>
      Λ (Finsupp.toMultiset m)
  have hlam : ∀ m, lam (MvPolynomial.monomial m 1) = Λ (Finsupp.toMultiset m) := fun m => by
    have h := (MvPolynomial.basisMonomials (FundamentalGroup M x) ℂ).constr_basis ℂ
      (fun m => Λ (Finsupp.toMultiset m)) m
    rwa [MvPolynomial.coe_basisMonomials] at h
  let q : MvPolynomial (FundamentalGroup M x) ℂ →ₐ[ℂ]
      GroupSkeinAlgebra ℂ (FundamentalGroup M x) :=
    MvPolynomial.aeval (GroupSkeinAlgebra.of ℂ)
  have hq : Function.Surjective q := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact GroupSkeinAlgebra.adjoin_range_of
  have hqm : ∀ m : FundamentalGroup M x →₀ ℕ, q (MvPolynomial.monomial m 1) =
      ((Finsupp.toMultiset m).map (GroupSkeinAlgebra.of ℂ)).prod := by
    intro m
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.toMultiset_map,
      Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  -- it kills the relations
  have hgen : ∀ r ∈ GroupSkeinAlgebra.polyRelations ℂ (FundamentalGroup M x),
      ∀ a : MvPolynomial (FundamentalGroup M x) ℂ, lam (a * r) = 0 := by
    intro r hr a
    have h0 : lam.comp (LinearMap.mulRight ℂ r) = 0 := by
      refine (MvPolynomial.basisMonomials (FundamentalGroup M x) ℂ).ext fun m => ?_
      rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.zero_apply]
      rcases hr with rfl | ⟨⟨g, h⟩, rfl⟩
      · have e1 : MvPolynomial.monomial m (1 : ℂ) * (MvPolynomial.X 1 - 2) =
            MvPolynomial.monomial (m + Finsupp.single 1 1) 1 -
              (2 : ℂ) • MvPolynomial.monomial m 1 := by
          rw [mul_sub, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, mul_two, two_smul]
        rw [e1, map_sub, map_smul, hlam, hlam, map_add, Finsupp.toMultiset_single, one_smul,
          add_comm, Multiset.singleton_add, hΛ1, sub_self]
      · have e2 : MvPolynomial.monomial m (1 : ℂ) *
            (MvPolynomial.X g * MvPolynomial.X h - MvPolynomial.X (g * h) -
              MvPolynomial.X (g * h⁻¹)) =
            MvPolynomial.monomial (m + (Finsupp.single g 1 + Finsupp.single h 1)) 1 -
              MvPolynomial.monomial (m + Finsupp.single (g * h) 1) 1 -
              MvPolynomial.monomial (m + Finsupp.single (g * h⁻¹) 1) 1 := by
          simp only [mul_sub, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        rw [e2, map_sub, map_sub, hlam, hlam, hlam]
        simp only [map_add, Finsupp.toMultiset_single, one_smul]
        have a1 : Finsupp.toMultiset m + ({g} + {h}) = g ::ₘ h ::ₘ Finsupp.toMultiset m := by
          rw [add_comm, add_assoc, Multiset.singleton_add, Multiset.singleton_add]
        have a2 : ∀ u : FundamentalGroup M x,
            Finsupp.toMultiset m + {u} = u ::ₘ Finsupp.toMultiset m := fun u => by
          rw [add_comm, Multiset.singleton_add]
        rw [a1, a2, a2, hΛ2, add_sub_cancel_left, sub_self]
    exact DFunLike.congr_fun h0 a
  have hI : ∀ p ∈ Ideal.span (GroupSkeinAlgebra.polyRelations ℂ (FundamentalGroup M x)),
      lam p = 0 := by
    intro p hp
    have key : ∀ a : MvPolynomial (FundamentalGroup M x) ℂ, lam (a * p) = 0 := by
      induction hp using Submodule.span_induction with
      | mem r hr => exact hgen r hr
      | zero => intro a; rw [mul_zero, map_zero]
      | add y z _ _ hy hz => intro a; rw [mul_add, map_add, hy a, hz a, add_zero]
      | smul c y _ hy => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hy (a * c)
    simpa using key 1
  -- so it passes to the skein algebra of the group
  have hker : LinearMap.ker q.toLinearMap ≤ LinearMap.ker lam := by
    intro p hp
    have hp0 : q p = 0 := hp
    have h1 : ((GroupSkeinAlgebra.equivPolyQuotient ℂ (FundamentalGroup M x)).toAlgHom.comp q) =
        Ideal.Quotient.mkₐ ℂ _ :=
      MvPolynomial.algHom_ext fun g => by simp [q]
    have h2 := DFunLike.congr_fun h1 p
    rw [AlgHom.comp_apply, hp0, map_zero] at h2
    exact hI p (Ideal.Quotient.eq_zero_iff_mem.1 h2.symm)
  let Λbar : GroupSkeinAlgebra ℂ (FundamentalGroup M x) →ₗ[ℂ] SkeinModule o ℂ (-1) :=
    ((LinearMap.ker q.toLinearMap).liftQ lam hker).comp
      (q.toLinearMap.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hΛbar : ∀ p, Λbar (q p) = lam p := by
    intro p
    have h1 : (q.toLinearMap.quotKerEquivOfSurjective hq).symm (q p) =
        Submodule.Quotient.mk p := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show (LinearMap.ker q.toLinearMap).liftQ lam hker
      ((q.toLinearMap.quotKerEquivOfSurjective hq).symm (q p)) = _
    rw [h1]
    rfl
  have hleft : Λbar.comp Ψ = LinearMap.id := by
    refine SkeinModule.hom_ext o ℂ (-1) fun L => ?_
    obtain ⟨k, c, hc⟩ := FramedLink.exists_hasCores L
    choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
    have hm : Finsupp.toMultiset (Multiset.toFinsupp (Finset.univ.val.map γ)) =
        Finset.univ.val.map γ := Multiset.toFinsupp_toMultiset _
    have h1 : ∏ i, -GroupSkeinAlgebra.of ℂ (γ i) = q ((-1 : ℂ) ^ k •
        MvPolynomial.monomial (Multiset.toFinsupp (Finset.univ.val.map γ)) 1) := by
      rw [map_smul, hqm, hm, Multiset.map_map, Finset.prod_neg, Algebra.smul_def]
      simp [Finset.prod_eq_multiset_prod]
    rw [LinearMap.comp_apply, LinearMap.id_apply, hΨ k L c hc γ hγ, h1, hΛbar, map_smul, hlam,
      hm, hΛ _ L (hc.hasCoreClasses hγ), smul_smul, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin, ← mul_pow]
    simp
  have hright : Ψ.comp Λbar = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨p, rfl⟩ := hq y
    have h1 : (Ψ.comp Λbar).comp q.toLinearMap = q.toLinearMap :=
      (MvPolynomial.basisMonomials (FundamentalGroup M x) ℂ).ext fun m => by
        rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, hΛbar, hlam, hΨΛ, hqm]
    exact DFunLike.congr_fun h1 p
  exact ⟨LinearEquiv.ofLinearMap Ψ Λbar hright hleft, hΨ⟩

end Skein
