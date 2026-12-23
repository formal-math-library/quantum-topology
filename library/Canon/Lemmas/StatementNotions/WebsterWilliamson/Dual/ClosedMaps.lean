import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SupportedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantDual

/-!
# Maps from the restriction of a sheaf to a closed substack

Let `i` be the inclusion of the complement of an open substack `U`. The sheaf of the maps from the
restriction `i_* i^* M` of a sheaf `M` to a complex is that of the maps from `M` to the complex with
support in the complement.

## Main results

* `WebsterWilliamson.isZero_cokernel_iff_isExtended`: the sheaves without restriction to the
  complement.
* `WebsterWilliamson.nonempty_sheafMaps_cokernel_iso`: the maps from the restriction of a sheaf.
* `WebsterWilliamson.isZero_restriction_sheafMaps_cokernel`: a vanishing result for the constant
  sheaf with values in the coefficients.
-/

open CategoryTheory DerivedCategory Limits MonoidalCategory Opposite TensorProduct
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V : OpenPart S}

/-- A sheaf has no restriction to the complement of an open substack if and only if its sections
vanish near the points of the complement. -/
theorem isZero_cokernel_iff_isExtended {N : WeilSheaf S F R} :
    IsZero ((cokernel (extensionByZeroAdjunction F R U).counit).obj N) ↔ IsExtended U N.obj := by
  have hπ := isOpenQuotient_cokernel_π U N
  have := hπ.epi
  have key {p : Chart S F} (s : N.obj.obj (op p)) :
      supportSieve (openSubstack_of_hom F U) s = partSieve U N.obj s :=
    Sieve.ext fun _ _ ↦ or_comm
  refine ⟨fun h p s ↦ key s ▸ (hπ.app_eq_zero_iff s).1 ?_, fun h ↦ IsZero.of_epi_eq_zero _
    (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext
      fun s ↦ (hπ.app_eq_zero_iff s).2 ((key s).symm ▸ h p.unop s)))))⟩
  rw [h.eq_of_tgt ((cokernel.π (extensionByZeroAdjunction F R U).counit).app N) 0]
  rfl

/-- The restriction of a sheaf to a chart, extended by zero, vanishes on an open substack if the
sheaf does. -/
theorem isZero_restriction_extendedRestriction {N : WeilSheaf S F R}
    (hN : IsZero ((restriction F R U).obj N)) (X : Chart S F) :
    IsZero ((restriction F R U).obj (((extendedRestriction (etaleTopology S F) R).obj X).obj N)) :=
  (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ by
    have h (s : (((extendedRestriction (etaleTopology S F) R).obj X).obj N).obj.obj (op p)) :
        s = 0 :=
      sheafify_eq_zero (P := (yoneda.obj X ⋙ ModuleCat.free R) ⊗ N.obj)
        ((etaleTopology S F).top_mem p) (fun q f _ t ↦
          have := (isZero_restriction_iff_subsingleton N).1 hN q (openSubstack_of_hom F U f hp)
          (TensorProduct.uniqueRight (M := (q ⟶ X) →₀ R)).uniq t) s
    exact ⟨fun s t ↦ (h s).trans (h t).symm⟩

variable (U) (M : WeilSheaf S F R)

/-- The part of a sheaf that comes from an open substack has no restriction to the complement. -/
theorem isExtended_extensionByZero :
    IsExtended U ((extensionByZero F R U).obj ((restriction F R U).obj M)).obj :=
  have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
  isZero_cokernel_iff_isExtended.1 (isZero_cokernel_extension (extensionByZeroAdjunction F R U)
    (restrictionAdjunction F R U) (extensionByZeroAdjunction F R U) (kernel_cokernel_counit _ M))

/-- The restrictions of a sheaf to charts and to the complement of an open substack. -/
def closedChartIso : (extendedRestriction (etaleTopology S F) R).flip.obj M ⋙
      cokernel (extensionByZeroAdjunction F R U).counit ≅
    (extendedRestriction (etaleTopology S F) R).flip.obj
      ((cokernel (extensionByZeroAdjunction F R U).counit).obj M) :=
  isoOfIsIsoMap ((extendedRestriction (etaleTopology S F) R).flip.map
      ((cokernel.π (extensionByZeroAdjunction F R U).counit).app M))
    (cokernel.π (extensionByZeroAdjunction F R U).counit)
    (fun X ↦ by
      let η := (extensionByZeroAdjunction F R U).counit
      obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F R U)
        (restrictionAdjunction F R U)
      have hS : (ShortComplex.mk _ _ (cokernel_condition_app η M)).ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ (isColimitCokernelApp η M)
          mono_f := inferInstance
          epi_g := (isOpenQuotient_cokernel_π U M).epi }
      exact (hS.map_of_exact ((extendedRestriction (etaleTopology S F) R).obj X ⋙
        cokernel η)).isIso_g_iff.2 (isZero_cokernel_iff_isExtended.2
          ((isExtended_extensionByZero U M).tensor _).sheafification))
    fun X ↦
      have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
      isIso_cokernel_π_app (extensionByZeroAdjunction F R U)
        (isZero_restriction_extendedRestriction (kernel_cokernel_counit _ M) X)

/-- The sheaf of the maps from the restriction of a sheaf `M` to the complement of an open substack
to a complex is that of the maps from `M` to the complex with support in the complement. -/
theorem nonempty_sheafMaps_cokernel_iso (L : Plus (WeilSheaf S F R)) :
    Nonempty (((sheafMaps (etaleTopology S F) R).obj L).obj (op ((Plus.singleFunctor _ 0).obj
        ((cokernel (extensionByZeroAdjunction F R U).counit).obj M))) ≅
      ((sheafMaps (etaleTopology S F) R).obj ((Charts.closedPart F R U true).obj L)).obj
        (op ((Plus.singleFunctor _ 0).obj M))) := by
  let adj := extensionByZeroAdjunction F R U
  let adj' := restrictionAdjunction F R U
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  have := linear_kernel R adj'.unit
  exact nonempty_sheafMaps_foldl_iso (etaleTopology S F)
    (K := fun l ↦ l.foldr (fun _ ↦ (cokernel adj.counit).obj) M)
      (fun _ : Unit ↦ closedAdjunction adj adj') (fun _ _ ↦ closedChartIso U _) [()] L

variable {U}

/-- Let two complexes have isomorphic extensions by zero from an open substack. If the cohomology of
the second one vanishes in some degree, then so does that of the first one on the open substack. -/
theorem isZero_restriction_homology {K K' : Plus (WeilSheaf S F R)}
    (e : (extension F R V false).obj K ≅ (extension F R V false).obj K') {n : ℤ}
    (h : IsZero ((Plus.homologyFunctor _ n).obj K')) :
    IsZero ((restriction F R V).obj ((Plus.homologyFunctor _ n).obj K)) := by
  let adj := extensionByZeroAdjunction F R V
  let adj' := restrictionAdjunction F R V
  have : IsIso adj.unit :=
    (Adjunction.Triple.mk adj adj').isIso_unit_iff_isIso_counit.2 inferInstance
  obtain ⟨i⟩ := nonempty_homology_extension_iso adj adj' K n
  obtain ⟨i'⟩ := nonempty_homology_extension_iso adj adj' K' n
  have h' := ((restriction F R V ⋙ extensionByZero F R V).map_isZero h).of_iso
    (i.symm ≪≫ (Plus.homologyFunctor _ n).mapIso e ≪≫ i')
  exact ((restriction F R V).map_isZero h').of_iso ((asIso adj.unit).app _)

/-- Let the sections of a complex `K` with support in the complement of `U` be a sheaf in degree `r`
on `V`. Then in the other degrees, there are no maps to `K` on `V` from the restriction of the
constant sheaf with values in the coefficients to this complement. -/
theorem isZero_restriction_sheafMaps_cokernel {K : Plus (WeilSheaf S F R)} {X : WeilSheaf S F R}
    {r : ℤ} (e : (extension F R V false).obj ((Charts.closedPart F R U true).obj K) ≅
      (extension F R V false).obj (((Plus.singleFunctor _ 0).obj X)⟦-r⟧)) {n : ℤ} (hn : n ≠ r) :
    IsZero ((restriction F R V).obj (((sheafMaps (etaleTopology S F) R).obj (K⟦n⟧)).obj
      (op ((Plus.singleFunctor _ 0).obj ((cokernel (extensionByZeroAdjunction F R U).counit).obj
        (locallyConstantSheaf F (constantValues R) (scalarAut _ (1 : Rˣ)) ∅)))))) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨e₁⟩ := nonempty_sheafMaps_cokernel_iso U
    (locallyConstantSheaf F (constantValues R) (scalarAut _ (1 : Rˣ)) ∅) (K⟦n⟧)
  obtain ⟨e₂⟩ := nonempty_sheafMaps_constantValues_iso (S := S) (F := F) (1 : Rˣ)
  let e₃ : (Plus.homologyFunctor _ 0).obj ((Charts.closedPart F R U true).obj (K⟦n⟧)) ≅
      (Plus.homologyFunctor _ (n + 0)).obj ((Charts.closedPart F R U true).obj K) :=
    (Plus.homologyFunctor _ 0).mapIso (((Charts.closedPart F R U true).commShiftIso n).app K) ≪≫
      (homologyShiftIso _ n 0).app _
  have h := (isZero_restriction_iff_subsingleton _).1 ((isZero_restriction_homology e
    (isZero_homology ⟨Iso.refl _⟩ (by simpa using hn))).of_iso ((restriction F R V).mapIso e₃))
  have h' : IsZero ((restriction F R V).obj ((unitTwist S F (1 : Rˣ)⁻¹).obj
      ((Plus.homologyFunctor _ 0).obj ((Charts.closedPart F R U true).obj (K⟦n⟧))))) :=
    (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ h p hp
  exact h'.of_iso ((restriction F R V).mapIso (e₁ ≪≫ e₂.app _))

end WebsterWilliamson
