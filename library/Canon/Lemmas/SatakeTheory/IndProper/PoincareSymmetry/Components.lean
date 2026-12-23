import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Support
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents

/-!
# Traces and components

A trace exists on a smooth variety which is the disjoint union of finitely many opens with
traces: it is the sum of the traces of the restrictions. The irreducible components of a smooth
variety are such opens.

## Main results

* `SatakeTheory.TraceOperations.hasTrace_of_disjoint_cover`
* `SatakeTheory.TraceOperations.hasTrace_of_forall_component`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory.TraceOperations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H) {X : SmoothVariety k}

/-- The direct image of a point of an open is the direct image from the open. -/
theorem isIso_openAdj_unit_app_push_point (U : X.obj.left.Opens) (x : point ⟶ X)
    (hx : pointImage x ∈ U) (K : H point) :
    IsIso ((O.openAdj (openInclusion X U)).unit.app ((O.push x).obj K)) := by
  obtain ⟨x', hx'⟩ := exists_lift_openInclusion x hx
  have := (O.pushFullyFaithfulOpen (openInclusion X U)).full
  have := (O.pushFullyFaithfulOpen (openInclusion X U)).faithful
  exact (O.openAdj (openInclusion X U)).isIso_unit_app_iff_mem_essImage.2
    ⟨_, ⟨(O.nonempty_pushComp_eq x' (openInclusion X U) hx').some.app K⟩⟩

/-- The restriction of the direct image of a point to an open containing it. -/
theorem nonempty_pull_push_point (U : X.obj.left.Opens) (x' : point ⟶ restrictOpen X U)
    (x : point ⟶ X) (hx : x' ≫ openInclusion X U = x) (K : H point) :
    Nonempty ((O.push x').obj K ≅ (O.pull (openInclusion X U)).obj ((O.push x).obj K)) := by
  subst hx
  have h : IsPullback (toSchemeHom (𝟙 point)) (toSchemeHom x')
      (toSchemeHom (x' ≫ openInclusion X U)) (toSchemeHom (openInclusion X U)) :=
    haveI : IsIso (toSchemeHom (𝟙 point) : (point (k := k)).obj.left ⟶ _) :=
      inferInstanceAs (IsIso (𝟙 (point (k := k)).obj.left))
    haveI : Mono (toSchemeHom (openInclusion X U)) := inferInstanceAs (Mono U.ι)
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact ⟨((O.push x').mapIso ((O.pull_id point).some.app K).symm) ≪≫
    ((O.nonempty_baseChange_closed (𝟙 point) x' (x' ≫ openInclusion X U) (openInclusion X U)
      h).some.app K).symm⟩

/-- **Traces glue along a finite disjoint cover.** -/
theorem hasTrace_of_disjoint_cover (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint X))] {ι : Type*} [Fintype ι]
    (U : ι → X.obj.left.Opens) (hcover : ∀ p, ∃ i, p ∈ U i)
    (hdisjoint : ∀ i i' p, p ∈ U i → p ∈ U i' → i = i')
    (h : ∀ i, O.HasTrace (restrictOpen X (U i))) : O.HasTrace X := by
  choose T hT using h
  let j (i : ι) := openInclusion X (U i)
  let a (i : ι) := (O.nonempty_pull_constant (j i)).some
  let e (i : ι) :=
    (O.nonempty_pushComp_smooth (j i) (toPoint X) (h := toPoint (restrictOpen X (U i)))
      (eq_toPoint _) 0 d).some
  let S (i : ι) : (O.push (toPoint X)).obj (O.constant X) ⟶ O.unitObject :=
    (O.push (toPoint X)).map ((O.openAdj (j i)).unit.app (O.constant X)) ≫
      (e i).hom.app _ ≫ (O.push (toPoint (restrictOpen X (U i)))).map (a i).hom ≫ T i
  refine ⟨∑ i, S i, fun x c hc => ?_⟩
  obtain ⟨l, hl⟩ := hcover (pointImage x)
  have hS (i : ι) : (O.push (toPoint X)).map c ≫ S i =
      (O.push (toPoint X)).map ((O.openAdj (j i)).unit.app ((O.push x).obj O.unitObject)) ≫
        (e i).hom.app _ ≫ (O.push (toPoint (restrictOpen X (U i)))).map
          ((O.pull (j i)).map c ≫ (a i).hom) ≫ T i := by
    have h₁ := congrArg (O.push (toPoint X)).map ((O.openAdj (j i)).unit.naturality c)
    have h₂ := (e i).hom.naturality ((O.pull (j i)).map c)
    simp only [Functor.id_map, Functor.comp_map, Functor.map_comp] at h₁ h₂
    simp only [S, Functor.map_comp, Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂]
  rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun i _ hi => ?_]
  · rw [hS]
    obtain ⟨x', hx'⟩ := exists_lift_openInclusion x hl
    obtain ⟨β⟩ := O.nonempty_pull_push_point (U l) x' x hx' O.unitObject
    have hne := hT l x' (β.hom ≫ (O.pull (j l)).map c ≫ (a l).hom) fun h0 =>
      O.pull_map_ne_zero (j l) x' hx' hc (by simpa using h0)
    have := O.isIso_openAdj_unit_app_push_point (U l) x hl O.unitObject
    intro h0
    refine hne ?_
    rw [Functor.map_comp, Category.assoc, zero_of_epi_comp _ (zero_of_epi_comp _ h0), comp_zero]
  · have hz : (O.pull (j i)).map c = 0 :=
      (O.vanishesOn_push_point x (fun hx => hi (hdisjoint i l _ hx hl))
        O.unitObject).eq_of_src _ _
    rw [hS, hz]
    simp

/-- **Traces on the components suffice.** -/
theorem hasTrace_of_forall_component (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint X))]
    (h : ∀ U : X.obj.left.Opens, IsClosed (U : Set X.obj.left) →
      IsIntegral (restrictOpen X U).obj.left → O.HasTrace (restrictOpen X U)) :
    O.HasTrace X := by
  have := X.property.1
  have := X.property.2.2
  have := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : IsNoetherian X.obj.left := { }
  have := (NoetherianSpace.finite_irreducibleComponents (α := X.obj.left)).fintype
  have hopen (Z : irreducibleComponents X.obj.left) : IsOpen (Z : Set X.obj.left) :=
    Scheme.isOpen_of_mem_irreducibleComponents_of_smooth X.obj.hom Z.2
  refine O.hasTrace_of_disjoint_cover d
    (fun Z : irreducibleComponents X.obj.left => (⟨Z, hopen Z⟩ : X.obj.left.Opens))
    (fun p => ⟨⟨_, irreducibleComponent_mem_irreducibleComponents p⟩, mem_irreducibleComponent⟩)
    (fun Z W p hZ hW => ?_) fun Z => h _ (isClosed_of_mem_irreducibleComponents _ Z.2) ?_
  · have hle (A B : irreducibleComponents X.obj.left) (hA : p ∈ A.1) (hB : p ∈ B.1) :
        A.1 ⊆ B.1 :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen A.2.1.isPreirreducible (hopen B)
        ⟨p, hA, hB⟩).trans ((closure_mono Set.inter_subset_right).trans
          (isClosed_of_mem_irreducibleComponents _ B.2).closure_subset)
    exact Subtype.ext ((hle Z W hZ hW).antisymm (hle W Z hW hZ))
  · let V : X.obj.left.Opens := ⟨Z, hopen Z⟩
    have : IrreducibleSpace V := isIrreducible_iff_irreducibleSpace.1 Z.2.1
    have : IsReduced X.obj.left := isReduced_of_smooth X.obj.hom
    exact isIntegral_of_irreducibleSpace_of_isReduced V.toScheme

end SatakeTheory.TraceOperations
