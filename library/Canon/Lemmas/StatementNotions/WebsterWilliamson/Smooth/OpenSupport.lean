import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenRestriction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedComplement

/-!
# Sections with support in a closed part, on an open part

Let `T` be the restriction of sheaves to an open part `V` of a stack. It sends the sheaves that
vanish on another open part `U` to sheaves that vanish on `V ∩ U`, and a sheaf of the second kind
has no maps to the restriction of a direct image from `U`. So `T` commutes with the sections with
support in the complement of `U`, and with their derived functor.

## Main results

* `StatementNotions.WebsterWilliamson.nonempty_kernel_unit_comp_iso`: the same for two localisations
  of abelian categories.
* `WebsterWilliamson.nonempty_closedPart_openRestriction_iso`
-/

open CategoryTheory Functor Limits StatementNotions.WebsterWilliamson Opposite

noncomputable section

namespace StatementNotions.WebsterWilliamson

open _root_.WebsterWilliamson

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B'] {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'}
  [L.Additive] [R.Additive] [L'.Additive] [R'.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteLimits L']

/-- An exact functor that respects the closed complements of two localisations commutes with the
sections with support in them. -/
theorem nonempty_kernel_unit_comp_iso (adj : L ⊣ R) (adj' : L' ⊣ R') (T : A ⥤ A') [T.Additive]
    [PreservesFiniteLimits T] (h : ∀ K, L.kernel K → L'.kernel (T.obj K))
    (h' : ∀ Y, L'.kernel Y → ∀ M (f : Y ⟶ T.obj (R.obj M)), f = 0) :
    Nonempty (kernel adj.unit ⋙ T ≅ T ⋙ kernel adj'.unit) := by
  let i (X : A) : T.obj ((kernel adj.unit).obj X) ⟶ T.obj X := T.map ((kernel.ι adj.unit).app X)
  let j (X : A) : (kernel adj'.unit).obj (T.obj X) ⟶ T.obj X := (kernel.ι adj'.unit).app (T.obj X)
  have hi (X : A) : IsLimit (KernelFork.ofι (i X) (show i X ≫ T.map (adj.unit.app X) = 0 by
      rw [← T.map_comp, kernel_condition_app, T.map_zero])) :=
    KernelFork.mapIsLimit _ (isLimitKernelApp adj.unit X) T
  have hj (X : A) := isLimitKernelApp adj'.unit (T.obj X)
  have : ∀ X, Mono (i X) := fun X ↦ mono_of_isLimit_fork (hi X)
  have : ∀ X, Mono (j X) := fun X ↦ mono_of_isLimit_fork (hj X)
  have ha (X : A) : ∃ a, a ≫ j X = i X :=
    ⟨(hj X).lift (KernelFork.ofι (i X) ((comp_unit_eq_zero_iff adj').2
      (IsZero.eq_of_src (h _ (kernel_kernel_unit adj X)) _ _))), (hj X).fac _ .zero⟩
  have hb (X : A) : ∃ b, b ≫ i X = j X :=
    ⟨(hi X).lift (KernelFork.ofι (j X) (h' _ (kernel_kernel_unit adj' _) _ _)), (hi X).fac _ .zero⟩
  choose a ha using ha
  choose b hb using hb
  refine ⟨NatIso.ofComponents (fun X ↦ ⟨a X, b X, ?_, ?_⟩) fun {X Y} f ↦ ?_⟩
  · rw [← cancel_mono (i X), Category.assoc, hb, ha, Category.id_comp]
  · rw [← cancel_mono (j X), Category.assoc, ha, hb, Category.id_comp]
  · have h1 : T.map ((kernel adj.unit).map f) ≫ i Y = i X ≫ T.map f :=
      (T.map_comp _ _).symm.trans ((T.congr_map ((kernel.ι adj.unit).naturality f)).trans
        (T.map_comp _ _))
    have h2 : (kernel adj'.unit).map (T.map f) ≫ j Y = j X ≫ T.map f :=
      (kernel.ι adj'.unit).naturality (T.map f)
    refine (cancel_mono (j Y)).1 ?_
    rw [Category.assoc, ha, Functor.comp_map, h1, Category.assoc, Functor.comp_map, h2]
    exact (congrArg (· ≫ T.map f) (ha X).symm).trans (Category.assoc _ _ _)

/-- The sections with support in the closed complement of a localisation are left exact. -/
theorem preservesFiniteLimits_kernel_unit [PreservesFiniteColimits L] (adj : L ⊣ R) :
    PreservesFiniteLimits (kernel adj.unit) := by
  have := (supportAdjunction adj).rightAdjoint_preservesLimits
  exact inferInstanceAs (PreservesFiniteLimits
    (L.kernel.lift (kernel adj.unit) (kernel_kernel_unit adj) ⋙ L.kernel.ι))

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V U : OpenPart S}

/-- A section of a direct image is given by its restrictions to the open part. -/
theorem directImage_hom_ext {M : Sheaf (openTopology F U) (ModuleCat.{0} R)} {Z : ModuleCat.{0} R}
    {p : Chart S F} {a b : Z ⟶ ((directImage F R U).obj M).obj.obj (op p)}
    (h : ∀ (q : Chart S F) (g : q ⟶ p), openSubstack F U q →
      a ≫ ((directImage F R U).obj M).obj.map g.op = b ≫ ((directImage F R U).obj M).obj.map g.op) :
    a = b := by
  refine (isPointwiseRightKanExtensionRanCounit (openSubstack F U).ι.op M.obj (op p)).hom_ext
    fun g ↦ ?_
  have h1 := h g.right.unop.obj g.hom.unop g.right.unop.property
  have h2 := congrArg (· ≫ ((openSubstack F U).ι.op.ranCounit.app M.obj).app g.right) h1
  exact (Category.assoc _ _ _).symm.trans (h2.trans (Category.assoc _ _ _))

/-- A sheaf that vanishes on `U` has no sections over a chart in `U`. -/
theorem isZero_sections {Y : Charts.WeilSheaf S F R} (hY : IsZero ((restriction F R U).obj Y))
    {q : Chart S F} (hq : openSubstack F U q) : IsZero (Y.obj.obj (op q)) :=
  (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (⟨q, hq⟩ : (openSubstack F U).FullSubcategory))
    ).map_isZero hY

/-- A sheaf on the open substack `V` that vanishes on `U` has no maps to the restriction of a direct
image from `U`. -/
theorem eq_zero_of_isZero_restriction {Y : Charts.WeilSheaf (Weil.openSubstack V) F R}
    (hY : IsZero ((restriction F R (V.restrict U)).obj Y))
    {M : Sheaf (openTopology F U) (ModuleCat.{0} R)}
    (f : Y ⟶ (openRestriction F R V).obj ((directImage F R U).obj M)) : f = 0 := by
  let N := (directImage F R U).obj M
  let f' : Y.obj ⟶ (openCharts F V ⋙ (openSubstack F V).ι).op ⋙ N.obj := f.hom
  suffices h : f' = 0 from ObjectProperty.hom_ext _ h
  refine NatTrans.ext (funext fun p ↦ ?_)
  refine directImage_hom_ext fun q g hq ↦ ?_
  let q₀ : (openSubstack F V).FullSubcategory :=
    ⟨q, openSubstack_of_hom F V g ((openCharts F V).obj p.unop).property⟩
  let g₀ : q₀ ⟶ (openCharts F V).obj p.unop := ObjectProperty.homMk g
  obtain ⟨q', ⟨i⟩⟩ := EssSurj.mem_essImage (F := openCharts F V) q₀
  obtain ⟨g', hg⟩ := (openCharts F V).map_surjective (i.hom ≫ g₀)
  let j : ((openCharts F V).obj q').obj ≅ q := (openSubstack F V).ι.mapIso i
  have h1 : IsZero (Y.obj.obj (op q')) := isZero_sections hY (openSubstack_of_hom F U j.hom hq)
  have h2 : (openCharts F V ⋙ (openSubstack F V).ι).map g' = j.hom ≫ g :=
    (openSubstack F V).ι.congr_map hg
  have h3 := f'.naturality g'.op
  rw [h1.eq_of_tgt (Y.obj.map g'.op) 0, zero_comp, Functor.comp_map, Functor.op_map,
    Quiver.Hom.unop_op, h2, op_comp, N.obj.map_comp] at h3
  have h4 := (cancel_mono (N.obj.map j.hom.op)).1
    (((Category.assoc _ _ _).trans h3.symm).trans zero_comp.symm)
  exact h4.trans zero_comp.symm

/-- The restriction to `V` of a sheaf that vanishes on `U` vanishes on `U`. -/
theorem isZero_restriction_openRestriction {K : Charts.WeilSheaf S F R}
    (hK : IsZero ((restriction F R U).obj K)) :
    IsZero ((restriction F R (V.restrict U)).obj ((openRestriction F R V).obj K)) := by
  refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ?_)
  refine (Functor.isZero _ fun p ↦ ?_).eq_of_src _ _
  exact isZero_sections (q := ((openCharts F V).obj p.unop.obj).obj) hK p.unop.property

variable (F R V U)

/-- The sections with support in a closed part commute with the restriction to an open part. -/
theorem nonempty_closedPart_openRestriction_iso :
    Nonempty (closedPart F R U true ⋙ (openRestriction F R V).mapDerivedPlus ≅
      (openRestriction F R V).mapDerivedPlus ⋙ closedPart F R (V.restrict U) true) := by
  have h (S : QuotientStack k) (U : OpenPart S) : PreservesFiniteLimits (restriction F R U) :=
    have := (extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
    inferInstance
  have h' (S : QuotientStack k) (U : OpenPart S) : PreservesFiniteColimits (restriction F R U) :=
    have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
    inferInstance
  obtain ⟨e⟩ := nonempty_kernel_unit_comp_iso (restrictionAdjunction F R U)
    (restrictionAdjunction F R (V.restrict U)) (openRestriction F R V)
    (fun K ↦ isZero_restriction_openRestriction) fun Y hY M ↦ eq_zero_of_isZero_restriction hY
  have := preservesFiniteLimits_kernel_unit (restrictionAdjunction F R (V.restrict U))
  have := preservesFiniteLimits_extension (extensionByZeroAdjunction F R V)
    (restrictionAdjunction F R V)
  exact nonempty_rightDerived_mapDerivedPlus_iso e fun X _ ↦
    ((openSheaves F R V).asEquivalence.map_injective_iff _).2
      (Injective.injective_of_adjoint (extensionByZeroAdjunction F R V) X)

end WebsterWilliamson
