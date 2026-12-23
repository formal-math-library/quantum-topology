import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.CompositeUniversal
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamilyConverse
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartRefinement
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartSum
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductBounds

/-!
# Composites with a universal family graded by codimension

Let `g : X ⟶ Y` and `f : Y ⟶ Z` be smooth, let `g_* N` be bounded and in degrees at least `-δ'`
and let `z : g^* V ⟶ N` be a universal family graded by codimension. If `f_*` takes every
cohomology module of `g_* N` to degrees at least `-δ`, then `y ↦ z ∘ g^* y` is a bijection from
the families `f^* W ⟶ V` graded by codimension with shift `δ` to the families `(g ≫ f)^* W ⟶ N`
graded by codimension with shift `δ' + δ`: the parts of the composite refine those of `g` and lie
over those of `f`.

## Main results

* `LanglandsSatake.bijOn_gradedComp_codimensionClasses`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory TopologicalSpace
  Opposite ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

universe v₁ v' v'' u₁ u' u'' w₁ w' w'' e' e''

section General

variable {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{e''} C] {κ : Type}

/-- The class of degree `n` of the family lives on the parts of degree `n`. -/
private def HasPartDegrees {N P : C} {Np : κ → C} (p : ∀ k, N ⟶ Np k) (j : κ → ℤ)
    (x : ∀ n, Abelian.Ext P N n) : Prop :=
  ∀ (n : ℕ) k, j k ≠ n → (x n).comp (Abelian.Ext.mk₀ (p k)) (add_zero n) = 0

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{e'} B] [HasDerivedCategory.{w'} B]
  [HasDerivedCategory.{w''} C] (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {R : DerivedCategory C ⥤ DerivedCategory B}
  (adj : F.mapDerivedCategory ⊣ R) (F₁ : A ⥤ B) [F₁.Additive] [PreservesFiniteLimits F₁]
  [PreservesFiniteColimits F₁] {R₁ : DerivedCategory B ⥤ DerivedCategory A}
  (adj₁ : F₁.mapDerivedCategory ⊣ R₁) {ι : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The functor takes the object to degrees between `0` and `b`. -/
private def HasRange (R : DerivedCategory C ⥤ DerivedCategory B) (T : DerivedCategory C) (b : ℤ) :
    Prop :=
  (R.obj T).IsGE 0 ∧ (R.obj T).IsLE b

/-- The cohomology of the image of the part `i` goes to degrees at least `d i`. -/
private def HasPartBound (R₁ : DerivedCategory B ⥤ DerivedCategory A)
    (R : DerivedCategory C ⥤ DerivedCategory B) (X : ι → DerivedCategory C) (d : ι → ℤ) : Prop :=
  ∀ i q, (R₁.obj ((singleFunctor B 0).obj ((homologyFunctor B q).obj (R.obj (X i))))).IsGE (d i)

include adj₁ adj in
/-- **Following a family universal among those with given degrees is a bijection**, for families
that are described by the degrees of their parts. -/
private theorem bijOn_gradedComp_of_parts {V : B} {Vp : ι → B} {pV : ∀ i, V ⟶ Vp i}
    {sV : ∀ i, Vp i ⟶ V} (hV : IsPartSum V Vp pV sV) {N : C} {Np : κ → C} {pN : ∀ k, N ⟶ Np k}
    {sN : ∀ k, Np k ⟶ N} (hN : IsPartSum N Np pN sN) {j : κ → ℤ} {d : ι → ℤ} {over : κ → ι}
    {z : ∀ n, Abelian.Ext (F.obj V) N n}
    {S : ∀ U : B, AddSubgroup (∀ n, Abelian.Ext (F.obj U) N n)}
    (hS : ∀ U x, x ∈ S U ↔ HasPartDegrees pN j x) (hz : z ∈ S V)
    (huniv : ∀ U, Set.BijOn (fun a : U ⟶ V => gradedPre (F.map a) z) Set.univ (S U))
    {T : DerivedCategory C} {b : ℤ} (hR : HasRange R T b)
    (hT : T = ⨁ fun k => ((singleFunctor C 0).obj (Np k))⟦j k⟧)
    (hX : HasPartBound R₁ R (partTarget j over Np) d)
    (hoff : ∀ i k, over k ≠ i → ∀ n, ((Abelian.Ext.mk₀ (F.map (sV i))).comp (z n)
      (zero_add n)).comp (Abelian.Ext.mk₀ (pN k)) (add_zero n) = 0)
    {W : A} {S₁ : AddSubgroup (∀ n, Abelian.Ext (F₁.obj W) V n)}
    (h₁ : ∀ y, y ∈ S₁ ↔ HasPartDegrees pV d y) {P : C} (γ : P ⟶ F.obj (F₁.obj W)) [IsIso γ]
    {S₂ : AddSubgroup (∀ n, Abelian.Ext P N n)}
    (h₂ : ∀ x, x ∈ S₂ ↔ HasPartDegrees pN (fun k => j k + d (over k)) x) :
    Set.BijOn (fun y => gradedPre γ (gradedComp (LanglandsSatake.gradedMap F y) z)) (S₁ : Set _) (S₂
        : Set _) := by
  subst hT
  obtain ⟨hge, hle⟩ := hR
  obtain ⟨bV, ⟨hbV⟩, rfl, hp, hs⟩ := hV
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hs
  obtain ⟨bN, ⟨hbN⟩, rfl, hp, hs⟩ := hN
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hs
  let : R.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  let : R₁.CommShift ℤ := adj₁.rightAdjointCommShift ℤ
  have : adj₁.CommShift ℤ := adj₁.commShift_of_leftAdjoint ℤ
  have : R₁.IsTriangulated := adj₁.isTriangulated_rightAdjoint
  have hu : ∀ U, Set.BijOn (fun a : U ⟶ bV.pt => gradedPre (F.map a) z) Set.univ
      (partsClasses bN j (F.obj U) : Set (∀ n, Abelian.Ext (F.obj U) bN.pt n)) :=
    fun U => ⟨fun a ha => (hS U _).1 ((huniv U).mapsTo ha), (huniv U).injOn,
      fun x hx => (huniv U).surjOn ((hS U x).2 hx)⟩
  have hb := (bijOn_gradedPre_iso (bN := bN) (fun k => j k + d (over k)) γ).comp
    (bijOn_gradedComp_partsClasses F₁ adj₁ F adj hbV d hbN j over z ((hS _ z).1 hz) hoff
      (fun i => isGE_obj_partTarget _ j over i _ 0) b
      (fun i => isLE_obj_partTarget _ j over i _ b) (fun i q _ => hX i q)
      (isIso_homology_partTarget F adj hbV j over z hoff
        (isIso_homology_of_bijOn (b := b) F adj j hbN z ((hS _ z).1 hz) hu)) W)
  exact ⟨fun y hy => (h₂ _).2 (hb.mapsTo ((h₁ y).1 hy)),
    fun y hy y' hy' e => hb.injOn ((h₁ y).1 hy) ((h₁ y').1 hy') e,
    fun x hx => by
      obtain ⟨y, hy, e⟩ := hb.surjOn ((h₂ x).1 hx)
      exact ⟨y, (h₁ y).2 hy, e⟩⟩

end General

section Parts

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- The families with given degrees on the parts, in terms of the restrictions to these. -/
private theorem mem_partsClasses_partBicone [HasExt.{e'} (SheafOfModules.{u} R)] {κ : Type}
    [DecidableEq κ] {W : κ → Opens T} {hW : ∀ k, IsClosed (W k : Set T)}
    {hd : Pairwise fun i j => W i ⊓ W j = ⊥} {M P : SheafOfModules.{u} R} {d : κ → ℤ}
    {x : ∀ n, Abelian.Ext P M n} : x ∈ partsClasses (partBicone hW hd M) d P ↔
      HasPartDegrees (fun k => (extendFromOpenUnit (W k) R).app M) d x :=
  Iff.rfl

/-- The inclusion of a part is fixed by the projection onto it. -/
private theorem extendFromClopenSection_projection {W : Opens T} (hW : IsClosed (W : Set T))
    (M : SheafOfModules.{u} R) : extendFromClopenSection R hW M ≫ (clopenProjection R hW).app M =
      extendFromClopenSection R hW M := by
  change extendFromClopenSection R hW M ≫ (extendFromOpenUnit W R).app M ≫
    extendFromClopenSection R hW M = _
  rw [← Category.assoc, extendFromClopenSection_unit, Category.id_comp]

/-- The projection onto a part kills the parts disjoint from it. -/
private theorem clopenProjection_unit_eq_zero {W W' : Opens T} (hW : IsClosed (W : Set T))
    (hW' : IsClosed (W' : Set T)) (h : W' ⊓ W = ⊥) (M : SheafOfModules.{u} R) :
    (clopenProjection R hW).app M ≫ (extendFromOpenUnit W' R).app M = 0 := by
  rw [← clopenProjection_unit hW' M, ← Category.assoc, ← NatTrans.comp_app, clopenProjection_comp,
    clopenProjection_congr (inf_comm _ _ |>.trans h) _
      (by rw [Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
  exact zero_comp

variable {S : TopCat.{u}} {R' : Sheaf (Opens.grothendieckTopology S) RingCat.{u}}

/-- A family over a functor that carries the projection onto a part to one has no component off
that part. -/
private theorem comp_part_eq_zero_of_map [HasExt.{e'} (SheafOfModules.{u} R')]
    {F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R'} {V : SheafOfModules.{u} R}
    {N : SheafOfModules.{u} R'} (z : ∀ n, Abelian.Ext (F.obj V) N n) {W : Opens T}
    (hW : IsClosed (W : Set T)) {W' : Opens S} (hW' : IsClosed (W' : Set S))
    (hF : F.map ((clopenProjection R hW).app V) = (clopenProjection R' hW').app (F.obj V))
    {W'' : Opens S} (hW'' : IsClosed (W'' : Set S)) (h : W'' ⊓ W' = ⊥) (n : ℕ) :
    ((Abelian.Ext.mk₀ (F.map (extendFromClopenSection R hW V))).comp (z n) (zero_add n)).comp
      (Abelian.Ext.mk₀ ((extendFromOpenUnit W'' R').app N)) (add_zero n) = 0 :=
  comp_part_eq_zero_of_commutes _ _
    ((F.map_comp _ _).symm.trans (congrArg F.map (extendFromClopenSection_projection hW V))) _ _
    (clopenProjection_unit_eq_zero hW' hW'' h N) (z n)
    ((congrArg (fun t => (Abelian.Ext.mk₀ t).comp (z n) (zero_add n)) hF).trans
      (mk₀_clopenProjection_comp hW' (z n)))

end Parts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  (g : X ⟶ Y) [Smooth g.left] (f : Y ⟶ Z) [Smooth f.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {V : SheafOfModules.{u} (differentialOperatorSheaf Y)}

section Bounds

variable
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]
  [Fintype (CompPartIndex g f)] (δ δ' : ℤ)

omit [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [Smooth f.left] in
/-- The whole target of the parts goes to bounded degrees. -/
private theorem hasRange_compParts {b : ℤ}
    [((directImage g).obj ((singleFunctor _ 0).obj N)).IsGE (-δ')]
    [((directImage g).obj ((singleFunctor _ 0).obj N)).IsLE b] :
    HasRange (kInjectiveDerived (transferBimodule g).sheafHom) (⨁ fun p : CompPartIndex g f =>
      ((singleFunctor _ 0).obj ((extendFromOpen (compPart g f p.1)
        (differentialOperatorSheaf X)).obj N))⟦p.1.1 - δ'⟧) (b + δ') :=
  ⟨isGE_kInjectiveDerived_compParts g f N δ', isLE_kInjectiveDerived_compParts g f N δ' b⟩

/-- The cohomology of the parts over a part of `f` goes to bounded degrees. -/
private theorem hasPartBound_compParts
    [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]
    (hq : ∀ q, ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g).obj ((singleFunctor _ 0).obj N))))).IsGE (-δ)) :
    HasPartBound (kInjectiveDerived (transferBimodule f).sheafHom)
      (kInjectiveDerived (transferBimodule g).sheafHom)
      (partTarget (fun p : CompPartIndex g f => p.1.1 - δ') (compPartOver g f)
        fun p => (extendFromOpen (compPart g f p.1) (differentialOperatorSheaf X)).obj N)
      (fun i => i.1 - δ) := fun i q => by
  obtain ⟨e⟩ := nonempty_homology_compParts_iso g f N δ' q
  have := hq (q - δ')
  exact isGE_kInjectiveDerived_homology_partTarget g f N δ δ' i q
    (TStructure.t.isGE_of_iso ((directImage f).mapIso ((singleFunctor _ 0).mapIso e.symm)) _)

end Bounds

variable [CompactSpace X.left] [CompactSpace Y.left] [PreservesFiniteLimits (modulePullback g)]
  [PreservesFiniteColimits (modulePullback g)]

/-- **Following a universal family graded by codimension is a bijection of such families.** -/
theorem bijOn_gradedComp_codimensionClasses (δ δ' : ℕ)
    (z : ∀ n, Abelian.Ext ((modulePullback g).obj V) N n)
    (hz : z ∈ codimensionClasses g δ' V N)
    (huniv : ∀ U, Set.BijOn (fun a : U ⟶ V => gradedPre ((modulePullback g).map a) z) Set.univ
      (codimensionClasses g δ' U N : Set _))
    [((directImage g).obj ((singleFunctor _ 0).obj N)).IsGE (-(δ' : ℤ))] {b : ℤ}
    [((directImage g).obj ((singleFunctor _ 0).obj N)).IsLE b]
    (hq : ∀ q, ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g).obj ((singleFunctor _ 0).obj N))))).IsGE (-(δ : ℤ)))
    (W : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (γ : (modulePullback (g ≫ f)).obj W ⟶ (modulePullback g).obj ((modulePullback f).obj W))
    [IsIso γ] :
    Set.BijOn (fun y => gradedPre γ (gradedComp (LanglandsSatake.gradedMap (modulePullback g) y) z))
      (codimensionClasses f δ W V : Set _) (codimensionClasses (g ≫ f) (δ' + δ) W N : Set _) := by
  classical
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  have := (isStalkFlat_transferBimodule f).preservesFiniteLimits_sheafTensorOnSheaves
  have := (isStalkFlat_transferBimodule f).preservesFiniteColimits_sheafTensorOnSheaves
  let : Fintype (PartIndex g) := @Fintype.ofFinite _ (finite_partIndex g)
  let : Fintype (PartIndex f) := @Fintype.ofFinite _ (finite_partIndex f)
  let : Fintype (CompPartIndex g f) := @Fintype.ofFinite _ (finite_compPartIndex g f)
  have hcover : ∀ {A B : Over (Spec (CommRingCat.of k))} [Smooth A.hom] [Smooth B.hom] (h : A ⟶ B),
      ⨆ a : PartIndex h, relativeDimensionPart h a.1 = ⊤ := fun h => by
    refine top_le_iff.1 ((iSup_relativeDimensionPart h).ge.trans (iSup_le fun i => ?_))
    by_cases hi : relativeDimensionPart h i = ⊥
    · exact hi.le.trans bot_le
    · exact le_iSup (fun a : PartIndex h => relativeDimensionPart h a.1) ⟨i, hi⟩
  exact bijOn_gradedComp_of_parts (modulePullback g)
    (Adjunction.mapDerivedCategory (F := modulePullback g)
      (transferBimodule g).sheafTensorAdjunction) (modulePullback f)
    (Adjunction.mapDerivedCategory (F := modulePullback f)
      (transferBimodule f).sheafTensorAdjunction)
    (isPartSum_extendFromOpen (isClosed_relativeDimensionIndex f)
      (pairwise_disjoint_relativeDimensionIndex f) (hcover f) V)
    (isPartSum_extendFromOpen (fun p : CompPartIndex g f => isClosed_compPart g f p.1)
      (pairwise_disjoint_compPart g f) (iSup_compPart g f) N)
    (S := fun U => codimensionClasses g δ' U N)
    (fun U x => (mem_codimensionClasses_iff_partsClasses (f := g) (δ := δ') (M := U) (N := N)
      (x := x)).trans ((mem_partsClasses_partBicone_refine _ _ (hcover g)
        (fun p : CompPartIndex g f => isClosed_compPart g f p.1) (pairwise_disjoint_compPart g f)
        (iSup_compPart g f) (compPartUnder g f) (fun i => (part_eq_sup_compPart g f i).trans (by
          simp only [Finset.sup_eq_iSup, Finset.mem_filter, Finset.mem_univ, true_and]))
        (d' := fun p => p.1.1 - δ') fun _ => rfl).trans (mem_partsClasses_partBicone (M := N)
          (hW := fun p : CompPartIndex g f => isClosed_compPart g f p.1)
          (hd := pairwise_disjoint_compPart g f) (P := (modulePullback g).obj U)))) hz huniv
    (hasRange_compParts g f (δ' : ℤ) (b := b)) rfl (hasPartBound_compParts g f (δ : ℤ) (δ' : ℤ) hq)
    (fun i p hp => comp_part_eq_zero_of_map z _
      ((isClosed_relativeDimensionPart f i.1).preimage g.left.continuous)
      (sheafTensorOnSheaves_map_clopenProjection (transferBimodule g)
        (isClosed_relativeDimensionPart f i.1) _ V) (isClosed_compPart g f p.1)
      (compPart_inf_preimage_eq_bot g f hp))
    (fun y => (mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ) (M := W) (N := V)
      (x := y)).trans (mem_partsClasses_partBicone (M := V)
        (hW := isClosed_relativeDimensionIndex f)
        (hd := pairwise_disjoint_relativeDimensionIndex f) (P := (modulePullback f).obj W))) γ
    fun x => (mem_codimensionClasses_comp_iff g f).trans (mem_partsClasses_partBicone (M := N)
      (hW := fun p : CompPartIndex g f => isClosed_compPart g f p.1)
      (hd := pairwise_disjoint_compPart g f) (P := (modulePullback (g ≫ f)).obj W) (x := x))

end SatakePackage.LanglandsSatake

end
