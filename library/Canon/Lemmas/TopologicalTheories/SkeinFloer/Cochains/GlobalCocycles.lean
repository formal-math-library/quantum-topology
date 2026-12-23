/-
Global cocycles of degree zero of cochain sheaves.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.CochainFunctor
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.Stalk
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Global cocycles of degree zero

A function on a space `q` over `U` which is constant along paths gives a global cocycle of degree
zero of the inverse image along the identity of the sheaves of cochains of `q`; it is not zero if
the function is not, and an eigenfunction gives an eigencocycle.  A cocycle killed by a map of
complexes of sheaves comes from a cocycle of the kernel.  The complexes of an empty space vanish,
and the cone of a map to a zero complex is the shifted source.

## Main results

* `FarTopology.SkeinFloer.cochainValue`: the values of a cochain of degree zero.
* `FarTopology.SkeinFloer.globalComplex`: the complex of global sections.
* `FarTopology.SkeinFloer.isZero_cochainSheaf_pullback_of_isEmpty`,
  `FarTopology.SkeinFloer.nonempty_mappingCone_iso_of_isZero`.
* `FarTopology.SkeinFloer.exists_global_eigencycle`, `FarTopology.SkeinFloer.exists_kernel_cycle`.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [Field k] {U : TopCat.{0}} {q : Over U}

open SingularSimplex (vertexAt exists_vertexAt)

/-- An empty space has no singular chains. -/
theorem isZero_chains_of_isEmpty (E : TopCat.{0}) [IsEmpty E] (m : ℕ) :
    IsZero ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj
      (ModuleCat.of k k)).obj E).X m) := by
  have : IsEmpty ((TopCat.toSSet.obj E).obj (op (SimplexCategory.mk m))) :=
    ⟨fun σ => IsEmpty.false ((TopCat.toSSetObjEquiv E _ σ) (stdSimplex.vertex 0))⟩
  refine (IsZero.iff_id_eq_zero _).2 ?_
  exact Sigma.hom_ext _ _ fun σ => isEmptyElim σ

/-- An empty space has no cochains. -/
theorem isZero_cochainFunctor_of_isEmpty (E : TopCat.{0}) [IsEmpty E] :
    IsZero ((cochainFunctor k).obj (op E)) := by
  refine Functor.map_isZero (ComplexShape.embeddingUpNat.extendFunctor _) ?_
  apply (IsZero.iff_id_eq_zero _).2
  ext m : 1
  refine (IsZero.iff_id_eq_zero _).1 ?_
  exact Functor.map_isZero ((linearYoneda k (ModuleCat.{0} k)).obj (ModuleCat.of k k))
    (IsZero.op (isZero_chains_of_isEmpty k E m))

/-- An empty space over the base has no sheaves of cochains. -/
theorem isZero_cochainSheaf_pullback_of_isEmpty {P : TopCat.{0}} (i : P ⟶ U) (q : Over U)
    [IsEmpty q.left] :
    IsZero ((cochainSheaf k U ⋙
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).mapHomologicalComplex _).obj (op q)) := by
  have h : IsZero ((cochainPresheaf k U).obj (op q)) := by
    apply (IsZero.iff_id_eq_zero _).2
    ext n V : 3
    have : IsEmpty ↑(((preimageSpaces U).obj q).obj V) :=
      ⟨fun z => IsEmpty.false (α := q.left) z.1⟩
    exact congrArg ModuleCat.Hom.hom ((IsZero.iff_id_eq_zero _).1
      (Functor.map_isZero (HomologicalComplex.eval (ModuleCat.{0} k) (ComplexShape.up ℤ) n)
        (isZero_cochainFunctor_of_isEmpty k (((preimageSpaces U).obj q).obj V))))
  exact Functor.map_isZero
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).mapHomologicalComplex _)
    (Functor.map_isZero ((sheafify k U).mapHomologicalComplex _) h)

/-- The sheaves of cochains vanish in negative degrees. -/
theorem isZero_cochainSheaf_pullback_X {P : TopCat.{0}} (i : P ⟶ U) (q : Over U) {j : ℤ}
    (hj : j < 0) : IsZero (((cochainSheaf k U ⋙
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).mapHomologicalComplex _).obj (op q)).X j) :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).map_isZero ((sheafify k U).map_isZero
    (show IsZero (((cochainPresheaf k U).obj (op q)).X j) from
      Functor.isZero _ fun _ => isZero_cochainFunctor_X k _ hj))

/-- The cone of a map to zero is the shift of its source. -/
theorem nonempty_mappingCone_iso_of_isZero {C : Type*} [Category C] [Abelian C]
    {F G : CochainComplex C ℤ} (φ : F ⟶ G) (hG : IsZero G) :
    Nonempty (CochainComplex.mappingCone φ ≅ F⟦(1 : ℤ)⟧) := by
  have hGn : ∀ m, IsZero (G.X m) := fun m =>
    (HomologicalComplex.eval C _ m).map_isZero hG
  have : ∀ m, IsIso ((CochainComplex.mappingCone.triangle φ).mor₃.f m) := by
    intro m
    refine ⟨-(F.shiftFunctorObjXIso 1 m (m + 1) rfl).hom ≫
      (CochainComplex.mappingCone.inl φ).v (m + 1) m (by omega), ?_, ?_⟩
    · apply CochainComplex.mappingCone.ext_from φ (m + 1) m rfl
      · refine (Category.assoc _ _ _).symm.trans ?_
        erw [CochainComplex.mappingCone.inl_v_triangle_mor₃_f φ (m + 1) m (by omega)]
        refine (Preadditive.neg_comp _ _).trans ?_
        erw [Preadditive.comp_neg, neg_neg, Category.comp_id, Category.id_comp, Category.id_comp]
      · exact (hGn m).eq_of_src _ _
    · refine (Preadditive.neg_comp _ _).trans ?_
      erw [Category.assoc, CochainComplex.mappingCone.inl_v_triangle_mor₃_f φ (m + 1) m (by omega)]
      erw [Preadditive.comp_neg, neg_neg, Iso.hom_inv_id]
  have := HomologicalComplex.Hom.isIso_of_components (CochainComplex.mappingCone.triangle φ).mor₃
  exact ⟨@asIso _ _ _ _ (CochainComplex.mappingCone.triangle φ).mor₃ this⟩


/-- The value at a point of a cochain of degree zero of an inverse image. -/
def cochainValue (V : Opens U) (a : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V))
    (p : q.left) (hp : q.hom p ∈ V) : k :=
  cochainFunctorXEquiv k ↥(((preimageSpaces U).obj q).obj V) 0 a
    (vertexAt (X := ↥(((preimageSpaces U).obj q).obj V)) ⟨p, hp⟩)

/-- Restriction to a smaller open set keeps the values. -/
theorem cochainValue_res {V W : Opens U} (h : W ≤ V)
    (a : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V)) (p : q.left) (hp : q.hom p ∈ W) :
    cochainValue k W ((((cochainPresheaf k U).obj (op q)).X 0).map (homOfLE h).op a) p hp =
      cochainValue k V a p (h hp) :=
  congrFun (cochainFunctorXEquiv_map k
    (((preimageSpaces U).obj q).map (homOfLE h)).hom 0 a) _

/-- A map over the base pulls the values back. -/
theorem cochainValue_map (τ : q ⟶ q) (V : Opens U)
    (a : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V)) (p : q.left) (hp : q.hom p ∈ V) :
    cochainValue k V ((((cochainPresheaf k U).map τ.op).f 0).app (op V) a) p hp =
      cochainValue k V a (τ.left p) (by
        have := ConcreteCategory.congr_hom (Over.w τ) p
        exact this.symm ▸ hp) :=
  congrFun (cochainFunctorXEquiv_map k (((preimageSpaces U).map τ).app V).hom 0 a) _

/-- A cochain of degree zero is determined by its values. -/
theorem cochain_ext_value {V : Opens U} (a b : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V))
    (h : ∀ p hp, cochainValue k V a p hp = cochainValue k V b p hp) : a = b := by
  refine (cochainFunctorXEquiv k ↥(((preimageSpaces U).obj q).obj V) 0).injective ?_
  funext σ
  obtain ⟨⟨c, hc⟩, rfl⟩ := exists_vertexAt σ
  exact h c hc

/-- The values of zero. -/
theorem cochainValue_zero (V : Opens U) (p : q.left) (hp : q.hom p ∈ V) :
    cochainValue k V (0 : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V)) p hp = 0 :=
  congrFun (cochainFunctorXEquiv k ↥(((preimageSpaces U).obj q).obj V) 0).map_zero _

/-- The values of a multiple. -/
theorem cochainValue_smul (V : Opens U) (r : k)
    (a : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V)) (p : q.left) (hp : q.hom p ∈ V) :
    cochainValue k V (r • a) p hp = r * cochainValue k V a p hp :=
  congrFun ((cochainFunctorXEquiv k ↥(((preimageSpaces U).obj q).obj V) 0).map_smul r a) _

/-- A cocycle of degree zero takes one value at points joined by a path. -/
theorem cochainValue_eq_of_joined {V : Opens U}
    (a : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V))
    (hd : (((cochainPresheaf k U).obj (op q)).d 0 1).app (op V) a = 0) (c e : q.left)
    (hc : q.hom c ∈ V) (he : q.hom e ∈ V)
    (hj : Joined (X := ↥(((preimageSpaces U).obj q).obj V)) ⟨c, hc⟩ ⟨e, he⟩) :
    cochainValue k V a c hc = cochainValue k V a e he := by
  let L := fun n => cochainFunctorXEquiv k ↥(((preimageSpaces U).obj q).obj V) n
  have hm : L 0 a ∈ singularCocyclesB k ↥(((preimageSpaces U).obj q).obj V) k 0 :=
    mem_singularCocycles_iff.2 ((cochainFunctorXEquiv_d k 0 a).symm.trans
      ((congrArg (L 1) hd).trans (L 1).map_zero))
  exact mem_singularCocycles_zero_iff.1 hm _ _ hj

/-- The global sections of a sheaf. -/
def globalSections (X : TopCat.{0}) : X.Sheaf (ModuleCat.{0} k) ⥤ ModuleCat.{0} k :=
  TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ (evaluation _ _).obj (op ⊤)

/-- Taking global sections is additive. -/
instance globalSections_additive (X : TopCat.{0}) : (globalSections k X).Additive where
  map_add := rfl

/-- Taking global sections preserves kernels. -/
instance globalSections_preservesKernels (X : TopCat.{0}) :
    PreservesLimitsOfShape WalkingParallelPair (globalSections k X) :=
  comp_preservesLimitsOfShape (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k))
    ((evaluation (Opens X)ᵒᵖ (ModuleCat.{0} k)).obj (op ⊤))

/-- The complex of global sections. -/
abbrev globalComplex (X : TopCat.{0}) :
    CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ ⥤ CochainComplex (ModuleCat.{0} k) ℤ :=
  (globalSections k X).mapHomologicalComplex _

/-- A monomorphism of complexes of sheaves is injective on global sections. -/
theorem injective_globalComplex_map {K L : CochainComplex (U.Sheaf (ModuleCat.{0} k)) ℤ}
    (f : K ⟶ L) [Mono f] (j : ℤ) : Function.Injective (((globalComplex k U).map f).f j) := by
  have : Mono (f.f j) := (HomologicalComplex.eval _ _ j).map_mono f
  have := (TopCat.Sheaf.forget (ModuleCat.{0} k) U).map_mono (f.f j)
  exact (ModuleCat.mono_iff_injective _).1
    (((evaluation _ _).obj (op ⊤)).map_mono ((TopCat.Sheaf.forget (ModuleCat.{0} k) U).map (f.f j)))

/-- A global cocycle killed by a map comes from one of the kernel. -/
theorem exists_kernel_cycle {K L : CochainComplex (U.Sheaf (ModuleCat.{0} k)) ℤ} (f : K ⟶ L)
    (j l : ℤ) (t : ((globalComplex k U).obj K).X j) (h : ((globalComplex k U).map f).f j t = 0)
    (hd : ((globalComplex k U).obj K).d j l t = 0) :
    ∃ y, ((globalComplex k U).map (kernel.ι f)).f j y = t ∧
      ((globalComplex k U).obj (kernel f)).d j l y = 0 := by
  let G := HomologicalComplex.eval (U.Sheaf (ModuleCat.{0} k)) (ComplexShape.up ℤ) j ⋙
    globalSections k U
  have : PreservesLimitsOfShape WalkingParallelPair G := comp_preservesLimitsOfShape _ _
  let g := G.map f
  obtain ⟨z, hz⟩ : ∃ z, kernel.ι g z = t :=
    ⟨(ModuleCat.kernelIsoKer g).inv ⟨t, h⟩,
      ConcreteCategory.congr_hom (ModuleCat.kernelIsoKer_inv_kernel_ι g)
        (⟨t, h⟩ : LinearMap.ker g.hom)⟩
  have hy : ((globalComplex k U).map (kernel.ι f)).f j ((PreservesKernel.iso G f).inv z) = t :=
    (ConcreteCategory.congr_hom (PreservesKernel.iso_inv_ι G f) z).trans hz
  refine ⟨_, hy, ?_⟩
  apply injective_globalComplex_map k (kernel.ι f) l
  rw [map_zero]
  refine ((ConcreteCategory.congr_hom
    (((globalComplex k U).map (kernel.ι f)).comm j l) _).symm).trans ?_
  exact (congrArg (((globalComplex k U).obj K).d j l) hy).trans hd

/-- **An eigenfunction constant along paths gives a non-zero global eigencocycle.** -/
theorem exists_global_eigencycle (τ : q ⟶ q) (ε : k) (g : q.left → k)
    (hg : ∀ p, g (τ.left p) = ε * g p) (hj : ∀ a b : q.left, Joined a b → g a = g b)
    (p₀ : q.left) (hp₀ : g p₀ ≠ 0) :
    ∃ t : ((globalComplex k U).obj ((cochainSheaf k U ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) (𝟙 U)).mapHomologicalComplex _).obj (op q))).X 0,
      t ≠ 0 ∧
      ((globalComplex k U).obj ((cochainSheaf k U ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) (𝟙 U)).mapHomologicalComplex _).obj (op q))).d 0 1
          t = 0 ∧
      ((globalComplex k U).map ((cochainSheaf k U ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) (𝟙 U)).mapHomologicalComplex _).map τ.op)).f 0
          t = ε • t := by
  let L := fun n => cochainFunctorXEquiv k ↥(((preimageSpaces U).obj q).obj ⊤) n
  let a : (((cochainPresheaf k U).obj (op q)).X 0).obj (op ⊤) :=
    (L 0).symm fun σ => g (TopCat.toSSetObj₀Equiv σ).1
  have ha : ∀ p hp, cochainValue k ⊤ a p hp = g p := fun p hp =>
    congrFun ((L 0).apply_symm_apply _) _
  have hd : (((cochainPresheaf k U).obj (op q)).d 0 1).app (op ⊤) a = 0 := by
    apply (L 1).injective
    refine (cochainFunctorXEquiv_d k 0 _).trans (Eq.trans ?_ (L 1).map_zero.symm)
    refine mem_singularCocycles_iff.1 (mem_singularCocycles_zero_iff.2 fun c e hce => ?_)
    refine (ha c.1 c.2).trans (Eq.trans ?_ (ha e.1 e.2).symm)
    exact hj _ _ ⟨hce.somePath.map continuous_subtype_val⟩
  refine ⟨sheafifiedSection k (𝟙 U) (((cochainPresheaf k U).obj (op q)).X 0) ⊤ a, fun h0 => ?_,
    ?_, ?_⟩
  · let u : U := q.hom p₀
    have h : ((restrictedSheafify k (𝟙 U)).obj
        (((cochainPresheaf k U).obj (op q)).X 0)).presheaf.germ
        ((Opens.map (𝟙 U)).obj ⊤) u trivial
        (sheafifiedSection k (𝟙 U) (((cochainPresheaf k U).obj (op q)).X 0) ⊤ a) = 0 := by
      rw [h0]
      exact map_zero _
    obtain ⟨W, hW, hmem, hz⟩ := (germ_sheafifiedSection_eq_zero_iff (k := k) (i := 𝟙 U)
      (((cochainPresheaf k U).obj (op q)).X 0) ⊤ trivial a).1 h
    refine hp₀ ((ha p₀ trivial).symm.trans ((cochainValue_res k hW a p₀ hmem).symm.trans ?_))
    exact (congrArg (fun c => cochainValue k W c p₀ hmem) hz).trans (cochainValue_zero k W p₀ hmem)
  · exact (map_sheafifiedSection (k := k) (i := 𝟙 U) _ ⊤ a).trans
      ((congrArg (sheafifiedSection k (𝟙 U) (((cochainPresheaf k U).obj (op q)).X 1) ⊤) hd).trans
        (map_zero _))
  · refine (map_sheafifiedSection (k := k) (i := 𝟙 U) _ ⊤ a).trans ?_
    refine (congrArg (sheafifiedSection k (𝟙 U) (((cochainPresheaf k U).obj (op q)).X 0) ⊤)
      (cochain_ext_value k _ (ε • a) fun p hp => ?_)).trans (map_smul _ ε a)
    rw [cochainValue_map, cochainValue_smul, ha, ha, hg]

end FarTopology.SkeinFloer

end
