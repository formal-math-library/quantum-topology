/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjection
import Canon.Lemmas.DerivedGeometry.IndProper.DeRhamDuality
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedProducts
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic

/-!
# The class of one part of a closed immersion

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties which takes the part of dimension
`m` of `X` into that of dimension `n` of `Y`; nothing is assumed on the other parts, so the
codimension need not be constant. On the complexes living on that part, composition with one map
`O_n[-n] ⟶ g_* O_m[-m]` is bijective from the maps out of `O_m[-m]`, and by duality composition
with one map `g_* O_m[m] ⟶ O_n[n]` is bijective from the maps into `O_m[m]` on the holonomic ones.

## Main results

* `SatakeTheory.exists_partClass`: the class.
* `SatakeTheory.exists_partTrace`: the trace.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  Opposite DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsStatement LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt
  HasFiniteBiproducts.of_hasFiniteProducts smooth_point'

variable {k : Type u} [Field k] [CharZero k]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]

/-- The cohomology of a complex lives on the part of dimension `m`. -/
abbrev InPart (m : ℕ)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) : Prop :=
  ∀ (i : ℤ) (q : ℕ), q ≠ m → IsZeroOn ((homologyFunctor _ i).obj K) (dimensionLocus X q)

/-- `O_n[-n]`, corepresenting de Rham cohomology on the part of dimension `n`. -/
abbrev partSource (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] (n : ℕ) :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦-(n : ℤ)⟧

/-- `O_n[n]`, the dualising complex of the part of dimension `n`. -/
abbrev partTarget (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] (n : ℕ) :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦(n : ℤ)⟧

omit [Smooth X.hom] in
/-- There are no maps from the object of a part to a complex vanishing on the part. -/
theorem subsingleton_hom_deRhamSummand_of_homology [Smooth X.hom] [QuasiCompact X.hom]
    (q : OccurringDimension X)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : ∀ i, IsZeroOn ((homologyFunctor _ i).obj K) (dimensionLocus X q.1)) :
    Subsingleton (deRhamSummand X q ⟶ K) := by
  let j := dimensionPartInclusion X q.1
  have hz : IsZero ((shriekPullback j).obj K) := by
    refine IsZero.of_iso (isZero_of_isZero_homology fun i => IsZero.of_iso ?_
      (((restrictDModules j).mapDerivedHomologyIso i).app K)) ((shriekPullbackOpenIso j).app K)
    exact (isZero_restrictDModules_iff j _).2 fun W hW s =>
      (hK i W (hW.trans (Scheme.Opens.opensRange_ι _).le)).elim _ _
  exact subsingleton_of_forall_eq 0 fun x => (((dimensionSplitFamily X).leftAdjunction q).homEquiv
    _ _).injective (hz.eq_of_tgt _ _)

variable [IsAlgClosed k] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]

section Class

variable [QuasiCompact X.hom] [QuasiCompact Y.hom] {m n : ℕ}
  (hmn : dimensionLocus X m ≤ g.left ⁻¹ᵁ dimensionLocus Y n)

include hmn in
omit [IsAlgClosed k] [QuasiCompact X.hom] [QuasiCompact Y.hom] in
/-- The image of a complex living on the part of dimension `m` lives on that of dimension `n`. -/
theorem inPart_map
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} (hK : InPart m K) :
    InPart n ((pushforwardDModule g).mapDerivedCategory.obj K) := by
  intro i q hq
  have h := ((pushforwardDModule g).mapDerivedHomologyIso i).app K
  suffices h0 : IsZeroOn ((pushforwardDModule g).obj ((homologyFunctor _ i).obj K))
      (dimensionLocus Y q) from
    LanglandsSatake.isZeroOn_of_isZero_stalkAb fun y hy =>
      (Semipurity.isZero_stalkAb_of_isZeroOn h0 hy).of_iso
        ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).mapIso h)
  refine (isZeroOn_pushforwardDModule_iff g _).2
    (LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx => ?_)
  obtain ⟨p, hp⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (Opens.mem_top x))
  by_cases hpm : p = m
  · exact absurd (dimensionLocus_unique (hmn (hpm ▸ hp)) hx) hq.symm
  · exact Semipurity.isZero_stalkAb_of_isZeroOn (hK i p hpm) hp

include hmn in
/-- **The class of the part.** Composition with one map `O_n[-n] ⟶ g_* O_m[-m]` is bijective on
the complexes bounded above that live on the part of dimension `m`. -/
theorem exists_partClass (hm : dimensionLocus X m ≠ ⊥) :
    ∃ σ : partSource Y n ⟶ (pushforwardDModule g).mapDerivedCategory.obj (partSource X m),
      ∀ K, TStructure.t.minus K → InPart m K → Function.Bijective
        fun f : partSource X m ⟶ K => σ ≫ (pushforwardDModule g).mapDerivedCategory.map f := by
  classical
  let G := (pushforwardDModule g).mapDerivedCategory
  have hn : dimensionLocus Y n ≠ ⊥ := fun hb => hm (eq_bot_iff.2 fun x hx => by
    have : g.left x ∈ (⊥ : Y.left.Opens) := hb ▸ hmn hx
    exact this.elim)
  let i : OccurringDimension X := ⟨m, hm⟩
  let q : OccurringDimension Y := ⟨n, hn⟩
  obtain ⟨Γ, hΓ⟩ := exists_deRhamSummands_comp_bijective.{w} g
  obtain ⟨eA⟩ := nonempty_deRhamSummandIso.{w} X i
  obtain ⟨eB⟩ := nonempty_deRhamSummandIso.{w} Y q
  refine ⟨eB.inv ≫ (biproduct.ι (deRhamSummand.{w} Y) q ≫ Γ ≫
    G.map (biproduct.π (deRhamSummand.{w} X) i)) ≫ G.map eA.hom, fun K hK hKm => ?_⟩
  have hrow : ∀ i', i' ≠ i → ∀ a b : deRhamSummand X i' ⟶ K, a = b := fun i' hi' =>
    (subsingleton_hom_deRhamSummand_of_homology i' fun l =>
      hKm l i'.1 fun h => hi' (Subtype.ext h)).elim
  have hcol : ∀ q', q' ≠ q → ∀ a b : deRhamSummand Y q' ⟶ G.obj K, a = b := fun q' hq' =>
    (subsingleton_hom_deRhamSummand_of_homology q' fun l =>
      inPart_map g hmn hKm l q'.1 fun h => hq' (Subtype.ext h)).elim
  have hcomp : Function.Bijective fun f : deRhamSummand X i ⟶ K =>
      (biproduct.ι (deRhamSummand.{w} Y) q ≫ Γ ≫
        G.map (biproduct.π (deRhamSummand.{w} X) i)) ≫ G.map f := by
    refine ⟨fun f f' h => ?_, fun u => ?_⟩
    · have hp : biproduct.π (deRhamSummand.{w} X) i ≫ f =
          biproduct.π (deRhamSummand.{w} X) i ≫ f' := by
        refine (hΓ K hK).1 (biproduct.hom_ext' _ _ fun q' => ?_)
        by_cases hq : q' = q
        · subst hq
          simpa only [Functor.map_comp, Category.assoc] using h
        · exact hcol q' hq _ _
      simpa using biproduct.ι (deRhamSummand.{w} X) i ≫= hp
    · obtain ⟨f, hf⟩ := (hΓ K hK).2 (biproduct.π _ q ≫ u)
      refine ⟨biproduct.ι _ i ≫ f, ?_⟩
      have hf' : f = biproduct.π _ i ≫ biproduct.ι _ i ≫ f :=
        biproduct.hom_ext' _ _ fun i' => by
          by_cases hi : i' = i
          · subst hi
            simp
          · exact hrow i' hi _ _
      have h : u = biproduct.ι (deRhamSummand.{w} Y) q ≫ Γ ≫ G.map f := by
        simpa using (biproduct.ι (deRhamSummand.{w} Y) q ≫= hf).symm
      rw [h]
      conv_rhs => rw [hf']
      simp only [Functor.map_comp, Category.assoc]
  have heq : (fun f : partSource X m ⟶ K =>
      (eB.inv ≫ (biproduct.ι (deRhamSummand.{w} Y) q ≫ Γ ≫
        G.map (biproduct.π (deRhamSummand.{w} X) i)) ≫ G.map eA.hom) ≫ G.map f) =
      (eB.homCongr (Iso.refl _)) ∘ (fun f => (biproduct.ι (deRhamSummand.{w} Y) q ≫ Γ ≫
        G.map (biproduct.π (deRhamSummand.{w} X) i)) ≫ G.map f) ∘
          (eA.symm.homCongr (Iso.refl K)) := funext fun f => by
    simp
  rw [heq]
  exact (Equiv.bijective _).comp (hcomp.comp (Equiv.bijective _))

end Class

section Trace

variable [IsProper X.hom] [IsProper Y.hom]

omit [IsClosedImmersion g.left] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] [Smooth Y.hom] [IsProper Y.hom] in
/-- **Duality on the part of dimension `n`**: composition followed by one functional pairs the maps
out of `O_n[-n]` perfectly with those into `O_n[n]`, and the maps between these two are finite. -/
theorem exists_partDuality (n : ℕ) :
    Module.Finite k (partSource X n ⟶ partTarget X n) ∧
      ∃ t : Module.Dual k (partSource X n ⟶ partTarget X n),
        ∀ M, holonomicComplexes X M → Function.Bijective
          fun f : partSource X n ⟶ M => t.comp (Linear.leftComp k (partTarget X n) f) := by
  let O := structureModuleOfDim X n
  let S := (singleFunctor _ 0).obj O
  obtain ⟨Φ, hbij, hnat⟩ := LanglandsSatake.hasNatDuality_structureModuleOfDim X n
  have hP := LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X n
  have hO : holonomicComplexes X S :=
    (holonomicComplexes X).prop_of_iso ((shiftFunctorZero _ ℤ).app _) (hP 0)
  obtain ⟨t₀, ht₀⟩ := exists_trace_of_natBijective hO Φ hbij hnat
  have hfin : Module.Finite k (S ⟶ S⟦((2 * n : ℕ) : ℤ)⟧) :=
    haveI := (finrank_ext_self_eq_of_natBijective O (2 * n) hO hP Φ hbij hnat
      (add_zero (2 * n))).1
    Module.Finite.equiv (Ext.homLinearEquiv (R := k) (X := O) (Y := O) (n := 2 * n))
  let F := shiftFunctor (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (n : ℤ)
  let ι : (partSource X n)⟦(n : ℤ)⟧ ≅ S :=
    ((shiftFunctorCompIsoId _ (-(n : ℤ)) (n : ℤ) (neg_add_cancel _)).app S)
  let ι' : (partTarget X n)⟦(n : ℤ)⟧ ≅ S⟦((2 * n : ℕ) : ℤ)⟧ :=
    ((shiftFunctorAdd' _ (n : ℤ) (n : ℤ) ((2 * n : ℕ) : ℤ) (by omega)).app S).symm
  let E₁ (M) : (partSource X n ⟶ M) ≃ₗ[k] (S ⟶ M⟦(n : ℤ)⟧) :=
    LinearEquiv.ofBijective
      { toFun := fun f => ι.inv ≫ F.map f
        map_add' := fun f f' => by simp [F]
        map_smul' := fun c f => by simp [F] }
      (((Functor.FullyFaithful.ofFullyFaithful F).homEquiv).trans ι.homFromEquiv).bijective
  let E₂ (M) : (M ⟶ partTarget X n) ≃ₗ[k] (M⟦(n : ℤ)⟧ ⟶ S⟦((2 * n : ℕ) : ℤ)⟧) :=
    LinearEquiv.ofBijective
      { toFun := fun y => F.map y ≫ ι'.hom
        map_add' := fun y y' => by simp [F]
        map_smul' := fun c y => by simp [F] }
      (((Functor.FullyFaithful.ofFullyFaithful F).homEquiv).trans ι'.homToEquiv).bijective
  let E : (partSource X n ⟶ partTarget X n) ≃ₗ[k] (S ⟶ S⟦((2 * n : ℕ) : ℤ)⟧) :=
    (E₁ _).trans (Linear.homCongr k (Iso.refl S) ι')
  refine ⟨Module.Finite.equiv E.symm, t₀ ∘ₗ E.toLinearMap, fun M hM => ?_⟩
  have hM' : holonomicComplexes X (M⟦(n : ℤ)⟧) := (holonomicComplexes X).le_shift _ _ hM
  have h := (E₂ M).dualMap.bijective.comp ((ht₀ _ hM').comp (E₁ M).bijective)
  convert h using 1
  refine funext fun f => LinearMap.ext fun y => ?_
  change t₀ ((𝟙 _ ≫ ι.inv ≫ F.map (f ≫ y)) ≫ ι'.hom) =
    t₀ ((ι.inv ≫ F.map f) ≫ F.map y ≫ ι'.hom)
  simp

variable {m n : ℕ}

omit [IsAlgClosed k] in
/-- The image of a holonomic complex is holonomic. -/
theorem holonomicComplexes_map [IsAlgClosed k]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) :
    holonomicComplexes Y ((pushforwardDModule g).mapDerivedCategory.obj K) := by
  refine boundedHomologyIn_mapDerivedCategory (pushforwardDModule g) (fun M hM => ?_) hK
  let X' : SmoothVariety k := ⟨X, ‹_›, inferInstance, inferInstance⟩
  let Y' : SmoothVariety k := ⟨Y, ‹_›, inferInstance, inferInstance⟩
  let g' : X' ⟶ Y' := ObjectProperty.homMk g
  have : IsClosedImmersion (toSchemeHom g') := ‹IsClosedImmersion g.left›
  exact LanglandsSatake.isHolonomicDModule_pushforward g' hM

omit [CharZero k] [IsAlgClosed k] [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] in
/-- The dualising complex of a part lives on it. -/
theorem inPart_partTarget (a : ℤ) : InPart m ((partTarget X m)⟦a⟧) := by
  intro i q hq
  have h : (homologyFunctor _ i).obj ((partTarget X m)⟦a⟧) ≅
      (homologyFunctor _ (a + i + m)).obj ((singleFunctor _ 0).obj (structureModuleOfDim X m)) :=
    ((homologyFunctor _ 0).shiftIso a i (a + i) rfl).app _ ≪≫
      ((homologyFunctor _ 0).shiftIso (m : ℤ) (a + i) (a + i + m) (by omega)).app _
  refine LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx => ?_
  refine IsZero.of_iso ?_ ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso h)
  by_cases h0 : a + i + m = 0
  · rw [h0]
    refine IsZero.of_iso ?_ ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso
      ((singleFunctorCompHomologyFunctorIso _ 0).app (structureModuleOfDim X m)))
    refine Semipurity.isZero_stalkAb_of_isZeroOn (isZeroOn_structureModuleOfDim ?_) hx
    exact eq_bot_iff.2 fun y hy => absurd (dimensionLocus_unique hy.1 hy.2) hq
  · refine (SheafOfModules.stalkAb (differentialOperatorSheaf X) x).map_isZero ?_
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact DerivedCategory.isZero_of_isGE _ 0 _ hlt
    · exact DerivedCategory.isZero_of_isLE _ 0 _ hgt

set_option maxHeartbeats 800000 in
/-- **The trace of the part.** Composition with one map `g_* O_m[m] ⟶ O_n[n]` is bijective on the
holonomic complexes living on the part of dimension `m`. -/
theorem exists_partTrace
    (σ : partSource Y n ⟶ (pushforwardDModule g).mapDerivedCategory.obj (partSource X m))
    (hσ : ∀ K, TStructure.t.minus K → InPart m K → Function.Bijective
      fun f : partSource X m ⟶ K => σ ≫ (pushforwardDModule g).mapDerivedCategory.map f) :
    ∃ τ : (pushforwardDModule g).mapDerivedCategory.obj (partTarget X m) ⟶ partTarget Y n,
      ∀ K, holonomicComplexes X K → InPart m K → Function.Bijective
        fun y : K ⟶ partTarget X m => (pushforwardDModule g).mapDerivedCategory.map y ≫ τ := by
  let G := (pushforwardDModule g).mapDerivedCategory
  obtain ⟨hfX, tX, htX⟩ := exists_partDuality (X := X) m
  obtain ⟨-, tY, htY⟩ := exists_partDuality (X := Y) n
  have hTh : holonomicComplexes X (partTarget X m) :=
    LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X m _
  have hTm : InPart m (partTarget X m) := by
    intro i q hq
    have h := inPart_partTarget (X := X) (m := m) 0 i q hq
    refine LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx => IsZero.of_iso
      (Semipurity.isZero_stalkAb_of_isZeroOn h hx)
      ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso
        ((homologyFunctor _ i).mapIso ((shiftFunctorZero _ ℤ).app (partTarget X m)).symm))
  have hminus : ∀ {K}, holonomicComplexes X K → TStructure.t.minus K := fun hK => hK.1.2
  let L : (partSource X m ⟶ partTarget X m) →ₗ[k] (partSource Y n ⟶ G.obj (partTarget X m)) :=
    { toFun := fun f => σ ≫ G.map f
      map_add' := fun f f' => by simp [G]
      map_smul' := fun c f => by simp [G] }
  let P : (partSource Y n ⟶ G.obj (partTarget X m)) →ₗ[k]
      Module.Dual k (G.obj (partTarget X m) ⟶ partTarget Y n) :=
    { toFun := fun v => tY ∘ₗ Linear.leftComp k (partTarget Y n) v
      map_add' := fun v v' => LinearMap.ext fun y => by simp [Linear.leftComp]
      map_smul' := fun c v => LinearMap.ext fun y => by simp [Linear.leftComp] }
  let E := (LinearEquiv.ofBijective L (hσ _ (hminus hTh) hTm)).trans
    (LinearEquiv.ofBijective P (htY _ (holonomicComplexes_map g hTh)))
  have : FiniteDimensional k (Module.Dual k (G.obj (partTarget X m) ⟶ partTarget Y n)) :=
    Module.Finite.equiv E
  have : FiniteDimensional k (G.obj (partTarget X m) ⟶ partTarget Y n) :=
    (Module.finite_dual_iff k).1 this
  obtain ⟨τ, hτ'⟩ := (Module.evalEquiv k _).surjective (tX ∘ₗ E.symm.toLinearMap)
  have hτ : ∀ f, tY (σ ≫ G.map f ≫ τ) = tX f := fun f => by
    refine Eq.trans ?_ ((LinearMap.congr_fun hτ' (E f)).trans (congrArg tX (E.symm_apply_apply f)))
    simp [E, L, P, Linear.leftComp, Module.evalEquiv]
  refine ⟨τ, fun K hK hKm => ?_⟩
  let ψ : (K ⟶ partTarget X m) →ₗ[k] (G.obj K ⟶ partTarget Y n) :=
    { toFun := fun y => G.map y ≫ τ
      map_add' := fun y y' => by simp [G]
      map_smul' := fun c y => by simp [G] }
  have key : ∀ (f : partSource X m ⟶ K) y, tY ((σ ≫ G.map f) ≫ ψ y) = tX (f ≫ y) := fun f y => by
    rw [← hτ (f ≫ y)]
    simp [ψ]
  change Function.Bijective ψ
  refine ⟨(injective_iff_map_eq_zero ψ).2 fun y hy =>
    (Module.forall_dual_apply_eq_zero_iff k y).1 fun φ => ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := (htX K hK).2 φ
    change tX (f ≫ y) = 0
    rw [← key, hy, comp_zero, map_zero]
  · refine (LinearMap.dualMap_injective_iff (f := ψ)).1
      ((injective_iff_map_eq_zero _).2 fun η hη => ?_)
    obtain ⟨v, rfl⟩ := (htY _ (holonomicComplexes_map g hK)).2 η
    obtain ⟨f, rfl⟩ := (hσ K (hminus hK) hKm).2 v
    suffices hf : f = 0 from LinearMap.ext fun y => by simp [hf, Linear.leftComp]
    refine (htX K hK).1 (LinearMap.ext fun y => ?_)
    have h := LinearMap.congr_fun hη y
    change tX (f ≫ y) = tX ((0 : partSource X m ⟶ K) ≫ y)
    rw [zero_comp, map_zero, ← key]
    exact h

end Trace

end SatakeTheory

end
