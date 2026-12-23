import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass
import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.IndProper.DeRhamDuality
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic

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

set_option maxSynthPendingDepth 3

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  Opposite DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsStatement SatakePackage.LanglandsStatement LanglandsSatake

namespace SatakePackage.SatakeTheory

section Duality

universe t v₁ v₂ u₁ u₂

variable {k : Type t} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- The functional of a natural duality. -/
theorem exists_trace_of_hasNatDuality {P : ObjectProperty C} {A B : C} (hA : P A)
    (h : HasNatDuality P k A B) : ∃ t : Module.Dual k (A ⟶ B), ∀ M, P M → Function.Bijective
      fun x : A ⟶ M => t.comp (Linear.leftComp k B x) := by
  obtain ⟨Φ, hbij, hnat⟩ := h
  exact exists_trace_of_natBijective hA Φ hbij hnat

/-- **The trace of a class.** Let `σ : A' ⟶ G A` be a map composition with which is bijective on
the maps out of `A` into the objects of a class containing `B`. When `A` and `B` are dual and `A'`
and `B'` are, composition with one map `G B ⟶ B'` is bijective on the maps from these objects
to `B`. -/
theorem exists_trace_of_class (G : C ⥤ D) [G.Additive] [G.Linear k] {P Q : ObjectProperty C}
    {P' : ObjectProperty D} (hQ : ∀ M, Q M → P M) (hG : ∀ M, P M → P' (G.obj M)) {A B : C}
    {A' B' : D} (hA : P A) (hA' : P' A') (hB : Q B) (h : HasNatDuality P k A B)
    (h' : HasNatDuality P' k A' B') [Module.Finite k (A ⟶ B)] (σ : A' ⟶ G.obj A)
    (hσ : ∀ M, Q M → Function.Bijective fun f : A ⟶ M => σ ≫ G.map f) :
    ∃ τ : G.obj B ⟶ B', ∀ M, Q M → Function.Bijective fun y : M ⟶ B => G.map y ≫ τ := by
  obtain ⟨tX, htX⟩ := exists_trace_of_hasNatDuality hA h
  obtain ⟨tY, htY⟩ := exists_trace_of_hasNatDuality hA' h'
  let L : (A ⟶ B) →ₗ[k] (A' ⟶ G.obj B) :=
    { toFun := fun f => σ ≫ G.map f
      map_add' := fun f f' => by simp
      map_smul' := fun c f => by simp }
  let R : (A' ⟶ G.obj B) →ₗ[k] Module.Dual k (G.obj B ⟶ B') :=
    { toFun := fun v => tY ∘ₗ Linear.leftComp k B' v
      map_add' := fun v v' => LinearMap.ext fun y => by simp [Linear.leftComp]
      map_smul' := fun c v => LinearMap.ext fun y => by simp [Linear.leftComp] }
  let E := (LinearEquiv.ofBijective L (hσ _ hB)).trans
    (LinearEquiv.ofBijective R (htY _ (hG _ (hQ _ hB))))
  have : FiniteDimensional k (Module.Dual k (G.obj B ⟶ B')) := Module.Finite.equiv E
  have : FiniteDimensional k (G.obj B ⟶ B') := (Module.finite_dual_iff k).1 this
  obtain ⟨τ, hτ'⟩ := (Module.evalEquiv k _).surjective (tX ∘ₗ E.symm.toLinearMap)
  have hτ : ∀ f, tY (σ ≫ G.map f ≫ τ) = tX f := fun f => by
    refine Eq.trans ?_ ((LinearMap.congr_fun hτ' (E f)).trans (congrArg tX (E.symm_apply_apply f)))
    simp [E, L, R, Linear.leftComp, Module.evalEquiv]
  refine ⟨τ, fun K hK => ?_⟩
  let ψ : (K ⟶ B) →ₗ[k] (G.obj K ⟶ B') :=
    { toFun := fun y => G.map y ≫ τ
      map_add' := fun y y' => by simp
      map_smul' := fun c y => by simp }
  have key : ∀ (f : A ⟶ K) y, tY ((σ ≫ G.map f) ≫ ψ y) = tX (f ≫ y) := fun f y => by
    rw [← hτ (f ≫ y)]
    simp [ψ]
  change Function.Bijective ψ
  refine ⟨(injective_iff_map_eq_zero ψ).2 fun y hy =>
    (Module.forall_dual_apply_eq_zero_iff k y).1 fun φ => ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := (htX K (hQ _ hK)).2 φ
    change tX (f ≫ y) = 0
    rw [← key, hy, comp_zero, map_zero]
  · refine (LinearMap.dualMap_injective_iff (f := ψ)).1
      ((injective_iff_map_eq_zero _).2 fun η hη => ?_)
    obtain ⟨v, rfl⟩ := (htY _ (hG _ (hQ _ hK))).2 η
    obtain ⟨f, rfl⟩ := (hσ K hK).2 v
    suffices hf : f = 0 from LinearMap.ext fun y => by simp [hf, Linear.leftComp]
    refine (htX K (hQ _ hK)).1 (LinearMap.ext fun y => ?_)
    have h := LinearMap.congr_fun hη y
    change tX (f ≫ y) = tX ((0 : A ⟶ K) ≫ y)
    rw [zero_comp, map_zero, ← key]
    exact h

omit [Linear k C] [Linear k D] in
/-- Let composition with `Γ : ⨁ T ⟶ G (⨁ S)` be bijective on the maps `⨁ S ⟶ K`. When only one
`S i` has maps to `K` and only one `T j` has maps to `G K`, composition with the component of `Γ`
is bijective on the maps `S i ⟶ K`. -/
theorem bijective_comp_component {I J : Type*} {S : I → C} {T : J → D} [HasBiproduct S]
    [HasBiproduct T] {G : C ⥤ D} [G.Additive] {Γ : ⨁ T ⟶ G.obj (⨁ S)} {K : C}
    (hΓ : Function.Bijective fun f : ⨁ S ⟶ K => Γ ≫ G.map f) {i : I} {j : J}
    (hrow : ∀ i', i' ≠ i → Subsingleton (S i' ⟶ K))
    (hcol : ∀ j', j' ≠ j → Subsingleton (T j' ⟶ G.obj K)) {A : C} {B : D} (eA : S i ≅ A)
    (eB : T j ≅ B) : Function.Bijective fun f : A ⟶ K =>
      (eB.inv ≫ (biproduct.ι T j ≫ Γ ≫ G.map (biproduct.π S i)) ≫ G.map eA.hom) ≫ G.map f := by
  classical
  have hcomp : Function.Bijective fun f : S i ⟶ K =>
      (biproduct.ι T j ≫ Γ ≫ G.map (biproduct.π S i)) ≫ G.map f := by
    refine ⟨fun f f' h => ?_, fun u => ?_⟩
    · have hp : biproduct.π S i ≫ f = biproduct.π S i ≫ f' := by
        refine hΓ.1 (biproduct.hom_ext' _ _ fun j' => ?_)
        by_cases hj : j' = j
        · subst hj
          simpa only [Functor.map_comp, Category.assoc] using h
        · exact (hcol j' hj).elim _ _
      simpa using biproduct.ι S i ≫= hp
    · obtain ⟨f, hf⟩ := hΓ.2 (biproduct.π _ j ≫ u)
      refine ⟨biproduct.ι _ i ≫ f, ?_⟩
      have hf' : f = biproduct.π _ i ≫ biproduct.ι _ i ≫ f :=
        biproduct.hom_ext' _ _ fun i' => by
          by_cases hi : i' = i
          · subst hi
            simp
          · exact (hrow i' hi).elim _ _
      have h : u = biproduct.ι T j ≫ Γ ≫ G.map f := by
        simpa using (biproduct.ι T j ≫= hf).symm
      rw [h]
      conv_rhs => rw [hf']
      simp only [Functor.map_comp, Category.assoc]
  have heq : (fun f : A ⟶ K =>
      (eB.inv ≫ (biproduct.ι T j ≫ Γ ≫ G.map (biproduct.π S i)) ≫ G.map eA.hom) ≫ G.map f) =
      (eB.homCongr (Iso.refl _)) ∘ (fun f => (biproduct.ι T j ≫ Γ ≫
        G.map (biproduct.π S i)) ≫ G.map f) ∘ (eA.symm.homCongr (Iso.refl K)) :=
    funext fun f => by simp
  rw [heq]
  exact (Equiv.bijective _).comp (hcomp.comp (Equiv.bijective _))

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] in
/-- There is one map out of an image of a left adjoint when the right adjoint vanishes. -/
theorem subsingleton_hom_of_isZero {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {A : C} {K : D}
    (h : IsZero (G.obj K)) : Subsingleton (F.obj A ⟶ K) :=
  (adj.homEquiv A K).subsingleton_congr.2 ⟨h.eq_of_tgt⟩

end Duality

/-- A duality of an object with its shift by `2 n` is one of its shifts by `-n` and `n`, and the
maps between these are finite-dimensional. -/
theorem hasNatDuality_shift {k : Type u} [Field k] {C : Type*} [Category C] [Abelian C]
    [Linear k C] [HasExt.{u} C] [HasDerivedCategory.{w} C] (O : C) (n : ℕ)
    {P : ObjectProperty (DerivedCategory C)} [P.IsStableUnderShift ℤ]
    (hO : P ((singleFunctor C 0).obj O))
    (h : HasNatDuality P k ((singleFunctor C 0).obj O)
      (((singleFunctor C 0).obj O)⟦((2 * n : ℕ) : ℤ)⟧)) :
    Module.Finite k (((singleFunctor C 0).obj O)⟦-(n : ℤ)⟧ ⟶ ((singleFunctor C 0).obj O)⟦(n : ℤ)⟧) ∧
      HasNatDuality P k (((singleFunctor C 0).obj O)⟦-(n : ℤ)⟧)
        (((singleFunctor C 0).obj O)⟦(n : ℤ)⟧) := by
  let S := (singleFunctor C 0).obj O
  let ι : (S⟦-(n : ℤ)⟧)⟦(n : ℤ)⟧ ≅ S :=
    (shiftFunctorCompIsoId _ (-(n : ℤ)) (n : ℤ) (neg_add_cancel _)).app S
  let ι' : (S⟦(n : ℤ)⟧)⟦(n : ℤ)⟧ ≅ S⟦((2 * n : ℕ) : ℤ)⟧ :=
    ((shiftFunctorAdd' _ (n : ℤ) (n : ℤ) ((2 * n : ℕ) : ℤ) (by omega)).app S).symm
  refine ⟨?_, h.of_shift (n : ℤ) ι ι'⟩
  obtain ⟨Φ, hbij, hnat⟩ := h
  have hfin : Module.Finite k (S ⟶ S⟦((2 * n : ℕ) : ℤ)⟧) :=
    haveI := (finrank_ext_self_eq_of_natBijective O (2 * n) hO (fun a => P.le_shift a _ hO) Φ hbij
      hnat (add_zero (2 * n))).1
    Module.Finite.equiv (Ext.homLinearEquiv (R := k) (X := O) (Y := O) (n := 2 * n))
  let F := shiftFunctor (DerivedCategory C) (n : ℤ)
  let E : (S⟦-(n : ℤ)⟧ ⟶ S⟦(n : ℤ)⟧) ≃ₗ[k] ((S⟦-(n : ℤ)⟧)⟦(n : ℤ)⟧ ⟶ (S⟦(n : ℤ)⟧)⟦(n : ℤ)⟧) :=
    LinearEquiv.ofBijective (F.mapLinearMap k)
      (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.bijective
  exact Module.Finite.equiv (E.trans (Linear.homCongr k ι ι')).symm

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
  exact subsingleton_hom_of_isZero ((dimensionSplitFamily X).leftAdjunction q) hz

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
  have hn : dimensionLocus Y n ≠ ⊥ := fun hb => hm (eq_bot_iff.2 fun x hx => by
    have : g.left x ∈ (⊥ : Y.left.Opens) := hb ▸ hmn hx
    exact this.elim)
  obtain ⟨Γ, hΓ⟩ := exists_deRhamSummands_comp_bijective.{w} g
  obtain ⟨eA⟩ := nonempty_deRhamSummandIso.{w} X ⟨m, hm⟩
  obtain ⟨eB⟩ := nonempty_deRhamSummandIso.{w} Y ⟨n, hn⟩
  exact ⟨_, fun K hK hKm => bijective_comp_component (hΓ K hK)
    (fun i hi => subsingleton_hom_deRhamSummand_of_homology i fun l =>
      hKm l i.1 fun h => hi (Subtype.ext h))
    (fun q hq => subsingleton_hom_deRhamSummand_of_homology q fun l =>
      inPart_map g hmn hKm l q.1 fun h => hq (Subtype.ext h)) eA eB⟩

end Class

section Trace

variable [IsProper X.hom] [IsProper Y.hom]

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

/-- **The trace of the part.** Composition with one map `g_* O_m[m] ⟶ O_n[n]` is bijective on the
holonomic complexes living on the part of dimension `m`. -/
theorem exists_partTrace
    (σ : partSource Y n ⟶ (pushforwardDModule g).mapDerivedCategory.obj (partSource X m))
    (hσ : ∀ K, TStructure.t.minus K → InPart m K → Function.Bijective
      fun f : partSource X m ⟶ K => σ ≫ (pushforwardDModule g).mapDerivedCategory.map f) :
    ∃ τ : (pushforwardDModule g).mapDerivedCategory.obj (partTarget X m) ⟶ partTarget Y n,
      ∀ K, holonomicComplexes X K → InPart m K → Function.Bijective
        fun y : K ⟶ partTarget X m => (pushforwardDModule g).mapDerivedCategory.map y ≫ τ := by
  have hX := hasNatDuality_shift (structureModuleOfDim X m) m
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (X := X) m))
    (LanglandsSatake.hasNatDuality_structureModuleOfDim X m)
  have hY := hasNatDuality_shift (structureModuleOfDim Y n) n
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (X := Y) n))
    (LanglandsSatake.hasNatDuality_structureModuleOfDim Y n)
  have := hX.1
  have hTm : InPart m (partTarget X m) := by
    intro i q hq
    have h := inPart_partTarget (X := X) (m := m) 0 i q hq
    refine LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx => IsZero.of_iso
      (Semipurity.isZero_stalkAb_of_isZeroOn h hx)
      ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso
        ((homologyFunctor _ i).mapIso ((shiftFunctorZero _ ℤ).app (partTarget X m)).symm))
  obtain ⟨τ, hτ⟩ := exists_trace_of_class (pushforwardDModule g).mapDerivedCategory
    (Q := fun K => holonomicComplexes X K ∧ InPart m K) (fun _ h => h.1)
    (fun _ => holonomicComplexes_map g)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X m _)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim Y n _)
    ⟨LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X m _, hTm⟩ hX.2 hY.2 σ
    fun K hK => hσ K hK.1.1.2 hK.2
  exact ⟨τ, fun K h h' => hτ K ⟨h, h'⟩⟩

end Trace

end SatakePackage.SatakeTheory

end
