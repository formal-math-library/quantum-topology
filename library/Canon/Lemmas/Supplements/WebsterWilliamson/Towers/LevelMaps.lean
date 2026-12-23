import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.BoundedComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.BoundedTransitions
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ConstructibleTowers
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FiniteWeilMaps
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.LevelReductions
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.PerfectLevels
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.TriangleLimit
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# The members of constructible complexes

Let `O` be the ring of integers of a finite extension of the field of `ℓ`-adic numbers. A
constructible complex with coefficients in `O` has members with coefficients in the rings
`O / ℓ ^ m`. They are the sequences of bounded complexes of flat modules with constructible
cohomology sheaves, where each complex is the derived tensor product of the next one. The maps
between constructible complexes are the compatible sequences of maps between the members, and a
triangle is distinguished, if its members are.

## Main definitions

* `WebsterWilliamson.Adic.flatComplex S F E m`: the bounded complexes of Weil sheaves of flat
  modules over `O / ℓ ^ m` with constructible cohomology sheaves.
* `WebsterWilliamson.Adic.inflation S F E m`: the restriction of scalars from `O / ℓ ^ m` to
  `O / ℓ ^ (m + 1)`.
* `WebsterWilliamson.Adic.sheafReduction S F E m`: the tensor product with `O / ℓ ^ m`.

## Main results

* `WebsterWilliamson.Adic.exists_reduction`: derived tensor products.
* `WebsterWilliamson.Adic.exists_constructibleComplex`: the sequences of members.
* `WebsterWilliamson.Adic.existsUnique_level_map`: the maps.
* `WebsterWilliamson.Adic.constructibleComplex_distTriang_iff`: the distinguished triangles.
-/

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated

noncomputable section

namespace WebsterWilliamson.Adic

open Supplements Supplements.WebsterWilliamson Supplements.Towers FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (m : ℕ)

/-- The restriction of scalars from `O / ℓ ^ m` to `O / ℓ ^ (m + 1)`. -/
abbrev inflation : DerivedCategory (reducedSheaf S F E m).FullSubcategory ⥤
    DerivedCategory (reducedSheaf S F E (m + 1)).FullSubcategory :=
  (classInclusion (monotone_reducedSheaf S F E) m).mapDerivedCategory

/-- The transition maps of a complex of systems of modules. -/
def levelTransition : level S F E (m + 1) ⟶ level S F E m ⋙ inflation S F E m :=
  Functor.whiskerLeft Plus.ι (derivedTransition (towerTransition (monotone_reducedSheaf S F E)
    (moduleSystemEquivalence S F E) m))

/-- The Weil sheaves of flat modules over `O / ℓ ^ m`. -/
def flatSheaf : ObjectProperty (reducedSheaf S F E m).FullSubcategory := fun V ↦
  ∀ x y : IntegerRing E, x * y = ℓ ^ m →
    ∃ h, (ShortComplex.mk (y • 𝟙 V.obj.obj.a) (x • 𝟙 _) h).Exact

/-- The bounded complexes of Weil sheaves of flat modules over `O / ℓ ^ m` with constructible
cohomology sheaves, up to quasi-isomorphism. -/
def flatComplex : ObjectProperty (DerivedCategory (reducedSheaf S F E m).FullSubcategory) := fun K ↦
  boundedComplex (flatSheaf S F E m) K ∧
    ∀ i, constructibleSheaf S F _ ((homologyFunctor _ i).obj K).obj.obj.a

/-- The tensor product of the Weil sheaves of modules over `O / ℓ ^ (m + 1)` with `O / ℓ ^ m`. -/
def sheafReduction :
    (reducedSheaf S F E (m + 1)).FullSubcategory ⥤ (reducedSheaf S F E m).FullSubcategory :=
  levelReduction (B := reducedSheaf S F E) (c := ℓ) (fun _ _ ↦ Iff.rfl) m

instance : (sheafReduction S F E m).Additive := additive_levelReduction _ m

variable {S F E m}

theorem flatSheaf_iff {V : (reducedSheaf S F E m).FullSubcategory} :
    flatSheaf S F E m V ↔ ∀ x y : IntegerRing E, x * y = ℓ ^ m →
      KillsMultiples x y ((WeilModule.forget S F _).obj V.obj) := by
  refine forall₃_congr fun x y h ↦ (killsMultiples_iff_exact ?_).symm
  rw [h, natCast_pow_smul_id]
  exact congr(($(V.property)).hom.f)

/-- The tensor product of a bounded complex of flat modules over `O / ℓ ^ (m + 1)` with `O / ℓ ^ m`
is the derived one: all maps to complexes of modules over `O / ℓ ^ m` factor uniquely through it. -/
theorem flatComplex_sheafReduction [FiniteDimensional ℚ_[ℓ] E]
    {P : CochainComplex (reducedSheaf S F E (m + 1)).FullSubcategory ℤ} {a b : ℤ}
    (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b) (hP : ∀ i, flatSheaf S F E (m + 1) (P.X i))
    (hc : ∀ i, constructibleSheaf S F _ ((homologyFunctor _ i).obj (Q.obj P)).obj.obj.a) :
    flatComplex S F E m (Q.obj (((sheafReduction S F E m).mapHomologicalComplex _).obj P)) ∧
    ∃ u : Q.obj P ⟶ (inflation S F E m).obj
      (Q.obj (((sheafReduction S F E m).mapHomologicalComplex _).obj P)), ∀ W,
        TStructure.t.plus W → Function.Bijective fun f ↦ u ≫ (inflation S F E m).map (Y := W) f :=
  have h := levelReduction_of_flat (B := reducedSheaf S F E) (fun _ _ ↦ Iff.rfl)
    (monotone_reducedSheaf S F E) exists_epi_mono_prime_smul (WeilModule.forget S F _)
      ((constructibleSheaf S F _).inverseImage (WeilModule.forget S F _)) ha hb
        (fun i ↦ flatSheaf_iff.1 (hP i)) hc
  ⟨⟨⟨_, a, b, inferInstance, inferInstance, fun i ↦ flatSheaf_iff.2 (h.1 i), ⟨Iso.refl _⟩⟩, h.2.1⟩,
    _, h.2.2⟩

/-- The derived tensor products of the complexes of flat modules over `O / ℓ ^ (m + 1)` with
`O / ℓ ^ m`. -/
theorem exists_reduction [FiniteDimensional ℚ_[ℓ] E]
    {K : DerivedCategory (reducedSheaf S F E (m + 1)).FullSubcategory}
    (hK : flatComplex S F E (m + 1) K) : ∃ (K' : _) (u : K ⟶ (inflation S F E m).obj K'),
      flatComplex S F E m K' ∧ ∀ W, TStructure.t.plus W →
        Function.Bijective fun f : K' ⟶ W ↦ u ≫ (inflation S F E m).map f := by
  obtain ⟨⟨P, a, b, ha, hb, hP, ⟨e⟩⟩, hc⟩ := hK
  obtain ⟨h, u, hu⟩ := flatComplex_sheafReduction ha hb hP fun i ↦
    (constructibleSheaf S F _).prop_of_iso ((ObjectProperty.ι _ ⋙ WeilModule.forget S F _).mapIso
      ((homologyFunctor _ i).mapIso e.symm)) (hc i)
  exact ⟨_, e.inv ≫ u, h, fun W hW ↦
    bijective_comp_map_of_iso (Iso.refl _) e.symm (by simp) (hu W hW)⟩

/-- The members of a complex are the derived reductions of the next ones, if it has no maps to the
complexes whose cohomology is zero in the sense of Artin and Rees. -/
theorem bijective_levelTransition {K : Plus (ModuleSystem S F E)}
    (hK : (nullComplex S F E).leftOrthogonal K)
    {W : DerivedCategory (reducedSheaf S F E m).FullSubcategory} (hW : TStructure.t.plus W) :
    Function.Bijective fun f : (level S F E m).obj K ⟶ W ↦
      (levelTransition S F E m).app K ≫ (inflation S F E m).map f := by
  let _ : HasDerivedCategory (Family (reducedSheaf S F E)) := .standard _
  refine bijective_memberTransition (monotone_reducedSheaf S F E) (moduleSystemEquivalence S F E)
    (fun N hN h f ↦ ?_) hW
  have := hK (Y := ⟨N, hN⟩) (ObjectProperty.homMk f) fun i ↦ ⟨1, fun m ↦ ?_⟩
  · exact congr(($this).hom)
  · exact congr(($(h i m)).hom.hom.f)

end

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

omit [S.IsAlgebraic] [NeZero (ℓ : k)] in
variable {S F E} in
/-- The members of a constructible complex. -/
theorem flatComplex_level {K : Plus (ModuleSystem S F E)} (hK : ModuleSystem.IsAdicComplex K)
    (m : ℕ) : flatComplex S F E m ((level S F E m).obj K) := by
  obtain ⟨hc, P, ⟨b, hb⟩, hP, -, ⟨e⟩⟩ := hK
  obtain ⟨a, ha⟩ := P.property
  refine ⟨boundedComplex_mapDerivedCategory
    (Φ := fun V ↦ flatSheaf S F E m ((towerMember (moduleSystemEquivalence S F E) m).obj V)) _
      (fun _ ↦ id) ⟨P.obj, a, b, ha, hb, fun j ↦ hP j m, ⟨Plus.ι.mapIso e⟩⟩, fun j ↦ ?_⟩
  exact (constructibleSheaf S F _).prop_of_iso ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙
    Endofunctor.Algebra.forget _).mapIso (((towerMember (moduleSystemEquivalence S F E)
      m).mapDerivedHomologyIso j).symm.app K.obj)) (constructibleSheaf_iff.2 (hc j m))

instance : (constructibleComplex S F E).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms

variable {S F E}

omit [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] in
theorem plus_level (K : Plus (ModuleSystem S F E)) (m : ℕ) :
    TStructure.t.plus ((level S F E m).obj K) :=
  let ⟨a, ha⟩ := K.property
  let _ : HasDerivedCategory (Family (reducedSheaf S F E)) := .standard _
  ⟨a, (isGE_iff_towerMember (moduleSystemEquivalence S F E)).1 ha m⟩

/-- A sequence of complexes of flat modules, where each complex is the derived tensor product of the
next one, is the sequence of the members of a constructible complex. -/
theorem exists_constructibleComplex
    {K : ∀ m, DerivedCategory (reducedSheaf S F E m).FullSubcategory}
    {u : ∀ m, K (m + 1) ⟶ (inflation S F E m).obj (K m)} (hK : ∀ m, flatComplex S F E m (K m))
    (hu : ∀ m W, TStructure.t.plus W → Function.Bijective fun f : K m ⟶ W ↦
      u m ≫ (inflation S F E m).map f) :
    ∃ L, constructibleComplex S F E L ∧ ∃ i : ∀ m, (level S F E m).obj L ≅ K m, ∀ m,
      (i (m + 1)).hom ≫ u m =
        (levelTransition S F E m).app L ≫ (inflation S F E m).map (i m).hom :=
  let ⟨_, _, ha, hb⟩ := exists_isGE_isLE_of_boundedComplex (hK 1).1
  exists_triangEnvelope (fun m _ i ↦ hu m _ ⟨i, inferInstance⟩) (fun m ↦ (hK m).2) ha hb

/-- There are only finitely many maps between the `m`-th members of constructible complexes, and
they are the maps from the next member. -/
theorem finite_level_and_bijective {K L : Plus (ModuleSystem S F E)}
    (hK : constructibleComplex S F E K) (hL : constructibleComplex S F E L) (m : ℕ) :
    Finite ((level S F E m).obj K ⟶ (level S F E m).obj L) ∧
      Function.Bijective fun f : (level S F E m).obj K ⟶ (level S F E m).obj L ↦
        (levelTransition S F E m).app K ≫ (inflation S F E m).map f :=
  ⟨finite_level (fun _ _ ↦ finite_hom_of_constructibleSheaf) hK hL, bijective_levelTransition
    (ModuleSystem.leftOrthogonal_of_triangEnvelope hK) (plus_level L m)⟩

/-- The compatible sequences of maps between the members of constructible complexes. -/
theorem existsUnique_level_map {K L : Plus (ModuleSystem S F E)} (hK : constructibleComplex S F E K)
    (hL : constructibleComplex S F E L) {f : ∀ m, (level S F E m).obj K ⟶ (level S F E m).obj L}
    (hf : ∀ m, f (m + 1) ≫ (levelTransition S F E m).app L =
      (levelTransition S F E m).app K ≫ (inflation S F E m).map (f m)) :
    ∃! g : K ⟶ L, ∀ m, (level S F E m).map g = f m := by
  let _ : HasDerivedCategory (Family (reducedSheaf S F E)) := .standard _
  obtain ⟨g, hg⟩ := exists_towerMember_map_eq (monotone_reducedSheaf S F E)
    (moduleSystemEquivalence S F E) f fun m ↦ (hf m).symm
  refine ⟨ObjectProperty.homMk g, hg, fun g' hg' ↦ sub_eq_zero.1 (ObjectProperty.hom_ext _ ?_)⟩
  let K' : Plus (ModuleSystem S F E) := ⟨K.obj⟦(1 : ℤ)⟧, ObjectProperty.le_shift _ 1 _ K.property⟩
  have hK' : constructibleComplex S F E K' := ObjectProperty.prop_of_iso _
    (Plus.ι.preimageIso (Y := K') ((Plus.ι.commShiftIso (1 : ℤ)).app K))
      (ObjectProperty.le_shift _ 1 _ hK)
  refine eq_zero_of_towerMember (monotone_reducedSheaf S F E) (moduleSystemEquivalence S F E)
    (fun m ↦ (finite_level_and_bijective hK' hL m).1)
      (fun m ↦ (finite_level_and_bijective hK' hL m).2.2) fun m ↦ ?_
  exact (Functor.map_sub _).trans (sub_eq_zero.2 ((hg' m).trans (hg m).symm))

/-- The distinguished triangles of constructible complexes. -/
theorem constructibleComplex_distTriang_iff {Δ : Triangle (Plus (ModuleSystem S F E))}
    (h₁ : constructibleComplex S F E Δ.obj₁) (h₂ : constructibleComplex S F E Δ.obj₂)
    (h₃ : constructibleComplex S F E Δ.obj₃) :
    Δ ∈ distTriang _ ↔ ∀ m, (level S F E m).mapTriangle.obj Δ ∈ distTriang _ := by
  refine ⟨fun h m ↦ (level S F E m).map_distinguished _ h, fun h ↦ distinguished_of_members
    (I := inflation S F E) (t := levelTransition S F E) (P := constructibleComplex S F E)
      (fun K L hK hL f hf ↦ existsUnique_level_map hK hL fun m ↦ (hf m).symm)
        (fun K L ↦ finite_level_and_bijective) (fun K L f hf ↦ ?_) h₁ h₂ h₃ h⟩
  let _ : HasDerivedCategory (Family (reducedSheaf S F E)) := .standard _
  have : IsIso (Plus.ι.map f) := isIso_of_towerMember (moduleSystemEquivalence S F E) hf
  exact isIso_of_reflects_iso f Plus.ι

end WebsterWilliamson.Adic
