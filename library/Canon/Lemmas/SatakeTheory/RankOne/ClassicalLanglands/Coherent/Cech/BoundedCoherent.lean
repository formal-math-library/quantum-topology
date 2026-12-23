import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DirectImageFinite
import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.CoherentPresentation
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Derived direct images of bounded complexes with coherent homology

Let `f : X ⟶ Y` be proper, `Y` locally Noetherian and `U` a finite affine cover of `X`. For a
complex of quasi-coherent modules on `X` with coherent homology in degrees `[a, b]`, the direct
image of the Čech resolution has coherent homology, zero outside `[a, b + card ι)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.coherent_homology_map_cechFunctor`,
  `AlgebraicGeometry.Scheme.Modules.isZero_homology_map_cechFunctor`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory SatakeTheory.RankOne.CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.CategoryTheory.AlternatingCech

open _root_.CategoryTheory.AlternatingCech

variable {ι : Type} [LinearOrder ι] [Fintype ι] {E : Type*} [Category E] [Abelian E]
  {A : Type*} [Category A] [Abelian A] (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive]
  {L : CochainComplex A ℤ} {T : CochainComplex E ℤ ⥤ CochainComplex A ℤ}

/-- A complex isomorphic to the Čech complex of a bounded complex has homology with a property
closed under extensions, if the values at nonempty subsets are exact and the ordered complexes of
the cohomology objects have it. -/
theorem prop_homology_of_iso_totalOn {P : A → Prop} (hiso : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hzero : ∀ {X : A}, IsZero X → P X)
    (hext : ∀ {S : ShortComplex A}, S.Exact → P S.X₁ → P S.X₃ → P S.X₂)
    (hΦ : ∀ s ∈ nonemptyFamily ι, (valueAt Φ s).PreservesHomology)
    {a b : ℤ} (K : CochainComplex E ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ (p : ℤ) (q : ℕ), P ((FinsetComplex.complex (Φ.obj (K.homology p))).homology q))
    (i : L ≅ T.obj K) (n : ℤ)
    (eT : T ≅ totalOn Φ (isUpperFamily_nonemptyFamily ι)) :
    P (L.homology n) := by
  refine hiso ((HomologicalComplex.homologyFunctor A _ n).mapIso (i ≪≫ eT.app K)).symm ?_
  refine CochainComplex.prop_homology_of_bounded (totalOn Φ (isUpperFamily_nonemptyFamily ι))
    (fun S hS ↦ shortExact_map_totalOn_of_preservesHomology Φ _ hΦ hS)
    (fun g _ ↦ quasiIso_totalOn_map_of_preservesHomology Φ _ hΦ g) P hiso hzero hext
    (a := a) (b := b) K (fun p H ⟨e⟩ n ↦ ?_) n
  by_cases hn : p ≤ n
  · obtain ⟨j⟩ := homology_totalOn_single_iso Φ e hn
    exact hiso j.symm (hK p _)
  · exact hzero (ShortComplex.isZero_homology_of_isZero_X₂ _
      (isZero_totalOn_single Φ H (not_le.1 hn)))

/-- A complex isomorphic to the Čech complex of a complex with cohomology in degrees `[a, b]` has
cohomology in degrees `[a, b + card ι)`. -/
theorem isZero_homology_of_iso_totalOn
    (hΦ : ∀ s ∈ nonemptyFamily ι, (valueAt Φ s).PreservesHomology) {a b : ℤ}
    (K : CochainComplex E ℤ) [K.IsGE a] [K.IsLE b] (i : L ≅ T.obj K) {n : ℤ}
    (hn : n < a ∨ b + Fintype.card ι ≤ n)
    (eT : T ≅ totalOn Φ (isUpperFamily_nonemptyFamily ι)) : IsZero (L.homology n) :=
  (isZero_homology_totalOn Φ hΦ K hn).of_iso
    ((HomologicalComplex.homologyFunctor A _ n).mapIso (i ≪≫ eT.app K))

/-- A complex isomorphic to the Čech complex of an object in degree zero has the homology of its
ordered complex. -/
theorem nonempty_homology_iso_of_iso_totalOn_single (H : E)
    (i : L ≅ T.obj ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj H)) (q : ℕ)
    (eT : T ≅ totalOn Φ (isUpperFamily_nonemptyFamily ι)) :
    Nonempty (L.homology (q : ℤ) ≅ (FinsetComplex.complex (Φ.obj H)).homology q) := by
  obtain ⟨j⟩ := homology_totalOn_single_iso Φ (Iso.refl H) (p := 0) (n := (q : ℤ))
    (Int.natCast_nonneg q)
  rw [show ((q : ℤ) - 0).toNat = q by simp] at j
  exact ⟨(HomologicalComplex.homologyFunctor A _ _).mapIso (i ≪≫ eT.app _) ≪≫ j⟩

/-- A complex isomorphic to the Čech complex of an object in degree zero has no homology below
degree zero. -/
theorem isZero_homology_of_iso_totalOn_single (H : E)
    (i : L ≅ T.obj ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj H)) {n : ℤ} (hn : n < 0)
    (eT : T ≅ totalOn Φ (isUpperFamily_nonemptyFamily ι)) :
    IsZero (L.homology n) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_totalOn_single Φ H hn)).of_iso
    ((HomologicalComplex.homologyFunctor A _ n).mapIso (i ≪≫ eT.app _))

/-- The comparison of the total complexes of one complex, for the composite system under any
name. -/
def totalOnPostcompObjIso {ι : Type*} [LinearOrder ι] {E A B : Type*} [Category E] [Preadditive E]
    [Category A] [Preadditive A] [HasFiniteProducts A] [Category B] [Preadditive B]
    [HasFiniteProducts B] (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] (H : A ⥤ B) [H.Additive]
    {U : Finset (Finset ι)} [∀ (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ), PreservesLimit
      (Discrete.functor fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))) H]
    {Ψ : E ⥤ Finset ι ⥤ B} [Ψ.Additive] (hU : IsUpperFamily U)
    (hΨ : Φ ⋙ (Functor.whiskeringRight _ _ _).obj H = Ψ) (K : CochainComplex E ℤ) :
    (H.mapHomologicalComplex (.up ℤ)).obj ((totalOn Φ hU).obj K) ≅ (totalOn Ψ hU).obj K := by
  subst hΨ
  exact (totalOnPostcompIso Φ hU H).app K

end SatakeTheory.RankOne.CategoryTheory.AlternatingCech

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A zero module is coherent. -/
theorem coherent_of_isZero {M : (qcProp Y).FullSubcategory} (hM : IsZero M) : coherent M.obj := by
  refine ⟨M.property, fun W _ ↦ ?_⟩
  have : Subsingleton Γ(M.obj, W) :=
    ModuleCat.subsingleton_of_isZero (((qcProp Y).ι ⋙ openModuleSections W).map_isZero hM)
  infer_instance

/-- The middle term of an exact sequence is coherent if the outer ones are. -/
theorem coherent_of_exact_qc [IsLocallyNoetherian Y] {S : ShortComplex (qcProp Y).FullSubcategory}
    (hS : S.Exact) (h₁ : coherent S.X₁.obj) (h₃ : coherent S.X₃.obj) : coherent S.X₂.obj := by
  refine ⟨S.X₂.property, fun W hW ↦ ?_⟩
  have := preservesHomology_qcModuleSections hW
  have := isNoetherianRing_sections hW
  exact finite_of_exact (hS.map ((qcProp Y).ι ⋙ openModuleSections W)) (h₁.2 W hW) (h₃.2 W hW)

variable (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  {ι : Type} [LinearOrder ι] (U : ι → X.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))

instance : (qcCechSystem U).Additive where
  map_add {_ _ φ ψ} := by
    ext s : 2
    exact ((qcCechSystem U).flip.obj s).map_add

omit [LinearOrder ι] in
include hUf in
/-- The direct images of the values at nonempty subsets are exact. -/
theorem preservesHomology_valueAt_qcDirectImageSystem {s : Finset ι} (hs : s.Nonempty) :
    (AlternatingCech.valueAt (qcDirectImageSystem f U) s).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS ↦
    exact_of_exact_affineSections (fun _ : Unit ↦ (⊤ : Y.Opens)) ciSup_const fun W hW _ ↦
      have := preservesHomology_qcCechSystem_sections U (hUf s hs W hW)
      hS.map ((qcCechSystem U).flip.obj s ⋙ affineSections (f ⁻¹ᵁ W))

variable [Fintype ι]

/-- The direct image of the Čech resolution is the Čech complex of the direct image system. -/
def mapCechFunctorIso (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    ((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj ((cechFunctor U).obj K) ≅
      (AlternatingCech.totalOn (qcDirectImageSystem f U)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K :=
  AlternatingCech.totalOnPostcompObjIso (Ψ := qcDirectImageSystem f U) (qcCechSystem U)
    (qcPushforward f) (AlternatingCech.isUpperFamily_nonemptyFamily ι) rfl K

include hUf in
/-- **Finiteness.** The direct image of the Čech resolution of a bounded complex with coherent
homology has coherent homology. -/
theorem coherent_homology_map_cechFunctor [IsProper f] [IsLocallyNoetherian Y]
    (hU : ⨆ i, U i = ⊤) {a b : ℤ} (K : CochainComplex (qcProp X).FullSubcategory ℤ)
    [K.IsGE a] [K.IsLE b] (hK : ∀ p, coherent (K.homology p).obj) (n : ℤ) :
    coherent ((((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj
      ((cechFunctor U).obj K)).homology n).obj :=
  AlternatingCech.prop_homology_of_iso_totalOn (qcDirectImageSystem f U)
    (P := fun M : (qcProp Y).FullSubcategory ↦ coherent M.obj)
    (fun e h ↦ coherent.prop_of_iso ((qcProp Y).ι.mapIso e) h)
    coherent_of_isZero coherent_of_exact_qc
    (fun _ hs ↦ preservesHomology_valueAt_qcDirectImageSystem f U hUf
      (AlternatingCech.mem_nonemptyFamily.1 hs))
    (a := a) (b := b) K (fun p q ↦ coherent_homology_qcDirectImageSystem f U hUf hU _ (hK p) q)
    (mapCechFunctorIso f U K) n (Iso.refl _)

include hUf in
/-- **Amplitude.** The direct image of the Čech resolution of a complex with homology in degrees
`[a, b]` has homology in degrees `[a, b + card ι)`. -/
theorem isZero_homology_map_cechFunctor {a b : ℤ}
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) [K.IsGE a] [K.IsLE b] {n : ℤ}
    (hn : n < a ∨ b + Fintype.card ι ≤ n) :
    IsZero ((((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj
      ((cechFunctor U).obj K)).homology n) :=
  AlternatingCech.isZero_homology_of_iso_totalOn (qcDirectImageSystem f U)
    (fun _ hs ↦ preservesHomology_valueAt_qcDirectImageSystem f U hUf
      (AlternatingCech.mem_nonemptyFamily.1 hs)) K (mapCechFunctorIso f U K) hn (Iso.refl _)

include hUf in
/-- The homology, taken among all modules, of the direct image is finitely presented. -/
theorem isFinitePresentation_homology_map_cechFunctor [IsProper f] [IsLocallyNoetherian Y]
    (hU : ⨆ i, U i = ⊤) {a b : ℤ} (K : CochainComplex (qcProp X).FullSubcategory ℤ)
    [K.IsGE a] [K.IsLE b] (hK : ∀ p, coherent (K.homology p).obj) (n : ℤ) :
    SheafOfModules.IsFinitePresentation.{u} (R := Y.ringCatSheaf)
      ((((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj
        (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj
          ((cechFunctor U).obj K))).homology n) :=
  isFinitePresentation_of_coherent (coherent.prop_of_iso
    ((((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj
      ((cechFunctor U).obj K)).sc n |>.mapHomologyIso (qcProp Y).ι).symm
    (coherent_homology_map_cechFunctor f U hUf hU (a := a) (b := b) K hK n))

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
