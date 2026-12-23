import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Constant
import Canon.Lemmas.ComplementaryLemmas.EtalePoint.LocalSite
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Basic
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Sheaves that are constructible with respect to one stratum

If a connected scheme is its only stratum, the `(T, L)`-constructible sheaves are the locally
constant sheaves with constituents in `L`. Over a separably closed field, with the constant sheaf of
a field `k` in `L`, these are the constant sheaves of finite-dimensional spaces.

## Main definitions

* `RefinedNotions.StratifiedComplexes.oneStratum`
* `RefinedNotions.StratifiedComplexes.pointDatum`

## Main results

* `RefinedNotions.StratifiedComplexes.isConstructible_oneStratum_iff`
* `RefinedNotions.StratifiedComplexes.isConstructible_pointDatum_iff`
* `RefinedNotions.StratifiedComplexes.isConstructible_pointDatum_const_iff`
-/

universe u v u' v'

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme
open ComplementaryLemmas.AdicSheaves (isLocallyConstantFinite_constantSheaf exists_isEtaleInverseImage_id)

noncomputable section

namespace RefinedNotions.StratifiedComplexes

section oneStratum

variable {R : Type u} [CommRing R] {X S : Scheme.{u}}

/-- A connected smooth scheme as its only stratum. -/
def oneStratum (s : X ⟶ S) [Smooth s] [ConnectedSpace X] {ι : Type} [Finite ι]
    (L : ι → Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (hL : ∀ l, (L l).IsLocallyConstantFinite)
    (hs : ∀ l, Simple (C := ObjectProperty.FullSubcategory
      fun G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R) => G.IsLocallyConstantFinite)
        ⟨L l, hL l⟩) : EtaleConstructibilityPair R s where
  ι := Unit
  finite := inferInstance
  stratum _ := X
  incl _ := 𝟙 X
  isImmersion _ := inferInstance
  pairwise_disjoint s t h := (h (Subsingleton.elim s t)).elim
  iUnion_eq := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), x, rfl⟩
  smooth _ := inferInstance
  connected _ := inferInstance
  frontier _ := ⟨Set.univ, by simp [Set.iUnion_const]⟩
  L _ := ι
  finite_L _ := inferInstance
  sheaf _ := L
  isLocallyConstant _ := hL
  simple _ := hs

/-- If the scheme is its only stratum, the constructible sheaves are the locally constant sheaves
with the given constituents. -/
theorem isConstructible_oneStratum_iff {s : X ⟶ S} [Smooth s] [ConnectedSpace X] {ι : Type}
    [Finite ι] {L : ι → Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} {hL hs}
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} :
    (oneStratum s L hL hs).IsConstructible F ↔ F.IsLocallyConstantFinite ∧
      ObjectProperty.IsIteratedExtension (fun G => ∃ l, Nonempty (G ≅ L l)) F := by
  obtain ⟨η, hη⟩ := exists_isEtaleInverseImage_id F
  refine ⟨fun h => ?_, fun h _ => ⟨F, η, hη, h⟩⟩
  obtain ⟨G, θ, hθ, h₁, h₂⟩ := h ()
  obtain ⟨e⟩ := nonempty_iso_of_isEtaleInverseImage hη hθ
  exact ⟨isLocallyConstantFinite_of_iso e h₁, isIteratedExtension_of_iso e.symm h₂⟩

end oneStratum

/-- Sheaves that agree over a terminal object are isomorphic. -/
theorem nonempty_iso_of_over_iso {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A : Type u'} [Category.{v'} A] {F G : Sheaf J A} {T : C} (hT : IsTerminal T)
    (e : F.over T ≅ G.over T) : Nonempty (F ≅ G) :=
  ⟨(fullyFaithfulSheafToPresheaf J A).preimageIso <| NatIso.ofComponents
    (fun U => ((sheafToPresheaf _ _).mapIso e).app (op (Over.mk (hT.from U.unop))))
      fun {U V} f => e.hom.hom.naturality (Over.homMk f.unop (hT.hom_ext _ _) :
        Over.mk (hT.from V.unop) ⟶ Over.mk (hT.from U.unop)).op⟩

/-- The constant sheaf of a finite-dimensional space is an iterated extension of that of the
field. -/
theorem isIteratedExtension_constantSheaf {k : Type u} [Field k] (X : Scheme.{u})
    (M : ModuleCat.{u} k) [Module.Finite k M] : ObjectProperty.IsIteratedExtension
      (fun G => ∃ _ : Unit, Nonempty (G ≅ (constantSheaf X.smallEtaleTopology _).obj (.of k k)))
        ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} k)).obj M) := by
  let c := constantSheaf X.smallEtaleTopology (ModuleCat.{u} k)
  induction h : Module.finrank k M generalizing M with
  | zero =>
    have := Module.finrank_zero_iff.1 h
    exact .zero (c.map_isZero (ModuleCat.isZero_of_subsingleton M))
  | succ n ih =>
    let N : ModuleCat.{u} k := .of k (ULift (Fin n) → k)
    have hN : Module.finrank k N = n := by simp [N]
    obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := k) (M := M)
      (M' := N × ModuleCat.of k k) (by rw [Module.finrank_prod, hN, h]; simp)
    let S : ShortComplex (ModuleCat.{u} k) :=
      .mk biprod.inl (biprod.snd : N ⊞ .of k k ⟶ _) (by simp)
    exact isIteratedExtension_of_iso
      (c.mapIso (ModuleCat.biprodIsoProd _ _ ≪≫ e.symm.toModuleIso)) (.extension (S.map c)
        ((ShortComplex.Splitting.ofHasBinaryBiproduct N (.of k k)).map c).shortExact (ih N hN)
          ⟨(), ⟨Iso.refl _⟩⟩)

section point

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

instance : (Spec (.of Ω)).smallEtaleTopology.IsLocalSite :=
  ComplementaryLemmas.EtalePoint.isLocalSite (Iso.refl _)

/-- The constant sheaves on the spectrum of a separably closed field. -/
abbrev const (k : Type u) [CommRing k] :
    ModuleCat.{u} k ⥤ Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} k) :=
  constantSheaf _ _

section ring

variable {k : Type u} [CommRing k]

instance : (const Ω k).Full := GrothendieckTopology.IsLocalSite.full_constantSheaf.{u} _ _

instance : (const Ω k).Faithful := GrothendieckTopology.IsLocalSite.faithful_constantSheaf.{u} _ _

/-- Over a separably closed field the locally constant sheaves are constant. -/
theorem isLocallyConstantFinite_point_iff
    {F : Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} k)} : F.IsLocallyConstantFinite ↔
      ∃ M : ModuleCat.{u} k, Module.Finite k M ∧ Nonempty (F ≅ (const Ω k).obj M) := by
  refine ⟨fun h => ?_, fun ⟨M, _, ⟨e⟩⟩ =>
    isLocallyConstantFinite_of_iso e (isLocallyConstantFinite_constantSheaf _ M)⟩
  obtain ⟨A, hA, h⟩ := h (⊤_ _)
  obtain ⟨M, hM, ⟨e⟩⟩ := h (𝟙 _) (GrothendieckTopology.IsLocalSite.from_terminal_mem_of_mem _ _ hA)
  exact ⟨M, hM, nonempty_iso_of_over_iso terminalIsTerminal e⟩

end ring

variable (k : Type u) [Field k]

/-- The locally constant sheaves as the constant sheaves of finite-dimensional spaces. -/
abbrev finConst : FGModuleCat.{u} k ⥤ ObjectProperty.FullSubcategory
    fun G : Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} k) =>
      G.IsLocallyConstantFinite :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ const Ω k) fun M =>
    isLocallyConstantFinite_constantSheaf (R := k) _ M.obj

instance : (finConst Ω k).IsEquivalence where
  essSurj := ⟨fun F => by
    obtain ⟨M, hM, ⟨e⟩⟩ := (isLocallyConstantFinite_point_iff Ω).1 F.property
    exact ⟨⟨M, hM⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩

/-- Over a separably closed field the constant sheaf of a field is irreducible. -/
theorem simple_finConst : Simple ((finConst Ω k).obj (FGModuleCat.of k k)) := by
  have : Simple ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj (FGModuleCat.of k k)) :=
    inferInstanceAs (Simple (ModuleCat.of k k))
  have := Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))
    (FGModuleCat.of k k)
  exact simple_obj _ _

/-- The spectrum of a separably closed field as its only stratum, with the constant sheaf of a
field. -/
def pointDatum : EtaleConstructibilityPair k (𝟙 (Spec (.of Ω))) :=
  oneStratum _ (fun _ : Unit => (const Ω k).obj (.of k k))
    (fun _ => isLocallyConstantFinite_constantSheaf (R := k) _ (.of k k))
      fun _ => simple_finConst Ω k

variable {k}

/-- The constructible sheaves on the spectrum of a separably closed field are the constant sheaves
of finite-dimensional spaces. -/
theorem isConstructible_pointDatum_iff
    {F : Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} k)} :
    (pointDatum Ω k).IsConstructible F ↔
      ∃ M : ModuleCat.{u} k, Module.Finite k M ∧ Nonempty (F ≅ (const Ω k).obj M) := by
  refine isConstructible_oneStratum_iff.trans ⟨fun h => (isLocallyConstantFinite_point_iff Ω).1 h.1,
    fun h => ⟨(isLocallyConstantFinite_point_iff Ω).2 h, ?_⟩⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := h
  exact isIteratedExtension_of_iso e.symm (isIteratedExtension_constantSheaf _ M)

/-- The constant sheaf of an infinite-dimensional space is not constructible. -/
theorem isConstructible_pointDatum_const_iff {M : ModuleCat.{u} k} :
    (pointDatum Ω k).IsConstructible ((const Ω k).obj M) ↔ Module.Finite k M := by
  refine (isConstructible_pointDatum_iff Ω).trans
    ⟨fun ⟨N, _, ⟨e⟩⟩ => ?_, fun h => ⟨M, h, ⟨Iso.refl _⟩⟩⟩
  exact Module.Finite.equiv ((const Ω k).preimageIso e).symm.toLinearEquiv

end point

end RefinedNotions.StratifiedComplexes
