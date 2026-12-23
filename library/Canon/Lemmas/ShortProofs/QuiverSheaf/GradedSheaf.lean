/-
The sheaf on a projective spectrum of a graded algebra over the coordinate ring.
-/
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The sheaf of rings of a graded algebra on a projective spectrum

For a graded ring `𝒜` of a commutative ring `S` and an algebra `B` over it, not necessarily
commutative, with parts `ℬ m`, the sections over an open set are the functions with values in the
localisations of `B` at the points that are locally fractions `b / t` of one degree.

## Main definitions

* `ShortProofs.QuiverSheaf.gradedSheaf`: the sheaf of rings.
* `ShortProofs.QuiverSheaf.gradedUnit`: the map from the structure sheaf.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TopCat

namespace ShortProofs.QuiverSheaf

variable {S : Type u} {σ : Type*} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {B : Type u} [Ring B] [Algebra S B] (ℬ : ℕ → AddSubgroup B)

/-- The parts `ℬ` make the algebra graded over `𝒜`; only the annihilator of a homogeneous element
need be homogeneous, in place of independence of the parts. -/
structure IsGradedAlgebra : Prop where
  /-- The unit has degree zero. -/
  one_mem : (1 : B) ∈ ℬ 0
  /-- Degrees add under multiplication. -/
  mul_mem : ∀ {i j a b}, a ∈ ℬ i → b ∈ ℬ j → a * b ∈ ℬ (i + j)
  /-- Degrees add under scalar multiplication. -/
  smul_mem : ∀ {i j} {s : S} {b}, s ∈ 𝒜 i → b ∈ ℬ j → s • b ∈ ℬ (i + j)
  /-- The parts of an annihilator of a homogeneous element annihilate it. -/
  proj_smul_eq_zero : ∀ (u : S) {i b}, b ∈ ℬ i → u • b = 0 →
    ∀ j, (DirectSum.decompose 𝒜 u j : S) • b = 0

variable {𝒜 ℬ}

/-- The denominators allowed at a point. -/
abbrev denominators (x : ProjectiveSpectrum 𝒜) : Submonoid S :=
  x.asHomogeneousIdeal.toIdeal.primeCompl

/-- The localisation of the algebra at a point. -/
abbrev Fibre (B : Type u) [Ring B] [Algebra S B] (x : ProjectiveSpectrum 𝒜) : Type u :=
  LocalizedModule (denominators x) B

variable (hB : IsGradedAlgebra 𝒜 ℬ)

/-- A function on an open set that is one fraction of elements of one degree. -/
def IsGlobalFraction (ℬ : ℕ → AddSubgroup B) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (s : ∀ x : U, Fibre B x.1) : Prop :=
  ∃ (i : ℕ) (b : B) (t : S) (_ : b ∈ ℬ i) (_ : t ∈ 𝒜 i)
    (h : ∀ x : U, t ∉ x.1.asHomogeneousIdeal.toIdeal),
      ∀ x : U, s x = LocalizedModule.mk b ⟨t, h x⟩

/-- The functions that are locally fractions. -/
def isLocallyFraction (ℬ : ℕ → AddSubgroup B) :
    LocalPredicate fun x : ProjectiveSpectrum.top 𝒜 => Fibre B x :=
  PrelocalPredicate.sheafify
    { pred := fun s => IsGlobalFraction ℬ s
      res := by
        rintro V U i s ⟨n, b, t, hb, ht, h, w⟩
        exact ⟨n, b, t, hb, ht, fun x => h (i x), fun x => w (i x)⟩ }

include hB in
/-- The fractions of one degree are closed under sums. -/
theorem isLocallyFraction_add {U : Opens (ProjectiveSpectrum.top 𝒜)}
    {s s' : ∀ x : U, Fibre B x.1} (hs : (isLocallyFraction ℬ).pred s)
    (hs' : (isLocallyFraction ℬ).pred s') : (isLocallyFraction ℬ).pred (s + s') := fun x => by
  obtain ⟨V, hV, iV, n, b, t, hb, ht, h, w⟩ := hs x
  obtain ⟨V', hV', iV', n', b', t', hb', ht', h', w'⟩ := hs' x
  refine ⟨V ⊓ V', ⟨hV, hV'⟩, Opens.infLELeft V V' ≫ iV, n + n', t' • b + t • b', t * t',
    add_mem (Nat.add_comm n' n ▸ hB.smul_mem ht' hb) (hB.smul_mem ht hb'),
    SetLike.mul_mem_graded ht ht',
    fun y => (denominators y.1).mul_mem (h ⟨y.1, y.2.1⟩)
      (h' ⟨y.1, y.2.2⟩), fun y => ?_⟩
  refine (congrArg₂ (· + ·) (w ⟨y.1, y.2.1⟩) (w' ⟨y.1, y.2.2⟩)).trans ?_
  exact LocalizedModule.mk_add_mk

include hB in
/-- The fractions of one degree are closed under products. -/
theorem isLocallyFraction_mul {U : Opens (ProjectiveSpectrum.top 𝒜)}
    {s s' : ∀ x : U, Fibre B x.1} (hs : (isLocallyFraction ℬ).pred s)
    (hs' : (isLocallyFraction ℬ).pred s') : (isLocallyFraction ℬ).pred (s * s') := fun x => by
  obtain ⟨V, hV, iV, n, b, t, hb, ht, h, w⟩ := hs x
  obtain ⟨V', hV', iV', n', b', t', hb', ht', h', w'⟩ := hs' x
  refine ⟨V ⊓ V', ⟨hV, hV'⟩, Opens.infLELeft V V' ≫ iV, n + n', b * b', t * t',
    hB.mul_mem hb hb', SetLike.mul_mem_graded ht ht',
    fun y => (denominators y.1).mul_mem (h ⟨y.1, y.2.1⟩)
      (h' ⟨y.1, y.2.2⟩), fun y => ?_⟩
  refine (congrArg₂ (· * ·) (w ⟨y.1, y.2.1⟩) (w' ⟨y.1, y.2.2⟩)).trans ?_
  exact LocalizedModule.mk_mul_mk

/-- The functions that are locally fractions form a subring. -/
def sectionsSubring (hB : IsGradedAlgebra 𝒜 ℬ) (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    Subring (∀ x : U, Fibre B x.1) where
  carrier := {s | (isLocallyFraction ℬ).pred s}
  zero_mem' x := ⟨U, x.2, 𝟙 _, 0, 0, 1, zero_mem _, SetLike.one_mem_graded _,
    fun y => (denominators y.1).one_mem,
    fun _ => (LocalizedModule.zero_mk _).symm⟩
  one_mem' x := ⟨U, x.2, 𝟙 _, 0, 1, 1, hB.one_mem, SetLike.one_mem_graded _,
    fun y => (denominators y.1).one_mem, fun _ => OreLocalization.one_def⟩
  add_mem' := isLocallyFraction_add hB
  mul_mem' := isLocallyFraction_mul hB
  neg_mem' {s} hs x := by
    obtain ⟨V, hV, iV, n, b, t, hb, ht, h, w⟩ := hs x
    exact ⟨V, hV, iV, n, -b, t, neg_mem hb, ht, h,
      fun y => (congrArg (-·) (w y)).trans LocalizedModule.mk_neg.symm⟩

/-- The restriction of a function that is locally a fraction is one. -/
theorem res_mem {U V : Opens (ProjectiveSpectrum.top 𝒜)} (i : V ⟶ U)
    {s : ∀ x : U, Fibre B x.1} (hs : s ∈ sectionsSubring hB U) :
    (fun x => s (i x)) ∈ sectionsSubring hB V :=
  (isLocallyFraction ℬ).res i s hs

/-- The presheaf of rings of the functions that are locally fractions. -/
def gradedPresheaf : Presheaf RingCat.{u} (ProjectiveSpectrum.top 𝒜) where
  obj U := RingCat.of (sectionsSubring hB (U.unop))
  map {U V} i := RingCat.ofHom
    { toFun := fun s => ⟨fun x => s.1 (i.unop x),
        res_mem hB i.unop s.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

set_option backward.isDefEq.respectTransparency.types false in
/-- The underlying presheaf of sets is the subsheaf of functions cut out by the predicate. -/
def gradedPresheafCompForget : gradedPresheaf hB ⋙ CategoryTheory.forget RingCat.{u} ≅
    (subsheafToTypes (isLocallyFraction ℬ)).1 :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by cat_disch)

set_option backward.isDefEq.respectTransparency.types false in
/-- **The sheaf of rings of a graded algebra.** -/
def gradedSheaf : TopCat.Sheaf RingCat.{u} (Proj 𝒜) :=
  ⟨gradedPresheaf hB, (Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget RingCat.{u}) _).2
    (Presheaf.isSheaf_of_iso (gradedPresheafCompForget hB).symm
      (subsheafToTypes (isLocallyFraction ℬ)).property)⟩

/-- The map from the homogeneous localisation at a point to the localisation of the algebra. -/
def fibreUnit (x : ProjectiveSpectrum 𝒜) :
    HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal →+* Fibre B x :=
  letI : Algebra (Localization (denominators x)) (Fibre B x) :=
    LocalizedModule.algebraOfIsLocalization (Localization (denominators x))
  (algebraMap (Localization (denominators x)) (Fibre B x)).comp (algebraMap _ _)

/-- A fraction goes to the same fraction times the unit. -/
theorem fibreUnit_mk (x : ProjectiveSpectrum 𝒜)
    (c : HomogeneousLocalization.NumDenSameDeg 𝒜 (denominators x)) :
    fibreUnit (B := B) x (.mk c) =
      LocalizedModule.mk (algebraMap S B c.num.1) ⟨c.den.1, c.den_mem⟩ :=
  LocalizedModule.algebraMap_mk c.num.1 ⟨c.den.1, c.den_mem⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- **The map from the structure sheaf**, which takes a fraction to the same fraction times the
unit. -/
def gradedUnit : (Proj 𝒜).ringCatSheaf ⟶ gradedSheaf hB :=
  ObjectProperty.homMk
    { app := fun U => RingCat.ofHom
        { toFun := fun s => ⟨fun x => fibreUnit x.1 (s.1 x), fun x => by
            obtain ⟨V, hV, iV, n, r, t, h, w⟩ := s.2 x
            refine ⟨V, hV, iV, n, algebraMap S B r.1, t, ?_, t.2, h,
              fun y => (congrArg (fibreUnit y.1) (w y)).trans (fibreUnit_mk y.1 _)⟩
            rw [Algebra.algebraMap_eq_smul_one]
            exact hB.smul_mem r.2 hB.one_mem⟩
          map_zero' := Subtype.ext (funext fun _ => map_zero _)
          map_one' := Subtype.ext (funext fun _ => map_one _)
          map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
          map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _) }
      naturality := fun _ _ _ => rfl }

end ShortProofs.QuiverSheaf

end
