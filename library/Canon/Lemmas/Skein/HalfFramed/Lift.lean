/-
Linear maps out of the Kauffman bracket skein module with half-integer framings.
-/
import Canon.Skein.HalfFramed
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear maps out of the skein module with half-integer framings

The skein module with half-integer framings is the quotient of the free module on the ambient
isotopy classes of links of annuli and Möbius bands by its relators.  A function on such links
with values in an `R`-module which is constant on ambient isotopy classes and satisfies the three
relations therefore induces a linear map on the skein module; the classes of the links span the
skein module, and linear maps out of it are determined by their values on these classes.

## Main definitions and results

* `Skein.HalfSkeinModule.coe_crossingUnit`, `Skein.HalfSkeinModule.coe_inv_crossingUnit`: the
  parameter `A = -Ā²` and its inverse.
* `Skein.HalfSkeinModule.lift`: the linear map induced by a function on links;
  `Skein.HalfSkeinModule.lift_mk`.
* `Skein.HalfSkeinModule.mk_eq_of_ambientIsotopic`, `Skein.HalfSkeinModule.mk_skeinTriple`,
  `Skein.HalfSkeinModule.mk_halfTwist`, `Skein.HalfSkeinModule.mk_trivialKnot`: the relations
  of the module.
* `Skein.HalfSkeinModule.span_range_mk`, `Skein.HalfSkeinModule.hom_ext`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace HalfSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- The value of the parameter of the crossing relation: `A = -Ā²`. -/
theorem coe_crossingUnit {R : Type*} [CommRing R] (Ab : Rˣ) :
    ((crossingUnit Ab : Rˣ) : R) = -((Ab : R) * (Ab : R)) :=
  rfl

/-- The inverse of the parameter of the crossing relation: `A⁻¹ = -Ā⁻²`. -/
theorem coe_inv_crossingUnit {R : Type*} [CommRing R] (Ab : Rˣ) :
    (((crossingUnit Ab)⁻¹ : Rˣ) : R) = -(((Ab⁻¹ : Rˣ) : R) * ((Ab⁻¹ : Rˣ) : R)) := by
  rw [crossingUnit, inv_neg, mul_inv]
  rfl

namespace Link

/-- Links with half-integer framings with the same underlying subset are equal. -/
theorem ext {L L' : Link I M} (h : (L : Set M) = L') : L = L' :=
  SetLike.coe_injective h

/-- A link with half-integer framings is swept out by a family of pairwise disjoint embedded
annuli and Möbius bands. -/
theorem exists_bands (L : Link I M) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsTwistedBandFamily I b ∧ (L : Set M) = bandSet b :=
  L.2

/-- The subset swept out by a family of pairwise disjoint embedded annuli and Möbius bands is
the underlying subset of a link with half-integer framings. -/
theorem exists_coe_eq_bandSet {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandFamily I b) :
    ∃ L : Link I M, (L : Set M) = bandSet b :=
  ⟨⟨bandSet b, n, b, hb, rfl⟩, rfl⟩

/-- The empty link has no points. -/
@[simp]
theorem coe_empty : ((∅ : Link I M) : Set M) = ∅ :=
  rfl

/-- Every ambient isotopy class is the class of a link. -/
theorem exists_classOf (c : LinkClass I M) : ∃ L : Link I M, classOf L = c :=
  Quotient.exists_rep c

/-- Ambient isotopic links have the same class. -/
theorem classOf_eq_of_ambientIsotopic {L L' : Link I M}
    (h : AmbientIsotopic I (L : Set M) (L' : Set M)) : classOf L = classOf L' :=
  Quotient.sound (s := Link.isotopySetoid I M) h

/-- Links with the same class are ambient isotopic. -/
theorem ambientIsotopic_of_classOf_eq {L L' : Link I M} (h : classOf L = classOf L') :
    AmbientIsotopic I (L : Set M) (L' : Set M) :=
  Quotient.exact (s := Link.isotopySetoid I M) h

end Link

open Link

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (Ab : Rˣ)
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The linear map on the free module on ambient isotopy classes of links with half-integer
framings induced by a function on such links that is constant on ambient isotopy classes. -/
def liftFree (f : Link I M → N)
    (hiso : ∀ L L' : Link I M, AmbientIsotopic I (L : Set M) (L' : Set M) →
      f L = f L') :
    (LinkClass I M →₀ R) →ₗ[R] N :=
  Finsupp.lsum R fun c : LinkClass I M =>
    LinearMap.toSpanSingleton R N (Quotient.lift f (fun L L' h => hiso L L' h) c)

/-- The induced map on the free module sends the generator of a link to the value of the
function. -/
theorem liftFree_single (f : Link I M → N)
    (hiso : ∀ L L' : Link I M, AmbientIsotopic I (L : Set M) (L' : Set M) →
      f L = f L') (L : Link I M) (r : R) :
    liftFree R f hiso (Finsupp.single (classOf L) r) = r • f L := by
  unfold liftFree
  rw [Finsupp.lsum_single]
  rfl

/-- The relators of the skein module with half-integer framings, written with `classOf`. -/
theorem mem_relators {x : LinkClass I M →₀ R} :
    x ∈ relators o R Ab ↔
      ((∃ Lp L0 Li : Link I M, IsSkeinTriple o Lp L0 Li ∧
        x = Finsupp.single (classOf Lp) 1 -
          (crossingUnit Ab : R) • Finsupp.single (classOf L0) 1 -
          (((crossingUnit Ab)⁻¹ : Rˣ) : R) • Finsupp.single (classOf Li) 1) ∨
      ∃ L L' : Link I M, IsHalfTwist o L L' ∧
        x = Finsupp.single (classOf L') 1 -
          ((Ab : R) * (Ab : R) * (Ab : R)) • Finsupp.single (classOf L) 1) ∨
      ∃ T : Link I M, IsTrivialKnot o T ∧
        x = Finsupp.single (classOf T) 1 -
          (-((crossingUnit Ab : R) * (crossingUnit Ab : R)) -
            (((crossingUnit Ab)⁻¹ : Rˣ) : R) * (((crossingUnit Ab)⁻¹ : Rˣ) : R)) •
            Finsupp.single (classOf ∅) 1 :=
  Iff.rfl

/-- The quotient map from the free module on ambient isotopy classes of links onto the skein
module with half-integer framings. -/
def ofFree : (LinkClass I M →₀ R) →ₗ[R] HalfSkeinModule o R Ab :=
  (Submodule.span R (relators o R Ab)).mkQ

/-- The quotient map onto the skein module is surjective. -/
theorem ofFree_surjective : Function.Surjective (ofFree o R Ab) :=
  Submodule.mkQ_surjective _

/-- The class of a link is the image of its generator of the free module. -/
theorem mk_eq_ofFree (L : Link I M) :
    mk o R Ab L = ofFree o R Ab (Finsupp.single (classOf L) 1) :=
  rfl

/-- The quotient map kills the relators. -/
theorem ofFree_eq_zero {x : LinkClass I M →₀ R} (hx : x ∈ relators o R Ab) :
    ofFree o R Ab x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)

/-- **Universal property of the skein module with half-integer framings.**  A function `f` on
links of annuli and Möbius bands with values in an `R`-module which is constant on ambient
isotopy classes, satisfies `f L₊ = A • f L₀ + A⁻¹ • f L∞` for every skein triple, where
`A = -Ā²`, and `f L_{1/2} = Ā³ • f L` for every positive half twist, and takes the value
`(-A² - A⁻²) • f ∅` on every trivial framed knot, induces a linear map on the skein module. -/
def lift (f : Link I M → N)
    (hiso : ∀ L L' : Link I M, AmbientIsotopic I (L : Set M) (L' : Set M) →
      f L = f L')
    (hskein : ∀ Lp L0 Li : Link I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (crossingUnit Ab : R) • f L0 + (((crossingUnit Ab)⁻¹ : Rˣ) : R) • f Li)
    (htwist : ∀ L L' : Link I M, IsHalfTwist o L L' →
      f L' = ((Ab : R) * (Ab : R) * (Ab : R)) • f L)
    (htriv : ∀ T : Link I M, IsTrivialKnot o T →
      f T = (-((crossingUnit Ab : R) * (crossingUnit Ab : R)) -
        (((crossingUnit Ab)⁻¹ : Rˣ) : R) * (((crossingUnit Ab)⁻¹ : Rˣ) : R)) • f ∅) :
    HalfSkeinModule o R Ab →ₗ[R] N :=
  (Submodule.span R (relators o R Ab)).liftQ (liftFree R f hiso) <| by
    rw [Submodule.span_le]
    intro x hx
    rcases (mem_relators o R Ab).mp hx with
      (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩) | ⟨T, h, rfl⟩
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, liftFree_single, one_smul]
      rw [hskein Lp L0 Li h]
      abel
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, liftFree_single, one_smul]
      rw [htwist L L' h]
      abel
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, liftFree_single, one_smul]
      rw [htriv T h]
      abel

/-- The induced map sends the class of a link to the value of the function. -/
theorem lift_mk (f : Link I M → N)
    (hiso : ∀ L L' : Link I M, AmbientIsotopic I (L : Set M) (L' : Set M) →
      f L = f L')
    (hskein : ∀ Lp L0 Li : Link I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (crossingUnit Ab : R) • f L0 + (((crossingUnit Ab)⁻¹ : Rˣ) : R) • f Li)
    (htwist : ∀ L L' : Link I M, IsHalfTwist o L L' →
      f L' = ((Ab : R) * (Ab : R) * (Ab : R)) • f L)
    (htriv : ∀ T : Link I M, IsTrivialKnot o T →
      f T = (-((crossingUnit Ab : R) * (crossingUnit Ab : R)) -
        (((crossingUnit Ab)⁻¹ : Rˣ) : R) * (((crossingUnit Ab)⁻¹ : Rˣ) : R)) • f ∅)
    (L : Link I M) :
    lift o R Ab f hiso hskein htwist htriv (mk o R Ab L) = f L := by
  have h := liftFree_single R f hiso L 1
  rw [one_smul] at h
  exact h

/-- Ambient isotopic links have the same class in the skein module. -/
theorem mk_eq_of_ambientIsotopic {L L' : Link I M}
    (h : AmbientIsotopic I (L : Set M) (L' : Set M)) : mk o R Ab L = mk o R Ab L' := by
  rw [mk_eq_ofFree, mk_eq_ofFree, classOf_eq_of_ambientIsotopic h]

/-- The crossing relation in the skein module: `[L₊] = A [L₀] + A⁻¹ [L∞]` for a skein triple,
with `A = -Ā²`. -/
theorem mk_skeinTriple {Lp L0 Li : Link I M} (h : IsSkeinTriple o Lp L0 Li) :
    mk o R Ab Lp = (crossingUnit Ab : R) • mk o R Ab L0 +
      (((crossingUnit Ab)⁻¹ : Rˣ) : R) • mk o R Ab Li := by
  have hmem : Finsupp.single (classOf Lp) (1 : R) -
      (crossingUnit Ab : R) • Finsupp.single (classOf L0) 1 -
      (((crossingUnit Ab)⁻¹ : Rˣ) : R) • Finsupp.single (classOf Li) 1 ∈
        relators o R Ab :=
    (mem_relators o R Ab).mpr (Or.inl (Or.inl ⟨Lp, L0, Li, h, rfl⟩))
  have h0 := ofFree_eq_zero o R Ab hmem
  rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- The half-twist relation in the skein module: `[L_{1/2}] = Ā³ [L]` for a positive half twist
of a band. -/
theorem mk_halfTwist {L L' : Link I M} (h : IsHalfTwist o L L') :
    mk o R Ab L' = ((Ab : R) * (Ab : R) * (Ab : R)) • mk o R Ab L := by
  have hmem : Finsupp.single (classOf L') (1 : R) -
      ((Ab : R) * (Ab : R) * (Ab : R)) • Finsupp.single (classOf L) 1 ∈
        relators o R Ab :=
    (mem_relators o R Ab).mpr (Or.inl (Or.inr ⟨L, L', h, rfl⟩))
  have h0 := ofFree_eq_zero o R Ab hmem
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- The value of a trivial framed knot in the skein module: `[T₁] = (-A² - A⁻²) [∅]`, with
`A = -Ā²`. -/
theorem mk_trivialKnot {T : Link I M} (h : IsTrivialKnot o T) :
    mk o R Ab T = (-((crossingUnit Ab : R) * (crossingUnit Ab : R)) -
      (((crossingUnit Ab)⁻¹ : Rˣ) : R) * (((crossingUnit Ab)⁻¹ : Rˣ) : R)) • mk o R Ab ∅ := by
  have hmem : Finsupp.single (classOf T) (1 : R) -
      (-((crossingUnit Ab : R) * (crossingUnit Ab : R)) -
        (((crossingUnit Ab)⁻¹ : Rˣ) : R) * (((crossingUnit Ab)⁻¹ : Rˣ) : R)) •
        Finsupp.single (classOf (∅ : Link I M)) 1 ∈ relators o R Ab :=
    (mem_relators o R Ab).mpr (Or.inr ⟨T, h, rfl⟩)
  have h0 := ofFree_eq_zero o R Ab hmem
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- The classes of the links span the skein module with half-integer framings. -/
theorem span_range_mk : Submodule.span R (Set.range (mk o R Ab)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := ofFree_surjective o R Ab x
  induction y using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add y z hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | single c r =>
    obtain ⟨L, rfl⟩ := exists_classOf c
    have : ofFree o R Ab (Finsupp.single (classOf L) r) = r • mk o R Ab L := by
      rw [mk_eq_ofFree, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- Two linear maps out of the skein module with half-integer framings which agree on the
classes of all links are equal. -/
theorem hom_ext {g g' : HalfSkeinModule o R Ab →ₗ[R] N}
    (h : ∀ L, g (mk o R Ab L) = g' (mk o R Ab L)) : g = g' := by
  apply LinearMap.ext_on_range (span_range_mk o R Ab)
  exact h

end HalfSkeinModule

end Skein
