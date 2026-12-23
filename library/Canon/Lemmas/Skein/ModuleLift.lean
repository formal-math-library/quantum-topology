import Canon.Skein.Module
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear maps out of the Kauffman bracket skein module

The skein module is the quotient of the free module on isotopy classes of framed links by the
skein relators.  A function on framed links with values in an `R`-module which is constant on
isotopy classes and satisfies the two skein relations therefore induces a linear map on the
skein module; the classes of framed links span the skein module, and linear maps out of it are
determined by their values on these classes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The isotopy class of a framed link. -/
def classOf (L : FramedLink I M) : LinkClass I M :=
  Quotient.mk (FramedLink.isotopySetoid I M) L

omit [IsManifold I ∞ M] in
/-- Every isotopy class is the class of a framed link. -/
theorem exists_classOf (c : LinkClass I M) : ∃ L : FramedLink I M, classOf L = c :=
  Quotient.exists_rep c

omit [IsManifold I ∞ M] in
/-- Isotopic framed links have the same isotopy class. -/
theorem classOf_eq_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    classOf L = classOf L' :=
  Quotient.sound (s := FramedLink.isotopySetoid I M) h

omit [IsManifold I ∞ M] in
/-- A function on framed links which takes the same value on any two framed links joined by an
isotopy of bands is constant on isotopy classes. -/
theorem _root_.Skein.FramedLink.IsotopicB.map_eq {α : Type*} {f : FramedLink I M → α}
    (hf : ∀ L L' : FramedLink I M, L.BandIsotopic L' → f L = f L') {L L' : FramedLink I M}
    (h : L.IsotopicB L') : f L = f L' := by
  induction h with
  | rel L L' h => exact hf L L' h
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

/-- The linear map on the free module on isotopy classes of framed links induced by a function on
framed links that is constant on isotopy classes. -/
def liftFree (f : FramedLink I M → N) (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L') :
    (LinkClass I M →₀ R) →ₗ[R] N :=
  Finsupp.lsum R fun c : LinkClass I M =>
    LinearMap.toSpanSingleton R N (Quotient.lift f (fun L L' h => hiso L L' h) c)

omit [IsManifold I ∞ M] in
/-- The induced map on the free module sends the generator of a framed link to the value of the
function. -/
theorem liftFree_single (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L') (L : FramedLink I M) (r : R) :
    liftFree R f hiso (Finsupp.single (classOf L) r) = r • f L := by
  unfold liftFree
  rw [Finsupp.lsum_single]
  rfl

/-- The skein relators, written with `classOf`. -/
theorem mem_skeinRelators {x : LinkClass I M →₀ R} :
    x ∈ skeinRelators o R A ↔
      (∃ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li ∧
        x = Finsupp.single (classOf Lp) 1 - (A : R) • Finsupp.single (classOf L0) 1 -
          ((A⁻¹ : Rˣ) : R) • Finsupp.single (classOf Li) 1) ∨
      ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
        x = Finsupp.single (classOf L') 1 +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            Finsupp.single (classOf L) 1 :=
  Iff.rfl

/-- The quotient map from the free module on isotopy classes of framed links onto the skein
module. -/
def ofFree : (LinkClass I M →₀ R) →ₗ[R] SkeinModule o R A :=
  (skeinSubmodule o R A).mkQ

/-- The quotient map onto the skein module is surjective. -/
theorem ofFree_surjective : Function.Surjective (ofFree o R A) :=
  Submodule.mkQ_surjective _

/-- The class of a framed link is the image of its generator of the free module. -/
theorem mk_eq_ofFree (L : FramedLink I M) :
    mk o R A L = ofFree o R A (Finsupp.single (classOf L) 1) :=
  rfl

/-- The quotient map kills the skein relators. -/
theorem ofFree_eq_zero {x : LinkClass I M →₀ R} (hx : x ∈ skeinRelators o R A) :
    ofFree o R A x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)

/-- **Universal property of the skein module.**  A function `f` on framed links with values in an
`R`-module which is constant on isotopy classes, satisfies `f L₊ = A • f L₀ + A⁻¹ • f L∞` for
every skein triple and `f (L ⊔ O) = -(A² + A⁻²) • f L` for every union with a trivial framed
knot, induces a linear map on the skein module. -/
def lift (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L)) :
    SkeinModule o R A →ₗ[R] N :=
  (skeinSubmodule o R A).liftQ (liftFree R f hiso) <| by
    rw [skeinSubmodule, Submodule.span_le]
    intro x hx
    rcases (mem_skeinRelators o R A).mp hx with ⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, liftFree_single, one_smul]
      rw [hskein Lp L0 Li h]
      abel
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, liftFree_single, one_smul]
      rw [htriv L L' h]
      abel

/-- The induced map sends the class of a framed link to the value of the function. -/
theorem lift_mk (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L))
    (L : FramedLink I M) : lift o R A f hiso hskein htriv (mk o R A L) = f L := by
  have h := liftFree_single R f hiso L 1
  rw [one_smul] at h
  exact h

/-- Isotopic framed links have the same class in the skein module. -/
theorem mk_eq_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    mk o R A L = mk o R A L' := by
  rw [mk_eq_ofFree, mk_eq_ofFree, classOf_eq_of_isotopic h]

/-- The skein relation in the skein module: `[L₊] = A [L₀] + A⁻¹ [L∞]` for a skein triple. -/
theorem mk_skeinTriple {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    mk o R A Lp = (A : R) • mk o R A L0 + ((A⁻¹ : Rˣ) : R) • mk o R A Li := by
  have hmem : Finsupp.single (classOf Lp) (1 : R) - (A : R) • Finsupp.single (classOf L0) 1 -
      ((A⁻¹ : Rˣ) : R) • Finsupp.single (classOf Li) 1 ∈ skeinRelators o R A :=
    (mem_skeinRelators o R A).mpr (Or.inl ⟨Lp, L0, Li, h, rfl⟩)
  have h0 := ofFree_eq_zero o R A hmem
  rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- The trivial component relation in the skein module: `[L ⊔ O] = -(A² + A⁻²) [L]`. -/
theorem mk_trivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    mk o R A L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o R A L) := by
  have hmem : Finsupp.single (classOf L') (1 : R) +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Finsupp.single (classOf L) 1 ∈
        skeinRelators o R A :=
    (mem_skeinRelators o R A).mpr (Or.inr ⟨L, L', h, rfl⟩)
  have h0 := ofFree_eq_zero o R A hmem
  rw [map_add, map_smul] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The classes of framed links span the skein module. -/
theorem span_range_mk : Submodule.span R (Set.range (mk o R A)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := ofFree_surjective o R A x
  induction y using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add y z hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | single c r =>
    obtain ⟨L, rfl⟩ := exists_classOf c
    have : ofFree o R A (Finsupp.single (classOf L) r) = r • mk o R A L := by
      rw [mk_eq_ofFree, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- Two linear maps out of the skein module which agree on the classes of all framed links are
equal. -/
theorem hom_ext {g g' : SkeinModule o R A →ₗ[R] N} (h : ∀ L, g (mk o R A L) = g' (mk o R A L)) :
    g = g' := by
  apply LinearMap.ext_on_range (span_range_mk o R A)
  exact h

/-- Induction principle for the skein module: a property which holds for the classes of framed
links and is stable under sums and scalar multiples holds for every element. -/
theorem induction_on [T2Space M] {p : SkeinModule o R A → Prop} (x : SkeinModule o R A)
    (hmk : ∀ L, p (mk o R A L)) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (r : R) x, p x → p (r • x)) : p x := by
  have hx : x ∈ Submodule.span R (Set.range (mk o R A)) := by
    rw [span_range_mk]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, rfl⟩ := hy
    exact hmk L
  | zero =>
    have := hsmul 0 (mk o R A ∅) (hmk ∅)
    rwa [zero_smul] at this
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul r y _ hy => exact hsmul r y hy

end SkeinModule

end Skein
