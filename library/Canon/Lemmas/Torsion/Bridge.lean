/-
Linear algebra behind the torsion of a based chain complex: cycles and homology in terms of linear
maps, determinants in exact sequences, juxtaposed bases.
-/
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Canon.Lemmas.Torsion.Bridge.Basic

/-!
# Linear algebra for the torsion of a chain complex

The facts collected here rest on Mathlib alone.

* Cycles and homology of a chain complex of modules in terms of the linear maps `(C.d i j).hom`.
* The determinant is multiplicative along a short exact sequence.
* Bases obtained by juxtaposing a basis of a kernel with lifts of a basis of the range.
* The alternating product of the determinants of a chain endomorphism equals that of the maps
  induced on homology.
* Homology bases read off from bases of the chain spaces adapted to the differential.
-/

/-!
## Cycles and homology of a chain complex of modules, in terms of linear maps

For `C : ChainComplex (ModuleCat R) ℕ` Mathlib gives abstract objects `C.cycles i` and
`C.homology i` with maps `C.iCycles i : C.cycles i ⟶ C.X i` and
`C.homologyπ i : C.cycles i ⟶ C.homology i`. The lemmas below say what these are in terms of the
linear maps `(C.d i j).hom`: the first is injective with range the kernel of the differential, the
second is surjective and kills exactly the cycles that are boundaries.
-/

section Bridge

open CategoryTheory

namespace Torsion

universe u v

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℕ)

/-- The projection of the cycles onto the homology is surjective. -/
theorem homologyπ_surjective (i : ℕ) : Function.Surjective (C.homologyπ i).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- Cycles are killed by every differential. -/
theorem d_iCycles_apply (i j : ℕ) (y : C.cycles i) :
    (C.d i j).hom ((C.iCycles i).hom y) = 0 := by
  have h := C.iCycles_d i j
  exact congrArg (fun f => f.hom y) h

/-- A chain of degree `i + 1` killed by the differential is the image of a cycle. -/
theorem exists_cycle_of_d_eq_zero (i : ℕ) (x : C.X (i + 1))
    (hx : (C.d (i + 1) i).hom x = 0) : ∃ y : C.cycles (i + 1), (C.iCycles (i + 1)).hom y = x := by
  let k : ModuleCat.of R (LinearMap.ker (C.d (i + 1) i).hom) ⟶ C.X (i + 1) :=
    ModuleCat.ofHom (LinearMap.ker (C.d (i + 1) i).hom).subtype
  have hk : k ≫ C.d (i + 1) i = 0 := by
    ext ⟨y, hy⟩
    simpa [k] using hy
  refine ⟨(C.liftCycles k i (ChainComplex.next_nat_succ i) hk).hom ⟨x, hx⟩, ?_⟩
  have h := C.liftCycles_i k i (ChainComplex.next_nat_succ i) hk
  exact congrArg (fun f => f.hom ⟨x, hx⟩) h

/-- Every chain of degree `0` is the image of a cycle. -/
theorem exists_cycle_zero (x : C.X 0) : ∃ y : C.cycles 0, (C.iCycles 0).hom y = x := by
  let k : C.X 0 ⟶ C.X 0 := 𝟙 _
  have hk : k ≫ C.d 0 0 = 0 := by
    rw [C.shape 0 0 (by simp)]
    simp
  refine ⟨(C.liftCycles k 0 ChainComplex.next_nat_zero hk).hom x, ?_⟩
  have h := C.liftCycles_i k 0 ChainComplex.next_nat_zero hk
  exact congrArg (fun f => f.hom x) h

/-- The range of the inclusion of the cycles of degree `i + 1` is the kernel of the
differential. -/
theorem range_iCycles_succ (i : ℕ) :
    LinearMap.range (C.iCycles (i + 1)).hom = LinearMap.ker (C.d (i + 1) i).hom := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact d_iCycles_apply C (i + 1) i y
  · intro x hx
    obtain ⟨y, rfl⟩ := exists_cycle_of_d_eq_zero C i x hx
    exact ⟨y, rfl⟩

/-- In degree `0` every chain is a cycle. -/
theorem range_iCycles_zero : LinearMap.range (C.iCycles 0).hom = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := exists_cycle_zero C x
  exact ⟨y, rfl⟩

/-- The homology of an acyclic complex of modules is zero. -/
theorem subsingleton_homology_of_acyclic (hC : C.Acyclic) (i : ℕ) :
    Subsingleton (C.homology i) :=
  ModuleCat.subsingleton_of_isZero ((C.exactAt_iff_isZero_homology i).1 (hC i))

/-- A complex of modules whose homology is zero is acyclic. -/
theorem acyclic_of_subsingleton_homology (h : ∀ i, Subsingleton (C.homology i)) : C.Acyclic :=
  fun i => (C.exactAt_iff_isZero_homology i).2
    (@ModuleCat.isZero_of_subsingleton _ _ (C.homology i) (h i))

/-- A complex of modules whose homology modules have empty bases is acyclic. -/
theorem acyclic_of_basis (h : ∀ i, Module.Basis (Fin 0) R (C.homology i)) : C.Acyclic :=
  acyclic_of_subsingleton_homology C fun i => (h i).repr.injective.subsingleton

/-- Two families of empty bases of the homology of a complex are equal. -/
theorem emptyBasis_eq (h h' : ∀ i, Module.Basis (Fin 0) R (C.homology i)) : h = h' := by
  funext i
  exact Module.Basis.eq_of_apply_eq fun j => j.elim0

variable {C} {C' : ChainComplex (ModuleCat.{v} R) ℕ} (f : C ⟶ C')

/-- A chain map commutes with the differentials. -/
theorem d_f_apply (i j : ℕ) (x : C.X i) :
    (C'.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) := by
  have h := f.comm i j
  exact congrArg (fun φ => φ.hom x) h

/-- A chain map commutes with the inclusions of the cycles. -/
theorem iCycles_cyclesMap_apply (i : ℕ) (y : C.cycles i) :
    (C'.iCycles i).hom ((HomologicalComplex.cyclesMap f i).hom y) =
      (f.f i).hom ((C.iCycles i).hom y) := by
  have h := HomologicalComplex.cyclesMap_i f i
  exact congrArg (fun φ => φ.hom y) h

/-- A chain map commutes with the projections of the cycles to the homology. -/
theorem homologyπ_cyclesMap_apply (i : ℕ) (y : C.cycles i) :
    (C'.homologyπ i).hom ((HomologicalComplex.cyclesMap f i).hom y) =
      (HomologicalComplex.homologyMap f i).hom ((C.homologyπ i).hom y) := by
  have h := HomologicalComplex.homologyπ_naturality f i
  exact (congrArg (fun φ => φ.hom y) h).symm

end Torsion

end Bridge

/-!
## Determinants in short exact sequences

If `0 → K → V → Q → 0` is a short exact sequence of finite-dimensional vector spaces and `T` is
an endomorphism of `V` that restricts to `TK` on `K` and induces `TQ` on `Q`, then
`det T = det TK * det TQ`.
-/

section ExactDet

namespace Torsion

variable {F : Type*} [Field F] {K V Q : Type*} [AddCommGroup K] [AddCommGroup V] [AddCommGroup Q]
  [Module F K] [Module F V] [Module F Q] [FiniteDimensional F V]

/-- The determinant is multiplicative along a short exact sequence `0 → K → V → Q → 0` with
compatible endomorphisms `TK`, `T`, `TQ`. -/
theorem det_eq_det_mul_det_of_exact (j : K →ₗ[F] V) (p : V →ₗ[F] Q)
    (hj : Function.Injective j) (hp : Function.Surjective p)
    (hex : LinearMap.range j = LinearMap.ker p)
    (TK : K →ₗ[F] K) (T : V →ₗ[F] V) (TQ : Q →ₗ[F] Q)
    (h1 : ∀ x, T (j x) = j (TK x)) (h2 : ∀ x, p (T x) = TQ (p x)) :
    LinearMap.det T = LinearMap.det TK * LinearMap.det TQ := by
  classical
  set W : Submodule F V := LinearMap.ker p with hW
  have he : W ≤ W.comap T := by
    intro x hx
    rw [Submodule.mem_comap, hW, LinearMap.mem_ker, h2, LinearMap.mem_ker.1 hx, map_zero]
  rw [LinearMap.det_eq_det_mul_det W T he]
  -- the sub-object
  let e₁ : K ≃ₗ[F] W := (LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _ hex)
  have he₁ : ∀ x, ((e₁ x : W) : V) = j x := fun x => rfl
  have hK : T.restrict he = (e₁ : K →ₗ[F] W) ∘ₗ TK ∘ₗ (e₁.symm : W →ₗ[F] K) := by
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := e₁.surjective w
    apply Subtype.ext
    simp only [LinearMap.coe_restrict_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.symm_apply_apply, he₁, h1]
  -- the quotient
  let e₂ : (V ⧸ W) ≃ₗ[F] Q := p.quotKerEquivOfSurjective hp
  have he₂ : ∀ x : V, e₂ (Submodule.Quotient.mk x) = p x := fun x => rfl
  have hQ : W.mapQ W T he = (e₂.symm : Q →ₗ[F] V ⧸ W) ∘ₗ TQ ∘ₗ (e₂ : (V ⧸ W) →ₗ[F] Q) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W y
    apply e₂.injective
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, he₂, Submodule.mapQ_apply, h2]
  rw [hK, hQ, LinearMap.det_conj, ← LinearMap.det_conj TQ e₂.symm]
  rfl

end Torsion

end ExactDet

/-!
## Juxtaposition of families of vectors

Let `f : V → W` be linear. A family `u` that is a basis of `ker f`, followed by a family `v`
whose image under `f` is a basis of `range f`, is a basis of `V`. The statements are given for
`Sum.elim` and for `Fin.append`, as linear independence and as spanning.
-/

section Juxtapose

namespace Torsion

variable {F : Type*} [Field F] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module F V] [Module F W]

/-- A basis of the kernel followed by lifts of a linearly independent family is linearly
independent. -/
theorem linearIndependent_sumElim_of_ker {ι₁ ι₂ : Type*} (f : V →ₗ[F] W) {u : ι₁ → V}
    {v : ι₂ → V} (hu : LinearIndependent F u)
    (hker : Submodule.span F (Set.range u) ≤ LinearMap.ker f)
    (hv : LinearIndependent F (fun j => f (v j))) :
    LinearIndependent F (Sum.elim u v) := by
  refine LinearIndependent.sum_type hu (LinearIndependent.of_comp f hv) ?_
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  have hfx : f x = 0 := hker hx₁
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx₂
  rw [Finsupp.sum, map_sum] at hfx
  simp only [map_smul] at hfx
  have hc : c = 0 :=
    linearIndependent_iff.1 hv c (by rw [Finsupp.linearCombination_apply, Finsupp.sum]; exact hfx)
  rw [hc]
  simp

/-- A spanning family of the kernel followed by lifts of a spanning family of the range spans
the whole space. -/
theorem span_sumElim_of_ker {ι₁ ι₂ : Type*} (f : V →ₗ[F] W) {u : ι₁ → V} {v : ι₂ → V}
    (hker : LinearMap.ker f ≤ Submodule.span F (Set.range u))
    (hv : LinearMap.range f ≤ Submodule.span F (Set.range (fun j => f (v j)))) :
    ⊤ ≤ Submodule.span F (Set.range (Sum.elim u v)) := by
  intro x _
  have hfx : f x ∈ Submodule.span F (Set.range (fun j => f (v j))) := hv ⟨x, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hfx
  set y : V := c.sum fun i a => a • v i with hy
  have hfy : f y = f x := by
    rw [hy, Finsupp.sum, map_sum]
    simp only [map_smul]
    exact hc
  have hxy : x - y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, hfy, sub_self]
  have h1 : x - y ∈ Submodule.span F (Set.range (Sum.elim u v)) := by
    refine Submodule.span_mono ?_ (hker hxy)
    rw [Set.Sum.elim_range]
    exact Set.subset_union_left
  have h2 : y ∈ Submodule.span F (Set.range (Sum.elim u v)) := by
    rw [hy]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨Sum.inr i, rfl⟩
  have := Submodule.add_mem _ h1 h2
  simpa using this

/-- Linear independence of `Fin.append u v` from that of `Sum.elim u v`. -/
theorem linearIndependent_finAppend {m n : ℕ} {u : Fin m → V} {v : Fin n → V}
    (h : LinearIndependent F (Sum.elim u v)) : LinearIndependent F (Fin.append u v) := by
  have : Fin.append u v = Sum.elim u v ∘ finSumFinEquiv.symm := by
    ext i
    cases i using Fin.addCases <;> simp
  rw [this]
  exact h.comp _ finSumFinEquiv.symm.injective

/-- The range of `Fin.append u v` is the range of `Sum.elim u v`. -/
theorem range_finAppend {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    Set.range (Fin.append u v) = Set.range (Sum.elim u v) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.addCases with
    | left i => exact ⟨Sum.inl i, by simp⟩
    | right i => exact ⟨Sum.inr i, by simp⟩
  · rintro ⟨i | i, rfl⟩
    · exact ⟨Fin.castAdd n i, by simp⟩
    · exact ⟨Fin.natAdd m i, by simp⟩

/-- The range of `Fin.append u v` is the union of the ranges. -/
theorem range_finAppend' {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    Set.range (Fin.append u v) = Set.range u ∪ Set.range v := by
  rw [range_finAppend, Set.Sum.elim_range]

end Torsion

end Juxtapose

/-!
## The alternating product of determinants of a chain endomorphism

For a chain endomorphism `T` of a bounded complex of finite-dimensional vector spaces whose
components are injective, the alternating product of the determinants of the components of `T`
equals the alternating product of the determinants of the maps induced on homology.
-/

section EulerDet

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ}

/-- A chain endomorphism preserves the boundaries. -/
theorem map_range_d_le (T : C ⟶ C) (i : ℕ) :
    ∀ x ∈ LinearMap.range (C.d (i + 1) i).hom,
      (T.f i).hom x ∈ LinearMap.range (C.d (i + 1) i).hom := by
  rintro _ ⟨y, rfl⟩
  refine ⟨(T.f (i + 1)).hom y, ?_⟩
  have h := T.comm (i + 1) i
  exact congrArg (fun f => f.hom y) h

/-- The determinant of the restriction of a chain endomorphism to the boundaries of degree `i`. -/
noncomputable def boundaryDet (T : C ⟶ C) (i : ℕ) : F :=
  LinearMap.det ((T.f i).hom.restrict (map_range_d_le T i))

variable [∀ i, Module.Finite F (C.X i)]

instance instFiniteCycles (i : ℕ) : Module.Finite F (C.cycles i) :=
  Module.Finite.of_injective (C.iCycles i).hom (iCycles_injective C i)

/-- The determinant of the map induced on cycles is the product of the determinant on boundaries
and the determinant of the map induced on homology. -/
theorem det_cyclesMap (T : C ⟶ C) (i : ℕ) :
    LinearMap.det (HomologicalComplex.cyclesMap T i).hom =
      boundaryDet T i * LinearMap.det (HomologicalComplex.homologyMap T i).hom := by
  have hle : LinearMap.range (C.d (i + 1) i).hom ≤ LinearMap.range (C.iCycles i).hom := by
    rintro _ ⟨y, rfl⟩
    have h := C.toCycles_i (i + 1) i
    exact ⟨(C.toCycles (i + 1) i).hom y, congrArg (fun f => f.hom y) h⟩
  let e := LinearEquiv.ofInjective (C.iCycles i).hom (iCycles_injective C i)
  let j : LinearMap.range (C.d (i + 1) i).hom →ₗ[F] C.cycles i :=
    (e.symm : _ →ₗ[F] _) ∘ₗ Submodule.inclusion hle
  have hj : ∀ x, (C.iCycles i).hom (j x) = x := by
    intro x
    have := e.apply_symm_apply (Submodule.inclusion hle x)
    exact congrArg Subtype.val this
  have hcm : ∀ y, (C.iCycles i).hom ((HomologicalComplex.cyclesMap T i).hom y) =
      (T.f i).hom ((C.iCycles i).hom y) := by
    intro y
    have h := HomologicalComplex.cyclesMap_i T i
    exact congrArg (fun f => f.hom y) h
  have hnat : ∀ y, (C.homologyπ i).hom ((HomologicalComplex.cyclesMap T i).hom y) =
      (HomologicalComplex.homologyMap T i).hom ((C.homologyπ i).hom y) := by
    intro y
    have h := HomologicalComplex.homologyπ_naturality T i
    exact (congrArg (fun f => f.hom y) h).symm
  refine det_eq_det_mul_det_of_exact j (C.homologyπ i).hom ?_ (homologyπ_surjective C i) ?_
    _ _ _ ?_ hnat
  · intro x y hxy
    apply Subtype.ext
    rw [← hj x, ← hj y, hxy]
  · ext y
    rw [LinearMap.mem_ker, homologyπ_eq_zero_iff]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hj]
      exact x.2
    · intro hy
      exact ⟨⟨_, hy⟩, iCycles_injective C i (hj _)⟩
  · intro x
    apply iCycles_injective C i
    rw [hcm, hj, hj]
    rfl

/-- The determinant of a chain endomorphism in degree `0`. -/
theorem det_f_zero (T : C ⟶ C) :
    LinearMap.det (T.f 0).hom =
      boundaryDet T 0 * LinearMap.det (HomologicalComplex.homologyMap T 0).hom := by
  rw [← det_cyclesMap]
  have hbij : Function.Bijective (C.iCycles 0).hom :=
    ⟨iCycles_injective C 0, fun x => exists_cycle_zero C x⟩
  let e := LinearEquiv.ofBijective (C.iCycles 0).hom hbij
  have : (T.f 0).hom = (e : _ →ₗ[F] _) ∘ₗ (HomologicalComplex.cyclesMap T 0).hom ∘ₗ
      (e.symm : _ →ₗ[F] _) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    have h := HomologicalComplex.cyclesMap_i T 0
    have := congrArg (fun f => f.hom y) h
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    exact this.symm
  rw [this, LinearMap.det_conj]

/-- The determinant of a chain endomorphism in degree `i + 1`. -/
theorem det_f_succ (T : C ⟶ C) (i : ℕ) :
    LinearMap.det (T.f (i + 1)).hom =
      boundaryDet T (i + 1) * LinearMap.det (HomologicalComplex.homologyMap T (i + 1)).hom *
        boundaryDet T i := by
  rw [← det_cyclesMap]
  have hcm : ∀ y, (C.iCycles (i + 1)).hom ((HomologicalComplex.cyclesMap T (i + 1)).hom y) =
      (T.f (i + 1)).hom ((C.iCycles (i + 1)).hom y) := by
    intro y
    have h := HomologicalComplex.cyclesMap_i T (i + 1)
    exact congrArg (fun f => f.hom y) h
  refine det_eq_det_mul_det_of_exact (C.iCycles (i + 1)).hom
    (C.d (i + 1) i).hom.rangeRestrict (iCycles_injective C (i + 1))
    (LinearMap.surjective_rangeRestrict _) ?_ _ _ ((T.f i).hom.restrict (map_range_d_le T i))
    (fun y => (hcm y).symm) ?_
  · rw [range_iCycles_succ, LinearMap.ker_rangeRestrict]
  · intro x
    apply Subtype.ext
    have h := T.comm (i + 1) i
    exact congrArg (fun f => f.hom x) h

/-- The alternating product of the determinants of the components of a chain endomorphism with
injective components, in terms of the maps induced on homology and of the boundaries of the top
degree. -/
theorem prod_det_f_zpow (T : C ⟶ C) (hT : ∀ i, Function.Injective (T.f i).hom) (m : ℕ) :
    ∏ i ∈ Finset.range (m + 1), LinearMap.det (T.f i).hom ^ ((-1 : ℤ) ^ (i + 1)) =
      (∏ i ∈ Finset.range (m + 1),
        LinearMap.det (HomologicalComplex.homologyMap T i).hom ^ ((-1 : ℤ) ^ (i + 1))) *
      boundaryDet T m ^ ((-1 : ℤ) ^ (m + 1)) := by
  have hβ : ∀ i, boundaryDet T i ≠ 0 := by
    intro i
    unfold boundaryDet
    intro h0
    have hker := (LinearMap.det_eq_zero_iff_ker_ne_bot).1 h0
    apply hker
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    apply Subtype.ext
    apply hT i
    exact congrArg Subtype.val hxy
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton]
    rw [det_f_zero, mul_zpow, mul_comm]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ _ (m + 1), det_f_succ, mul_zpow,
      mul_zpow]
    have hcancel : boundaryDet T m ^ ((-1 : ℤ) ^ (m + 1)) *
        boundaryDet T m ^ ((-1 : ℤ) ^ (m + 1 + 1)) = 1 := by
      rw [← zpow_add₀ (hβ m)]
      have : (-1 : ℤ) ^ (m + 1) + (-1 : ℤ) ^ (m + 1 + 1) = 0 := by ring
      rw [this, zpow_zero]
    calc _ = (∏ i ∈ Finset.range (m + 1),
          LinearMap.det (HomologicalComplex.homologyMap T i).hom ^ ((-1 : ℤ) ^ (i + 1))) *
          LinearMap.det (HomologicalComplex.homologyMap T (m + 1)).hom ^ ((-1 : ℤ) ^ (m + 1 + 1)) *
          boundaryDet T (m + 1) ^ ((-1 : ℤ) ^ (m + 1 + 1)) *
          (boundaryDet T m ^ ((-1 : ℤ) ^ (m + 1)) *
            boundaryDet T m ^ ((-1 : ℤ) ^ (m + 1 + 1))) := by ring
      _ = _ := by rw [hcancel, mul_one]

/-- For a complex that vanishes above degree `m`, the alternating product of the determinants of
the components of a chain endomorphism with injective components is the alternating product of
the determinants of the maps induced on homology. -/
theorem prod_det_f_zpow_of_bounded (T : C ⟶ C) (hT : ∀ i, Function.Injective (T.f i).hom)
    (m : ℕ) (hm : Subsingleton (C.X (m + 1))) :
    ∏ i ∈ Finset.range (m + 1), LinearMap.det (T.f i).hom ^ ((-1 : ℤ) ^ (i + 1)) =
      ∏ i ∈ Finset.range (m + 1),
        LinearMap.det (HomologicalComplex.homologyMap T i).hom ^ ((-1 : ℤ) ^ (i + 1)) := by
  rw [prod_det_f_zpow T hT m]
  have : boundaryDet T m = 1 := by
    unfold boundaryDet
    have hsub : Subsingleton (LinearMap.range (C.d (m + 1) m).hom) := by
      constructor
      rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩
      rw [Subsingleton.elim x y]
    exact LinearMap.det_eq_one_of_subsingleton _
  rw [this, one_zpow, mul_one]

end Torsion

end EulerDet

/-!
## Chain bases adapted to the differential

Let `C` be a chain complex of vector spaces, with sequences `b_i` of vectors of `C_i` (`b_0`
empty) and cycles `z_i`, such that for every `i` the sequence `∂(b_{i+1}) z_i b_i` is a basis of
`C_i`. Then the vectors `∂(b_{i+1})` form a basis of the image of `∂ : C_{i+1} → C_i`, and the
homology classes of the cycles `z_i` form a basis of `H_i(C)`. The hypotheses are spelled out with
`Fin.append`, so that the file rests on Mathlib alone.
-/

section SplitBasis

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {r k : ℕ → ℕ}
  {b : ∀ i, Fin (r i) → C.X i} {z : ∀ i, Fin (k i) → C.cycles i}

/-- If the sequences `∂(b_{i+1}) z_i b_i` are linearly independent, so are the `∂(b_{i+1})`. -/
theorem linearIndependent_boundary_of_adapted
    (hli : ∀ i, LinearIndependent F (Fin.append (Fin.append
      (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) (fun j => (C.iCycles i).hom (z i j))) (b i)))
    (i : ℕ) : LinearIndependent F (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) := by
  have hinj : Function.Injective
      (fun j : Fin (r (i + 1)) => Fin.castAdd (r i) (Fin.castAdd (k i) j)) :=
    fun x y hxy => Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ hxy)
  have := (hli i).comp _ hinj
  have hfun : (Fin.append (Fin.append (fun j => (C.d (i + 1) i).hom (b (i + 1) j))
      (fun j => (C.iCycles i).hom (z i j))) (b i)) ∘
      (fun j : Fin (r (i + 1)) => Fin.castAdd (r i) (Fin.castAdd (k i) j)) =
      fun j => (C.d (i + 1) i).hom (b (i + 1) j) := by
    funext j
    simp
  rwa [hfun] at this

/-- If the sequences `∂(b_{i+1}) z_i b_i` are linearly independent, so are the boundaries
`∂(b_{i+1})` followed by the cycles `z_i`. -/
theorem linearIndependent_cycles_of_adapted
    (hli : ∀ i, LinearIndependent F (Fin.append (Fin.append
      (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) (fun j => (C.iCycles i).hom (z i j))) (b i)))
    (i : ℕ) : LinearIndependent F (Fin.append
      (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) (fun j => (C.iCycles i).hom (z i j))) := by
  have := (hli i).comp _ (Fin.castAdd_injective (r (i + 1) + k i) (r i))
  have hfun : (Fin.append (Fin.append (fun j => (C.d (i + 1) i).hom (b (i + 1) j))
      (fun j => (C.iCycles i).hom (z i j))) (b i)) ∘ Fin.castAdd (r i) =
      Fin.append (fun j => (C.d (i + 1) i).hom (b (i + 1) j))
        (fun j => (C.iCycles i).hom (z i j)) := by
    funext j
    simp
  rwa [hfun] at this

/-- If the sequences `∂(b_{i+1}) z_i b_i` span the chain spaces, the vectors `∂(b_{i+1})` span
the image of `∂ : C_{i+1} → C_i`. -/
theorem range_d_le_span_of_adapted
    (hsp : ∀ i, ⊤ ≤ Submodule.span F (Set.range (Fin.append (Fin.append
      (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) (fun j => (C.iCycles i).hom (z i j))) (b i))))
    (i : ℕ) : LinearMap.range (C.d (i + 1) i).hom ≤
      Submodule.span F (Set.range (fun j => (C.d (i + 1) i).hom (b (i + 1) j))) := by
  have hdd : ∀ y : C.X (i + 1 + 1), (C.d (i + 1) i).hom ((C.d (i + 1 + 1) (i + 1)).hom y) = 0 := by
    intro y
    have h := C.d_comp_d (i + 1 + 1) (i + 1) i
    exact congrArg (fun f => f.hom y) h
  rintro _ ⟨x, rfl⟩
  have hx := hsp (i + 1) (Submodule.mem_top : x ∈ ⊤)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j => simp [hdd]
      | right j => simp [d_iCycles_apply]
    | right j =>
      rw [Fin.append_right]
      exact Submodule.subset_span ⟨j, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- If the sequences `∂(b_{i+1}) z_i b_i` are bases of the chain spaces, the homology classes of
the cycles `z_i` are linearly independent. -/
theorem linearIndependent_homologyπ_of_adapted
    (hli : ∀ i, LinearIndependent F (Fin.append (Fin.append
      (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) (fun j => (C.iCycles i).hom (z i j))) (b i)))
    (hsp : ∀ i, ⊤ ≤ Submodule.span F (Set.range (Fin.append (Fin.append
      (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) (fun j => (C.iCycles i).hom (z i j))) (b i))))
    (i : ℕ) : LinearIndependent F (fun j => (C.homologyπ i).hom (z i j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hπ : (C.homologyπ i).hom (∑ j, g j • z i j) = 0 := by
    rw [map_sum]
    simpa only [map_smul] using hg
  have hmem := range_d_le_span_of_adapted hsp i ((homologyπ_eq_zero_iff C i _).1 hπ)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
  have hsum : ∑ l, a l • (C.d (i + 1) i).hom (b (i + 1) l) =
      ∑ j, g j • (C.iCycles i).hom (z i j) := by
    rw [ha, map_sum]
    simp only [map_smul]
  have hlin := Fintype.linearIndependent_iff.1 (linearIndependent_cycles_of_adapted hli i)
    (Fin.append a (fun j => -g j)) (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
      rw [hsum, add_neg_cancel])
  intro j
  have := hlin (Fin.natAdd _ j)
  rw [Fin.append_right] at this
  exact neg_eq_zero.1 this

/-- If the sequences `∂(b_{i+1}) z_i b_i` are bases of the chain spaces and `b_0` is empty, the
homology classes of the cycles `z_i` span the homology. -/
theorem span_homologyπ_of_adapted (h0 : r 0 = 0)
    (hli : ∀ i, LinearIndependent F (Fin.append (Fin.append
      (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) (fun j => (C.iCycles i).hom (z i j))) (b i)))
    (hsp : ∀ i, ⊤ ≤ Submodule.span F (Set.range (Fin.append (Fin.append
      (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) (fun j => (C.iCycles i).hom (z i j))) (b i))))
    (i : ℕ) : ⊤ ≤ Submodule.span F (Set.range (fun j => (C.homologyπ i).hom (z i j))) := by
  intro ξ _
  obtain ⟨y, rfl⟩ := homologyπ_surjective C i ξ
  have hti : ∀ x, (C.iCycles i).hom ((C.toCycles (i + 1) i).hom x) = (C.d (i + 1) i).hom x := by
    intro x
    have h := C.toCycles_i (i + 1) i
    exact congrArg (fun f => f.hom x) h
  have htπ : ∀ x, (C.homologyπ i).hom ((C.toCycles (i + 1) i).hom x) = 0 := by
    intro x
    have h := C.toCycles_comp_homologyπ (i + 1) i
    exact congrArg (fun f => f.hom x) h
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).1
    (hsp i (Submodule.mem_top : (C.iCycles i).hom y ∈ ⊤))
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hw
  simp only [Fin.append_left, Fin.append_right] at hw
  -- the part along `b_i` vanishes
  have hγ : ∑ q : Fin (r i), w (Fin.natAdd _ q) • b i q = 0 := by
    cases i with
    | zero =>
      have : IsEmpty (Fin (r 0)) := by rw [h0]; infer_instance
      exact Finset.sum_of_isEmpty _
    | succ i =>
      have hdd : ∀ x : C.X (i + 1 + 1),
          (C.d (i + 1) i).hom ((C.d (i + 1 + 1) (i + 1)).hom x) = 0 := by
        intro x
        have h := C.d_comp_d (i + 1 + 1) (i + 1) i
        exact congrArg (fun f => f.hom x) h
      have hd := congrArg (C.d (i + 1) i).hom hw
      rw [d_iCycles_apply, map_add, map_add, map_sum, map_sum, map_sum] at hd
      simp only [map_smul, hdd, d_iCycles_apply, smul_zero, Finset.sum_const_zero, zero_add] at hd
      have hzero := Fintype.linearIndependent_iff.1 (linearIndependent_boundary_of_adapted hli i)
        (fun q => w (Fin.natAdd _ q)) hd
      simp [hzero]
  rw [hγ, add_zero] at hw
  have hy : y =
      ∑ l, w (Fin.castAdd _ (Fin.castAdd _ l)) • (C.toCycles (i + 1) i).hom (b (i + 1) l) +
        ∑ j, w (Fin.castAdd _ (Fin.natAdd _ j)) • z i j := by
    apply iCycles_injective C i
    rw [← hw, map_add, map_sum, map_sum]
    simp only [map_smul, hti]
  rw [hy, map_add, map_sum, map_sum]
  simp only [map_smul, htπ, smul_zero, Finset.sum_const_zero, zero_add]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Torsion

end SplitBasis
