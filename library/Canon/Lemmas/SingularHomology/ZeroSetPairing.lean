import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.SingularHomology.ZeroSetClass
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The pairing with the translates of a zero set, valued in the group ring

Let a group `G` act on a space `Y` by homeomorphisms and let `c = (U, f)` be a chart with closed
zero set `Z` whose translates meet every compact set in finitely many members.  Composed with a
functional `ε` on the local homology of the target, the class of `c` gives the equivariant
intersection number `y ↦ ∑ g, (Z · g⁻¹ y) g`, linear over the group ring.

## Main definitions

* `AlgebraicTopology.ZeroSetChart.TranslatesLocallyFinite`: the finiteness condition.
* `AlgebraicTopology.ZeroSetChart.coeff`, `AlgebraicTopology.ZeroSetChart.pairing`: the
  coefficients and the group ring valued pairing.

## Main results

* `AlgebraicTopology.ZeroSetChart.translatesLocallyFinite_of_disjoint`: a criterion.
* `AlgebraicTopology.ZeroSetChart.pairing_map_smul`: linearity over the group ring.
* `AlgebraicTopology.ZeroSetChart.pairing_eq_sum`: a linear relation between classes of charts
  gives the same relation between their pairings.
-/

open CategoryTheory Limits Set Topology
open scoped Pointwise

universe u v

namespace AlgebraicTopology

namespace ZeroSetChart

variable (R : Type v) [CommRing R]
variable {X Y Y' E : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace E] [Zero E]

/-- A class has a compact carrier: it comes from the homology of a compact subset. -/
theorem exists_isCompact_homologyMap_eq (k : ℕ) (y : (singularChainComplexB R Y).homology k) :
    ∃ (C : Set Y) (_ : IsCompact C) (w : (singularChainComplexB R C).homology k),
      (HomologicalComplex.homologyMap
        (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(C, Y))) k).hom w = y := by
  obtain ⟨C, hC, hCB⟩ := exists_isCompact_forall_mem_range_inclusionHomologyMap R k
    ((HomologicalComplex.homologyMap (singularChainMap R (toUniv Y)) k).hom y)
  obtain ⟨w, hw⟩ := hCB C subset_rfl
  refine ⟨C, hC, w, ?_⟩
  let p : C((univ : Set Y), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hp : singularChainMap R (toUniv Y) ≫ singularChainMap R p = 𝟙 _ := by
    rw [← singularChainMap_comp]
    exact singularChainMap_id R
  have h1 := congrArg (fun z => (HomologicalComplex.homologyMap (singularChainMap R p) k).hom z) hw
  rw [inclusionHomologyMap, inclusionChainMap, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp, hp,
    HomologicalComplex.homologyMap_id] at h1
  exact h1

/-- The class of a chart vanishes on the homology of a space that maps into the complement of
the zero set. -/
theorem homologyMap_comp_localClass_eq_zero (c : ZeroSetChart Y E) (h : C(X, Y))
    (hh : ∀ x, h x ∉ c.zeroSet) (k : ℕ) :
    HomologicalComplex.homologyMap (singularChainMap R h) k ≫ c.localClass R k = 0 := by
  let c' : ZeroSetChart X E :=
    { nhd := ∅
      isOpen_nhd := isOpen_empty
      toMap := ⟨fun y => y.2.elim, continuous_of_discreteTopology⟩
      isClosed_zeroSet := by
        convert isClosed_empty (X := X)
        exact eq_empty_of_forall_notMem fun x ⟨y, _, _⟩ => y.2.elim }
  rw [c.localClass_comp_map R c' h (fun x hx => hx.elim) (fun y => y.2.elim)
      (fun x hx => (hh x hx).elim),
    c'.localClass_eq_sum R (ι := PEmpty) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (empty_subset _) k]
  simp

/-- The translation by an element of an acting group, as a continuous map. -/
def smulMap {G : Type*} [SMul G Y] [ContinuousConstSMul G Y] (g : G) : C(Y, Y) :=
  ⟨fun y => g • y, continuous_const_smul g⟩

variable {G : Type*} [Group G] [MulAction G Y] [ContinuousConstSMul G Y] [MulAction G Y']
  [ContinuousConstSMul G Y'] (c : ZeroSetChart Y E) {k : ℕ}

/-- The translates of the zero set meet every compact set in finitely many members. -/
def TranslatesLocallyFinite (G : Type*) [Group G] [MulAction G Y] : Prop :=
  ∀ K : Set Y, IsCompact K → {g : G | ∃ x ∈ K, g⁻¹ • x ∈ c.zeroSet}.Finite

/-- **Criterion.**  Disjoint translates of the neighbourhood and a closed union of the translates
of the zero set give local finiteness. -/
theorem translatesLocallyFinite_of_disjoint
    (hdisj : Pairwise (Function.onFun Disjoint fun g : G => g • c.nhd))
    (hclosed : IsClosed (⋃ g : G, g • c.zeroSet)) : c.TranslatesLocallyFinite G := by
  intro K hK
  obtain ⟨t, ht⟩ := (hK.inter_right hclosed).elim_finite_subcover (fun g : G => g • c.nhd)
    (fun g => c.isOpen_nhd.smul g)
    (inter_subset_right.trans (iUnion_mono fun g => smul_set_mono c.zeroSet_subset))
  refine t.finite_toSet.subset ?_
  rintro g ⟨x, hxK, hx⟩
  have hxg : x ∈ g • c.zeroSet := mem_smul_set_iff_inv_smul_mem.2 hx
  obtain ⟨g', hg', hxg'⟩ := mem_iUnion₂.1 (ht ⟨hxK, mem_iUnion.2 ⟨g, hxg⟩⟩)
  rcases eq_or_ne g g' with rfl | hne
  · exact hg'
  · exact ((Set.disjoint_left.1 (hdisj hne)) (smul_set_mono c.zeroSet_subset hxg) hxg').elim

variable (ε : relativeHomology R (univ : Set E) ({0}ᶜ : Set E) (subset_univ _) k →ₗ[R] R)

/-- The value of the class of the chart on the translate of a class by `g⁻¹`. -/
noncomputable def coeff (g : G) : (singularChainComplexB R Y).homology k →ₗ[R] R :=
  ε ∘ₗ (HomologicalComplex.homologyMap (singularChainMap R (smulMap g⁻¹ : C(Y, Y))) k ≫
    c.localClass R k).hom

/-- The translation by `g` followed by a coefficient is another coefficient. -/
theorem coeff_map_smul (g h : G) (y : (singularChainComplexB R Y).homology k) :
    c.coeff R ε h
        ((HomologicalComplex.homologyMap
          (singularChainMap R (smulMap g : C(Y, Y))) k).hom y) =
      c.coeff R ε (g⁻¹ * h) y := by
  have e : (smulMap h⁻¹ : C(Y, Y)).comp (smulMap g : C(Y, Y)) =
      (smulMap (g⁻¹ * h)⁻¹ : C(Y, Y)) := by
    ext x
    simp [smulMap, smul_smul]
  simp only [coeff, LinearMap.comp_apply, ← e, singularChainMap_comp,
    HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]

variable (hc : c.TranslatesLocallyFinite G)

include hc in
/-- A class has finitely many non-zero coefficients. -/
theorem finite_support_coeff (y : (singularChainComplexB R Y).homology k) :
    (Function.support fun g : G => c.coeff R ε g y).Finite := by
  obtain ⟨C, hC, w, rfl⟩ := exists_isCompact_homologyMap_eq R k y
  refine (hc C hC).subset fun g hg => ?_
  by_contra hne
  refine hg ?_
  have h0 := c.homologyMap_comp_localClass_eq_zero R
    ((smulMap g⁻¹ : C(Y, Y)).comp ⟨Subtype.val, continuous_subtype_val⟩ : C(C, Y))
    (fun x hx => hne ⟨x, x.2, hx⟩) k
  rw [singularChainMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc] at h0
  have h1 := congrArg (fun φ => ε (φ.hom w)) h0
  simpa [coeff] using h1

/-- The pairing with the translates of the zero set, in the group ring. -/
noncomputable def pairing :
    (singularChainComplexB R Y).homology k →ₗ[R] MonoidAlgebra R G where
  toFun y := .ofCoeff (Finsupp.ofSupportFinite _ (c.finite_support_coeff R ε hc y))
  map_add' x y := MonoidAlgebra.ext (Finsupp.ext fun g => map_add (c.coeff R ε g) x y)
  map_smul' a y := MonoidAlgebra.ext (Finsupp.ext fun g => map_smul (c.coeff R ε g) a y)

/-- The coefficients of the pairing. -/
@[simp]
theorem coeff_pairing (y : (singularChainComplexB R Y).homology k) (g : G) :
    (c.pairing R ε hc y).coeff g = c.coeff R ε g y :=
  rfl

/-- **Linearity over the group ring.** -/
theorem pairing_map_smul (g : G) (y : (singularChainComplexB R Y).homology k) :
    c.pairing R ε hc ((HomologicalComplex.homologyMap
        (singularChainMap R (smulMap g : C(Y, Y))) k).hom y) =
      MonoidAlgebra.single g 1 * c.pairing R ε hc y := by
  refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
  rw [coeff_pairing, coeff_map_smul, MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_pairing]

/-- **Linear relations.**  A relation `class c = ∑ aᵢ (class (d i) ∘ gᵢ⁻¹ ∘ φ)` between classes
of charts, with `φ` commuting with the action, gives the relation between the pairings. -/
theorem pairing_eq_sum {ι : Type*} [Fintype ι] (d : ι → ZeroSetChart Y' E) (φ : C(Y, Y'))
    (hφ : ∀ (g : G) (x : Y), φ (g • x) = g • φ x) (a : ι → R) (s : ι → G)
    (hd : ∀ i, (d i).TranslatesLocallyFinite G)
    (h : c.localClass R k = ∑ i, a i • (HomologicalComplex.homologyMap (singularChainMap R
      ((smulMap (s i)⁻¹ : C(Y', Y')).comp φ)) k ≫ (d i).localClass R k))
    (y : (singularChainComplexB R Y).homology k) :
    c.pairing R ε hc y = ∑ i, (d i).pairing R ε (hd i)
      ((HomologicalComplex.homologyMap (singularChainMap R φ) k).hom y) *
        MonoidAlgebra.single (s i)⁻¹ (a i) := by
  classical
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [coeff_pairing, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff,
    LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply, h, ModuleCat.hom_sum,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ((smulMap (s i)⁻¹ : C(Y', Y')).comp φ).comp (smulMap g⁻¹ : C(Y, Y)) =
      (smulMap (g * s i)⁻¹ : C(Y', Y')).comp φ := by
    ext x
    simp [smulMap, hφ, smul_smul]
  rw [MonoidAlgebra.coeff_mul_single_apply, inv_inv, coeff_pairing, ModuleCat.hom_smul,
    LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm, coeff, LinearMap.comp_apply]
  congr 2
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
    ← Category.assoc, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp, ← singularChainMap_comp, e]

/-- **Naturality.**  A chart whose class is that of `d` after a map commuting with the action has
the pairing of `d` after that map. -/
theorem pairing_eq_of_localClass_eq (d : ZeroSetChart Y' E) (φ : C(Y, Y'))
    (hφ : ∀ (g : G) (x : Y), φ (g • x) = g • φ x) (hd : d.TranslatesLocallyFinite G)
    (h : c.localClass R k =
      HomologicalComplex.homologyMap (singularChainMap R φ) k ≫ d.localClass R k)
    (y : (singularChainComplexB R Y).homology k) :
    c.pairing R ε hc y =
      d.pairing R ε hd ((HomologicalComplex.homologyMap (singularChainMap R φ) k).hom y) := by
  have e : (smulMap (1 : G)⁻¹ : C(Y', Y')).comp φ = φ := by
    ext x
    simp [smulMap]
  rw [pairing_eq_sum R c ε hc (ι := Unit) (fun _ => d) φ hφ (fun _ => 1) (fun _ => 1) (fun _ => hd)
    (by simp only [Fintype.sum_unique, one_smul, e, h]) y]
  simp [← MonoidAlgebra.one_def]

end ZeroSetChart

end AlgebraicTopology
