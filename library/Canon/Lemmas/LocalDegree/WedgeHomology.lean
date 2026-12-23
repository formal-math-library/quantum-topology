/-
The homology of two copies of a pointed space joined at their base points.
-/
import Canon.Lemmas.SingularHomology.CoverIdentity

/-!
# The homology of two copies of a space joined at a point

Let `Y ∨ Y` be the subspace of `Y × Y` of the pairs one of whose entries is the point `y`.  If `y`
has an open neighbourhood that contracts to `y` with `y` fixed, a homology class of `Y ∨ Y` of
positive degree is the sum of its two projections: the composites of the projections with the
inclusions of the two copies add up to the identity.

## Main results

* `ComparisonTheorems.LocalDegree.homology_hom_ext_of_cover`: morphisms out of the homology of a space
  that agree on two pieces with contractible intersection.
* `ComparisonTheorems.LocalDegree.map_fst_inl_add_map_snd_inr`: the sum of the two projections.
-/

universe w v u

open CategoryTheory Limits AlgebraicTopology SingularHomology Set
open scoped unitInterval

namespace ComparisonTheorems.LocalDegree

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- Two morphisms out of the homology of a space in positive degree are equal if they agree on the
homology of two subsets whose interiors cover the space and whose intersection is contractible. -/
theorem homology_hom_ext_of_cover {X : Type w} [TopologicalSpace X] {U V : Set X}
    (hUV : interior U ∪ interior V = univ) [ContractibleSpace ↥(U ∩ V)] (n : ℕ) {Z : C}
    {φ ψ : ((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of X) ⟶ Z}
    (hU : ((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι U) ≫ φ =
      ((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι U) ≫ ψ)
    (hV : ((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι V) ≫ φ =
      ((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι V) ≫ ψ) : φ = ψ := by
  have hepi : Epi (biprod.desc (((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι U))
      (-((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι V))) := by
    cases n with
    | zero => exact epi_desc_subspaceι_one R U V hUV
    | succ n =>
      exact (mayerVietoris_exact₃ R U V hUV (n + 1)).epi_f
        ((isZero_singularHomologyFunctor_of_contractibleSpace R n.succ_ne_zero _).eq_of_tgt _ _)
  rw [← cancel_epi (biprod.desc (((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι U))
      (-((singularHomologyFunctor C (n + 1)).obj R).map (subspaceι V)))]
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, hU]
  · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, Preadditive.neg_comp, Preadditive.neg_comp,
      hV]

/-- A map that is homotopic to a constant map induces zero on homology in positive degree. -/
theorem homology_map_eq_zero_of_homotopic_const {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {y : Y} (h : f.Homotopic (ContinuousMap.const X y))
    (n : ℕ) : ((singularHomologyFunctor C (n + 1)).obj R).map (TopCat.ofHom f) = 0 := by
  let p : TopCat.of X ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let q : TopCat.of PUnit.{w + 1} ⟶ TopCat.of Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  rw [singularHomologyFunctor_map_eq_of_homotopic R (n + 1) (f := TopCat.ofHom f) (g := p ≫ q) h,
    Functor.map_comp, (isZero_singularHomologyFunctor_of_contractibleSpace R n.succ_ne_zero
      PUnit.{w + 1}).eq_of_tgt (((singularHomologyFunctor C (n + 1)).obj R).map p) 0, zero_comp]

variable {Y : Type w} [TopologicalSpace Y] (y : Y)

/-- Two copies of the space `Y` joined at the point `y`: the pairs of points of `Y` one of whose
entries is `y`. -/
abbrev Wedge : Type w := {p : Y × Y // p.1 = y ∨ p.2 = y}

namespace Wedge

/-- The inclusion of the first copy. -/
def inl : C(Y, Wedge y) := ⟨fun q => ⟨(q, y), Or.inr rfl⟩, by fun_prop⟩

/-- The inclusion of the second copy. -/
def inr : C(Y, Wedge y) := ⟨fun q => ⟨(y, q), Or.inl rfl⟩, by fun_prop⟩

/-- The projection onto the first copy, which collapses the second one. -/
def fst : C(Wedge y, Y) := ⟨fun p => p.1.1, by fun_prop⟩

/-- The projection onto the second copy, which collapses the first one. -/
def snd : C(Wedge y, Y) := ⟨fun p => p.1.2, by fun_prop⟩

end Wedge

variable {y}

/-- **The homology of two copies of a space joined at a point.**  If `y` has an open neighbourhood
that contracts to `y` with `y` fixed, the two projections of `Y ∨ Y`, followed by the inclusions of
the two copies, add up to the identity on homology in positive degree. -/
theorem map_fst_inl_add_map_snd_inr {O : Set Y} (hO : IsOpen O) (hy : y ∈ O)
    (h : (ContinuousMap.id O).HomotopicRel (ContinuousMap.const O ⟨y, hy⟩) {⟨y, hy⟩}) (n : ℕ) :
    ((singularHomologyFunctor C (n + 1)).obj R).map
        (TopCat.ofHom ((Wedge.inl y).comp (Wedge.fst y))) +
      ((singularHomologyFunctor C (n + 1)).obj R).map
        (TopCat.ofHom ((Wedge.inr y).comp (Wedge.snd y))) = 𝟙 _ := by
  obtain ⟨H⟩ := h
  have hH : ∀ t, H (t, ⟨y, hy⟩) = ⟨y, hy⟩ := fun t => H.eq_fst t rfl
  have hH' : ∀ (t : I) {q : Y} (hq : q ∈ O), q = y → (H (t, ⟨q, hq⟩) : Y) = y := by
    rintro t q hq rfl
    exact congrArg Subtype.val (hH t)
  -- the points whose second, or first, entry lies in the neighbourhood
  let U : Set (Wedge y) := {p | p.1.2 ∈ O}
  let V : Set (Wedge y) := {p | p.1.1 ∈ O}
  have hUo : IsOpen U := hO.preimage (by fun_prop)
  have hVo : IsOpen V := hO.preimage (by fun_prop)
  have hUV : interior U ∪ interior V = univ := by
    rw [hUo.interior_eq, hVo.interior_eq, eq_univ_iff_forall]
    rintro ⟨⟨p, q⟩, rfl | rfl⟩
    exacts [Or.inr hy, Or.inl hy]
  have : ContractibleSpace ↥(U ∩ V) := by
    refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨⟨(y, y), Or.inl rfl⟩, hy, hy⟩, ⟨⟨⟨fun z =>
      ⟨⟨(H (z.1, ⟨z.2.1.1.1, z.2.2.2⟩), H (z.1, ⟨z.2.1.1.2, z.2.2.1⟩)), ?_⟩,
        (H (z.1, ⟨z.2.1.1.2, z.2.2.1⟩)).2, (H (z.1, ⟨z.2.1.1.1, z.2.2.2⟩)).2⟩, ?_⟩,
      fun p => ?_, fun p => ?_⟩⟩⟩
    · exact z.2.1.2.imp (hH' _ _) (hH' _ _)
    · fun_prop
    · ext <;> simp
    · ext <;> simp
  let j : C(U, Wedge y) := ⟨Subtype.val, continuous_subtype_val⟩
  let k : C(V, Wedge y) := ⟨Subtype.val, continuous_subtype_val⟩
  -- on each of the two sets one of the two composites is the inclusion, the other one constant
  have hj : j.Homotopic (((Wedge.inl y).comp (Wedge.fst y)).comp j) :=
    ⟨⟨⟨fun z => ⟨(z.2.1.1.1, H (z.1, ⟨z.2.1.1.2, z.2.2⟩)), z.2.1.2.imp_right (hH' _ _)⟩,
      by fun_prop⟩, fun p => by ext <;> simp [j],
      fun p => by ext <;> simp [j, Wedge.inl, Wedge.fst]⟩⟩
  have hj' : (((Wedge.inr y).comp (Wedge.snd y)).comp j).Homotopic
      (ContinuousMap.const U ⟨(y, y), Or.inl rfl⟩) :=
    ⟨⟨⟨fun z => ⟨(y, H (z.1, ⟨z.2.1.1.2, z.2.2⟩)), Or.inl rfl⟩,
      by fun_prop⟩, fun p => by ext <;> simp [j, Wedge.inr, Wedge.snd],
      fun p => by ext <;> simp⟩⟩
  have hk : k.Homotopic (((Wedge.inr y).comp (Wedge.snd y)).comp k) :=
    ⟨⟨⟨fun z => ⟨(H (z.1, ⟨z.2.1.1.1, z.2.2⟩), z.2.1.1.2), z.2.1.2.imp_left (hH' _ _)⟩,
      by fun_prop⟩, fun p => by ext <;> simp [k],
      fun p => by ext <;> simp [k, Wedge.inr, Wedge.snd]⟩⟩
  have hk' : (((Wedge.inl y).comp (Wedge.fst y)).comp k).Homotopic
      (ContinuousMap.const V ⟨(y, y), Or.inl rfl⟩) :=
    ⟨⟨⟨fun z => ⟨(H (z.1, ⟨z.2.1.1.1, z.2.2⟩), y), Or.inr rfl⟩,
      by fun_prop⟩, fun p => by ext <;> simp [k, Wedge.inl, Wedge.fst],
      fun p => by ext <;> simp⟩⟩
  refine homology_hom_ext_of_cover R hUV n ?_ ?_
  · rw [Preadditive.comp_add, ← Functor.map_comp, ← Functor.map_comp, Category.comp_id]
    exact (congrArg₂ (· + ·)
      (singularHomologyFunctor_map_eq_of_homotopic R (n + 1) (f := TopCat.ofHom j) hj).symm
      (homology_map_eq_zero_of_homotopic_const R hj' n)).trans (add_zero _)
  · rw [Preadditive.comp_add, ← Functor.map_comp, ← Functor.map_comp, Category.comp_id]
    exact (congrArg₂ (· + ·) (homology_map_eq_zero_of_homotopic_const R hk' n)
      (singularHomologyFunctor_map_eq_of_homotopic R (n + 1) (f := TopCat.ofHom k) hk).symm).trans
        (zero_add _)

end ComparisonTheorems.LocalDegree
