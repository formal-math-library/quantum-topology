/-
Skein algebras of a marked surface with summands.
-/
import Canon.Skein.ReducedSkein
import Canon.Lemmas.Skein.MarkedRetraction
import Canon.Lemmas.Skein.MarkedSummand
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Skein algebras of a marked surface with summands

The inclusion of a summand of a surface induces homomorphisms of the skein algebras and of the
reduced skein algebras of marked surfaces, isomorphisms for a diffeomorphism.  When the surface
is made of two complementary summands its reduced skein algebra is the tensor product of theirs.

## Main definitions and statements

* `Skein.MarkedSkeinModule.mapSummand`, `Skein.ReducedSkeinAlgebra.mapSummand`.
* `Skein.ReducedSkeinAlgebra.nonempty_algEquiv`: inverse summand inclusions give isomorphic
  reduced skein algebras.
* `Skein.ReducedSkeinAlgebra.nonempty_algEquiv_tensor`: the tensor decomposition of two
  complementary summands.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [T2Space S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂] [T2Space S₂]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁} {j₂ : S₂ → S} {r₂ : S → S₂}
  {B : Set S} (R : Type*) [CommRing R] (A : Rˣ)

namespace MarkedSkeinModule

/-- Linear maps on a skein module are equal if they agree on the classes of the links. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : MarkedSkeinModule o B R A →ₗ[R] N} (h : ∀ L, f (mk o R A L) = g (mk o R A L)) :
    f = g :=
  LinearMap.ext_on_range (span_range_mk o R A) h

/-- Isotopic links have the same class. -/
theorem mk_eq_of_isotopicB {L L' : MarkedLink I B} (h : L.IsotopicB L') :
    mk o R A L = mk o R A L' := by
  unfold mk
  rw [show MarkedLinkClass.mk L = MarkedLinkClass.mk L' from Quot.sound h]

/-- A property of the elements of a skein module that holds for the classes of the links and is
stable under sums and multiples holds for all elements. -/
theorem induction_on {p : MarkedSkeinModule o B R A → Prop} (x : MarkedSkeinModule o B R A)
    (hmk : ∀ L, p (mk o R A L)) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (t : R) x, p x → p (t • x)) : p x := by
  have hx : x ∈ Submodule.span R (Set.range (mk o R A : MarkedLink I B → _)) := by
    rw [span_range_mk]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, rfl⟩ := hy
    exact hmk L
  | zero => simpa using hsmul 0 _ (hmk (MarkedLink.empty I B))
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul t y _ hy => exact hsmul t y hy

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of a summand induces a homomorphism of skein algebras. -/
theorem exists_mapSummand (h : IsSummand o₁ o j r) :
    ∃ f : MarkedSkeinModule o₁ (j ⁻¹' B) R A →ₐ[R] MarkedSkeinModule o B R A,
      ∀ L, f (mk o₁ R A L) = mk o R A (L.extend h) := by
  obtain ⟨φ, hφ⟩ := exists_lift o₁ R A (fun L : MarkedLink I (j ⁻¹' B) => mk o R A (L.extend h))
    (fun L L' hL => mk_eq_of_isotopicB R A (hL.extend h))
    (fun Lp L0 Li hT => mk_skeinTriple o R A (hT.extend h))
    (fun L L' hT => (mk_trivialUnion o R A (hT.extend h)).trans (neg_smul _ _).symm)
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := fun x y => by
    refine induction_on R A (p := fun x => φ (x * y) = φ x * φ y) x (fun L => ?_)
      (fun u v hu hv => by rw [add_mul, map_add, map_add, hu, hv, add_mul])
      (fun t u hu => by rw [smul_mul_assoc, map_smul, map_smul, hu, smul_mul_assoc])
    refine induction_on R A
      (p := fun y => φ (mk o₁ R A L * y) = φ (mk o₁ R A L) * φ y) y (fun L' => ?_)
      (fun u v hu hv => by rw [mul_add, map_add, map_add, hu, hv, mul_add])
      (fun t u hu => by rw [mul_smul_comm, map_smul, map_smul, hu, mul_smul_comm])
    simp only [mk_mul_mk, hφ]
    refine congrArg (mk o R A) (Subtype.ext ?_)
    change Prod.map j id '' (Prod.map id Height.up '' L'.1 ∪ Prod.map id Height.down '' L.1) =
      Prod.map id Height.up '' (Prod.map j id '' L'.1) ∪
        Prod.map id Height.down '' (Prod.map j id '' L.1)
    simp only [image_union, image_image]
    rfl
  refine ⟨AlgHom.ofLinearMap φ ?_ hmul, hφ⟩
  rw [one_eq_mk, hφ, one_eq_mk]
  exact congrArg (mk o R A) (Subtype.ext (image_empty _))

/-- The homomorphism of skein algebras induced by the inclusion of a summand. -/
def mapSummand (h : IsSummand o₁ o j r) :
    MarkedSkeinModule o₁ (j ⁻¹' B) R A →ₐ[R] MarkedSkeinModule o B R A :=
  (exists_mapSummand R A h).choose

/-- The inclusion of a summand sends the class of a link to the class of its extension. -/
theorem mapSummand_mk (h : IsSummand o₁ o j r) (L : MarkedLink I (j ⁻¹' B)) :
    mapSummand R A h (mk o₁ R A L) = mk o R A (L.extend h) :=
  (exists_mapSummand R A h).choose_spec L

/-- The inclusion of a summand sends a link with an arc parallel to the boundary to one. -/
theorem mapSummand_mem_boundaryParallelSubmodule (h : IsSummand o₁ o j r)
    {x : MarkedSkeinModule o₁ (j ⁻¹' B) R A}
    (hx : x ∈ boundaryParallelSubmodule o₁ (j ⁻¹' B) R A) :
    mapSummand R A h x ∈ boundaryParallelSubmodule o B R A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    rw [mapSummand_mk]
    exact Submodule.subset_span ⟨_, hL.map h.contMDiff h.injective h.injective_mfderiv
      h.apply_mem_boundary_iff (fun _ => Iff.rfl) rfl, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ t hx

variable (h₁ : IsSummand o₁ o j r) (h₂ : IsSummand o₂ o j₂ r₂)

/-- The classes of links over two complementary summands commute, and their product is the
class of the union. -/
theorem mk_extend_mul_mk_extend (hd : Disjoint (range j) (range j₂))
    (L₁ : MarkedLink I (j ⁻¹' B)) (L₂ : MarkedLink I (j₂ ⁻¹' B)) :
    mk o R A (L₁.extend h₁) * mk o R A (L₂.extend h₂) =
      mk o R A (L₂.extend h₂) * mk o R A (L₁.extend h₁) := by
  have hne : ∀ p ∈ (L₁.extend h₁).1, ∀ q ∈ (L₂.extend h₂).1, p.1 ≠ q.1 := by
    rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hpq
    exact disjoint_left.1 hd ⟨p.1, rfl⟩ ⟨q.1, hpq.symm⟩
  have hU : IsMarkedLink I B ((L₁.extend h₁).1 ∪ (L₂.extend h₂).1) :=
    (L₁.extend h₁).2.union (L₂.extend h₂).2
      (disjoint_left.2 fun p hp hq => hne p hp p hq rfl)
  rw [mk_mul_mk, mk_mul_mk,
    mk_eq_of_isotopicB R A (MarkedLink.isotopicB_stack_of_disjoint hne (U := ⟨_, hU⟩) rfl),
    mk_eq_of_isotopicB R A (MarkedLink.isotopicB_stack_of_disjoint
      (fun q hq p hp => (hne p hp q hq).symm) (U := ⟨_, hU⟩) (union_comm _ _))]

/-- The images of the skein algebras of two complementary summands commute. -/
theorem commute_mapSummand (hd : Disjoint (range j) (range j₂))
    (x : MarkedSkeinModule o₁ (j ⁻¹' B) R A) (y : MarkedSkeinModule o₂ (j₂ ⁻¹' B) R A) :
    Commute (mapSummand R A h₁ x) (mapSummand R A h₂ y) := by
  refine induction_on R A
    (p := fun x => Commute (mapSummand R A h₁ x) (mapSummand R A h₂ y)) x (fun L => ?_)
    (fun u v hu hv => by rw [map_add]; exact hu.add_left hv)
    (fun t u hu => by rw [map_smul]; exact hu.smul_left t)
  refine induction_on R A
    (p := fun y => Commute (mapSummand R A h₁ (mk o₁ R A L)) (mapSummand R A h₂ y)) y
    (fun L' => ?_) (fun u v hu hv => by rw [map_add]; exact hu.add_right hv)
    (fun t u hu => by rw [map_smul]; exact hu.smul_right t)
  rw [mapSummand_mk, mapSummand_mk]
  exact mk_extend_mul_mk_extend R A h₁ h₂ hd L L'

set_option backward.isDefEq.respectTransparency false in
/-- A link is split into its parts over two complementary summands. -/
theorem exists_split (hc : IsCompl (range j) (range j₂)) :
    ∃ f : MarkedSkeinModule o B R A →ₗ[R]
        MarkedSkeinModule o₁ (j ⁻¹' B) R A ⊗[R] MarkedSkeinModule o₂ (j₂ ⁻¹' B) R A,
      ∀ L, f (mk o R A L) = mk o₁ R A (L.part h₁) ⊗ₜ[R] mk o₂ R A (L.part h₂) := by
  refine exists_lift o R A _ (fun L L' hL => ?_) (fun Lp L0 Li hT => ?_) (fun L L' hT => ?_)
  · rw [mk_eq_of_isotopicB R A (hL.part h₁), mk_eq_of_isotopicB R A (hL.part h₂)]
  · rcases hT.part_cases h₁ h₂ hc with ⟨ht, eA, eB⟩ | ⟨ht, eA, eB⟩
    · rw [eA, eB, mk_skeinTriple o₁ R A ht, TensorProduct.add_tmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul']
    · rw [eA, eB, mk_skeinTriple o₂ R A ht, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul]
  · rcases hT.part_cases h₁ h₂ hc with ⟨ht, e⟩ | ⟨ht, e⟩
    · rw [e, mk_trivialUnion o₁ R A ht, TensorProduct.neg_tmul, ← TensorProduct.smul_tmul',
        neg_smul]
    · rw [e, mk_trivialUnion o₂ R A ht, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
        neg_smul]

/-- The product of the classes of the two parts of a link is the class of the link. -/
theorem mapSummand_part_mul (hc : IsCompl (range j) (range j₂)) (L : MarkedLink I B) :
    mapSummand R A h₁ (mk o₁ R A (L.part h₁)) * mapSummand R A h₂ (mk o₂ R A (L.part h₂)) =
      mk o R A L := by
  rw [mapSummand_mk, mapSummand_mk, mk_mul_mk]
  refine mk_eq_of_isotopicB R A (MarkedLink.isotopicB_stack_of_disjoint ?_
    (image_preimage_prodMap_union hc L.1).symm)
  rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hpq
  exact disjoint_left.1 hc.disjoint ⟨p.1, rfl⟩ ⟨q.1, hpq.symm⟩

omit [FiniteDimensional ℝ E] in
/-- The parts of a stack of links over two complementary summands. -/
theorem part_stack_extend (hd : Disjoint (range j) (range j₂))
    (L₁ : MarkedLink I (j ⁻¹' B)) (L₂ : MarkedLink I (j₂ ⁻¹' B)) :
    ((L₁.extend h₁).stack (L₂.extend h₂)).part h₁ = L₁.stack (MarkedLink.empty I _) ∧
      ((L₁.extend h₁).stack (L₂.extend h₂)).part h₂ =
        (MarkedLink.empty I _).stack L₂ := by
  constructor <;> refine Subtype.ext ?_
  · change Prod.map j id ⁻¹' (Prod.map id Height.up '' (Prod.map j₂ id '' L₂.1) ∪
        Prod.map id Height.down '' (Prod.map j id '' L₁.1)) =
      Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' L₁.1
    rw [preimage_union, preimage_prodMap_push_image h₁.injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]
  · change Prod.map j₂ id ⁻¹' (Prod.map id Height.up '' (Prod.map j₂ id '' L₂.1) ∪
        Prod.map id Height.down '' (Prod.map j id '' L₁.1)) =
      Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' ∅
    rw [preimage_union, preimage_prodMap_push_image h₂.injective,
      preimage_prodMap_push_image_of_disjoint hd.symm, image_empty]

end MarkedSkeinModule

namespace ReducedSkeinAlgebra

open MarkedSkeinModule (mk)

/-- Maps out of a reduced skein algebra are equal if they agree on the classes of the links. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : ReducedSkeinAlgebra o B R A →ₗ[R] N}
    (h : ∀ L, f (proj o B R A (mk o R A L)) = g (proj o B R A (mk o R A L))) : f = g := by
  have he := MarkedSkeinModule.linearMap_ext R A
    (f := f.comp (proj o B R A).toLinearMap) (g := g.comp (proj o B R A).toLinearMap) h
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (boundaryParallelIdeal o B R A) x
  exact DFunLike.congr_fun he y

/-- The homomorphism of reduced skein algebras induced by the inclusion of a summand. -/
def mapSummand (h : IsSummand o₁ o j r) :
    ReducedSkeinAlgebra o₁ (j ⁻¹' B) R A →ₐ[R] ReducedSkeinAlgebra o B R A :=
  Ideal.Quotient.liftₐ _ ((proj o B R A).comp (MarkedSkeinModule.mapSummand R A h)) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.2
      (MarkedSkeinModule.mapSummand_mem_boundaryParallelSubmodule R A h hx)

/-- The inclusion of a summand on the class of a link. -/
theorem mapSummand_proj (h : IsSummand o₁ o j r) (x : MarkedSkeinModule o₁ (j ⁻¹' B) R A) :
    mapSummand R A h (proj o₁ (j ⁻¹' B) R A x) =
      proj o B R A (MarkedSkeinModule.mapSummand R A h x) :=
  Ideal.Quotient.lift_mk _ _ _

/-- A summand inclusion whose retraction is a summand inclusion inverse to it induces a
bijection of reduced skein algebras. -/
theorem bijective_mapSummand (h : IsSummand o₁ o j r) (h' : IsSummand o o₁ r j) :
    Bijective (mapSummand (B := B) R A h) := by
  have hB : r ⁻¹' (j ⁻¹' B) = B := by
    ext x
    rw [mem_preimage, mem_preimage, h'.leftInverse]
  constructor
  · obtain ⟨g, hg⟩ : ∃ g : ReducedSkeinAlgebra o B R A →ₗ[R]
        ReducedSkeinAlgebra o₁ (j ⁻¹' B) R A, ∀ (L : MarkedLink I B)
          (L' : MarkedLink I (j ⁻¹' B)), L'.1 = Prod.map r (id : ℝ → ℝ) '' L.1 →
          g (proj o B R A (mk o R A L)) = proj o₁ _ R A (mk o₁ R A L') := by
      have aux : ∀ (B₁ : Set S) (_ : r ⁻¹' (j ⁻¹' B) = B₁), ∃ g : ReducedSkeinAlgebra o B₁ R A →ₗ[R]
          ReducedSkeinAlgebra o₁ (j ⁻¹' B) R A, ∀ (L : MarkedLink I B₁)
            (L' : MarkedLink I (j ⁻¹' B)), L'.1 = Prod.map r (id : ℝ → ℝ) '' L.1 →
            g (proj o B₁ R A (mk o R A L)) = proj o₁ _ R A (mk o₁ R A L') := by
        rintro _ rfl
        refine ⟨(mapSummand (B := j ⁻¹' B) R A h').toLinearMap, fun L L' e => ?_⟩
        rw [AlgHom.toLinearMap_apply, mapSummand_proj, MarkedSkeinModule.mapSummand_mk,
          show L.extend h' = L' from Subtype.ext e.symm]
      exact aux B hB
    have hid : g.comp (mapSummand (B := B) R A h).toLinearMap = LinearMap.id :=
      linearMap_ext R A fun L => by
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, mapSummand_proj,
          MarkedSkeinModule.mapSummand_mk, LinearMap.id_apply]
        refine hg _ L ?_
        rw [MarkedLink.coe_extend, image_image]
        exact ((image_congr fun p _ => h.retraction_prodMap p).trans (image_id _)).symm
    exact LeftInverse.injective (DFunLike.congr_fun hid)
  · intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (boundaryParallelIdeal o B R A) x
    refine MarkedSkeinModule.induction_on R A (p := fun y => ∃ z,
      mapSummand (B := B) R A h z = proj o B R A y) y (fun L => ?_) ?_ ?_
    · refine ⟨proj o₁ _ R A (mk o₁ R A (L.part h)), ?_⟩
      rw [mapSummand_proj, MarkedSkeinModule.mapSummand_mk]
      refine congrArg (fun L => proj o B R A (mk o R A L)) (Subtype.ext ?_)
      exact image_preimage_eq_of_subset fun p _ =>
        ⟨Prod.map r id p, Prod.ext (h'.leftInverse p.1) rfl⟩
    · rintro u v ⟨z, hz⟩ ⟨w, hw⟩
      exact ⟨z + w, by rw [map_add, map_add, hz, hw]⟩
    · rintro t u ⟨z, hz⟩
      exact ⟨t • z, by rw [map_smul, map_smul, hz]⟩

/-- A set carried onto the set of marked points by a summand inclusion with an inverse one has
an isomorphic reduced skein algebra. -/
theorem nonempty_algEquiv (h : IsSummand o₁ o j r) (h' : IsSummand o o₁ r j) {B₁ : Set S₁}
    (hB : j ⁻¹' B = B₁) :
    Nonempty (ReducedSkeinAlgebra o₁ B₁ R A ≃ₐ[R] ReducedSkeinAlgebra o B R A) := by
  subst hB
  exact ⟨AlgEquiv.ofBijective _ (bijective_mapSummand R A h h')⟩

variable (h₁ : IsSummand o₁ o j r) (h₂ : IsSummand o₂ o j₂ r₂)

/-- The images of the reduced skein algebras of two complementary summands commute. -/
theorem commute_mapSummand (hd : Disjoint (range j) (range j₂))
    (x : ReducedSkeinAlgebra o₁ (j ⁻¹' B) R A) (y : ReducedSkeinAlgebra o₂ (j₂ ⁻¹' B) R A) :
    Commute (mapSummand R A h₁ x) (mapSummand R A h₂ y) := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (boundaryParallelIdeal o₁ (j ⁻¹' B) R A) x
  obtain ⟨v, rfl⟩ :=
    Ideal.Quotient.mkₐ_surjective R (boundaryParallelIdeal o₂ (j₂ ⁻¹' B) R A) y
  exact ((MarkedSkeinModule.commute_mapSummand R A h₁ h₂ hd u v).map (proj o B R A))

set_option backward.isDefEq.respectTransparency false in
/-- **The tensor decomposition.**  The reduced skein algebra of a marked surface made of two
complementary summands is the tensor product of theirs. -/
theorem nonempty_algEquiv_tensor (h₁ : IsSummand o₁ o j r) (h₂ : IsSummand o₂ o j₂ r₂)
    (hc : IsCompl (range j) (range j₂)) :
    Nonempty (ReducedSkeinAlgebra o₁ (j ⁻¹' B) R A ⊗[R] ReducedSkeinAlgebra o₂ (j₂ ⁻¹' B) R A
      ≃ₐ[R] ReducedSkeinAlgebra o B R A) := by
  let Φ := Algebra.TensorProduct.lift (mapSummand (B := B) R A h₁) (mapSummand (B := B) R A h₂)
    (commute_mapSummand R A h₁ h₂ hc.disjoint)
  let μ := Algebra.TensorProduct.lift (MarkedSkeinModule.mapSummand (B := B) R A h₁)
    (MarkedSkeinModule.mapSummand (B := B) R A h₂)
    (MarkedSkeinModule.commute_mapSummand R A h₁ h₂ hc.disjoint)
  let P := TensorProduct.map (proj o₁ (j ⁻¹' B) R A).toLinearMap
    (proj o₂ (j₂ ⁻¹' B) R A).toLinearMap
  obtain ⟨σ, hσ⟩ := MarkedSkeinModule.exists_split (o := o) (B := B) R A h₁ h₂ hc
  refine ⟨AlgEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun t ht => ?_, fun x => ?_⟩⟩
  · obtain ⟨u, rfl⟩ : ∃ u, P u = t := TensorProduct.map_surjective
      (g := (proj o₁ (j ⁻¹' B) R A).toLinearMap) (g' := (proj o₂ (j₂ ⁻¹' B) R A).toLinearMap)
      (Ideal.Quotient.mkₐ_surjective R _) (Ideal.Quotient.mkₐ_surjective R _) t
    have hμ : proj o B R A (μ u) = 0 := by
      rw [← ht]
      clear ht
      induction u using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b =>
        simp only [μ, Φ, Algebra.TensorProduct.lift_tmul, map_mul]
        rfl
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have hker : boundaryParallelSubmodule o B R A ≤ LinearMap.ker (P.comp σ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨L, hL, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hσ, TensorProduct.map_tmul]
      rcases hL.part_cases h₁ h₂ hc with hp | hp
      · rw [show (proj o₁ (j ⁻¹' B) R A).toLinearMap (mk o₁ R A (L.part h₁)) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.subset_span ⟨_, hp, rfl⟩),
          TensorProduct.zero_tmul]
      · rw [show (proj o₂ (j₂ ⁻¹' B) R A).toLinearMap (mk o₂ R A (L.part h₂)) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.subset_span ⟨_, hp, rfl⟩),
          TensorProduct.tmul_zero]
    have hid : σ.comp μ.toLinearMap = LinearMap.id := TensorProduct.ext
      (MarkedSkeinModule.linearMap_ext R A fun L₁ =>
        MarkedSkeinModule.linearMap_ext R A fun L₂ => by
          change σ (μ (mk o₁ R A L₁ ⊗ₜ[R] mk o₂ R A L₂)) = mk o₁ R A L₁ ⊗ₜ[R] mk o₂ R A L₂
          obtain ⟨e₁, e₂⟩ := MarkedSkeinModule.part_stack_extend h₁ h₂ hc.disjoint L₁ L₂
          rw [Algebra.TensorProduct.lift_tmul, MarkedSkeinModule.mapSummand_mk,
            MarkedSkeinModule.mapSummand_mk, MarkedSkeinModule.mk_mul_mk, hσ, e₁, e₂,
            ← MarkedSkeinModule.mk_mul_mk, ← MarkedSkeinModule.mk_mul_mk,
            ← MarkedSkeinModule.one_eq_mk, ← MarkedSkeinModule.one_eq_mk, mul_one, one_mul])
    have hP := hker (Ideal.Quotient.eq_zero_iff_mem.1 hμ)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hP
    exact (congrArg P (DFunLike.congr_fun hid u)).symm.trans hP
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (boundaryParallelIdeal o B R A) x
    refine MarkedSkeinModule.induction_on R A (p := fun y => ∃ z, Φ z = proj o B R A y) y
      (fun L => ⟨proj o₁ _ R A (mk o₁ R A (L.part h₁)) ⊗ₜ proj o₂ _ R A (mk o₂ R A (L.part h₂)),
        ?_⟩) ?_ ?_
    · rw [Algebra.TensorProduct.lift_tmul, mapSummand_proj, mapSummand_proj, ← map_mul,
        MarkedSkeinModule.mapSummand_part_mul R A h₁ h₂ hc L]
    · rintro u v ⟨z, hz⟩ ⟨w, hw⟩
      exact ⟨z + w, by rw [map_add, map_add, hz, hw]⟩
    · rintro t u ⟨z, hz⟩
      exact ⟨t • z, by rw [map_smul, map_smul, hz]⟩

end ReducedSkeinAlgebra

end Skein
