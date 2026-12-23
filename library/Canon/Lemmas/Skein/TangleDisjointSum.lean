/-
The skein module of tangles of a disjoint union of two surfaces.
-/
import Canon.Lemmas.Skein.TangleSummand
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.RelatorAlgebra
import Canon.Lemmas.Skein.TangleSkeinStack
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The skein module of tangles of a disjoint union

For two non-empty oriented surfaces `S₁`, `S₂` with the same model, and an end locus `X` in
the disjoint union `S₁ ⊕ S₂`, oriented by `Manifold.Orientation.sum`, the skein module of
tangles of `S₁ ⊕ S₂` with end locus `X` is the tensor product of the skein modules of tangles
of `S₁` and of `S₂`, with end loci the parts of `X` in the two surfaces: a stated boundary
tangle of `(S₁ ⊕ S₂) × ℝ` is the union of a stated boundary tangle over `S₁` and one over `S₂`,
and its class corresponds to the tensor product of their classes.  With `X` the boundary and the
two signs as labels this is the natural isomorphism (14) of Lê, *Triangular decomposition of
skein algebras*, for the module in which the boundary relations are not imposed.

## Main statements

* `Skein.TangleSkein.exists_linearMap_of_relations`, `Skein.TangleSkein.linearMap_ext_of_mk`:
  the universal property of the skein module of tangles.
* `Skein.isSummand_inl`, `Skein.isSummand_inr`: the two surfaces are summands of their disjoint
  union.
* `Skein.StatedTangle.stack_mapEmbedding_isotopic`: the stack of a tangle over `S₁` above a
  tangle over `S₂` is isotopic to their union.
* `Skein.StatedTangle.exists_sum_union`, `Skein.StatedTangle.sum_parts`: every pair of tangles
  has a union in `(S₁ ⊕ S₂) × ℝ`, and every tangle there is the union of its two parts.
* `Skein.TangleSkein.exists_linearEquiv_sum`: the linear equivalence, with its value on the
  tensor product of the classes of two tangles.
* `Skein.TangleSkein.exists_linearEquiv_sum_boundary`,
  `Skein.TangleSkein.existsUnique_linearEquiv_sum_boundary`: the case of the stated tangles of
  surfaces, with ends over the boundaries, and the uniqueness of the equivalence.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### The universal property of the skein module of tangles -/

namespace TangleSkein

section Universal

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (X : Set S) (L : Type*) (R : Type*) [CommRing R] (A : Rˣ)

/-- Isotopic stated boundary tangles have the same class in the skein module of tangles. -/
theorem mk_eq_of_isotopicB {T T' : StatedTangle I X L} (h : T.IsotopicB T') :
    mk o X L R A T = mk o X L R A T' := by
  unfold mk
  rw [Quot.sound h]

/-- The skein relation in the skein module of tangles: the class of the crossing of a skein
triple is `A` times the class of its `A`-smoothing plus `A⁻¹` times the class of its
`B`-smoothing. -/
theorem mk_of_isSkeinTriple {Tp TA TB : StatedTangle I X L}
    (h : StatedTangle.IsSkeinTriple o Tp TA TB) :
    mk o X L R A Tp = (A : R) • mk o X L R A TA + ((A⁻¹ : Rˣ) : R) • mk o X L R A TB := by
  have key : mk o X L R A Tp - (A : R) • mk o X L R A TA -
      ((A⁻¹ : Rˣ) : R) • mk o X L R A TB = 0 :=
    (Submodule.Quotient.mk_eq_zero (TangleSkein.relSubmodule o X L R A)).2
      (Submodule.subset_span (Or.inl ⟨Tp, TA, TB, h, rfl⟩))
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans key)

/-- The trivial loop relation in the skein module of tangles: the class of the union of a tangle
with a trivial loop is `-(A² + A⁻²)` times the class of the tangle. -/
theorem mk_of_isTrivialLoopUnion {T T' : StatedTangle I X L}
    (h : StatedTangle.IsTrivialLoopUnion o T T') :
    mk o X L R A T' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o X L R A T) := by
  have key : mk o X L R A T' +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o X L R A T = 0 :=
    (Submodule.Quotient.mk_eq_zero (TangleSkein.relSubmodule o X L R A)).2
      (Submodule.subset_span (Or.inr ⟨T, T', h, rfl⟩))
  exact eq_neg_of_add_eq_zero_left key

/-- Two linear maps on the skein module of tangles which agree on the classes of the stated
boundary tangles are equal. -/
theorem linearMap_ext_of_mk {M : Type*} [AddCommGroup M] [Module R M]
    {F G : TangleSkein o X L R A →ₗ[R] M}
    (h : ∀ T : StatedTangle I X L, F (mk o X L R A T) = G (mk o X L R A T)) : F = G := by
  refine LinearMap.ext_on_range
    (RelatorAlgebra.span_range_mk_single (TangleSkein.relSubmodule o X L R A)) fun q => ?_
  induction q using Quot.ind with | _ T =>
  exact h T

/-- **The universal property of the skein module of tangles.**  A function on stated boundary
tangles with values in a module which is invariant under isotopy and satisfies the skein
relation and the trivial loop relation induces a linear map on the skein module of tangles. -/
theorem exists_linearMap_of_relations {M : Type*} [AddCommGroup M] [Module R M]
    (f : StatedTangle I X L → M)
    (hiso : ∀ T T' : StatedTangle I X L, T.IsotopicB T' → f T = f T')
    (hskein : ∀ Tp TA TB : StatedTangle I X L, StatedTangle.IsSkeinTriple o Tp TA TB →
      f Tp = (A : R) • f TA + ((A⁻¹ : Rˣ) : R) • f TB)
    (hloop : ∀ T T' : StatedTangle I X L, StatedTangle.IsTrivialLoopUnion o T T' →
      f T' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f T)) :
    ∃ F : TangleSkein o X L R A →ₗ[R] M, ∀ T, F (mk o X L R A T) = f T := by
  let g : StatedTangle.Class I X L → M := Quot.lift f hiso
  have h3 : ∀ (x y z : StatedTangle.Class I X L) (a b : R),
      Finsupp.linearCombination R g
          (Finsupp.single x 1 - a • Finsupp.single y 1 - b • Finsupp.single z (1 : R)) =
        g x - a • g y - b • g z := fun x y z a b => by simp
  have h2 : ∀ (x y : StatedTangle.Class I X L) (d : R),
      Finsupp.linearCombination R g (Finsupp.single y 1 + d • Finsupp.single x (1 : R)) =
        g y + d • g x := fun x y d => by simp
  have hG : TangleSkein.relSubmodule o X L R A ≤ LinearMap.ker (Finsupp.linearCombination R g) := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨Tp, TA, TB, ht, rfl⟩ | ⟨T, T', ht, rfl⟩)
    · refine (h3 (Quot.mk _ Tp) (Quot.mk _ TA) (Quot.mk _ TB) _ _).trans ?_
      change f Tp - (A : R) • f TA - ((A⁻¹ : Rˣ) : R) • f TB = 0
      rw [hskein Tp TA TB ht]
      abel
    · refine (h2 (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
      change f T' + ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f T = 0
      rw [hloop T T' ht]
      abel
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R g) hG, fun T => ?_⟩
  refine ((TangleSkein.relSubmodule o X L R A).liftQ_apply (Finsupp.linearCombination R g)
    (Finsupp.single (Quot.mk _ T) 1)).trans ?_
  refine (Finsupp.linearCombination_single R (v := g) (1 : R) (Quot.mk _ T)).trans ?_
  rw [one_smul]

/-- Stacking induces a bilinear map on the skein module of tangles: it sends the classes of two
stated boundary tangles to the class of the stack of the first above the second. -/
theorem exists_bilinear_stack :
    ∃ m : TangleSkein o X L R A →ₗ[R] TangleSkein o X L R A →ₗ[R] TangleSkein o X L R A,
      ∀ T₁ T₂ : StatedTangle I X L,
        m (mk o X L R A T₁) (mk o X L R A T₂) = mk o X L R A (T₁.stack T₂) := by
  refine ⟨RelatorAlgebra.mul (TangleSkein.relSubmodule o X L R A)
    (TangleStack.mapDomain_mul_left_mem o R A) (TangleStack.mapDomain_mul_right_mem o R A),
    fun T₁ T₂ => ?_⟩
  refine (RelatorAlgebra.mul_mk_single (TangleSkein.relSubmodule o X L R A)
    (TangleStack.mapDomain_mul_left_mem o R A) (TangleStack.mapDomain_mul_right_mem o R A)
    (Quot.mk _ T₁) (Quot.mk _ T₂) 1 1).trans ?_
  rw [mul_one]
  rfl

end Universal

end TangleSkein

/-! ### The two surfaces as summands of their disjoint union -/

section Summands

variable {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂] (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)

omit [FiniteDimensional ℝ E] [Nonempty S₂] in
/-- The first surface is a summand of the disjoint union of two surfaces; the retraction sends
the second surface to a point. -/
theorem isSummand_inl :
    IsSummand o₁ (o₁.sum o₂) Sum.inl (Sum.elim id fun _ => Classical.arbitrary S₁) where
  contMDiff := ContMDiff.inl
  contMDiff_retraction := contMDiff_id.sumElim contMDiff_const
  leftInverse _ := rfl
  isClopen_range := isClopen_range_inl
  preserves := Manifold.Orientation.preserves_inl o₁ o₂
  boundary x hx := ModelWithCorners.boundaryPoint_inl x hx

omit [FiniteDimensional ℝ E] [Nonempty S₁] in
/-- The second surface is a summand of the disjoint union of two surfaces; the retraction sends
the first surface to a point. -/
theorem isSummand_inr :
    IsSummand o₂ (o₁.sum o₂) Sum.inr (Sum.elim (fun _ => Classical.arbitrary S₂) id) where
  contMDiff := ContMDiff.inr
  contMDiff_retraction := contMDiff_const.sumElim contMDiff_id
  leftInverse _ := rfl
  isClopen_range := isClopen_range_inr
  preserves := Manifold.Orientation.preserves_inr o₁ o₂
  boundary x hx := ModelWithCorners.boundaryPoint_inr x hx

end Summands

/-! ### Sets over the two parts of a disjoint union -/

section Sets

/-- The part over the range of an injective map `f` of a set over this range pushed along a
height change is the push of the set. -/
theorem preimage_prodMap_push_image {α γ : Type*} {f : α → γ} (hf : Injective f) (g : ℝ → ℝ)
    (A : Set (α × ℝ)) :
    Prod.map f (id : ℝ → ℝ) ⁻¹' (Prod.map (id : γ → γ) g '' (Prod.map f (id : ℝ → ℝ) '' A)) =
      Prod.map (id : α → α) g '' A := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    have h1 : f q.1 = f p.1 := congrArg Prod.fst h
    have h2 : g q.2 = p.2 := congrArg Prod.snd h
    exact ⟨q, hq, Prod.ext (hf h1) h2⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩

/-- A set over the range of a map, pushed along a height change, has no point over the range of
a map whose range is disjoint from the first. -/
theorem preimage_prodMap_push_image_of_disjoint {α β γ : Type*} {f : α → γ} {f' : β → γ}
    (hd : Disjoint (range f) (range f')) (g : ℝ → ℝ) (B : Set (β × ℝ)) :
    Prod.map f (id : ℝ → ℝ) ⁻¹' (Prod.map (id : γ → γ) g '' (Prod.map f' (id : ℝ → ℝ) '' B)) =
      ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p ⟨_, ⟨q, -, rfl⟩, h⟩
  exact disjoint_left.1 hd ⟨p.1, rfl⟩ ⟨q.1, congrArg Prod.fst h⟩

/-- A set of a thickened space is the union of its parts over the ranges of two maps with
complementary ranges. -/
theorem image_preimage_prodMap_union {α β γ : Type*} {f : α → γ} {f' : β → γ}
    (hc : IsCompl (range f) (range f')) (B : Set (γ × ℝ)) :
    Prod.map f (id : ℝ → ℝ) '' (Prod.map f (id : ℝ → ℝ) ⁻¹' B) ∪
      Prod.map f' (id : ℝ → ℝ) '' (Prod.map f' (id : ℝ → ℝ) ⁻¹' B) = B := by
  rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left]
  refine inter_eq_left.2 fun q _ => ?_
  rcases mem_range_prodMap_or_of_isCompl hc q with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- In a disjoint union, a point of the first summand that lies in a set `X` and a point of the
second summand have different connected components in `X`. -/
theorem connectedComponentIn_inl_ne_inr {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {X : Set (α ⊕ β)} {x : α} (hx : Sum.inl x ∈ X) (y : β) :
    connectedComponentIn X (Sum.inl x) ≠ connectedComponentIn X (Sum.inr y) := by
  intro h
  have hmem : (Sum.inl x : α ⊕ β) ∈ connectedComponentIn X (Sum.inr y) := by
    rw [← h]
    exact mem_connectedComponentIn hx
  rw [connectedComponentIn_image_of_isClopen_range Topology.IsOpenEmbedding.inr.isInducing
    isClopen_range_inr] at hmem
  obtain ⟨z, -, hz⟩ := hmem
  exact Sum.inr_ne_inl hz

end Sets

/-! ### Tangles of a disjoint union -/

section SumTangles

variable {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂] (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)
  {X : Set (S₁ ⊕ S₂)} {L : Type*}

omit [FiniteDimensional ℝ E] in
/-- A boundary point of the bands of a stated boundary tangle lies over the end locus. -/
theorem StatedTangle.fst_mem_of_mem_boundary {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    {Y : Set S} (T : StatedTangle I Y L) {p : S × ℝ} (hp : p ∈ T.1.1)
    (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : p.1 ∈ Y := by
  obtain ⟨n, m, c, a, σ, hc, hB, -⟩ := T.2
  rw [hB] at hp
  obtain ⟨j, t, ht, s, hs, rfl⟩ := hc.exists_end_of_mem_boundary hp hb
  exact (hc.2.1 j t ht s hs).1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S₁] [IsManifold I ∞ S₂] [Nonempty S₁]
  [Nonempty S₂] [ChartedSpace H S₂] in
/-- A boundary point of a tangle over the first surface and a point over the second surface do
not lie over one connected component of the end locus. -/
theorem StatedTangle.connectedComponentIn_ne_of_sum (T₁ : StatedTangle I (Sum.inl ⁻¹' X) L)
    {p : S₁ × ℝ} (hp : p ∈ T₁.1.1) (hpb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ))
    (q : S₂ × ℝ) :
    connectedComponentIn X (Prod.map (Sum.inl : S₁ → S₁ ⊕ S₂) (id : ℝ → ℝ) p).1 ≠
      connectedComponentIn X (Prod.map (Sum.inr : S₂ → S₁ ⊕ S₂) (id : ℝ → ℝ) q).1 :=
  connectedComponentIn_inl_ne_inr (T₁.fst_mem_of_mem_boundary hp hpb) q.1

/-- **The stack of a tangle over the first surface above a tangle over the second surface is
isotopic to their union**: no point of the first stands over a point of the second, and no end
of the first lies over the same component of the end locus as an end of the second. -/
theorem StatedTangle.stack_mapEmbedding_isotopic (T₁ : StatedTangle I (Sum.inl ⁻¹' X) L)
    (T₂ : StatedTangle I (Sum.inr ⁻¹' X) L) {T : StatedTangle I X L}
    (hT : T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1)
    (hT' : ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) :
    ((T₁.mapEmbedding ((isSummand_inl o₁ o₂).isMarkedEmbedding X)).stack
      (T₂.mapEmbedding ((isSummand_inr o₁ o₂).isMarkedEmbedding X))).IsotopicB T := by
  refine StatedTangle.stack_isotopic_union ?_ ?_ (Prod.ext hT (funext hT'))
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
    exact absurd h Sum.inl_ne_inr
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, -, rfl⟩ hpb - h
    exact absurd h (T₁.connectedComponentIn_ne_of_sum hp
      ((isSummand_inl o₁ o₂).prodMap_mem_boundary_iff.1 hpb) q)

include o₁ o₂ in
/-- **Unions exist.**  A stated boundary tangle over the first surface and one over the second
surface form together a stated boundary tangle of the thickened disjoint union, each end with
its label. -/
theorem StatedTangle.exists_sum_union (T₁ : StatedTangle I (Sum.inl ⁻¹' X) L)
    (T₂ : StatedTangle I (Sum.inr ⁻¹' X) L) :
    ∃ T : StatedTangle I X L,
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
      ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, hc₁, hB₁, he₁⟩ :=
    (T₁.mapEmbedding ((isSummand_inl o₁ o₂).isMarkedEmbedding X)).2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, hc₂, hB₂, he₂⟩ :=
    (T₂.mapEmbedding ((isSummand_inr o₁ o₂).isMarkedEmbedding X)).2
  rw [StatedTangle.mapEmbedding_fst] at hB₁ hB₂
  have hpar : IsTangleParam I X (Fin.append c₁ c₂) (Fin.append a₁ a₂) := by
    refine TangleStack.isTangleParam_append_of_ends hc₁ hc₂ ?_ ?_
    · rw [← hB₁, ← hB₂]
      refine disjoint_left.2 ?_
      rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
      exact Sum.inr_ne_inl (congrArg Prod.fst h)
    · rw [← hB₁, ← hB₂]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, -, rfl⟩ hpb - h
      exact absurd h (T₁.connectedComponentIn_ne_of_sum hp
        ((isSummand_inl o₁ o₂).prodMap_mem_boundary_iff.1 hpb) q)
  refine ⟨⟨(Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪ Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1,
    fun l => Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l),
    n₁ + n₂, m₁ + m₂, Fin.append c₁ c₂, Fin.append a₁ a₂, Fin.append σ₁ σ₂, hpar, ?_, ?_⟩,
    rfl, fun _ => rfl⟩
  · rw [TangleStack.bandSystemSet_append, hB₁, hB₂]
  · funext l
    rw [TangleStack.bandEnds_append, ← he₁, ← he₂]
    rfl

omit [FiniteDimensional ℝ E] in
/-- **Every tangle of the disjoint union is the union of its two parts**, the part over the
first surface and the part over the second, each end with its label. -/
theorem StatedTangle.sum_parts (T : StatedTangle I X L) :
    T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T.part (isSummand_inl o₁ o₂)).1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T.part (isSummand_inr o₁ o₂)).1.1 ∧
      ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T.part (isSummand_inl o₁ o₂)).1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T.part (isSummand_inr o₁ o₂)).1.2 l :=
  ⟨(image_preimage_prodMap_union isCompl_range_inl_range_inr _).symm,
    fun _ => (image_preimage_prodMap_union isCompl_range_inl_range_inr _).symm⟩

/-- The part over the first surface of the stack of a tangle over the first surface above a
tangle over the second is the stack of the first tangle above the empty tangle. -/
theorem StatedTangle.part_inl_stack (T₁ : StatedTangle I (Sum.inl ⁻¹' X) L)
    (T₂ : StatedTangle I (Sum.inr ⁻¹' X) L) :
    ((T₁.mapEmbedding ((isSummand_inl o₁ o₂).isMarkedEmbedding X)).stack
        (T₂.mapEmbedding ((isSummand_inr o₁ o₂).isMarkedEmbedding X))).part
        (isSummand_inl o₁ o₂) = T₁.stack (StatedTangle.empty I (Sum.inl ⁻¹' X) L) := by
  have hd : Disjoint (range (Sum.inl : S₁ → S₁ ⊕ S₂)) (range (Sum.inr : S₂ → S₁ ⊕ S₂)) :=
    isCompl_range_inl_range_inr.disjoint
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1) ∪
          Prod.map id Height.down '' (Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1)) =
      Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' ∅
    rw [preimage_union, preimage_prodMap_push_image Sum.inl_injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]
  · change Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l) ∪
          Prod.map id Height.down '' (Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l)) =
      Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' ∅
    rw [preimage_union, preimage_prodMap_push_image Sum.inl_injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]

/-- The part over the second surface of the stack of a tangle over the first surface above a
tangle over the second is the stack of the empty tangle above the second tangle. -/
theorem StatedTangle.part_inr_stack (T₁ : StatedTangle I (Sum.inl ⁻¹' X) L)
    (T₂ : StatedTangle I (Sum.inr ⁻¹' X) L) :
    ((T₁.mapEmbedding ((isSummand_inl o₁ o₂).isMarkedEmbedding X)).stack
        (T₂.mapEmbedding ((isSummand_inr o₁ o₂).isMarkedEmbedding X))).part
        (isSummand_inr o₁ o₂) = (StatedTangle.empty I (Sum.inr ⁻¹' X) L).stack T₂ := by
  have hd : Disjoint (range (Sum.inr : S₂ → S₁ ⊕ S₂)) (range (Sum.inl : S₁ → S₁ ⊕ S₂)) :=
    isCompl_range_inl_range_inr.disjoint.symm
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1) ∪
          Prod.map id Height.down '' (Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1)) =
      Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' T₂.1.1
    rw [preimage_union, preimage_prodMap_push_image Sum.inr_injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]
  · change Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l) ∪
          Prod.map id Height.down '' (Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l)) =
      Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' T₂.1.2 l
    rw [preimage_union, preimage_prodMap_push_image Sum.inr_injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]

end SumTangles

/-! ### The skein module of tangles of a disjoint union -/

namespace TangleSkein

section SumModule

variable {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂] (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)
  (X : Set (S₁ ⊕ S₂)) (L : Type*) (R : Type*) [CommRing R] (A : Rˣ)

/-- There is a linear map from the skein module of tangles of a disjoint union to the tensor
product of the skein modules of tangles of the two surfaces which sends the class of a tangle
to the tensor product of the classes of its parts over the two surfaces. -/
theorem exists_sumSplit :
    ∃ F : TangleSkein (o₁.sum o₂) X L R A →ₗ[R]
        TangleSkein o₁ (Sum.inl ⁻¹' X) L R A ⊗[R] TangleSkein o₂ (Sum.inr ⁻¹' X) L R A,
      ∀ T : StatedTangle I X L, F (mk (o₁.sum o₂) X L R A T) =
        mk o₁ (Sum.inl ⁻¹' X) L R A (T.part (isSummand_inl o₁ o₂)) ⊗ₜ[R]
          mk o₂ (Sum.inr ⁻¹' X) L R A (T.part (isSummand_inr o₁ o₂)) := by
  refine exists_linearMap_of_relations (o₁.sum o₂) X L R A _ (fun T T' h => ?_)
    (fun Tp TA TB h => ?_) (fun T T' h => ?_)
  · rw [mk_eq_of_isotopicB o₁ _ L R A (h.part (isSummand_inl o₁ o₂)),
      mk_eq_of_isotopicB o₂ _ L R A (h.part (isSummand_inr o₁ o₂))]
  · rcases h.part_cases (isSummand_inl o₁ o₂) (isSummand_inr o₁ o₂)
      isCompl_range_inl_range_inr with ⟨ht, eA, eB⟩ | ⟨ht, eA, eB⟩
    · rw [eA, eB, mk_of_isSkeinTriple o₁ _ L R A ht, TensorProduct.add_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    · rw [eA, eB, mk_of_isSkeinTriple o₂ _ L R A ht, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  · rcases h.part_cases (isSummand_inl o₁ o₂) (isSummand_inr o₁ o₂)
      isCompl_range_inl_range_inr with ⟨ht, e⟩ | ⟨ht, e⟩
    · rw [e, mk_of_isTrivialLoopUnion o₁ _ L R A ht, TensorProduct.neg_tmul,
        TensorProduct.smul_tmul']
    · rw [e, mk_of_isTrivialLoopUnion o₂ _ L R A ht, TensorProduct.tmul_neg,
        TensorProduct.tmul_smul]

/-- There is a linear map from the tensor product of the skein modules of tangles of two
surfaces to the skein module of tangles of their disjoint union which sends the tensor product
of the classes of two tangles to the class of the stack of their images. -/
theorem exists_sumUnion :
    ∃ G : TangleSkein o₁ (Sum.inl ⁻¹' X) L R A ⊗[R] TangleSkein o₂ (Sum.inr ⁻¹' X) L R A →ₗ[R]
        TangleSkein (o₁.sum o₂) X L R A,
      ∀ (T₁ : StatedTangle I (Sum.inl ⁻¹' X) L) (T₂ : StatedTangle I (Sum.inr ⁻¹' X) L),
        G (mk o₁ (Sum.inl ⁻¹' X) L R A T₁ ⊗ₜ[R] mk o₂ (Sum.inr ⁻¹' X) L R A T₂) =
          mk (o₁.sum o₂) X L R A
            ((T₁.mapEmbedding ((isSummand_inl o₁ o₂).isMarkedEmbedding X)).stack
              (T₂.mapEmbedding ((isSummand_inr o₁ o₂).isMarkedEmbedding X))) := by
  obtain ⟨ι₁, hι₁⟩ := exists_linearMap_of_relations o₁ (Sum.inl ⁻¹' X) L R A
    (fun T => mk (o₁.sum o₂) X L R A (T.mapEmbedding ((isSummand_inl o₁ o₂).isMarkedEmbedding X)))
    (fun _ _ h => mk_eq_of_isotopicB _ X L R A (h.mapEmbedding _))
    (fun _ _ _ h => mk_of_isSkeinTriple _ X L R A (h.mapEmbedding _))
    (fun _ _ h => mk_of_isTrivialLoopUnion _ X L R A (h.mapEmbedding _))
  obtain ⟨ι₂, hι₂⟩ := exists_linearMap_of_relations o₂ (Sum.inr ⁻¹' X) L R A
    (fun T => mk (o₁.sum o₂) X L R A (T.mapEmbedding ((isSummand_inr o₁ o₂).isMarkedEmbedding X)))
    (fun _ _ h => mk_eq_of_isotopicB _ X L R A (h.mapEmbedding _))
    (fun _ _ _ h => mk_of_isSkeinTriple _ X L R A (h.mapEmbedding _))
    (fun _ _ h => mk_of_isTrivialLoopUnion _ X L R A (h.mapEmbedding _))
  obtain ⟨m, hm⟩ := exists_bilinear_stack (o₁.sum o₂) X L R A
  refine ⟨TensorProduct.lift ((m.comp ι₁).compl₂ ι₂), fun T₁ T₂ => ?_⟩
  rw [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply, hι₁, hι₂, hm]

/-- **The skein module of tangles of a disjoint union is the tensor product** of the skein
modules of tangles of the two surfaces, for an end locus `X` of the disjoint union and its parts
in the two surfaces: there is a linear equivalence which sends the tensor product of the classes
of a stated boundary tangle `T₁` over the first surface and of a stated boundary tangle `T₂`
over the second to the class of their union, for every stated boundary tangle `T` of the
disjoint union which is this union, each end with its label. -/
theorem exists_linearEquiv_sum_preimage :
    ∃ e : (TangleSkein o₁ (Sum.inl ⁻¹' X) L R A ⊗[R] TangleSkein o₂ (Sum.inr ⁻¹' X) L R A) ≃ₗ[R]
        TangleSkein (o₁.sum o₂) X L R A,
      ∀ (T₁ : StatedTangle I (Sum.inl ⁻¹' X) L) (T₂ : StatedTangle I (Sum.inr ⁻¹' X) L)
        (T : StatedTangle I X L),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (mk o₁ (Sum.inl ⁻¹' X) L R A T₁ ⊗ₜ[R] mk o₂ (Sum.inr ⁻¹' X) L R A T₂) =
          mk (o₁.sum o₂) X L R A T := by
  obtain ⟨F, hF⟩ := exists_sumSplit o₁ o₂ X L R A
  obtain ⟨G, hG⟩ := exists_sumUnion o₁ o₂ X L R A
  have hGF : G ∘ₗ F = LinearMap.id := by
    refine linearMap_ext_of_mk (o₁.sum o₂) X L R A fun T => ?_
    rw [LinearMap.comp_apply, hF, hG, LinearMap.id_apply]
    exact mk_eq_of_isotopicB _ X L R A (StatedTangle.stack_mapEmbedding_isotopic o₁ o₂ _ _
      (StatedTangle.sum_parts o₁ o₂ T).1 (StatedTangle.sum_parts o₁ o₂ T).2)
  have hFG : F ∘ₗ G = LinearMap.id := by
    refine TensorProduct.ext (linearMap_ext_of_mk o₁ _ L R A fun T₁ =>
      linearMap_ext_of_mk o₂ _ L R A fun T₂ => ?_)
    change F (G (mk o₁ (Sum.inl ⁻¹' X) L R A T₁ ⊗ₜ[R] mk o₂ (Sum.inr ⁻¹' X) L R A T₂)) =
      mk o₁ (Sum.inl ⁻¹' X) L R A T₁ ⊗ₜ[R] mk o₂ (Sum.inr ⁻¹' X) L R A T₂
    rw [hG, hF, StatedTangle.part_inl_stack, StatedTangle.part_inr_stack,
      mk_eq_of_isotopicB o₁ _ L R A (StatedTangle.stack_empty_isotopic T₁),
      mk_eq_of_isotopicB o₂ _ L R A (StatedTangle.empty_stack_isotopic T₂)]
  refine ⟨LinearEquiv.ofLinearMap G F hGF hFG, fun T₁ T₂ T hT hT' => ?_⟩
  change G (mk o₁ (Sum.inl ⁻¹' X) L R A T₁ ⊗ₜ[R] mk o₂ (Sum.inr ⁻¹' X) L R A T₂) = _
  rw [hG]
  exact mk_eq_of_isotopicB _ X L R A (StatedTangle.stack_mapEmbedding_isotopic o₁ o₂ T₁ T₂ hT hT')

variable {X} in
/-- **The skein module of tangles of a disjoint union is the tensor product** of the skein
modules of tangles of the two surfaces, for end loci `X₁` and `X₂` of the two surfaces which are
the parts of an end locus `X` of the disjoint union: there is a linear equivalence which sends
the tensor product of the classes of a stated boundary tangle `T₁` of the first surface and of a
stated boundary tangle `T₂` of the second to the class of their union, for every stated boundary
tangle `T` of the disjoint union which is this union, each end with its label. -/
theorem exists_linearEquiv_sum {X₁ : Set S₁} {X₂ : Set S₂} (h₁ : Sum.inl ⁻¹' X = X₁)
    (h₂ : Sum.inr ⁻¹' X = X₂) :
    ∃ e : (TangleSkein o₁ X₁ L R A ⊗[R] TangleSkein o₂ X₂ L R A) ≃ₗ[R]
        TangleSkein (o₁.sum o₂) X L R A,
      ∀ (T₁ : StatedTangle I X₁ L) (T₂ : StatedTangle I X₂ L) (T : StatedTangle I X L),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (mk o₁ X₁ L R A T₁ ⊗ₜ[R] mk o₂ X₂ L R A T₂) = mk (o₁.sum o₂) X L R A T := by
  subst h₁ h₂
  exact exists_linearEquiv_sum_preimage o₁ o₂ X L R A

end SumModule

end TangleSkein

/-! ### Stated tangles of surfaces: ends over the boundary -/

section Boundary

variable {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂] (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S₁] [IsManifold I ∞ S₂] [Nonempty S₁]
  [Nonempty S₂] in
/-- The boundary points of a disjoint union that lie in the first surface are the boundary
points of the first surface. -/
theorem preimage_inl_boundary_sum :
    Sum.inl ⁻¹' I.boundary (S₁ ⊕ S₂) = I.boundary S₁ := by
  rw [ModelWithCorners.boundary_disjointUnion, preimage_union,
    preimage_image_eq _ Sum.inl_injective, preimage_inl_image_inr, union_empty]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S₁] [IsManifold I ∞ S₂] [Nonempty S₁]
  [Nonempty S₂] in
/-- The boundary points of a disjoint union that lie in the second surface are the boundary
points of the second surface. -/
theorem preimage_inr_boundary_sum :
    Sum.inr ⁻¹' I.boundary (S₁ ⊕ S₂) = I.boundary S₂ := by
  rw [ModelWithCorners.boundary_disjointUnion, preimage_union,
    preimage_image_eq _ Sum.inr_injective, preimage_inr_image_inl, empty_union]

/-- **The disjoint union of two surfaces: the stated tangles.**  For the stated tangles of
surfaces, with ends over the boundaries and the two signs as states, the skein module of tangles
of the disjoint union of two non-empty oriented surfaces is the tensor product of those of the
two surfaces: there is a linear equivalence which sends the tensor product of the classes of a
stated tangle `T₁` of the first surface and of a stated tangle `T₂` of the second to the class
of every stated tangle `T` of the disjoint union which is their union, each end with its
state. -/
theorem TangleSkein.exists_linearEquiv_sum_boundary (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : (TangleSkein o₁ (I.boundary S₁) ℤˣ R A ⊗[R] TangleSkein o₂ (I.boundary S₂) ℤˣ R A) ≃ₗ[R]
        TangleSkein (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) ℤˣ R A,
      ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂)
        (T : StatedSurfaceTangle I (S₁ ⊕ S₂)),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (TangleSkein.mk o₁ (I.boundary S₁) ℤˣ R A T₁ ⊗ₜ[R]
            TangleSkein.mk o₂ (I.boundary S₂) ℤˣ R A T₂) =
          TangleSkein.mk (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) ℤˣ R A T :=
  TangleSkein.exists_linearEquiv_sum o₁ o₂ ℤˣ R A preimage_inl_boundary_sum
    preimage_inr_boundary_sum

include o₁ o₂ in
/-- Two stated tangles of two non-empty oriented surfaces form together a stated tangle of the
disjoint union of the surfaces, each end with its state. -/
theorem StatedTangle.exists_sum_union_boundary (T₁ : StatedSurfaceTangle I S₁)
    (T₂ : StatedSurfaceTangle I S₂) :
    ∃ T : StatedSurfaceTangle I (S₁ ⊕ S₂),
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
      ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l := by
  have key : ∀ (X₁ : Set S₁) (X₂ : Set S₂), Sum.inl ⁻¹' I.boundary (S₁ ⊕ S₂) = X₁ →
      Sum.inr ⁻¹' I.boundary (S₁ ⊕ S₂) = X₂ → ∀ (T₁ : StatedTangle I X₁ ℤˣ)
      (T₂ : StatedTangle I X₂ ℤˣ), ∃ T : StatedSurfaceTangle I (S₁ ⊕ S₂),
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
      ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l := by
    rintro _ _ rfl rfl T₁ T₂
    exact StatedTangle.exists_sum_union o₁ o₂ T₁ T₂
  exact key _ _ preimage_inl_boundary_sum preimage_inr_boundary_sum T₁ T₂

/-- **The isomorphism of the disjoint union is natural**: exactly one linear equivalence
between the tensor product of the skein modules of the stated tangles of two non-empty oriented
surfaces and the skein module of the stated tangles of their disjoint union sends the tensor
product of the classes of two stated tangles to the class of their union. -/
theorem TangleSkein.existsUnique_linearEquiv_sum_boundary (R : Type*) [CommRing R] (A : Rˣ) :
    ∃! e : (TangleSkein o₁ (I.boundary S₁) ℤˣ R A ⊗[R] TangleSkein o₂ (I.boundary S₂) ℤˣ R A) ≃ₗ[R]
        TangleSkein (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) ℤˣ R A,
      ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂)
        (T : StatedSurfaceTangle I (S₁ ⊕ S₂)),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (TangleSkein.mk o₁ (I.boundary S₁) ℤˣ R A T₁ ⊗ₜ[R]
            TangleSkein.mk o₂ (I.boundary S₂) ℤˣ R A T₂) =
          TangleSkein.mk (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) ℤˣ R A T := by
  obtain ⟨e, he⟩ := TangleSkein.exists_linearEquiv_sum_boundary o₁ o₂ R A
  refine ⟨e, he, fun e' he' => ?_⟩
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext
    (TangleSkein.linearMap_ext_of_mk o₁ _ ℤˣ R A fun T₁ =>
      TangleSkein.linearMap_ext_of_mk o₂ _ ℤˣ R A fun T₂ => ?_))
  obtain ⟨T, hT, hT'⟩ := StatedTangle.exists_sum_union_boundary o₁ o₂ T₁ T₂
  exact (he' T₁ T₂ T hT hT').trans (he T₁ T₂ T hT hT').symm

omit [FiniteDimensional ℝ E] in
include o₁ o₂ in
/-- Every stated tangle of the disjoint union of two non-empty oriented surfaces is the union of
a stated tangle of the first surface and a stated tangle of the second, each end with its
state. -/
theorem StatedTangle.exists_sum_parts_boundary (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) :
    ∃ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂),
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
      ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l := by
  have key : ∀ (X₁ : Set S₁) (X₂ : Set S₂), Sum.inl ⁻¹' I.boundary (S₁ ⊕ S₂) = X₁ →
      Sum.inr ⁻¹' I.boundary (S₁ ⊕ S₂) = X₂ → ∃ (T₁ : StatedTangle I X₁ ℤˣ)
      (T₂ : StatedTangle I X₂ ℤˣ),
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
      ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l := by
    rintro _ _ rfl rfl
    exact ⟨_, _, StatedTangle.sum_parts o₁ o₂ T⟩
  exact key _ _ preimage_inl_boundary_sum preimage_inr_boundary_sum

end Boundary

end Skein
