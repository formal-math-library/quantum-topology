import Canon.RingTheory.RouquierComplex

/-!
# Graded bimodules: homogeneous components, sub-bimodules and quotients
-/

open CategoryTheory MulOpposite

namespace GradedBimod

/-- A family of additive subgroups indexed by the integers decomposes the group as soon as there
are additive maps `p i` with values in the `i`-th subgroup, equal to the identity on it and to
zero on the others, whose sum over some finite set of indices is the identity at each element. -/
theorem isInternal_of_proj {X : Type*} [AddCommGroup X] (A : ℤ → AddSubgroup X)
    (p : ℤ → X →+ X) (hmem : ∀ i x, p i x ∈ A i) (hsame : ∀ i, ∀ x ∈ A i, p i x = x)
    (hne : ∀ i j, i ≠ j → ∀ x ∈ A j, p i x = 0)
    (hsum : ∀ x, ∃ s : Finset ℤ, ∑ i ∈ s, p i x = x) : DirectSum.IsInternal A := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    refine DFinsupp.ext fun j => Subtype.ext ?_
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hy
    have h1 := congrArg (p j) hy
    rw [map_sum, map_zero, Finset.sum_eq_single j] at h1
    · rwa [hsame j _ (y j).2] at h1
    · intro i _ hi
      exact hne j i (Ne.symm hi) _ (y i).2
    · intro hj
      rw [DFinsupp.notMem_support_iff] at hj
      rw [hj]
      simp
  · intro x
    obtain ⟨s, hs⟩ := hsum x
    refine ⟨∑ i ∈ s, DirectSum.of (fun i => A i) i ⟨p i x, hmem i x⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact hs

end GradedBimod

namespace GradedBimodCat

universe u

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Two morphisms of graded bimodules with the same values are equal. -/
theorem hom_ext {M N : GradedBimodCat 𝒜} {f g : M ⟶ N} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (AddMonoidHom.ext h)

open Classical in
/-- The homogeneous component of degree `i` of the elements of a graded bimodule. -/
noncomputable def proj (M : GradedBimodCat 𝒜) (i : ℤ) : M.carrier →+ M.carrier :=
  letI := M.isGrading.1.chooseDecomposition
  { toFun := fun x => (DirectSum.decompose M.piece x i : M.carrier)
    map_zero' := by simp
    map_add' := fun x y => by simp }

/-- The homogeneous component of degree `i` lies in the piece of degree `i`. -/
theorem proj_mem (M : GradedBimodCat 𝒜) (i : ℤ) (x : M.carrier) : M.proj i x ∈ M.piece i :=
  SetLike.coe_mem _

/-- The homogeneous component of degree `i` of an element of degree `i` is the element. -/
theorem proj_of_mem (M : GradedBimodCat 𝒜) {i : ℤ} {x : M.carrier} (hx : x ∈ M.piece i) :
    M.proj i x = x := by
  classical
  let _ := M.isGrading.1.chooseDecomposition
  exact DirectSum.decompose_of_mem_same M.piece hx

/-- The homogeneous component of degree `i` of an element of another degree is zero. -/
theorem proj_of_mem_ne (M : GradedBimodCat 𝒜) {i j : ℤ} (hij : i ≠ j) {x : M.carrier}
    (hx : x ∈ M.piece j) : M.proj i x = 0 := by
  classical
  let _ := M.isGrading.1.chooseDecomposition
  exact DirectSum.decompose_of_mem_ne M.piece hx (Ne.symm hij)

/-- Every element of a graded bimodule is the sum of its homogeneous components over any large
enough finite set of degrees. -/
theorem exists_sum_proj (M : GradedBimodCat 𝒜) (x : M.carrier) :
    ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∑ i ∈ t, M.proj i x = x := by
  classical
  let _ := M.isGrading.1.chooseDecomposition
  refine ⟨(DirectSum.decompose M.piece x).support, fun t ht => ?_⟩
  rw [← Finset.sum_subset ht fun i _ hi => ?_]
  · exact DirectSum.sum_support_decompose M.piece x
  · rw [DFinsupp.notMem_support_iff] at hi
    change ((DirectSum.decompose M.piece x i : M.piece i) : M.carrier) = 0
    rw [hi]
    rfl

/-- Induction over the elements of a graded bimodule: a property that holds for zero and for the
homogeneous elements and is preserved by sums holds for all elements. -/
theorem induction_on (M : GradedBimodCat 𝒜) {motive : M.carrier → Prop} (zero : motive 0)
    (homogeneous : ∀ i, ∀ x ∈ M.piece i, motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : M.carrier) : motive x := by
  classical
  let _ := M.isGrading.1.chooseDecomposition
  exact DirectSum.Decomposition.inductionOn M.piece zero (fun m => homogeneous _ m.1 m.2) add x

/-- A morphism of graded bimodules commutes with the homogeneous components. -/
theorem map_proj {M N : GradedBimodCat 𝒜} (f : M ⟶ N) (i : ℤ) (x : M.carrier) :
    f.1 (M.proj i x) = N.proj i (f.1 x) := by
  induction x using M.induction_on with
  | zero => simp
  | homogeneous j x hx =>
    by_cases hij : i = j
    · subst hij
      rw [M.proj_of_mem hx, N.proj_of_mem (f.2.2.2 i x hx)]
    · rw [M.proj_of_mem_ne hij hx, N.proj_of_mem_ne hij (f.2.2.2 j x hx), map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- A homogeneous element whose image under an injective morphism has degree `j` has degree
`j`. -/
theorem mem_piece_of_map_mem {M N : GradedBimodCat 𝒜} (f : M ⟶ N)
    (hf : Function.Injective f.1) {j : ℤ} {x : M.carrier} (hx : f.1 x ∈ N.piece j) :
    x ∈ M.piece j := by
  have h : M.proj j x = x := hf (by rw [map_proj, N.proj_of_mem hx])
  rw [← h]
  exact M.proj_mem j x


/-! ### Sub-bimodules -/

section Sub

variable (M : GradedBimodCat 𝒜) (K : AddSubgroup M.carrier)
  (h₁ : ∀ (r : R), ∀ x ∈ K, r • x ∈ K) (h₂ : ∀ (r : R), ∀ x ∈ K, op r • x ∈ K)
  (h₃ : ∀ i, ∀ x ∈ K, M.proj i x ∈ K)

/-- The graded sub-bimodule on an additive subgroup that is stable under both actions and
contains the homogeneous components of its elements: the piece of degree `d` consists of its
elements of degree `d`. -/
def sub : GradedBimodCat 𝒜 :=
  letI : SMul R K := ⟨fun r x => ⟨r • x.1, h₁ r x.1 x.2⟩⟩
  letI : SMul Rᵐᵒᵖ K := ⟨fun r x => ⟨r • x.1, h₂ r.unop x.1 x.2⟩⟩
  letI : Module R K := Function.Injective.module R K.subtype Subtype.val_injective fun _ _ => rfl
  letI : Module Rᵐᵒᵖ K :=
    Function.Injective.module Rᵐᵒᵖ K.subtype Subtype.val_injective fun _ _ => rfl
  { carrier := K
    smulCommClass := ⟨fun r s x => Subtype.ext (smul_comm r s x.1)⟩
    piece := fun d => (M.piece d).addSubgroupOf K
    isGrading := by
      refine ⟨GradedBimod.isInternal_of_proj _
        (fun i => ((M.proj i).comp K.subtype).codRestrict K fun x => h₃ i x.1 x.2)
        (fun i x => M.proj_mem i x.1) (fun i x hx => Subtype.ext (M.proj_of_mem hx))
        (fun i j hij x hx => Subtype.ext (M.proj_of_mem_ne hij hx)) (fun x => ?_),
        fun hr hm => M.isGrading.2.1 hr hm, fun hr hm => M.isGrading.2.2 hr hm⟩
      obtain ⟨s, hs⟩ := M.exists_sum_proj x.1
      refine ⟨s, Subtype.ext ?_⟩
      rw [← hs s subset_rfl]
      exact map_sum K.subtype _ s }

/-- The inclusion of a graded sub-bimodule. -/
def subι : M.sub K h₁ h₂ h₃ ⟶ M :=
  ⟨K.subtype, fun _ _ => rfl, fun _ _ => rfl, fun _ _ hx => hx⟩

/-- A morphism with values in a graded sub-bimodule factors through it. -/
def subLift {W : GradedBimodCat 𝒜} (g : W ⟶ M) (hg : ∀ x, g.1 x ∈ K) : W ⟶ M.sub K h₁ h₂ h₃ :=
  ⟨g.1.codRestrict K hg, fun r x => Subtype.ext (g.2.1 r x), fun r x => Subtype.ext (g.2.2.1 r x),
    fun j x hx => g.2.2.2 j x hx⟩

end Sub

/-! ### Quotients -/

section Quot

variable (M : GradedBimodCat 𝒜) (L : AddSubgroup M.carrier)
  (h₁ : ∀ (r : R), ∀ x ∈ L, r • x ∈ L) (h₂ : ∀ (r : R), ∀ x ∈ L, op r • x ∈ L)
  (h₃ : ∀ i, ∀ x ∈ L, M.proj i x ∈ L)

/-- The graded quotient bimodule by an additive subgroup that is stable under both actions and
contains the homogeneous components of its elements: the piece of degree `d` consists of the
classes of the elements of degree `d`. -/
def quot : GradedBimodCat 𝒜 :=
  letI : SMul R (M.carrier ⧸ L) := ⟨fun r =>
    QuotientAddGroup.map L L (DistribSMul.toAddMonoidHom M.carrier r) fun x hx => h₁ r x hx⟩
  letI : SMul Rᵐᵒᵖ (M.carrier ⧸ L) := ⟨fun r =>
    QuotientAddGroup.map L L (DistribSMul.toAddMonoidHom M.carrier r) fun x hx =>
      h₂ r.unop x hx⟩
  letI : Module R (M.carrier ⧸ L) := Function.Surjective.module R (QuotientAddGroup.mk' L)
    (QuotientAddGroup.mk'_surjective L) fun _ _ => rfl
  letI : Module Rᵐᵒᵖ (M.carrier ⧸ L) := Function.Surjective.module Rᵐᵒᵖ (QuotientAddGroup.mk' L)
    (QuotientAddGroup.mk'_surjective L) fun _ _ => rfl
  { carrier := M.carrier ⧸ L
    smulCommClass := ⟨fun r s x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => exact congrArg (QuotientAddGroup.mk' L) (smul_comm r s x)⟩
    piece := fun d => (M.piece d).map (QuotientAddGroup.mk' L)
    isGrading := by
      refine ⟨GradedBimod.isInternal_of_proj _
        (fun i => QuotientAddGroup.map L L (M.proj i) fun x hx => h₃ i x hx) (fun i x => ?_)
        (fun i x hx => ?_) (fun i j hij x hx => ?_) (fun x => ?_), ?_, ?_⟩
      · induction x using QuotientAddGroup.induction_on with
        | H x => exact AddSubgroup.mem_map_of_mem _ (M.proj_mem i x)
      · obtain ⟨y, hy, rfl⟩ := hx
        exact congrArg (QuotientAddGroup.mk' L) (M.proj_of_mem hy)
      · obtain ⟨y, hy, rfl⟩ := hx
        exact (congrArg (QuotientAddGroup.mk' L) (M.proj_of_mem_ne hij hy)).trans (map_zero _)
      · induction x using QuotientAddGroup.induction_on with
        | H x =>
          obtain ⟨s, hs⟩ := M.exists_sum_proj x
          refine ⟨s, ?_⟩
          exact (map_sum (QuotientAddGroup.mk' L) _ s).symm.trans
            (congrArg (QuotientAddGroup.mk' L) (hs s subset_rfl))
      · rintro i j r _ hr ⟨y, hy, rfl⟩
        exact AddSubgroup.mem_map_of_mem _ (M.isGrading.2.1 hr hy)
      · rintro i j r _ hr ⟨y, hy, rfl⟩
        exact AddSubgroup.mem_map_of_mem _ (M.isGrading.2.2 hr hy) }

/-- The projection onto a graded quotient bimodule. -/
def quotπ : M ⟶ M.quot L h₁ h₂ h₃ :=
  ⟨QuotientAddGroup.mk' L, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ hx => AddSubgroup.mem_map_of_mem _ hx⟩

/-- A morphism that vanishes on the subgroup factors through the graded quotient bimodule. -/
def quotDesc {Z : GradedBimodCat 𝒜} (g : M ⟶ Z) (hg : ∀ x ∈ L, g.1 x = 0) :
    M.quot L h₁ h₂ h₃ ⟶ Z :=
  ⟨QuotientAddGroup.lift L g.1 fun x hx => hg x hx, fun r x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => exact g.2.1 r x, fun r x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => exact g.2.2.1 r x, by
      rintro j _ ⟨y, hy, rfl⟩
      exact g.2.2.2 j y hy⟩

end Quot

end GradedBimodCat
