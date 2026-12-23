/-
The classes of the connected components of a closed oriented manifold.
-/
import Canon.Bordism.DiffeoClass
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Closed manifolds up to diffeomorphism and their connected components

Counting, for each class, the connected components of that class gives an injective map from the
classes of closed oriented manifolds to finitely supported natural-valued functions which carries
disjoint union to addition: the classes form a submonoid of a free commutative monoid.

## Main definitions

* `BordismB.ClosedOrientedManifold.componentClass M x`: the class of the component of `x`.
* `BordismB.ClosedOrientedManifold.componentCount M`: the number of components of each class.
* `BordismB.DiffeoClass.componentCount`: the same count on classes.

## Main results

* `BordismB.ClosedOrientedManifold.componentCount_eq_add`: counts add over a partition into two
  embedded pieces.
* `BordismB.DiffeoClass.componentCount_injective`: equal counts give diffeomorphic manifolds.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

variable {n : ℕ} (M : ClosedOrientedManifold n)

instance locallyConnectedSpace_carrier : LocallyConnectedSpace M.carrier :=
  ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M.carrier

instance finite_connectedComponents_carrier : Finite (ConnectedComponents M.carrier) := by
  have : DiscreteTopology (ConnectedComponents M.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : CompactSpace (ConnectedComponents M.carrier) := Quotient.compactSpace
  exact finite_of_compact_of_discrete

/-- The component of a point, as an open subset. -/
def componentOpens (x : M.carrier) : Opens M.carrier :=
  ⟨connectedComponent x, isOpen_connectedComponent⟩

/-- The class of the connected component of a point, as a manifold of its own. -/
def componentClass (x : M.carrier) : DiffeoClass n :=
  DiffeoClass.mk (M.restrictOpens (M.componentOpens x) isClosed_connectedComponent)

/-- An injective orientation-preserving local diffeomorphism of closed manifolds carries each
component onto a component of the same class. -/
theorem componentClass_map {A M : ClosedOrientedManifold n} {f : A.carrier → M.carrier}
    (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f) (hinj : Injective f)
    (hpres : A.orientation.Preserves M.orientation f) (x : A.carrier) :
    f '' connectedComponent x = connectedComponent (f x) ∧
      M.componentClass (f x) = A.componentClass x := by
  have hclopen : IsClopen (f '' connectedComponent x) :=
    ⟨(isClosed_connectedComponent.isCompact.image hf.contMDiff.continuous).isClosed,
      hf.isOpenMap _ isOpen_connectedComponent⟩
  have himg : f '' connectedComponent x = connectedComponent (f x) :=
    Subset.antisymm
      ((isPreconnected_connectedComponent.image f hf.contMDiff.continuous.continuousOn).subset_connectedComponent
        (mem_image_of_mem f mem_connectedComponent))
      (hclopen.connectedComponent_subset (mem_image_of_mem f mem_connectedComponent))
  refine ⟨himg, (DiffeoClass.mk_eq_mk.2 ?_).symm⟩
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (V := A.componentOpens x)
    (U := M.componentOpens (f x)) (fun y _ => hf y) hinj.injOn himg
  exact ⟨Φ, Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
    (fun v => Φ.mdifferentiable (by simp) v) (fun y _ => hf.mdifferentiable (by simp) y)
    fun y _ => hpres y⟩

/-- The points of one component give the same class. -/
theorem componentClass_congr {x y : M.carrier}
    (h : connectedComponent x = connectedComponent y) :
    M.componentClass x = M.componentClass y := by
  have key : ∀ (U V : Opens M.carrier) (hU : IsClosed (U : Set M.carrier))
      (hV : IsClosed (V : Set M.carrier)), U = V →
        DiffeoClass.mk (M.restrictOpens U hU) = DiffeoClass.mk (M.restrictOpens V hV) := by
    rintro U _ hU hV rfl
    rfl
  exact key _ _ _ _ (Opens.ext h)

/-- The class of a component, as a function on the components. -/
def componentClassMap : ConnectedComponents M.carrier → DiffeoClass n :=
  Quotient.lift M.componentClass fun _ _ h => M.componentClass_congr h

/-- For each class, the number of components of that class. -/
def componentCount : DiffeoClass n →₀ ℕ :=
  letI := Fintype.ofFinite (ConnectedComponents M.carrier)
  ∑ q : ConnectedComponents M.carrier, Finsupp.single (M.componentClassMap q) 1

variable {M}

/-- The count adds over two embedded closed pieces which partition a manifold. -/
theorem componentCount_eq_add {A B M : ClosedOrientedManifold n} {f : A.carrier → M.carrier}
    {g : B.carrier → M.carrier} (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f) (hfi : Injective f)
    (hfp : A.orientation.Preserves M.orientation f)
    (hg : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ g) (hgi : Injective g)
    (hgp : B.orientation.Preserves M.orientation g) (hdisj : Disjoint (range f) (range g))
    (hcov : range f ∪ range g = univ) :
    M.componentCount = A.componentCount + B.componentCount := by
  let := Fintype.ofFinite (ConnectedComponents M.carrier)
  let := Fintype.ofFinite (ConnectedComponents A.carrier)
  let := Fintype.ofFinite (ConnectedComponents B.carrier)
  let Φ : ConnectedComponents A.carrier ⊕ ConnectedComponents B.carrier →
      ConnectedComponents M.carrier :=
    Sum.elim hf.contMDiff.continuous.connectedComponentsMap
      hg.contMDiff.continuous.connectedComponentsMap
  have hΦ : Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) h <;>
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a <;>
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      · have h' : f y ∈ connectedComponent (f x) := by
          rw [ConnectedComponents.coe_eq_coe.1 h]; exact mem_connectedComponent
        rw [← (componentClass_map hf hfi hfp x).1, hfi.mem_set_image] at h'
        exact congrArg Sum.inl
          (ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq h'))
      · have h' : g y ∈ connectedComponent (f x) := by
          rw [ConnectedComponents.coe_eq_coe.1 h]; exact mem_connectedComponent
        rw [← (componentClass_map hf hfi hfp x).1] at h'
        exact absurd (mem_range_self y) (disjoint_left.1 hdisj (image_subset_range _ _ h'))
      · have h' : f y ∈ connectedComponent (g x) := by
          rw [ConnectedComponents.coe_eq_coe.1 h]; exact mem_connectedComponent
        rw [← (componentClass_map hg hgi hgp x).1] at h'
        exact absurd (image_subset_range _ _ h') (disjoint_left.1 hdisj (mem_range_self y))
      · have h' : g y ∈ connectedComponent (g x) := by
          rw [ConnectedComponents.coe_eq_coe.1 h]; exact mem_connectedComponent
        rw [← (componentClass_map hg hgi hgp x).1, hgi.mem_set_image] at h'
        exact congrArg Sum.inr
          (ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq h'))
    · intro q
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe q
      have hz : z ∈ range f ∪ range g := hcov ▸ mem_univ z
      rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨Sum.inl (ConnectedComponents.mk x), rfl⟩
      · exact ⟨Sum.inr (ConnectedComponents.mk x), rfl⟩
  unfold componentCount
  rw [← hΦ.sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr (Finset.ext fun _ => by simp) fun q _ => ?_)
    (Finset.sum_congr (Finset.ext fun _ => by simp) fun q _ => ?_)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    exact congrArg (Finsupp.single · 1) (componentClass_map hf hfi hfp x).2
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    exact congrArg (Finsupp.single · 1) (componentClass_map hg hgi hgp x).2

/-- A manifold without points has no components. -/
theorem componentCount_of_isEmpty [IsEmpty M.carrier] : M.componentCount = 0 := by
  have : IsEmpty (ConnectedComponents M.carrier) :=
    ⟨fun q => isEmptyElim (ConnectedComponents.surjective_coe q).choose⟩
  unfold componentCount
  exact Finset.sum_eq_zero fun q _ => isEmptyElim q

/-- The count is an invariant of orientation-preserving diffeomorphism. -/
theorem componentCount_eq_of_diffeomorphic {A M : ClosedOrientedManifold n}
    (h : A.orientation.Diffeomorphic M.orientation) : A.componentCount = M.componentCount := by
  obtain ⟨f, hf⟩ := h
  let g : (empty n).carrier → M.carrier := isEmptyElim
  have hg : range g = ∅ := range_eq_empty g
  have h := componentCount_eq_add (f := f) (g := g) f.isLocalDiffeomorph f.injective hf
    (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
    (by rw [hg]; exact disjoint_empty _)
    (by rw [hg, union_empty]; exact f.surjective.range_eq)
  rw [h, componentCount_of_isEmpty (M := empty n), add_zero]

/-- The count of a disjoint union is the sum of the counts. -/
theorem componentCount_sum (A B : ClosedOrientedManifold n) :
    (A.sum B).componentCount = A.componentCount + B.componentCount :=
  componentCount_eq_add (f := Sum.inl) (g := Sum.inr) (fun x => isLocalDiffeomorphAt_inl x)
    Sum.inl_injective (Manifold.Orientation.preserves_inl _ _) (fun x => isLocalDiffeomorphAt_inr x)
    Sum.inr_injective (Manifold.Orientation.preserves_inr _ _)
    isCompl_range_inl_range_inr.disjoint (range_inl_union_range_inr)

/-- A connected manifold has one component, itself. -/
theorem componentCount_of_connectedSpace (C : ClosedOrientedManifold n)
    [ConnectedSpace C.carrier] : C.componentCount = Finsupp.single (DiffeoClass.mk C) 1 := by
  obtain ⟨x⟩ := (inferInstance : ConnectedSpace C.carrier).toNonempty
  have : Subsingleton (ConnectedComponents C.carrier) := inferInstance
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  unfold componentCount
  rw [Fintype.sum_subsingleton _ (ConnectedComponents.mk x)]
  refine congrArg (Finsupp.single · 1) ?_
  have hmem : ∀ z : C.carrier, z ∈ C.componentOpens x := fun z => by
    change z ∈ connectedComponent x
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have hbij : Bijective (Subtype.val : C.componentOpens x → C.carrier) :=
    ⟨Subtype.val_injective, fun z => ⟨⟨z, hmem z⟩, rfl⟩⟩
  exact DiffeoClass.mk_eq_mk.2
    ⟨(Manifold.isLocalDiffeomorph_subtype_val (n := ∞) _).diffeomorphOfBijective hbij,
      C.orientation.restrictOpens_preserves _⟩

/-- Manifolds with the same counts are diffeomorphic as oriented manifolds. -/
theorem mk_eq_mk_of_componentCount_eq {M N : ClosedOrientedManifold n}
    (h : M.componentCount = N.componentCount) : DiffeoClass.mk M = DiffeoClass.mk N := by
  classical
  induction M using induction_on_components generalizing N with
  | hdiff M M' φ hφ ih =>
    have hMM' : DiffeoClass.mk M = DiffeoClass.mk M' := DiffeoClass.mk_eq_mk.2 ⟨φ, hφ⟩
    exact hMM' ▸ ih ((componentCount_eq_of_diffeomorphic ⟨φ, hφ⟩).trans h)
  | hempty =>
    rw [componentCount_of_isEmpty (M := empty n)] at h
    have : IsEmpty N.carrier := ⟨fun y => by
      let := Fintype.ofFinite (ConnectedComponents N.carrier)
      unfold componentCount at h
      have h' := DFunLike.congr_fun h (N.componentClass y)
      rw [Finsupp.zero_apply, Finsupp.finsetSum_apply, eq_comm] at h'
      have := (Finset.sum_eq_zero_iff.1 h') (ConnectedComponents.mk y) (Finset.mem_univ _)
      change Finsupp.single (N.componentClass y) 1 (N.componentClass y) = 0 at this
      simp at this⟩
    let φ : (empty n).carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N.carrier :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun x => isEmptyElim x
        contMDiff_invFun := fun x => isEmptyElim x }
    exact DiffeoClass.mk_eq_mk.2 ⟨φ, Manifold.Orientation.preserves_of_isEmpty _ _ _⟩
  | hsum C M' hC ih =>
    rw [componentCount_sum, componentCount_of_connectedSpace C] at h
    obtain ⟨y, hy⟩ : ∃ y : N.carrier, N.componentClass y = DiffeoClass.mk C := by
      by_contra hne
      let := Fintype.ofFinite (ConnectedComponents N.carrier)
      have h' := DFunLike.congr_fun h (DiffeoClass.mk C)
      unfold componentCount at h'
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply] at h'
      have hz : ∀ q : ConnectedComponents N.carrier,
          Finsupp.single (N.componentClassMap q) 1 (DiffeoClass.mk C) = 0 := fun q => by
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe q
        exact Finsupp.single_eq_of_ne fun e => hne ⟨z, e.symm⟩
      rw [Finset.sum_eq_zero fun q _ => hz q] at h'
      omega
    let U : Opens N.carrier := N.componentOpens y
    let V : Opens N.carrier :=
      ⟨(connectedComponent y)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
    have hVc : IsClosed (V : Set N.carrier) := isOpen_connectedComponent.isClosed_compl
    obtain ⟨φ, hφ⟩ := N.exists_diffeomorph_sum_restrictOpens U V isClosed_connectedComponent hVc rfl
    have hN : DiffeoClass.mk ((N.restrictOpens U isClosed_connectedComponent).sum
        (N.restrictOpens V hVc)) = DiffeoClass.mk N := DiffeoClass.mk_eq_mk.2 ⟨φ, hφ⟩
    have hU : ConnectedSpace (N.restrictOpens U isClosed_connectedComponent).carrier :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := y))
    rw [← componentCount_eq_of_diffeomorphic ⟨φ, hφ⟩, componentCount_sum,
      componentCount_of_connectedSpace (N.restrictOpens U isClosed_connectedComponent)] at h
    change _ = Finsupp.single (N.componentClass y) 1 + _ at h
    rw [hy] at h
    have hrest := ih (add_left_cancel h)
    rw [← hN, ← DiffeoClass.disjointUnion_mk, ← DiffeoClass.disjointUnion_mk, hrest]
    exact congrArg (DiffeoClass.disjointUnion · _) hy.symm

end ClosedOrientedManifold

namespace DiffeoClass

variable {n : ℕ}

/-- For each class, the number of components of that class of a representative. -/
def componentCount : DiffeoClass n → DiffeoClass n →₀ ℕ :=
  Quotient.lift ClosedOrientedManifold.componentCount
    fun _ _ h => ClosedOrientedManifold.componentCount_eq_of_diffeomorphic h

/-- A class is determined by the numbers of its components of each class. -/
theorem componentCount_injective : Injective (componentCount (n := n)) := by
  intro a b
  induction a using Quotient.ind with
  | _ M =>
    induction b using Quotient.ind with
    | _ N => exact ClosedOrientedManifold.mk_eq_mk_of_componentCount_eq

/-- Disjoint union adds the numbers of components. -/
theorem componentCount_disjointUnion (a b : DiffeoClass n) :
    (a.disjointUnion b).componentCount = a.componentCount + b.componentCount := by
  induction a using Quotient.ind with
  | _ M =>
    induction b using Quotient.ind with
    | _ N => exact ClosedOrientedManifold.componentCount_sum M N

/-- Distinct classes have distinct reverses. -/
theorem reverse_injective : Injective (reverse (n := n)) :=
  LeftInverse.injective (g := reverse) fun a => by
    induction a using Quotient.ind with
    | _ M => exact congrArg DiffeoClass.mk (ClosedOrientedManifold.reverse_reverse M)

end DiffeoClass

end BordismB
