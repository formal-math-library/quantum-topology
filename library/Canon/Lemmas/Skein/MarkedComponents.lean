/-
Reduced skein algebras of compact surfaces and of their connected components.
-/
import Canon.Lemmas.Algebra.DomainEnvelope
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.MarkedSummandAlgebra
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The connected components of a marked surface

The open and closed parts of a surface are summands of it.  The reduced skein algebra of the empty
surface is the ring of coefficients, and that of a surface cut into two open and closed parts is
the tensor product of theirs; hence the reduced skein algebra of a compact surface is an Ore
factor when the algebras of its connected components are.

## Main statements

* `Skein.exists_isSummand_inclusion`: a nonempty open and closed part is a summand.
* `Skein.ReducedSkeinAlgebra.bijective_algebraMap_of_isEmpty`: the empty surface.
* `Skein.ReducedSkeinAlgebra.isOreFactor_of_components`: the reduction to the components.
-/

open scoped Manifold ContDiff TensorProduct Topology
open Set Function TopologicalSpace

noncomputable section

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F)

/-- A nonempty open and closed part of an open part of a surface is a summand of it. -/
theorem exists_isSummand_inclusion {V W : Opens F} (hV : IsClopen (V : Set F)) (hle : V ≤ W)
    (hne : (V : Set F).Nonempty) :
    ∃ r : W → V, IsSummand (o.restrictOpens V) (o.restrictOpens W) (Opens.inclusion hle) r := by
  classical
  obtain ⟨q, hq⟩ := hne
  refine ⟨fun x => if h : (x : F) ∈ V then ⟨x, h⟩ else ⟨q, hq⟩, contMDiff_inclusion hle, ?_,
    fun x => dif_pos x.2, ?_, ?_, fun x hx => hx⟩
  · refine (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) V _).1 fun x => ?_
    by_cases hx : (x : F) ∈ V
    · refine (contMDiff_subtype_val x).congr_of_eventuallyEq ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hV.isOpen.mem_nhds hx)] with y hy
      simp [dif_pos (show (y : F) ∈ V from hy)]
    · refine (contMDiffAt_const (c := q)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hV.compl.isOpen.mem_nhds hx)] with y hy
      simp [dif_neg (show (y : F) ∉ V from hy)]
  · rw [show range (Opens.inclusion hle) = Subtype.val ⁻¹' (V : Set F) from range_inclusion hle]
    exact hV.preimage continuous_subtype_val
  · exact Manifold.Orientation.Preserves.of_subtype_val_comp
      ((contMDiff_inclusion (n := ∞) hle).mdifferentiable (by simp))
      (o.restrictOpens_preserves V)

/-- The whole surface, as an open part of itself, and the surface are summands of each other. -/
theorem isSummand_subtype_val_top :
    IsSummand (o.restrictOpens ⊤) o (Subtype.val : (⊤ : Opens F) → F) (fun x => ⟨x, trivial⟩) ∧
      IsSummand o (o.restrictOpens ⊤) (fun x => (⟨x, trivial⟩ : (⊤ : Opens F))) Subtype.val := by
  have hs : ContMDiff I I ∞ fun x : F => (⟨x, trivial⟩ : (⊤ : Opens F)) :=
    (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) (⊤ : Opens F) _).1 contMDiff_id
  refine ⟨⟨contMDiff_subtype_val, hs, fun x => rfl, ?_, o.restrictOpens_preserves _,
    fun x hx => hx⟩, ⟨hs, contMDiff_subtype_val, fun x => rfl, ?_,
    Manifold.Orientation.Preserves.of_subtype_val_comp (hs.mdifferentiable (by simp))
      (Manifold.Orientation.Preserves.id o), fun x hx => hx⟩⟩
  · rw [show range (Subtype.val : (⊤ : Opens F) → F) = univ from
      eq_univ_of_forall fun x => ⟨⟨x, trivial⟩, rfl⟩]
    exact isClopen_univ
  · rw [show range (fun x : F => (⟨x, trivial⟩ : (⊤ : Opens F))) = univ from
      eq_univ_of_forall fun x => ⟨x, rfl⟩]
    exact isClopen_univ

namespace ReducedSkeinAlgebra

variable [FiniteDimensional ℝ E] (B : Set F) (R : Type u) [CommRing R] (A : Rˣ)

set_option backward.isDefEq.respectTransparency false in
/-- The reduced skein algebra of the empty surface is the ring of coefficients. -/
theorem bijective_algebraMap_of_isEmpty [IsEmpty F] :
    Bijective (algebraMap R (ReducedSkeinAlgebra o B R A)) := by
  have hempty : ∀ L : MarkedLink I B, L = MarkedLink.empty I B := fun L =>
    Subtype.ext (eq_empty_of_isEmpty _ |>.trans (eq_empty_of_isEmpty _).symm)
  obtain ⟨φ, hφ⟩ := MarkedSkeinModule.exists_lift o R A (fun _ : MarkedLink I B => (1 : R))
    (fun _ _ _ => rfl) (fun _ _ _ hT => isEmptyElim (hT.choose 0).1)
    (fun _ _ hT => isEmptyElim (hT.choose 0).1)
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun x => ?_⟩
  · have hle : boundaryParallelSubmodule o B R A ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨L, ⟨n, m, c, a, -, -, i, -⟩, rfl⟩
      exact isEmptyElim (a i (0, 0)).1
    have h := hle (Ideal.Quotient.eq_zero_iff_mem.1
      ((AlgHom.commutes (proj o B R A) t).trans ht))
    rw [LinearMap.mem_ker, Algebra.algebraMap_eq_smul_one, map_smul,
      MarkedSkeinModule.one_eq_mk, hφ, smul_eq_mul, mul_one] at h
    exact h
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (boundaryParallelIdeal o B R A) x
    refine MarkedSkeinModule.induction_on R A
      (p := fun y => ∃ t, algebraMap R (ReducedSkeinAlgebra o B R A) t = proj o B R A y) y
      (fun L => ⟨1, by rw [map_one, hempty L, ← MarkedSkeinModule.one_eq_mk, map_one]⟩) ?_ ?_
    · rintro u v ⟨s, hs⟩ ⟨t, ht⟩
      exact ⟨s + t, by rw [map_add, map_add, hs, ht]⟩
    · rintro s u ⟨t, ht⟩
      exact ⟨s * t, by rw [map_mul, map_smul, ht, ← Algebra.smul_def]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The reduced skein algebra of a compact surface is an Ore factor when the reduced skein
algebras of its connected components are. -/
theorem isOreFactor_of_components {K : Type u} [Field K] [Algebra R K] [CompactSpace F]
    [LocallyConnectedSpace F] [T2Space F]
    (hconn : ∀ U : Opens F, IsClopen (U : Set F) → IsConnected (U : Set F) →
      Algebra.IsOreFactor R K
        (ReducedSkeinAlgebra (o.restrictOpens U) (Subtype.val ⁻¹' B) R A)) :
    Algebra.IsOreFactor R K (ReducedSkeinAlgebra o B R A) := by
  classical
  let C : F → Opens F := fun a => ⟨connectedComponent a, isOpen_connectedComponent⟩
  have hC : ∀ a, IsClopen (C a : Set F) := fun a =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  -- the unions of finitely many components
  have main : ∀ (s : Finset F) (U : Opens F), (U : Set F) = ⋃ a ∈ s, connectedComponent a →
      Algebra.IsOreFactor R K
        (ReducedSkeinAlgebra (o.restrictOpens U) (Subtype.val ⁻¹' B) R A) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro U hU
      have : IsEmpty U := ⟨fun x => by simpa using hU.le x.2⟩
      exact Algebra.IsOreFactor.base.of_algEquiv
        (AlgEquiv.ofBijective (Algebra.ofId R _) (bijective_algebraMap_of_isEmpty _ _ R A))
    | insert a s _ ih =>
      intro U hU
      rw [Finset.set_biUnion_insert] at hU
      by_cases ha : a ∈ ⋃ b ∈ s, connectedComponent b
      · refine ih U (hU.trans (union_eq_right.2 fun x hx => ?_))
        obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 ha
        exact mem_iUnion₂.2 ⟨b, hb, connectedComponent_eq hab ▸ hx⟩
      rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · obtain rfl : U = C a := Opens.ext (by simpa [C] using hU)
        exact hconn _ (hC a) isConnected_connectedComponent
      -- the component of `a` and the union of the others are complementary summands
      let V : Opens F := ⟨⋃ b ∈ s, connectedComponent b,
        isOpen_biUnion fun b _ => isOpen_connectedComponent⟩
      have hV : IsClopen (V : Set F) :=
        ⟨s.finite_toSet.isClosed_biUnion fun b _ => isClosed_connectedComponent, V.2⟩
      have h₁ : C a ≤ U := fun x hx => hU.ge (Or.inl hx)
      have h₂ : V ≤ U := fun x hx => hU.ge (Or.inr hx)
      obtain ⟨r₁, hs₁⟩ := exists_isSummand_inclusion o (hC a) h₁ ⟨a, mem_connectedComponent⟩
      obtain ⟨r₂, hs₂⟩ := exists_isSummand_inclusion o hV h₂
        ⟨b, mem_iUnion₂.2 ⟨b, hb, mem_connectedComponent⟩⟩
      have hcompl : IsCompl (range (Opens.inclusion h₁)) (range (Opens.inclusion h₂)) := by
        refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
        · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
          refine ha ?_
          obtain ⟨c, hc, hcy⟩ := mem_iUnion₂.1 y.2
          have hyx : (y : F) ∈ connectedComponent a := by
            rw [show (y : F) = x from congrArg (fun z : U => (z : F)) hy]
            exact x.2
          exact mem_iUnion₂.2 ⟨c, hc, by
            rw [connectedComponent_eq hcy, ← connectedComponent_eq hyx]
            exact mem_connectedComponent⟩
        · rcases hU.le x.2 with hx | hx
          · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
          · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨e⟩ := nonempty_algEquiv_tensor (B := (Subtype.val : U → F) ⁻¹' B) R A hs₁ hs₂ hcompl
      exact ((hconn _ (hC a) isConnected_connectedComponent).tensor (ih V rfl)).of_algEquiv e
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun a : F => connectedComponent a)
    (fun a => isOpen_connectedComponent)
    (fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩)
  obtain ⟨h, h'⟩ := isSummand_subtype_val_top o
  obtain ⟨e⟩ := nonempty_algEquiv (B := B) R A h h' rfl
  exact (main s ⊤ (subset_antisymm hs (subset_univ _))).of_algEquiv e

end ReducedSkeinAlgebra

end Skein
