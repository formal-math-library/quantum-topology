/-
The Zariski topology of `Hom(Γ, SU(2))` is Noetherian for a finitely generated group `Γ`, and
the values that a function takes generically on a subset of a Noetherian space.
-/
import Canon.Lemmas.SU2Rep.CoordinateRing
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.NoetherianSpace

/-!
# Noetherian Zariski topologies and generic values

* `AlgebraicSet.noetherianSpace_zariskiTopology`: the Zariski topology defined by a Noetherian
  algebra of regular functions is Noetherian.
* `SU2Rep.noetherianSpace_zariskiTopology`: for a finitely generated group `Γ`, the Zariski
  topology of `Hom(Γ, SU(2))` is Noetherian.
* `TopologicalSpace.NoetherianSpace.setOf_exists_isOpen_eq_setOf_exists_maximal`: in a Noetherian
  space, a function takes the constant value `c` on a non-empty relatively open part of a subset
  `S` exactly when it does so on a non-empty relatively open part of some irreducible component of
  `S`, that is of a maximal irreducible subset of `S`.
* `SU2Rep.setOf_exists_isOpen_eq_setOf_exists_maximal`: the same for subsets of
  `Hom(Γ, SU(2))`.
-/

open Topology

/-! ### Irreducible subsets of a subspace -/

namespace Subtype

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- A subset of a subspace is preirreducible exactly when its image in the ambient space is. -/
theorem isPreirreducible_image_val_iff {t : Set S} :
    IsPreirreducible (Subtype.val '' t) ↔ IsPreirreducible t := by
  constructor
  · intro H u' v' hu' hv' hu hv
    obtain ⟨u, hu₀, rfl⟩ := isOpen_induced_iff.1 hu'
    obtain ⟨v, hv₀, rfl⟩ := isOpen_induced_iff.1 hv'
    obtain ⟨x, hxt, hxu⟩ := hu
    obtain ⟨y, hyt, hyv⟩ := hv
    obtain ⟨_, ⟨w, hwt, rfl⟩, hwu, hwv⟩ :=
      H u v hu₀ hv₀ ⟨x.1, ⟨x, hxt, rfl⟩, hxu⟩ ⟨y.1, ⟨y, hyt, rfl⟩, hyv⟩
    exact ⟨w, hwt, hwu, hwv⟩
  · intro H
    exact H.image _ continuous_subtype_val.continuousOn

/-- A subset of a subspace is irreducible exactly when its image in the ambient space is. -/
theorem isIrreducible_image_val_iff {t : Set S} :
    IsIrreducible (Subtype.val '' t) ↔ IsIrreducible t := by
  simp only [IsIrreducible, Set.image_nonempty, isPreirreducible_image_val_iff]

/-- The part of an irreducible subset of `S` seen in the subspace `S` is irreducible. -/
theorem isIrreducible_preimage_val {D : Set X} (hDS : D ⊆ S) (hD : IsIrreducible D) :
    IsIrreducible ((Subtype.val : S → X) ⁻¹' D) := by
  rw [← isIrreducible_image_val_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hDS]
  exact hD

/-- The irreducible components of the subspace `S` are the traces of the maximal irreducible
subsets of `S`. -/
theorem preimage_val_mem_irreducibleComponents {C : Set X}
    (hC : Maximal (fun D => D ⊆ S ∧ IsIrreducible D) C) :
    (Subtype.val : S → X) ⁻¹' C ∈ irreducibleComponents S := by
  refine ⟨isIrreducible_preimage_val hC.prop.1 hC.prop.2, fun t ht hCt => ?_⟩
  have h1 : Subtype.val '' t ⊆ S := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have h2 : C ⊆ Subtype.val '' t := by
    intro x hx
    exact ⟨⟨x, hC.prop.1 hx⟩, hCt hx, rfl⟩
  have h3 : Subtype.val '' t ⊆ C := hC.le_of_ge ⟨h1, isIrreducible_image_val_iff.2 ht⟩ h2
  intro x hx
  exact h3 ⟨x, hx, rfl⟩

/-- The image in the ambient space of an irreducible component of the subspace `S` is a maximal
irreducible subset of `S`. -/
theorem maximal_image_val_of_mem_irreducibleComponents {t : Set S}
    (ht : t ∈ irreducibleComponents S) :
    Maximal (fun D => D ⊆ S ∧ IsIrreducible D) (Subtype.val '' t) := by
  have h1 : Subtype.val '' t ⊆ S := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  refine ⟨⟨h1, isIrreducible_image_val_iff.2 ht.1⟩, ?_⟩
  rintro D ⟨hDS, hD⟩ htD x hx
  have h2 : t ⊆ (Subtype.val : S → X) ⁻¹' D := fun y hy => htD ⟨y, hy, rfl⟩
  have h3 : (Subtype.val : S → X) ⁻¹' D ⊆ t := ht.2 (isIrreducible_preimage_val hDS hD) h2
  exact ⟨⟨x, hDS hx⟩, h3 hx, rfl⟩

end Subtype

/-! ### Generic values on a subset of a Noetherian space -/

namespace TopologicalSpace.NoetherianSpace

variable {X : Type*} [TopologicalSpace X] {β : Type*}

/-- Every point of a subset `S` lies in a maximal irreducible subset of `S`. -/
theorem exists_maximal_isIrreducible_mem {S : Set X} {x : X} (hx : x ∈ S) :
    ∃ C, Maximal (fun D => D ⊆ S ∧ IsIrreducible D) C ∧ x ∈ C :=
  ⟨Subtype.val '' irreducibleComponent (⟨x, hx⟩ : S),
    Subtype.maximal_image_val_of_mem_irreducibleComponents
      (irreducibleComponent_mem_irreducibleComponents _),
    ⟨⟨x, hx⟩, mem_irreducibleComponent, rfl⟩⟩

/-- In a Noetherian space, a maximal irreducible subset of a subset `S` contains a non-empty
relatively open part of `S`. -/
theorem exists_isOpen_inter_subset_of_maximal [NoetherianSpace X] {S C : Set X}
    (hC : Maximal (fun D => D ⊆ S ∧ IsIrreducible D) C) :
    ∃ V, IsOpen V ∧ (V ∩ S).Nonempty ∧ V ∩ S ⊆ C := by
  obtain ⟨o, ho, ⟨y, hy⟩, hoC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _
      (Subtype.preimage_val_mem_irreducibleComponents hC)
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 ho
  refine ⟨V, hV, ⟨y.1, hy, y.2⟩, ?_⟩
  rintro x ⟨hxV, hxS⟩
  exact hoC (show (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' V from hxV)

/-- In a Noetherian space `X`, let `S` be a subset and `f` a function on `X`.  The values `c`
that `f` takes identically on some non-empty relatively open part `U ∩ S` of `S` are the values
that `f` takes identically on some non-empty relatively open part `U ∩ C` of a maximal
irreducible subset `C` of `S`.  So "generically on `S`" may be read on `S` or on its irreducible
components. -/
theorem setOf_exists_isOpen_eq_setOf_exists_maximal [NoetherianSpace X] (S : Set X)
    (f : X → β) :
    {c | ∃ U, IsOpen U ∧ (U ∩ S).Nonempty ∧ ∀ x ∈ U ∩ S, f x = c} =
      {c | ∃ C, Maximal (fun D => D ⊆ S ∧ IsIrreducible D) C ∧
        ∃ U, IsOpen U ∧ (U ∩ C).Nonempty ∧ ∀ x ∈ U ∩ C, f x = c} := by
  ext c
  constructor
  · rintro ⟨U, hU, ⟨x, hxU, hxS⟩, hf⟩
    obtain ⟨C, hC, hxC⟩ := exists_maximal_isIrreducible_mem hxS
    exact ⟨C, hC, U, hU, ⟨x, hxU, hxC⟩, fun y hy => hf y ⟨hy.1, hC.prop.1 hy.2⟩⟩
  · rintro ⟨C, hC, U, hU, ⟨x, hxU, hxC⟩, hf⟩
    obtain ⟨V, hV, ⟨y, hyV, hyS⟩, hVC⟩ := exists_isOpen_inter_subset_of_maximal hC
    obtain ⟨z, hzC, hzU, hzV⟩ :=
      hC.prop.2.2 U V hU hV ⟨x, hxC, hxU⟩ ⟨y, hVC ⟨hyV, hyS⟩, hyV⟩
    refine ⟨U ∩ V, hU.inter hV, ⟨z, ⟨hzU, hzV⟩, hC.prop.1 hzC⟩, ?_⟩
    rintro w ⟨⟨hwU, hwV⟩, hwS⟩
    exact hf w ⟨hwU, hVC ⟨hwV, hwS⟩⟩

end TopologicalSpace.NoetherianSpace

/-! ### The Zariski topology of a Noetherian algebra of functions -/

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*}

/-- The Zariski topology defined by a Noetherian algebra of regular functions is Noetherian:
a strictly decreasing chain of closed sets gives a strictly increasing chain of vanishing
ideals. -/
theorem noetherianSpace_zariskiTopology (A : Subalgebra k (V → k)) [IsNoetherianRing A] :
    @TopologicalSpace.NoetherianSpace V (zariskiTopology A) := by
  let _ := zariskiTopology A
  have hanti : StrictAnti fun Z : TopologicalSpace.Closeds V => vanishingIdeal A (Z : Set V) := by
    intro Z W hZW
    refine lt_of_le_of_ne (vanishingIdeal_anti A hZW.le) fun heq => hZW.ne ?_
    apply TopologicalSpace.Closeds.ext
    rw [← zeroLocus_vanishingIdeal_of_isClosed A Z.isClosed,
      ← zeroLocus_vanishingIdeal_of_isClosed A W.isClosed]
    exact congrArg (fun I : Ideal A => zeroLocus A (I : Set A)) heq.symm
  have h : WellFoundedLT (TopologicalSpace.Closeds V) := hanti.wellFoundedLT
  exact ((TopologicalSpace.noetherianSpace_TFAE V).out 0 1).2 h

end AlgebraicSet

/-! ### Representations of a finitely generated group in `SU(2)` -/

namespace SU2Rep

open Matrix AlgebraicSet

variable {Γ : Type*} [Group Γ]

/-- The coordinate ring of `Hom(Γ, SU(2))` is a Noetherian ring when `Γ` is finitely generated:
it is a finitely generated algebra over the field of real numbers. -/
theorem isNoetherianRing_coordinateRing [Group.FG Γ] : IsNoetherianRing (coordinateRing Γ) := by
  have : Algebra.FiniteType ℝ (coordinateRing Γ) :=
    (Subalgebra.fg_iff_finiteType _).1 fg_coordinateRing
  exact Algebra.FiniteType.isNoetherianRing ℝ _

/-- For a finitely generated group `Γ`, the Zariski topology of the real algebraic set
`Hom(Γ, SU(2))` is Noetherian. -/
theorem noetherianSpace_zariskiTopology [Group.FG Γ] :
    @TopologicalSpace.NoetherianSpace (Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (zariskiTopology (coordinateRing Γ)) :=
  haveI := isNoetherianRing_coordinateRing (Γ := Γ)
  AlgebraicSet.noetherianSpace_zariskiTopology _

/-- Let `Γ` be a finitely generated group, `S` a set of homomorphisms from `Γ` to `SU(2)` and
`f` a function on `Hom(Γ, SU(2))`.  The values that `f` takes identically on a non-empty
relatively Zariski-open part of `S` are the values that it takes identically on a non-empty
relatively Zariski-open part of a maximal Zariski-irreducible subset of `S`. -/
theorem setOf_exists_isOpen_eq_setOf_exists_maximal [Group.FG Γ] {β : Type*}
    (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ))
    (f : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → β) :
    {c | ∃ U, IsOpen[zariskiTopology (coordinateRing Γ)] U ∧ (U ∩ S).Nonempty ∧
        ∀ ρ ∈ U ∩ S, f ρ = c} =
      {c | ∃ C, Maximal (fun D => D ⊆ S ∧
          @IsIrreducible _ (zariskiTopology (coordinateRing Γ)) D) C ∧
        ∃ U, IsOpen[zariskiTopology (coordinateRing Γ)] U ∧ (U ∩ C).Nonempty ∧
          ∀ ρ ∈ U ∩ C, f ρ = c} :=
  letI := zariskiTopology (coordinateRing Γ)
  haveI := noetherianSpace_zariskiTopology (Γ := Γ)
  TopologicalSpace.NoetherianSpace.setOf_exists_isOpen_eq_setOf_exists_maximal S f

end SU2Rep
