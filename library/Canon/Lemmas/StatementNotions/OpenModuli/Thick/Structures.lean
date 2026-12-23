/-
Families of complex structures on one surface with open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.MarkedStructures
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.SmoothIso

/-!
# Families of complex structures on one surface

The complex structures of a single surface with open boundaries vary, while they stay as they are on
the collars. This gives families of surfaces.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.collars`: the collars.
* `StatementNotions.OpenModuli.SurfaceFamily.Structures`: families of complex structures.
* `StatementNotions.OpenModuli.SurfaceFamily.family`: the families of surfaces.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The point of the extended simplex of dimension zero. -/
abbrev inhabitedExtendedSimplex : Inhabited (ExtendedSimplex 0) := ⟨⟨fun _ => 1, by simp⟩⟩

attribute [local instance] inhabitedExtendedSimplex

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ}

/-- The collars of a surface. -/
def collars (Y : SurfaceFamily α β 0) : Set Y.carrier :=
  (⋃ i, range (Y.incoming i default)) ∪ ⋃ j, range (Y.outgoing j default)

/-- The families of complex structures on a surface with the orientation and the collars of the
given one. -/
abbrev Structures (Y : SurfaceFamily α β 0) (n : ℕ) : Type :=
  {J : ExtendedSimplex n → ∀ x : Y.carrier, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x //
    IsRelComplexFamily (Y.J default) Y.collars J}

/-- The constant family of complex structures. -/
instance (Y : SurfaceFamily α β 0) : Inhabited (Y.Structures n) :=
  ⟨⟨fun _ => Y.J default, ⟨fun _ => Y.isComplexFamily.comp_self default,
    Y.isComplexFamily.contMDiff.comp (contMDiff_const.prodMk contMDiff_snd)⟩,
    fun _ _ v => ⟨0, 1, one_pos, by simp⟩, fun _ _ _ => rfl⟩⟩

variable {Y : SurfaceFamily α β 0} {X : SurfaceFamily α β n}

theorem isCollar_of_forall_eq {J : ExtendedSimplex n → ∀ x : Y.carrier,
    TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {c : ExtendedSimplex 0 → halfAnnulus → Y.carrier} {E : Set halfAnnulus} (hc : IsCollar Y.J c E)
    (h : ∀ b z, J b (c default z) = Y.J default (c default z)) :
    IsCollar J (fun _ => c default) E := by
  refine ⟨.const n (hc.isEmbeddingFamily.isLocalDiffeomorph_apply _) (hc.isEmbeddingFamily.injective
    _), fun b z v => ?_, fun _ _ _ _ => rfl⟩
  rw [h]
  exact hc.holomorphic _ z v

/-- The family of surfaces given by a family of complex structures. -/
abbrev family (J : Y.Structures n) : SurfaceFamily α β n where
  numClosed_in := Y.numClosed_in
  numClosed_out := Y.numClosed_out
  carrier := Y.carrier
  J := J.1
  isComplexFamily := J.2.isComplexFamily
  incoming i _ := Y.incoming i default
  isCollar_incoming i := isCollar_of_forall_eq (Y.isCollar_incoming i) fun b z =>
    J.2.eq_of_mem b _ (.inl (mem_iUnion.2 ⟨i, z, rfl⟩))
  tendsto_incoming i _ := Y.tendsto_incoming i _
  incoming_ne i i' h _ := Y.incoming_ne i i' h _
  outgoing j _ := Y.outgoing j default
  isCollar_outgoing j := isCollar_of_forall_eq (Y.isCollar_outgoing j) fun b z =>
    J.2.eq_of_mem b _ (.inr (mem_iUnion.2 ⟨j, z, rfl⟩))
  tendsto_outgoing j _ := Y.tendsto_outgoing j _
  outgoing_ne j j' h _ := Y.outgoing_ne j j' h _
  radius_le_radius i j _ := Y.radius_le_radius i j _
  isCompact_core _ := Y.isCompact_core _
  nonempty_freeBoundary := Y.nonempty_freeBoundary
  label := Y.label
  isLocallyConstant_label := Y.isLocallyConstant_label
  label_incoming i _ := Y.label_incoming i _
  label_outgoing j _ := Y.label_outgoing j _

/-- Orientations can be compared both ways. -/
theorem exists_eq_smul_add_smul_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {u v w : E}
    {s t : ℝ} (ht : 0 < t) (h : w = s • v + t • u) : ∃ s t : ℝ, 0 < t ∧ u = s • v + t • w :=
  ⟨-(t⁻¹ * s), t⁻¹, inv_pos.2 ht, by
    rw [h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_smul,
      neg_add_cancel_left]⟩

/-- Families of complex structures give smoothly isomorphic families of surfaces. -/
theorem isSmoothIso_family (J J' : Y.Structures n) :
    IsSmoothIso (family J) (family J') fun _ x => x := by
  have h : ∀ J : Y.Structures n, IsSmoothIso (family default) (family J) fun _ x => x := fun J => by
    refine ⟨⟨.refl _, fun b x v => ?_, fun b x y h => congrArg Y.label (Subtype.ext h.symm)⟩,
      fun _ => surjective_id, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have hid : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : Y.carrier => x) x = .id ℝ _ := mfderiv_id
    obtain ⟨s, t, ht, h⟩ := J.2.oriented b x v
    rw [hid]
    exact exists_eq_smul_add_smul_of_eq (E := Plane) ht h
  exact ((h J).symm (ψ := fun _ x => x) fun _ _ => rfl).trans (h J')

section Constant

variable {Y' : SurfaceFamily α β 0}

/-- A smooth isomorphism of surfaces as a constant family. -/
theorem IsSmoothIso.const {φ : Y.carrier → Y'.carrier} (h : IsSmoothIso Y Y' fun _ => φ)
    (J : Y.Structures n) (J' : Y'.Structures n) :
    IsSmoothIso (family J) (family J') fun _ => φ := by
  have h' : IsSmoothIso (family (default : Y.Structures n)) (family (default : Y'.Structures n))
      fun _ => φ :=
    ⟨⟨.const n (h.isEmbeddingFamily.isLocalDiffeomorph_apply default) (h.injective default),
      fun _ => h.isSmoothEmbedding.oriented default, fun _ => h.isSmoothEmbedding.label default⟩,
      fun _ => h.surjective default, fun i _ => h.incoming i default,
      fun j _ => h.outgoing j default⟩
  exact ((isSmoothIso_family J default).trans h').trans (isSmoothIso_family default J')

/-- The members of a smooth isomorphism. -/
theorem IsSmoothIso.member {J : Y.Structures n} {J' : Y'.Structures n}
    {φ : ExtendedSimplex n → Y.carrier → Y'.carrier} (h : IsSmoothIso (family J) (family J') φ)
    (b : ExtendedSimplex n) : IsSmoothIso Y Y' fun _ => φ b := by
  have h' := ((isSmoothIso_family default J).trans h).trans (isSmoothIso_family J' default)
  exact ⟨⟨.const 0 (h'.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h'.injective b),
    fun c => Subsingleton.elim default c ▸ h'.isSmoothEmbedding.oriented b,
    fun _ => h'.isSmoothEmbedding.label b⟩, fun _ => h'.surjective b,
    fun i c => Subsingleton.elim default c ▸ h'.incoming i b,
    fun j c => Subsingleton.elim default c ▸ h'.outgoing j b⟩

end Constant

theorem isRelComplexFamily_pullbackEnd {ψ : ExtendedSimplex n → Y.carrier → X.carrier}
    (h : IsSmoothIso (family (default : Y.Structures n)) X ψ) :
    IsRelComplexFamily (Y.J default) Y.collars (pullbackEnd ψ X.J) := by
  refine ⟨X.isComplexFamily.pullback h.isEmbeddingFamily, fun b x v => ?_, fun b x hx => ?_⟩
  · obtain ⟨s, t, ht, h1⟩ := h.isSmoothEmbedding.oriented b x v
    obtain ⟨s', t', ht', h'⟩ := exists_eq_smul_add_smul_of_eq (E := Plane) ht h1
    refine ⟨s', t', ht', (h.isEmbeddingFamily.isInvertible_mfderiv b x).injective ?_⟩
    rw [mfderiv_pullbackEnd h.isEmbeddingFamily, map_add, map_smul, map_smul]
    exact h'
  · ext v : 1
    refine (h.isEmbeddingFamily.isInvertible_mfderiv b x).injective ?_
    rw [mfderiv_pullbackEnd h.isEmbeddingFamily]
    rcases hx with hx | hx
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      exact (h.isSmoothEmbedding.isHolomorphicAt_collar ((family default).isCollar_incoming i)
        (X.isCollar_incoming i) (h.incoming i) b z v).symm
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
      exact (h.isSmoothEmbedding.isHolomorphicAt_collar ((family default).isCollar_outgoing j)
        (X.isCollar_outgoing j) (h.outgoing j) b z v).symm

/-- The complex structures of a family, carried to a surface by a smooth isomorphism. -/
def pullStructures {ψ : ExtendedSimplex n → Y.carrier → X.carrier}
    (h : IsSmoothIso (family (default : Y.Structures n)) X ψ) : Y.Structures n :=
  ⟨pullbackEnd ψ X.J, isRelComplexFamily_pullbackEnd h⟩

theorem isIso_pullStructures {ψ : ExtendedSimplex n → Y.carrier → X.carrier}
    (h : IsSmoothIso (family (default : Y.Structures n)) X ψ) :
    IsIso (family (pullStructures h)) X ψ := by
  have h' := (isSmoothIso_family (pullStructures h) default).trans h
  exact ⟨h'.isSmoothEmbedding, h'.surjective,
    fun b x _ => mfderiv_pullbackEnd h.isEmbeddingFamily b x, h'.incoming, h'.outgoing⟩

end SurfaceFamily

end StatementNotions.OpenModuli

end
