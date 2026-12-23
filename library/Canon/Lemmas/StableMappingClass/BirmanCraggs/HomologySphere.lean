/-
Regluing the pieces of a Heegaard splitting of a simply connected space.
-/
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.Manifold.OrientationCover.Covering
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.HeegaardRank
import Canon.Lemmas.Manifold3.HeegaardVanKampen
import Canon.Lemmas.Manifold3.RegluingPieces
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.Regluing

/-!
# Regluing a Heegaard splitting gives an orientable homology sphere

A simply connected space with a Heegaard splitting is reglued along the surface by a map which
acts trivially on the homomorphisms of the fundamental group of the surface to commutative
groups.  The result has a Heegaard splitting of the same genus, and every homomorphism of its
fundamental group to a commutative group is trivial; so its first homology vanishes and every
smooth structure on it is orientable.

## Main results

* `StableMappingClass.BirmanCraggs.isHeegaardSplitting_of_isRegluing`
* `StableMappingClass.BirmanCraggs.exists_forall_hom_eq_one`
* `StableMappingClass.BirmanCraggs.nonempty_orientation_of_forall_hom_eq_one`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace StableMappingClass.BirmanCraggs

/-- A manifold on whose fundamental group every homomorphism to the group with two elements is
trivial has an orientation. -/
theorem nonempty_orientation_of_forall_hom_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [PathConnectedSpace S] [LocallyPathConnectedSpace S] {x : S}
    (hx : ∀ χ : FundamentalGroup S x →* Multiplicative (ZMod 2), χ = 1) :
    Nonempty (Manifold.Orientation I S) := by
  obtain ⟨ξ, hξ⟩ := Manifold.TwistedIBundle.Cover.surjective_proj (I := I) x
  have hfibre : (Manifold.TwistedIBundle.Cover.proj ⁻¹' {x} :
      Set (Manifold.TwistedIBundle.Cover I S)) = {ξ, Manifold.TwistedIBundle.Cover.deck ξ} := by
    ext η
    refine ⟨fun hη => Manifold.TwistedIBundle.Cover.eq_or_eq_deck_of_proj_eq (hη.trans hξ.symm),
      ?_⟩
    rintro (rfl | rfl)
    · exact hξ
    · exact hξ
  have h2 : Nat.card (Manifold.TwistedIBundle.Cover.proj ⁻¹' {x} :
      Set (Manifold.TwistedIBundle.Cover I S)) = 2 := by
    rw [hfibre, Nat.card_coe_set_eq,
      Set.ncard_pair (Manifold.TwistedIBundle.Cover.deck_ne ξ).symm]
  have hc := Manifold.TwistedIBundle.Cover.isCoveringMap_proj (I := I) (S := S)
  obtain ⟨χ, hχ⟩ := hc.exists_monoidHom_zmod_two_monodromy_eq_iff h2 ⟨ξ, hξ⟩
  obtain ⟨s, -, hs⟩ := hc.exists_continuousMap_section_of_forall_monodromy_eq ⟨ξ, hξ⟩
    fun γ => (hχ γ).2 (by rw [hx χ, MonoidHom.one_apply])
  obtain ⟨o, -⟩ := Manifold.TwistedIBundle.Cover.exists_orientation_of_section s.continuous hs
  exact ⟨o⟩

variable {M N : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N] {g : ℕ}
  {H₁ H₂ : Set M} {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {j₁ : H₁ → N} {j₂ : H₂ → N}

/-- The images of the two pieces of a Heegaard splitting form a Heegaard splitting of the reglued
space. -/
theorem isHeegaardSplitting_of_isRegluing (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (hmeet : range j₁ ∩ range j₂ = j₁ '' {x | (x : M) ∈ H₂})
    (hglue : ∀ x : ↥(H₁ ∩ H₂), j₁ ⟨x, x.2.1⟩ = j₂ ⟨ψ x, (ψ x).2.2⟩) :
    Manifold3.IsHeegaardSplitting g (range j₁) (range j₂) := by
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  refine ⟨hcov, ⟨h₁.isEmbedding.toHomeomorph.symm.trans e₁, fun n => ?_⟩,
    ⟨h₂.isEmbedding.toHomeomorph.symm.trans e₂, fun n => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h₁.isEmbedding.toHomeomorph.surjective n
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← he₁,
      IsEmbedding.toHomeomorph_apply_coe]
    constructor
    · intro hx
      obtain ⟨x', hx', hxx⟩ := hmeet.subset ⟨mem_range_self x, hx⟩
      exact h₁.injective hxx ▸ hx'
    · intro hx
      exact ⟨_, (hglue ⟨x, x.2, hx⟩).symm⟩
  · obtain ⟨x, rfl⟩ := h₂.isEmbedding.toHomeomorph.surjective n
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← he₂,
      IsEmbedding.toHomeomorph_apply_coe]
    constructor
    · intro hx
      obtain ⟨a, ha, hax⟩ := hmeet.subset ⟨hx, mem_range_self x⟩
      have := h₂.injective ((hglue ⟨a, a.2, ha⟩).symm.trans hax)
      exact this ▸ (ψ ⟨a, a.2, ha⟩).2.1
    · intro hx
      have hx' : (ψ (ψ.symm ⟨x, hx, x.2⟩) : M) = x :=
        congrArg Subtype.val (ψ.apply_symm_apply ⟨x, hx, x.2⟩)
      exact ⟨_, (hglue (ψ.symm ⟨x, hx, x.2⟩)).trans (congrArg j₂ (Subtype.ext hx'))⟩

/-- The space got by regluing the pieces of a splitting of a simply connected space by a map
which acts trivially on the homomorphisms of the group of the surface to commutative groups is
path connected, and every homomorphism of its group to a commutative group is trivial. -/
theorem exists_forall_hom_eq_one [SimplyConnectedSpace M]
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hN : Manifold3.IsRegluing H₁ H₂ ψ N) {y₀ : ↥(H₁ ∩ H₂)} (hy₀ : ψ y₀ = y₀)
    (hψ : ∀ (A : Type) [CommGroup A] (χ : FundamentalGroup ↥(H₁ ∩ H₂) y₀ →* A)
      (γ : FundamentalGroup ↥(H₁ ∩ H₂) y₀),
      χ (FundamentalGroup.mapOfEq (ψ : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂))) hy₀ γ) = χ γ) :
    ∃ n₀ : N, PathConnectedSpace N ∧
      ∀ (A : Type) [CommGroup A] (χ : FundamentalGroup N n₀ →* A), χ = 1 := by
  obtain ⟨j₁, j₂, hj₁, hj₂, hcov, hmeet, hglue⟩ :=
    hN.exists_isClosedEmbedding h.isCompact_fst.isClosed h.isCompact_snd.isClosed
  have hS := isHeegaardSplitting_of_isRegluing h hj₁ hj₂ hcov hmeet hglue
  let a₀ : ↥H₁ := ⟨y₀, y₀.2.1⟩
  let b₀ : ↥H₂ := ⟨y₀, y₀.2.2⟩
  have hab : j₂ b₀ = j₁ a₀ := by
    rw [hglue y₀]
    exact congrArg j₂ (Subtype.ext (congrArg Subtype.val hy₀).symm)
  have hH₁ : PathConnectedSpace ↥H₁ := by
    obtain ⟨e, -⟩ := h.exists_homeomorph_fst
    have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody g)
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hH₂ : PathConnectedSpace ↥H₂ := by
    obtain ⟨e, -⟩ := h.exists_homeomorph_snd
    have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody g)
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hpc : PathConnectedSpace N := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact (isPathConnected_range hj₁.continuous).union (isPathConnected_range hj₂.continuous)
      ⟨j₁ a₀, mem_range_self a₀, b₀, hab⟩
  refine ⟨j₁ a₀, hpc, fun A _ χ => MonoidHom.ext fun c => ?_⟩
  let J₁ : C(↥H₁, N) := ⟨j₁, hj₁.continuous⟩
  let J₂ : C(↥H₂, N) := ⟨j₂, hj₂.continuous⟩
  let ι₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  let ι₂ : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  let f₁ : FundamentalGroup ↥H₁ a₀ →* A := χ.comp (FundamentalGroup.mapOfEq J₁ rfl)
  let f₂ : FundamentalGroup ↥H₂ b₀ →* A := χ.comp (FundamentalGroup.mapOfEq J₂ hab)
  have hagree : f₁.comp (FundamentalGroup.map ι₁ y₀) = f₂.comp (FundamentalGroup.map ι₂ y₀) := by
    refine MonoidHom.ext fun γ => ?_
    rw [← hψ A (f₂.comp (FundamentalGroup.map ι₂ y₀)) γ]
    induction γ using Path.Homotopic.Quotient.ind with | mk p =>
    simp only [f₁, f₂, MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
      ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg (fun u => χ (Path.Homotopic.Quotient.mk u)) (Path.ext (funext fun t => ?_))
    exact hglue (p t)
  have hone : f₁ = 1 := h.eq_one_of_simplyConnected_fst (x₀ := (y₀ : M)) y₀.2 f₁ f₂ hagree
  induction c using Path.Homotopic.Quotient.ind with | mk p =>
  obtain ⟨q, hq, hqp⟩ := hS.exists_path_fst_homotopic p (mem_range_self a₀) (mem_range_self a₀)
  let q' : Path a₀ a₀ :=
    { toFun := fun t => hj₁.isEmbedding.toHomeomorph.symm ⟨q t, hq t⟩
      continuous_toFun :=
        hj₁.isEmbedding.toHomeomorph.symm.continuous.comp (q.continuous.subtype_mk _)
      source' := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext q.source
      target' := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext q.target }
  have h1 : f₁ (Path.Homotopic.Quotient.mk q') = 1 := by rw [hone, MonoidHom.one_apply]
  rw [MonoidHom.one_apply, ← h1]
  simp only [f₁, MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rw [← Path.Homotopic.Quotient.eq.2 hqp]
  refine congrArg (fun u => χ (Path.Homotopic.Quotient.mk u)) (Path.ext (funext fun t => ?_))
  exact (congrArg Subtype.val
    (hj₁.isEmbedding.toHomeomorph.apply_symm_apply ⟨q t, hq t⟩)).symm

end StableMappingClass.BirmanCraggs
