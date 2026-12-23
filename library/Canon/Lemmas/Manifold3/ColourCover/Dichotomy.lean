/-
Free abelian groups of rank two in the colour cover.
-/
import Canon.Lemmas.Manifold3.ColourCover.AlgebraTorus
import Canon.Lemmas.Manifold3.ColourCover.CopyLoops

/-!
# Free abelian groups of rank two in the colour cover

A free abelian group of rank two of loops of the colour cover is carried by a path into the loops
of a copy of the manifold, or its squares into those of a boundary component over a square, when
the translations of each square of lifted discs are loops of the boundary.

## Main results

* `Manifold3.ColourPattern.exists_copy_or_boundary`.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] {P : ColourPattern N} {p : W → N}

/-- The translations of a square of lifted discs are values of loops of the boundary at a point
upstairs. -/
def HasSquareLoops (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p))
    (a c v v' : P.LiftedFace p) : Prop :=
  ∃ (e : P.Chambers p) (h : P.toCover p e ∈ boundary 3 P.Cover),
    ∀ T ∈ ({gen (P.isInvariant_faceGraph p) a * gen (P.isInvariant_faceGraph p) c,
      gen (P.isInvariant_faceGraph p) v * gen (P.isInvariant_faceGraph p) v'} :
        Set (P.Symmetry p)),
      ∃ u : FundamentalGroup (boundary 3 P.Cover) ⟨P.toCover p e, h⟩,
        (hq.deckHom e (map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(boundary 3 P.Cover, P.Cover)) ⟨P.toCover p e, h⟩ u) : P.Symmetry p) = T

/-- **The dichotomy.** A free abelian group of rank two of loops of the colour cover is carried
into the loops of a copy, or virtually into those of a boundary component. -/
theorem exists_copy_or_boundary [T2Space N] [SimplyConnectedSpace W] (hp : IsCoveringMap p)
    (hps : Function.Surjective p) [SimplyConnectedSpace (P.Chambers p)]
    (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p))
    (htf : ∀ (δ : Port.deckTransformations p) (n : ℕ), n ≠ 0 → δ ^ n = 1 → δ = 1)
    (hsquare : ∀ a c v v', IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v' →
      HasSquareLoops hq a c v v')
    {y : P.Cover} (A : Subgroup (FundamentalGroup P.Cover y))
    (hA : Nonempty (A ≃* Multiplicative (ℤ × ℤ))) :
    (∃ (c : Bool → Bool) (n : N) (w : Path y (P.copy c n)), ∀ g ∈ A,
        fundamentalGroupMulEquivOfPath w g ∈ (map (P.copy c) n).range) ∨
      ∃ (a : boundary 3 P.Cover) (w : Path y a), ∀ g ∈ A, ∃ k : ℕ, k ≠ 0 ∧
        fundamentalGroupMulEquivOfPath w g ^ k ∈
          (map (⟨Subtype.val, continuous_subtype_val⟩ : C(boundary 3 P.Cover, P.Cover)) a).range := by
  obtain ⟨e, rfl⟩ := hq.surjective y
  have hM := P.isMedialGraph_faceGraph hp
  let f : FundamentalGroup P.Cover (P.toCover p e) →* P.Symmetry p :=
    (P.Even p).subtype.comp (hq.deckHom e)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (hq.deckHom_injective e)
  obtain ⟨eA⟩ := hA
  rcases hM.exists_conj_le_range_or_torus (fun u v => P.encard_common_shaded hp) htf (A.map f)
    ⟨(A.equivMapOfInjective f hf).symm.trans eA⟩ with ⟨z, hz⟩ | ⟨a, c, v, v', hs, z, hzk, hz⟩
  · left
    obtain ⟨w₀, -⟩ := hps (P.base (P.toCover p e))
    let e' := P.chamber p z.left w₀
    let Ω : Path e ((1 : P.Even p) • e') :=
      (PathConnectedSpace.somePath e e').cast rfl (one_smul _ _)
    let w : Path (P.toCover p e) (P.toCover p e') :=
      (PathConnectedSpace.somePath e e').map hq.continuous
    refine ⟨P.parity p z.left, p w₀, w, fun g hg => ?_⟩
    obtain ⟨δ, hδ⟩ := hz (f g) (Subgroup.mem_map_of_mem f hg)
    refine mem_range_map_copy hp hq z.left w₀ _ (z.right * δ * z.right⁻¹) ?_
    refine (congrArg Subtype.val (hq.deckHom_mulEquivOfPath Ω w (fun t => rfl) g)).trans ?_
    rw [inv_one, one_mul, mul_one]
    show f g = _
    rw [show f g = z * incl (P.isInvariant_faceGraph p) δ * z⁻¹ by
      rw [show incl (P.isInvariant_faceGraph p) δ = z⁻¹ * f g * z from hδ]; group]
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right z]
    simp only [incl, map_mul, map_inv, mul_inv_rev, mul_assoc]
  · right
    obtain ⟨e₂, he₂, hT⟩ := hsquare a c v v' hs
    let h : P.Even p := ⟨z, hzk⟩
    let Ω : Path e (h • e₂) := PathConnectedSpace.somePath _ _
    let w : Path (P.toCover p e) (P.toCover p e₂) :=
      (Ω.map hq.continuous).cast rfl (hq.map_smul h).symm
    refine ⟨⟨_, he₂⟩, w, fun g hg => ⟨2, two_ne_zero, ?_⟩⟩
    set R := (map (⟨Subtype.val, continuous_subtype_val⟩ : C(boundary 3 P.Cover, P.Cover))
      ⟨_, he₂⟩).range
    let f₂ : FundamentalGroup P.Cover (P.toCover p e₂) →* P.Symmetry p :=
      (P.Even p).subtype.comp (hq.deckHom e₂)
    have hR : Subgroup.closure ({gen (P.isInvariant_faceGraph p) a *
        gen (P.isInvariant_faceGraph p) c, gen (P.isInvariant_faceGraph p) v *
        gen (P.isInvariant_faceGraph p) v'} : Set (P.Symmetry p)) ≤ R.map f₂ :=
      (Subgroup.closure_le _).2 fun T hTm => by
        obtain ⟨u, hu⟩ := hT T hTm
        exact ⟨_, ⟨u, rfl⟩, hu⟩
    obtain ⟨r, hr, hrg⟩ := hR (hz (f g) (Subgroup.mem_map_of_mem f hg)).2
    have key : f₂ (fundamentalGroupMulEquivOfPath w g) = z⁻¹ * f g * z := by
      show ((hq.deckHom e₂ (fundamentalGroupMulEquivOfPath w g) : P.Even p) : P.Symmetry p) = _
      rw [hq.deckHom_mulEquivOfPath Ω w fun t => rfl]
      rfl
    have : r = fundamentalGroupMulEquivOfPath w g ^ 2 :=
      Subtype.val_injective.comp (hq.deckHom_injective e₂)
        (hrg.trans ((congrArg (· ^ 2) key).symm.trans (map_pow f₂ _ 2).symm))
    exact this ▸ hr

end Manifold3.ColourPattern

end
