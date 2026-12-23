import Canon.Lemmas.Supergeometry.Fock.Union

/-!
# Gluing Fock spaces

## Main definitions

* `Fock.Cut A B`: the ways to glue pairs of ends of the pieces `A` such that the pieces `B` result,
  with the maps `Fock.Cut.glue` of Fock spaces.
-/

open Module Function

noncomputable section

universe u

namespace Fock

open Pieces

/-- The involution of the empty set. -/
abbrev emptyNeg : InvolutiveNeg PEmpty.{u + 1} where
  neg := PEmpty.elim
  neg_neg p := p.elim

attribute [local instance] sumNeg emptyNeg

variable {A A' B B' C D : Pieces.{u}}

/-- A way to glue pairs of ends of the pieces `A` such that the pieces `B` result. -/
structure Cut (A B : Pieces.{u}) where
  /-- The points where the pieces are glued. -/
  Joint : Type u
  [negJoint : InvolutiveNeg Joint]
  /-- The first of the two ends that are glued. -/
  fst : Joint → A.End
  /-- The second of the two ends that are glued. -/
  snd : Joint → A.End
  /-- The ends that remain. -/
  outer : B.End → A.End
  /-- The map of the pieces. -/
  proj : A.Piece → B.Piece
  isCut : IsCut A.piece A.sign fst snd outer proj B.piece
  sign_outer : ∀ e, A.sign (outer e) = B.sign e

namespace Cut

instance (c : Cut A B) : InvolutiveNeg c.Joint := c.negJoint

instance (c : Cut A B) : Finite c.Joint := Finite.of_injective _ c.isCut.injective_fst

/-- The map of Fock spaces. -/
def glue (c : Cut A B) : A.Space →ₗ[ℝ] B.Space := c.isCut.glue

theorem exists_isSection (c : Cut A B) : ∃ σ, c.isCut.IsSection σ := by
  obtain ⟨r, hr⟩ := c.isCut.surjective.hasRightInverse
  obtain ⟨σ, hσ, -⟩ := c.isCut.exists_isSection r hr
  exact ⟨σ, hσ⟩

/-- Isomorphic ways to glue pieces give the same map. -/
theorem glue_map {c : Cut A B} {c' : Cut A' B'} {e : Iso A A'} {f : Iso B B'}
    (h : ∀ x, c'.proj (e.onPiece x) = f.onPiece (c.proj x))
    (h' : ∀ p, ∃ p', e.onEnd (c.fst p) = c'.fst p' ∧ e.onEnd (c.snd p) = c'.snd p') (z : A.Space) :
    c'.glue (e.map z) = f.map (c.glue z) := by
  obtain ⟨σ, hσ⟩ := c.exists_isSection
  have hg : f.symm.onChain ∘ₗ f.onChain = .id := Chain.hom_ext fun x => by
    rw [LinearMap.comp_apply, Chain.map_of, Chain.map_of, f.symm_apply]
    rfl
  have hg' : f.onChain ∘ₗ f.symm.onChain = .id := Chain.hom_ext fun x => by
    rw [LinearMap.comp_apply, Chain.map_of, Chain.map_of, f.apply_symm]
    rfl
  have hσ' : c'.isCut.IsSection (e.onChain ∘ₗ σ ∘ₗ f.symm.onChain) := by
    refine ⟨?_, fun y => ?_⟩
    · have h₁ : c'.isCut.proj ∘ₗ e.onChain = f.onChain ∘ₗ c.isCut.proj := Chain.hom_ext fun x => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Chain.map_of, Chain.map_of, Chain.map_of,
          Chain.map_of, h]
      rw [← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, ← LinearMap.comp_assoc f.symm.onChain,
        hσ.proj_comp, LinearMap.id_comp, hg']
    · obtain ⟨y, rfl⟩ := f.bijective_piece.2 y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Chain.map_of, f.symm_apply]
      refine (Submodule.span_le (p := (Submodule.span ℝ _).comap e.onChain)).2 ?_ (hσ.mem_span y)
      rintro _ ⟨x, rfl, rfl⟩
      refine Submodule.subset_span ⟨e.onPiece x, h x, (Chain.map_of _ _ _).symm⟩
  refine LinearMap.congr_fun (hσ.hom_ext (F := c'.glue ∘ₗ e.map) (F' := f.map ∘ₗ c.glue)
    (fun p z => ?_) (fun p z => ?_) fun z => ?_) z
  · obtain ⟨p', h₁, h₂⟩ := h' p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e.map_act, e.map_act, h₁, h₂]
    exact c'.isCut.glue_act_fst p' _
  · exact congrArg f.map (c.isCut.glue_act_fst p z)
  · have h₁ := hσ'.glue_map (ExteriorAlgebra.map f.onChain z)
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc,
      LinearMap.comp_assoc, hg, LinearMap.comp_id, ← ExteriorAlgebra.map_comp_map] at h₁
    exact h₁.trans (congrArg f.map (hσ.glue_map z)).symm

theorem parity_glue (c : Cut A B) (z : A.Space) : B.parity (c.glue z) = c.glue (A.parity z) := by
  rw [← Iso.map_eq_parity (f := .neg A) fun _ => rfl,
    ← Iso.map_eq_parity (f := .neg B) fun _ => rfl]
  exact (glue_map c.isCut.proj_neg (fun p => ⟨-p, (c.isCut.fst_neg p).symm,
    (c.isCut.snd_neg p).symm⟩) z).symm

/-- Two ways to glue pieces, one after the other. -/
def trans (c : Cut A B) (d : Cut B C) : Cut A C where
  Joint := c.Joint ⊕ d.Joint
  fst := Sum.elim c.fst (c.outer ∘ d.fst)
  snd := Sum.elim c.snd (c.outer ∘ d.snd)
  outer := c.outer ∘ d.outer
  proj := d.proj ∘ c.proj
  isCut := by
    have hc := c.isCut
    have hd := d.isCut
    refine ⟨A.isEnds, ?_, ?_, fun e => ?_, fun x => ?_, ?_, ?_, hd.surjective.comp hc.surjective,
      fun e => ?_, ?_, fun g hg => ?_⟩
    · rintro (p | p)
      exacts [hc.fst_neg p, (congrArg _ (hd.fst_neg p)).trans (hc.outer_neg _)]
    · rintro (p | p)
      exacts [hc.snd_neg p, (congrArg _ (hd.snd_neg p)).trans (hc.outer_neg _)]
    · exact (congrArg _ (hd.outer_neg e)).trans (hc.outer_neg _)
    · exact (congrArg _ (hc.proj_neg x)).trans (hd.proj_neg _)
    · let e : C.End ⊕ ((c.Joint ⊕ d.Joint) ⊕ (c.Joint ⊕ d.Joint)) ≃
          (C.End ⊕ (d.Joint ⊕ d.Joint)) ⊕ (c.Joint ⊕ c.Joint) :=
        ((Equiv.refl _).sumCongr ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumComm _ _))).trans
          (Equiv.sumAssoc _ _ _).symm
      refine (congrArg Bijective (funext ?_)).mp
        ((hc.bijective.comp (hd.bijective.sumMap bijective_id)).comp e.bijective)
      rintro (x | (x | x) | (x | x)) <;> rfl
    · rintro (p | p)
      · exact hc.sign_snd p
      · exact (c.sign_outer _).trans ((hd.sign_snd p).trans (congrArg _ (c.sign_outer _).symm))
    · exact (congrArg d.proj (hc.proj_outer _)).trans (hd.proj_outer e)
    · rintro (p | p)
      · exact congrArg d.proj (hc.proj_eq p)
      · exact (congrArg d.proj (hc.proj_outer _)).trans
          ((hd.proj_eq p).trans (congrArg d.proj (hc.proj_outer _)).symm)
    · obtain ⟨u, hu⟩ := hc.exists_eq g fun p => hg (.inl p)
      obtain ⟨v, hv⟩ := hd.exists_eq u fun p => by
        have := hg (.inr p)
        rw [hu, hu] at this
        exact (congrArg u (hc.proj_outer _)).symm.trans (this.trans (congrArg u (hc.proj_outer _)))
      exact ⟨v, fun x => (hu x).trans (hv _)⟩
  sign_outer e := (c.sign_outer _).trans (d.sign_outer e)

theorem glue_trans (c : Cut A B) (d : Cut B C) (z : A.Space) :
    (c.trans d).glue z = d.glue (c.glue z) := by
  obtain ⟨σ, hσ⟩ := c.exists_isSection
  obtain ⟨σ', hσ'⟩ := d.exists_isSection
  have hs : (c.trans d).isCut.IsSection (σ ∘ₗ σ') := by
    refine ⟨?_, fun x => ?_⟩
    · have h₁ : (c.trans d).isCut.proj = d.isCut.proj ∘ₗ c.isCut.proj := Chain.hom_ext fun x => by
        rw [LinearMap.comp_apply, Chain.map_of, Chain.map_of, Chain.map_of]
        rfl
      rw [h₁, LinearMap.comp_assoc, ← LinearMap.comp_assoc σ', hσ.proj_comp, LinearMap.id_comp,
        hσ'.proj_comp]
    · rw [LinearMap.comp_apply]
      refine (Submodule.span_le (p := (Submodule.span ℝ _).comap σ)).2 ?_ (hσ'.mem_span x)
      rintro _ ⟨y, rfl, rfl⟩
      refine Submodule.span_mono ?_ (hσ.mem_span y)
      rintro _ ⟨z, rfl, rfl⟩
      exact ⟨z, rfl, rfl⟩
  refine LinearMap.congr_fun (hs.hom_ext (F := (c.trans d).glue) (F' := d.glue ∘ₗ c.glue)
    (fun p z => ?_) (fun p z => ?_) fun z => ?_) z
  · exact (c.trans d).isCut.glue_act_fst p z
  · obtain p | p := p
    · exact congrArg d.glue (c.isCut.glue_act_fst p z)
    · refine (congrArg d.glue (c.isCut.glue_act_outer B.isEnds c.sign_outer _ z)).trans ?_
      refine (d.isCut.glue_act_fst p _).trans ?_
      exact (congrArg d.glue (c.isCut.glue_act_outer B.isEnds c.sign_outer _ z)).symm
  · have h₁ : c.glue (A.toSpace (ExteriorAlgebra.map (σ ∘ₗ σ') z)) =
        B.toSpace (ExteriorAlgebra.map σ' z) := by
      rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
      exact hσ.glue_map _
    exact (hs.glue_map z).trans ((hσ'.glue_map z).symm.trans (congrArg d.isCut.glue h₁).symm)

/-- Nothing is glued. -/
def refl (A : Pieces.{u}) : Cut A A where
  Joint := PEmpty
  fst := PEmpty.elim
  snd := PEmpty.elim
  outer := id
  proj := id
  isCut := by
    refine ⟨A.isEnds, fun p => p.elim, fun p => p.elim, fun _ => rfl, fun _ => rfl, ?_,
      fun p => p.elim, surjective_id, fun _ => rfl, fun p => p.elim, fun g _ => ⟨g, fun _ => rfl⟩⟩
    refine ⟨?_, fun e => ⟨.inl e, rfl⟩⟩
    rintro (e | p | p) (e' | p' | p') h
    exacts [congrArg _ h, p'.elim, p'.elim, p.elim, p.elim, p.elim, p.elim, p.elim, p.elim]
  sign_outer _ := rfl

theorem glue_refl (A : Pieces.{u}) (z : A.Space) : (refl A).glue z = z := by
  obtain ⟨z, rfl⟩ := A.toSpace_surjective z
  have h : (refl A).isCut.IsSection .id := by
    refine ⟨Chain.hom_ext fun x => ?_, fun x => Submodule.subset_span ⟨x, rfl, rfl⟩⟩
    rw [LinearMap.comp_id, Chain.map_of]
    rfl
  have h' := h.glue_map z
  rwa [ExteriorAlgebra.map_id] at h'

/-- Two ways to glue pieces, side by side. -/
def sum (c : Cut A B) (d : Cut C D) : Cut (A.sum C) (B.sum D) where
  Joint := c.Joint ⊕ d.Joint
  fst := Sum.map c.fst d.fst
  snd := Sum.map c.snd d.snd
  outer := Sum.map c.outer d.outer
  proj := Sum.map c.proj d.proj
  isCut := by
    have hc := c.isCut
    have hd := d.isCut
    refine ⟨(A.sum C).isEnds, ?_, ?_, ?_, ?_, ?_, ?_, hc.surjective.sumMap hd.surjective, ?_, ?_,
      fun g hg => ?_⟩
    · rintro (p | p)
      exacts [congrArg Sum.inl (hc.fst_neg p), congrArg Sum.inr (hd.fst_neg p)]
    · rintro (p | p)
      exacts [congrArg Sum.inl (hc.snd_neg p), congrArg Sum.inr (hd.snd_neg p)]
    · rintro (p | p)
      exacts [congrArg Sum.inl (hc.outer_neg p), congrArg Sum.inr (hd.outer_neg p)]
    · rintro (p | p)
      exacts [congrArg Sum.inl (hc.proj_neg p), congrArg Sum.inr (hd.proj_neg p)]
    · let e : (B.End ⊕ D.End) ⊕ ((c.Joint ⊕ d.Joint) ⊕ (c.Joint ⊕ d.Joint)) ≃
          (B.End ⊕ (c.Joint ⊕ c.Joint)) ⊕ (D.End ⊕ (d.Joint ⊕ d.Joint)) :=
        ((Equiv.refl _).sumCongr (Equiv.sumSumSumComm _ _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _)
      refine (congrArg Bijective (funext ?_)).mp
        ((hc.bijective.sumMap hd.bijective).comp e.bijective)
      rintro ((x | x) | (x | x) | (x | x)) <;> rfl
    · rintro (p | p)
      exacts [hc.sign_snd p, hd.sign_snd p]
    · rintro (p | p)
      exacts [congrArg Sum.inl (hc.proj_outer p), congrArg Sum.inr (hd.proj_outer p)]
    · rintro (p | p)
      exacts [congrArg Sum.inl (hc.proj_eq p), congrArg Sum.inr (hd.proj_eq p)]
    · obtain ⟨u, hu⟩ := hc.exists_eq (g ∘ Sum.inl) fun p => hg (.inl p)
      obtain ⟨v, hv⟩ := hd.exists_eq (g ∘ Sum.inr) fun p => hg (.inr p)
      refine ⟨Sum.elim u v, ?_⟩
      rintro (x | x)
      exacts [hu x, hv x]
  sign_outer := by
    rintro (p | p)
    exacts [c.sign_outer p, d.sign_outer p]

theorem isSection_sum (c : Cut A B) (d : Cut C D) {σ : Chain B.Piece →ₗ[ℝ] Chain A.Piece}
    {σ' : Chain D.Piece →ₗ[ℝ] Chain C.Piece} (hσ : c.isCut.IsSection σ)
    (hσ' : d.isCut.IsSection σ') : ∃ s, (c.sum d).isCut.IsSection s ∧
      s ∘ₗ (isSum B D).left = (isSum A C).left ∘ₗ σ ∧
        s ∘ₗ (isSum B D).right = (isSum A C).right ∘ₗ σ' := by
  let f : (B.sum D).Piece → Chain (A.sum C).Piece :=
    Sum.elim (fun x => (isSum A C).left (σ (.of x))) fun x => (isSum A C).right (σ' (.of x))
  have hf (x) : f (-x) = -f x := by
    obtain x | x := x
    · refine (congrArg (fun y => (isSum A C).left (σ y)) (Chain.of_neg x)).trans ?_
      rw [map_neg, map_neg]
      rfl
    · refine (congrArg (fun y => (isSum A C).right (σ' y)) (Chain.of_neg x)).trans ?_
      rw [map_neg, map_neg]
      rfl
  have h₁ : Chain.lift f hf ∘ₗ (isSum B D).left = (isSum A C).left ∘ₗ σ := Chain.hom_ext fun x => by
    rw [LinearMap.comp_apply, Chain.map_of, Chain.lift_of]
    rfl
  have h₂ : Chain.lift f hf ∘ₗ (isSum B D).right = (isSum A C).right ∘ₗ σ' :=
    Chain.hom_ext fun x => by
      rw [LinearMap.comp_apply, Chain.map_of, Chain.lift_of]
      rfl
  have h₃ : (c.sum d).isCut.proj ∘ₗ (isSum A C).left = (isSum B D).left ∘ₗ c.isCut.proj :=
    Chain.hom_ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Chain.map_of, Chain.map_of, Chain.map_of,
        Chain.map_of]
      rfl
  have h₄ : (c.sum d).isCut.proj ∘ₗ (isSum A C).right = (isSum B D).right ∘ₗ d.isCut.proj :=
    Chain.hom_ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Chain.map_of, Chain.map_of, Chain.map_of,
        Chain.map_of]
      rfl
  refine ⟨Chain.lift f hf, ⟨Chain.hom_ext ?_, ?_⟩, h₁, h₂⟩
  · rintro (x | x)
    · refine (congrArg (c.sum d).isCut.proj (Chain.lift_of f hf (inl x))).trans ?_
      exact (LinearMap.congr_fun h₃ _).trans ((congrArg (isSum B D).left
        (LinearMap.congr_fun hσ.proj_comp (.of x))).trans (Chain.map_of _ _ _))
    · refine (congrArg (c.sum d).isCut.proj (Chain.lift_of f hf (inr x))).trans ?_
      exact (LinearMap.congr_fun h₄ _).trans ((congrArg (isSum B D).right
        (LinearMap.congr_fun hσ'.proj_comp (.of x))).trans (Chain.map_of _ _ _))
  · rintro (x | x)
    · refine (congrArg (· ∈ Submodule.span ℝ _) (Chain.lift_of f hf (inl x))).mpr ?_
      refine (Submodule.span_le (p := (Submodule.span ℝ _).comap (isSum A C).left)).2 ?_
        (hσ.mem_span x)
      rintro _ ⟨y, rfl, rfl⟩
      exact Submodule.subset_span ⟨.inl y, rfl, (Chain.map_of _ _ _).symm⟩
    · refine (congrArg (· ∈ Submodule.span ℝ _) (Chain.lift_of f hf (inr x))).mpr ?_
      refine (Submodule.span_le (p := (Submodule.span ℝ _).comap (isSum A C).right)).2 ?_
        (hσ'.mem_span x)
      rintro _ ⟨y, rfl, rfl⟩
      exact Submodule.subset_span ⟨.inr y, rfl, (Chain.map_of _ _ _).symm⟩

/-- The map of Fock spaces for pieces that are glued side by side. -/
theorem glue_sum (c : Cut A B) (d : Cut C D) (z : A.Space) (w : C.Space) :
    (c.sum d).glue (mul z w) = mul (c.glue z) (d.glue w) := by
  obtain ⟨σ, hσ⟩ := c.exists_isSection
  obtain ⟨σ', hσ'⟩ := d.exists_isSection
  have key (z : ExteriorAlgebra ℝ (Chain B.Piece)) (w : ExteriorAlgebra ℝ (Chain D.Piece)) :
      (c.sum d).glue (mul (A.toSpace (ExteriorAlgebra.map σ z))
        (C.toSpace (ExteriorAlgebra.map σ' w))) = mul (B.toSpace z) (D.toSpace w) := by
    obtain ⟨s, hs, h₁, h₂⟩ := isSection_sum c d hσ hσ'
    have h : push inl inl_neg (ExteriorAlgebra.map σ z) * push inr inr_neg
        (ExteriorAlgebra.map σ' w) = ExteriorAlgebra.map s (push inl inl_neg z *
          push inr inr_neg w) := by
      rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
        ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map,
        ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
      exact congrArg₂ (fun f g => ExteriorAlgebra.map f z * ExteriorAlgebra.map g w) h₁.symm h₂.symm
    exact (congrArg (c.sum d).glue ((mul_mk _ _).trans (congrArg _ h))).trans (hs.glue_map _)
  have key' (z : ExteriorAlgebra ℝ (Chain B.Piece)) (w : C.Space) :
      (c.sum d).glue (mul (A.toSpace (ExteriorAlgebra.map σ z)) w) =
        mul (B.toSpace z) (d.glue w) := by
    refine LinearMap.congr_fun (hσ'.hom_ext
      (F := (c.sum d).glue ∘ₗ mul (A.toSpace (ExteriorAlgebra.map σ z)))
      (F' := mul (B.toSpace z) ∘ₗ d.glue) (fun p w => ?_) (fun p w => ?_) fun w => ?_) w
    · have h (e) := act_inr_mul e (A.parity (A.toSpace (ExteriorAlgebra.map σ z))) w
      simp only [Space.parity_parity] at h
      refine (congrArg (c.sum d).glue (h _)).symm.trans
        (Eq.trans ?_ (congrArg (c.sum d).glue (h _)))
      exact (c.sum d).isCut.glue_act_fst (.inr p) _
    · exact congrArg (mul (B.toSpace z)) (d.isCut.glue_act_fst p w)
    · exact (key z w).trans (congrArg (mul (B.toSpace z)) (hσ'.glue_map w)).symm
  refine LinearMap.congr_fun (hσ.hom_ext (F := (c.sum d).glue ∘ₗ mul.flip w)
    (F' := mul.flip (d.glue w) ∘ₗ c.glue) (fun p z => ?_) (fun p z => ?_) fun z => ?_) z
  · refine (congrArg (c.sum d).glue (act_inl_mul _ z w)).symm.trans
      (Eq.trans ?_ (congrArg (c.sum d).glue (act_inl_mul _ z w)))
    exact (c.sum d).isCut.glue_act_fst (.inl p) _
  · exact congrArg (mul.flip (d.glue w)) (c.isCut.glue_act_fst p z)
  · exact (key' z w).trans (congrArg (mul.flip (d.glue w)) (hσ.glue_map z)).symm

end Cut

end Fock

end
