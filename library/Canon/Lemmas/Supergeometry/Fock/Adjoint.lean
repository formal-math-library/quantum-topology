import Canon.Lemmas.Supergeometry.Fock.PairingProduct

/-!
# Gluing and the pairing of Fock spaces

Gluing a bordism on one side of the pairing is adjoint to gluing it on the other side.
-/

open Module Function

noncomputable section

universe u

namespace Fock

open Pieces

namespace Cut

variable {A A' B B' : Pieces.{u}} {c : Cut A B} {c' : Cut A' B'} {i : Iso A' A.opposite}
  {j : Iso B' B.opposite}

theorem surjective_glue (c : Cut A B) : Surjective c.glue := fun x => by
  obtain ⟨σ, hσ⟩ := c.exists_isSection
  obtain ⟨x, rfl⟩ := B.toSpace_surjective x
  exact ⟨_, hσ.glue_map x⟩

theorem pair_glue (h : ∀ x, c.proj (i.onPiece x) = j.onPiece (c'.proj x))
    (h' : ∀ p, ∃ p', i.onEnd (c'.fst p) = c.fst p' ∧ i.onEnd (c'.snd p) = c.snd p')
    (hc : ∀ p, c.fst p ≠ -c.fst p) {z : A.Space}
    (hz : ∀ p, A.isEnds.act (.of (c.fst p)) z = -A.isEnds.act (.of (c.snd p)) z) (z' : A'.Space) :
    j.pair (c.glue z) (c'.glue z') = i.pair z z' := by
  rw [Iso.pair_apply, ← glue_map (c' := c.opposite) h h']
  exact dual_glue hc hz _

/-- The Fock space of the glued pieces consists of the images of the elements that are invariant at
the points where the pieces are glued. -/
theorem exists_invariant (hc : ∀ p, c.fst p ≠ -c.fst p) (x : B.Space) : ∃ z, c.glue z = x ∧
    ∀ p, A.isEnds.act (.of (c.fst p)) z = -A.isEnds.act (.of (c.snd p)) z := by
  obtain ⟨z, hz⟩ := (Iso.refl A.opposite).bijective_pair.2
    ((Iso.refl B.opposite).pair x ∘ₗ c.opposite.glue)
  have hz (w) : (Iso.refl A.opposite).pair z w = (Iso.refl B.opposite).pair x (c.opposite.glue w) :=
    LinearMap.congr_fun hz w
  have h : ∀ p, A.isEnds.act (.of (c.fst p)) z = -A.isEnds.act (.of (c.snd p)) z := fun p => by
    refine (Iso.refl A.opposite).eq_of_pair fun w => ?_
    have key : (Iso.refl A.opposite).pair z (A.opposite.isEnds.act (.of (c.fst p))
        (A.opposite.parity w)) = (Iso.refl A.opposite).pair z (A.opposite.isEnds.act
          (.of (c.snd p)) (A.opposite.parity w)) :=
      (hz _).trans ((congrArg _ (c.opposite.isCut.glue_act_fst p _)).trans (hz _).symm)
    have h₁ := (Iso.refl A.opposite).pair_act (c.fst p) z w
    have h₂ := (Iso.refl A.opposite).pair_act (c.snd p) z w
    refine h₁.trans ?_
    rw [map_neg, LinearMap.neg_apply]
    refine (congrArg Neg.neg ?_).trans (congrArg Neg.neg h₂.symm)
    change A.sign (c.fst p) * _ = -(A.sign (c.snd p) * _)
    rw [c.isCut.sign_snd, neg_mul, neg_neg]
    exact congrArg _ key
  refine ⟨z, (Iso.refl B.opposite).eq_of_pair fun w => ?_, h⟩
  obtain ⟨w, rfl⟩ := c.opposite.surjective_glue w
  exact (pair_glue (c := c) (c' := c.opposite) (i := .refl A.opposite) (j := .refl B.opposite)
    (fun _ => rfl) (fun p => ⟨p, rfl, rfl⟩) hc h w).trans (hz w)

end Cut

attribute [local instance] sumNeg

theorem Pieces.exists_homogeneous_add {A : Pieces.{u}} (x : A.Space) : ∃ y z, x = y + z ∧
    A.parity y = (-1 : ℤ) ^ 0 • y ∧ A.parity z = (-1 : ℤ) ^ 1 • z := by
  refine ⟨(2⁻¹ : ℝ) • (x + A.parity x), (2⁻¹ : ℝ) • (x - A.parity x), ?_, ?_, ?_⟩
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  · rw [map_smul, map_add, Space.parity_parity, add_comm, pow_zero, one_smul]
  · rw [map_smul, map_sub, Space.parity_parity, pow_one, neg_one_smul, ← smul_neg, neg_sub]

/-- The pairing of the Fock spaces of `n` and `-n` copies of a bordism. -/
abbrev Bordism.pair {P Q : Points.{u}} (B : Bordism P Q) (n : ℤ) :
    (B.copies n).Space →ₗ[ℝ] (B.copies (-n)).Space →ₗ[ℝ] ℝ :=
  (B.copiesNeg n).pair

theorem Points.copies_ne_neg {P : Points.{u}} (hP : ∀ p : P.Point, p ≠ -p) (n : ℤ)
    (p : (P.copies n).Point) : p ≠ -p := fun e => hP p.2 (eq_of_heq (Sigma.mk.inj e).2)

namespace Bordism.IsGluing

variable {P Q R : Points.{u}} {B₂ : Bordism Q R} {B₁ : Bordism P Q} {B : Bordism P R}
  {I : Bordism Q Q} {l : B₂.Piece → B.Piece} {r : B₁.Piece → B.Piece} {l₂ : B₂.Piece → B₂.Piece}
  {r₂ : I.Piece → B₂.Piece} {l₁ : I.Piece → B₁.Piece} {r₁ : B₁.Piece → B₁.Piece}

/-- An element is invariant at the points where two bordisms are glued. -/
def IsInvariant (h : IsGluing B₂ B₁ B l r) (z : (B₂.pieces.sum B₁.pieces).Space) : Prop :=
  ∀ p, (B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.fst p)) z =
    -(B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.snd p)) z

theorem exists_invariant (h : IsGluing B₂ B₁ B l r) (h₂ : IsGluing B₂ I B₂ l₂ r₂)
    (h₁ : IsGluing I B₁ B₁ l₁ r₁) (hl : ∀ x, l₂ x = x) (hr : ∀ x, r₁ x = x)
    (he : ∀ x, r (l₁ x) = l (r₂ x)) (hQ : ∀ q : Q.Point, q ≠ -q) (x₂ : B₂.Space) (x₁ : B₁.Space) :
    ∃ (z : (B₂.pieces.sum I.pieces).Space)
      (L : (B₂.pieces.sum I.pieces).Space →ₗ[ℝ] (B₂.pieces.sum B₁.pieces).Space),
        (∀ x u, L (mul x u) = mul x (h₁.glue u x₁)) ∧ h₂.cut.glue z = x₂ ∧ h₂.IsInvariant z ∧
          h.cut.glue (L z) = h.glue x₂ x₁ ∧ h.IsInvariant (L z) := by
  obtain ⟨z, hz, hz'⟩ := h₂.cut.exists_invariant (fun q e => hQ q
    (Sum.inl_injective (Sum.inl_injective e))) x₂
  obtain ⟨L, hL, -⟩ := (isSum B₂.pieces I.pieces).existsUnique_mul
    (mul.compl₂ (h₁.glue.flip x₁) : B₂.Space →ₗ[ℝ] I.Space →ₗ[ℝ] (B₂.pieces.sum B₁.pieces).Space)
  have hL (x u) : L (mul x u) = mul x (h₁.glue u x₁) := hL x u
  refine ⟨z, L, hL, hz, hz', ?_, fun q => ?_⟩
  · rw [← hz]
    refine LinearMap.congr_fun ((isSum B₂.pieces I.pieces).hom_ext (f := h.cut.glue ∘ₗ L)
      (g := h.glue.flip x₁ ∘ₗ h₂.cut.glue) fun x u => ?_) z
    exact (congrArg h.cut.glue (hL x u)).trans
      (glue_assoc h₁ h h₂ h (fun x => congrArg r (hr x)) he (fun x => congrArg l (hl x).symm) _ _ _)
  · have k₁ (z) : L ((B₂.pieces.sum I.pieces).isEnds.act (.of (h₂.cut.fst q)) z) =
        (B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.fst q)) (L z) :=
      LinearMap.congr_fun ((isSum B₂.pieces I.pieces).hom_ext
        (f := L ∘ₗ (B₂.pieces.sum I.pieces).isEnds.act (.of (h₂.cut.fst q)))
        (g := (B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.fst q)) ∘ₗ L) fun x u =>
          (congrArg L (act_inl_mul (A := B₂.pieces) (Sum.inl q : Q.Point ⊕ R.Point) x u)).trans
            ((hL _ _).trans ((act_inl_mul (A := B₂.pieces) (Sum.inl q : Q.Point ⊕ R.Point) x
              (h₁.glue u x₁)).symm.trans (congrArg _ (hL x u).symm)))) z
    have k₂ (z) : L ((B₂.pieces.sum I.pieces).isEnds.act (.of (h₂.cut.snd q)) z) =
        (B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.snd q)) (L z) :=
      LinearMap.congr_fun ((isSum B₂.pieces I.pieces).hom_ext
        (f := L ∘ₗ (B₂.pieces.sum I.pieces).isEnds.act (.of (h₂.cut.snd q)))
        (g := (B₂.pieces.sum B₁.pieces).isEnds.act (.of (h.cut.snd q)) ∘ₗ L) fun x u =>
          (congrArg L (act_inr_mul (B := I.pieces) (Sum.inr q : Q.Point ⊕ Q.Point) x u)).trans
            ((hL _ _).trans ((congrArg (mul _) (h₁.glue_actTarget q u x₁)).trans
              ((act_inr_mul (B := B₁.pieces) (Sum.inr q : P.Point ⊕ Q.Point) x
                (h₁.glue u x₁)).symm.trans (congrArg _ (hL x u).symm))))) z
    exact (k₁ z).symm.trans ((congrArg L (hz' q)).trans
      ((map_neg L _).trans (congrArg Neg.neg (k₂ z))))

theorem parity_glue_eq (h : IsGluing B₂ B₁ B l r) {x : B₂.Space} {y : B₁.Space} {p q : ℕ}
    (hx : B₂.pieces.parity x = (-1 : ℤ) ^ p • x) (hy : B₁.pieces.parity y = (-1 : ℤ) ^ q • y) :
    B.pieces.parity (h.glue x y) = (-1 : ℤ) ^ (p + q) • h.glue x y := by
  rw [parity_glue, hx, hy, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]

theorem pair_glue_of_isInvariant (h : IsGluing B₂ B₁ B l r) (n : ℤ) (hQ : ∀ q : Q.Point, q ≠ -q)
    {z : ((B₂.copies n).pieces.sum (B₁.copies n).pieces).Space} (hz : (h.copies n).IsInvariant z)
    (y₂ : (B₂.copies (-n)).Space) (y₁ : (B₁.copies (-n)).Space) :
    B.pair n ((h.copies n).cut.glue z) ((h.copies (-n)).glue y₂ y₁) =
      ((B₂.copiesNeg n).sumOpposite (B₁.copiesNeg n)).pair z (mul y₂ y₁) := by
  refine Cut.pair_glue (c := (h.copies n).cut) (c' := (h.copies (-n)).cut) ?_ ?_ ?_ hz _
  · rintro (x | x) <;> rfl
  · exact fun q => ⟨⟨Fin.cast (Int.natAbs_neg n) q.1, q.2⟩, rfl, rfl⟩
  · exact fun q e => Points.copies_ne_neg hQ n q (Sum.inl_injective (Sum.inl_injective e))

/-- Gluing on one side of the pairing is adjoint to gluing on the other side. -/
theorem pair_glue (h : IsGluing B₂ B₁ B l r) (h₂ : IsGluing B₂ I B₂ l₂ r₂)
    (h₁ : IsGluing I B₁ B₁ l₁ r₁) (hl : ∀ x, l₂ x = x) (hr : ∀ x, r₁ x = x)
    (he : ∀ x, r (l₁ x) = l (r₂ x)) (hQ : ∀ q : Q.Point, q ≠ -q) (n : ℤ)
    (x₂ : (B₂.copies n).Space) {y₂ : (B₂.copies (-n)).Space} {x₁ : (B₁.copies n).Space}
    (y₁ : (B₁.copies (-n)).Space) {v : (I.copies (-n)).Space} {p q : ℕ}
    (hx : (B₁.copies n).pieces.parity x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : (B₂.copies (-n)).pieces.parity y₂ = (-1 : ℤ) ^ q • y₂)
    (hv : ∀ u, I.pair n u v = B₁.pair n ((h₁.copies n).glue u x₁) y₁) :
    B.pair n ((h.copies n).glue x₂ x₁) ((h.copies (-n)).glue y₂ y₁) =
      (-1) ^ (p * q) * B₂.pair n x₂ ((h₂.copies (-n)).glue y₂ v) := by
  obtain ⟨z, L, hL, rfl, hz, hz', hLz⟩ := exists_invariant (h.copies n) (h₂.copies n) (h₁.copies n)
    (fun x => congrArg (Sigma.mk x.1) (hl x.2)) (fun x => congrArg (Sigma.mk x.1) (hr x.2))
    (fun x => congrArg (Sigma.mk x.1) (he x.2)) (Points.copies_ne_neg hQ n) x₂ x₁
  rw [← hz', pair_glue_of_isInvariant h n hQ hLz, pair_glue_of_isInvariant h₂ n hQ hz]
  have key (x : (B₂.copies n).Space) {u : (I.copies n).Space} {k : ℕ}
      (hu : (I.copies n).pieces.parity u = (-1 : ℤ) ^ k • u) :
      ((B₂.copiesNeg n).sumOpposite (B₁.copiesNeg n)).pair (L (mul x u)) (mul y₂ y₁) =
        (-1) ^ (p * q) * ((B₂.copiesNeg n).sumOpposite (I.copiesNeg n)).pair (mul x u)
          (mul y₂ v) := by
    rw [hL, Iso.pair_mul _ _ _ _ ((h₁.copies n).parity_glue_eq hu hx) hy,
      Iso.pair_mul _ _ _ _ hu hy, hv, add_mul, pow_add]
    ring
  let f := ((B₂.copiesNeg n).sumOpposite (B₁.copiesNeg n)).pair.flip (mul y₂ y₁) ∘ₗ L
  let g := (-1 : ℝ) ^ (p * q) •
    ((B₂.copiesNeg n).sumOpposite (I.copiesNeg n)).pair.flip (mul y₂ v)
  refine LinearMap.congr_fun ((isSum (B₂.copies n).pieces (I.copies n).pieces).hom_ext (f := f)
    (g := g) fun x u => ?_) z
  obtain ⟨u₀, u₁, rfl, hu₀, hu₁⟩ := Pieces.exists_homogeneous_add (A := (I.copies n).pieces) u
  exact (map_add (f ∘ₗ mul x) u₀ u₁).trans ((congrArg₂ (· + ·) (key x hu₀) (key x hu₁)).trans
    (map_add (g ∘ₗ mul x) u₀ u₁).symm)

end Bordism.IsGluing

end Fock

end
