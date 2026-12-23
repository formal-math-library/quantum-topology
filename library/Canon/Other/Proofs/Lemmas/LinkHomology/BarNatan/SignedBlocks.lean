import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MatchedBlocks

/-!
# Matched blocks with a sign

The matrix between neighbouring blocks is the diagonal of the signed edges at the changed
crossing, and matched blocks are isomorphic with any sign.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan CategoryTheory

variable {b : ℕ} {O : Type} [Fintype O] [LinearOrder O] {D D' : UnorientedVirtualTangleDiagram b}
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {σ τ : Finset (Fin D.numCrossings)} {k : Type*} [CommRing k]

section Edge

omit [Fintype O] [LinearOrder O] in
theorem joinState_covBy_of_local (hτ : ∀ i, o i ∉ τ) (h : σ ⋖ τ) (B : Finset O) :
    D.joinState o σ B ⋖ D.joinState o τ B := by
  obtain ⟨c, hc, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  have hout : ∀ i, o i ≠ c := fun i e => hτ i (e ▸ Finset.mem_insert_self c σ)
  rw [joinState_insert_local]
  exact Finset.covBy_insert (mt (mem_joinState_of_local hout).1 hc)

/-- The edge between extensions of neighbouring local states, without sign. -/
noncomputable def localSaddle (k : Type*) [CommRing k] (hD : D.IsPlanar) (hτ : ∀ i, o i ∉ τ)
    (h : σ ⋖ τ) (B : Finset O) :
    (⟨stateSmoothing hD (D.joinState o σ B)⟩ : UndottedCob k b) ⟶
      ⟨stateSmoothing hD (D.joinState o τ B)⟩ :=
  UndottedCob.ofCobordism (stateSaddle hD (joinState_covBy_of_local hτ h B))
    (isUndotted_stateSaddle hD _)

/-- The matrix between neighbouring blocks. -/
theorem blockEntry_covBy (hD : D.IsPlanar) (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) (h : σ ⋖ τ)
    {c : Fin D.numCrossings} (hc : τ \ σ = {c}) :
    blockEntry o k hD σ τ = Mat_.diagonal fun B =>
      ((-1) ^ (B.card + (σ.filter fun l => l < c).card) : k) • localSaddle k hD hτ h B := by
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  obtain rfl : a = c := Finset.singleton_injective ((Finset.insert_sdiff_cancel ha).symm.trans hc)
  exact blockEntry_local hD hσ (fun i e => hτ i (e ▸ Finset.mem_insert_self a σ)) ha
    (joinState_covBy_of_local hτ h)

variable {σ' τ' : Finset (Fin D'.numCrossings)} (M : LocalMatch D D' o o' σ σ' Empty)
  (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- The blocks of matched local states, with a sign. -/
noncomputable def LocalMatch.signedIso (k : Type*) [CommRing k] (m : ℕ) :
    blockStates o k hD σ ≅ blockStates o' k hD' σ' :=
  Mat_.diagonalIso fun B => negOnePowIso _ m ≪≫ M.iso₀ hD hD' B

theorem LocalMatch.signedIso_hom (m : ℕ) :
    (M.signedIso hD hD' k m).hom =
      Mat_.diagonal fun B => ((-1) ^ m : k) • (M.iso₀ (k := k) hD hD' B).hom := by
  show Mat_.diagonal (fun B => (negOnePowIso _ m ≪≫ M.iso₀ hD hD' B).hom) = _
  simp

theorem LocalMatch.blockEntry_comp_signedIso (m : ℕ) :
    blockEntry o k hD σ σ ≫ (M.signedIso hD hD' k m).hom =
      (M.signedIso hD hD' k m).hom ≫ blockEntry o' k hD' σ' σ' := by
  rw [M.signedIso_hom]
  exact blockEntry_comp_diagonal M.outer M.outer' fun B i hi => by
    rw [Linear.comp_smul, Linear.smul_comp, M.outerSaddle_comp_iso₀ hD hD' B i hi]

/-- Signed matched blocks carry signed diagonal maps to such maps. -/
theorem LocalMatch.diagonal_comp_signedIso {τ : Finset (Fin D.numCrossings)}
    {τ' : Finset (Fin D'.numCrossings)} (N : LocalMatch D D' o o' τ τ' Empty)
    {φ : ∀ B, (⟨stateSmoothing hD (D.joinState o σ B)⟩ : UndottedCob k b) ⟶
      ⟨stateSmoothing hD (D.joinState o τ B)⟩}
    {ψ : ∀ B, (⟨stateSmoothing hD' (D'.joinState o' σ' B)⟩ : UndottedCob k b) ⟶
      ⟨stateSmoothing hD' (D'.joinState o' τ' B)⟩} (m n : ℕ) (x y : Finset O → ℕ)
    (h : ∀ B, Even (x B + n + (m + y B)))
    (e : ∀ B, φ B ≫ (N.iso₀ (k := k) hD hD' B).hom = (M.iso₀ hD hD' B).hom ≫ ψ B) :
    Mat_.diagonal (fun B => ((-1) ^ x B : k) • φ B) ≫ (N.signedIso hD hD' k n).hom =
      (M.signedIso hD hD' k m).hom ≫ Mat_.diagonal (fun B => ((-1) ^ y B : k) • ψ B) := by
  rw [M.signedIso_hom, N.signedIso_hom, Mat_.diagonal_comp_diagonal,
    Mat_.diagonal_comp_diagonal]
  refine congrArg Mat_.diagonal (funext fun B => ?_)
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Linear.smul_comp, Linear.comp_smul,
    smul_smul, e, ← pow_add, ← pow_add, neg_one_pow_congr (R := k) (Nat.even_add.1 (h B))]

theorem neg_one_pow_smul_comp₃ {W X Y Z : UndottedCob k b} (l m n : ℕ) (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) :
    (((-1) ^ l : k) • f) ≫ (((-1) ^ m : k) • g) ≫ (((-1) ^ n : k) • h) =
      ((-1) ^ (l + m + n) : k) • (f ≫ g ≫ h) := by
  rw [Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    smul_smul, smul_smul, pow_add, pow_add, mul_assoc]

theorem neg_one_pow_smul_comp₃' {W X Y Z : UndottedCob k b} (l m n : ℕ) (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) :
    (((-1) ^ l : k) • f) ≫ (((-1) ^ m : k) • g) ≫ (((-1) ^ n : k) • h) =
      ((-1) ^ (l + m + n) : k) • ((f ≫ g) ≫ h) := by
  rw [neg_one_pow_smul_comp₃, Category.assoc]

end Edge

end Canon.UnorientedVirtualTangleDiagram
