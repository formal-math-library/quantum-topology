import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Chains
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Operations

/-!
# Splittings beside the joined disc commute

The shifted splittings in two discs commute, as those of the cocone do.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscJoining

universe w v u vE uE uS uU

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {U : Type uU} [TopologicalSpace U] {o' : SurfaceOrientation U}
  (I : DiscJoining o' o) (σ : DiscCocone k A E o) (α : A) {r : ℕ}

/-- A shifted cast and renumbering is a move fixing the joined disc. -/
theorem shiftValue_move (τ : Equiv.Perm (Fin r)) {e e' : DiscEmbeddings o' r} {X X' : Fin r → A}
    (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ) :
    (shiftValue I σ α).cast he hX ≪≫ DiscValue.relabelAt (shiftRelabel I σ α τ) e X =
      σ.move (fixFirst τ) ((congrArg (I.join r) he).trans (I.join_relabel τ e))
        ((congrArg (Fin.cons α) hX).trans (DiscTuple.cons_fixFirst A α τ X)) := by
  subst he hX
  exact Iso.refl_trans _

omit [Preadditive E] in
theorem assoc_chain {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z₈ Z₉ Z : E} (m : Z₀ ≅ Z₁) (p : Z₁ ≅ Z₂) (f : Z₂ ≅ Z₃)
    (q : Z₃ ≅ Z₄) (m' : Z₄ ≅ Z₅) (p' : Z₅ ≅ Z₆) (f' : Z₆ ≅ Z₇) (q' : Z₇ ≅ Z₈) (m'' : Z₈ ≅ Z₉)
    (g : Z₉ ≅ Z) :
    m ≪≫ (p ≪≫ f ≪≫ q) ≪≫ m' ≪≫ (p' ≪≫ f' ≪≫ q') ≪≫ m'' ≪≫ g =
      ((m ≪≫ p) ≪≫ f ≪≫ ((q ≪≫ m') ≪≫ p') ≪≫ f' ≪≫ (q' ≪≫ m'')) ≪≫ g := by
  simp only [Iso.trans_assoc]

/-- Two shifted splittings between moves, as a chain of the cocone. -/
theorem shift_fuseChain {P : Equiv.Perm (Fin (r + 3))} {Q : Equiv.Perm (Fin (r + 2))}
    {R : Equiv.Perm (Fin (r + 1))} {eA : DiscEmbeddings o' (r + 2)} {eB : DiscEmbeddings o' (r + 1)}
    {eL : DiscEmbeddings o (r + 4)} {eR : DiscEmbeddings o (r + 2)} {XA : Fin (r + 3) → A}
    {XB : Fin (r + 2) → A} {XL : Fin (r + 4) → A} {XR : Fin (r + 2) → A}
    (hP : eL = (DiscConfiguration.relabel (fixFirst P)).precomp
      (I.join (r + 3) ((DiscConfiguration.pair (r + 1)).precomp eA)))
    (hP' : XL = Fin.cons α XA ∘ fixFirst P)
    (hQ : I.join (r + 2) eA = (DiscConfiguration.relabel (fixFirst Q)).precomp
      (I.join (r + 2) ((DiscConfiguration.pair r).precomp eB)))
    (hQ' : Fin.cons α ((DiscTuple.merge A (r + 1)).obj XA) =
      (Fin.cons α XB : Fin (r + 3) → A) ∘ fixFirst Q)
    (hR : I.join (r + 1) eB = (DiscConfiguration.relabel (fixFirst R)).precomp eR)
    (hR' : Fin.cons α ((DiscTuple.merge A r).obj XB) = XR ∘ fixFirst R) :
    ∃ he hX,
    σ.move (fixFirst P) hP hP' ≪≫ DiscValue.fuseAt (shiftFuse I σ α) eA XA ≪≫
        σ.move (fixFirst Q) hQ hQ' ≪≫ DiscValue.fuseAt (shiftFuse I σ α) eB XB ≪≫
        σ.move (fixFirst R) hR hR' =
      (σ.fuseOperation (r + 2)).chain (σ.fuseOperation (r + 1)) (eL := eL) (eR := eR) (XL := XL)
          (XR := XR) (rotateThree (r + 1) * fixFirst P)
        (rotateThree r * (fixFirst Q * swapFirst (r + 1))) (fixFirst R * swapFirst r) he hX := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  refine ((congrArg (fun g => _ ≪≫ _ ≪≫ _ ≪≫ _ ≪≫ g) (Iso.trans_refl _).symm).trans
    (assoc_chain (σ.move (fixFirst P) hP hP') _ _ _ (σ.move (fixFirst Q) hQ hQ') _ _ _
      (σ.move (fixFirst R) hR hR') (Iso.refl _))).trans ((Iso.trans_refl _).trans ?_)
  rw [σ.move_trans, σ.move_trans, σ.move_trans, σ.move_trans]
  exact (σ.fuseOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) _ _ _ _ _ _ _ _ _

theorem fixFirst_one : fixFirst (1 : Equiv.Perm (Fin r)) = 1 :=
  Equiv.ext (Fin.cases rfl fun _ => rfl)

/-- Two shifted splittings with a move between them, as a chain of the cocone. -/
theorem shift_fuseChain_inner {Q : Equiv.Perm (Fin (r + 2))}
    {eA : DiscEmbeddings o' (r + 2)} {eB : DiscEmbeddings o' (r + 1)} {XA : Fin (r + 3) → A}
    {XB : Fin (r + 2) → A}
    (hQ : I.join (r + 2) eA = (DiscConfiguration.relabel (fixFirst Q)).precomp
      (I.join (r + 2) ((DiscConfiguration.pair r).precomp eB)))
    (hQ' : Fin.cons α ((DiscTuple.merge A (r + 1)).obj XA) =
      (Fin.cons α XB : Fin (r + 3) → A) ∘ fixFirst Q) :
    ∃ he hX,
    DiscValue.fuseAt (shiftFuse I σ α) eA XA ≪≫ σ.move (fixFirst Q) hQ hQ' ≪≫
        DiscValue.fuseAt (shiftFuse I σ α) eB XB =
      (σ.fuseOperation (r + 2)).chain (σ.fuseOperation (r + 1))
        (eL := I.join (r + 3) ((DiscConfiguration.pair (r + 1)).precomp eA))
        (eR := I.join (r + 1) eB) (XL := Fin.cons α XA)
        (XR := Fin.cons α ((DiscTuple.merge A r).obj XB)) (rotateThree (r + 1))
        (rotateThree r * (fixFirst Q * swapFirst (r + 1))) (swapFirst r) he hX := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  show (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫ σ.move _ hQ hQ' ≪≫
    σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _ = _
  simp only [Iso.trans_assoc]
  rw [σ.move_trans_assoc, σ.move_trans_assoc]
  exact (σ.fuseOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) _ _ _ _ _ _ _ _ _

/-- The shifted splittings in two discs commute. -/
theorem shift_fuse_fuse (e : DiscEmbeddings o' (r + 2)) (a b c d : A) (T : Fin r → A) :
    DiscValue.fuseAt (shiftFuse I σ α) _ (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T)))) ≪≫
      (shiftValue I σ α).cast rfl (X' := Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      DiscValue.relabelAt (shiftRelabel I σ α (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt (shiftFuse I σ α) e (Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T))) =
      (shiftValue I σ α).cast (DiscConfiguration.pair_pair e)
        (X' := Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) ∘ reverseFour r)
        (DiscTuple.cons_reverseFour _ _ _ _ _) ≪≫
      DiscValue.relabelAt (shiftRelabel I σ α (reverseFour r)) _ _ ≪≫
      DiscValue.fuseAt (shiftFuse I σ α) _ _ ≪≫
      (shiftValue I σ α).cast rfl
        (X' := Fin.cons a (Fin.cons b (Fin.cons (d ⊗ c) T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      DiscValue.relabelAt (shiftRelabel I σ α (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt (shiftFuse I σ α) _ _ ≪≫
      (shiftValue I σ α).cast rfl (X' := Fin.cons (d ⊗ c) (Fin.cons (a ⊗ b) T) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
      DiscValue.relabelAt (shiftRelabel I σ α (swapFirst r)) e _ := by
  refine (congrArg₂ (fun f g => f ≪≫ g) rfl ((Iso.trans_assoc _ _ _).symm.trans
    (congrArg (· ≪≫ _) (shiftValue_move I σ α (swapOuter r) _ _)))).trans ?_
  refine Eq.trans ?_ (Eq.symm ((Iso.trans_assoc _ _ _).symm.trans (congrArg₂ (fun f g => f ≪≫ g)
    (shiftValue_move I σ α (reverseFour r) _ _) (congrArg₂ (fun f g => f ≪≫ g) rfl
      ((Iso.trans_assoc _ _ _).symm.trans (congrArg₂ (fun f g => f ≪≫ g)
        (shiftValue_move I σ α (swapOuter r) _ _) (congrArg₂ (fun f g => f ≪≫ g) rfl
          (shiftValue_move I σ α (swapFirst r) _ _))))))))
  obtain ⟨_, _, e₁⟩ := shift_fuseChain_inner I σ α (Q := swapOuter r)
    (eA := (DiscConfiguration.relabel (swapOuter r)).precomp
      ((DiscConfiguration.pair (r + 1)).precomp e)) (eB := e)
    (XA := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T))))
    (XB := Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T)))
    (I.join_relabel _ _) (funext (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
  obtain ⟨_, _, e₂⟩ := (σ.fuseOperation (r + 1 + 2)).chain_slide (σ.fuseOperation (r + 1 + 1))
    (σ.fuseOperation_slides (rotateThree r)) (σ.fuseOperation_slides (swapFirst r))
    (P := rotateThree (r + 1 + 1))
    (Q := rotateThree (r + 1) * (fixFirst (swapOuter r) * swapFirst (r + 1 + 1)))
    (R := swapFirst (r + 1))
    (P' := fixFirst (fixFirst (rotateThree r)) * rotateThree (r + 1 + 1))
    (Q' := swapOuter (r + 1)) (R' := swapFirst (r + 1) * fixFirst (swapFirst r))
    rfl
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
  obtain ⟨_, _, e₃⟩ := σ.fuse_fuse_chain _ _
  refine (e₁.trans (e₂.trans e₃)).trans ?_
  refine Eq.trans ?_ (shift_fuseChain I σ α _ _ _ _ _ _).2.2.symm
  obtain ⟨_, _, e₄⟩ := (σ.fuseOperation (r + 1 + 2)).chain_slide (σ.fuseOperation (r + 1 + 1))
    (σ.fuseOperation_slides (rotateThree r)) (σ.fuseOperation_slides (swapFirst r))
    (P := rotateThree (r + 1 + 1) * fixFirst (reverseFour r))
    (Q := rotateThree (r + 1) * (fixFirst (swapOuter r) * swapFirst (r + 1 + 1)))
    (R := fixFirst (swapFirst r) * swapFirst (r + 1))
    (P' := reverseFour (r + 1) *
      (fixFirst (fixFirst (rotateThree r)) * rotateThree (r + 1 + 1)))
    (Q' := swapOuter (r + 1))
    (R' := swapFirst (r + 1) * fixFirst (swapFirst r) * swapFirst (r + 1))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) _ _
  exact e₄.symm

end Canon.DiscJoining

end
