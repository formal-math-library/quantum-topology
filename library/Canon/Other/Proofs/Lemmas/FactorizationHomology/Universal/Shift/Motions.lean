import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.MovedMotions
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Units

/-!
# Motions of small discs beside the joined disc

Joining a disc in front turns the motions of small discs into the same motions, renumbered, so the
shifted operations carry the structure of the coefficients too.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscJoining

universe w v u vE uE uS uU

section Pointwise

open scoped unitInterval

variable {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {U : Type uU} [TopologicalSpace U] {o' : SurfaceOrientation U} (I₀ : DiscJoining o' o)
  {r : ℕ} (e : DiscEmbeddings o' (r + 1)) (t : I)

theorem join_assoc :
    I₀.join (r + 3) (((DiscMotion.assoc r).config t).precomp e) =
      (DiscConfiguration.relabel
          (fixFirst (fixFirst (swapFirst r)) * rotateThree (r + 1))).precomp
        (((DiscMotion.assoc (r + 1)).config t).precomp
          ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))) <;>
    simp only [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
      DiscMotion.assoc, fixFirst, rotateThree, swapFirst, Equiv.Perm.mul_apply, Equiv.coe_fn_mk,
      Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply,
      Pi.one_apply, zero_add, one_mul, Subtype.coe_eta, I₀.join_zero,
      I₀.join_succ]

theorem join_grow (ε : ℂ) (hε : ‖ε‖ = 1) :
    I₀.join (r + 1) (((DiscMotion.grow r ε hε).config t).precomp e) =
      (DiscConfiguration.relabel (swapFirst r)).precomp
        (((DiscMotion.grow (r + 1) ε hε).config t).precomp
          ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
      DiscMotion.grow, swapFirst, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero,
      Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul, Subtype.coe_eta,
      I₀.join_zero, I₀.join_succ]

theorem join_halfTurn :
    I₀.join (r + 2) (((DiscMotion.halfTurn r).config t).precomp e) =
      (DiscConfiguration.relabel (rotateThree r)).precomp
        (((DiscMotion.halfTurn (r + 1)).config t).precomp
          ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    simp only [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
      DiscMotion.halfTurn, rotateThree, swapFirst, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
      Subtype.coe_eta, I₀.join_zero, I₀.join_succ]

theorem join_fullTurn :
    I₀.join (r + 1) (((DiscMotion.fullTurn r).config t).precomp e) =
      (DiscConfiguration.relabel (swapFirst r)).precomp
        (((DiscMotion.fullTurn (r + 1)).config t).precomp
          ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
      DiscMotion.fullTurn, swapFirst, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
      Subtype.coe_eta, I₀.join_zero, I₀.join_succ]

end Pointwise

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {U : Type uU} [TopologicalSpace U] {o' : SurfaceOrientation U}
  (I₀ : DiscJoining o' o) (σ : DiscCocone k A E o) (α : A) {r : ℕ}

omit [Preadditive E] in
theorem assoc_last {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z : E} (m : Z₀ ≅ Z₁) (f : Z₁ ≅ Z₂) (c : Z₂ ≅ Z₃)
    (f' : Z₃ ≅ Z₄) (n : Z₄ ≅ Z₅) (g : Z₅ ≅ Z) :
    m ≪≫ f ≪≫ c ≪≫ f' ≪≫ n ≪≫ g = (m ≪≫ f ≪≫ c ≪≫ f' ≪≫ n) ≪≫ g := by
  simp only [Iso.trans_assoc]

omit [Preadditive E] in
theorem assoc_four {Z₀ Z₁ Z₂ Z₃ Z₄ Z : E} (m : Z₀ ≅ Z₁) (f : Z₁ ≅ Z₂) (f' : Z₂ ≅ Z₃) (n : Z₃ ≅ Z₄)
    (g : Z₄ ≅ Z) : (m ≪≫ f ≪≫ f' ≪≫ n) ≪≫ g = m ≪≫ f ≪≫ f' ≪≫ n ≪≫ g := by
  simp only [Iso.trans_assoc]

omit [Preadditive E] in
theorem assoc_ops {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z : E} (p : Z₀ ≅ Z₁) (f : Z₁ ≅ Z₂) (q : Z₂ ≅ Z₃)
    (p' : Z₃ ≅ Z₄) (f' : Z₄ ≅ Z₅) (q' : Z₅ ≅ Z₆) (g : Z₆ ≅ Z) :
    (p ≪≫ f ≪≫ q) ≪≫ (p' ≪≫ f' ≪≫ q') ≪≫ g = (p ≪≫ f ≪≫ (q ≪≫ p') ≪≫ f' ≪≫ q') ≪≫ g := by
  simp only [Iso.trans_assoc]

omit [Preadditive E] in
theorem assoc_ops_move {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z : E} (p : Z₀ ≅ Z₁) (f : Z₁ ≅ Z₂) (q : Z₂ ≅ Z₃)
    (m : Z₃ ≅ Z₄) (p' : Z₄ ≅ Z₅) (f' : Z₅ ≅ Z₆) (q' : Z₆ ≅ Z₇) (g : Z₇ ≅ Z) :
    (p ≪≫ f ≪≫ q) ≪≫ m ≪≫ (p' ≪≫ f' ≪≫ q') ≪≫ g =
      (p ≪≫ f ≪≫ ((q ≪≫ m) ≪≫ p') ≪≫ f' ≪≫ q') ≪≫ g := by
  simp only [Iso.trans_assoc]

omit [Preadditive E] in
theorem assoc_ops_moves {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z : E} (m : Z₀ ≅ Z₁) (p : Z₁ ≅ Z₂) (f : Z₂ ≅ Z₃)
    (q : Z₃ ≅ Z₄) (m' : Z₄ ≅ Z₅) (p' : Z₅ ≅ Z₆) (f' : Z₆ ≅ Z₇) (q' : Z₇ ≅ Z) :
    m ≪≫ (p ≪≫ f ≪≫ q) ≪≫ m' ≪≫ (p' ≪≫ f' ≪≫ q') =
      (m ≪≫ p) ≪≫ f ≪≫ ((q ≪≫ m') ≪≫ p') ≪≫ f' ≪≫ q' := by
  simp only [Iso.trans_assoc]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- An isomorphism of the second entry, seen after exchanging the first two. -/
theorem swapFirst_consIso {X Y Z : A} (f : X ≅ Y) (T : Fin r → A) (i : Fin (r + 2)) :
    (DiscTuple.consIso f (Fin.cons Z T)).hom i ≫
        eqToHom (congrFun (DiscTuple.cons_swapFirst Y Z T) i) =
      eqToHom (congrFun (DiscTuple.cons_swapFirst X Z T) i) ≫
        (((DiscTuple.prepend A (r + 1)).obj Z).mapIso (DiscTuple.consIso f T)).hom
          (swapFirst r i) := by
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A shifted isomorphism of labels. -/
theorem shiftValue_mapIso (e : DiscEmbeddings o' r) {X Y : Fin r → A} (f : X ≅ Y) :
    (shiftValue I₀ σ α).mapIso e f =
      σ.value.mapIso (I₀.join r e) (((DiscTuple.prepend A r).obj α).mapIso f) :=
  Iso.ext rfl

/-- A shifted transport. -/
theorem shiftValue_transport {e e' : DiscEmbeddings o' r} (p : Path e e') (X : Fin r → A) :
    (shiftValue I₀ σ α).transport p X =
      σ.value.transport (p.map (I₀.join r).continuous) (Fin.cons α X) :=
  Iso.ext rfl

theorem shift_fuse_assoc (e : DiscEmbeddings o' (r + 1)) (a b c : A) (T : Fin r → A) :
    DiscValue.fuseAt (shiftFuse I₀ σ α) _ (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
        DiscValue.fuseAt (shiftFuse I₀ σ α) e (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫
        (shiftValue I₀ σ α).mapIso e (DiscTuple.consIso (α_ a b c) T) =
      (shiftValue I₀ σ α).transportMotion (DiscMotion.assoc r) e (DiscMotion.assoc_zero e)
          (DiscMotion.assoc_one e) _ ≪≫
        (shiftValue I₀ σ α).cast rfl
          (X' := Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ rotateThree r)
            (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        DiscValue.relabelAt (shiftRelabel I₀ σ α (rotateThree r)) _ _ ≪≫
        DiscValue.fuseAt (shiftFuse I₀ σ α) _ _ ≪≫
        (shiftValue I₀ σ α).cast rfl (X' := Fin.cons a (Fin.cons (b ⊗ c) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (shiftRelabel I₀ σ α (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt (shiftFuse I₀ σ α) e (Fin.cons a (Fin.cons (b ⊗ c) T)) := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ f) (Eq.symm ((Iso.trans_assoc _ _ _).symm.trans
    (congrArg₂ (fun f g => f ≪≫ _ ≪≫ g) (shiftValue_move I₀ σ α (rotateThree r) _ _)
      ((Iso.trans_assoc _ _ _).symm.trans (congrArg (fun f => f ≪≫ _)
        (shiftValue_move I₀ σ α (swapFirst r) _ _)))))))
  rw [DiscValue.transportMotion, shiftValue_transport]
  refine (congrArg (fun f => _ ≪≫ _ ≪≫ f) (shiftValue_mapIso I₀ σ α _ _)).trans ?_
  show (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫
      (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫ _ =
    _ ≪≫ σ.move _ _ _ ≪≫ (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫
      σ.move _ _ _ ≪≫ (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _)
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ f) (assoc_ops_moves _ _ _ _ _ _ _ _)).symm
  refine (assoc_ops _ _ _ _ _ _ _).trans ?_
  rw [σ.move_trans, σ.move_trans]
  refine (congrArg (fun f => (_ ≪≫ _ ≪≫ f ≪≫ _ ≪≫ _) ≪≫ _) (σ.move_trans _ _ _ _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ f ≪≫ _ ≪≫ _)
    (σ.move_trans _ _ _ _ _ _)).symm
  refine ((congrArg (fun f => f ≪≫ _)
    ((σ.fuseOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) _ _ _ _ _ _ _ _ _)).trans ?_)
  have slides₂ : (σ.fuseOperation (r + 1)).Slides 1 1 := by
    simpa only [fixFirst_one] using σ.fuseOperation_slides (1 : Equiv.Perm (Fin (r + 1)))
  obtain ⟨he₁, _, e₁⟩ := (σ.fuseOperation (r + 2)).chain_slide (σ.fuseOperation (r + 1))
    (σ.fuseOperation_slides (swapFirst r)) slides₂ (P := rotateThree (r + 1))
    (P' := fixFirst (fixFirst (swapFirst r)) * rotateThree (r + 1))
    (Q := rotateThree r * swapFirst (r + 1)) (Q' := 1) (R := swapFirst r) (R' := swapFirst r)
    rfl (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
    (mul_one _).symm _ _
  obtain ⟨_, _, e₂⟩ := (σ.fuseOperation (r + 2)).eq_chain_one (σ.fuseOperation (r + 1))
    (fixFirst (fixFirst (swapFirst r)) * rotateThree (r + 1)) (swapFirst r)
    (eL := I₀.join (r + 3) ((DiscConfiguration.pair (r + 1)).precomp
      ((DiscConfiguration.pair r).precomp e)))
    (eB := (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))
    (XL := Fin.cons α (Fin.cons a (Fin.cons b (Fin.cons c T))))
    (XA := Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons α T))))
    (XR := Fin.cons α (Fin.cons ((a ⊗ b) ⊗ c) T))
    (he₁.trans (congrArg _ (congrArg _ (DiscConfiguration.relabel_one_precomp _))))
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))) rfl
    (DiscTuple.cons_swapFirst _ _ _)
  refine (congrArg (fun f => f ≪≫ _) (e₁.trans e₂.symm)).trans ?_
  refine (assoc_four _ _ _ _ _).trans ?_
  obtain ⟨_, _, e₃⟩ := σ.fuse_assoc_move
    (P := fixFirst (fixFirst (swapFirst r)) * rotateThree (r + 1)) (R := swapFirst r)
    (eB := (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))
    (T := Fin.cons α T) (a := a) (b := b) (c := c)
    (eR := I₀.join (r + 1) e) (XL := Fin.cons α (Fin.cons a (Fin.cons b (Fin.cons c T))))
    (he₁.trans (congrArg _ (congrArg _ (DiscConfiguration.relabel_one_precomp _))))
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))) rfl
    (DiscTuple.cons_swapFirst _ _ _) (DiscTuple.cons_swapFirst _ _ _)
    (((DiscTuple.prepend A (r + 1)).obj α).mapIso (DiscTuple.consIso (α_ a b c) T))
    (swapFirst_consIso _ _)
    (((DiscMotion.assoc r).path e (DiscMotion.assoc_zero e) (DiscMotion.assoc_one e)).map
      (I₀.join (r + 3)).continuous)
    (fun t => join_assoc I₀ e t)
  refine e₃.trans (congrArg (fun f => _ ≪≫ f) ?_)
  refine Eq.trans ?_
    ((σ.fuseOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) _ _ _ _ _ _ _ _ _).symm
  obtain ⟨_, _, e₄⟩ := (σ.fuseOperation (r + 2)).chain_slide (σ.fuseOperation (r + 1))
    (σ.fuseOperation_slides (swapFirst r)) slides₂
    (P := rotateThree (r + 1) * (fixFirst (fixFirst (swapFirst r)) * rotateThree (r + 1)))
    (P' := rotateThree (r + 1) * fixFirst (rotateThree r))
    (Q := swapFirst (r + 1)) (Q' := rotateThree r * (fixFirst (swapFirst r) * swapFirst (r + 1)))
    (R := swapFirst r) (R' := swapFirst r)
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
    (mul_one _).symm _ _
  exact e₄

theorem shift_fuse_unit_left (e : DiscEmbeddings o' (r + 1)) (a : A) (T : Fin r → A) :
    DiscValue.unitAt (shiftUnit I₀ σ α) _ (Fin.cons a T) ≪≫
        DiscValue.fuseAt (shiftFuse I₀ σ α) e (Fin.cons (𝟙_ A) (Fin.cons a T)) ≪≫
        (shiftValue I₀ σ α).mapIso e (DiscTuple.consIso (λ_ a) T) =
      (shiftValue I₀ σ α).transportMotion (DiscMotion.grow r 1 norm_one) e
        (DiscMotion.grow_one_zero e) (DiscMotion.grow_one 1 norm_one e) _ := by
  rw [DiscValue.transportMotion, shiftValue_transport]
  refine (congrArg (fun f => _ ≪≫ _ ≪≫ f) (shiftValue_mapIso I₀ σ α _ _)).trans ?_
  show (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫
      (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫ _ = _
  rw [σ.cast_eq_move]
  refine (assoc_ops _ _ _ _ _ _ _).trans ?_
  refine (congrArg (fun f => (_ ≪≫ _ ≪≫ f ≪≫ _ ≪≫ _) ≪≫ _) (σ.move_trans _ _ _ _ _ _)).trans ?_
  refine (congrArg (fun f => f ≪≫ _)
    ((σ.unitOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) _ _ _ _ _ _ _ _ _)).trans ?_
  have slides₂ : (σ.fuseOperation (r + 1)).Slides 1 1 := by
    simpa only [fixFirst_one] using σ.fuseOperation_slides (1 : Equiv.Perm (Fin (r + 1)))
  obtain ⟨he₁, _, e₁⟩ := (σ.unitOperation (r + 2)).chain_slide (σ.fuseOperation (r + 1))
    (σ.unitOperation_slides (swapFirst r)) slides₂ (P := 1) (P' := swapFirst r)
    (Q := rotateThree r * swapFirst (r + 1)) (Q' := 1) (R := swapFirst r) (R' := swapFirst r)
    (mul_one _).symm (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
    (mul_one _).symm _ _
  obtain ⟨_, _, e₂⟩ := (σ.unitOperation (r + 2)).eq_chain_one (σ.fuseOperation (r + 1))
    (swapFirst r) (swapFirst r)
    (eL := I₀.join (r + 1) ((DiscConfiguration.drop (r + 1)).precomp
      ((DiscConfiguration.pair r).precomp e)))
    (eB := (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))
    (XL := Fin.cons α (Fin.cons a T)) (XA := Fin.cons a (Fin.cons α T))
    (XR := Fin.cons α (Fin.cons (𝟙_ A ⊗ a) T))
    (he₁.trans (congrArg _ (congrArg _ (DiscConfiguration.relabel_one_precomp _))))
    (DiscTuple.cons_swapFirst _ _ _) rfl (DiscTuple.cons_swapFirst _ _ _)
  refine (congrArg (fun f => f ≪≫ _) (e₁.trans e₂.symm)).trans ?_
  refine (assoc_four _ _ _ _ _).trans ?_
  obtain ⟨_, _, e₃⟩ := σ.fuse_unit_left_move (P := swapFirst r) (R := swapFirst r)
    (eB := (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))
    (T := Fin.cons α T) (a := a) (eR := I₀.join (r + 1) e) (XL := Fin.cons α (Fin.cons a T))
    (he₁.trans (congrArg _ (congrArg _ (DiscConfiguration.relabel_one_precomp _))))
    (DiscTuple.cons_swapFirst _ _ _) rfl
    (DiscTuple.cons_swapFirst _ _ _) (DiscTuple.cons_swapFirst _ _ _)
    (((DiscTuple.prepend A (r + 1)).obj α).mapIso (DiscTuple.consIso (λ_ a) T))
    (swapFirst_consIso _ _)
    (((DiscMotion.grow r 1 norm_one).path e (DiscMotion.grow_one_zero e)
      (DiscMotion.grow_one 1 norm_one e)).map (I₀.join (r + 1)).continuous)
    (fun t => join_grow I₀ e t 1 norm_one)
  exact e₃.trans ((congrArg (fun f => _ ≪≫ f) ((σ.move_congr
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) _ _).trans (σ.move_one _ _))).trans
      (Iso.trans_refl _))

theorem shift_fuse_unit_right (e : DiscEmbeddings o' (r + 1)) (a : A) (T : Fin r → A) :
    DiscValue.unitAt (shiftUnit I₀ σ α) _ (Fin.cons a T) ≪≫
        (shiftValue I₀ σ α).cast rfl
          (X' := Fin.cons a (Fin.cons (𝟙_ A) T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (shiftRelabel I₀ σ α (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt (shiftFuse I₀ σ α) e (Fin.cons a (Fin.cons (𝟙_ A) T)) ≪≫
        (shiftValue I₀ σ α).mapIso e (DiscTuple.consIso (ρ_ a) T) =
      (shiftValue I₀ σ α).transportMotion (DiscMotion.grow r (-1) (by simp)) e
        (DiscMotion.grow_neg_one_zero e) (DiscMotion.grow_one (-1) (by simp) e) _ := by
  refine (congrArg (fun f => _ ≪≫ f) ((Iso.trans_assoc _ _ _).symm.trans (congrArg (fun f => f ≪≫ _)
    (shiftValue_move I₀ σ α (swapFirst r) _ _)))).trans ?_
  rw [DiscValue.transportMotion, shiftValue_transport]
  refine (congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ f) (shiftValue_mapIso I₀ σ α _ _)).trans ?_
  show (σ.value.cast _ _ ≪≫ DiscValue.unitAt σ.unit _ _ ≪≫ σ.move _ _ _) ≪≫ σ.move _ _ _ ≪≫
      (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫ _ = _
  rw [σ.cast_eq_move]
  refine (assoc_ops_move _ _ _ _ _ _ _ _).trans ?_
  refine (congrArg (fun f => (_ ≪≫ _ ≪≫ f ≪≫ _ ≪≫ _) ≪≫ _)
    ((congrArg (fun g => g ≪≫ _) (σ.move_trans _ _ _ _ _ _)).trans
      (σ.move_trans _ _ _ _ _ _))).trans ?_
  refine (congrArg (fun f => f ≪≫ _)
    ((σ.unitOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) _ _ _ _ _ _ _ _ _)).trans ?_
  have slides₂ : (σ.fuseOperation (r + 1)).Slides 1 1 := by
    simpa only [fixFirst_one] using σ.fuseOperation_slides (1 : Equiv.Perm (Fin (r + 1)))
  obtain ⟨he₁, _, e₁⟩ := (σ.unitOperation (r + 2)).chain_slide (σ.fuseOperation (r + 1))
    (σ.unitOperation_slides (swapFirst r)) slides₂ (P := 1) (P' := swapFirst r)
    (Q := rotateThree r * (fixFirst (swapFirst r) * swapFirst (r + 1)))
    (Q' := swapFirst (r + 1)) (R := swapFirst r) (R' := swapFirst r)
    (mul_one _).symm (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
    (mul_one _).symm _ _
  have e₂ := (σ.unitOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1))
    (swapFirst r) (swapFirst (r + 1)) (swapFirst r)
    (eB := (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))
    (eR := I₀.join (r + 1) e) (XL := Fin.cons α (Fin.cons a T))
    (XA := Fin.cons a (Fin.cons α T)) (XB := Fin.cons a (Fin.cons (𝟙_ A) (Fin.cons α T)))
    (XR := Fin.cons α (Fin.cons (a ⊗ 𝟙_ A) T))
    he₁ (DiscTuple.cons_swapFirst _ _ _) rfl (DiscTuple.cons_swapFirst _ _ _) rfl
    (DiscTuple.cons_swapFirst _ _ _)
  refine (congrArg (fun f => f ≪≫ _) (e₁.trans e₂.symm)).trans ?_
  refine (assoc_last _ _ _ _ _ _).symm.trans ?_
  obtain ⟨_, _, e₃⟩ := σ.fuse_unit_right_move (P := swapFirst r) (R := swapFirst r)
    (eB := (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))
    (T := Fin.cons α T) (a := a) (eR := I₀.join (r + 1) e) (XL := Fin.cons α (Fin.cons a T))
    he₁ (DiscTuple.cons_swapFirst _ _ _) rfl
    (DiscTuple.cons_swapFirst _ _ _) (DiscTuple.cons_swapFirst _ _ _)
    (((DiscTuple.prepend A (r + 1)).obj α).mapIso (DiscTuple.consIso (ρ_ a) T))
    (swapFirst_consIso _ _)
    (((DiscMotion.grow r (-1) (by simp)).path e (DiscMotion.grow_neg_one_zero e)
      (DiscMotion.grow_one (-1) (by simp) e)).map (I₀.join (r + 1)).continuous)
    (fun t => join_grow I₀ e t (-1) (by simp))
  exact e₃.trans ((congrArg (fun f => _ ≪≫ f) ((σ.move_congr
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) _ _).trans (σ.move_one _ _))).trans
      (Iso.trans_refl _))

theorem shift_fuse_braiding (e : DiscEmbeddings o' (r + 1)) (a b : A) (T : Fin r → A) :
    DiscValue.fuseAt (shiftFuse I₀ σ α) e (Fin.cons a (Fin.cons b T)) ≪≫
        (shiftValue I₀ σ α).mapIso e (DiscTuple.consIso (β_ a b) T) =
      (shiftValue I₀ σ α).transportMotion (DiscMotion.halfTurn r) e (DiscMotion.halfTurn_zero e)
          (DiscMotion.halfTurn_one e) _ ≪≫
        (shiftValue I₀ σ α).cast rfl (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (shiftRelabel I₀ σ α (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt (shiftFuse I₀ σ α) e (Fin.cons b (Fin.cons a T)) := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ f) (Eq.symm ((Iso.trans_assoc _ _ _).symm.trans
    (congrArg (fun f => f ≪≫ _) (shiftValue_move I₀ σ α (swapFirst r) _ _)))))
  rw [DiscValue.transportMotion, shiftValue_transport]
  refine (congrArg (fun f => _ ≪≫ f) (shiftValue_mapIso I₀ σ α _ _)).trans ?_
  show (σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _) ≪≫ _ =
    _ ≪≫ σ.move _ _ _ ≪≫ σ.move _ _ _ ≪≫ DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move _ _ _
  refine ((Iso.trans_assoc _ _ _).trans (congrArg (fun f => _ ≪≫ f)
      (Iso.trans_assoc _ _ _))).trans ?_
  rw [σ.move_trans_assoc]
  obtain ⟨_, _, e₁⟩ := σ.fuse_braiding_move (P := rotateThree r) (R := swapFirst r)
    (eB := (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))
    (T := Fin.cons α T) (a := a) (b := b) (eR := I₀.join (r + 1) e)
    (XL := Fin.cons α (Fin.cons a (Fin.cons b T)))
    (I₀.join_pair e) (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))) rfl
    (DiscTuple.cons_swapFirst _ _ _) (DiscTuple.cons_swapFirst _ _ _)
    (((DiscTuple.prepend A (r + 1)).obj α).mapIso (DiscTuple.consIso (β_ a b) T))
    (swapFirst_consIso _ _)
    (((DiscMotion.halfTurn r).path e (DiscMotion.halfTurn_zero e)
      (DiscMotion.halfTurn_one e)).map (I₀.join (r + 2)).continuous)
    (fun t => join_halfTurn I₀ e t)
  refine e₁.trans (congrArg (fun f => _ ≪≫ f) (Eq.trans ?_
    ((σ.fuseOperation (r + 1)).eq_one _ _ _ _ _ _).symm))
  obtain ⟨_, _, e₂⟩ := (σ.fuseOperation (r + 1)).one_slide
    (σ.fuseOperation_slides (1 : Equiv.Perm (Fin (r + 1))))
    (P := swapFirst (r + 1) * rotateThree r) (P' := rotateThree r * fixFirst (swapFirst r))
    (R := swapFirst r) (R' := swapFirst r)
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
    (Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) _ _
  exact e₂

theorem shift_turn_twist (e : DiscEmbeddings o' (r + 1)) (a : A) (T : Fin r → A) :
    (shiftValue I₀ σ α).transportMotion (DiscMotion.fullTurn r) e (DiscMotion.fullTurn_zero e)
        (DiscMotion.fullTurn_one e) (Fin.cons a T) =
      (shiftValue I₀ σ α).mapIso e (DiscTuple.consIso (BalancedBraided.twist a) T) := by
  rw [DiscValue.transportMotion, shiftValue_transport, shiftValue_mapIso]
  set e₁ := (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e)
  have he : I₀.join (r + 1) e = (DiscConfiguration.relabel (swapFirst r)).precomp e₁ := by
    rw [← DiscConfiguration.relabel_mul_precomp,
      show swapFirst r * swapFirst r = 1 from Equiv.ext
          (Fin.cases rfl (Fin.cases rfl fun _ => rfl)),
      DiscConfiguration.relabel_one_precomp]
  have hX : (Fin.cons α (Fin.cons a T) : Fin (r + 2) → A) =
      Fin.cons a (Fin.cons α T) ∘ swapFirst r := DiscTuple.cons_swapFirst _ _ _
  have law := σ.turn_twist e₁ a (Fin.cons α T)
  have h₁ := σ.transport_move (swapFirst r)
    ((DiscMotion.fullTurn (r + 1)).path e₁ (DiscMotion.fullTurn_zero e₁)
      (DiscMotion.fullTurn_one e₁))
    (((DiscMotion.fullTurn r).path e (DiscMotion.fullTurn_zero e)
      (DiscMotion.fullTurn_one e)).map (I₀.join (r + 1)).continuous)
    (fun t => join_fullTurn I₀ e t) he he hX
  have h₂ := σ.move_mapIso (swapFirst r) he hX hX
    (DiscTuple.consIso (BalancedBraided.twist a) (Fin.cons α T))
    (((DiscTuple.prepend A (r + 1)).obj α).mapIso
      (DiscTuple.consIso (BalancedBraided.twist a) T))
    (fun i => by
      revert i
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  rw [show σ.value.transport _ (Fin.cons a (Fin.cons α T)) = _ from law, h₂] at h₁
  exact Iso.ext ((cancel_mono (σ.move (swapFirst r) he hX).hom).1 (congrArg Iso.hom h₁))

end Canon.DiscJoining

end
