import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Moves

/-!
# Chains of operations between moves

Splitting and forgetting are operations on families of labelled discs. A composite of operations
with moves before, between and after them depends only on its ends and on the permutations, and a
pair of permutations commuting with an operation slides over it. In this form the laws of a cocone
can be used at moved families.

## Main definitions

* `Canon.DiscCocone.Operation`: an operation, with `fuseOperation` and `unitOperation`.
* `Canon.DiscCocone.Operation.chain`: two operations between moves.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} (σ : DiscCocone k A E o)
  {r : ℕ}

theorem perm_comp_inv {α : Type*} {n : ℕ} (X : Fin n → α) (P : Equiv.Perm (Fin n)) :
    X = (X ∘ ⇑P⁻¹) ∘ ⇑P :=
  funext fun i => by simp

theorem perm_comp_cancel {α : Type*} {n : ℕ} {X Y : Fin n → α} {P : Equiv.Perm (Fin n)}
    (h : X = Y ∘ P) : Y = X ∘ ⇑P⁻¹ := by
  subst h
  funext i
  simp

/-- An operation on families of labelled discs: the labels of the smaller discs of a configuration
give labels of the larger ones, with an isomorphism of the values. -/
structure Operation (σ : DiscCocone k A E o) (n m : ℕ) where
  /-- The configuration of the smaller discs. -/
  config : DiscConfiguration n m
  /-- The labels of the larger discs. -/
  label : (Fin n → A) → Fin m → A
  /-- The isomorphism of the values. -/
  app : ∀ (e : DiscEmbeddings o m) (X : Fin n → A),
    σ.value.obj (config.precomp e) X ≅ σ.value.obj e (label X)

/-- Splitting the first disc. -/
def fuseOperation (r : ℕ) : σ.Operation (r + 2) (r + 1) :=
  ⟨DiscConfiguration.pair r, (DiscTuple.merge A r).obj, DiscValue.fuseAt σ.fuse⟩

/-- Forgetting the first disc. -/
def unitOperation (r : ℕ) : σ.Operation r (r + 1) :=
  ⟨DiscConfiguration.drop r, fun X => Fin.cons (𝟙_ A) X, DiscValue.unitAt σ.unit⟩

namespace Operation

variable {σ} {n m p : ℕ} (o₁ : σ.Operation n m) (o₂ : σ.Operation m p)

/-- A renumbering of the smaller discs and one of the larger which commute with the operation. -/
structure Slides (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin m)) : Prop where
  precomp : ∀ e : DiscEmbeddings o m, o₁.config.precomp ((DiscConfiguration.relabel β).precomp e) =
    (DiscConfiguration.relabel α).precomp (o₁.config.precomp e)
  label : ∀ X, o₁.label (X ∘ α) = o₁.label X ∘ β
  move : ∀ {e e' : DiscEmbeddings o m} {X X' : Fin n → A}
    (he : e' = (DiscConfiguration.relabel β).precomp e) (hX : X' = X ∘ α)
    (he₂ : o₁.config.precomp e' = (DiscConfiguration.relabel α).precomp (o₁.config.precomp e))
    (hX₂ : o₁.label X' = o₁.label X ∘ β),
    σ.move α he₂ hX ≪≫ o₁.app e X = o₁.app e' X' ≪≫ σ.move β he hX₂

/-- An operation with moves before and after it. -/
def one (P : Equiv.Perm (Fin n)) (R : Equiv.Perm (Fin m)) {eL : DiscEmbeddings o n}
    {eR : DiscEmbeddings o m} {XL : Fin n → A} {XR : Fin m → A}
    (he : eL = (DiscConfiguration.relabel P).precomp
      (o₁.config.precomp ((DiscConfiguration.relabel R).precomp eR)))
    (hX : o₁.label (XL ∘ ⇑P⁻¹) = XR ∘ R) : σ.value.obj eL XL ≅ σ.value.obj eR XR :=
  σ.move P he (perm_comp_inv XL P) ≪≫ o₁.app _ _ ≪≫ σ.move R rfl hX

/-- Every such composite is given by its permutations. -/
theorem eq_one (P : Equiv.Perm (Fin n)) (R : Equiv.Perm (Fin m)) {eL : DiscEmbeddings o n}
    {eA eR : DiscEmbeddings o m} {XL XA : Fin n → A} {XR : Fin m → A}
    (hP : eL = (DiscConfiguration.relabel P).precomp (o₁.config.precomp eA)) (hP' : XL = XA ∘ P)
    (hR : eA = (DiscConfiguration.relabel R).precomp eR) (hR' : o₁.label XA = XR ∘ R) :
    σ.move P hP hP' ≪≫ o₁.app eA XA ≪≫ σ.move R hR hR' =
      o₁.one P R (hP.trans (by rw [hR])) (by rw [← perm_comp_cancel hP', hR']) := by
  subst hR
  obtain rfl := perm_comp_cancel hP'
  rfl

/-- Commuting renumberings slide over one operation. -/
theorem one_slide {α : Equiv.Perm (Fin n)} {β : Equiv.Perm (Fin m)} (h : o₁.Slides α β)
    {P P' : Equiv.Perm (Fin n)} {R R' : Equiv.Perm (Fin m)} (hP : P' = α * P) (hR : R = R' * β)
    {eL : DiscEmbeddings o n} {eR : DiscEmbeddings o m} {XL : Fin n → A} {XR : Fin m → A}
    (he : eL = (DiscConfiguration.relabel P).precomp
      (o₁.config.precomp ((DiscConfiguration.relabel R).precomp eR)))
    (hX : o₁.label (XL ∘ ⇑P⁻¹) = XR ∘ R) :
    ∃ he' hX', o₁.one P R he hX = o₁.one (eL := eL) (eR := eR) (XL := XL) (XR := XR) P' R'
        he' hX' := by
  subst hP hR
  set eA := (DiscConfiguration.relabel R').precomp eR
  have hA : (DiscConfiguration.relabel (R' * β)).precomp eR =
      (DiscConfiguration.relabel β).precomp eA :=
    DiscConfiguration.relabel_mul_precomp _ _ _
  have hpA := (congrArg o₁.config.precomp hA).trans (h.precomp eA)
  have hXA : XL ∘ ⇑P⁻¹ = (XL ∘ ⇑(α * P)⁻¹) ∘ ⇑α := by
    funext i
    simp [mul_inv_rev]
  have hmA := (congrArg o₁.label hXA).trans (h.label _)
  refine ⟨by rw [DiscConfiguration.relabel_mul_precomp, ← hpA, ← he],
    (perm_comp_cancel (hX.symm.trans hmA)).trans (by funext i; simp), ?_⟩
  simp only [one]
  symm
  rw [← σ.move_trans P α he (perm_comp_inv XL P) hpA hXA, Iso.trans_assoc]
  refine congrArg (σ.move P he (perm_comp_inv XL P) ≪≫ ·) ?_
  rw [← Iso.trans_assoc, h.move hA hXA hpA hmA, Iso.trans_assoc, σ.move_trans]

/-- Two operations, with moves before, between and after them. -/
def chain (P : Equiv.Perm (Fin n)) (Q : Equiv.Perm (Fin m)) (R : Equiv.Perm (Fin p))
    {eL : DiscEmbeddings o n} {eR : DiscEmbeddings o p} {XL : Fin n → A} {XR : Fin p → A}
    (he : eL = (DiscConfiguration.relabel P).precomp (o₁.config.precomp
      ((DiscConfiguration.relabel Q).precomp (o₂.config.precomp
        ((DiscConfiguration.relabel R).precomp eR)))))
    (hX : o₂.label (o₁.label (XL ∘ ⇑P⁻¹) ∘ ⇑Q⁻¹) = XR ∘ R) :
    σ.value.obj eL XL ≅ σ.value.obj eR XR :=
  σ.move P he (perm_comp_inv XL P) ≪≫ o₁.app _ _ ≪≫ σ.move Q rfl (perm_comp_inv _ Q) ≪≫
    o₂.app _ _ ≪≫ σ.move R rfl hX

/-- Every such composite is the chain of its permutations. -/
theorem eq_chain (P : Equiv.Perm (Fin n)) (Q : Equiv.Perm (Fin m)) (R : Equiv.Perm (Fin p))
    {eL : DiscEmbeddings o n} {eA : DiscEmbeddings o m} {eB eR : DiscEmbeddings o p}
    {XL XA : Fin n → A} {XB : Fin m → A} {XR : Fin p → A}
    (hP : eL = (DiscConfiguration.relabel P).precomp (o₁.config.precomp eA)) (hP' : XL = XA ∘ P)
    (hQ : eA = (DiscConfiguration.relabel Q).precomp (o₂.config.precomp eB))
    (hQ' : o₁.label XA = XB ∘ Q)
    (hR : eB = (DiscConfiguration.relabel R).precomp eR) (hR' : o₂.label XB = XR ∘ R) :
    σ.move P hP hP' ≪≫ o₁.app eA XA ≪≫ σ.move Q hQ hQ' ≪≫ o₂.app eB XB ≪≫ σ.move R hR hR' =
      o₁.chain o₂ P Q R (hP.trans (by rw [hQ, hR]))
        (by rw [← perm_comp_cancel hP', ← perm_comp_cancel hQ', hR']) := by
  subst hR hQ
  obtain rfl := perm_comp_cancel hP'
  obtain rfl := perm_comp_cancel hQ'
  rfl

/-- A composite with no move in the middle is the chain with the identity there. -/
theorem eq_chain_one (P : Equiv.Perm (Fin n)) (R : Equiv.Perm (Fin p)) {eL : DiscEmbeddings o n}
    {eB eR : DiscEmbeddings o p} {XL XA : Fin n → A} {XR : Fin p → A}
    (hP : eL = (DiscConfiguration.relabel P).precomp (o₁.config.precomp (o₂.config.precomp eB)))
    (hP' : XL = XA ∘ P) (hR : eB = (DiscConfiguration.relabel R).precomp eR)
    (hR' : o₂.label (o₁.label XA) = XR ∘ R) :
    ∃ he hX, σ.move P hP hP' ≪≫ o₁.app _ XA ≪≫ o₂.app eB _ ≪≫ σ.move R hR hR' =
      o₁.chain o₂ (eL := eL) (eR := eR) (XL := XL) (XR := XR) P 1 R he hX := by
  refine ⟨_, _, Eq.trans ?_ (o₁.eq_chain o₂ P 1 R hP hP'
    (DiscConfiguration.relabel_one_precomp _).symm rfl hR hR')⟩
  exact congrArg (fun f => _ ≪≫ _ ≪≫ f)
    ((congrArg (· ≪≫ _) (σ.move_one _ _)).trans (Iso.refl_trans _)).symm

/-- Commuting renumberings slide along a chain. -/
theorem chain_slide {α₁ : Equiv.Perm (Fin n)} {β₁ α₂ : Equiv.Perm (Fin m)} {β₂ : Equiv.Perm (Fin p)}
    (h₁ : o₁.Slides α₁ β₁) (h₂ : o₂.Slides α₂ β₂) {P P' : Equiv.Perm (Fin n)}
    {Q Q' : Equiv.Perm (Fin m)} {R R' : Equiv.Perm (Fin p)} (hP : P' = α₁ * P)
    (hQ : α₂ * Q = Q' * β₁) (hR : R = R' * β₂) {eL : DiscEmbeddings o n}
    {eR : DiscEmbeddings o p} {XL : Fin n → A} {XR : Fin p → A}
    (he : eL = (DiscConfiguration.relabel P).precomp (o₁.config.precomp
      ((DiscConfiguration.relabel Q).precomp (o₂.config.precomp
        ((DiscConfiguration.relabel R).precomp eR)))))
    (hX : o₂.label (o₁.label (XL ∘ ⇑P⁻¹) ∘ ⇑Q⁻¹) = XR ∘ R) :
    ∃ he' hX', o₁.chain o₂ P Q R he hX =
      o₁.chain o₂ (eL := eL) (eR := eR) (XL := XL) (XR := XR) P' Q' R' he' hX' := by
  subst hP hR
  set eB := (DiscConfiguration.relabel R').precomp eR
  have hRB : (DiscConfiguration.relabel (R' * β₂)).precomp eR =
      (DiscConfiguration.relabel β₂).precomp eB :=
    DiscConfiguration.relabel_mul_precomp _ _ _
  set eA := (DiscConfiguration.relabel Q').precomp (o₂.config.precomp eB)
  have hpB := (congrArg o₂.config.precomp hRB).trans (h₂.precomp eB)
  have hQA : (DiscConfiguration.relabel Q).precomp (o₂.config.precomp
      ((DiscConfiguration.relabel (R' * β₂)).precomp eR)) =
        (DiscConfiguration.relabel β₁).precomp eA := by
    rw [hpB, ← DiscConfiguration.relabel_mul_precomp, hQ, DiscConfiguration.relabel_mul_precomp]
  have hpA := (congrArg o₁.config.precomp hQA).trans (h₁.precomp eA)
  have hXA : XL ∘ ⇑P⁻¹ = (XL ∘ ⇑(α₁ * P)⁻¹) ∘ ⇑α₁ := by
    funext i
    simp [mul_inv_rev]
  have hmA := (congrArg o₁.label hXA).trans (h₁.label _)
  have hXB : o₁.label (XL ∘ ⇑P⁻¹) ∘ ⇑Q⁻¹ =
      (o₁.label (XL ∘ ⇑(α₁ * P)⁻¹) ∘ ⇑Q'⁻¹) ∘ ⇑α₂ := by
    funext i
    rw [hmA]
    refine congrArg (o₁.label _) ?_
    have h := Equiv.congr_fun hQ (Q.symm i)
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h
    simp [h]
  have hmB := (congrArg o₂.label hXB).trans (h₂.label _)
  refine ⟨by rw [DiscConfiguration.relabel_mul_precomp, ← hpA, ← he],
    (perm_comp_cancel (hX.symm.trans hmB)).trans (by funext i; simp), ?_⟩
  simp only [chain]
  symm
  rw [← σ.move_trans P α₁ he (perm_comp_inv XL P) hpA hXA, Iso.trans_assoc]
  refine congrArg (σ.move P he (perm_comp_inv XL P) ≪≫ ·) ?_
  rw [← Iso.trans_assoc, h₁.move hQA hXA hpA hmA, Iso.trans_assoc, ← Iso.trans_assoc
    (σ.move β₁ _ _), σ.move_trans, σ.move_congr hQ.symm,
    ← σ.move_trans Q α₂ rfl (perm_comp_inv _ Q) hpB hXB, Iso.trans_assoc,
    ← Iso.trans_assoc (σ.move α₂ _ _), h₂.move hRB hXB hpB hmB, Iso.trans_assoc, σ.move_trans]

end Operation

/-- A renumbering which fixes the two first discs slides over their fusion. -/
theorem fuseOperation_slides (τ : Equiv.Perm (Fin r)) :
    (σ.fuseOperation r).Slides (fixFirst (fixFirst τ)) (fixFirst τ) :=
  ⟨fun e => (DiscConfiguration.pair_relabel τ e).symm, fun X => DiscTuple.merge_fixFirst τ X,
    σ.move_fuse τ⟩

/-- A renumbering which fixes the first disc slides over forgetting it. -/
theorem unitOperation_slides (τ : Equiv.Perm (Fin r)) :
    (σ.unitOperation r).Slides τ (fixFirst τ) :=
  ⟨fun e => (DiscConfiguration.drop_relabel τ e).symm, fun X => DiscTuple.addUnit_fixFirst τ X,
    σ.move_unit τ⟩

omit [Preadditive E] in
theorem assoc_five {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ : E} (p : Z₀ ≅ Z₁) (f : Z₁ ≅ Z₂) (c : Z₂ ≅ Z₃)
    (g : Z₃ ≅ Z₄) (h : Z₄ ≅ Z₅) (q : Z₅ ≅ Z₆) :
    p ≪≫ (f ≪≫ c ≪≫ g ≪≫ h) ≪≫ q = p ≪≫ f ≪≫ (c ≪≫ g) ≪≫ h ≪≫ q := by
  simp only [Iso.trans_assoc]

omit [Preadditive E] in
theorem assoc_eight {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z₈ Z₉ Z : E} (p : Z₀ ≅ Z₁) (c₁ : Z₁ ≅ Z₂)
    (g₁ : Z₂ ≅ Z₃) (f : Z₃ ≅ Z₄) (c₂ : Z₄ ≅ Z₅) (g₂ : Z₅ ≅ Z₆) (h : Z₆ ≅ Z₇) (c₃ : Z₇ ≅ Z₈)
    (g₃ : Z₈ ≅ Z₉) (q : Z₉ ≅ Z) :
    p ≪≫ (c₁ ≪≫ g₁ ≪≫ f ≪≫ c₂ ≪≫ g₂ ≪≫ h ≪≫ c₃ ≪≫ g₃) ≪≫ q =
      (p ≪≫ (c₁ ≪≫ g₁)) ≪≫ f ≪≫ (c₂ ≪≫ g₂) ≪≫ h ≪≫ ((c₃ ≪≫ g₃) ≪≫ q) := by
  simp only [Iso.trans_assoc]

/-- Two operations in two discs commute, at moved families. -/
theorem fuse_fuse_chain {r : ℕ} {P : Equiv.Perm (Fin (r + 4))} {R : Equiv.Perm (Fin (r + 2))}
    {eL : DiscEmbeddings o (r + 4)} {eR : DiscEmbeddings o (r + 2)}
    {XL : Fin (r + 4) → A} {XR : Fin (r + 2) → A}
    (he : eL = (DiscConfiguration.relabel P).precomp ((DiscConfiguration.pair (r + 2)).precomp
      ((DiscConfiguration.relabel (swapOuter r)).precomp ((DiscConfiguration.pair (r + 1)).precomp
        ((DiscConfiguration.relabel R).precomp eR)))))
    (hX : (DiscTuple.merge A (r + 1)).obj ((DiscTuple.merge A (r + 2)).obj (XL ∘ ⇑P⁻¹) ∘
      ⇑(swapOuter r)⁻¹) = XR ∘ R) :
    ∃ he' hX', (σ.fuseOperation (r + 2)).chain (σ.fuseOperation (r + 1)) P (swapOuter r) R he hX =
      (σ.fuseOperation (r + 2)).chain (σ.fuseOperation (r + 1)) (eL := eL) (eR := eR) (XL := XL)
      (XR := XR) (reverseFour r * P) (swapOuter r) (R * swapFirst r) he' hX' := by
  set X := XL ∘ ⇑P⁻¹ with hXd
  set eB := (DiscConfiguration.relabel R).precomp eR
  obtain ⟨a, b, c, d, T, hT⟩ : ∃ a b c d T,
      X = Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T))) :=
    ⟨X 0, X 1, X (Fin.succ (Fin.succ 0)), X (Fin.succ (Fin.succ (Fin.succ 0))),
      fun i => X i.succ.succ.succ.succ,
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))⟩
  have hL : XL = Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T))) ∘ P := by
    rw [← hT, hXd]
    exact perm_comp_inv XL P
  have hR : (DiscTuple.merge A (r + 1)).obj (Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T))) =
      XR ∘ R := by
    rw [← hX, hT]
    exact congrArg (DiscTuple.merge A (r + 1)).obj
      (perm_comp_cancel (DiscTuple.cons_swapOuter _ _ _ _))
  have law := congrArg (fun f => σ.move P he hL ≪≫ f ≪≫ σ.move R rfl hR)
    (σ.fuse_fuse eB a b c d T)
  refine ⟨?_, ?_, ?_⟩
  · show eL = (DiscConfiguration.relabel (reverseFour r * P)).precomp
      ((DiscConfiguration.pair (r + 2)).precomp ((DiscConfiguration.relabel (swapOuter r)).precomp
        ((DiscConfiguration.pair (r + 1)).precomp
          ((DiscConfiguration.relabel (R * swapFirst r)).precomp eR))))
    rw [DiscConfiguration.relabel_mul_precomp (reverseFour r) P,
      DiscConfiguration.relabel_mul_precomp R (swapFirst r), ← DiscConfiguration.pair_pair, ← he]
  · show (DiscTuple.merge A (r + 1)).obj ((DiscTuple.merge A (r + 2)).obj (X ∘ ⇑(reverseFour r)⁻¹) ∘
      ⇑(swapOuter r)⁻¹) = (XR ∘ ⇑R) ∘ ⇑(swapFirst r)
    rw [← hR, hT]
    exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  refine ((σ.fuseOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) P (swapOuter r) R he hL rfl
    (DiscTuple.cons_swapOuter _ _ _ _) rfl hR).symm.trans ?_
  refine ((assoc_five _ _ _ _ _ _).symm.trans law).trans ?_
  refine (assoc_eight _ _ _ _ _ _ _ _ _ _).trans ?_
  exact congrArg₂ (fun f g => f ≪≫ _ ≪≫ _ ≪≫ _ ≪≫ g) (σ.move_trans P (reverseFour r) he hL
    (DiscConfiguration.pair_pair eB) (DiscTuple.cons_reverseFour _ _ _ _ _))
    (σ.move_trans (swapFirst r) R rfl (DiscTuple.cons_swapFirst _ _ _) rfl hR)
      |>.trans ((σ.fuseOperation (r + 2)).eq_chain (σ.fuseOperation (r + 1)) _ _ _ _ _ _ _ _ _)

end Canon.DiscCocone

end
