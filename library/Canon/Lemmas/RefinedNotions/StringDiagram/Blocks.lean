import Canon.Lemmas.RefinedNotions.StringDiagram.Tensor

/-!
# Blocks of letters in a string diagram

The letters of a word may be read in blocks. A string `β^σ` at the tensor products of the blocks is
the string `β^ρ` at the letters, where `ρ` moves whole blocks, and the tensor product of the strings
`β^{τᵢ}` at the blocks is, up to the canonical isomorphism, one string `β^{⊔τᵢ}` at the letters.

* `RefinedNotions.StringDiagram.blockString`: a string `β^ρ` at the letters, read between the blocks.
* `RefinedNotions.StringDiagram.regroup`: the diagram that reads `β^σ` at the blocks as `β^ρ` at the
  letters; it stands for an identity.
* `RefinedNotions.StringDiagram.blockCoupon`: the canonical isomorphism `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}` as a
  diagram.
* `RefinedNotions.StringDiagram.eval_pass_eq`: (USS.5). The coupon at which `⊗ⁿ β^{τᵢ}` passes `β^σ`
  has the value of the diagram that joins both strings to one `β^ρ` at the letters and opens it
  again.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.StringDiagram

/-! ### Words of words -/

variable {M : Type u}

/-- The letter `t` of the block `j`. -/
theorem concatWord_apply {n : ℕ} {m : Fin n → ℕ} (xs : ∀ i, Fin (m i) → M) (j : Fin n)
    (t : Fin (m j)) : concatWord xs (finSigmaFinEquiv ⟨j, t⟩) = xs j t :=
  congrArg (fun p : Σ i, Fin (m i) => xs p.1 p.2) (finSigmaFinEquiv.symm_apply_apply _)

/-- The slot `t` of the `j`-th block goes to the letter `τ t` of the block `σ j`. -/
theorem blockSlotMap_apply {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (j : Fin n) (t : Fin (m (σ j))) :
    Equiv.Perm.blockSlotMap m σ τ (finCongr (Equiv.sum_comp σ m) (finSigmaFinEquiv ⟨j, t⟩)) =
      finSigmaFinEquiv ⟨σ j, τ (σ j) t⟩ := by
  simp only [Equiv.Perm.blockSlotMap, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrLeft_apply]

/-- The letters of the words `xs i ∘ τ i`, taken in the order of `σ`. -/
theorem concatWord_comp_blockSlotMap {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M) :
    (fun i => concatWord xs (Equiv.Perm.blockSlotMap m σ τ (finCongr (Equiv.sum_comp σ m) i))) =
      concatWord fun j => xs (σ j) ∘ τ (σ j) := by
  funext i
  obtain ⟨⟨j, t⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  rw [blockSlotMap_apply, concatWord_apply, concatWord_apply]
  rfl

/-- The permutation of the letters that permutes the letters of the `j`-th block by `τ (σ j)`. -/
abbrev lettersPerm {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) : Equiv.Perm (Fin (∑ i, m i)) :=
  (finCongr (Equiv.sum_comp σ m)).permCongr
    (Equiv.Perm.blockSlotMap (fun i => m (σ i)) 1 fun i => τ (σ i))

/-- First the letters within the blocks, then the blocks. -/
theorem blockSlotMap_eq_mul {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) : Equiv.Perm.blockSlotMap m σ τ =
      Equiv.Perm.blockSlotMap m 1 τ * Equiv.Perm.blockSlotMap m σ fun _ => 1 := by
  refine Equiv.ext fun i => ?_
  obtain ⟨i, rfl⟩ := (finCongr (Equiv.sum_comp σ m)).surjective i
  obtain ⟨⟨j, t⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  rw [Equiv.Perm.mul_apply, blockSlotMap_apply, blockSlotMap_apply]
  exact (blockSlotMap_apply m 1 τ (σ j) t).symm

/-- First the blocks, then the letters within them. -/
theorem blockSlotMap_eq_mul_lettersPerm {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) : Equiv.Perm.blockSlotMap m σ τ =
      (Equiv.Perm.blockSlotMap m σ fun _ => 1) * lettersPerm σ τ := by
  refine Equiv.ext fun i => ?_
  obtain ⟨i, rfl⟩ := (finCongr (Equiv.sum_comp σ m)).surjective i
  obtain ⟨⟨j, t⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  rw [Equiv.Perm.mul_apply, blockSlotMap_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  refine (blockSlotMap_apply m σ (fun _ => 1) j (τ (σ j) t)).symm.trans ?_
  exact congrArg (fun i => Equiv.Perm.blockSlotMap m σ (fun _ => 1) (finCongr _ i))
    (blockSlotMap_apply (fun i => m (σ i)) 1 (fun i => τ (σ i)) j t).symm

/-! ### Their tensor products -/

variable [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- The number of letters may be written in two ways. -/
theorem tensorPow_finCongr {m n : ℕ} (h : m = n) (x : Fin n → M) :
    tensorPow S U (fun i => x (finCongr h i)) = tensorPow S U x := by
  subst h; rfl

/-- Composites of 1-cells that agree. -/
theorem comp_heq {a b c a' b' c' : M} (ha : a = a') (hb : b = b') (hc : c = c') {f : a ⟶ b}
    {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst ha hb hc; cases hf; cases hg; rfl

variable [Bicategory.Strict M] {π : Pentagonator S} {ν : TwoUnitors U}

/-- The tensor product of `k + n` letters is that of the first `k` with that of the last `n`. -/
theorem tensorPow_add (hG : IsGrayMonoid S π ν) (k : ℕ) : ∀ (n : ℕ) (x : Fin (k + n) → M),
    tensorPow S U x = S.tensorObj (tensorPow S U fun i => x (Fin.castAdd n i))
      (tensorPow S U fun i => x (Fin.natAdd k i))
  | 0, _ => (hG.tensorObj_unit_right _).symm
  | n + 1, x => by
    rw [hG.tensorPow_snoc (n := k + n) (x (Fin.last (k + n))) (fun _ => rfl) rfl,
      tensorPow_add hG k n fun i => x i.castSucc, hG.tensorObj_assoc]
    exact congrArg (S.tensorObj _) (hG.tensorPow_snoc (n := n) (x (Fin.last (k + n)))
      (X := fun i => x (Fin.natAdd k i)) (fun _ => rfl) rfl).symm

/-- The tensor product of the tensor products of some words is that of all their letters. -/
theorem tensorPow_concatWord (hG : IsGrayMonoid S π ν) : ∀ {n : ℕ} {m : Fin n → ℕ}
    (xs : ∀ i, Fin (m i) → M),
    tensorPow S U (fun i => tensorPow S U (xs i)) = tensorPow S U (concatWord xs)
  | 0, _, _ => rfl
  | n + 1, m, xs => by
    have h : m 0 + ∑ i : Fin n, m i.succ = ∑ i, m i := (Fin.sum_univ_succ m).symm
    have h₀ : (fun i => concatWord xs (finCongr h (Fin.castAdd _ i))) = xs 0 := by
      funext t
      refine Eq.trans (congrArg (concatWord xs) (Fin.ext ?_)) (concatWord_apply xs 0 t)
      simp [finSigmaFinEquiv_apply]
    have h₁ : (fun i => concatWord xs (finCongr h (Fin.natAdd _ i))) =
        concatWord fun i => xs i.succ := by
      funext i
      obtain ⟨⟨j, t⟩, rfl⟩ := finSigmaFinEquiv.surjective i
      rw [concatWord_apply]
      refine Eq.trans (congrArg (concatWord xs) (Fin.ext ?_)) (concatWord_apply xs j.succ t)
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
      rw [← add_assoc]
      exact congrArg (· + (t : ℕ)) (Fin.sum_univ_succ (n := (j : ℕ)) fun i =>
        m (Fin.castLE j.succ.isLt.le i)).symm
    rw [← tensorPow_finCongr h (concatWord xs), tensorPow_add hG (m 0), h₀, h₁,
      ← tensorPow_concatWord hG]
    rfl

/-- The tensor product of the letters of permuted blocks. -/
theorem tensorPow_concatWord_comp (hG : IsGrayMonoid S π ν) {n : ℕ} {m : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M) :
    tensorPow S U (concatWord xs ∘ Equiv.Perm.blockSlotMap m σ τ) =
      tensorPow S U fun j => tensorPow S U (xs (σ j) ∘ τ (σ j)) := by
  rw [tensorPow_concatWord hG fun j => xs (σ j) ∘ τ (σ j), ← concatWord_comp_blockSlotMap,
    ← tensorPow_finCongr (Equiv.sum_comp σ m)]
  rfl

/-! ### Strings at the letters, read between the blocks -/

/-- A string `p` between the letters, read between the tensor products of the blocks. -/
abbrev betweenBlocks (hG : IsGrayMonoid S π ν) {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M)
    (p : UnbiasedWire S U ⟨_, concatWord xs⟩ ⟨_, concatWord xs ∘ Equiv.Perm.blockSlotMap m σ τ⟩) :
    UnbiasedWire S U ⟨n, fun i => tensorPow S U (xs i)⟩
      ⟨n, fun j => tensorPow S U (xs (σ j) ∘ τ (σ j))⟩ :=
  .comp (.arc (eqToHom (tensorPow_concatWord hG xs)))
    (.comp p (.arc (eqToHom (tensorPow_concatWord_comp hG σ τ xs))))

/-- The string `β^ρ` at the letters, read between the tensor products of the blocks, where `ρ`
permutes the blocks by `σ` and the letters of the block `i` by `τ i`. -/
abbrev blockString (hG : IsGrayMonoid S π ν) {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M) :
    UnbiasedWire S U ⟨n, fun i => tensorPow S U (xs i)⟩
      ⟨n, fun j => tensorPow S U (xs (σ j) ∘ τ (σ j))⟩ :=
  betweenBlocks hG σ τ xs (.braid (Equiv.Perm.blockSlotMap m σ τ) _ _ rfl)

/-- The string `⊗ⁿ β^{τᵢ}` at the blocks. -/
abbrev tensorString (E : UnbiasedSemistrictSymmetricMonoidal S π ν) {n : ℕ} {m : Fin n → ℕ}
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M) :
    UnbiasedWire S U ⟨n, fun i => tensorPow S U (xs i)⟩
      ⟨n, fun i => tensorPow S U (xs i ∘ τ i)⟩ :=
  .arc (tensorPowHom S U fun i => E.braid (τ i) (xs i))

section Regrouping

variable (E : UnbiasedSemistrictSymmetricMonoidal S π ν) {n : ℕ} {m : Fin n → ℕ}
  (σ : Equiv.Perm (Fin n)) (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M)

/-- The string `β^ρ` read between the blocks stands for `β^ρ`. -/
theorem eval_blockString_heq : (blockString E.isGrayMonoid σ τ xs).eval E ≍
    E.braid (Equiv.Perm.blockSlotMap m σ τ) (concatWord xs) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- (USS.4): `β^σ` at the tensor products of the blocks is `β^ρ` at the letters. -/
theorem braid_blocks_heq :
    E.braid (Equiv.Perm.blockSlotMap m σ fun _ => 1) (concatWord xs) ≍
      E.braid σ fun i => tensorPow S U (xs i) :=
  (E.braid_blockComp m σ _).trans (congr_arg_heq (E.braid σ) (funext fun j =>
    congrArg (tensorPow S U) (funext (concatWord_apply xs j))))

/-- (USS.4) as an equality of 1-cells between the blocks. -/
theorem eval_blockString_one : (blockString E.isGrayMonoid σ (fun _ => 1) xs).eval E =
    E.braid σ fun i => tensorPow S U (xs i) :=
  eq_of_heq ((eval_blockString_heq E σ _ xs).trans (braid_blocks_heq E σ xs))

/-- Regrouping: the string `β^ρ` at the letters, where `ρ` moves whole blocks, is read as `β^σ` at
the blocks. -/
def regroup : UnbiasedDiagram E (blockString E.isGrayMonoid σ (fun _ => 1) xs)
    (.braid σ (fun i => tensorPow S U (xs i)) _ rfl) :=
  .coupon (eqToHom (eval_blockString_one E σ xs))

/-- Regrouping stands for an identity 2-cell. -/
theorem eval_regroup : (regroup E σ xs).eval = eqToHom (eval_blockString_one E σ xs) :=
  rfl

/-- The canonical isomorphism `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}` as a diagram, from an ordinary string to a
marked one. -/
def blockCoupon : UnbiasedDiagram E (tensorString E τ xs) (blockString E.isGrayMonoid 1 τ xs) :=
  .coupon (E.blockIso m τ xs (eval_blockString_heq E 1 τ xs)).hom

/-- The inverse of the canonical isomorphism as a diagram. -/
def blockCouponInv : UnbiasedDiagram E (blockString E.isGrayMonoid 1 τ xs) (tensorString E τ xs) :=
  .coupon (E.blockIso m τ xs (eval_blockString_heq E 1 τ xs)).inv

/-- The diagram stands for the canonical isomorphism. -/
theorem eval_blockCoupon : (blockCoupon E τ xs).eval =
    (E.blockIso m τ xs (eval_blockString_heq E 1 τ xs)).hom :=
  rfl

/-- The canonical isomorphism and its inverse cancel. -/
theorem eval_blockCoupon_comp_inv :
    ((blockCoupon E τ xs).vcomp (blockCouponInv E τ xs)).eval = 𝟙 _ :=
  Iso.hom_inv_id _

/-! ### (USS.5) -/

/-- At the letters: `β^{⊔τᵢ}`, then `β^ρ` for the permutation `ρ` of the blocks. -/
abbrev lettersFirst :
    UnbiasedWire S U ⟨_, concatWord xs⟩ ⟨_, concatWord xs ∘ Equiv.Perm.blockSlotMap m σ τ⟩ :=
  .comp (.braid (Equiv.Perm.blockSlotMap m 1 τ) _ _ rfl)
    (.braid (Equiv.Perm.blockSlotMap m σ fun _ => 1) _ _ (by rw [blockSlotMap_eq_mul]; rfl))

/-- At the letters: `β^ρ` for the permutation `ρ` of the blocks, then `β^{⊔τ_{σ i}}`. -/
abbrev blocksFirst :
    UnbiasedWire S U ⟨_, concatWord xs⟩ ⟨_, concatWord xs ∘ Equiv.Perm.blockSlotMap m σ τ⟩ :=
  .comp (.braid (Equiv.Perm.blockSlotMap m σ fun _ => 1) _ _ rfl)
    (.braid (lettersPerm σ τ) _ _ (by rw [blockSlotMap_eq_mul_lettersPerm]; rfl))

/-- `β^{⊔τᵢ}`, then `β^σ` at the blocks, read at the letters. -/
theorem eval_lettersFirst : (UnbiasedWire.comp (blockString E.isGrayMonoid 1 τ xs)
    (.braid σ (fun i => tensorPow S U (xs i ∘ τ i)) _ rfl)).eval E =
      (betweenBlocks E.isGrayMonoid σ τ xs (lettersFirst σ τ xs)).eval E := by
  refine eq_of_heq (HEq.trans (comp_heq (tensorPow_concatWord E.isGrayMonoid xs)
    (tensorPow_concatWord_comp E.isGrayMonoid 1 τ xs).symm
    (tensorPow_concatWord_comp E.isGrayMonoid σ τ xs).symm (eval_blockString_heq E 1 τ xs) ?_)
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)
  refine HEq.trans ?_ (UnbiasedWire.eval_braid_heq E _ _ _ _).symm
  exact (braid_blocks_heq E σ fun i => xs i ∘ τ i).symm.trans
    (congr_arg_heq _ (concatWord_comp_blockSlotMap 1 τ xs).symm)

/-- `β^σ` at the blocks, then `β^{⊔τ_{σ i}}`, read at the letters. -/
theorem eval_blocksFirst : (betweenBlocks E.isGrayMonoid σ τ xs (blocksFirst σ τ xs)).eval E =
    (UnbiasedWire.comp (.braid σ (fun i => tensorPow S U (xs i)) _ rfl)
      (blockString E.isGrayMonoid 1 (fun i => τ (σ i)) fun i => xs (σ i))).eval E := by
  have hc {m n : ℕ} (h : m = n) (ρ : Equiv.Perm (Fin m)) (x : Fin n → M) :
      E.braid ((finCongr h).permCongr ρ) x ≍ E.braid ρ fun i => x (finCongr h i) := by
    subst h; rfl
  refine eq_of_heq (HEq.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
    (comp_heq (tensorPow_concatWord E.isGrayMonoid xs).symm
      (tensorPow_concatWord_comp E.isGrayMonoid σ (fun _ => 1) xs)
      (tensorPow_concatWord_comp E.isGrayMonoid σ τ xs) (braid_blocks_heq E σ xs) ?_))
  refine (UnbiasedWire.eval_braid_heq E _ _ _ _).trans ((hc _ _ _).trans (HEq.trans ?_
    (eval_blockString_heq E 1 (fun i => τ (σ i)) fun i => xs (σ i)).symm))
  exact congr_arg_heq _ (concatWord_comp_blockSlotMap σ (fun _ => 1) xs)

/-- The left side of (USS.5): the coupon at which the string `⊗ⁿ β^{τᵢ}` passes the string `β^σ`. -/
def pass : UnbiasedDiagram E (.comp (tensorString E τ xs) (.braid σ _ _ rfl))
    (.comp (.braid σ _ _ rfl) (tensorString E (fun i => τ (σ i)) fun i => xs (σ i))) :=
  .braidNat σ (fun i => E.braid (τ i) (xs i)) (fun i => E.braid (τ (σ i)) (xs (σ i))) rfl rfl
    fun _ => HEq.rfl

/-- The left side of (USS.5) stands for the naturality cell of `β^σ` at the 1-cells `β^{τᵢ}`. -/
theorem eval_pass : (pass E σ τ xs).eval = (E.braidNat σ fun i => E.braid (τ i) (xs i)).hom :=
  Category.comp_id _

/-- The right side of (USS.5): both strings are joined to one string `β^ρ` at the letters, which is
opened the other way. -/
def passLetters : UnbiasedDiagram E (.comp (tensorString E τ xs) (.braid σ _ _ rfl))
    (.comp (.braid σ _ _ rfl) (tensorString E (fun i => τ (σ i)) fun i => xs (σ i))) :=
  .vcomp (.whiskerRight _ (blockCoupon E τ xs)) <|
  .vcomp (.coupon (eqToHom (eval_lettersFirst E σ τ xs))) <|
  .vcomp (.whiskerLeft _ (.whiskerRight _ (.X _ _ (Equiv.Perm.blockSlotMap m σ τ) _ _ _ rfl _
    (blockSlotMap_eq_mul σ τ)))) <|
  .vcomp (.whiskerLeft _ (.whiskerRight _ (.XInv _ _ (Equiv.Perm.blockSlotMap m σ τ) _ _ _ rfl
    (by rw [blockSlotMap_eq_mul_lettersPerm]; rfl) (blockSlotMap_eq_mul_lettersPerm σ τ)))) <|
  .vcomp (.coupon (eqToHom (eval_blocksFirst E σ τ xs)))
    (.whiskerLeft _ (blockCouponInv E (fun i => τ (σ i)) fun i => xs (σ i)))

/-- (USS.5): the two diagrams have the same value. -/
theorem eval_pass_eq : (pass E σ τ xs).eval = (passLetters E σ τ xs).eval := by
  have hX {N : ℕ} (α β ρ : Equiv.Perm (Fin N)) (x y z : Fin N → M) (h : y = x ∘ α)
      (h' : z = y ∘ β) (hρ : ρ = α * β) :
      (UnbiasedDiagram.XInv (E := E) α β ρ x y z h h' hρ).eval ≍ (E.X α β x).inv := by
    subst h h' hρ; rfl
  rw [eval_pass]
  refine (E.braidNat_braid m σ τ xs (eval_blockString_heq E 1 τ xs)
    (eval_blockString_heq E 1 (fun i => τ (σ i)) fun i => xs (σ i))
    (e := (blockString E.isGrayMonoid σ τ xs).eval E)
    (eqToHom (eval_lettersFirst E σ τ xs) ≫ UnbiasedDiagram.eval (E := E)
      (.whiskerLeft _ (.whiskerRight _ (.X _ _ (Equiv.Perm.blockSlotMap m σ τ) _ _ _ rfl _
        (blockSlotMap_eq_mul σ τ))))) ?_
    (UnbiasedDiagram.eval (E := E)
      (.whiskerLeft _ (.whiskerRight _ (.XInv _ _ (Equiv.Perm.blockSlotMap m σ τ) _ _ _ rfl
        (by rw [blockSlotMap_eq_mul_lettersPerm]; rfl) (blockSlotMap_eq_mul_lettersPerm σ τ)))) ≫
      eqToHom (eval_blocksFirst E σ τ xs)) ?_).trans ?_
  · exact (eqToHom_comp_heq _ _).trans ((OneLetter.eqToHom_whisker_heq _ _ _).trans
      (UnbiasedDiagram.eval_X_heq _ _ _ _ _ _))
  · exact (comp_eqToHom_heq _ _).trans ((OneLetter.eqToHom_whisker_heq _ _ _).trans
      (hX _ _ _ _ _ _ _ _ _))
  · simp only [Category.assoc]
    rfl

end Regrouping

end RefinedNotions.StringDiagram
