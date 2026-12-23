import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict.StringDiagram.Tensor
import Canon.Lemmas.Bicategory.GrayMonoidAxioms

/-!
# Tensoring a string diagram with an object

A string diagram `d` of an unbiased semistrict symmetric monoidal 2-category can be tensored with an
object `z` on either side: the strings `β^σ` become `β^{id ⊔ σ}` or `β^{σ ⊔ id}`, and the coupons
between them the coupons at these permutations. By (USS.2) the diagram so obtained stands for the
2-cell of `d` tensored with the identity of `z`.

* `UnbiasedDiagram.eval_tensorLeft`: the diagram `z ⊗ d` stands for `1_{1_z} ⊗ η`, where `η` is the
  2-cell of `d`.
* `UnbiasedDiagram.eval_tensorRight`: the diagram `d ⊗ z` stands for `η ⊗ 1_{1_z}`.
* `RefinedNotions.OneLetter`: (USS.2) on `β^σ_{(f)}`, `X^{σ,σ'}` and `X^e` for one letter before or
  after a word.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.OneLetter

open CategoryTheory.Bicategory

section Heterogeneous

/-! ### 2-cells that agree up to transport of their boundaries -/

variable {M : Type u} [Bicategory.{w, v} M] {a b c a' b' c' : M}

/-- Identity 2-cells of 1-cells that agree. -/
theorem id_heq_id (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (hf : f ≍ f') :
    𝟙 f ≍ 𝟙 f' := by
  subst ha hb; cases hf; rfl

/-- Vertical composites of 2-cells that agree. -/
theorem comp_heq_comp (ha : a = a') (hb : b = b') {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'}
    (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') {η : f ⟶ g} {θ : g ⟶ h} {η' : f' ⟶ g'}
    {θ' : g' ⟶ h'} (e : η ≍ η') (e' : θ ≍ θ') : η ≫ θ ≍ η' ≫ θ' := by
  subst ha hb; cases hf; cases hg; cases hh; cases e; cases e'; rfl

/-- 2-cells that agree, after 1-cells that agree. -/
theorem whiskerLeft_heq_whiskerLeft (ha : a = a') (hb : b = b') (hc : c = c') {p : a ⟶ b}
    {p' : a' ⟶ b'} (hp : p ≍ p') {f g : b ⟶ c} {f' g' : b' ⟶ c'} (hf : f ≍ f') (hg : g ≍ g')
    {η : f ⟶ g} {η' : f' ⟶ g'} (e : η ≍ η') : p ◁ η ≍ p' ◁ η' := by
  subst ha hb hc; cases hp; cases hf; cases hg; cases e; rfl

/-- 2-cells that agree, before 1-cells that agree. -/
theorem whiskerRight_heq_whiskerRight (ha : a = a') (hb : b = b') (hc : c = c') {p : b ⟶ c}
    {p' : b' ⟶ c'} (hp : p ≍ p') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : f ≍ f') (hg : g ≍ g')
    {η : f ⟶ g} {η' : f' ⟶ g'} (e : η ≍ η') : η ▷ p ≍ η' ▷ p' := by
  subst ha hb hc; cases hp; cases hf; cases hg; cases e; rfl

/-- Inverses of 2-cells that agree. -/
theorem inverse_heq_inverse (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : f ≍ f') (hg : g ≍ g') {η : f ⟶ g} {η' : g ⟶ f} {θ : f' ⟶ g'} {θ' : g' ⟶ f'}
    (e : η ≍ θ) (h : η' ≫ η = 𝟙 g) (h' : θ ≫ θ' = 𝟙 f') : η' ≍ θ' := by
  subst ha hb; cases hf; cases hg; cases e
  refine heq_of_eq ?_
  calc η' = η' ≫ η ≫ θ' := by rw [h', Category.comp_id]
    _ = θ' := by rw [← Category.assoc, h, Category.id_comp]

/-- A 2-cell between transports, followed by its inverse between transports. -/
theorem conj_comp_conj {f f' g g' : a ⟶ b} {η' : f' ⟶ g'} {η : g' ⟶ f'} (h : η' ≫ η = 𝟙 f')
    {p : f ⟶ f'} {q : g' ⟶ g} {q' : g ⟶ g'} {p' : f' ⟶ f} (hp : ∃ e, p = eqToHom e)
    (hq : ∃ e, q = eqToHom e) (hq' : ∃ e, q' = eqToHom e) (hp' : ∃ e, p' = eqToHom e) :
    (p ≫ η' ≫ q) ≫ q' ≫ η ≫ p' = 𝟙 f := by
  obtain ⟨rfl, rfl⟩ := hp; obtain ⟨rfl, rfl⟩ := hq; obtain ⟨_, rfl⟩ := hq'
  obtain ⟨_, rfl⟩ := hp'
  simpa using h

/-- A 2-cell between transports of its ends. -/
theorem eqToHom_whisker_heq [Bicategory.Strict M] (ha : a' = a) (hb : b = b') {f g : a ⟶ b}
    (η : f ⟶ g) : eqToHom ha ◁ η ▷ eqToHom hb ≍ η := by
  subst ha hb
  exact ((SameCell.id_whiskerLeft _).trans (SameCell.whiskerRight_id η)).heq

end Heterogeneous

/-! ### One letter before or after a word -/

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {π : Pentagonator S} {ν : TwoUnitors U} [Bicategory.Strict M]

/-- The permutation `id ⊔ σ` that fixes the first letter. -/
theorem decomposeFin_symm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (0, σ) = (finCongr (Nat.add_comm 1 n)).permCongr
      (finSumFinEquiv.permCongr (Equiv.sumCongr (1 : Equiv.Perm (Fin 1)) σ)) := by
  have h₀ : (finCongr (Nat.add_comm 1 n)).symm 0 = Fin.castAdd n 0 := rfl
  have h₁ (j : Fin n) : (finCongr (Nat.add_comm 1 n)).symm j.succ = Fin.natAdd 1 j :=
    Fin.ext (Nat.add_comm _ _)
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.permCongr_apply, h₀, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl, Equiv.Perm.one_apply,
      finSumFinEquiv_apply_left]
    rfl
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.permCongr_apply, h₁, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Equiv.swap_self, Equiv.refl_apply]
    exact Nat.add_comm _ _

/-- A Gray monoid has the laws from which (C2)–(C6) are derived. -/
theorem grayTensorLaws (h : IsGrayMonoid S π ν) : GrayTensorLaws S U :=
  { h with isCubical := h.isCubical }

/-- The identity square of an identity is an identity. -/
theorem idNat_id (z : M) : ∃ e, (idNat (𝟙 z)).hom = eqToHom e := by
  have hρ : ∃ e, (ρ_ (𝟙 z)).hom = eqToHom e :=
    ⟨Bicategory.Strict.comp_id _, by rw [Bicategory.Strict.rightUnitor_eqToIso]; rfl⟩
  have hl : ∃ e, (λ_ (𝟙 z)).inv = eqToHom e :=
    ⟨(Bicategory.Strict.id_comp _).symm, by rw [Bicategory.Strict.leftUnitor_eqToIso]; rfl⟩
  exact exists_comp_eqToHom hρ hl

/-- Tensoring a square with the identity square of an identity on the left. -/
theorem tensorNat_idNat_left (h : GrayTensorLaws S U) (z : M) {c d c' d' : M} {v : c ⟶ c'}
    {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (τ : v ≫ y' ≅ y ≫ v') :
    SameCell (S.tensorNat (idNat (𝟙 z)) τ).hom (S.cell (𝟙 (𝟙 z)) τ.hom) :=
  (SameCell.isId_comp (exists_inv_eqToHom (h.mapComp_isId_left _ _ _))).trans
    ((SameCell.comp_isId (h.mapComp_isId_left _ _ _)).trans
      (GrayTensorLaws.sameCell_cell ((SameCell.of_isId (idNat_id z)).trans
        (SameCell.id_congr (Bicategory.Strict.id_comp _))) (.refl _)))

/-- Tensoring a square with the identity square of an identity on the right. -/
theorem tensorNat_idNat_right (h : GrayTensorLaws S U) (z : M) {c d c' d' : M} {v : c ⟶ c'}
    {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (τ : v ≫ y' ≅ y ≫ v') :
    SameCell (S.tensorNat τ (idNat (𝟙 z))).hom (S.cell τ.hom (𝟙 (𝟙 z))) :=
  (SameCell.isId_comp (exists_inv_eqToHom (h.mapComp_isId_right _ _ _))).trans
    ((SameCell.comp_isId (h.mapComp_isId_right _ _ _)).trans
      (GrayTensorLaws.sameCell_cell (.refl _) ((SameCell.of_isId (idNat_id z)).trans
        (SameCell.id_congr (Bicategory.Strict.id_comp _)))))

omit [Bicategory.Strict M] in
/-- The identity square of an identity up to transport, on the left of a tensor. -/
theorem tensorNat_congr_left {a b z : M} (ha : a = z) (hb : b = z) {g : a ⟶ b} (hg : g ≍ 𝟙 z)
    {c d c' d' : M} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (τ : v ≫ y' ≅ y ≫ v') :
    (S.tensorNat (idNat g) τ).hom ≍ (S.tensorNat (idNat (𝟙 z)) τ).hom := by
  subst ha hb; cases hg; rfl

omit [Bicategory.Strict M] in
/-- The identity square of an identity up to transport, on the right of a tensor. -/
theorem tensorNat_congr_right {a b z : M} (ha : a = z) (hb : b = z) {g : a ⟶ b} (hg : g ≍ 𝟙 z)
    {c d c' d' : M} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (τ : v ≫ y' ≅ y ≫ v') :
    (S.tensorNat τ (idNat g)).hom ≍ (S.tensorNat τ (idNat (𝟙 z))).hom := by
  subst ha hb; cases hg; rfl

variable (E : UnbiasedSemistrictSymmetricMonoidal S π ν)

/-- (USS.2) on `β^σ_{(f)}` for one letter `z` before the word, whose length is written `1 + n`. -/
theorem braidNat_cast {n N : ℕ} (h : 1 + n = N) (σ : Equiv.Perm (Fin n)) {X Y : Fin N → M}
    (F : ∀ i, X i ⟶ Y i) {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) {z : M}
    (hX : ∀ i, X (Fin.cast h (Fin.natAdd 1 i)) = x i)
    (hY : ∀ i, Y (Fin.cast h (Fin.natAdd 1 i)) = y i)
    (hF : ∀ i, F (Fin.cast h (Fin.natAdd 1 i)) ≍ f i)
    (hz : X (Fin.cast h (Fin.castAdd n 0)) = z) (hz' : Y (Fin.cast h (Fin.castAdd n 0)) = z)
    (hc : F (Fin.cast h (Fin.castAdd n 0)) ≍ 𝟙 z) :
    (E.braidNat ((finCongr h).permCongr
      (finSumFinEquiv.permCongr (Equiv.sumCongr (1 : Equiv.Perm (Fin 1)) σ))) F).hom ≍
      (S.tensorNat (idNat (𝟙 z)) (E.braidNat σ f)).hom := by
  subst h
  obtain rfl : (fun i => X (Fin.natAdd 1 i)) = x := funext hX
  obtain rfl : (fun i => Y (Fin.natAdd 1 i)) = y := funext hY
  obtain rfl : (fun i => F (Fin.natAdd 1 i)) = f := funext fun i => eq_of_heq (hF i)
  have hG := grayTensorLaws E.isGrayMonoid
  refine (E.braidNat_sum_left σ F).trans (tensorNat_congr_left
    ((hG.tensorObj_unit_right _).trans hz) ((hG.tensorObj_unit_right _).trans hz') ?_ _)
  exact (hG.tensorHom_unit_right (F (Fin.castAdd n 0))).trans hc

/-- (USS.2) on `β^σ_{(f)}` for one letter `z` before the word. -/
theorem braidNat_cons {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : M) {x y : Fin n → M}
    (f : ∀ i, x i ⟶ y i) :
    (E.braidNat (x := Fin.cons z x) (y := Fin.cons z y) (Equiv.Perm.decomposeFin.symm (0, σ))
      (Fin.cons (𝟙 z) f)).hom ≍ S.cell (𝟙 (𝟙 z)) (E.braidNat σ f).hom := by
  rw [decomposeFin_symm_zero]
  have hs (i : Fin n) : Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 i) = i.succ :=
    Fin.ext (Nat.add_comm _ _)
  exact (braidNat_cast E (z := z) (Nat.add_comm 1 n) σ _ f (fun i => by rw [hs]; rfl)
    (fun i => by rw [hs]; rfl) (fun i => by rw [hs]; rfl) rfl rfl HEq.rfl).trans
      (tensorNat_idNat_left (grayTensorLaws E.isGrayMonoid) z _).heq

/-- (USS.2) on `X^{σ,σ'}` for one letter `z` before the word, whose length is written `1 + n`. -/
theorem X_cast {n N : ℕ} (h : 1 + n = N) (σ σ' : Equiv.Perm (Fin n)) {X : Fin N → M}
    {x : Fin n → M} {z : M} (hX : ∀ i, X (Fin.cast h (Fin.natAdd 1 i)) = x i)
    (hz : X (Fin.cast h (Fin.castAdd n 0)) = z) :
    (E.X ((finCongr h).permCongr
        (finSumFinEquiv.permCongr (Equiv.sumCongr (1 : Equiv.Perm (Fin 1)) σ)))
      ((finCongr h).permCongr
        (finSumFinEquiv.permCongr (Equiv.sumCongr (1 : Equiv.Perm (Fin 1)) σ'))) X).hom ≍
      S.cell (𝟙 (𝟙 z)) (E.X σ σ' x).hom := by
  subst h
  obtain rfl : (fun i => X (Fin.natAdd 1 i)) = x := funext hX
  refine (E.X_sum_left σ σ' X).trans ?_
  have key : ∀ {a : M}, a = z → (S.tensorHomIso (Iso.refl (𝟙 a))
      (E.X σ σ' fun i => X (Fin.natAdd 1 i))).hom ≍
        S.cell (𝟙 (𝟙 z)) (E.X σ σ' fun i => X (Fin.natAdd 1 i)).hom := by
    rintro a rfl; rfl
  exact key ((E.isGrayMonoid.tensorObj_unit_right _).trans hz)

/-- (USS.2) on `X^{σ,σ'}` for one letter `z` before the word. -/
theorem X_cons {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (z : M) (x : Fin n → M) :
    (E.X (Equiv.Perm.decomposeFin.symm (0, σ)) (Equiv.Perm.decomposeFin.symm (0, σ'))
      (Fin.cons z x)).hom ≍ S.cell (𝟙 (𝟙 z)) (E.X σ σ' x).hom := by
  rw [decomposeFin_symm_zero, decomposeFin_symm_zero]
  refine X_cast E (Nat.add_comm 1 n) σ σ' (fun i => ?_) rfl
  rw [show Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 i) = i.succ from Fin.ext (Nat.add_comm _ _)]
  rfl

/-- `β^e` is the identity on every word. -/
theorem braid_one {n : ℕ} (x : Fin n → M) : E.braid 1 x = 𝟙 (tensorPow S U x) := by
  have hs : finSumFinEquiv.permCongr (Equiv.sumCongr (1 : Equiv.Perm (Fin n))
      (1 : Equiv.Perm (Fin 0))) = 1 := Equiv.ext fun i =>
    (congrArg finSumFinEquiv (congrFun Sum.map_id_id _)).trans (Equiv.apply_symm_apply _ i)
  have h := E.braid_sum_left (k := n) (n := 0) 1 x
  rw [hs, show E.braid 1 (fun i : Fin 0 => x (Fin.natAdd n i)) = 𝟙 _ from
    (E.braid_zero _).choose_spec] at h
  refine eq_of_heq (h.trans ((heq_of_eq
    ((grayTensorLaws E.isGrayMonoid).tensorHom_id _ _)).trans ?_))
  exact congr_arg_heq (fun a => 𝟙 a) (E.isGrayMonoid.tensorObj_unit_right (tensorPow S U x))

/-- `β^e ≫ β^e` is the identity on every word. -/
theorem braid_one_comp {n : ℕ} (x : Fin n → M) :
    E.braid 1 x ≫ E.braid 1 (x ∘ (1 : Equiv.Perm (Fin n))) = 𝟙 (tensorPow S U x) :=
  (congrArg₂ (fun f g : tensorPow S U x ⟶ tensorPow S U x => f ≫ g) (braid_one E x)
    (braid_one E x)).trans (Bicategory.Strict.id_comp _)

/-- `X^e` is the inverse of `X^{e,e}`. -/
theorem Xe_sameCell {n : ℕ} (x : Fin n → M) : SameCell (E.Xe x).hom (E.X 1 1 x).inv := by
  have h : SameCell ((E.Xe x).hom ▷ E.braid 1 x) (E.X 1 1 x).symm.hom :=
    SameCell.of_comp_inv_isId (θ := 𝟙 _) ⟨rfl, rfl⟩ ⟨Bicategory.Strict.id_comp _,
      (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((E.X_left_unit 1 x).trans
        (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso _)))⟩
  exact (SameCell.whiskerRight_id _).symm.trans
    ((SameCell.whiskerRight (braid_one E x).symm (.refl _)).trans h)

/-- (USS.2) on `X^e` for one letter `z` before the word. -/
theorem Xe_cons {n : ℕ} (z : M) (x : Fin n → M) :
    (E.Xe (Fin.cons z x : Fin (n + 1) → M)).hom ≍ S.cell (𝟙 (𝟙 z)) (E.Xe x).hom := by
  have hG := grayTensorLaws E.isGrayMonoid
  have h₁ : Equiv.Perm.decomposeFin.symm (0, (1 : Equiv.Perm (Fin n))) = 1 := by
    rw [Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self]; rfl
  have hX := X_cons E 1 1 z x
  rw [h₁] at hX
  have ht : ∀ {g : tensorPow S U x ⟶ tensorPow S U x}, g = 𝟙 _ → S.tensorHom (𝟙 z) g =
      𝟙 (tensorPow S U (Fin.cons z x : Fin (n + 1) → M)) := by
    rintro g rfl; exact hG.tensorHom_id _ _
  have hI : (E.X 1 1 (Fin.cons z x : Fin (n + 1) → M)).inv ≍
      (S.tensorHomIso (Iso.refl (𝟙 z)) (E.X 1 1 x)).inv :=
    inverse_heq_inverse rfl rfl
      (heq_of_eq ((braid_one_comp E _).trans (ht (braid_one_comp E x)).symm))
      (heq_of_eq ((braid_one E _).trans (ht (braid_one E x)).symm)) hX (Iso.inv_hom_id _)
      (Iso.hom_inv_id (S.tensorHomIso (Iso.refl (𝟙 z)) (E.X 1 1 x)))
  exact (Xe_sameCell E _).heq.trans (hI.trans
    (GrayTensorLaws.sameCell_cell (.refl _) (Xe_sameCell E x)).symm.heq)

/-- (USS.2) on `β^σ_{(f)}` for one letter `z` after the word. -/
theorem braidNat_snoc {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : M) {X Y : Fin (n + 1) → M}
    (F : ∀ i, X i ⟶ Y i) {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) (hX : ∀ i, X i.castSucc = x i)
    (hY : ∀ i, Y i.castSucc = y i) (hF : ∀ i, F i.castSucc ≍ f i) (hz : X (Fin.last n) = z)
    (hz' : Y (Fin.last n) = z) (hc : F (Fin.last n) ≍ 𝟙 z) :
    (E.braidNat (Equiv.Perm.sumOneRight σ) F).hom ≍ S.cell (E.braidNat σ f).hom (𝟙 (𝟙 z)) := by
  obtain rfl : (fun i => X i.castSucc) = x := funext hX
  obtain rfl : (fun i => Y i.castSucc) = y := funext hY
  obtain rfl : (fun i => F i.castSucc) = f := funext fun i => eq_of_heq (hF i)
  have hG := grayTensorLaws E.isGrayMonoid
  exact (E.braidNat_sum_right σ F).trans ((tensorNat_congr_right
    ((hG.tensorObj_unit_right _).trans hz) ((hG.tensorObj_unit_right _).trans hz')
    ((hG.tensorHom_unit_right (F (Fin.last n))).trans hc) _).trans
      (tensorNat_idNat_right hG z _).heq)

/-- (USS.2) on `X^{σ,σ'}` for one letter `z` after the word. -/
theorem X_snoc {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) {z : M} {X : Fin (n + 1) → M} {x : Fin n → M}
    (hX : ∀ i, X i.castSucc = x i) (hz : X (Fin.last n) = z) :
    (E.X (Equiv.Perm.sumOneRight σ) (Equiv.Perm.sumOneRight σ') X).hom ≍
      S.cell (E.X σ σ' x).hom (𝟙 (𝟙 z)) := by
  obtain rfl : (fun i => X i.castSucc) = x := funext hX
  refine (E.X_sum_right σ σ' X).trans ?_
  have key : ∀ {a : M}, a = z → (S.tensorHomIso (E.X σ σ' fun i => X i.castSucc)
      (Iso.refl (𝟙 a))).hom ≍ S.cell (E.X σ σ' fun i => X i.castSucc).hom (𝟙 (𝟙 z)) := by
    rintro a rfl; rfl
  exact key ((E.isGrayMonoid.tensorObj_unit_right _).trans hz)

/-- (USS.2) on `X^e` for one letter `z` after the word. -/
theorem Xe_snoc {n : ℕ} {z : M} {X : Fin (n + 1) → M} {x : Fin n → M}
    (hX : ∀ i, X i.castSucc = x i) (hz : X (Fin.last n) = z) :
    (E.Xe X).hom ≍ S.cell (E.Xe x).hom (𝟙 (𝟙 z)) := by
  have hG := grayTensorLaws E.isGrayMonoid
  have h₁ : Equiv.Perm.sumOneRight (1 : Equiv.Perm (Fin n)) = 1 := Equiv.ext fun i =>
    (congrArg finSumFinEquiv (congrFun Sum.map_id_id _)).trans (Equiv.apply_symm_apply _ i)
  have hX' := X_snoc E 1 1 hX hz
  rw [h₁] at hX'
  have ho := E.isGrayMonoid.tensorPow_snoc z hX hz
  have ht : ∀ {g : tensorPow S U x ⟶ tensorPow S U x}, g = 𝟙 _ →
      𝟙 (tensorPow S U X) ≍ S.tensorHom g (𝟙 z) := by
    rintro g rfl
    exact (congr_arg_heq (fun a => 𝟙 a) ho).trans (heq_of_eq (hG.tensorHom_id _ _).symm)
  have hI : (E.X 1 1 X).inv ≍ (S.tensorHomIso (E.X 1 1 x) (Iso.refl (𝟙 z))).inv :=
    inverse_heq_inverse ho ho ((heq_of_eq (braid_one_comp E _)).trans (ht (braid_one_comp E x)))
      ((heq_of_eq (braid_one E _)).trans (ht (braid_one E x))) hX' (Iso.inv_hom_id _)
      (Iso.hom_inv_id (S.tensorHomIso (E.X 1 1 x) (Iso.refl (𝟙 z))))
  exact (Xe_sameCell E _).heq.trans (hI.trans
    (GrayTensorLaws.sameCell_cell (Xe_sameCell E x) (.refl _)).symm.heq)

end RefinedNotions.OneLetter

namespace CategoryTheory.Bicategory.UnbiasedDiagram

open RefinedNotions.OneLetter

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {π : Pentagonator S} {ν : TwoUnitors U} [Bicategory.Strict M]
  {E : UnbiasedSemistrictSymmetricMonoidal S π ν}

section Values

/-! ### The 2-cells of the marked coupons -/

variable {n : ℕ} (σ σ' ρ : Equiv.Perm (Fin n)) {x y z x' y' : Fin n → M}

/-- The coupon `X^{σ,σ'}` stands for the cell `X^{σ,σ'}`. -/
theorem eval_X_heq (h : y = x ∘ σ) (h' : z = y ∘ σ') (hρ : ρ = σ * σ') :
    (X σ σ' ρ x y z h h' hρ : UnbiasedDiagram E _ _).eval ≍ (E.X σ σ' x).hom := by
  subst h' h hρ; rfl

/-- The coupon `(X^{σ,σ'})⁻¹` above `X^{σ,σ'}`. -/
theorem eval_XInv_comp_X (h : y = x ∘ σ) (h' : z = y ∘ σ') (hρ : ρ = σ * σ') :
    (XInv σ σ' ρ x y z h h' hρ : UnbiasedDiagram E _ _).eval ≫ (X σ σ' ρ x y z h h' hρ).eval =
      𝟙 _ := by
  subst h' h hρ; exact Iso.inv_hom_id _

/-- The coupon `X^{σ,σ'}` above `(X^{σ,σ'})⁻¹`. -/
theorem eval_X_comp_XInv (h : y = x ∘ σ) (h' : z = y ∘ σ') (hρ : ρ = σ * σ') :
    (X σ σ' ρ x y z h h' hρ : UnbiasedDiagram E _ _).eval ≫ (XInv σ σ' ρ x y z h h' hρ).eval =
      𝟙 _ := by
  subst h' h hρ; exact Iso.hom_inv_id _

/-- The coupon `X^e` stands for the cell `X^e`. -/
theorem eval_Xe_heq (h : ρ = 1) : (Xe ρ x h : UnbiasedDiagram E _ _).eval ≍ (E.Xe x).hom := by
  subst h; rfl

/-- The coupon `(X^e)⁻¹` above `X^e`. -/
theorem eval_XeInv_comp_Xe (h : ρ = 1) :
    (XeInv ρ x h : UnbiasedDiagram E _ _).eval ≫ (Xe ρ x h).eval = 𝟙 _ := by
  subst h; exact Iso.inv_hom_id _

/-- The coupon `X^e` above `(X^e)⁻¹`. -/
theorem eval_Xe_comp_XeInv (h : ρ = 1) :
    (Xe ρ x h : UnbiasedDiagram E _ _).eval ≫ (XeInv ρ x h).eval = 𝟙 _ := by
  subst h; exact Iso.hom_inv_id _

/-- The coupon `β^σ_{(f)}` stands for the naturality cell `β^σ_{(f)}`. -/
theorem eval_braidNat_heq (f : ∀ i, x i ⟶ y i) (g : ∀ i, x' i ⟶ y' i) (hx : x' = x ∘ σ)
    (hy : y' = y ∘ σ) (hg : ∀ i, g i ≍ f (σ i)) :
    (braidNat σ f g hx hy hg : UnbiasedDiagram E _ _).eval ≍ (E.braidNat σ f).hom := by
  subst hx hy; exact comp_eqToHom_heq _ _

/-- The coupon `(β^σ_{(f)})⁻¹` above `β^σ_{(f)}`. -/
theorem eval_braidNatInv_comp_braidNat (f : ∀ i, x i ⟶ y i) (g : ∀ i, x' i ⟶ y' i)
    (hx : x' = x ∘ σ) (hy : y' = y ∘ σ) (hg : ∀ i, g i ≍ f (σ i)) :
    (braidNatInv σ f g hx hy hg : UnbiasedDiagram E _ _).eval ≫ (braidNat σ f g hx hy hg).eval =
      𝟙 _ := by
  subst hx hy
  obtain rfl : g = fun i => f (σ i) := funext fun i => eq_of_heq (hg i)
  have h {a b : M} {f g g' : a ⟶ b} (i : f ≅ g) (p : g' = g) (q : g = g') :
      (eqToHom p ≫ i.inv) ≫ i.hom ≫ eqToHom q = 𝟙 g' := by
    subst q; simp
  exact h (E.braidNat σ f) _ _

/-- The coupon `β^σ_{(f)}` above `(β^σ_{(f)})⁻¹`. -/
theorem eval_braidNat_comp_braidNatInv (f : ∀ i, x i ⟶ y i) (g : ∀ i, x' i ⟶ y' i)
    (hx : x' = x ∘ σ) (hy : y' = y ∘ σ) (hg : ∀ i, g i ≍ f (σ i)) :
    (braidNat σ f g hx hy hg : UnbiasedDiagram E _ _).eval ≫ (braidNatInv σ f g hx hy hg).eval =
      𝟙 _ := by
  subst hx hy
  obtain rfl : g = fun i => f (σ i) := funext fun i => eq_of_heq (hg i)
  have h {a b : M} {f g g' : a ⟶ b} (i : f ≅ g) (p : g' = g) (q : g = g') :
      (i.hom ≫ eqToHom q) ≫ eqToHom p ≫ i.inv = 𝟙 f := by
    subst q; simp
  exact h (E.braidNat σ f) _ _

end Values

/-! ### Tensoring with an object -/

/-- The diagram `z ⊗ d` stands for `1_{1_z} ⊗ η`, where `η` is the 2-cell of `d`. -/
theorem eval_tensorLeft_heq (z : M) {a b : Σ n, Fin n → M} {p q : UnbiasedWire S U a b}
    (d : UnbiasedDiagram E p q) : (d.tensorLeft z).eval ≍ S.cell (𝟙 (𝟙 z)) d.eval := by
  have hG := grayTensorLaws E.isGrayMonoid
  have hc {a b : M} {f g : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ f} (h : η ≫ θ = 𝟙 f) :
      S.cell (𝟙 (𝟙 z)) η ≫ S.cell (𝟙 (𝟙 z)) θ = 𝟙 _ :=
    ((GrayTensorLaws.leftFunctor S z).map_comp η θ).symm.trans
      ((congrArg _ h).trans ((GrayTensorLaws.leftFunctor S z).map_id f))
  have hw {a b : Σ n, Fin n → M} (p : UnbiasedWire S U a b) :
      (p.tensorLeft z).eval E ≍ S.tensorHom (𝟙 z) (p.eval E) := heq_of_eq (p.eval_tensorLeft E z)
  have hN {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y x' y' : Fin n → M} (f : ∀ i, x i ⟶ y i)
      (g : ∀ i, x' i ⟶ y' i) (hx : x' = x ∘ σ) (hy : y' = y ∘ σ) (hg : ∀ i, g i ≍ f (σ i)) :
      ((braidNat σ f g hx hy hg : UnbiasedDiagram E _ _).tensorLeft z).eval ≍
        S.cell (𝟙 (𝟙 z)) (braidNat σ f g hx hy hg : UnbiasedDiagram E _ _).eval := by
    refine (eval_braidNat_heq _ _ _ _ _ _).trans ((braidNat_cons E σ z f).trans ?_)
    subst hx hy
    obtain rfl : g = fun i => f (σ i) := funext fun i => eq_of_heq (hg i)
    exact (GrayTensorLaws.sameCell_cell (.refl _) (SameCell.eqToHom_right _ _)).heq.symm
  have hX {n : ℕ} (σ σ' ρ : Equiv.Perm (Fin n)) (x y w : Fin n → M) (h : y = x ∘ σ)
      (h' : w = y ∘ σ') (hρ : ρ = σ * σ') :
      ((X σ σ' ρ x y w h h' hρ : UnbiasedDiagram E _ _).tensorLeft z).eval ≍
        S.cell (𝟙 (𝟙 z)) (X σ σ' ρ x y w h h' hρ : UnbiasedDiagram E _ _).eval := by
    refine (eval_X_heq _ _ _ _ _ _).trans ((X_cons E σ σ' z x).trans ?_)
    subst h' h hρ; rfl
  have he {n : ℕ} (ρ : Equiv.Perm (Fin n)) (x : Fin n → M) (hρ : ρ = 1) :
      ((Xe ρ x hρ : UnbiasedDiagram E _ _).tensorLeft z).eval ≍
        S.cell (𝟙 (𝟙 z)) (Xe ρ x hρ : UnbiasedDiagram E _ _).eval := by
    refine (eval_Xe_heq _ _).trans ((Xe_cons E z x).trans ?_)
    subst hρ; rfl
  induction d with
  | coupon φ => exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  | braidNat σ f g hx hy hg => exact hN σ f g hx hy hg
  | braidNatInv σ f g hx hy hg =>
    exact inverse_heq_inverse rfl rfl (hw _) (hw _) (hN σ f g hx hy hg)
      (eval_braidNatInv_comp_braidNat _ _ _ _ _ _) (hc (eval_braidNat_comp_braidNatInv _ _ _ _ _ _))
  | X σ σ' ρ x y w h h' hρ => exact hX σ σ' ρ x y w h h' hρ
  | XInv σ σ' ρ x y w h h' hρ =>
    exact inverse_heq_inverse rfl rfl (hw _) (hw _) (hX σ σ' ρ x y w h h' hρ)
      (eval_XInv_comp_X _ _ _ _ _ _) (hc (eval_X_comp_XInv _ _ _ _ _ _))
  | Xe ρ x hρ => exact he ρ x hρ
  | XeInv ρ x hρ =>
    exact inverse_heq_inverse rfl rfl (hw _) (hw _) (he ρ x hρ) (eval_XeInv_comp_Xe _ _)
      (hc (eval_Xe_comp_XeInv _ _))
  | id p =>
    exact (id_heq_id rfl rfl (hw p)).trans
      (heq_of_eq ((GrayTensorLaws.leftFunctor S z).map_id _).symm)
  | vcomp d d' ih ih' =>
    exact (comp_heq_comp rfl rfl (hw _) (hw _) (hw _) ih ih').trans
      (heq_of_eq ((GrayTensorLaws.leftFunctor S z).map_comp _ _).symm)
  | whiskerLeft p d ih =>
    exact (whiskerLeft_heq_whiskerLeft rfl rfl rfl (hw _) (hw _) (hw _) ih).trans
      (hG.leftFunctor_whisker z _ _).symm.heq
  | whiskerRight q d ih =>
    exact (whiskerRight_heq_whiskerRight rfl rfl rfl (hw _) (hw _) (hw _) ih).trans
      (hG.leftFunctor_whiskerRight z _ _).symm.heq

/-- The diagram `z ⊗ d` stands for `1_{1_z} ⊗ η`, where `η` is the 2-cell of `d`: it has the value
of the one coupon `η` tensored with `z`. -/
theorem eval_tensorLeft (z : M) {a b : Σ n, Fin n → M} {p q : UnbiasedWire S U a b}
    (d : UnbiasedDiagram E p q) : (d.tensorLeft z).eval = eqToHom (p.eval_tensorLeft E z) ≫
      S.tensor.map₂ (𝟙 (𝟙 z) ×ₘ d.eval) ≫ eqToHom (q.eval_tensorLeft E z).symm :=
  eq_of_heq ((d.eval_tensorLeft_heq z).trans (eval_tensorLeft_heq z (coupon d.eval)).symm)

/-- The diagram `d ⊗ z` stands for `η ⊗ 1_{1_z}`, where `η` is the 2-cell of `d`. -/
theorem eval_tensorRight_heq (z : M) {a b : Σ n, Fin n → M} {p q : UnbiasedWire S U a b}
    (d : UnbiasedDiagram E p q) : (d.tensorRight z).eval ≍ S.cell d.eval (𝟙 (𝟙 z)) := by
  have hG := grayTensorLaws E.isGrayMonoid
  have ho (a : Σ n, Fin n → M) : tensorPow S U (Fin.snoc (α := fun _ => M) a.2 z) =
      S.tensorObj (tensorPow S U a.2) z := E.isGrayMonoid.tensorPow_snoc z
    (Fin.snoc_castSucc (α := fun _ => M) z a.2) (Fin.snoc_last _ _)
  have hc {a b : M} {f g : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ f} (h : η ≫ θ = 𝟙 f) :
      S.cell η (𝟙 (𝟙 z)) ≫ S.cell θ (𝟙 (𝟙 z)) = 𝟙 _ :=
    ((GrayTensorLaws.rightFunctor S z).map_comp η θ).symm.trans
      ((congrArg _ h).trans ((GrayTensorLaws.rightFunctor S z).map_id f))
  have hw {a b : Σ n, Fin n → M} (p : UnbiasedWire S U a b) :
      (p.tensorRight E.isGrayMonoid z).eval E ≍ S.tensorHom (p.eval E) (𝟙 z) :=
    (heq_of_eq (p.eval_tensorRight E z)).trans (tensorRightHom_heq E.isGrayMonoid z (p.eval E))
  have hN {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y x' y' : Fin n → M} (f : ∀ i, x i ⟶ y i)
      (g : ∀ i, x' i ⟶ y' i) (hx : x' = x ∘ σ) (hy : y' = y ∘ σ) (hg : ∀ i, g i ≍ f (σ i)) :
      ((braidNat σ f g hx hy hg : UnbiasedDiagram E _ _).tensorRight z).eval ≍
        S.cell (braidNat σ f g hx hy hg : UnbiasedDiagram E _ _).eval (𝟙 (𝟙 z)) := by
    refine ((SameCell.isId_comp (exists_whiskerRight_eqToHom _ ⟨_, rfl⟩)).trans
      (SameCell.comp_isId (exists_whiskerLeft_eqToHom _ ⟨_, rfl⟩))).heq.trans
        ((eval_braidNat_heq _ _ _ _ _ _).trans ((braidNat_snoc E σ z _ f
          (Fin.snoc_castSucc (α := fun _ => M) z x) (Fin.snoc_castSucc (α := fun _ => M) z y)
          (snocHom_castSucc_heq z f) (Fin.snoc_last _ _) (Fin.snoc_last _ _)
          (snocHom_last_heq z f)).trans ?_))
    subst hx hy
    obtain rfl : g = fun i => f (σ i) := funext fun i => eq_of_heq (hg i)
    exact (GrayTensorLaws.sameCell_cell (SameCell.eqToHom_right _ _) (.refl _)).heq.symm
  have hX {n : ℕ} (σ σ' ρ : Equiv.Perm (Fin n)) (x y w : Fin n → M) (h : y = x ∘ σ)
      (h' : w = y ∘ σ') (hρ : ρ = σ * σ') :
      ((X σ σ' ρ x y w h h' hρ : UnbiasedDiagram E _ _).tensorRight z).eval ≍
        S.cell (X σ σ' ρ x y w h h' hρ : UnbiasedDiagram E _ _).eval (𝟙 (𝟙 z)) := by
    refine (eval_X_heq _ _ _ _ _ _).trans ((X_snoc E σ σ'
      (Fin.snoc_castSucc (α := fun _ => M) z x) (Fin.snoc_last _ _)).trans ?_)
    subst h' h hρ; rfl
  have he {n : ℕ} (ρ : Equiv.Perm (Fin n)) (x : Fin n → M) (hρ : ρ = 1) :
      ((Xe ρ x hρ : UnbiasedDiagram E _ _).tensorRight z).eval ≍
        S.cell (Xe ρ x hρ : UnbiasedDiagram E _ _).eval (𝟙 (𝟙 z)) := by
    refine (eval_Xe_heq _ _).trans ((Xe_snoc E
      (Fin.snoc_castSucc (α := fun _ => M) z x) (Fin.snoc_last _ _)).trans ?_)
    subst hρ; rfl
  induction d with
  | coupon φ =>
    exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans (eqToHom_whisker_heq _ _ _))
  | braidNat σ f g hx hy hg => exact hN σ f g hx hy hg
  | braidNatInv σ f g hx hy hg =>
    exact inverse_heq_inverse (ho _) (ho _) (hw _) (hw _) (hN σ f g hx hy hg)
      (conj_comp_conj (eval_braidNatInv_comp_braidNat _ _ _ _ _ _)
        (exists_whiskerLeft_eqToHom _ ⟨_, rfl⟩) (exists_whiskerRight_eqToHom _ ⟨_, rfl⟩)
        (exists_whiskerRight_eqToHom _ ⟨_, rfl⟩) (exists_whiskerLeft_eqToHom _ ⟨_, rfl⟩))
      (hc (eval_braidNat_comp_braidNatInv _ _ _ _ _ _))
  | X σ σ' ρ x y w h h' hρ => exact hX σ σ' ρ x y w h h' hρ
  | XInv σ σ' ρ x y w h h' hρ =>
    exact inverse_heq_inverse (ho _) (ho _) (hw _) (hw _) (hX σ σ' ρ x y w h h' hρ)
      (eval_XInv_comp_X _ _ _ _ _ _) (hc (eval_X_comp_XInv _ _ _ _ _ _))
  | Xe ρ x hρ => exact he ρ x hρ
  | XeInv ρ x hρ =>
    exact inverse_heq_inverse (ho _) (ho _) (hw _) (hw _) (he ρ x hρ) (eval_XeInv_comp_Xe _ _)
      (hc (eval_Xe_comp_XeInv _ _))
  | id p =>
    exact (id_heq_id (ho _) (ho _) (hw p)).trans
      (heq_of_eq ((GrayTensorLaws.rightFunctor S z).map_id _).symm)
  | vcomp d d' ih ih' =>
    exact (comp_heq_comp (ho _) (ho _) (hw _) (hw _) (hw _) ih ih').trans
      (heq_of_eq ((GrayTensorLaws.rightFunctor S z).map_comp _ _).symm)
  | whiskerLeft p d ih =>
    exact (whiskerLeft_heq_whiskerLeft (ho _) (ho _) (ho _) (hw _) (hw _) (hw _) ih).trans
      (hG.rightFunctor_whisker z _ _).symm.heq
  | whiskerRight q d ih =>
    exact (whiskerRight_heq_whiskerRight (ho _) (ho _) (ho _) (hw _) (hw _) (hw _) ih).trans
      (hG.rightFunctor_whiskerRight z _ _).symm.heq

/-- The diagram `d ⊗ z` stands for `η ⊗ 1_{1_z}`, where `η` is the 2-cell of `d`: it has the value
of the one coupon `η` tensored with `z`. -/
theorem eval_tensorRight (z : M) {a b : Σ n, Fin n → M} {p q : UnbiasedWire S U a b}
    (d : UnbiasedDiagram E p q) :
    (d.tensorRight z).eval = ((coupon d.eval : UnbiasedDiagram E p q).tensorRight z).eval :=
  eq_of_heq ((d.eval_tensorRight_heq z).trans (eval_tensorRight_heq z (coupon d.eval)).symm)

end CategoryTheory.Bicategory.UnbiasedDiagram
