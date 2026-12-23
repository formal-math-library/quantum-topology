import Canon.Lemmas.RefinedNotions.StringDiagram.Blocks

/-!
# Two examples of string diagrams

* `RefinedNotions.StringDiagram.typical`: a diagram of the kind of Figure 2.43. In it the coupons of
  `β^γ_{(f)}`, `(X^e)⁻¹`, `X^{σ,σ'}`, `(X^{τ,τ'})⁻¹` and of the interchanger `φ⊗` occur, and two
  coupons with arbitrary labels.
* `RefinedNotions.StringDiagram.eval_shuffle`: the two diagrams of Figure 2.49, the sides of the axiom
  (SM4), have the same value. One of them contains the interchanger `φ⊗`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.StringDiagram

open UnbiasedDiagram

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {π : Pentagonator S} {ν : TwoUnitors U}

/-! ### Four strings -/

/-- Four composable 1-cells joined in two orders. -/
theorem merge_four {x₀ x₁ x₂ x₃ x₄ : M} {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {d : x₃ ⟶ x₄}
    {p : x₀ ⟶ x₂} {q : x₂ ⟶ x₄} {r : x₁ ⟶ x₃} {s : x₀ ⟶ x₃} {t : x₀ ⟶ x₄} {ab : a ≫ b ⟶ p}
    {cd : c ≫ d ⟶ q} {bc : b ≫ c ⟶ r} {ar : a ≫ r ⟶ s} {pc : p ≫ c ⟶ s} {pq : p ≫ q ⟶ t}
    {sd : s ≫ d ⟶ t} (h : ab ▷ c ≫ pc = (α_ a b c).hom ≫ a ◁ bc ≫ ar)
    (h' : pc ▷ d ≫ sd = (α_ p c d).hom ≫ p ◁ cd ≫ pq) :
    ab ▷ (c ≫ d) ≫ p ◁ cd ≫ pq =
      ((α_ (a ≫ b) c d).inv ≫ (α_ a b c).hom ▷ d) ≫ (a ◁ bc) ▷ d ≫ ar ▷ d ≫ sd := by
  have h₁ : p ◁ cd ≫ pq = (α_ p c d).inv ≫ pc ▷ d ≫ sd := by rw [h', Iso.inv_hom_id_assoc]
  have h₂ := congrArg (fun η => η ▷ d ≫ sd) h
  simp only [comp_whiskerRight, Category.assoc] at h₂ ⊢
  rw [h₁, ← h₂]
  simp

/-- A 1-cell opened into four and joined again. -/
theorem open_merge_four {x₀ x₁ x₂ x₃ x₄ : M} {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃}
    {d : x₃ ⟶ x₄} {p : x₀ ⟶ x₂} {q : x₂ ⟶ x₄} {t : x₀ ⟶ x₄} {ab : a ≫ b ⟶ p} {ab' : p ⟶ a ≫ b}
    {cd : c ≫ d ⟶ q} {cd' : q ⟶ c ≫ d} {pq : p ≫ q ⟶ t} {pq' : t ⟶ p ≫ q}
    (h₁ : ab' ≫ ab = 𝟙 p) (h₂ : cd' ≫ cd = 𝟙 q) (h₃ : pq' ≫ pq = 𝟙 t) :
    pq' ≫ ab' ▷ q ≫ (a ≫ b) ◁ cd' ≫ ab ▷ (c ≫ d) ≫ p ◁ cd ≫ pq = 𝟙 t := by
  have h₄ : (a ≫ b) ◁ cd' ≫ ab ▷ (c ≫ d) = ab ▷ q ≫ p ◁ cd' := whisker_exchange ab cd'
  have h₅ : ab' ▷ q ≫ ab ▷ q = 𝟙 _ := by rw [← comp_whiskerRight, h₁, id_whiskerRight]
  have h₆ : p ◁ cd' ≫ p ◁ cd = 𝟙 _ := by rw [← whiskerLeft_comp, h₂, whiskerLeft_id]
  rw [reassoc_of% h₄, reassoc_of% h₅, reassoc_of% h₆, h₃]

variable [Bicategory.Strict M] {E : UnbiasedSemistrictSymmetricMonoidal S π ν}

/-- The first law of Figure 2.45. -/
theorem eval_X_assoc {n : ℕ} {σ σ' σ'' ρ ρ' τ : Equiv.Perm (Fin n)} {x y z t : Fin n → M}
    (h : y = x ∘ σ) (h' : z = y ∘ σ') (h'' : t = z ∘ σ'') (hρ : ρ = σ * σ') (hρ' : ρ' = σ' * σ'')
    (hτ : τ = ρ * σ'') (hz : z = x ∘ ρ) (ht : t = y ∘ ρ') (hτ' : τ = σ * ρ') :
    (X σ σ' ρ x y z h h' hρ : UnbiasedDiagram E _ _).eval ▷
        (UnbiasedWire.braid σ'' z t h'' : UnbiasedWire S U _ _).eval E ≫
        (X ρ σ'' τ x z t hz h'' hτ : UnbiasedDiagram E _ _).eval =
      (α_ _ _ _).hom ≫ (UnbiasedWire.braid σ x y h : UnbiasedWire S U _ _).eval E ◁
        (X σ' σ'' ρ' y z t h' h'' hρ' : UnbiasedDiagram E _ _).eval ≫
        (X σ ρ' τ x y t h ht hτ' : UnbiasedDiagram E _ _).eval := by
  subst h'' h' h hρ hρ' hτ
  exact eq_of_heq (E.X_assoc σ σ' σ'' x)

/-- `X^{σ,σ'}` is invertible. -/
theorem isIso_eval_X {n : ℕ} {σ σ' τ : Equiv.Perm (Fin n)} {x y z : Fin n → M} (h : y = x ∘ σ)
    (h' : z = y ∘ σ') (hτ : τ = σ * σ') :
    IsIso (X σ σ' τ x y z h h' hτ : UnbiasedDiagram E _ _).eval :=
  ⟨(XInv σ σ' τ x y z h h' hτ : UnbiasedDiagram E _ _).eval, eval_X_comp_XInv _ _ _ _ _ _,
    eval_XInv_comp_X _ _ _ _ _ _⟩

section FourStrings

variable {n : ℕ} {μ σ σ' μ' ρ τ : Equiv.Perm (Fin n)} {x₀ x₁ x₂ x₃ x₄ : Fin n → M}
  (h₁ : x₁ = x₀ ∘ μ) (h₂ : x₂ = x₁ ∘ σ) (h₃ : x₃ = x₂ ∘ σ') (h₄ : x₄ = x₃ ∘ μ')

/-- The string `β^ρ` is opened into `β^{μσ}` and `β^{σ'μ'}`, and each of these into two strings; the
two in the middle are then drawn side by side. -/
def openFour (hρ : ρ = μ * σ * (σ' * μ')) : UnbiasedDiagram E
    (.braid ρ x₀ x₄ (by subst h₄ h₃ h₂ h₁ hρ; rfl))
    (.comp (.comp (.braid μ x₀ x₁ h₁) (.comp (.braid σ x₁ x₂ h₂) (.braid σ' x₂ x₃ h₃)))
      (.braid μ' x₃ x₄ h₄)) :=
  .vcomp (.XInv (μ * σ) (σ' * μ') ρ x₀ x₂ x₄ (by subst h₂ h₁; rfl) (by subst h₄ h₃; rfl) hρ) <|
  .vcomp (.whiskerRight _ (.XInv μ σ _ x₀ x₁ x₂ h₁ h₂ rfl)) <|
  .vcomp (.whiskerLeft _ (.XInv σ' μ' _ x₂ x₃ x₄ h₃ h₄ rfl)) <|
  .coupon ((α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ _)

/-- Four strings joined again in another order: first those in the middle. -/
theorem eval_openFour (hρ : ρ = μ * σ * (σ' * μ')) (hτ : τ = σ * σ') (h₃' : x₃ = x₁ ∘ τ)
    (h₃'' : x₃ = x₀ ∘ (μ * τ)) (hρ' : ρ = μ * τ * μ') :
    (openFour h₁ h₂ h₃ h₄ hρ : UnbiasedDiagram E _ _).eval ≫
      ((UnbiasedWire.braid μ x₀ x₁ h₁ : UnbiasedWire S U _ _).eval E ◁
          (X σ σ' τ x₁ x₂ x₃ h₂ h₃ hτ : UnbiasedDiagram E _ _).eval) ▷
          (UnbiasedWire.braid μ' x₃ x₄ h₄ : UnbiasedWire S U _ _).eval E ≫
        (X μ τ (μ * τ) x₀ x₁ x₃ h₁ h₃' rfl : UnbiasedDiagram E _ _).eval ▷
          (UnbiasedWire.braid μ' x₃ x₄ h₄ : UnbiasedWire S U _ _).eval E ≫
        (X (μ * τ) μ' ρ x₀ x₃ x₄ h₃'' h₄ hρ' : UnbiasedDiagram E _ _).eval = 𝟙 _ := by
  have e₁ := eval_X_assoc (E := E) h₁ h₂ h₃ rfl hτ
    (show μ * τ = μ * σ * σ' by rw [hτ, mul_assoc]) (by rw [h₂, h₁]; rfl) h₃' rfl
  have e₂ := eval_X_assoc (E := E) (ρ := μ * τ) (ρ' := σ' * μ') (τ := ρ)
    (show x₂ = x₀ ∘ (μ * σ) by rw [h₂, h₁]; rfl) h₃ h₄
    (show μ * τ = μ * σ * σ' by rw [hτ, mul_assoc]) rfl hρ' h₃'' (by rw [h₄, h₃]; rfl) hρ
  have key := open_merge_four (eval_XInv_comp_X (E := E) μ σ (μ * σ) h₁ h₂ rfl)
    (eval_XInv_comp_X (E := E) σ' μ' (σ' * μ') h₃ h₄ rfl) (eval_XInv_comp_X (E := E) (μ * σ)
      (σ' * μ') ρ (show x₂ = x₀ ∘ (μ * σ) by rw [h₂, h₁]; rfl)
      (show x₄ = x₂ ∘ (σ' * μ') by rw [h₄, h₃]; rfl) hρ)
  rw [merge_four e₁ e₂] at key
  have assoc : ∀ {a b : M} {p q r s t u : a ⟶ b} {f : p ⟶ q} {g : q ⟶ r} {h : r ⟶ s} {k : s ⟶ t}
      {l : t ⟶ u} {m : p ⟶ u}, f ≫ g ≫ h ≫ k ≫ l = m → (f ≫ g ≫ h ≫ k) ≫ l = m := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    simpa only [Category.assoc] using h
  exact assoc key

end FourStrings

/-! ### The interchanger -/

/-- `⊗ⁿ⁺ᵏ (x, y) = ⊗ⁿ x ⊗ ⊗ᵏ y`. -/
theorem tensorPow_append (hG : IsGrayMonoid S π ν) {n k : ℕ} {w : Fin (n + k) → M} {x : Fin n → M}
    {y : Fin k → M} (hx : ∀ i, w (Fin.castAdd k i) = x i) (hy : ∀ i, w (Fin.natAdd n i) = y i) :
    tensorPow S U w = S.tensorObj (tensorPow S U x) (tensorPow S U y) := by
  rw [tensorPow_add hG, funext hx, funext hy]

/-- (USS.2) on `β^{σ ⊔ id}`, for a word that is written as a word followed by another. -/
theorem braid_sum_right_heq (E : UnbiasedSemistrictSymmetricMonoidal S π ν) {n k : ℕ}
    (σ : Equiv.Perm (Fin n)) {w : Fin (n + k) → M} {x : Fin n → M} {y : Fin k → M}
    (hx : ∀ i, w (Fin.castAdd k i) = x i) (hy : ∀ i, w (Fin.natAdd n i) = y i) :
    E.braid (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) w ≍
      S.tensorHom (E.braid σ x) (𝟙 (tensorPow S U y)) := by
  obtain rfl : (fun i => w (Fin.castAdd k i)) = x := funext hx
  obtain rfl : (fun i => w (Fin.natAdd n i)) = y := funext hy
  exact E.braid_sum_right σ w

/-- (USS.2) on `β^{id ⊔ σ'}`, for a word that is written as a word followed by another. -/
theorem braid_sum_left_heq (E : UnbiasedSemistrictSymmetricMonoidal S π ν) {n k : ℕ}
    (σ' : Equiv.Perm (Fin k)) {w : Fin (n + k) → M} {x : Fin n → M} {y : Fin k → M}
    (hx : ∀ i, w (Fin.castAdd k i) = x i) (hy : ∀ i, w (Fin.natAdd n i) = y i) :
    E.braid (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) w ≍
      S.tensorHom (𝟙 (tensorPow S U x)) (E.braid σ' y) := by
  obtain rfl : (fun i => w (Fin.castAdd k i)) = x := funext hx
  obtain rfl : (fun i => w (Fin.natAdd n i)) = y := funext hy
  exact E.braid_sum_left σ' w

section Interchanger

variable {n k : ℕ} {σ : Equiv.Perm (Fin n)} {σ' : Equiv.Perm (Fin k)}
  {l r : Equiv.Perm (Fin (n + k))} (hl : l = finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
  (hr : r = finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ'))

include hl hr in
/-- `σ ⊔ id` and `id ⊔ σ'` commute. -/
theorem sum_mul_comm : l * r = r * l := by
  ext i
  subst hl hr
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Equiv.permCongr_apply]

variable {x y y' z : Fin (n + k) → M} (hy : y = x ∘ l) (hz : z = y ∘ r) (hy' : y' = x ∘ r)
  (hz' : z = y' ∘ l)

include hl hr in
/-- The interchanger `φ⊗` of `β^σ ⊗ 1` and `1 ⊗ β^σ'` is a 2-cell between the marked strings
`β^{σ ⊔ id}` and `β^{id ⊔ σ'}` in the two orders. -/
theorem exists_interchanger (E : UnbiasedSemistrictSymmetricMonoidal S π ν) :
    ∃ φ : (UnbiasedWire.comp (.braid l x y hy) (.braid r y z hz) : UnbiasedWire S U _ _).eval E ⟶
        (UnbiasedWire.comp (.braid r x y' hy') (.braid l y' z hz')).eval E,
      φ ≍ (S.tensorNat (idNat (E.braid σ fun i => x (Fin.castAdd k i)))
        (idNat (E.braid σ' fun i => x (Fin.natAdd n i))).symm).hom := by
  have hG := E.isGrayMonoid
  have l₁ (i : Fin n) : l (Fin.castAdd k i) = Fin.castAdd k (σ i) := by
    simp [hl, Equiv.permCongr_apply]
  have l₂ (i : Fin k) : l (Fin.natAdd n i) = Fin.natAdd n i := by
    simp [hl, Equiv.permCongr_apply]
  have r₁ (i : Fin n) : r (Fin.castAdd k i) = Fin.castAdd k i := by
    simp [hr, Equiv.permCongr_apply]
  have r₂ (i : Fin k) : r (Fin.natAdd n i) = Fin.natAdd n (σ' i) := by
    simp [hr, Equiv.permCongr_apply]
  let x₁ : Fin n → M := fun i => x (Fin.castAdd k i)
  let x₂ : Fin k → M := fun i => x (Fin.natAdd n i)
  have y₁ (i : Fin n) : y (Fin.castAdd k i) = x₁ (σ i) := by rw [hy, Function.comp_apply, l₁]
  have y₂ (i : Fin k) : y (Fin.natAdd n i) = x₂ i := by rw [hy, Function.comp_apply, l₂]
  have y₁' (i : Fin n) : y' (Fin.castAdd k i) = x₁ i := by rw [hy', Function.comp_apply, r₁]
  have y₂' (i : Fin k) : y' (Fin.natAdd n i) = x₂ (σ' i) := by rw [hy', Function.comp_apply, r₂]
  have z₁ (i : Fin n) : z (Fin.castAdd k i) = x₁ (σ i) := by rw [hz, Function.comp_apply, r₁, y₁]
  have z₂ (i : Fin k) : z (Fin.natAdd n i) = x₂ (σ' i) := by rw [hz, Function.comp_apply, r₂, y₂]
  have key : ∀ {a b a' b' : M} (_ : a = a') (_ : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'},
      f ≍ f' → g ≍ g' → ∀ η : f' ⟶ g', ∃ θ : f ⟶ g, θ ≍ η := by
    rintro a b _ _ rfl rfl f g _ _ hf hg η
    cases hf; cases hg; exact ⟨η, .rfl⟩
  have ox := tensorPow_append hG (w := x) (x := x₁) (y := x₂) (fun _ => rfl) fun _ => rfl
  have oz := tensorPow_append hG z₁ z₂
  refine key ox oz (comp_heq ox (tensorPow_append hG y₁ y₂) oz
    ((UnbiasedWire.eval_braid_heq E _ _ _ _).trans ?_)
    ((UnbiasedWire.eval_braid_heq E _ _ _ _).trans ?_)) (comp_heq ox (tensorPow_append hG y₁' y₂')
    oz ((UnbiasedWire.eval_braid_heq E _ _ _ _).trans ?_)
    ((UnbiasedWire.eval_braid_heq E _ _ _ _).trans ?_)) _
  · subst hl; exact braid_sum_right_heq E σ (fun _ => rfl) fun _ => rfl
  · subst hr; exact braid_sum_left_heq E σ' y₁ y₂
  · subst hr; exact braid_sum_left_heq E σ' (fun _ => rfl) fun _ => rfl
  · subst hl; exact braid_sum_right_heq E σ y₁' y₂'

/-- The coupon of the interchanger `φ⊗`, at which `β^{σ ⊔ id}` and `β^{id ⊔ σ'}` change places. -/
noncomputable def interchanger : UnbiasedDiagram E (.comp (.braid l x y hy) (.braid r y z hz))
    (.comp (.braid r x y' hy') (.braid l y' z hz')) :=
  .coupon (exists_interchanger hl hr hy hz hy' hz' E).choose

/-- The coupon stands for the interchanger. -/
theorem eval_interchanger_heq :
    (interchanger hl hr hy hz hy' hz' : UnbiasedDiagram E _ _).eval ≍
      (S.tensorNat (idNat (E.braid σ fun i => x (Fin.castAdd k i)))
        (idNat (E.braid σ' fun i => x (Fin.natAdd n i))).symm).hom :=
  (exists_interchanger hl hr hy hz hy' hz' E).choose_spec

/-- The first equation of Figure 2.46, which is (USS.3): `X^{σ ⊔ id, id ⊔ σ'}` is the interchanger
followed by `X^{id ⊔ σ', σ ⊔ id}`. -/
theorem eval_interchanger_comp_X {ρ : Equiv.Perm (Fin (n + k))} (hρ : ρ = l * r) (hρ' : ρ = r * l) :
    (interchanger hl hr hy hz hy' hz' : UnbiasedDiagram E _ _).eval ≫
      (X r l ρ x y' z hy' hz' hρ' : UnbiasedDiagram E _ _).eval =
        (X l r ρ x y z hy hz hρ : UnbiasedDiagram E _ _).eval := by
  have h := eval_interchanger_heq (E := E) hl hr hy hz hy' hz'
  generalize (interchanger hl hr hy hz hy' hz' : UnbiasedDiagram E _ _).eval = φ at h ⊢
  subst hl hr hy' hρ
  have hc : (UnbiasedWire.comp (.braid _ x _ rfl) (.braid _ _ z hz') :
      UnbiasedWire S U _ _).eval E ≍ E.braid (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) x ≫
        E.braid (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
          (x ∘ finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) := by
    subst hz'; rfl
  subst hy hz
  exact (eq_of_heq (E.X_interchange σ σ' x hc φ h
    ((UnbiasedWire.eval_braid_heq E _ _ _ _).trans (congr_arg_heq (E.braid · x) hρ')) _
    (eval_X_heq _ _ _ _ _ _))).symm

end Interchanger

/-! ### Figure 2.49 -/

/-- The two sides of the axiom (SM4), Figure 2.49. A string `β^ρ` is opened into four, in the middle
`β^{σ ⊔ id}` and `β^{id ⊔ σ'}` in either order, and the interchanger `φ⊗` turns one order into the
other. In (SM4) the word has four letters and `β^ρ` shuffles the first two past the last two:
`σ` and `σ'` are exchanges of two letters, and `μ` and `μ'` exchange the second letter with the
third. -/
theorem eval_shuffle {n k : ℕ} {σ : Equiv.Perm (Fin n)} {σ' : Equiv.Perm (Fin k)}
    {l r μ μ' ρ : Equiv.Perm (Fin (n + k))} {x₀ x₁ x₂ x₂' x₃ x₄ : Fin (n + k) → M}
    (hl : l = finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
    (hr : r = finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) (h₁ : x₁ = x₀ ∘ μ) (h₂ : x₂ = x₁ ∘ l)
    (h₃ : x₃ = x₂ ∘ r) (h₂' : x₂' = x₁ ∘ r) (h₃' : x₃ = x₂' ∘ l) (h₄ : x₄ = x₃ ∘ μ')
    (hρ : ρ = μ * l * (r * μ')) (hρ' : ρ = μ * r * (l * μ')) :
    ((openFour h₁ h₂ h₃ h₄ hρ).vcomp (.whiskerRight _ (.whiskerLeft _
      (interchanger hl hr h₂ h₃ h₂' h₃')))).eval (E := E) = (openFour h₁ h₂' h₃' h₄ hρ').eval := by
  have hx₃ : x₃ = x₁ ∘ (l * r) := by rw [h₃, h₂]; rfl
  have hx₃' : x₃ = x₀ ∘ (μ * (l * r)) := by rw [hx₃, h₁]; rfl
  have hρ₀ : ρ = μ * (l * r) * μ' := by rw [hρ]; simp only [mul_assoc]
  have e := eval_openFour (E := E) h₁ h₂ h₃ h₄ hρ rfl hx₃ hx₃' hρ₀
  have e' := eval_openFour (E := E) h₁ h₂' h₃' h₄ hρ' (sum_mul_comm hl hr) hx₃ hx₃' hρ₀
  rw [← eval_interchanger_comp_X hl hr h₂ h₃ h₂' h₃' rfl (sum_mul_comm hl hr), whiskerLeft_comp,
    comp_whiskerRight] at e
  have i₁ := isIso_eval_X (E := E) h₂' h₃' (sum_mul_comm hl hr)
  have i₂ := isIso_eval_X (E := E) h₁ hx₃ rfl
  have i₃ := isIso_eval_X (E := E) hx₃' h₄ hρ₀
  have key : ∀ {a b : M} {t p q s : a ⟶ b} {o : t ⟶ p} {o' : t ⟶ q} {φ : p ⟶ q} {ψ : q ⟶ s}
      {θ : s ⟶ t}, IsIso ψ → IsIso θ → o ≫ (φ ≫ ψ) ≫ θ = 𝟙 t → o' ≫ ψ ≫ θ = 𝟙 t → o ≫ φ = o' := by
    intro _ _ _ _ _ _ _ _ _ ψ θ _ _ h h'
    rw [← cancel_mono (ψ ≫ θ), h', ← h]
    simp only [Category.assoc]
  have wl : ∀ {a b c : M} {f : a ⟶ b} {g h : b ⟶ c} {η : g ⟶ h}, IsIso η → IsIso (f ◁ η) :=
    fun _ => inferInstance
  have wr : ∀ {a b c : M} {f g : a ⟶ b} {h : b ⟶ c} {η : f ⟶ g}, IsIso η → IsIso (η ▷ h) :=
    fun _ => inferInstance
  exact key (wr (wl i₁)) (IsIso.comp_isIso' (wr i₂) i₃) e e'

/-! ### Figure 2.43 -/

/-- A diagram of the kind of Figure 2.43. The strings `β^e`, `β^γ`, `⊗f₁`, `f₂`, `f₃`, `β^ρ` and
`β^{ρ'}` enter at the top, in this order. The first ends at `(X^e)⁻¹`. The string `⊗f₁` passes `β^γ`
and ends at the coupon `ϕ'`, where `f₄` and `f₅` begin. The strings `f₂` and `f₃` end at the coupon
`ϕ`, where a string `β^{σ ⊔ id}` begins. The last two are joined by `X^{ρ,ρ'}` and opened again into
`β^{id ⊔ σ'}` and `β^τ`, and at the interchanger `φ⊗` the former changes places with the string that
begins at `ϕ`. -/
noncomputable def typical {n k : ℕ} {σ : Equiv.Perm (Fin n)} {σ' : Equiv.Perm (Fin k)}
    {γ l r ρ ρ' τ : Equiv.Perm (Fin (n + k))} {x y w w' w₁ w₂ t : Fin (n + k) → M}
    {b c : Σ n, Fin n → M} (hl : l = finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
    (hr : r = finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) (hτ : ρ * ρ' = r * τ)
    (hw : w = (y ∘ γ) ∘ l) (hw' : w' = w ∘ ρ) (ht : t = w' ∘ ρ') (hw₁ : w₁ = w ∘ r)
    (ht' : t = w₁ ∘ τ) (hw₂ : w₂ = (y ∘ γ) ∘ r) (hw₁' : w₁ = w₂ ∘ l) (f₁ : ∀ i, x i ⟶ y i)
    (f₂ : tensorPow S U (y ∘ γ) ⟶ tensorPow S U b.2) (f₃ : tensorPow S U b.2 ⟶ tensorPow S U w)
    (f₄ : tensorPow S U x ⟶ tensorPow S U c.2) (f₅ : tensorPow S U c.2 ⟶ tensorPow S U y)
    (ϕ : f₂ ≫ f₃ ⟶ (UnbiasedWire.braid l (y ∘ γ) w hw).eval E)
    (ϕ' : tensorPowHom S U f₁ ⟶ f₄ ≫ f₅) :
    UnbiasedDiagram E
      (.comp (.braid 1 x x rfl) (.comp (.comp (.braid γ x _ rfl)
          (.arc (a := ⟨_, x ∘ γ⟩) (b := ⟨_, y ∘ γ⟩) (tensorPowHom S U fun i => f₁ (γ i))))
        (.comp (.comp (.arc (a := ⟨_, y ∘ γ⟩) (b := b) f₂) (.arc (b := ⟨_, w⟩) f₃))
          (.comp (.braid ρ w w' hw') (.braid ρ' w' t ht)))))
      (.comp (.id ⟨_, x⟩) (.comp
        (.comp (.comp (.arc (a := ⟨_, x⟩) (b := c) f₄) (.arc (b := ⟨_, y⟩) f₅)) (.braid γ y _ rfl))
        (.comp (.comp (.braid r (y ∘ γ) w₂ hw₂) (.braid l w₂ w₁ hw₁')) (.braid τ w₁ t ht')))) :=
  .vcomp (.whiskerRight _ (.XeInv 1 x rfl)) <| .whiskerLeft _ <|
  .vcomp (.whiskerRight _ (.vcomp (.braidNatInv γ f₁ (fun i => f₁ (γ i)) rfl rfl fun _ => .rfl)
    (.whiskerRight (p' := .comp (.arc (a := ⟨_, x⟩) (b := c) f₄) (.arc (b := ⟨_, y⟩) f₅)) _
      (.coupon ϕ')))) <|
  .whiskerLeft _ <|
  .vcomp (.whiskerRight (p' := .braid l (y ∘ γ) w hw) _ (.coupon ϕ)) <|
  .vcomp (.whiskerLeft _ (.vcomp (.X ρ ρ' (ρ * ρ') w w' t hw' ht rfl)
    (.XInv r τ _ w w₁ t hw₁ ht' hτ))) <|
  .vcomp (.coupon (α_ _ _ _).inv) (.whiskerRight _ (interchanger hl hr hw hw₁ hw₂ hw₁'))

end RefinedNotions.StringDiagram
