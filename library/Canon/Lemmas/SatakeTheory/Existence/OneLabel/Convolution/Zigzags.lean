import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Roofs

/-!
# Products on the two ends of a zigzag

Two roofs with a common foot make a zigzag between the two other feet.  Products of objects on its
two ends are linked if both agree with one product on the common foot.  Where the pullbacks to the
two roofs are bijective on maps, each product on the right end is linked to exactly one on the left
end, and associativity on the right gives it on the left.

## Main definitions and results

* `SatakeTheory.Zigzag`, `SatakeTheory.Zigzag.Link`: zigzags, and objects on their ends that agree.
* `SatakeTheory.Zigzag.Linked`: products that are linked.
* `SatakeTheory.Zigzag.exists_addMonoidHom_linked`, `SatakeTheory.Zigzag.Linked.unique`: existence and
  uniqueness.
* `SatakeTheory.Zigzag.assoc_of_linked`: associativity.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace SatakeTheory

variable {ℬ : Type u₁} [Category.{v₁} ℬ]

/-- Two roofs with a common foot. -/
structure Zigzag (S T : ℬ) where
  /-- The left roof. -/
  top : ℬ
  /-- The common foot. -/
  mid : ℬ
  /-- The right roof. -/
  top' : ℬ
  /-- The map to the left end. -/
  fst : top ⟶ S
  /-- The map of the left roof to the common foot. -/
  snd : top ⟶ mid
  /-- The map of the right roof to the common foot. -/
  fst' : top' ⟶ mid
  /-- The map to the right end. -/
  snd' : top' ⟶ T

namespace Zigzag

variable {S T S' T' S₁ T₁ S₂ T₂ S₃ T₃ : ℬ}

/-- The left roof of a zigzag. -/
@[reducible] def first (Z : Zigzag S T) : Roof ℬ := ⟨Z.top, S, Z.mid, Z.fst, Z.snd⟩

/-- The right roof of a zigzag. -/
@[reducible] def second (Z : Zigzag S T) : Roof ℬ := ⟨Z.top', Z.mid, T, Z.fst', Z.snd'⟩

/-- Maps of zigzags over maps of their ends. -/
structure Hom (Z : Zigzag S T) (W : Zigzag S₁ T₁) (s : S ⟶ S₁) (t : T ⟶ T₁) where
  /-- On the left roofs. -/
  top : Z.top ⟶ W.top
  /-- On the common feet. -/
  mid : Z.mid ⟶ W.mid
  /-- On the right roofs. -/
  top' : Z.top' ⟶ W.top'
  fst : Z.fst ≫ s = top ≫ W.fst
  snd : Z.snd ≫ mid = top ≫ W.snd
  fst' : Z.fst' ≫ mid = top' ≫ W.fst'
  snd' : Z.snd' ≫ t = top' ≫ W.snd'

variable {Z : Zigzag S T} {Z' : Zigzag S' T'} {W₁ : Zigzag S₁ T₁} {W₂ : Zigzag S₂ T₂}
  {W₃ : Zigzag S₃ T₃} {s₁ : S ⟶ S₁} {t₁ : T ⟶ T₁} {s₂ : S ⟶ S₂} {t₂ : T ⟶ T₂} {s₃ : S ⟶ S₃}
  {t₃ : T ⟶ T₃}

/-- The map of the left roofs. -/
@[reducible] def Hom.first (f : Hom Z W₁ s₁ t₁) : Z.first ⟶ W₁.first :=
  ⟨f.top, s₁, f.mid, f.fst, f.snd⟩

/-- The map of the right roofs. -/
@[reducible] def Hom.second (f : Hom Z W₁ s₁ t₁) : Z.second ⟶ W₁.second :=
  ⟨f.top', f.mid, t₁, f.fst', f.snd'⟩

/-- A map of zigzags is a composite of two. -/
structure IsComp {s : S' ⟶ S} {t : T' ⟶ T} {s' : S' ⟶ S₁} {t' : T' ⟶ T₁} (g : Hom Z' Z s t)
    (f : Hom Z W₁ s₁ t₁) (h : Hom Z' W₁ s' t') : Prop where
  first : g.first ≫ f.first = h.first
  second : g.second ≫ f.second = h.second

variable {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  (pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X)

/-- Objects on the ends of a zigzag that agree with one on the common foot. -/
structure Link (Z : Zigzag S T) (A : 𝒞 S) (B : 𝒞 T) where
  /-- The object on the common foot. -/
  mid : 𝒞 Z.mid
  /-- The objects agree on the left roof. -/
  iso : (pull Z.fst).obj A ≅ (pull Z.snd).obj mid
  /-- The objects agree on the right roof. -/
  iso' : (pull Z.fst').obj mid ≅ (pull Z.snd').obj B

namespace Link

variable {pull} {A : 𝒞 S} {B : 𝒞 T}

/-- The objects on the left roof. -/
@[reducible] def first (X : Link pull Z A B) : Z.first.Objects pull := ⟨A, X.mid, X.iso⟩

/-- The objects on the right roof. -/
@[reducible] def second (X : Link pull Z A B) : Z.second.Objects pull := ⟨X.mid, B, X.iso'⟩

/-- Maps of the objects on the ends that agree with one on the common foot. -/
structure Map {A' : 𝒞 S} {B' : 𝒞 T} (X : Link pull Z A B) (X' : Link pull Z A' B') (a : A ⟶ A')
    (b : B ⟶ B') where
  /-- On the common foot. -/
  mid : X.mid ⟶ X'.mid
  w : (pull Z.fst).map a ≫ X'.iso.hom = X.iso.hom ≫ (pull Z.snd).map mid
  w' : (pull Z.fst').map mid ≫ X'.iso'.hom = X.iso'.hom ≫ (pull Z.snd').map b

end Link

variable {pull} [∀ X, MonoidalCategory (𝒞 X)] [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal]
  (κ : PullbackComp pull)

section Product

variable {A₁ A₁' : 𝒞 S₁} {A₂ A₂' : 𝒞 S₂} {A₃ A₃' : 𝒞 S₃} {B₁ B₁' : 𝒞 T₁} {B₂ B₂' : 𝒞 T₂}
  {B₃ B₃' : 𝒞 T₃} (X₁ : Link pull W₁ A₁ B₁) (X₂ : Link pull W₂ A₂ B₂) (X₃ : Link pull W₃ A₃ B₃)
  (f₁ : Hom Z W₁ s₁ t₁) (f₂ : Hom Z W₂ s₂ t₂) (f₃ : Hom Z W₃ s₃ t₃)

/-- Products on the ends of a zigzag that agree with one on the common foot. -/
def Linked (x : (pull s₁).obj A₁ ⊗ (pull s₂).obj A₂ ⟶ (pull s₃).obj A₃)
    (z : (pull t₁).obj B₁ ⊗ (pull t₂).obj B₂ ⟶ (pull t₃).obj B₃) : Prop :=
  ∃ y : (pull f₁.mid).obj X₁.mid ⊗ (pull f₂.mid).obj X₂.mid ⟶ (pull f₃.mid).obj X₃.mid,
    Roof.Agree κ (X₁ := X₁.first) (X₂ := X₂.first) (X₃ := X₃.first) f₁.first f₂.first f₃.first x y ∧
    Roof.Agree κ (X₁ := X₁.second) (X₂ := X₂.second) (X₃ := X₃.second)
      f₁.second f₂.second f₃.second y z

variable {κ X₁ X₂ X₃ f₁ f₂ f₃} {x : (pull s₁).obj A₁ ⊗ (pull s₂).obj A₂ ⟶ (pull s₃).obj A₃}
    {z : (pull t₁).obj B₁ ⊗ (pull t₂).obj B₂ ⟶ (pull t₃).obj B₃}

/-- Linked products on a zigzag above. -/
theorem Linked.pullMul (h : Linked κ X₁ X₂ X₃ f₁ f₂ f₃ x z) {s : S' ⟶ S} {t : T' ⟶ T}
    {g : Hom Z' Z s t} {s₁' : S' ⟶ S₁} {t₁' : T' ⟶ T₁} {s₂' : S' ⟶ S₂} {t₂' : T' ⟶ T₂}
    {s₃' : S' ⟶ S₃} {t₃' : T' ⟶ T₃} {g₁ : Hom Z' W₁ s₁' t₁'} {g₂ : Hom Z' W₂ s₂' t₂'}
    {g₃ : Hom Z' W₃ s₃' t₃'} (e₁ : IsComp g f₁ g₁) (e₂ : IsComp g f₂ g₂) (e₃ : IsComp g f₃ g₃) :
    Linked κ X₁ X₂ X₃ g₁ g₂ g₃
      (κ.pullMul (congrArg Roof.Hom.left e₁.first) (congrArg Roof.Hom.left e₂.first)
        (congrArg Roof.Hom.left e₃.first) x)
      (κ.pullMul (congrArg Roof.Hom.right e₁.second) (congrArg Roof.Hom.right e₂.second)
        (congrArg Roof.Hom.right e₃.second) z) := by
  obtain ⟨y, h, h'⟩ := h
  exact ⟨_, h.pullMul e₁.first e₂.first e₃.first, h'.pullMul e₁.second e₂.second e₃.second⟩

/-- Maps of the objects keep linked products. -/
theorem Linked.comp_map (h : Linked κ X₁ X₂ X₃ f₁ f₂ f₃ x z) {X₁' : Link pull W₁ A₁' B₁'}
    {X₂' : Link pull W₂ A₂' B₂'} {X₃' : Link pull W₃ A₃' B₃'} {a₁ : A₁' ⟶ A₁} {b₁ : B₁' ⟶ B₁}
    {a₂ : A₂' ⟶ A₂} {b₂ : B₂' ⟶ B₂} {a₃ : A₃ ⟶ A₃'} {b₃ : B₃ ⟶ B₃'} (m₁ : X₁'.Map X₁ a₁ b₁)
    (m₂ : X₂'.Map X₂ a₂ b₂) (m₃ : X₃.Map X₃' a₃ b₃) : Linked κ X₁' X₂' X₃' f₁ f₂ f₃
      (((pull s₁).map a₁ ⊗ₘ (pull s₂).map a₂) ≫ x ≫ (pull s₃).map a₃)
      (((pull t₁).map b₁ ⊗ₘ (pull t₂).map b₂) ≫ z ≫ (pull t₃).map b₃) := by
  obtain ⟨y, h, h'⟩ := h
  exact ⟨_, h.comp_map (X₁' := X₁'.first) (X₂' := X₂'.first) (X₃' := X₃'.first)
      ⟨a₁, m₁.mid, m₁.w⟩ ⟨a₂, m₂.mid, m₂.w⟩ ⟨a₃, m₃.mid, m₃.w⟩,
    h'.comp_map (X₁' := X₁'.second) (X₂' := X₂'.second) (X₃' := X₃'.second)
      ⟨m₁.mid, b₁, m₁.w'⟩ ⟨m₂.mid, b₂, m₂.w'⟩ ⟨m₃.mid, b₃, m₃.w'⟩⟩

/-- A map of the values keeps linked products. -/
theorem Linked.comp_last (h : Linked κ X₁ X₂ X₃ f₁ f₂ f₃ x z) {X₃' : Link pull W₃ A₃' B₃'}
    {a₃ : A₃ ⟶ A₃'} {b₃ : B₃ ⟶ B₃'} (m₃ : X₃.Map X₃' a₃ b₃) :
    Linked κ X₁ X₂ X₃' f₁ f₂ f₃ (x ≫ (pull s₃).map a₃) (z ≫ (pull t₃).map b₃) := by
  have i {S₀ T₀ : ℬ} {W₀ : Zigzag S₀ T₀} {A₀ : 𝒞 S₀} {B₀ : 𝒞 T₀} (X₀ : Link pull W₀ A₀ B₀) :
      X₀.Map X₀ (𝟙 A₀) (𝟙 B₀) := ⟨𝟙 _, by simp, by simp⟩
  simpa using h.comp_map (i X₁) (i X₂) m₃

section Bijective

variable (hZ : Function.Bijective ((pull Z.fst).map :
    ((pull s₁).obj A₁ ⊗ (pull s₂).obj A₂ ⟶ (pull s₃).obj A₃) → _))
  (hZ' : Function.Bijective ((pull Z.fst').map : ((pull f₁.mid).obj X₁.mid ⊗
    (pull f₂.mid).obj X₂.mid ⟶ (pull f₃.mid).obj X₃.mid) → _))

include hZ hZ'

/-- Products on the right end determine those on the left end. -/
theorem Linked.unique (h : Linked κ X₁ X₂ X₃ f₁ f₂ f₃ x z)
    {x' : (pull s₁).obj A₁ ⊗ (pull s₂).obj A₂ ⟶ (pull s₃).obj A₃}
    (h' : Linked κ X₁ X₂ X₃ f₁ f₂ f₃ x' z) : x = x' := by
  obtain ⟨y, hx, hy⟩ := h
  obtain ⟨y', hx', hy'⟩ := h'
  obtain rfl := (Roof.existsUnique_agree (X₁ := X₁.second) (X₂ := X₂.second) (X₃ := X₃.second)
    (f₁ := f₁.second) (f₂ := f₂.second) (f₃ := f₃.second) hZ' z).unique hy hy'
  exact (Roof.existsUnique_agree (X₁ := X₁.first) (X₂ := X₂.first) (X₃ := X₃.first)
    (f₁ := f₁.first) (f₂ := f₂.first) (f₃ := f₃.first) hZ y).unique hx hx'

variable [∀ X, Preadditive (𝒞 X)] [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Additive]

variable (κ) in
/-- **Additive families of products on the right end give families on the left end.** -/
theorem exists_addMonoidHom_linked {V : Type*} [AddCommGroup V]
    (φ : V →+ ((pull t₁).obj B₁ ⊗ (pull t₂).obj B₂ ⟶ (pull t₃).obj B₃)) :
    ∃ ψ : V →+ ((pull s₁).obj A₁ ⊗ (pull s₂).obj A₂ ⟶ (pull s₃).obj A₃),
      ∀ v, Linked κ X₁ X₂ X₃ f₁ f₂ f₃ (ψ v) (φ v) := by
  obtain ⟨χ, hχ⟩ := Roof.exists_addMonoidHom_agree (κ := κ) (X₁ := X₁.second) (X₂ := X₂.second)
    (X₃ := X₃.second) (f₁ := f₁.second) (f₂ := f₂.second) (f₃ := f₃.second) hZ' φ
  obtain ⟨ψ, hψ⟩ := Roof.exists_addMonoidHom_agree (κ := κ) (X₁ := X₁.first) (X₂ := X₂.first)
    (X₃ := X₃.first) (f₁ := f₁.first) (f₂ := f₂.first) (f₃ := f₃.first) hZ χ
  exact ⟨ψ, fun v => ⟨_, hψ v, hχ v⟩⟩

end Bijective

variable [∀ X, Preadditive (𝒞 X)] [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Additive]

/-- A product that is linked to zero is zero if pullback to some space over both roofs is injective
on maps. -/
theorem Linked.eq_zero (h : Linked κ X₁ X₂ X₃ f₁ f₂ f₃ 0 z) {V : ℬ} {v : V ⟶ Z.top}
    {v' : V ⟶ Z.top'} (e : v ≫ Z.snd = v' ≫ Z.fst')
    (hV : Function.Injective ((pull (v' ≫ Z.snd')).map :
      ((pull t₁).obj B₁ ⊗ (pull t₂).obj B₂ ⟶ (pull t₃).obj B₃) → _)) : z = 0 := by
  obtain ⟨y, h₁, h₂⟩ := h
  have h₁ : _ ≫ _ = _ ≫ _ := h₁
  have h₂ : _ ≫ _ = _ ≫ _ := h₂
  have hy : κ.pullMul f₁.snd f₂.snd f₃.snd y = 0 := by
    rw [κ.pullMul_zero, zero_comp, eq_comm, ← comp_zero, cancel_epi] at h₁
    exact h₁
  have r {S₀ T₀ : ℬ} {W₀ : Zigzag S₀ T₀} {s₀ : S ⟶ S₀} {t₀ : T ⟶ T₀} (f₀ : Hom Z W₀ s₀ t₀) :
      v ≫ f₀.top ≫ W₀.snd = v' ≫ f₀.top' ≫ W₀.fst' := by
    rw [← f₀.snd, ← f₀.fst', reassoc_of% e]
  have hy' : κ.pullMul (φ := v') rfl rfl rfl (κ.pullMul f₁.fst' f₂.fst' f₃.fst' y) = 0 := by
    rw [κ.pullMul_square _ _ _ _ _ _ f₁.snd f₂.snd f₃.snd (r f₁) (r f₂) (r f₃) e.symm, hy,
      κ.pullMul_zero]
  have hz : κ.pullMul (φ := v') rfl rfl rfl (κ.pullMul f₁.snd' f₂.snd' f₃.snd' z) = 0 := by
    have h₃ := congrArg (κ.pullMul (φ := v') rfl rfl rfl) h₂
    rw [κ.pullMul_comp rfl rfl rfl, κ.tensor_comp_pullMul rfl rfl rfl, hy', zero_comp, eq_comm,
      ← comp_zero, cancel_epi] at h₃
    exact h₃
  rw [κ.pullMul_pullMul _ _ _ _ _ _ rfl (by simp [f₁.snd']) (by simp [f₂.snd'])
    (by simp [f₃.snd'])] at hz
  exact κ.injective_pullMul _ _ _ hV (hz.trans (κ.pullMul_zero _ _ _).symm)

end Product

section Triple

variable [∀ X, Preadditive (𝒞 X)] [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Additive]
  {S₄ T₄ S₁₂ T₁₂ S₂₃ T₂₃ : ℬ} {W₄ : Zigzag S₄ T₄} {W₁₂ : Zigzag S₁₂ T₁₂} {W₂₃ : Zigzag S₂₃ T₂₃}
  {s₄ : S ⟶ S₄} {t₄ : T ⟶ T₄} {s₁₂ : S ⟶ S₁₂} {t₁₂ : T ⟶ T₁₂} {s₂₃ : S ⟶ S₂₃} {t₂₃ : T ⟶ T₂₃}
  {A₁ : 𝒞 S₁} {A₂ : 𝒞 S₂} {A₃ : 𝒞 S₃} {A₄ : 𝒞 S₄} {B₁ : 𝒞 T₁} {B₂ : 𝒞 T₂} {B₃ : 𝒞 T₃}
  {B₄ : 𝒞 T₄} {J J' : Type*} [Fintype J] [Fintype J'] {A₁₂ : J → 𝒞 S₁₂} {B₁₂ : J → 𝒞 T₁₂}
  {A₂₃ : J' → 𝒞 S₂₃} {B₂₃ : J' → 𝒞 T₂₃} {κ} {X₁ : Link pull W₁ A₁ B₁} {X₂ : Link pull W₂ A₂ B₂}
  {X₃ : Link pull W₃ A₃ B₃} {X₄ : Link pull W₄ A₄ B₄}
  {X₁₂ : ∀ j, Link pull W₁₂ (A₁₂ j) (B₁₂ j)} {X₂₃ : ∀ j, Link pull W₂₃ (A₂₃ j) (B₂₃ j)}
  {f₁ : Hom Z W₁ s₁ t₁} {f₂ : Hom Z W₂ s₂ t₂} {f₃ : Hom Z W₃ s₃ t₃} {f₄ : Hom Z W₄ s₄ t₄}
  {f₁₂ : Hom Z W₁₂ s₁₂ t₁₂} {f₂₃ : Hom Z W₂₃ s₂₃ t₂₃}

/-- **Associativity on the right end gives it on the left end**, where pullback to the roofs is
injective on maps. -/
theorem assoc_of_linked {x : ∀ j, (pull s₁).obj A₁ ⊗ (pull s₂).obj A₂ ⟶ (pull s₁₂).obj (A₁₂ j)}
    {z : ∀ j, (pull t₁).obj B₁ ⊗ (pull t₂).obj B₂ ⟶ (pull t₁₂).obj (B₁₂ j)}
    {x' : ∀ j, (pull s₁₂).obj (A₁₂ j) ⊗ (pull s₃).obj A₃ ⟶ (pull s₄).obj A₄}
    {z' : ∀ j, (pull t₁₂).obj (B₁₂ j) ⊗ (pull t₃).obj B₃ ⟶ (pull t₄).obj B₄}
    {u : ∀ j, (pull s₂).obj A₂ ⊗ (pull s₃).obj A₃ ⟶ (pull s₂₃).obj (A₂₃ j)}
    {v : ∀ j, (pull t₂).obj B₂ ⊗ (pull t₃).obj B₃ ⟶ (pull t₂₃).obj (B₂₃ j)}
    {u' : ∀ j, (pull s₁).obj A₁ ⊗ (pull s₂₃).obj (A₂₃ j) ⟶ (pull s₄).obj A₄}
    {v' : ∀ j, (pull t₁).obj B₁ ⊗ (pull t₂₃).obj (B₂₃ j) ⟶ (pull t₄).obj B₄}
    (hx : ∀ j, Linked κ X₁ X₂ (X₁₂ j) f₁ f₂ f₁₂ (x j) (z j))
    (hx' : ∀ j, Linked κ (X₁₂ j) X₃ X₄ f₁₂ f₃ f₄ (x' j) (z' j))
    (hu : ∀ j, Linked κ X₂ X₃ (X₂₃ j) f₂ f₃ f₂₃ (u j) (v j))
    (hu' : ∀ j, Linked κ X₁ (X₂₃ j) X₄ f₁ f₂₃ f₄ (u' j) (v' j))
    (hZ : Function.Injective ((pull Z.fst).map : (((pull s₁).obj A₁ ⊗ (pull s₂).obj A₂) ⊗
      (pull s₃).obj A₃ ⟶ (pull s₄).obj A₄) → _))
    (hZ' : Function.Injective ((pull Z.fst').map : (((pull f₁.mid).obj X₁.mid ⊗
      (pull f₂.mid).obj X₂.mid) ⊗ (pull f₃.mid).obj X₃.mid ⟶ (pull f₄.mid).obj X₄.mid) → _))
    (h : ∑ j, z j ▷ _ ≫ z' j = ∑ j, (α_ _ _ _).hom ≫ _ ◁ v j ≫ v' j) :
    ∑ j, x j ▷ _ ≫ x' j = ∑ j, (α_ _ _ _).hom ≫ _ ◁ u j ≫ u' j := by
  choose y hy₁ hy₂ using hx
  choose y' hy₁' hy₂' using hx'
  choose r hr₁ hr₂ using hu
  choose r' hr₁' hr₂' using hu'
  exact Roof.assoc_of_agree (X₁ := X₁.first) (X₂ := X₂.first) (X₃ := X₃.first) (X₄ := X₄.first)
    (X₁₂ := fun j => (X₁₂ j).first) (X₂₃ := fun j => (X₂₃ j).first) hy₁ hy₁' hr₁ hr₁' hZ
    (Roof.assoc_of_agree (X₁ := X₁.second) (X₂ := X₂.second) (X₃ := X₃.second) (X₄ := X₄.second)
      (X₁₂ := fun j => (X₁₂ j).second) (X₂₃ := fun j => (X₂₃ j).second) hy₂ hy₂' hr₂ hr₂' hZ' h)

end Triple

end Zigzag

end SatakeTheory

end
