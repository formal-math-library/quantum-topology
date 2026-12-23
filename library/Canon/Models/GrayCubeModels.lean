import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory
import Mathlib.LinearAlgebra.Multilinear.Basic


noncomputable section

namespace GrayCubeModels

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod


structure EndB (k : Type) : Type

structure EndHom (k : Type) : Type where
  toFun : Bool → Bool

section
variable (k : Type) [Field k]

scoped instance endHomCategory : Category (EndHom k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp a b := (a * b : k)
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

@[scoped simp] theorem end_comp_eq {X Y Z : EndHom k} (a : X ⟶ Y) (b : Y ⟶ Z) :
    a ≫ b = (a * b : k) := rfl

@[scoped simp] theorem end_id_eq (X : EndHom k) : 𝟙 X = (1 : k) := rfl

scoped instance endBicategory : Bicategory (EndB k) where
  Hom _ _ := EndHom k
  id _ := ⟨id⟩
  comp f g := ⟨g.toFun ∘ f.toFun⟩
  homCategory _ _ := endHomCategory k
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; simp
  comp_whiskerLeft := by intros; simp
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; simp
  whiskerRight_comp := by intros; simp
  whisker_assoc := by intros; simp
  whisker_exchange := by intros; simp [mul_comm]
  pentagon := by intros; simp
  triangle := by intros; simp

scoped instance endStrict : Strict (EndB k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

scoped instance endPreadditive (f g : EndB k) : Preadditive (f ⟶ g) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ _ _ _ := add_mul _ _ _
  comp_add _ _ _ _ _ _ := mul_add _ _ _

scoped instance endLinear (f g : EndB k) : Linear k (f ⟶ g) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ _ _ _ := mul_assoc _ _ _
  comp_smul _ _ _ _ _ _ := mul_left_comm _ _ _

@[scoped simp] theorem end_comp_eq' {a b : EndB k} {X Y Z : a ⟶ b} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    φ ≫ ψ = (φ * ψ : k) := rfl

@[scoped simp] theorem end_id_eq' {a b : EndB k} (X : a ⟶ b) : 𝟙 X = (1 : k) := rfl

@[scoped simp] theorem end_whiskerLeft {a b c : EndB k} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) : f ◁ η = η := rfl

@[scoped simp] theorem end_whiskerRight {a b c : EndB k} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) : η ▷ h = η := rfl

@[scoped simp] theorem end_associator_hom {a b c d : EndB k} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : (α_ f g h).hom = (1 : k) := rfl

@[scoped simp] theorem end_associator_inv {a b c d : EndB k} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : (α_ f g h).inv = (1 : k) := rfl

@[scoped simp] theorem end_leftUnitor_hom {a b : EndB k} (f : a ⟶ b) :
    (λ_ f).hom = (1 : k) := rfl

@[scoped simp] theorem end_leftUnitor_inv {a b : EndB k} (f : a ⟶ b) :
    (λ_ f).inv = (1 : k) := rfl

@[scoped simp] theorem end_rightUnitor_hom {a b : EndB k} (f : a ⟶ b) :
    (ρ_ f).hom = (1 : k) := rfl

@[scoped simp] theorem end_rightUnitor_inv {a b : EndB k} (f : a ⟶ b) :
    (ρ_ f).inv = (1 : k) := rfl

@[scoped simp] theorem end_eqToHom {a b : EndB k} {X Y : a ⟶ b} (h : X = Y) :
    eqToHom h = (1 : k) := by
  cases h; rfl

def oneIso {a b : EndB k} (X Y : a ⟶ b) : X ≅ Y where
  hom := (1 : k)
  inv := (1 : k)
  hom_inv_id := mul_one (1 : k)
  inv_hom_id := mul_one (1 : k)

@[scoped simp] theorem oneIso_hom {a b : EndB k} (X Y : a ⟶ b) :
    (oneIso k X Y).hom = (1 : k) := rfl

@[scoped simp] theorem oneIso_inv {a b : EndB k} (X Y : a ⟶ b) :
    (oneIso k X Y).inv = (1 : k) := rfl

def endMul : EndB k × EndB k ⥤ᵖ EndB k where
  obj _ := ⟨⟩
  map f := (⟨f.2.toFun ∘ f.1.toFun⟩ : EndHom k)
  map₂ η := (η.1 * η.2 : k)
  mapId _ := oneIso k _ _
  mapComp _ _ := oneIso k _ _
  map₂_id := by intros; exact mul_one _
  map₂_comp := by intros; exact mul_mul_mul_comm _ _ _ _
  map₂_whisker_left := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_whisker_right := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_associator := by intros; simp
  map₂_left_unitor := by intros; simp
  map₂_right_unitor := by intros; simp

end

theorem pseudofunctor_ext_of_heq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : B ⥤ᵖ C} (h : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hId : ∀ a, HEq (F.mapId a) (G.mapId a))
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  obtain ⟨F, Fid, Fcomp⟩ := F
  obtain ⟨G, Gid, Gcomp⟩ := G
  subst h
  have e₁ : @Fid = @Gid := funext fun a => eq_of_heq (hId a)
  have e₂ : @Fcomp = @Gcomp := by
    funext a b c f g
    exact eq_of_heq (hComp f g)
  subst e₁ e₂
  rfl

theorem end_iso_heq {k : Type} [Field k] {a b : EndB k} {X X' Y Y' : a ⟶ b} (hX : X = X')
    (hY : Y = Y') (e : X ≅ Y) (e' : X' ≅ Y') (h : (e.hom : k) = e'.hom) : HEq e e' := by
  subst hX hY
  exact heq_of_eq (Iso.ext h)

theorem mul_eq_one' {k : Type} [Field k] {a b : k} (ha : a = 1) (hb : b = 1) : a * b = 1 := by
  rw [ha, hb, mul_one]

theorem eq_one_one (k : Type) [Field k] (a b : k) (ha : a = 1) (hb : b = 1) : a = b :=
  ha.trans hb.symm

theorem end_pf_eq {k : Type} [Field k] {B : Type*} [Bicategory B] (F G : B ⥤ᵖ EndB k)
    (h₁ : ∀ {a b : B} (f : a ⟶ b), F.map f = G.map f)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : k) = G.map₂ η)
    (hId : ∀ a, ((F.mapId a).hom : k) = (G.mapId a).hom)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : k) = (G.mapComp f g).hom) : F = G := by
  have hP : F.toPrelaxFunctor = G.toPrelaxFunctor := by
    rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, _, _⟩
    rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, _, _⟩
    have h0 : Fo = Go := funext fun _ => rfl
    subst h0
    have h1' : @Fm = @Gm := by funext a b f; exact h₁ f
    subst h1'
    have h3 : @Fm₂ = @Gm₂ := by funext a b f g η; exact h₂ η
    subst h3
    rfl
  exact pseudofunctor_ext_of_heq hP
    (fun a => end_iso_heq (h₁ (𝟙 a)) rfl _ _ (hId a))
    (fun f g => end_iso_heq (h₁ (f ≫ g)) (by rw [h₁ f, h₁ g]) _ _ (hComp f g))


section
variable (k : Type) [Field k]

abbrev endGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := EndB k
  id _ := ⟨⟩
  comp _ _ _ := endMul k
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  id_comp _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => one_mul _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
  comp_id _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => mul_one _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
  assoc _ _ _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => mul_assoc _ _ _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_))
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_))

end

abbrev endGrayQ : GrayCategory.{0, 0, 0, 0} := endGray ℚ

def notCell : (⟨⟩ : EndB ℚ) ⟶ ⟨⟩ := ⟨not⟩

def trueCell : (⟨⟩ : EndB ℚ) ⟶ ⟨⟩ := ⟨fun _ => true⟩

def cubeNotTrue : CategoryTheory.GrayCategory.Cube endGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := notCell
  top := trueCell

theorem cubeNotTrue_bottom_ne_top :
    (cubeNotTrue.bottom : EndHom ℚ).toFun ≠ (cubeNotTrue.top : EndHom ℚ).toFun :=
  fun h => by simpa [cubeNotTrue, notCell, trueCell] using congrFun h true

theorem prod_insert_reindex {n m len : ℕ} (i : ℕ) (hi : i < n)
    (hlen : len = i + m + (n - (i + 1)))
    (φ : Fin len → ℚ) (χ : Fin m → ℚ) (ψ : Fin n → ℚ) (c : ℚ)
    (hχ : ∀ (a : Fin len) (b : Fin m), (a : ℕ) = i + b → φ a = χ b)
    (hψ : ∀ (a : Fin n) (a' : Fin len), (a : ℕ) < i → (a' : ℕ) = a → φ a' = ψ a)
    (hψ' : ∀ (a : Fin n) (a' : Fin len), i < (a : ℕ) → (a' : ℕ) + 1 = a + m → φ a' = ψ a)
    (hψi : ψ ⟨i, hi⟩ = c * ∏ b, χ b) :
    c * ∏ a, φ a = ∏ a, ψ a := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 1 + r := ⟨n - (i + 1), by omega⟩
  have hlen' : len = i + m + r := by omega
  subst hlen'
  set F : ℕ → ℚ := fun a => if h : a < i + m + r then φ ⟨a, h⟩ else 1 with hF
  set X : ℕ → ℚ := fun a => if h : a < m then χ ⟨a, h⟩ else 1 with hX
  set P : ℕ → ℚ := fun a => if h : a < i + 1 + r then ψ ⟨a, h⟩ else 1 with hP
  have eφ : ∏ a, φ a = ∏ a ∈ Finset.range (i + m + r), F a := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun a _ => by simp [F, a.2]
  have eχ : ∏ b, χ b = ∏ a ∈ Finset.range m, X a := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun a _ => by simp [X, a.2]
  have eψ : ∏ a, ψ a = ∏ a ∈ Finset.range (i + 1 + r), P a := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun a _ => by simp [P, a.2]
  have e₁ : ∏ x ∈ Finset.range i, F x = ∏ x ∈ Finset.range i, P x :=
    Finset.prod_congr rfl fun x hx => by
      have hx : x < i := Finset.mem_range.mp hx
      simp only [F, P, dif_pos (show x < i + m + r by omega),
        dif_pos (show x < i + 1 + r by omega)]
      exact hψ ⟨x, by omega⟩ ⟨x, by omega⟩ hx rfl
  have e₂ : ∏ x ∈ Finset.range m, F (i + x) = ∏ x ∈ Finset.range m, X x :=
    Finset.prod_congr rfl fun x hx => by
      have hx : x < m := Finset.mem_range.mp hx
      simp only [F, X, dif_pos (show i + x < i + m + r by omega), dif_pos hx]
      exact hχ ⟨i + x, by omega⟩ ⟨x, hx⟩ rfl
  have e₃ : ∏ x ∈ Finset.range r, F (i + m + x) = ∏ x ∈ Finset.range r, P (i + 1 + x) :=
    Finset.prod_congr rfl fun x hx => by
      have hx : x < r := Finset.mem_range.mp hx
      simp only [F, P, dif_pos (show i + m + x < i + m + r by omega),
        dif_pos (show i + 1 + x < i + 1 + r by omega)]
      exact hψ' ⟨i + 1 + x, by omega⟩ ⟨i + m + x, by omega⟩ (show i < i + 1 + x by omega)
        (show i + m + x + 1 = i + 1 + x + m by omega)
  have e₄ : P i = c * ∏ x ∈ Finset.range m, X x := by
    simp only [P, dif_pos (show i < i + 1 + r by omega)]
    rw [hψi, eχ]
  rw [eφ, eψ, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_range_succ, e₁, e₂, e₃, e₄]
  ring


def Heights (n : ℕ) : Type := {f : ℕ → ℤ // ∀ a, n ≤ a → f a = 0}

def insFun (Γ Δ : ℕ → ℤ) (i m : ℕ) : ℕ → ℤ := fun a =>
  if a < i then Γ a else if a < i + m then Γ i + Δ (a - i) else Γ (a + 1 - m)

def permFun {n : ℕ} (Γ : ℕ → ℤ) (σ : Equiv.Perm (Fin n)) : ℕ → ℤ := fun a =>
  if h : a < n then Γ (σ ⟨a, h⟩) else 0

def Heights.one : Heights 1 := ⟨fun _ => 0, fun _ _ => rfl⟩

def Heights.ins {n m len : ℕ} (Γ : Heights n) (i : ℕ) (hi : i < n) (Δ : Heights m)
    (hlen : len = i + m + (n - (i + 1))) : Heights len :=
  ⟨insFun Γ.1 Δ.1 i m, fun a ha => by
    unfold insFun
    rw [if_neg (by omega), if_neg (by omega)]
    exact Γ.2 _ (by omega)⟩

def Heights.perm {n len : ℕ} (Γ : Heights n) (σ : Equiv.Perm (Fin n)) (h : len = n) :
    Heights len :=
  ⟨permFun Γ.1 σ, fun a ha => by
    unfold permFun
    rw [dif_neg (by omega)]⟩

theorem heights_heq {m n : ℕ} (h : m = n) {Γ : Heights m} {Δ : Heights n} (hf : Γ.1 = Δ.1) :
    HEq Γ Δ := by
  subst h
  exact heq_of_eq (Subtype.ext hf)

theorem insFun_zero_left (Δ : ℕ → ℤ) (m : ℕ) (hΔ : ∀ a, m ≤ a → Δ a = 0) :
    insFun (fun _ => 0) Δ 0 m = Δ := by
  funext a
  unfold insFun
  by_cases h : a < m
  · simp [h]
  · simp [h, hΔ a (by omega)]

theorem insFun_zero_right (Γ : ℕ → ℤ) (i : ℕ) : insFun Γ (fun _ => 0) i 1 = Γ := by
  funext a
  unfold insFun
  by_cases h₁ : a < i
  · simp [h₁]
  · by_cases h₂ : a < i + 1
    · simp [show a = i by omega]
    · simp [h₁, h₂]

theorem insFun_assoc (Γ Δ Θ : ℕ → ℤ) (i j m p : ℕ) (hj : j < m) :
    insFun (insFun Γ Δ i m) Θ (i + j) p = insFun Γ (insFun Δ Θ j p) i (m + p - 1) := by
  funext a
  unfold insFun
  split_ifs <;> first | omega | grind

theorem insFun_comm (Γ Δ Θ : ℕ → ℤ) (i j m p : ℕ) (hij : i < j) :
    insFun (insFun Γ Θ j p) Δ i m = insFun (insFun Γ Δ i m) Θ (j + m - 1) p := by
  funext a
  unfold insFun
  split_ifs <;> first | omega | grind

theorem permFun_one {n : ℕ} (Γ : ℕ → ℤ) (hΓ : ∀ a, n ≤ a → Γ a = 0) :
    permFun Γ (1 : Equiv.Perm (Fin n)) = Γ := by
  funext a
  unfold permFun
  by_cases h : a < n
  · simp [h]
  · simp [h, hΓ a (by omega)]

theorem permFun_mul {n n' : ℕ} (hn : n' = n) (Γ : ℕ → ℤ) (σ τ₀ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin n')) (hτ : ∀ (a : Fin n') (b : Fin n), (a : ℕ) = b → (τ a : ℕ) = τ₀ b) :
    permFun (permFun Γ σ) τ = permFun Γ (σ * τ₀) := by
  subst hn
  funext a
  unfold permFun
  by_cases h : a < n'
  · rw [dif_pos h, dif_pos h, dif_pos (τ ⟨a, h⟩).2, Equiv.Perm.mul_apply]
    exact congrArg (fun x => Γ (σ x)) (Fin.ext (hτ ⟨a, h⟩ ⟨a, h⟩ rfl))
  · rw [dif_neg h, dif_neg h]

theorem insFun_permFun {n m len : ℕ} (Γ Δ : ℕ → ℤ) (i : ℕ) (hi : i < n)
    (hlen : len = i + m + (n - (i + 1))) (hΓ : ∀ a, n ≤ a → Γ a = 0)
    (τ : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin len))
    (hρ : ∀ (a : Fin len) (b : Fin m), (a : ℕ) = i + b → (ρ a : ℕ) = i + τ b)
    (hρ' : ∀ a : Fin len, (a : ℕ) < i ∨ i + m ≤ a → ρ a = a) :
    insFun Γ (permFun Δ τ) i m = permFun (insFun Γ Δ i m) ρ := by
  funext a
  by_cases ha : a < len
  · rw [permFun, dif_pos ha]
    by_cases h₁ : a < i
    · rw [hρ' ⟨a, ha⟩ (Or.inl h₁)]
      simp [insFun, h₁]
    by_cases h₂ : a < i + m
    · have e : (ρ ⟨a, ha⟩ : ℕ) = i + τ ⟨a - i, by omega⟩ :=
        hρ ⟨a, ha⟩ ⟨a - i, by omega⟩ (show a = i + (a - i) by omega)
      have hb := (τ ⟨a - i, by omega⟩).2
      have hl : insFun Γ (permFun Δ τ) i m a = Γ i + Δ (τ ⟨a - i, by omega⟩) := by
        simp only [insFun, permFun, if_neg h₁, if_pos h₂, dif_pos (show a - i < m by omega)]
      rw [hl]
      simp only [insFun, if_neg (show ¬ (ρ ⟨a, ha⟩ : ℕ) < i by omega),
        if_pos (show (ρ ⟨a, ha⟩ : ℕ) < i + m by omega)]
      congr 2
      omega
    · rw [hρ' ⟨a, ha⟩ (Or.inr (show i + m ≤ a by omega))]
      simp [insFun, h₁, h₂]
  · rw [permFun, dif_neg ha]
    simp only [insFun, if_neg (show ¬ a < i by omega), if_neg (show ¬ a < i + m by omega)]
    exact hΓ _ (by omega)

theorem permFun_insFun {n m len : ℕ} (Γ Δ : ℕ → ℤ) (σ : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < n) (j : Fin n) (hj : ∀ c : Fin n, (c : ℕ) = i → j = σ c)
    (hlen : len = i + m + (n - (i + 1))) (ρ : Equiv.Perm (Fin len))
    (hρ : ∀ (a : Fin len) (b : Fin m), (a : ℕ) = i + b → (ρ a : ℕ) = j + b)
    (hρ' : ∀ (a : Fin len) (c c' : Fin n),
      (a : ℕ) < i ∧ (c' : ℕ) = a ∨ i < (c' : ℕ) ∧ (a : ℕ) + 1 = c' + m → c = σ c' →
        ((c : ℕ) < j → (ρ a : ℕ) = c) ∧ ((j : ℕ) < c → (ρ a : ℕ) + 1 = c + m)) :
    insFun (permFun Γ σ) Δ i m = permFun (insFun Γ Δ j m) ρ := by
  have key : ∀ (a : Fin len) (c' : Fin n),
      ((a : ℕ) < i ∧ (c' : ℕ) = a ∨ i < (c' : ℕ) ∧ (a : ℕ) + 1 = c' + m) →
      insFun Γ Δ j m (ρ a) = Γ (σ c') := by
    intro a c' hac
    have hne : (σ c' : ℕ) ≠ j := by
      intro h
      have h' : σ c' = σ ⟨i, hi⟩ := by rw [← hj ⟨i, hi⟩ rfl]; exact Fin.ext h
      have h'' := congrArg Fin.val (σ.injective h')
      simp only at h''
      omega
    obtain ⟨h1, h2⟩ := hρ' a (σ c') c' hac rfl
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [h1 h]
      simp [insFun, h]
    · have h3 := h2 h
      unfold insFun
      rw [if_neg (by omega), if_neg (by omega)]
      congr 1
      omega
  have hσi : (σ ⟨i, hi⟩ : ℕ) = j := by rw [← hj ⟨i, hi⟩ rfl]
  funext a
  by_cases ha : a < len
  · rw [permFun, dif_pos ha]
    by_cases h₁ : a < i
    · rw [key ⟨a, ha⟩ ⟨a, by omega⟩ (Or.inl ⟨h₁, rfl⟩)]
      simp [insFun, permFun, h₁, show a < n by omega]
    by_cases h₂ : a < i + m
    · have e : (ρ ⟨a, ha⟩ : ℕ) = j + (a - i) :=
        hρ ⟨a, ha⟩ ⟨a - i, by omega⟩ (show a = i + (a - i) by omega)
      have hl : insFun (permFun Γ σ) Δ i m a = Γ j + Δ (a - i) := by
        simp only [insFun, permFun, if_neg h₁, if_pos h₂, dif_pos hi, hσi]
      rw [hl]
      simp only [insFun, if_neg (show ¬ (ρ ⟨a, ha⟩ : ℕ) < j by omega),
        if_pos (show (ρ ⟨a, ha⟩ : ℕ) < j + m by omega)]
      congr 2
      omega
    · rw [key ⟨a, ha⟩ ⟨a + 1 - m, by omega⟩
        (Or.inr ⟨show i < a + 1 - m by omega, show a + 1 = a + 1 - m + m by omega⟩)]
      simp only [insFun, permFun, if_neg h₁, if_neg h₂, dif_pos (show a + 1 - m < n by omega)]
  · rw [permFun, dif_neg ha]
    simp only [insFun, permFun, if_neg (show ¬ a < i by omega),
      if_neg (show ¬ a < i + m by omega), dif_neg (show ¬ a + 1 - m < n by omega)]

end GrayCubeModels
