import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory
import Mathlib.LinearAlgebra.Multilinear.Basic


noncomputable section

namespace GrayCubePairModels

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

theorem pair_pseudofunctor_ext_of_heq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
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


structure PairB (k : Type) : Type

structure PairHom (k : Type) : Type where
  toFun : Bool → Bool

section
variable (k : Type) [Field k]

scoped instance pairHomCategory : Category (PairHom k) where
  Hom _ _ := k × k
  id _ := (1 : k × k)
  comp a b := (show k × k from a) * (show k × k from b)
  id_comp f := one_mul (f : k × k)
  comp_id f := mul_one (f : k × k)
  assoc f g h := mul_assoc (f : k × k) g h

@[scoped simp] theorem pair_comp_eq {X Y Z : PairHom k} (a : X ⟶ Y) (b : Y ⟶ Z) :
    a ≫ b = (show k × k from a) * (show k × k from b) := rfl

@[scoped simp] theorem pair_id_eq (X : PairHom k) : 𝟙 X = (1 : k × k) := rfl

scoped instance pairBicategory : Bicategory (PairB k) where
  Hom _ _ := PairHom k
  id _ := ⟨id⟩
  comp f g := ⟨g.toFun ∘ f.toFun⟩
  homCategory _ _ := pairHomCategory k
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

scoped instance pairStrict : Strict (PairB k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

scoped instance pairPreadditive (f g : PairB k) : Preadditive (f ⟶ g) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (k × k))
  add_comp _ _ _ f f' g :=
    add_mul (show k × k from f) (show k × k from f') (show k × k from g)
  comp_add _ _ _ f g g' :=
    mul_add (show k × k from f) (show k × k from g) (show k × k from g')

scoped instance pairLinear (f g : PairB k) : Linear k (f ⟶ g) where
  homModule _ _ := inferInstanceAs (Module k (k × k))
  smul_comp _ _ _ r f g := smul_mul_assoc r (show k × k from f) (show k × k from g)
  comp_smul _ _ _ f r g := mul_smul_comm r (show k × k from f) (show k × k from g)

@[scoped simp] theorem pair_comp_eq' {a b : PairB k} {X Y Z : a ⟶ b} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    φ ≫ ψ = (show k × k from φ) * (show k × k from ψ) := rfl

@[scoped simp] theorem pair_id_eq' {a b : PairB k} (X : a ⟶ b) : 𝟙 X = (1 : k × k) := rfl

@[scoped simp] theorem pair_whiskerLeft {a b c : PairB k} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) : f ◁ η = η := rfl

@[scoped simp] theorem pair_whiskerRight {a b c : PairB k} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) : η ▷ h = η := rfl

@[scoped simp] theorem pair_associator_hom {a b c d : PairB k} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : (α_ f g h).hom = (1 : k × k) := rfl

@[scoped simp] theorem pair_associator_inv {a b c d : PairB k} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : (α_ f g h).inv = (1 : k × k) := rfl

@[scoped simp] theorem pair_leftUnitor_hom {a b : PairB k} (f : a ⟶ b) :
    (λ_ f).hom = (1 : k × k) := rfl

@[scoped simp] theorem pair_leftUnitor_inv {a b : PairB k} (f : a ⟶ b) :
    (λ_ f).inv = (1 : k × k) := rfl

@[scoped simp] theorem pair_rightUnitor_hom {a b : PairB k} (f : a ⟶ b) :
    (ρ_ f).hom = (1 : k × k) := rfl

@[scoped simp] theorem pair_rightUnitor_inv {a b : PairB k} (f : a ⟶ b) :
    (ρ_ f).inv = (1 : k × k) := rfl

@[scoped simp] theorem pair_eqToHom {a b : PairB k} {X Y : a ⟶ b} (h : X = Y) :
    eqToHom h = (1 : k × k) := by
  cases h; rfl

def pairOneIso {a b : PairB k} (X Y : a ⟶ b) : X ≅ Y where
  hom := (1 : k × k)
  inv := (1 : k × k)
  hom_inv_id := mul_one (1 : k × k)
  inv_hom_id := mul_one (1 : k × k)

@[scoped simp] theorem pairOneIso_hom {a b : PairB k} (X Y : a ⟶ b) :
    (pairOneIso k X Y).hom = (1 : k × k) := rfl

@[scoped simp] theorem pairOneIso_inv {a b : PairB k} (X Y : a ⟶ b) :
    (pairOneIso k X Y).inv = (1 : k × k) := rfl

def pairMul : PairB k × PairB k ⥤ᵖ PairB k where
  obj _ := ⟨⟩
  map f := (⟨f.2.toFun ∘ f.1.toFun⟩ : PairHom k)
  map₂ η := (show k × k from η.1) * (show k × k from η.2)
  mapId _ := pairOneIso k _ _
  mapComp _ _ := pairOneIso k _ _
  map₂_id := by intros; exact mul_one (1 : k × k)
  map₂_comp := by intros; exact mul_mul_mul_comm (_ : k × k) _ _ _
  map₂_whisker_left := by
    intros; exact (mul_one (_ : k × k)).symm.trans (one_mul (_ : k × k)).symm
  map₂_whisker_right := by
    intros; exact (mul_one (_ : k × k)).symm.trans (one_mul (_ : k × k)).symm
  map₂_associator := by intros; simp
  map₂_left_unitor := by intros; simp
  map₂_right_unitor := by intros; simp

end

theorem pair_iso_heq {k : Type} [Field k] {a b : PairB k} {X X' Y Y' : a ⟶ b} (hX : X = X')
    (hY : Y = Y') (e : X ≅ Y) (e' : X' ≅ Y') (h : (e.hom : k × k) = e'.hom) : HEq e e' := by
  subst hX hY
  exact heq_of_eq (Iso.ext h)

theorem pair_mul_eq_one {k : Type} [Field k] {a b : k × k} (ha : a = 1) (hb : b = 1) :
    a * b = 1 := by
  rw [ha, hb, mul_one]

theorem pair_eq_one_one (k : Type) [Field k] (a b : k × k) (ha : a = 1) (hb : b = 1) : a = b :=
  ha.trans hb.symm

theorem pair_pf_eq {k : Type} [Field k] {B : Type*} [Bicategory B] (F G : B ⥤ᵖ PairB k)
    (h₁ : ∀ {a b : B} (f : a ⟶ b), F.map f = G.map f)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : k × k) = G.map₂ η)
    (hId : ∀ a, ((F.mapId a).hom : k × k) = (G.mapId a).hom)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : k × k) = (G.mapComp f g).hom) : F = G := by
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
  exact pair_pseudofunctor_ext_of_heq hP
    (fun a => pair_iso_heq (h₁ (𝟙 a)) rfl _ _ (hId a))
    (fun f g => pair_iso_heq (h₁ (f ≫ g)) (by rw [h₁ f, h₁ g]) _ _ (hComp f g))


section
variable (k : Type) [Field k]

abbrev pairGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := PairB k
  id _ := ⟨⟩
  comp _ _ _ := pairMul k
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  id_comp _ _ := pair_pf_eq _ _ (fun _ => rfl) (fun _ => one_mul (_ : k × k))
    (fun _ => pair_eq_one_one k _ _
      (by repeat' first | exact rfl | refine pair_mul_eq_one ?_ ?_)
      rfl)
    (fun _ _ => pair_eq_one_one k _ _
      (by repeat' first | exact rfl | refine pair_mul_eq_one ?_ ?_)
      rfl)
  comp_id _ _ := pair_pf_eq _ _ (fun _ => rfl) (fun _ => mul_one (_ : k × k))
    (fun _ => pair_eq_one_one k _ _
      (by repeat' first | exact rfl | refine pair_mul_eq_one ?_ ?_)
      rfl)
    (fun _ _ => pair_eq_one_one k _ _
      (by repeat' first | exact rfl | refine pair_mul_eq_one ?_ ?_)
      rfl)
  assoc _ _ _ _ := pair_pf_eq _ _ (fun _ => rfl) (fun _ => mul_assoc (_ : k × k) _ _)
    (fun _ => pair_eq_one_one k _ _
      (by repeat' first | exact rfl | refine pair_mul_eq_one ?_ ?_)
      (by repeat' first | exact rfl | refine pair_mul_eq_one ?_ ?_))
    (fun _ _ => pair_eq_one_one k _ _
      (by repeat' first | exact rfl | refine pair_mul_eq_one ?_ ?_)
      (by repeat' first | exact rfl | refine pair_mul_eq_one ?_ ?_))

end

abbrev pairGrayQ : GrayCategory.{0, 0, 0, 0} := pairGray ℚ

def cubePair : CategoryTheory.GrayCategory.Cube pairGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := (⟨not⟩ : PairHom ℚ)
  top := (⟨fun _ => true⟩ : PairHom ℚ)

theorem pairGrayQ_finrank (X : CategoryTheory.GrayCategory.Cube pairGrayQ) :
    Module.finrank ℚ (X.bottom ⟶ X.top) = 2 := by
  change Module.finrank ℚ (ℚ × ℚ) = 2
  simp


def swapAlg : ℚ × ℚ →ₐ[ℚ] ℚ × ℚ := (AlgHom.snd ℚ ℚ ℚ).prod (AlgHom.fst ℚ ℚ ℚ)

def twist (h : ℤ) : ℚ × ℚ →ₐ[ℚ] ℚ × ℚ := if Even h then AlgHom.id ℚ (ℚ × ℚ) else swapAlg

theorem twist_apply (h : ℤ) (x : ℚ × ℚ) : twist h x = if Even h then x else x.swap := by
  unfold twist
  split_ifs <;> rfl

theorem twist_zero (x : ℚ × ℚ) : twist 0 x = x := by
  simp [twist_apply]

theorem twist_twist (a b : ℤ) (x : ℚ × ℚ) : twist a (twist b x) = twist (a + b) x := by
  simp only [twist_apply, Int.even_add]
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]

def twistEval {n : ℕ} (h : ℕ → ℤ) :
    MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) (ℚ × ℚ) :=
  (MultilinearMap.mkPiAlgebra ℚ (Fin n) (ℚ × ℚ)).compLinearMap fun i => (twist (h i)).toLinearMap

theorem twistEval_apply {n : ℕ} (h : ℕ → ℤ) (x : Fin n → ℚ × ℚ) :
    twistEval h x = ∏ i : Fin n, twist (h i) (x i) := rfl

theorem prod_insert_reindex_ring {R : Type} [CommRing R] {n m len : ℕ} (i : ℕ) (hi : i < n)
    (hlen : len = i + m + (n - (i + 1)))
    (φ : Fin len → R) (χ : Fin m → R) (ψ : Fin n → R)
    (hχ : ∀ (a : Fin len) (b : Fin m), (a : ℕ) = i + b → φ a = χ b)
    (hψ : ∀ (a : Fin n) (a' : Fin len), (a : ℕ) < i → (a' : ℕ) = a → φ a' = ψ a)
    (hψ' : ∀ (a : Fin n) (a' : Fin len), i < (a : ℕ) → (a' : ℕ) + 1 = a + m → φ a' = ψ a)
    (hψi : ψ ⟨i, hi⟩ = ∏ b, χ b) :
    ∏ a, φ a = ∏ a, ψ a := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 1 + r := ⟨n - (i + 1), by omega⟩
  have hlen' : len = i + m + r := by omega
  subst hlen'
  set F : ℕ → R := fun a => if h : a < i + m + r then φ ⟨a, h⟩ else 1 with hF
  set X : ℕ → R := fun a => if h : a < m then χ ⟨a, h⟩ else 1 with hX
  set P : ℕ → R := fun a => if h : a < i + 1 + r then ψ ⟨a, h⟩ else 1 with hP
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
  have e₄ : P i = ∏ x ∈ Finset.range m, X x := by
    simp only [P, dif_pos (show i < i + 1 + r by omega)]
    rw [hψi, eχ]
  rw [eφ, eψ, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_range_succ, e₁, e₂, e₃, e₄]

end GrayCubePairModels
