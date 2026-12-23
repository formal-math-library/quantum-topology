import Canon.Lemmas.StringNet.ContractDress
import Mathlib.Data.List.Iterate

/-!
# Threading along a concatenation of words, and along two sequences of equal objects

A threading of strands through the legs of a vertex, `StringNet.thread`, along the first `N`
points of an orbit is the threading along the first `m` points joined to the threading along the
next `n` points. A threading only depends on the objects and the corner morphisms along the
orbit: two threadings for which these agree are equal, up to the transport along the equalities.
-/

universe v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- A morphism before a threading passes through a step of threading. -/
theorem threadStep_whiskerLeft_comp {P A S P' W V W' P'' : C} (κ : 𝟙_ C ⟶ S ⊗ P') (c : W ⟶ V)
    (t : P' ⊗ V ⟶ W' ⊗ P'') :
    threadStep (P := P) (A := A) κ (P' ◁ c ≫ t) = P ◁ A ◁ c ≫ threadStep κ t := by
  have h := threadStep_natural_leg (P := P) κ (𝟙 A) c (𝟙 W') (P' ◁ c ≫ t) t
    (by rw [id_whiskerRight, Category.comp_id])
  rw [id_tensorHom] at h
  rw [h, whiskerLeft_id, id_whiskerRight, id_tensorHom, whiskerLeft_id, id_whiskerRight,
    Category.comp_id]

/-- A morphism after a threading passes through a step of threading. -/
theorem threadStep_comp {P A S P' W W' P'' V' Q'' : C} (κ : 𝟙_ C ⟶ S ⊗ P')
    (t : P' ⊗ W ⟶ W' ⊗ P'') (f : W' ⊗ P'' ⟶ V' ⊗ Q'') :
    threadStep (P := P) (A := A) κ (t ≫ f) =
      threadStep κ t ≫ (α_ ((P ⊗ A) ⊗ S) W' P'').hom ≫ ((P ⊗ A) ⊗ S) ◁ f ≫
        (α_ ((P ⊗ A) ⊗ S) V' Q'').inv := by
  dsimp only [threadStep]
  monoidal

/-- A step of threading followed by a second threading is the step of the joined threading. -/
theorem threadStep_joinThread {P A S P' WA WA' P'' Q WB WB' Q' : C} (κ : 𝟙_ C ⟶ S ⊗ P')
    (tA : P' ⊗ WA ⟶ WA' ⊗ P'') (j : P'' ⟶ Q) (tB : Q ⊗ WB ⟶ WB' ⊗ Q') :
    threadStep (P := P) (A := A) κ (joinThread tA j tB) =
      P ◁ (α_ A WA WB).inv ≫ joinThread (threadStep κ tA) j tB ≫
        (α_ ((P ⊗ A) ⊗ S) WA' WB').hom ▷ Q' := by
  dsimp only [joinThread, threadStep, insertCorner]
  monoidal

variable {A P S : ι → C} (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))

/-- Threading along the first `N` points of an orbit is threading along the first `m` points
and then along the next `n` points, through the comparison of the words of legs. -/
theorem thread_eq_joinThread (m n : ℕ) :
    ∀ (N : ℕ) (i : ι)
      (hl : List.iterate s i N = List.iterate s i m ++ List.iterate s (s^[m] i) n)
      (hP : P (s^[n] (s^[m] i)) = P (s^[N] i)),
      thread s κ N i =
        P i ◁ ((castIso A hl).hom ≫ (appIso A _ _).hom) ≫
          joinThread (thread s κ m i) (𝟙 _) (thread s κ n (s^[m] i)) ≫
          (((appIso (fun j => (P j ⊗ A j) ⊗ S j) _ _).inv ≫
            (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl).inv) ⊗ₘ eqToHom hP) := by
  induction m with
  | zero =>
    intro N i hl hP
    have hN : N = n := by
      have := congrArg List.length hl
      simpa [List.length_iterate] using this
    subst hN
    have h0 : thread (A := A) s κ 0 i = (ρ_ (P i)).hom ≫ (λ_ (P i)).inv := rfl
    have e1 : (castIso A hl).hom = 𝟙 _ := rfl
    have e2 : (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl).inv = 𝟙 _ := rfl
    have e3 : eqToHom hP = 𝟙 _ := rfl
    rw [h0, e1, e2, e3]
    dsimp only [joinThread, List.iterate, appIso, Iso.symm_hom, Iso.symm_inv]
    monoidal
  | succ m ih =>
    intro N i hl hP
    cases N with
    | zero => exact absurd hl (by simp [List.iterate])
    | succ N =>
      have hl' : List.iterate s (s i) N =
          List.iterate s (s i) m ++ List.iterate s (s^[m] (s i)) n :=
        List.tail_eq_of_cons_eq hl
      have e1 : (castIso A hl).hom = A i ◁ (castIso A hl').hom := castIso_cons' A i hl
      have e2 : (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl).inv =
          ((P i ⊗ A i) ⊗ S i) ◁ (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl').inv := by
        rw [castIso_inv, castIso_inv]
        exact castIso_cons' (fun j => (P j ⊗ A j) ⊗ S j) i hl.symm
      have h1 : thread (A := A) s κ (N + 1) i = threadStep (κ i) (thread s κ N (s i)) := rfl
      have h2 : thread (A := A) s κ (m + 1) i = threadStep (κ i) (thread s κ m (s i)) := rfl
      rw [h1, ih N (s i) hl' hP, threadStep_whiskerLeft_comp, threadStep_comp,
        threadStep_joinThread, h2, e1, e2]
      change _ = P i ◁ (A i ◁ (castIso A hl').hom ≫
          (appIso A (i :: List.iterate s (s i) m) (List.iterate s (s^[m] (s i)) n)).hom) ≫
        joinThread (threadStep (κ i) (thread s κ m (s i))) (𝟙 _)
          (thread s κ n (s^[m] (s i))) ≫
        (((appIso (fun j => (P j ⊗ A j) ⊗ S j) (i :: List.iterate s (s i) m)
            (List.iterate s (s^[m] (s i)) n)).inv ≫
          ((P i ⊗ A i) ⊗ S i) ◁ (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl').inv) ⊗ₘ eqToHom hP)
      rw [appIso_cons_hom, appIso_cons_inv]
      monoidal

section Orbit

variable {ι₁ : Type t} {ι₂ : Type t'}

/-- A step of threading for equal objects. -/
theorem threadStep_eqToHom {P A S P' W W' P'' P₂ A₂ S₂ P₂' W₂ W₂' P₂'' : C} (hP : P = P₂)
    (hA : A = A₂) (hS : S = S₂) (hP' : P' = P₂') (hW : W = W₂) (hW' : W' = W₂')
    (hP'' : P'' = P₂'') (κ : 𝟙_ C ⟶ S ⊗ P') (κ₂ : 𝟙_ C ⟶ S₂ ⊗ P₂') (t : P' ⊗ W ⟶ W' ⊗ P'')
    (t₂ : P₂' ⊗ W₂ ⟶ W₂' ⊗ P₂'') (hκ : κ ≫ eqToHom (by rw [hS, hP']) = κ₂)
    (ht : t = eqToHom (by rw [hP', hW]) ≫ t₂ ≫ eqToHom (by rw [hW', hP''])) :
    threadStep (P := P) (A := A) κ t =
      eqToHom (by rw [hP, hA, hW]) ≫ threadStep (P := P₂) (A := A₂) κ₂ t₂ ≫
        eqToHom (by rw [hP, hA, hS, hW', hP'']) := by
  subst hP hA hS hP' hW hW' hP''
  subst hκ ht
  simp

/-- The words of legs along two orbits with equal objects are equal. -/
theorem listObj_iterate_eq {A₁ : ι₁ → C} {A₂ : ι₂ → C} (s₁ : ι₁ → ι₁) (s₂ : ι₂ → ι₂) (n : ℕ) :
    ∀ (i₁ : ι₁) (i₂ : ι₂), (∀ m < n, A₁ (s₁^[m] i₁) = A₂ (s₂^[m] i₂)) →
      listObj A₁ (List.iterate s₁ i₁ n) = listObj A₂ (List.iterate s₂ i₂ n) := by
  induction n with
  | zero => intro i₁ i₂ _; rfl
  | succ n ih =>
    intro i₁ i₂ h
    change A₁ i₁ ⊗ listObj A₁ (List.iterate s₁ (s₁ i₁) n) =
      A₂ i₂ ⊗ listObj A₂ (List.iterate s₂ (s₂ i₂) n)
    rw [ih (s₁ i₁) (s₂ i₂) fun m hm => h (m + 1) (Nat.succ_lt_succ hm)]
    exact congrArg (· ⊗ _) (h 0 (Nat.succ_pos n))

private theorem thread_zero_eqToHom {X Y : C} (h : X = Y) (h₁ : X ⊗ 𝟙_ C = Y ⊗ 𝟙_ C)
    (h₂ : 𝟙_ C ⊗ Y = 𝟙_ C ⊗ X) :
    (ρ_ X).hom ≫ (λ_ X).inv = eqToHom h₁ ≫ ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ eqToHom h₂ := by
  subst h
  simp

variable {A₁ P₁ S₁ : ι₁ → C} {A₂ P₂ S₂ : ι₂ → C} (s₁ : ι₁ → ι₁) (s₂ : ι₂ → ι₂)
  (κ₁ : ∀ i, 𝟙_ C ⟶ S₁ i ⊗ P₁ (s₁ i)) (κ₂ : ∀ i, 𝟙_ C ⟶ S₂ i ⊗ P₂ (s₂ i))

/-- A threading only depends on the objects and the corner morphisms along the orbit: two
threadings along orbits with equal legs, equal strands and equal corner morphisms are equal, up
to the transport along these equalities. -/
theorem thread_eq_of_orbit (n : ℕ) :
    ∀ (i₁ : ι₁) (i₂ : ι₂) (_ : ∀ m < n, A₁ (s₁^[m] i₁) = A₂ (s₂^[m] i₂))
      (_ : ∀ m ≤ n, P₁ (s₁^[m] i₁) = P₂ (s₂^[m] i₂))
      (_ : ∀ m < n, S₁ (s₁^[m] i₁) = S₂ (s₂^[m] i₂))
      (_ : ∀ m < n, ∀ h : S₁ (s₁^[m] i₁) ⊗ P₁ (s₁ (s₁^[m] i₁)) =
          S₂ (s₂^[m] i₂) ⊗ P₂ (s₂ (s₂^[m] i₂)),
        κ₁ (s₁^[m] i₁) ≫ eqToHom h = κ₂ (s₂^[m] i₂))
      (h₁ : P₁ i₁ ⊗ listObj A₁ (List.iterate s₁ i₁ n) =
        P₂ i₂ ⊗ listObj A₂ (List.iterate s₂ i₂ n))
      (h₂ : listObj (fun j => (P₂ j ⊗ A₂ j) ⊗ S₂ j) (List.iterate s₂ i₂ n) ⊗ P₂ (s₂^[n] i₂) =
        listObj (fun j => (P₁ j ⊗ A₁ j) ⊗ S₁ j) (List.iterate s₁ i₁ n) ⊗ P₁ (s₁^[n] i₁)),
      thread s₁ κ₁ n i₁ = eqToHom h₁ ≫ thread s₂ κ₂ n i₂ ≫ eqToHom h₂ := by
  induction n with
  | zero =>
    intro i₁ i₂ _ hP _ _ h₁ h₂
    exact thread_zero_eqToHom (hP 0 le_rfl) h₁ h₂
  | succ n ih =>
    intro i₁ i₂ hA hP hS hκ h₁ h₂
    have hA' : ∀ m < n, A₁ (s₁^[m] (s₁ i₁)) = A₂ (s₂^[m] (s₂ i₂)) :=
      fun m hm => hA (m + 1) (Nat.succ_lt_succ hm)
    have hP' : ∀ m ≤ n, P₁ (s₁^[m] (s₁ i₁)) = P₂ (s₂^[m] (s₂ i₂)) :=
      fun m hm => hP (m + 1) (Nat.succ_le_succ hm)
    have hS' : ∀ m < n, S₁ (s₁^[m] (s₁ i₁)) = S₂ (s₂^[m] (s₂ i₂)) :=
      fun m hm => hS (m + 1) (Nat.succ_lt_succ hm)
    have hW : listObj A₁ (List.iterate s₁ (s₁ i₁) n) = listObj A₂ (List.iterate s₂ (s₂ i₂) n) :=
      listObj_iterate_eq s₁ s₂ n _ _ hA'
    have hW' : listObj (fun j => (P₁ j ⊗ A₁ j) ⊗ S₁ j) (List.iterate s₁ (s₁ i₁) n) =
        listObj (fun j => (P₂ j ⊗ A₂ j) ⊗ S₂ j) (List.iterate s₂ (s₂ i₂) n) :=
      listObj_iterate_eq s₁ s₂ n _ _ fun m hm => by
        rw [hP' m hm.le, hA' m hm, hS' m hm]
    exact threadStep_eqToHom (hP 0 (Nat.zero_le _)) (hA 0 (Nat.succ_pos n))
      (hS 0 (Nat.succ_pos n)) (hP' 0 (Nat.zero_le n)) hW hW' (hP' n le_rfl) (κ₁ i₁) (κ₂ i₂)
      (thread s₁ κ₁ n (s₁ i₁)) (thread s₂ κ₂ n (s₂ i₂)) (hκ 0 (Nat.succ_pos n) _)
      (ih (s₁ i₁) (s₂ i₂) hA' hP' hS' (fun m hm => hκ (m + 1) (Nat.succ_lt_succ hm)) _ _)

/-- A tensor product of two morphisms between equal objects. -/
theorem tensorHom_eqToHom_conj {X X' Y Y' Z Z' W W' : C} (hX : X = X') (hY : Y = Y')
    (hZ : Z' = Z) (hW : W' = W) (f : X' ⟶ Z') (g : Y' ⟶ W') :
    (eqToHom hX ≫ f ≫ eqToHom hZ) ⊗ₘ (eqToHom hY ≫ g ≫ eqToHom hW) =
      eqToHom (by rw [hX, hY]) ≫ (f ⊗ₘ g) ≫ eqToHom (by rw [hZ, hW]) := by
  subst hX hY hZ hW
  simp

/-- The tensor product of a family of morphisms along an orbit only depends on the morphisms
along the orbit: two such products along orbits with equal morphisms are equal, up to the
transport along the equalities of their sources and targets. -/
theorem listMap_iterate_eq_of_orbit {B₁ B₁' : ι₁ → C} {B₂ B₂' : ι₂ → C}
    (c₁ : ∀ x, B₁ x ⟶ B₁' x) (c₂ : ∀ y, B₂ y ⟶ B₂' y) (s₁ : ι₁ → ι₁) (s₂ : ι₂ → ι₂) (n : ℕ) :
    ∀ (i₁ : ι₁) (i₂ : ι₂)
      (_ : ∀ m < n, ∃ (e : B₁ (s₁^[m] i₁) = B₂ (s₂^[m] i₂))
        (e' : B₂' (s₂^[m] i₂) = B₁' (s₁^[m] i₁)),
        c₁ (s₁^[m] i₁) = eqToHom e ≫ c₂ (s₂^[m] i₂) ≫ eqToHom e')
      (e₁ : listObj B₁ (List.iterate s₁ i₁ n) = listObj B₂ (List.iterate s₂ i₂ n))
      (e₂ : listObj B₂' (List.iterate s₂ i₂ n) = listObj B₁' (List.iterate s₁ i₁ n)),
      listMap c₁ (List.iterate s₁ i₁ n) =
        eqToHom e₁ ≫ listMap c₂ (List.iterate s₂ i₂ n) ≫ eqToHom e₂ := by
  induction n with
  | zero =>
    intro i₁ i₂ _ e₁ e₂
    have h₁ : eqToHom e₁ = 𝟙 (𝟙_ C) := rfl
    have h₂ : eqToHom e₂ = 𝟙 (𝟙_ C) := rfl
    rw [h₁, h₂]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  | succ n ih =>
    intro i₁ i₂ h e₁ e₂
    obtain ⟨e, e', he⟩ := h 0 (Nat.succ_pos n)
    have h' : ∀ m < n, ∃ (e : B₁ (s₁^[m] (s₁ i₁)) = B₂ (s₂^[m] (s₂ i₂)))
        (e' : B₂' (s₂^[m] (s₂ i₂)) = B₁' (s₁^[m] (s₁ i₁))),
        c₁ (s₁^[m] (s₁ i₁)) = eqToHom e ≫ c₂ (s₂^[m] (s₂ i₂)) ≫ eqToHom e' :=
      fun m hm => h (m + 1) (Nat.succ_lt_succ hm)
    have hW : listObj B₁ (List.iterate s₁ (s₁ i₁) n) = listObj B₂ (List.iterate s₂ (s₂ i₂) n) :=
      listObj_iterate_eq s₁ s₂ n _ _ fun m hm => (h' m hm).1
    have hW' : listObj B₂' (List.iterate s₂ (s₂ i₂) n) =
        listObj B₁' (List.iterate s₁ (s₁ i₁) n) :=
      listObj_iterate_eq s₂ s₁ n _ _ fun m hm => (h' m hm).2.1
    change c₁ i₁ ⊗ₘ listMap c₁ (List.iterate s₁ (s₁ i₁) n) =
      eqToHom e₁ ≫ (c₂ i₂ ⊗ₘ listMap c₂ (List.iterate s₂ (s₂ i₂) n)) ≫ eqToHom e₂
    rw [ih (s₁ i₁) (s₂ i₂) h' hW hW']
    change c₁ i₁ = _ at he
    rw [he]
    exact tensorHom_eqToHom_conj e hW e' hW' _ _

/-- Closing a threading of a vertex, for equal objects. -/
theorem close_thread_eqToHom {P₁ W₁ W₁' P₁' Q₁ P₂ W₂ W₂' P₂' Q₂ : C} (hP : P₁ = P₂)
    (hW : W₁ = W₂) (hW' : W₁' = W₂') (hP' : P₁' = P₂') (hQ : Q₁ = Q₂) (cl₁ : 𝟙_ C ⟶ P₁ ⊗ Q₁)
    (cl₂ : 𝟙_ C ⟶ P₂ ⊗ Q₂) (ev₁ : P₁' ⊗ Q₁ ⟶ 𝟙_ C) (ev₂ : P₂' ⊗ Q₂ ⟶ 𝟙_ C) (ψ₁ : 𝟙_ C ⟶ W₁)
    (ψ₂ : 𝟙_ C ⟶ W₂) (t₁ : P₁ ⊗ W₁ ⟶ W₁' ⊗ P₁') (t₂ : P₂ ⊗ W₂ ⟶ W₂' ⊗ P₂')
    (hcl : cl₁ ≫ eqToHom (by rw [hP, hQ]) = cl₂) (hev : ev₁ = eqToHom (by rw [hP', hQ]) ≫ ev₂)
    (hψ : ψ₁ ≫ eqToHom hW = ψ₂)
    (ht : t₁ = eqToHom (by rw [hP, hW]) ≫ t₂ ≫ eqToHom (by rw [hW', hP'])) :
    close cl₁ ev₁ ((ρ_ P₁).inv ≫ P₁ ◁ ψ₁ ≫ t₁) =
      close cl₂ ev₂ ((ρ_ P₂).inv ≫ P₂ ◁ ψ₂ ≫ t₂) ≫ eqToHom hW'.symm := by
  subst hP hW hW' hP' hQ
  subst hcl hψ ht hev
  simp

/-- A dressed vertex only depends on the objects and the morphisms along the orbit of its
sides: two dressed vertices along orbits with equal legs, strands, corner morphisms and closing
morphisms are equal, up to the transport along these equalities. -/
theorem dressWord_eq_of_orbit (n : ℕ) (i₁ : ι₁) (i₂ : ι₂)
    (hA : ∀ m < n, A₁ (s₁^[m] i₁) = A₂ (s₂^[m] i₂))
    (hP : ∀ m ≤ n, P₁ (s₁^[m] i₁) = P₂ (s₂^[m] i₂))
    (hS : ∀ m < n, S₁ (s₁^[m] i₁) = S₂ (s₂^[m] i₂))
    (hκ : ∀ m < n, ∀ h : S₁ (s₁^[m] i₁) ⊗ P₁ (s₁ (s₁^[m] i₁)) =
        S₂ (s₂^[m] i₂) ⊗ P₂ (s₂ (s₂^[m] i₂)),
      κ₁ (s₁^[m] i₁) ≫ eqToHom h = κ₂ (s₂^[m] i₂))
    {Q₁ Q₂ : C} (hQ : Q₁ = Q₂) (cl₁ : 𝟙_ C ⟶ P₁ i₁ ⊗ Q₁) (cl₂ : 𝟙_ C ⟶ P₂ i₂ ⊗ Q₂)
    (ev₁ : P₁ (s₁^[n] i₁) ⊗ Q₁ ⟶ 𝟙_ C) (ev₂ : P₂ (s₂^[n] i₂) ⊗ Q₂ ⟶ 𝟙_ C)
    (ψ₁ : 𝟙_ C ⟶ listObj A₁ (List.iterate s₁ i₁ n))
    (ψ₂ : 𝟙_ C ⟶ listObj A₂ (List.iterate s₂ i₂ n))
    (hcl : ∀ h, cl₁ ≫ eqToHom h = cl₂) (hev : ∀ h, ev₁ = eqToHom h ≫ ev₂)
    (hψ : ∀ h, ψ₁ ≫ eqToHom h = ψ₂)
    (e : listObj (fun j => (P₂ j ⊗ A₂ j) ⊗ S₂ j) (List.iterate s₂ i₂ n) =
      listObj (fun j => (P₁ j ⊗ A₁ j) ⊗ S₁ j) (List.iterate s₁ i₁ n)) :
    dressWord s₁ κ₁ n i₁ cl₁ ev₁ ψ₁ = dressWord s₂ κ₂ n i₂ cl₂ ev₂ ψ₂ ≫ eqToHom e := by
  have hW : listObj A₁ (List.iterate s₁ i₁ n) = listObj A₂ (List.iterate s₂ i₂ n) :=
    listObj_iterate_eq s₁ s₂ n _ _ hA
  rw [dressWord_eq_close, dressWord_eq_close]
  exact close_thread_eqToHom (hP 0 (Nat.zero_le n)) hW e.symm (hP n le_rfl) hQ cl₁ cl₂ ev₁ ev₂
    ψ₁ ψ₂ _ _ (hcl _) (hev _) (hψ _)
    (thread_eq_of_orbit s₁ s₂ κ₁ κ₂ n i₁ i₂ hA hP hS hκ _ _)

end Orbit

end StringNet
