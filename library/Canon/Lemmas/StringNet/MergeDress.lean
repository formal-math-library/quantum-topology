import Canon.Lemmas.StringNet.ThreadAppend
import Canon.Lemmas.StringNet.EdgeContract

/-!
# Contracting two dressed vertices

Two vertices of a coloured graph are contracted along a strand that joins them by taking the
mate of one of them under the pairing of the two legs across the strand. This file proves that
the contraction of two vertices dressed by strands between their legs is the contracted vertex
dressed by these strands, and writes a dressed vertex whose legs are the legs of two orbits,
one after the other, in the same form.
-/

universe v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

section Merge

variable {A P S B : ι → C} (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
  (c : ∀ x, (P x ⊗ A x) ⊗ S x ⟶ B x)

/-- The contraction of two dressed vertices along their first legs, each read through a family
of morphisms on its legs, is the dressed contraction of the two vertices: the strands of the
first vertex are threaded through its other legs, joined to the strands of the second vertex,
and these are threaded through its other legs. -/
theorem dressWord_comp_contractLeg_dressWord (i j : ι) (k₁ k₂ : ℕ) {Q1 Q2 : C}
    (cl₁ : 𝟙_ C ⟶ P i ⊗ Q1) (ev₁ : P (s^[k₁ + 1] i) ⊗ Q1 ⟶ 𝟙_ C)
    (ψ₁ : 𝟙_ C ⟶ listObj A (List.iterate s i (k₁ + 1)))
    (cl₂ : 𝟙_ C ⟶ P j ⊗ Q2) (ev₂ : P (s^[k₂ + 1] j) ⊗ Q2 ⟶ 𝟙_ C)
    (ψ₂ : 𝟙_ C ⟶ listObj A (List.iterate s j (k₂ + 1)))
    (E_B : B j ⊗ B i ⟶ 𝟙_ C) (e_in : S j ⊗ P i ⟶ 𝟙_ C) (E_A : A j ⊗ A i ⟶ 𝟙_ C)
    (e_out : P j ⊗ S i ⟶ 𝟙_ C) (hE : (c j ⊗ₘ c i) ≫ E_B = nestPairing e_in E_A e_out) :
    (dressWord s κ (k₂ + 1) j cl₂ ev₂ ψ₂ ≫ listMap c (List.iterate s j (k₂ + 1))) ≫
        contractLeg E_B
          (dressWord s κ (k₁ + 1) i cl₁ ev₁ ψ₁ ≫ listMap c (List.iterate s i (k₁ + 1))) ▷
          listObj B (List.iterate s (s j) k₂) =
      close (cl₂ ≫ contractLeg e_out (κ i) ▷ Q2) ev₂
          ((ρ_ (P (s i))).inv ≫
            P (s i) ◁ (ψ₂ ≫ contractLeg E_A ψ₁ ▷ listObj A (List.iterate s (s j) k₂)) ≫
            joinThread (thread s κ k₁ (s i))
              (contractLeg ev₁ (κ j ≫ contractLeg e_in cl₁ ▷ P (s j)))
              (thread s κ k₂ (s j))) ≫
        (listMap c (List.iterate s (s i) k₁) ⊗ₘ listMap c (List.iterate s (s j) k₂)) := by
  have key := close_threadStep_contractLeg (Ai := A i) (WA := listObj A (List.iterate s (s i) k₁))
    (Aj := A j) (WB := listObj A (List.iterate s (s j) k₂)) cl₁ ev₁ ψ₁ (κ i)
    (thread s κ k₁ (s i)) cl₂ ev₂ ψ₂ (κ j) (thread s κ k₂ (s j)) e_in E_A e_out
  rw [← hE] at key
  refine Eq.trans ?_ (congrArg (fun z => z ≫ (listMap c (List.iterate s (s i) k₁) ⊗ₘ
    listMap c (List.iterate s (s j) k₂))) key)
  rw [dressWord_eq_close, dressWord_eq_close]
  change (close cl₂ ev₂ ((ρ_ (P j)).inv ≫ P j ◁ ψ₂ ≫ threadStep (κ j) (thread s κ k₂ (s j))) ≫
      (c j ⊗ₘ listMap c (List.iterate s (s j) k₂))) ≫
    contractLeg E_B
      (close cl₁ ev₁ ((ρ_ (P i)).inv ≫ P i ◁ ψ₁ ≫ threadStep (κ i) (thread s κ k₁ (s i))) ≫
        (c i ⊗ₘ listMap c (List.iterate s (s i) k₁))) ▷ listObj B (List.iterate s (s j) k₂) = _
  rw [contractLeg_comp_tensorHom, Category.assoc, Category.assoc, tensorHom_def (c j) (c i),
    Category.assoc, contractLeg_whiskerRight_comp, tensorHom_def (c j), Category.assoc,
    whisker_exchange, comp_whiskerRight]
  simp only [Category.assoc, tensorHom_def, comp_whiskerRight]
  rfl

end Merge

section Split

/-- Closing a threading commutes with a morphism on the strand that leaves it. -/
theorem close_comp_whiskerLeft {P P' P'' Q W : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P'' ⊗ Q ⟶ 𝟙_ C)
    (m : P ⟶ W ⊗ P') (p : P' ⟶ P'') : close cl ev (m ≫ W ◁ p) = close cl (p ▷ Q ≫ ev) m := by
  dsimp only [close]
  monoidal

/-- Closing a threading commutes with morphisms on the legs and on the strand that leaves
it. -/
theorem close_comp_tensorHom {P P' P'' Q W W' : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P'' ⊗ Q ⟶ 𝟙_ C)
    (m : P ⟶ W ⊗ P') (w : W ⟶ W') (p : P' ⟶ P'') :
    close cl ev (m ≫ (w ⊗ₘ p)) = close cl (p ▷ Q ≫ ev) m ≫ w := by
  rw [tensorHom_def, ← Category.assoc, close_comp_whiskerLeft, close_comp_whiskerRight]

variable {A P S B : ι → C} (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
  (c : ∀ x, (P x ⊗ A x) ⊗ S x ⟶ B x)

/-- A dressed vertex along the first `N` points of an orbit, read through a family of morphisms
on its legs, in terms of the threadings along the first `m` points and along the next `n`
points. -/
theorem dressWord_comp_listMap_eq_joinThread (m n N : ℕ) (i : ι)
    (hl : List.iterate s i N = List.iterate s i m ++ List.iterate s (s^[m] i) n)
    (hP : P (s^[n] (s^[m] i)) = P (s^[N] i)) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q)
    (ev : P (s^[N] i) ⊗ Q ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i N)) :
    dressWord s κ N i cl ev ψ ≫ listMap c (List.iterate s i N) =
      close cl (eqToHom hP ▷ Q ≫ ev)
          ((ρ_ (P i)).inv ≫ P i ◁ (ψ ≫ (castIso A hl).hom ≫ (appIso A _ _).hom) ≫
            joinThread (thread s κ m i) (𝟙 _) (thread s κ n (s^[m] i))) ≫
        (listMap c (List.iterate s i m) ⊗ₘ listMap c (List.iterate s (s^[m] i) n)) ≫
        (appIso B _ _).inv ≫ (castIso B hl).inv := by
  have h1 : (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl).inv ≫ listMap c (List.iterate s i N) =
      listMap c (List.iterate s i m ++ List.iterate s (s^[m] i) n) ≫ (castIso B hl).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, castIso_hom_listMap]
  have h2 : (appIso (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i m)
        (List.iterate s (s^[m] i) n)).inv ≫
      listMap c (List.iterate s i m ++ List.iterate s (s^[m] i) n) =
      (listMap c (List.iterate s i m) ⊗ₘ listMap c (List.iterate s (s^[m] i) n)) ≫
        (appIso B _ _).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, listMap_append]
  rw [dressWord_eq_close, thread_eq_joinThread s κ m n N i hl hP]
  have h3 : ∀ (w : _ ⟶ listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i N))
      (p : P (s^[n] (s^[m] i)) ⟶ P (s^[N] i)),
      (ρ_ (P i)).inv ≫ P i ◁ ψ ≫ P i ◁ ((castIso A hl).hom ≫ (appIso A _ _).hom) ≫
          joinThread (thread s κ m i) (𝟙 _) (thread s κ n (s^[m] i)) ≫ (w ⊗ₘ p) =
        ((ρ_ (P i)).inv ≫ P i ◁ (ψ ≫ (castIso A hl).hom ≫ (appIso A _ _).hom) ≫
          joinThread (thread s κ m i) (𝟙 _) (thread s κ n (s^[m] i))) ≫ (w ⊗ₘ p) := by
    intro w p
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [h3, close_comp_tensorHom, Category.assoc, Category.assoc, h1, reassoc_of% h2]

end Split

section Orbit

variable {ι₁ : Type t} {ι₂ : Type t'}

/-- Two closed joined threadings with equal objects and equal morphisms are equal, up to the
transport along these equalities. -/
theorem close_joinThread_eqToHom
    {P₁ WA₁ WA₁' P₁' R₁ WB₁ WB₁' R₁' Q₁ VA₁ VB₁ P₂ WA₂ WA₂' P₂' R₂ WB₂ WB₂' R₂' Q₂ VA₂ VB₂ : C}
    (hP : P₁ = P₂) (hWA : WA₁ = WA₂) (hWA' : WA₁' = WA₂') (hP' : P₁' = P₂') (hR : R₁ = R₂)
    (hWB : WB₁ = WB₂) (hWB' : WB₁' = WB₂') (hR' : R₁' = R₂') (hQ : Q₁ = Q₂) (hVA : VA₁ = VA₂)
    (hVB : VB₁ = VB₂) (cl₁ : 𝟙_ C ⟶ P₁ ⊗ Q₁) (cl₂ : 𝟙_ C ⟶ P₂ ⊗ Q₂) (ev₁ : R₁' ⊗ Q₁ ⟶ 𝟙_ C)
    (ev₂ : R₂' ⊗ Q₂ ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ WA₁ ⊗ WB₁) (φ₂ : 𝟙_ C ⟶ WA₂ ⊗ WB₂)
    (tA₁ : P₁ ⊗ WA₁ ⟶ WA₁' ⊗ P₁') (tA₂ : P₂ ⊗ WA₂ ⟶ WA₂' ⊗ P₂') (J₁ : P₁' ⟶ R₁) (J₂ : P₂' ⟶ R₂)
    (tB₁ : R₁ ⊗ WB₁ ⟶ WB₁' ⊗ R₁') (tB₂ : R₂ ⊗ WB₂ ⟶ WB₂' ⊗ R₂') (uA₁ : WA₁' ⟶ VA₁)
    (uA₂ : WA₂' ⟶ VA₂) (uB₁ : WB₁' ⟶ VB₁) (uB₂ : WB₂' ⟶ VB₂)
    (hcl : cl₁ ≫ eqToHom (by rw [hP, hQ]) = cl₂) (hev : ev₁ = eqToHom (by rw [hR', hQ]) ≫ ev₂)
    (hφ : φ₁ ≫ eqToHom (by rw [hWA, hWB]) = φ₂)
    (htA : tA₁ = eqToHom (by rw [hP, hWA]) ≫ tA₂ ≫ eqToHom (by rw [hWA', hP']))
    (hJ : J₁ = eqToHom hP' ≫ J₂ ≫ eqToHom hR.symm)
    (htB : tB₁ = eqToHom (by rw [hR, hWB]) ≫ tB₂ ≫ eqToHom (by rw [hWB', hR']))
    (huA : uA₁ = eqToHom hWA' ≫ uA₂ ≫ eqToHom hVA.symm)
    (huB : uB₁ = eqToHom hWB' ≫ uB₂ ≫ eqToHom hVB.symm) :
    close cl₁ ev₁ ((ρ_ P₁).inv ≫ P₁ ◁ φ₁ ≫ joinThread tA₁ J₁ tB₁) ≫ (uA₁ ⊗ₘ uB₁) =
      (close cl₂ ev₂ ((ρ_ P₂).inv ≫ P₂ ◁ φ₂ ≫ joinThread tA₂ J₂ tB₂) ≫ (uA₂ ⊗ₘ uB₂)) ≫
        eqToHom (by rw [hVA, hVB]) := by
  subst hP hWA hWA' hP' hR hWB hWB' hR' hQ hVA hVB
  subst hcl hφ htA hJ htB huA huB hev
  simp

variable {A₁ P₁ S₁ B₁ : ι₁ → C} {A₂ P₂ S₂ B₂ : ι₂ → C} (s₁ : ι₁ → ι₁) (s₂ : ι₂ → ι₂)
  (κ₁ : ∀ i, 𝟙_ C ⟶ S₁ i ⊗ P₁ (s₁ i)) (κ₂ : ∀ i, 𝟙_ C ⟶ S₂ i ⊗ P₂ (s₂ i))
  (c₁ : ∀ x, (P₁ x ⊗ A₁ x) ⊗ S₁ x ⟶ B₁ x) (c₂ : ∀ x, (P₂ x ⊗ A₂ x) ⊗ S₂ x ⟶ B₂ x)

/-- A dressed vertex read through a family of morphisms on its legs only depends on the objects
and the morphisms along the orbit of its sides. -/
theorem dressWord_comp_listMap_eq_of_orbit (n : ℕ) (i₁ : ι₁) (i₂ : ι₂)
    (hA : ∀ m < n, A₁ (s₁^[m] i₁) = A₂ (s₂^[m] i₂))
    (hP : ∀ m ≤ n, P₁ (s₁^[m] i₁) = P₂ (s₂^[m] i₂))
    (hS : ∀ m < n, S₁ (s₁^[m] i₁) = S₂ (s₂^[m] i₂))
    (hκ : ∀ m < n, ∀ h : S₁ (s₁^[m] i₁) ⊗ P₁ (s₁ (s₁^[m] i₁)) =
        S₂ (s₂^[m] i₂) ⊗ P₂ (s₂ (s₂^[m] i₂)),
      κ₁ (s₁^[m] i₁) ≫ eqToHom h = κ₂ (s₂^[m] i₂))
    (hc : ∀ m < n, ∃ (e : (P₁ (s₁^[m] i₁) ⊗ A₁ (s₁^[m] i₁)) ⊗ S₁ (s₁^[m] i₁) =
          (P₂ (s₂^[m] i₂) ⊗ A₂ (s₂^[m] i₂)) ⊗ S₂ (s₂^[m] i₂))
        (e' : B₂ (s₂^[m] i₂) = B₁ (s₁^[m] i₁)),
        c₁ (s₁^[m] i₁) = eqToHom e ≫ c₂ (s₂^[m] i₂) ≫ eqToHom e')
    {Q₁ Q₂ : C} (hQ : Q₁ = Q₂) (cl₁ : 𝟙_ C ⟶ P₁ i₁ ⊗ Q₁) (cl₂ : 𝟙_ C ⟶ P₂ i₂ ⊗ Q₂)
    (ev₁ : P₁ (s₁^[n] i₁) ⊗ Q₁ ⟶ 𝟙_ C) (ev₂ : P₂ (s₂^[n] i₂) ⊗ Q₂ ⟶ 𝟙_ C)
    (ψ₁ : 𝟙_ C ⟶ listObj A₁ (List.iterate s₁ i₁ n))
    (ψ₂ : 𝟙_ C ⟶ listObj A₂ (List.iterate s₂ i₂ n))
    (hcl : ∀ h, cl₁ ≫ eqToHom h = cl₂) (hev : ∀ h, ev₁ = eqToHom h ≫ ev₂)
    (hψ : ∀ h, ψ₁ ≫ eqToHom h = ψ₂)
    (e : listObj B₂ (List.iterate s₂ i₂ n) = listObj B₁ (List.iterate s₁ i₁ n)) :
    dressWord s₁ κ₁ n i₁ cl₁ ev₁ ψ₁ ≫ listMap c₁ (List.iterate s₁ i₁ n) =
      (dressWord s₂ κ₂ n i₂ cl₂ ev₂ ψ₂ ≫ listMap c₂ (List.iterate s₂ i₂ n)) ≫ eqToHom e := by
  have hW : listObj (fun j => (P₂ j ⊗ A₂ j) ⊗ S₂ j) (List.iterate s₂ i₂ n) =
      listObj (fun j => (P₁ j ⊗ A₁ j) ⊗ S₁ j) (List.iterate s₁ i₁ n) :=
    (listObj_iterate_eq s₁ s₂ n i₁ i₂ fun m hm => by
      rw [hA m hm, hP m hm.le, hS m hm]).symm
  rw [dressWord_eq_of_orbit s₁ s₂ κ₁ κ₂ n i₁ i₂ hA hP hS hκ hQ cl₁ cl₂ ev₁ ev₂ ψ₁ ψ₂ hcl hev hψ hW,
    listMap_iterate_eq_of_orbit c₁ c₂ s₁ s₂ n i₁ i₂ hc hW.symm e]
  simp

/-- A dressed vertex whose sides are the first `k₁ + k₂` points of an orbit, read through a
family of morphisms on its legs, when the objects and morphisms along the first `k₁` points
are those along an orbit of a second system, and those along the next `k₂` points are those
along another orbit of the second system: it is the closure of the two threadings of the second
system, one after the other. -/
theorem dressWord_comp_listMap_eq_of_orbits (k₁ k₂ N : ℕ) (i₁ : ι₁) (i₂ j₂ : ι₂)
    (hl : List.iterate s₁ i₁ N = List.iterate s₁ i₁ k₁ ++ List.iterate s₁ (s₁^[k₁] i₁) k₂)
    (hPN : P₁ (s₁^[k₂] (s₁^[k₁] i₁)) = P₁ (s₁^[N] i₁))
    (hA : ∀ m < k₁, A₁ (s₁^[m] i₁) = A₂ (s₂^[m] i₂))
    (hP : ∀ m ≤ k₁, P₁ (s₁^[m] i₁) = P₂ (s₂^[m] i₂))
    (hS : ∀ m < k₁, S₁ (s₁^[m] i₁) = S₂ (s₂^[m] i₂))
    (hκ : ∀ m < k₁, ∀ h : S₁ (s₁^[m] i₁) ⊗ P₁ (s₁ (s₁^[m] i₁)) =
        S₂ (s₂^[m] i₂) ⊗ P₂ (s₂ (s₂^[m] i₂)),
      κ₁ (s₁^[m] i₁) ≫ eqToHom h = κ₂ (s₂^[m] i₂))
    (hc : ∀ m < k₁, ∃ (e : (P₁ (s₁^[m] i₁) ⊗ A₁ (s₁^[m] i₁)) ⊗ S₁ (s₁^[m] i₁) =
          (P₂ (s₂^[m] i₂) ⊗ A₂ (s₂^[m] i₂)) ⊗ S₂ (s₂^[m] i₂))
        (e' : B₂ (s₂^[m] i₂) = B₁ (s₁^[m] i₁)),
        c₁ (s₁^[m] i₁) = eqToHom e ≫ c₂ (s₂^[m] i₂) ≫ eqToHom e')
    (hA' : ∀ m < k₂, A₁ (s₁^[m] (s₁^[k₁] i₁)) = A₂ (s₂^[m] j₂))
    (hP' : ∀ m ≤ k₂, P₁ (s₁^[m] (s₁^[k₁] i₁)) = P₂ (s₂^[m] j₂))
    (hS' : ∀ m < k₂, S₁ (s₁^[m] (s₁^[k₁] i₁)) = S₂ (s₂^[m] j₂))
    (hκ' : ∀ m < k₂, ∀ h : S₁ (s₁^[m] (s₁^[k₁] i₁)) ⊗ P₁ (s₁ (s₁^[m] (s₁^[k₁] i₁))) =
        S₂ (s₂^[m] j₂) ⊗ P₂ (s₂ (s₂^[m] j₂)),
      κ₁ (s₁^[m] (s₁^[k₁] i₁)) ≫ eqToHom h = κ₂ (s₂^[m] j₂))
    (hc' : ∀ m < k₂, ∃ (e : (P₁ (s₁^[m] (s₁^[k₁] i₁)) ⊗ A₁ (s₁^[m] (s₁^[k₁] i₁))) ⊗
            S₁ (s₁^[m] (s₁^[k₁] i₁)) =
          (P₂ (s₂^[m] j₂) ⊗ A₂ (s₂^[m] j₂)) ⊗ S₂ (s₂^[m] j₂))
        (e' : B₂ (s₂^[m] j₂) = B₁ (s₁^[m] (s₁^[k₁] i₁))),
        c₁ (s₁^[m] (s₁^[k₁] i₁)) = eqToHom e ≫ c₂ (s₂^[m] j₂) ≫ eqToHom e')
    {Q₁ Q₂ : C} (hQ : Q₁ = Q₂) (cl₁ : 𝟙_ C ⟶ P₁ i₁ ⊗ Q₁) (ev₁ : P₁ (s₁^[N] i₁) ⊗ Q₁ ⟶ 𝟙_ C)
    (ψ₁ : 𝟙_ C ⟶ listObj A₁ (List.iterate s₁ i₁ N)) (cl₂ : 𝟙_ C ⟶ P₂ i₂ ⊗ Q₂)
    (ev₂ : P₂ (s₂^[k₂] j₂) ⊗ Q₂ ⟶ 𝟙_ C) (J₂ : P₂ (s₂^[k₁] i₂) ⟶ P₂ j₂)
    (φ₂ : 𝟙_ C ⟶ listObj A₂ (List.iterate s₂ i₂ k₁) ⊗ listObj A₂ (List.iterate s₂ j₂ k₂))
    (hcl : ∀ h, cl₁ ≫ eqToHom h = cl₂) (hev : ∀ h, eqToHom hPN ▷ Q₁ ≫ ev₁ = eqToHom h ≫ ev₂)
    (hJ : ∀ h, J₂ = eqToHom h)
    (hφ : ∀ h, ψ₁ ≫ (castIso A₁ hl).hom ≫ (appIso A₁ _ _).hom ≫ eqToHom h = φ₂)
    (e : listObj B₂ (List.iterate s₂ i₂ k₁) ⊗ listObj B₂ (List.iterate s₂ j₂ k₂) =
      listObj B₁ (List.iterate s₁ i₁ k₁) ⊗ listObj B₁ (List.iterate s₁ (s₁^[k₁] i₁) k₂)) :
    dressWord s₁ κ₁ N i₁ cl₁ ev₁ ψ₁ ≫ listMap c₁ (List.iterate s₁ i₁ N) =
      (close cl₂ ev₂ ((ρ_ (P₂ i₂)).inv ≫ P₂ i₂ ◁ φ₂ ≫
            joinThread (thread s₂ κ₂ k₁ i₂) J₂ (thread s₂ κ₂ k₂ j₂)) ≫
          (listMap c₂ (List.iterate s₂ i₂ k₁) ⊗ₘ listMap c₂ (List.iterate s₂ j₂ k₂))) ≫
        eqToHom e ≫ (appIso B₁ _ _).inv ≫ (castIso B₁ hl).inv := by
  rw [dressWord_comp_listMap_eq_joinThread s₁ κ₁ c₁ k₁ k₂ N i₁ hl hPN, ← Category.assoc,
    ← Category.assoc (close cl₂ ev₂ _ ≫ _)]
  congr 1
  have hWA := listObj_iterate_eq s₁ s₂ k₁ i₁ i₂ hA
  have hWB := listObj_iterate_eq s₁ s₂ k₂ (s₁^[k₁] i₁) j₂ hA'
  have hWA' : listObj (fun j => (P₁ j ⊗ A₁ j) ⊗ S₁ j) (List.iterate s₁ i₁ k₁) =
      listObj (fun j => (P₂ j ⊗ A₂ j) ⊗ S₂ j) (List.iterate s₂ i₂ k₁) :=
    listObj_iterate_eq s₁ s₂ k₁ i₁ i₂ fun m hm => by
      rw [hA m hm, hP m hm.le, hS m hm]
  have hWB' : listObj (fun j => (P₁ j ⊗ A₁ j) ⊗ S₁ j) (List.iterate s₁ (s₁^[k₁] i₁) k₂) =
      listObj (fun j => (P₂ j ⊗ A₂ j) ⊗ S₂ j) (List.iterate s₂ j₂ k₂) :=
    listObj_iterate_eq s₁ s₂ k₂ (s₁^[k₁] i₁) j₂ fun m hm => by
      rw [hA' m hm, hP' m hm.le, hS' m hm]
  have hVA := listObj_iterate_eq (A₁ := B₁) (A₂ := B₂) s₁ s₂ k₁ i₁ i₂
    fun m hm => (hc m hm).choose_spec.choose.symm
  have hVB := listObj_iterate_eq (A₁ := B₁) (A₂ := B₂) s₁ s₂ k₂ (s₁^[k₁] i₁) j₂
    fun m hm => (hc' m hm).choose_spec.choose.symm
  have hP0 : P₁ i₁ = P₂ i₂ := hP 0 (Nat.zero_le _)
  have hR : P₁ (s₁^[k₁] i₁) = P₂ j₂ := hP' 0 (Nat.zero_le _)
  exact close_joinThread_eqToHom hP0 hWA hWA' (hP k₁ le_rfl) hR hWB hWB' (hP' k₂ le_rfl) hQ hVA
    hVB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcl _) (hev _) (by rw [← hφ (by rw [hWA, hWB])]; simp)
    (thread_eq_of_orbit s₁ s₂ κ₁ κ₂ k₁ i₁ i₂ hA hP hS hκ _ _)
    (by rw [hJ ((hP k₁ le_rfl).symm.trans hR), eqToHom_trans, eqToHom_trans, eqToHom_refl])
    (thread_eq_of_orbit s₁ s₂ κ₁ κ₂ k₂ (s₁^[k₁] i₁) j₂ hA' hP' hS' hκ' _ _)
    (listMap_iterate_eq_of_orbit c₁ c₂ s₁ s₂ k₁ i₁ i₂ hc _ _)
    (listMap_iterate_eq_of_orbit c₁ c₂ s₁ s₂ k₂ (s₁^[k₁] i₁) j₂ hc' _ _)

/-- The contraction of two dressed vertices of a system along their first legs, when the other
sides of the first vertex and then the other sides of the second vertex are the sides of a
vertex of a second system: it is the dressed vertex of the second system whose colour is the
contraction of the colours of the two vertices. -/
theorem dressWord_comp_listMap_eq_contractLeg (k₁ k₂ N : ℕ) (i₁ : ι₁) (i j : ι₂)
    (hl : List.iterate s₁ i₁ N = List.iterate s₁ i₁ k₁ ++ List.iterate s₁ (s₁^[k₁] i₁) k₂)
    (hPN : P₁ (s₁^[k₂] (s₁^[k₁] i₁)) = P₁ (s₁^[N] i₁))
    (hA : ∀ m < k₁, A₁ (s₁^[m] i₁) = A₂ (s₂^[m] (s₂ i)))
    (hP : ∀ m ≤ k₁, P₁ (s₁^[m] i₁) = P₂ (s₂^[m] (s₂ i)))
    (hS : ∀ m < k₁, S₁ (s₁^[m] i₁) = S₂ (s₂^[m] (s₂ i)))
    (hκ : ∀ m < k₁, ∀ h : S₁ (s₁^[m] i₁) ⊗ P₁ (s₁ (s₁^[m] i₁)) =
        S₂ (s₂^[m] (s₂ i)) ⊗ P₂ (s₂ (s₂^[m] (s₂ i))),
      κ₁ (s₁^[m] i₁) ≫ eqToHom h = κ₂ (s₂^[m] (s₂ i)))
    (hc : ∀ m < k₁, ∃ (e : (P₁ (s₁^[m] i₁) ⊗ A₁ (s₁^[m] i₁)) ⊗ S₁ (s₁^[m] i₁) =
          (P₂ (s₂^[m] (s₂ i)) ⊗ A₂ (s₂^[m] (s₂ i))) ⊗ S₂ (s₂^[m] (s₂ i)))
        (e' : B₂ (s₂^[m] (s₂ i)) = B₁ (s₁^[m] i₁)),
        c₁ (s₁^[m] i₁) = eqToHom e ≫ c₂ (s₂^[m] (s₂ i)) ≫ eqToHom e')
    (hA' : ∀ m < k₂, A₁ (s₁^[m] (s₁^[k₁] i₁)) = A₂ (s₂^[m] (s₂ j)))
    (hP' : ∀ m ≤ k₂, P₁ (s₁^[m] (s₁^[k₁] i₁)) = P₂ (s₂^[m] (s₂ j)))
    (hS' : ∀ m < k₂, S₁ (s₁^[m] (s₁^[k₁] i₁)) = S₂ (s₂^[m] (s₂ j)))
    (hκ' : ∀ m < k₂, ∀ h : S₁ (s₁^[m] (s₁^[k₁] i₁)) ⊗ P₁ (s₁ (s₁^[m] (s₁^[k₁] i₁))) =
        S₂ (s₂^[m] (s₂ j)) ⊗ P₂ (s₂ (s₂^[m] (s₂ j))),
      κ₁ (s₁^[m] (s₁^[k₁] i₁)) ≫ eqToHom h = κ₂ (s₂^[m] (s₂ j)))
    (hc' : ∀ m < k₂, ∃ (e : (P₁ (s₁^[m] (s₁^[k₁] i₁)) ⊗ A₁ (s₁^[m] (s₁^[k₁] i₁))) ⊗
            S₁ (s₁^[m] (s₁^[k₁] i₁)) =
          (P₂ (s₂^[m] (s₂ j)) ⊗ A₂ (s₂^[m] (s₂ j))) ⊗ S₂ (s₂^[m] (s₂ j)))
        (e' : B₂ (s₂^[m] (s₂ j)) = B₁ (s₁^[m] (s₁^[k₁] i₁))),
        c₁ (s₁^[m] (s₁^[k₁] i₁)) = eqToHom e ≫ c₂ (s₂^[m] (s₂ j)) ≫ eqToHom e')
    {Q₁ Q1 Q2 : C} (hQ : Q₁ = Q2) (cl₁ : 𝟙_ C ⟶ P₁ i₁ ⊗ Q₁) (ev₁ : P₁ (s₁^[N] i₁) ⊗ Q₁ ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A₁ (List.iterate s₁ i₁ N))
    (cli : 𝟙_ C ⟶ P₂ i ⊗ Q1) (evi : P₂ (s₂^[k₁ + 1] i) ⊗ Q1 ⟶ 𝟙_ C)
    (ψi : 𝟙_ C ⟶ listObj A₂ (List.iterate s₂ i (k₁ + 1)))
    (clj : 𝟙_ C ⟶ P₂ j ⊗ Q2) (evj : P₂ (s₂^[k₂ + 1] j) ⊗ Q2 ⟶ 𝟙_ C)
    (ψj : 𝟙_ C ⟶ listObj A₂ (List.iterate s₂ j (k₂ + 1)))
    (E_B : B₂ j ⊗ B₂ i ⟶ 𝟙_ C) (e_in : S₂ j ⊗ P₂ i ⟶ 𝟙_ C) (E_A : A₂ j ⊗ A₂ i ⟶ 𝟙_ C)
    (e_out : P₂ j ⊗ S₂ i ⟶ 𝟙_ C) (hE : (c₂ j ⊗ₘ c₂ i) ≫ E_B = nestPairing e_in E_A e_out)
    (hcl : ∀ h, cl₁ ≫ eqToHom h = clj ≫ contractLeg e_out (κ₂ i) ▷ Q2)
    (hev : ∀ h, eqToHom hPN ▷ Q₁ ≫ ev₁ = eqToHom h ≫ evj)
    (hJ : ∀ h, contractLeg evi (κ₂ j ≫ contractLeg e_in cli ▷ P₂ (s₂ j)) = eqToHom h)
    (hψ : ∀ h, ψ = (ψj ≫ contractLeg E_A ψi ▷ listObj A₂ (List.iterate s₂ (s₂ j) k₂)) ≫
      eqToHom h ≫ (appIso A₁ _ _).inv ≫ (castIso A₁ hl).inv)
    (e : listObj B₂ (List.iterate s₂ (s₂ i) k₁) ⊗ listObj B₂ (List.iterate s₂ (s₂ j) k₂) =
      listObj B₁ (List.iterate s₁ i₁ k₁) ⊗ listObj B₁ (List.iterate s₁ (s₁^[k₁] i₁) k₂)) :
    dressWord s₁ κ₁ N i₁ cl₁ ev₁ ψ ≫ listMap c₁ (List.iterate s₁ i₁ N) =
      ((dressWord s₂ κ₂ (k₂ + 1) j clj evj ψj ≫ listMap c₂ (List.iterate s₂ j (k₂ + 1))) ≫
          contractLeg E_B
            (dressWord s₂ κ₂ (k₁ + 1) i cli evi ψi ≫ listMap c₂ (List.iterate s₂ i (k₁ + 1))) ▷
            listObj B₂ (List.iterate s₂ (s₂ j) k₂)) ≫
        eqToHom e ≫ (appIso B₁ _ _).inv ≫ (castIso B₁ hl).inv := by
  rw [dressWord_comp_contractLeg_dressWord s₂ κ₂ c₂ i j k₁ k₂ cli evi ψi clj evj ψj E_B e_in E_A
    e_out hE]
  refine dressWord_comp_listMap_eq_of_orbits s₁ s₂ κ₁ κ₂ c₁ c₂ k₁ k₂ N i₁ (s₂ i) (s₂ j) hl hPN hA
    hP hS hκ hc hA' hP' hS' hκ' hc' hQ cl₁ ev₁ ψ _ evj _ _ hcl hev hJ (fun h => ?_) e
  rw [hψ h.symm]
  simp

end Orbit

section Map

variable {ι₁ : Type t} {ι₂ : Type t'} {B₁ : ι₁ → C} {B₂ : ι₂ → C} (f : ι₁ → ι₂)

/-- The product of a family of objects along a list, when the objects are those of a second
family along the image of the list. -/
theorem listObj_eq_listObj_map (hB : ∀ x, B₁ x = B₂ (f x)) (l : List ι₁) :
    listObj B₁ l = listObj B₂ (l.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change B₁ x ⊗ _ = B₂ (f x) ⊗ _
    rw [hB, ih]

private theorem leftUnitor_inv_eqToHom {X Y : C} (h : X = Y) (e : 𝟙_ C ⊗ Y = 𝟙_ C ⊗ X) :
    (λ_ X).inv = eqToHom h ≫ (λ_ Y).inv ≫ eqToHom e := by
  subst h
  simp

private theorem whiskerLeft_comp_associator_inv_eqToHom {X X' Y Y' Z Z' W W' : C} (hX : X = X')
    (hY : Y = Y') (hZ : Z = Z') (hW : W = W') (g : W' ⟶ Y' ⊗ Z') (e₁ : X ⊗ W = X' ⊗ W')
    (e₂ : (X' ⊗ Y') ⊗ Z' = (X ⊗ Y) ⊗ Z) (e₃ : Y' ⊗ Z' = Y ⊗ Z) :
    X ◁ (eqToHom hW ≫ g ≫ eqToHom e₃) ≫ (α_ X Y Z).inv =
      eqToHom e₁ ≫ (X' ◁ g ≫ (α_ X' Y' Z').inv) ≫ eqToHom e₂ := by
  subst hX hY hZ hW
  simp

/-- The comparison of the product along a concatenation with the product of the two products,
when the objects are those of a second family along the images of the lists. -/
theorem appIso_hom_map (hB : ∀ x, B₁ x = B₂ (f x)) (l l' : List ι₁)
    (e₁ : listObj B₁ (l ++ l') = listObj B₂ (l.map f ++ l'.map f))
    (e₂ : listObj B₂ (l.map f) ⊗ listObj B₂ (l'.map f) = listObj B₁ l ⊗ listObj B₁ l') :
    (appIso B₁ l l').hom = eqToHom e₁ ≫ (appIso B₂ (l.map f) (l'.map f)).hom ≫ eqToHom e₂ := by
  induction l with
  | nil => exact leftUnitor_inv_eqToHom (listObj_eq_listObj_map f hB l') _
  | cons x l ih =>
    have h1 := listObj_eq_listObj_map f hB l
    have h2 := listObj_eq_listObj_map f hB l'
    have h3 : listObj B₁ (l ++ l') = listObj B₂ (l.map f ++ l'.map f) := by
      rw [listObj_eq_listObj_map f hB, List.map_append]
    rw [appIso_cons_hom, ih h3 (by rw [h1, h2])]
    exact whiskerLeft_comp_associator_inv_eqToHom (hB x) h1 h2 h3 _ _ _ _

/-- The inverse comparison of the product along a concatenation with the product of the two
products, when the objects are those of a second family along the images of the lists. -/
theorem appIso_inv_eq_of_map (hB : ∀ x, B₁ x = B₂ (f x)) {l l' : List ι₁} {m m' : List ι₂}
    (hl : l.map f = m) (hl' : l'.map f = m')
    (e₁ : listObj B₁ l ⊗ listObj B₁ l' = listObj B₂ m ⊗ listObj B₂ m')
    (e₂ : listObj B₂ (m ++ m') = listObj B₁ (l ++ l')) :
    (appIso B₁ l l').inv = eqToHom e₁ ≫ (appIso B₂ m m').inv ≫ eqToHom e₂ := by
  subst hl hl'
  rw [← cancel_epi (appIso B₁ l l').hom, Iso.hom_inv_id, appIso_hom_map f hB l l' e₂.symm e₁.symm]
  simp

/-- The inverse comparison of the product along a concatenation with the product of the two
products, followed by a transport, when the objects are those of a second family along the
images of the lists. -/
theorem appIso_inv_comp_eqToHom (hB : ∀ x, B₁ x = B₂ (f x)) {l l' L : List ι₁}
    {m m' : List ι₂} (hl : l.map f = m) (hl' : l'.map f = m') (hL : L = l ++ l')
    (e₁ : listObj B₂ (m ++ m') = listObj B₁ L)
    (e₂ : listObj B₂ m ⊗ listObj B₂ m' = listObj B₁ l ⊗ listObj B₁ l') :
    (appIso B₂ m m').inv ≫ eqToHom e₁ =
      eqToHom e₂ ≫ (appIso B₁ l l').inv ≫ (castIso B₁ hL).inv := by
  subst hL
  rw [appIso_inv_eq_of_map f hB hl hl' e₂.symm e₁]
  simp

end Map

section Transport

variable {B : ι → C}

/-- The contraction of two vertices along their first legs, for two names of the lists of the
other legs. -/
theorem contractLeg_whiskerRight_comp_appIso_inv_eqToHom {Bi Bj Z : C} (E : Bj ⊗ Bi ⟶ 𝟙_ C)
    {l₁ l₁' l₂ l₂' : List ι} (h₁ : l₁' = l₁) (h₂ : l₂' = l₂)
    (φ₂ : 𝟙_ C ⟶ Bj ⊗ listObj B l₂') (φ₁ : 𝟙_ C ⟶ Bi ⊗ listObj B l₁')
    {φ₂' : 𝟙_ C ⟶ Bj ⊗ listObj B l₂} {φ₁' : 𝟙_ C ⟶ Bi ⊗ listObj B l₁}
    (e₁ : Bi ⊗ listObj B l₁' = Bi ⊗ listObj B l₁) (e₂ : Bj ⊗ listObj B l₂' = Bj ⊗ listObj B l₂)
    (hφ₂ : φ₂' = φ₂ ≫ eqToHom e₂) (hφ₁ : φ₁' = φ₁ ≫ eqToHom e₁)
    (g : listObj B (l₁ ++ l₂) ⟶ Z) :
    φ₂' ≫ contractLeg E φ₁' ▷ listObj B l₂ ≫ (appIso B l₁ l₂).inv ≫ g =
      (φ₂ ≫ contractLeg E φ₁ ▷ listObj B l₂' ≫ (appIso B l₁' l₂').inv) ≫
        eqToHom (by rw [h₁, h₂]) ≫ g := by
  subst h₁ h₂ hφ₂ hφ₁
  simp

end Transport

end StringNet
