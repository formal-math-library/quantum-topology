/-
Threading along an orbit made of two words and two single legs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeMap
import Canon.Lemmas.StringNet.MergeDress
import Canon.Lemmas.StringNet.Relabel

/-!
# Threading through two words joined by two legs

An orbit `L₁ ++ i₁ :: (L₂ ++ [i₂])`, as that of the sides of a tube: the loops threaded along
it are threaded along the first word, across the first leg, along the second word and across
the last leg.

## Main definitions

* `tubeListIso`: the word of such an orbit.
* `tubeMapWordIso`: the word of the sides of a tube, for any colours of the sides.

## Main results

* `thread_tube`, `dressWord_tube`: the threading and the dressed vertex along such an orbit.
-/

universe v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet CombinatorialMapB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- The word of two words joined by two single legs. -/
def tubeListIso (B : ι → C) {L L₁ L₂ : List ι} {i₁ i₂ : ι}
    (hl : L = L₁ ++ i₁ :: (L₂ ++ [i₂])) :
    listObj B L₁ ⊗ (B i₁ ⊗ (listObj B L₂ ⊗ B i₂)) ≅ listObj B L :=
  whiskerLeftIso (listObj B L₁) (whiskerLeftIso (B i₁)
      (whiskerLeftIso (listObj B L₂) (ρ_ (B i₂)).symm ≪≫ (appIso B L₂ [i₂]).symm)) ≪≫
    (appIso B L₁ (i₁ :: (L₂ ++ [i₂]))).symm ≪≫ (castIso B hl).symm

/-- The word of two words joined by two single legs is natural in the legs. -/
@[reassoc]
theorem tubeListIso_hom_listMap {B B' : ι → C} (G : ∀ z, B z ⟶ B' z) {L L₁ L₂ : List ι}
    {i₁ i₂ : ι} (hl : L = L₁ ++ i₁ :: (L₂ ++ [i₂])) :
    (tubeListIso B hl).hom ≫ listMap G L =
      (listMap G L₁ ⊗ₘ (G i₁ ⊗ₘ (listMap G L₂ ⊗ₘ G i₂))) ≫ (tubeListIso B' hl).hom := by
  subst hl
  have h₂ : (listMap G L₂ ⊗ₘ (G i₂ ⊗ₘ 𝟙 (𝟙_ C))) ≫ (appIso B' L₂ [i₂]).inv =
      (appIso B L₂ [i₂]).inv ≫ listMap G (L₂ ++ [i₂]) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, listMap_append]
    rfl
  have h₁ : (appIso B L₁ (i₁ :: (L₂ ++ [i₂]))).inv ≫ listMap G (L₁ ++ i₁ :: (L₂ ++ [i₂])) =
      (listMap G L₁ ⊗ₘ (G i₁ ⊗ₘ listMap G (L₂ ++ [i₂]))) ≫
        (appIso B' L₁ (i₁ :: (L₂ ++ [i₂]))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, listMap_append, listMap_cons]
  simp only [tubeListIso, castIso_refl, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv,
    Category.comp_id, whiskerLeftIso_hom, Category.assoc, h₁]
  have hin : (listObj B L₂ ◁ (ρ_ (B i₂)).inv ≫ (appIso B L₂ [i₂]).inv) ≫
      listMap G (L₂ ++ [i₂]) = (listMap G L₂ ⊗ₘ G i₂) ≫
        (listObj B' L₂ ◁ (ρ_ (B' i₂)).inv ≫ (appIso B' L₂ [i₂]).inv) := by
    rw [Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc, whiskerLeft_comp_tensorHom',
      tensorHom_comp_whiskerLeft', tensorHom_id, rightUnitor_inv_naturality]
  rw [← Category.assoc, whiskerLeft_comp_tensorHom', whiskerLeft_comp_tensorHom', hin,
    ← tensorHom_comp_whiskerLeft', ← tensorHom_comp_whiskerLeft', Category.assoc]

/-- The word of two words joined by two single legs through any name of the end of the list. -/
theorem tubeListIso_hom (B : ι → C) {L L₁ L₂ W : List ι} {i₁ i₂ : ι}
    (hl : L = L₁ ++ i₁ :: (L₂ ++ [i₂])) (h₂ : W = L₂ ++ [i₂]) (h₁ : L = L₁ ++ i₁ :: W) :
    (tubeListIso B hl).hom =
      listObj B L₁ ◁ B i₁ ◁ (listObj B L₂ ◁ (ρ_ (B i₂)).inv ≫
          (castIso B h₂ ≪≫ appIso B L₂ [i₂]).symm.hom) ≫
        (castIso B h₁ ≪≫ appIso B L₁ (i₁ :: W)).symm.hom := by
  subst h₂ hl
  simp [tubeListIso]

/-- A morphism on the second word passes through two threadings one after the other. -/
theorem whiskerLeft_comp_joinThread {P WA WA' Q WB VB WB' Q' : C} (tA : P ⊗ WA ⟶ WA' ⊗ Q)
    (g : WB ⟶ VB) (t : Q ⊗ VB ⟶ WB' ⊗ Q') :
    P ◁ WA ◁ g ≫ joinThread tA (𝟙 Q) t = joinThread tA (𝟙 Q) (Q ◁ g ≫ t) := by
  calc
    _ = 𝟙 _ ⊗≫ ((P ⊗ WA) ◁ g ≫ tA ▷ VB) ⊗≫ WA' ◁ t ⊗≫ 𝟙 _ := by
      dsimp only [joinThread]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [joinThread]
      monoidal

/-- A morphism after the second threading passes through two threadings one after the other. -/
theorem joinThread_comp {P WA WA' Q WB WB' Q' VB' Q'' : C} (tA : P ⊗ WA ⟶ WA' ⊗ Q)
    (t : Q ⊗ WB ⟶ WB' ⊗ Q') (g : WB' ⟶ VB') (e : Q' ⟶ Q'') :
    joinThread tA (𝟙 Q) (t ≫ (g ⊗ₘ e)) = joinThread tA (𝟙 Q) t ≫ ((WA' ◁ g) ⊗ₘ e) := by
  dsimp only [joinThread]
  rw [tensorHom_def, tensorHom_def]
  monoidal

/-- The form of a threading along two words joined by two single legs. -/
theorem joinThread_threadStep_eq {P₀ L L' P₁ K S₁ P₂ M M' P₃ K' W₂ W₂' P₄ P₅ P₆ X X' : C}
    (tA : P₀ ⊗ L ⟶ L' ⊗ P₁) (κ₁ : 𝟙_ C ⟶ S₁ ⊗ P₂) (tB : P₂ ⊗ M ⟶ M' ⊗ P₃)
    {K'' : C} (t₂ : P₃ ⊗ (K' ⊗ 𝟙_ C) ⟶ (K'' ⊗ 𝟙_ C) ⊗ P₄) (b : M ⊗ (K' ⊗ 𝟙_ C) ≅ W₂)
    (b' : M' ⊗ (K'' ⊗ 𝟙_ C) ≅ W₂') (a : L ⊗ (K ⊗ W₂) ≅ X)
    (a' : L' ⊗ (((P₁ ⊗ K) ⊗ S₁) ⊗ W₂') ≅ X') (e₂ : P₄ = P₅) (e₁ : P₅ = P₆) (e₃ : P₄ = P₆) :
    P₀ ◁ (L ◁ K ◁ (M ◁ (ρ_ K').inv ≫ b.hom) ≫ a.hom) ≫ P₀ ◁ a.inv ≫
        joinThread tA (𝟙 _) (threadStep κ₁
          (P₂ ◁ b.inv ≫ joinThread tB (𝟙 _) t₂ ≫ (b'.hom ⊗ₘ eqToHom e₂))) ≫
        (a'.hom ⊗ₘ eqToHom e₁) =
      joinThread tA (𝟙 _) (P₁ ◁ K ◁ M ◁ (ρ_ K').inv ≫
          threadStep κ₁ (joinThread tB (𝟙 _) t₂) ≫
          (((P₁ ⊗ K) ⊗ S₁) ◁ M' ◁ (ρ_ K'').hom) ▷ P₄) ≫
        (((L' ◁ ((P₁ ⊗ K) ⊗ S₁) ◁ (M' ◁ (ρ_ K'').inv ≫ b'.hom)) ≫ a'.hom) ⊗ₘ eqToHom e₃) := by
  subst e₂ e₁
  simp only [eqToHom_refl, tensorHom_id]
  rw [threadStep_whiskerLeft_comp, threadStep_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← reassoc_of% whiskerLeft_comp_joinThread]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc P₀ (L ◁ K ◁ b.hom),
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp,
    reassoc_of% whiskerLeft_comp_joinThread]
  dsimp only [joinThread]
  monoidal

section Map

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F}

/-- The word of the sides of the tube, for any colours of the sides. -/
noncomputable def tubeMapWordIso (h : f ≠ g) (B : D ⊕ Bool → C) :
    listObj (fun d => B (Sum.inl d)) (walk M (base.1 f)) ⊗ (B (Sum.inr false) ⊗
        (listObj (fun d => B (Sum.inl d)) (walk M (base.1 g)) ⊗ B (Sum.inr true))) ≅
      listObj B (walk (tubeMap M base h) (Sum.inl (base.1 f))) :=
  (eqToIso (listObj_eq_of_map (ι := Sum.inl) (fun _ => rfl) rfl) ⊗ᵢ
      whiskerLeftIso (B (Sum.inr false)) (whiskerRightIso
        (eqToIso (listObj_eq_of_map (ι := Sum.inl) (fun _ => rfl) rfl)) (B (Sum.inr true)))) ≪≫
    tubeListIso B (walk_tubeMap M base h)

end Map

variable {A P S : ι → C} (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))

/-- Threading along two words joined by two single legs. -/
theorem thread_tube (n m : ℕ) (i : ι) {N : ℕ}
    (hl : List.iterate s i N = List.iterate s i n ++ s^[n] i ::
      (List.iterate s (s (s^[n] i)) m ++ [s^[m] (s (s^[n] i))]))
    (hP : P (s (s^[m] (s (s^[n] i)))) = P (s^[N] i)) :
    P i ◁ (tubeListIso A hl).hom ≫ thread s κ N i =
      joinThread (thread s κ n i) (𝟙 _)
          (P (s^[n] i) ◁ A (s^[n] i) ◁ listObj A (List.iterate s (s (s^[n] i)) m) ◁
              (ρ_ (A (s^[m] (s (s^[n] i))))).inv ≫
            threadStep (κ (s^[n] i))
              (joinThread (thread s κ m (s (s^[n] i))) (𝟙 _)
                (threadStep (κ (s^[m] (s (s^[n] i))))
                  ((ρ_ (P (s (s^[m] (s (s^[n] i)))))).hom ≫
                    (λ_ (P (s (s^[m] (s (s^[n] i)))))).inv))) ≫
            (((P (s^[n] i) ⊗ A (s^[n] i)) ⊗ S (s^[n] i)) ◁
              listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s (s (s^[n] i)) m) ◁
                (ρ_ _).hom) ▷ _) ≫
        ((tubeListIso (fun j => (P j ⊗ A j) ⊗ S j) hl).hom ⊗ₘ eqToHom hP) := by
  have hN : N = n + (m + 1 + 1) := by
    have := congrArg List.length hl
    simpa [List.length_iterate, Nat.add_assoc] using this
  subst hN
  have hl₂ : List.iterate s (s (s^[n] i)) (m + 1) =
      List.iterate s (s (s^[n] i)) m ++ List.iterate s (s^[m] (s (s^[n] i))) 1 :=
    List.iterate_add _ _ _ _
  have hl₁ : List.iterate s i (n + (m + 1 + 1)) =
      List.iterate s i n ++ List.iterate s (s^[n] i) (m + 1 + 1) :=
    List.iterate_add _ _ _ _
  have hP₂ : P (s^[1] (s^[m] (s (s^[n] i)))) = P (s^[m + 1] (s (s^[n] i))) := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have hP₁ : P (s^[m + 1 + 1] (s^[n] i)) = P (s^[n + (m + 1 + 1)] i) := by
    rw [← Function.iterate_add_apply, Nat.add_comm n]
  rw [thread_eq_joinThread s κ n (m + 1 + 1) _ i hl₁ hP₁]
  change _ ≫ _ ≫ joinThread _ _ (threadStep _ (thread s κ (m + 1) (s (s^[n] i)))) ≫ _ = _
  rw [thread_eq_joinThread s κ m 1 _ _ hl₂ hP₂]
  have h1 : thread (A := A) s κ 1 (s^[m] (s (s^[n] i))) =
      threadStep (κ (s^[m] (s (s^[n] i))))
        ((ρ_ (P (s (s^[m] (s (s^[n] i)))))).hom ≫ (λ_ _).inv) := rfl
  rw [h1, tubeListIso_hom A hl hl₂ hl₁, tubeListIso_hom (fun j => (P j ⊗ A j) ⊗ S j) hl hl₂ hl₁]
  exact joinThread_threadStep_eq (thread s κ n i) (κ (s^[n] i))
    (thread s κ m (s (s^[n] i))) _ (castIso A hl₂ ≪≫ appIso A _ _).symm
    (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl₂ ≪≫ appIso _ _ _).symm
    (castIso A hl₁ ≪≫ appIso A _ _).symm
    (castIso (fun j => (P j ⊗ A j) ⊗ S j) hl₁ ≪≫ appIso _ _ _).symm hP₂ hP₁ hP

/-- A vertex with two words joined by two single legs, dressed along its orbit, through names of
the objects and morphisms along the orbit. -/
theorem dressWord_tube {n m N : ℕ} {i i₁ j i₂ : ι} (hi₁ : s^[n] i = i₁) (hj : s i₁ = j)
    (hi₂ : s^[m] j = i₂)
    (hl : List.iterate s i N = List.iterate s i n ++ i₁ :: (List.iterate s j m ++ [i₂]))
    {P₀ P₁ P₂ P₃ P₄ S₁ S₂ K K' LA LA' LB LB' Q : C}
    (hP₀ : P i = P₀) (hP₁ : P i₁ = P₁) (hP₂ : P j = P₂) (hP₃ : P i₂ = P₃)
    (hP₄ : P (s i₂) = P₄) (hS₁ : S i₁ = S₁) (hS₂ : S i₂ = S₂) (hK : A i₁ = K) (hK' : A i₂ = K')
    (hA : listObj A (List.iterate s i n) = LA)
    (hA' : listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n) = LA')
    (hB : listObj A (List.iterate s j m) = LB)
    (hB' : listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s j m) = LB')
    (he : P (s^[N] i) = P₄)
    (tA : P₀ ⊗ LA ⟶ LA' ⊗ P₁)
    (htA : thread s κ n i = eqToHom (by rw [hP₀, hA]) ≫ tA ≫
      eqToHom (by rw [hi₁, hP₁, hA']))
    (tB : P₂ ⊗ LB ⟶ LB' ⊗ P₃)
    (htB : thread s κ m j = eqToHom (by rw [hP₂, hB]) ≫ tB ≫
      eqToHom (by rw [hi₂, hP₃, hB']))
    (κ₁ : 𝟙_ C ⟶ S₁ ⊗ P₂) (hκ₁ : κ i₁ ≫ eqToHom (by rw [hS₁, hj, hP₂]) = κ₁)
    (κ₂ : 𝟙_ C ⟶ S₂ ⊗ P₄) (hκ₂ : κ i₂ ≫ eqToHom (by rw [hS₂, hP₄]) = κ₂)
    (cl : 𝟙_ C ⟶ P i ⊗ Q) (cl₀ : 𝟙_ C ⟶ P₀ ⊗ Q) (hcl : cl ≫ eqToHom (by rw [hP₀]) = cl₀)
    (ev : P (s^[N] i) ⊗ Q ⟶ 𝟙_ C) (ev₀ : P₄ ⊗ Q ⟶ 𝟙_ C)
    (hev : ev = eqToHom (by rw [he]) ≫ ev₀) (F : 𝟙_ C ⟶ LA ⊗ (K ⊗ (LB ⊗ K'))) :
    dressWord s κ N i cl ev
        (F ≫ eqToHom (by rw [hA, hK, hB, hK']) ≫ (tubeListIso A hl).hom) =
      close cl₀ ev₀ ((ρ_ P₀).inv ≫ P₀ ◁ F ≫
          joinThread tA (𝟙 _) (P₁ ◁ K ◁ LB ◁ (ρ_ K').inv ≫
            threadStep κ₁ (joinThread tB (𝟙 _)
              (threadStep κ₂ ((ρ_ P₄).hom ≫ (λ_ P₄).inv))) ≫
            (((P₁ ⊗ K) ⊗ S₁) ◁ LB' ◁ (ρ_ ((P₃ ⊗ K') ⊗ S₂)).hom) ▷ P₄)) ≫
        eqToHom (by rw [hA', hB', hP₁, hK, hS₁, hP₃, hK', hS₂]) ≫
          (tubeListIso (fun j => (P j ⊗ A j) ⊗ S j) hl).hom := by
  subst hi₁ hj hi₂
  subst hP₀ hP₁ hP₂ hP₃ hP₄ hS₁ hS₂ hK hK' hA hA' hB hB'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at htA htB hκ₁ hκ₂ hcl
  subst htA htB hκ₁ hκ₂ hcl hev
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, dressWord_eq_close,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, thread_tube s κ n m i hl he.symm,
    ← Category.assoc (P i ◁ F), ← Category.assoc (ρ_ (P i)).inv, close_comp_tensorHom,
    eqToHom_whiskerRight, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end ShortProofs.TuraevViroExtended
