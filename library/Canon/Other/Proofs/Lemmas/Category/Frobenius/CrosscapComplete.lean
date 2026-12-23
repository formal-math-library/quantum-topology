import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapMap
import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapWhisker

/-!
# Completeness of operations, involution and crosscap along a faithful functor

Let a faithful monoidal functor compare the operations, the involution and the crosscap of two
objects. If at the second object every state of a power is a composite of operations and closed
surfaces are separated, then every state of a power of the first object is a composite. The
braidings need not correspond: closed tests on normal states need no exchange of factors, and
they determine the data of a normal state.

## Main results

* `FrobeniusWord.IsCrosscapHom.normalState`: normal states are composites.
* `FrobeniusWord.CrosscapComparison.isCrosscap`: the relations go to the second object.
* `FrobeniusWord.CrosscapComparison.map_normalState`: so do normal states.
* `FrobeniusWord.CrosscapComparison.isCrosscapHom_of_states`: completeness.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open CategoryTheory.Functor.OplaxMonoidal (δ)

namespace Canon.FrobeniusWord

universe v v' u u'

section States

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}
  [MonObj A] [ComonObj A]

/-- Copying the factor at a place is the value of a word. -/
theorem IsValue.split : ∀ {n : ℕ} (j : Fin n), IsValue (FrobeniusWord.split A j) := by
  intro n
  induction n with
  | zero => exact fun j ↦ j.elim0
  | succ n ih =>
    intro j
    cases j using Fin.cases with
    | zero => exact ⟨.comul n, rfl⟩
    | succ j =>
      rw [split_succ]
      exact (ih j).lift.comp (IsValue.swapAt (0 : Fin (n + 1)))

/-- Maps of indices act as values of words. -/
theorem IsValue.comulMap : ∀ {n r : ℕ} (f : Fin n → Fin r),
    IsValue (FrobeniusWord.comulMap A f)
  | 0, 0, _ => IsValue.id 0
  | 0, _ + 1, _ => .comp ⟨.counit _, rfl⟩ (IsValue.comulMap Fin.elim0)
  | _ + 1, _, f => (IsValue.split (f 0)).comp (IsValue.comulMap (f ∘ Fin.succ)).lift

variable {φ : A ⟶ A} {θ : 𝟙_ C ⟶ A}

/-- A new factor in the state of a type is a composite. -/
theorem IsCrosscapHom.consState [IsFrobeniusObj A] : ∀ (a : CrosscapLabel) (n : ℕ),
    IsCrosscapHom φ θ (FrobeniusWord.consState A (CrosscapLabel.state θ a) n)
  | .orientable 0, n => .word (.unit n)
  | .orientable (g + 1), n => by
    rw [CrosscapLabel.state, genusState, ← consState_mapHead,
      ← comulHead_mapHead_mulHead (p := 𝟙 A) (q := 𝟙 A) (t := handle A) (by simp [handle]),
      mapHead_id, mapHead_id, lift_id, Category.id_comp, Category.id_comp]
    exact (IsCrosscapHom.consState (.orientable g) n).comp
      ((IsCrosscapHom.word (.comul n)).comp (.word (.mul n)))
  | .nonorientable 0, n => .crosscap n
  | .nonorientable (j + 1), n => by
    rw [CrosscapLabel.state, CrosscapLabel.crosscaps, ← consState_consState_mulHead]
    exact (IsCrosscapHom.consState (.nonorientable j) n).comp
      ((IsCrosscapHom.crosscap (n + 1)).comp (.word (.mul n)))

/-- Factors in states of types are a composite. -/
theorem IsCrosscapHom.stateProd [IsFrobeniusObj A] : ∀ {r : ℕ} (m : Fin r → CrosscapLabel),
    IsCrosscapHom φ θ (FrobeniusWord.stateProd A (CrosscapLabel.state θ ∘ m))
  | 0, _ => .word (.id 0)
  | _ + 1, m => by
    rw [stateProd_succ]
    exact (IsCrosscapHom.stateProd (m ∘ Fin.succ)).comp (IsCrosscapHom.consState (m 0) _)

/-- A normal state is a composite. -/
theorem IsCrosscapHom.normalState [IsFrobeniusObj A] {n r : ℕ} (f : Fin n → Fin r)
    (m : Fin r → CrosscapLabel) (e : Fin n → Bool) :
    IsCrosscapHom φ θ (FrobeniusWord.normalState φ θ f m e) :=
  (IsCrosscapHom.stateProd m).comp
    (((IsValue.comulMap f).isCrosscapHom φ θ).comp (.pointwise φ θ e))

/-- Copying the only factor twice is the coproduct. -/
theorem comulMap_two [IsFrobeniusObj A] [IsCommMonObj A] :
    FrobeniusWord.comulMap A (fun _ : Fin 2 ↦ (0 : Fin 1)) = comulHead A 0 := by
  rw [comulMap_succ, split_zero, show (fun _ : Fin 2 ↦ (0 : Fin 1)) ∘ Fin.succ = _root_.id
    from funext fun _ ↦ Subsingleton.elim _ _, comulMap_id, lift_id, Category.comp_id]

end States

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {A : C} {B : D} [MonObj A] [ComonObj A]
  [MonObj B] [ComonObj B] {i : F.obj A ≅ B} {φ : A ⟶ A} {θ : 𝟙_ C ⟶ A} {φ' : B ⟶ B}
  {θ' : 𝟙_ D ⟶ B}

namespace CrosscapComparison

variable (h : CrosscapComparison F i φ θ φ' θ')
include h

/-- The functor carries products of the first two factors to products. -/
theorem map_mulHead (n : ℕ) : F.map (mulHead A n) ≫ powMap F i (n + 1) =
    powMap F i (n + 1 + 1) ≫ mulHead B n := by
  have key {P : C} {P' : D} (p : F.obj P ⟶ P') :
      F.map ((α_ A A P).inv ≫ μ[A] ▷ P) ≫ δ F A P ≫ (i.hom ⊗ₘ p) =
        (δ F A (A ⊗ P) ≫ (i.hom ⊗ₘ (δ F A P ≫ (i.hom ⊗ₘ p)))) ≫
          (α_ B B P').inv ≫ μ[B] ▷ P' := by
    have e : i.hom ⊗ₘ (δ F A P ≫ (i.hom ⊗ₘ p)) =
        F.obj A ◁ δ F A P ≫ (i.hom ⊗ₘ (i.hom ⊗ₘ p)) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [e, Functor.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc]
    simp only [Category.assoc]
    rw [associator_inv_naturality_assoc,
      Functor.OplaxMonoidal.associativity_inv_assoc]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, h.mul]
  exact key _

/-- The involution at the second object is a morphism of monoids. -/
theorem isMonHom [IsMonHom φ] : IsMonHom φ' where
  one_hom := by
    rw [← h.one, Category.assoc, Category.assoc, ← h.involution, ← F.map_comp_assoc,
      IsMonHom.one_hom φ]
  mul_hom := by
    rw [← cancel_epi (i.hom ⊗ₘ i.hom), ← cancel_epi (δ F A A), ← reassoc_of% h.mul,
      ← h.involution, ← F.map_comp_assoc, IsMonHom.mul_hom φ, F.map_comp_assoc, h.mul,
      ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc, h.involution,
      ← tensorHom_comp_tensorHom_assoc]

/-- The involution at the second object is a morphism of comonoids. -/
theorem isComonHom [IsComonHom φ] : IsComonHom φ' where
  hom_counit := by
    rw [← cancel_epi i.hom, ← reassoc_of% h.involution, ← h.counit, ← F.map_comp_assoc,
      IsComonHom.hom_counit φ]
  hom_comul := by
    rw [← cancel_epi i.hom, ← reassoc_of% h.involution, ← reassoc_of% h.comul, ← h.comul,
      ← F.map_comp_assoc, IsComonHom.hom_comul φ, F.map_comp_assoc,
      ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, h.involution,
      ← tensorHom_comp_tensorHom]

/-- The relations of an involution and a crosscap hold at the second object. -/
theorem isCrosscap (hA : IsCrosscap φ θ) : IsCrosscap φ' θ' where
  involutive := by
    rw [← cancel_epi i.hom, ← reassoc_of% h.involution, ← h.involution, ← F.map_comp_assoc,
      hA.involutive, F.map_id, Category.id_comp, Category.comp_id]
  fixed := by
    rw [← h.crosscap, Category.assoc, Category.assoc, ← h.involution, ← F.map_comp_assoc, hA.fixed]
  absorb := by
    rw [← cancel_epi i.hom, ← reassoc_of% h.involution, ← h.map_mulBy h.crosscap,
      ← F.map_comp_assoc, hA.absorb]
  sq := by
    rw [← h.one, ← h.crosscap, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← h.map_mulBy rfl, ← reassoc_of% h.comul, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, ← h.involution,
      ← F.map_comp_assoc, hA.sq]
    have e : i.hom ⊗ₘ (F.map φ ≫ i.hom) = (F.obj A ◁ F.map φ) ≫ (i.hom ⊗ₘ i.hom) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [e, Category.assoc, Functor.OplaxMonoidal.δ_natural_right_assoc, ← h.mul,
      F.map_comp_assoc, F.map_comp_assoc, F.map_comp_assoc]

variable [SymmetricCategory C] [SymmetricCategory D] [IsFrobeniusObj A] [IsCommMonObj A]
  [IsFrobeniusObj B] [IsCommMonObj B]

/-- The functor carries maps of indices keeping the order to maps of indices. -/
theorem map_comulMap_of_strictMono : ∀ {r n : ℕ} (g : Fin n → Fin r), StrictMono g →
    F.map (comulMap A g) ≫ powMap F i n = powMap F i r ≫ comulMap B g := by
  intro r
  induction r with
  | zero =>
    intro n g _
    cases n with
    | zero => exact h.map_discard 0
    | succ n => exact (g 0).elim0
  | succ r ih =>
    intro n g hg
    cases n with
    | zero => exact h.map_discard _
    | succ n =>
      by_cases h₀ : g 0 = 0
      · have hne : ∀ j : Fin n, g j.succ ≠ 0 := fun j e ↦
          (hg (Fin.succ_pos j)).ne (h₀.trans e.symm)
        have hs : ∀ j : Fin n, g j.succ = ((g j.succ).pred (hne j)).succ := fun j ↦
          (Fin.succ_pred _ _).symm
        rw [comulMap_cons (A := A) g _ h₀ hs, comulMap_cons (A := B) g _ h₀ hs]
        exact powMap_lift
          (ih _ fun _ _ hjk ↦ Fin.pred_lt_pred_iff.2 (hg (Fin.succ_lt_succ_iff.2 hjk)))
      · have hne : ∀ j, g j ≠ 0 := fun j e ↦ by
          rcases eq_or_ne j 0 with rfl | hj
          · exact h₀ e
          · exact Fin.not_lt_zero _ (e ▸ hg (Fin.pos_of_ne_zero hj))
        have hs : g = Fin.succ ∘ fun j ↦ (g j).pred (hne j) :=
          funext fun j ↦ (Fin.succ_pred _ _).symm
        rw [hs, comulMap_succ_comp, comulMap_succ_comp, Functor.map_comp, Category.assoc,
          ih _ fun _ _ hjk ↦ Fin.pred_lt_pred_iff.2 (hg hjk), ← Category.assoc, h.map_counitHead,
          Category.assoc]

variable [IsMonHom φ] [IsComonHom φ]

/-- If closed surfaces are separated at the second object and its states are composites, the
functor carries normal states to normal states with the same data. -/
theorem map_normalState (hA : IsCrosscap φ θ) (hsep : IsSeparating θ')
    (hB : ∀ {n : ℕ} (y : tensorPow B 0 ⟶ tensorPow B n), IsCrosscapHom φ' θ' y) {n r : ℕ}
    (f : Fin n → Fin r) (m : Fin r → CrosscapLabel) (e : Fin n → Bool) :
    F.map (normalState φ θ f m e) ≫ powMap F i n = powMap F i 0 ≫ normalState φ' θ' f m e := by
  have := h.isMonHom
  have := h.isComonHom
  have hB' := h.isCrosscap hA
  have := isIso_powMap (F := F) (i := i) 0
  obtain ⟨r', f', m', e', he⟩ := (hB (inv (powMap F i 0) ≫ F.map (normalState φ θ f m e) ≫
    powMap F i n)).exists_normalState hB'
  rw [IsIso.inv_comp_eq] at he
  have test {T : tensorPow A n ⟶ tensorPow A 0} {T' : tensorPow B n ⟶ tensorPow B 0}
      (hT : F.map T ≫ powMap F i 0 = powMap F i n ≫ T') {s : ℕ} {l : Fin s → CrosscapLabel}
      {s' : ℕ} {l' : Fin s' → CrosscapLabel}
      (hl : normalState φ θ f m e ≫ T = scalarState θ l)
      (hl' : normalState φ' θ' f' m' e' ≫ T' = scalarState θ' l') :
      ∃ σ : Fin s ≃ Fin s', l' ∘ σ = l := by
    refine hsep l l' ((cancel_epi (powMap F i 0)).1 ?_)
    rw [← h.map_scalarState, ← hl, Functor.map_comp, Category.assoc, hT, reassoc_of% he, hl']
  have hmark (w : Fin n → CrosscapLabel) :
      F.map (pointwise A (fun j ↦ mulBy (CrosscapLabel.state θ (w j))) ≫ discard A n) ≫
          powMap F i 0 =
        powMap F i n ≫ pointwise B (fun j ↦ mulBy (CrosscapLabel.state θ' (w j))) ≫
          discard B n := by
    rw [Functor.map_comp, Category.assoc, h.map_discard,
      reassoc_of% (powMap_pointwise fun j ↦ h.map_mulBy (h.map_state (w j)))]
  have hpair {j k : Fin n} (hjk : j < k) :
      F.map (comulMap A ![j, k] ≫ mulHead A 0 ≫ counitHead A 0) ≫ powMap F i 0 =
        powMap F i n ≫ comulMap B ![j, k] ≫ mulHead B 0 ≫ counitHead B 0 := by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h.map_counitHead,
      reassoc_of% (h.map_mulHead 0),
      reassoc_of% (h.map_comulMap_of_strictMono ![j, k]
        (Fin.strictMono_iff_lt_succ.2 fun x ↦ by fin_cases x; exact hjk))]
  obtain ⟨σ, d, hf, hm, hd⟩ := exists_data_of_labels
    (fun w ↦ test (hmark w) (normalState_markers hA f w m e)
      (normalState_markers hB' f' w m' e'))
    fun j k hjk hjk' ↦ by
      rcases lt_trichotomy j k with hlt | rfl | hlt
      · exact test (hpair hlt) (normalState_pair hA f m e hjk)
          (normalState_pair hB' f' m' e' hjk')
      · refine test ?_ (normalState_pair hA f m e hjk) (normalState_pair hB' f' m' e' hjk')
        have hjj : ![j, j] = (fun _ : Fin 1 ↦ j) ∘ (fun _ : Fin 2 ↦ 0) :=
          funext fun x ↦ by fin_cases x <;> rfl
        rw [hjj, ← comulMap_comp, ← comulMap_comp, comulMap_two, comulMap_two, Functor.map_comp,
          Functor.map_comp,
          Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, h.map_counitHead,
          reassoc_of% (h.map_mulHead 0), reassoc_of% (h.map_comulHead 0),
          reassoc_of% (h.map_comulMap_of_strictMono (fun _ : Fin 1 ↦ j)
            (Subsingleton.strictMono _)), Category.assoc]
      · simpa only [← hjk, ← hjk', eq_comm] using
          test (hpair hlt) (normalState_pair hA f m e hjk.symm)
            (normalState_pair hB' f' m' e' hjk'.symm)
  rw [he, ← normalState_eq_of_data hB' σ d hf hm hd]

/-- Completeness is reflected by a faithful functor. -/
theorem isCrosscapHom_of_states [F.Faithful] (hA : IsCrosscap φ θ) (hsep : IsSeparating θ')
    (hB : ∀ {n : ℕ} (y : tensorPow B 0 ⟶ tensorPow B n), IsCrosscapHom φ' θ' y) {n : ℕ}
    (x : tensorPow A 0 ⟶ tensorPow A n) : IsCrosscapHom φ θ x := by
  have := h.isMonHom
  have := h.isComonHom
  have := isIso_powMap (F := F) (i := i) 0
  have := isIso_powMap (F := F) (i := i) n
  obtain ⟨r, f, m, e, he⟩ := (hB (inv (powMap F i 0) ≫ F.map x ≫ powMap F i n)).exists_normalState
    (h.isCrosscap hA)
  rw [IsIso.inv_comp_eq, ← h.map_normalState hA hsep hB, cancel_mono] at he
  exact F.map_injective he ▸ IsCrosscapHom.normalState f m e

end CrosscapComparison

end Canon.FrobeniusWord
