/-
Threading through the whole word of a plane tree.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeCarry

/-!
# Threading through the word of a plane tree

If every leaf lets a strand through as a crossing and at every edge the loop around the far end
closes to a scalar while the one around the near end straightens, the value of a threaded word
is the product of these scalars times the value of the word with the strand carried across it.

## Main definitions

* `TreeShape.Carries`: these conditions on the legs before and after the threading.
* `TreeShape.weight`: the product of the scalars.

## Main results

* `TreeShape.thread_value`: threading through the word.
-/

universe w v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms on the legs after a step of threading enter the step. -/
@[reassoc]
theorem threadStep_tensorHom {P A S P' W W' P'' G' R : C} (κ : 𝟙_ C ⟶ S ⊗ P')
    (t : P' ⊗ W ⟶ W' ⊗ P'') (g' : W' ⟶ G') (h : P'' ⟶ R) :
    threadStep (P := P) (A := A) κ t ≫ ((((P ⊗ A) ⊗ S) ◁ g') ⊗ₘ h) =
      threadStep (P := P) (A := A) κ (t ≫ (g' ⊗ₘ h)) := by
  rw [threadStep_comp]
  congr 1
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  monoidal

namespace TreeShape

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {ι : Type t} (s : ι → ι) (z : ι → Center C) {A P S : ι → C}
  (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
  (v : ∀ i, A i ⟶ (z i).1) (e : ∀ i j, A i ⊗ A j ⟶ 𝟙_ C)
  (v' : ∀ i, (P i ⊗ A i) ⊗ S i ⟶ (z i).1)
  (e' : ∀ i j, ((P i ⊗ A i) ⊗ S i) ⊗ ((P j ⊗ A j) ⊗ S j) ⟶ 𝟙_ C) (d : ι → k)

/-- The conditions under which a strand threaded through the word that starts at `i` is carried
across its value: a leaf lets it through as a crossing; at an edge the loop around the far end
closes to `d` and the loop around the near end straightens. -/
def Carries : TreeShape → ι → Prop
  | nil, _ => True
  | leaf r, i => r.Carries (s i) ∧ ∃ h : P i = P (s i),
      (P i ⊗ A i) ◁ κ i ≫ (α_ (P i ⊗ A i) (S i) (P (s i))).inv ≫ v' i ▷ P (s i) =
        (ρ_ (P i ⊗ A i)).hom ≫ P i ◁ v i ≫ ((z i).2.β (P i)).inv ≫ (z i).1 ◁ eqToHom h
  | spike a r, i => a.Carries (s i) ∧ r.Carries (s (a.last s (s i))) ∧
      ∃ (hfar : P (s i) = P (a.last s (s i))) (hnear : P i = P (s (a.last s (s i))))
        (ei : S i ⊗ P (a.last s (s i)) ⟶ 𝟙_ C) (eo : P i ⊗ S (a.last s (s i)) ⟶ 𝟙_ C),
        e' i (a.last s (s i)) = nestPairing ei (e i (a.last s (s i))) eo ∧
        κ i ≫ S i ◁ eqToHom hfar ≫ ei = d i • 𝟙 (𝟙_ C) ∧
        P i ◁ κ (a.last s (s i)) ≫ (α_ _ _ _).inv ≫ eo ▷ P (s (a.last s (s i))) =
          (ρ_ (P i)).hom ≫ eqToHom hnear ≫ (λ_ _).inv

/-- The product of the scalars at the edges of the word that starts at `i`. -/
def weight : TreeShape → ι → k
  | nil, _ => 1
  | leaf r, i => r.weight (s i)
  | spike a r, i => d i * a.weight (s i) * r.weight (s (a.last s (s i)))

variable {s z κ v e v' e' d}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The strand after a word is the strand before it. -/
theorem Carries.strand_eq : ∀ {T : TreeShape} {i : ι},
    T.Carries s z κ v e v' e' d i → P i = P (T.last s i)
  | nil, _, _ => rfl
  | leaf _, _, ⟨hr, h, _⟩ => h.trans hr.strand_eq
  | spike _ _, _, ⟨_, hr, _, hnear, _⟩ => hnear.trans hr.strand_eq

private theorem crossThen_smul (b : Center C) {P G G' R : C} (a : k) (c : P ⊗ G ⟶ G' ⊗ R) :
    crossThen b (a • c) = a • crossThen b c := by
  simp only [crossThen, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

private theorem threadStep_smul' {P A S P' W W' P'' : C} (a : k) (κ : 𝟙_ C ⟶ S ⊗ P')
    (t : P' ⊗ W ⟶ W' ⊗ P'') :
    threadStep (P := P) (A := A) κ (a • t) = a • threadStep (P := P) (A := A) κ t := by
  simp only [threadStep, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

variable (s z κ v e v' e' d)

/-- **Threading through the word of a plane tree.** -/
theorem thread_value : ∀ (T : TreeShape) (n : ℕ) (i : ι) (hT : T.Carries s z κ v e v' e' d i)
    {G G' R : C} (g : listObj A (List.iterate s (T.last s i) n) ⟶ G)
    (g' : listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s (T.last s i) n) ⟶ G')
    (h : P (s^[n] (T.last s i)) ⟶ R) (c : P (T.last s i) ⊗ G ⟶ G' ⊗ R)
    (_ : thread (A := A) s κ n (T.last s i) ≫ (g' ⊗ₘ h) = P (T.last s i) ◁ g ≫ c),
    thread (A := A) s κ (T.len n) i ≫
        (T.value s z v' e' n i g' ⊗ₘ (eqToHom (congrArg P (T.iterate_len s n i)) ≫ h)) =
      T.weight s d i • (P i ◁ T.value s z v e n i g ≫
        crossThen (T.block s z i) (eqToHom hT.strand_eq ▷ G ≫ c))
  | nil, n, i, hT, G, G', R, g, g', h, c, ht => by
    change listObj A (List.iterate s i n) ⟶ G at g
    change listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n) ⟶ G' at g'
    change P (s^[n] i) ⟶ R at h
    change P i ⊗ G ⟶ G' ⊗ R at c
    show thread (A := A) s κ n i ≫ ((g' ≫ (λ_ G').inv) ⊗ₘ (𝟙 _ ≫ h)) =
      (1 : k) • (P i ◁ (g ≫ (λ_ G).inv) ≫ crossThen (𝟙_ (Center C)) (𝟙 (P i) ▷ G ≫ c))
    change thread (A := A) s κ n i ≫ (g' ⊗ₘ h) = P i ◁ g ≫ c at ht
    rw [one_smul, Category.id_comp, id_whiskerRight, Category.id_comp]
    refine Eq.trans ?_ (whiskerLeft_crossThen_unit g c).symm
    rw [← reassoc_of% ht, tensorHom_comp_whiskerRight']
  | leaf r, n, i, hT, G, G', R, g, g', h, c, ht => by
    change listObj A (List.iterate s (r.last s (s i)) n) ⟶ G at g
    change listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s (r.last s (s i)) n) ⟶ G' at g'
    change P (s^[n] (r.last s (s i))) ⟶ R at h
    change P (r.last s (s i)) ⊗ G ⟶ G' ⊗ R at c
    obtain ⟨hr, heq, hv⟩ := hT
    have ih := thread_value r n (s i) hr g g' h c ht
    rw [← Linear.comp_smul] at ih
    have h1 := threadStep_leaf (z i) (κ i) (v i) (v' i) (eqToHom heq) hv
      (thread (A := A) s κ (r.len n) (s i)) _ _ _ _ ih
    show threadStep (κ i) (thread (A := A) s κ (r.len n) (s i)) ≫
        (((v' i ⊗ₘ r.value s z v' e' n (s i) g') ≫ (α_ (z i).1 _ G').inv) ⊗ₘ
          (eqToHom (congrArg P (r.iterate_len s n (s i))) ≫ h)) =
      r.weight s d (s i) • (P i ◁ ((v i ⊗ₘ r.value s z v e n (s i) g) ≫
        (α_ (z i).1 (r.block s z (s i)).1 G).inv) ≫
        crossThen (z i ⊗ r.block s z (s i)) (eqToHom (heq.trans hr.strand_eq) ▷ G ≫ c))
    rw [← tensorHom_comp_whiskerRight', reassoc_of% h1, Linear.comp_smul, crossThen_smul,
      Linear.smul_comp, Linear.comp_smul, whiskerRight_crossThen, ← comp_whiskerRight_assoc,
      eqToHom_trans]
    exact congrArg (_ • ·) (whiskerLeft_crossThen_tensor (z i) _ _ _).symm
  | spike a r, n, i, hT, G, G', R, g, g', h, c, ht => by
    change listObj A (List.iterate s (r.last s (s (a.last s (s i)))) n) ⟶ G at g
    change listObj (fun j => (P j ⊗ A j) ⊗ S j)
      (List.iterate s (r.last s (s (a.last s (s i)))) n) ⟶ G' at g'
    change P (s^[n] (r.last s (s (a.last s (s i))))) ⟶ R at h
    change P (r.last s (s (a.last s (s i)))) ⊗ G ⟶ G' ⊗ R at c
    obtain ⟨ha, hr, hfar, hnear, ei, eo, he, hin, hout⟩ := hT
    have ihr := thread_value r n (s (a.last s (s i))) hr g g' h c ht
    rw [← Linear.comp_smul] at ihr
    have hta : thread (A := A) s κ (r.len n + 1) (a.last s (s i)) ≫
        ((((P (a.last s (s i)) ⊗ A (a.last s (s i))) ⊗ S (a.last s (s i))) ◁
            r.value s z v' e' n (s (a.last s (s i))) g') ⊗ₘ
          (eqToHom (congrArg P (r.iterate_len s n (s (a.last s (s i))))) ≫ h)) =
      P (a.last s (s i)) ◁ (A (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g) ≫
        (r.weight s d (s (a.last s (s i))) • threadStep (κ (a.last s (s i)))
          (crossThen (r.block s z (s (a.last s (s i)))) (eqToHom hr.strand_eq ▷ G ≫ c))) := by
      refine (threadStep_tensorHom (κ _) (thread (A := A) s κ (r.len n) _) _ _).trans ?_
      refine (congrArg (threadStep (κ _)) ihr).trans ?_
      rw [Linear.comp_smul, threadStep_smul', threadStep_whiskerLeft_comp, Linear.comp_smul]
    have iha := thread_value a (r.len n + 1) (s i) ha _ _ _ _ hta
    rw [Linear.comp_smul, crossThen_smul, Linear.comp_smul, smul_smul] at iha
    have h2 := threadStep_spike (k := k) (a.block s z (s i)) (A := A i)
      (A' := A (a.last s (s i))) (κ i) (κ (a.last s (s i))) (eqToHom ha.strand_eq) ei
      (e i (a.last s (s i))) eo (eqToHom hnear) (d i) hin hout
      (crossThen (r.block s z (s (a.last s (s i)))) (eqToHom hr.strand_eq ▷ G ≫ c))
    have hp : eqToHom (congrArg P ((spike a r).iterate_len s n i)) ≫ h =
        eqToHom (congrArg P (a.iterate_len s (r.len n + 1) (s i))) ≫
          eqToHom (congrArg P (r.iterate_len s n (s (a.last s (s i))))) ≫ h :=
      ((congrArg (· ≫ h) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _))
    show threadStep (κ i) (thread (A := A) s κ (a.len (r.len n + 1)) (s i)) ≫
        (((((P i ⊗ A i) ⊗ S i) ◁ a.value s z v' e' (r.len n + 1) (s i) _) ≫
            crossPair (a.block s z (s i)) (e' i (a.last s (s i))) _ ≫
            (α_ (a.block s z (s i)).1 _ G').inv) ⊗ₘ _) = _
    rw [hp, ← tensorHom_comp_whiskerRight', threadStep_tensorHom_assoc, iha, threadStep_smul',
      threadStep_whiskerLeft_comp, Linear.smul_comp]
    simp only [he]
    rw [comp_whiskerRight, Category.assoc, reassoc_of% h2]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
    rw [whiskerRight_crossThen, ← comp_whiskerRight_assoc, eqToHom_trans]
    refine congrArg₂ (· • ·) (show _ = d i * a.weight s d (s i) *
      r.weight s d (s (a.last s (s i))) by ring) ?_
    refine Eq.trans ?_ ((congrArg (fun f => P i ◁ f ≫ _) (Category.assoc _ _ _).symm).trans
      (whiskerLeft_crossThen_tensor (a.block s z (s i)) (r.block s z (s (a.last s (s i))))
        (A i ◁ a.value s z v e (r.len n + 1) (s i)
            (A (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g) ≫
          crossPair (a.block s z (s i)) (e i (a.last s (s i))) _)
        (eqToHom (hnear.trans hr.strand_eq) ▷ G ≫ c))).symm
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end TreeShape

end ShortProofs.TuraevViroExtended
