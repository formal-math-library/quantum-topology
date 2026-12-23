import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapNormal
import Mathlib.Combinatorics.Colex

/-!
# Closed surfaces tell normal states apart

If the closed normal states, the products of the scalars of the types of components, determine
these types, then every normal state determines its components, their types, the factors on each
and the relative reflections on the orientable ones: markers of handles on the factors tell the
components apart, and two factors of one component multiply to a crosscap or not. So an equation
between normal states in such a category holds for every involution with a crosscap.

## Main definitions

* `FrobeniusWord.scalarState`, `FrobeniusWord.IsSeparating`.

## Main results

* `FrobeniusWord.exists_data_of_labels`, `FrobeniusWord.exists_data_of_map_normalState_eq`,
  `FrobeniusWord.normalState_eq_of_data`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u w w'

namespace CrosscapLabel

/-- Twice the genus, or the number of crosscaps. -/
def defect : CrosscapLabel → ℕ
  | orientable g => 2 * g
  | nonorientable j => j + 1

theorem defect_mul (a b : CrosscapLabel) : (a * b).defect = a.defect + b.defect := by
  cases a <;> cases b <;> show defect (_ : CrosscapLabel) = _ <;> simp only [defect] <;> omega

theorem isNonorientable_mul (a b : CrosscapLabel) :
    (a * b).IsNonorientable ↔ a.IsNonorientable ∨ b.IsNonorientable := by
  cases a <;> cases b <;> show IsNonorientable (_ : CrosscapLabel) ↔ _ <;> simp [IsNonorientable]

instance : DecidablePred IsNonorientable
  | orientable _ => inferInstanceAs (Decidable False)
  | nonorientable _ => inferInstanceAs (Decidable True)

theorem ext_defect {a b : CrosscapLabel} (hd : a.defect = b.defect)
    (hn : a.IsNonorientable ↔ b.IsNonorientable) : a = b := by
  cases a <;> cases b <;> simp only [IsNonorientable, defect] at * <;> grind

end CrosscapLabel

/-- The types of components after markers `w` are put on the factors. -/
def addLabels : ∀ {n r : ℕ}, (Fin n → Fin r) → (Fin n → CrosscapLabel) →
    (Fin r → CrosscapLabel) → (Fin r → CrosscapLabel)
  | 0, _, _, _, m => m
  | _ + 1, _, f, w, m =>
    addLabels (f ∘ Fin.succ) (w ∘ Fin.succ) (Function.update m (f 0) (w 0 * m (f 0)))

theorem defect_addLabels : ∀ {n r : ℕ} (f : Fin n → Fin r) (w : Fin n → CrosscapLabel)
    (m : Fin r → CrosscapLabel) (j : Fin r),
    (addLabels f w m j).defect = (m j).defect + ∑ i with f i = j, (w i).defect := by
  intro n
  induction n with
  | zero => intro r f w m j; simp [addLabels]
  | succ n ih =>
    intro r f w m j
    rw [addLabels, ih, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
    rcases eq_or_ne j (f 0) with rfl | hj
    · simp only [Function.update_self, CrosscapLabel.defect_mul, ↓reduceIte, Function.comp_apply]
      omega
    · simp [Function.update_of_ne hj, hj.symm]

theorem isNonorientable_addLabels : ∀ {n r : ℕ} (f : Fin n → Fin r) (w : Fin n → CrosscapLabel)
    (m : Fin r → CrosscapLabel) (j : Fin r), (∀ i, ¬(w i).IsNonorientable) →
    ((addLabels f w m j).IsNonorientable ↔ (m j).IsNonorientable) := by
  intro n
  induction n with
  | zero => intro r f w m j _; rfl
  | succ n ih =>
    intro r f w m j hw
    rw [addLabels, ih (f ∘ Fin.succ) (w ∘ Fin.succ) _ _ fun i ↦ hw i.succ]
    rcases eq_or_ne j (f 0) with rfl | hj
    · rw [Function.update_self, CrosscapLabel.isNonorientable_mul, or_iff_right (hw 0)]
    · rw [Function.update_of_ne hj]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A] [ComonObj A]
  {φ : A ⟶ A} {θ : 𝟙_ C ⟶ A}

/-- The product of the scalars of types of components. -/
def scalarState (θ : 𝟙_ C ⟶ A) {r : ℕ} (m : Fin r → CrosscapLabel) :
    tensorPow A 0 ⟶ tensorPow A 0 :=
  stateProd A (CrosscapLabel.state θ ∘ m) ≫ discard A r

/-- The products of the scalars of types determine the types. -/
def IsSeparating (θ : 𝟙_ C ⟶ A) : Prop :=
  ∀ {r r' : ℕ} (m : Fin r → CrosscapLabel) (m' : Fin r' → CrosscapLabel),
    scalarState θ m = scalarState θ m' → ∃ σ : Fin r ≃ Fin r', m' ∘ σ = m

variable [SymmetricCategory C] [IsFrobeniusObj A] [IsCommMonObj A] [IsMonHom φ] [IsComonHom φ]

/-- Markers on all factors close a normal state to a scalar. -/
theorem normalState_markers (h : IsCrosscap φ θ) : ∀ {n r : ℕ} (f : Fin n → Fin r)
    (w : Fin n → CrosscapLabel) (m : Fin r → CrosscapLabel) (e : Fin n → Bool),
    normalState φ θ f m e ≫ pointwise A (fun i ↦ mulBy (CrosscapLabel.state θ (w i))) ≫
        discard A n = scalarState θ (addLabels f w m) := by
  intro n
  induction n with
  | zero =>
    intro r f w m e
    show (stateProd A _ ≫ comulMap A f ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = scalarState θ m
    simp only [Category.comp_id]
    rfl
  | succ n ih =>
    intro r f w m e
    set T := mulBy (CrosscapLabel.state θ (w 0))
    rw [show scalarState θ (addLabels f w m) = scalarState θ (addLabels (f ∘ Fin.succ)
      (w ∘ Fin.succ) (Function.update m (f 0) (w 0 * m (f 0)))) from rfl,
      ← ih (f ∘ Fin.succ) (w ∘ Fin.succ) _ (e ∘ Fin.succ), normalState, normalState]
    have hu : stateProd A (CrosscapLabel.state θ ∘ Function.update m (f 0) (w 0 * m (f 0))) =
        stateProd A (CrosscapLabel.state θ ∘ m) ≫
          pointwise A (Function.update (fun _ ↦ 𝟙 A) (f 0) T) := by
      rw [stateProd_pointwise]
      congr 1
      funext c
      rcases eq_or_ne c (f 0) with rfl | hc
      · simp only [Function.comp_apply, Function.update_self, T]
        exact CrosscapLabel.state_mul h _ _
      · simp [Function.update_of_ne hc]
    rw [hu]
    simp only [Category.assoc]
    have hb : twist φ (e 0) ≫ T = T ≫ twist φ (e 0) := by
      cases e 0
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · show φ ≫ T = T ≫ φ
        rw [mulBy_hom, CrosscapLabel.state_fixed h]
    rw [pointwise_succ (twist φ ∘ e), pointwise_succ (fun i ↦ mulBy (CrosscapLabel.state θ (w i))),
      discard]
    simp only [Category.assoc]
    rw [lift_mapHead_assoc, ← mapHead_comp_assoc, lift_counitHead_assoc, lift_counitHead_assoc,
      Function.comp_apply, hb, mapHead_comp_assoc, mapHead_counitHead_assoc (twist_counit _),
      ← pointwise_update_zero T, ← Category.assoc (comulMap A f), ← mulBy_comulMap, Category.assoc,
      comulMap_succ f, Category.assoc, lift_counitHead_assoc, split_counitHead_assoc]
    rfl

/-- Reading two factors. -/
theorem normalState_pair (h : IsCrosscap φ θ) {n r : ℕ} (f : Fin n → Fin r)
    (m : Fin r → CrosscapLabel) (e : Fin n → Bool) {i k : Fin n} (hik : f i = f k) :
    normalState φ θ f m e ≫ comulMap A ![i, k] ≫ mulHead A 0 ≫ counitHead A 0 =
      scalarState θ (Function.update m (f i)
        ((if e i = e k then .orientable 1 else .nonorientable 1) * m (f i))) := by
  obtain ⟨H, hH, ht⟩ := exists_comul_twist_mul h (e i) (e k)
  rw [← hH, normalState, Category.assoc, Category.assoc,
    ← Category.assoc (pointwise A (twist φ ∘ e)),
    pointwise_comulMap ![i, k] (twist φ ∘ e) (fun c ↦ twist_counit (e c))
      (fun c ↦ twist_comul (e c)),
    Category.assoc, comulMap_comp_assoc]
  have hc : comulMap A (f ∘ ![i, k]) = comulMap A (fun _ : Fin 1 ↦ f i) ≫ comulHead A 0 := by
    rw [← split_zero, comulMap_split, comulMap_succ]
    congr 3
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [hik]
  rw [hc, show pointwise A ((twist φ ∘ e) ∘ ![i, k]) =
    mapHead A (twist φ (e i)) 1 ≫ lift A (mapHead A (twist φ (e k)) 0) from by
      rw [pointwise_succ, pointwise_succ]
      simp only [Function.comp_apply]
      rw [show pointwise A (n := 0) _ = 𝟙 _ from rfl, lift_id, Category.comp_id]
      rfl]
  simp only [Category.assoc]
  rw [comulHead_mapHead_mulHead_assoc ht, mapHead_comp_assoc,
    mapHead_counitHead (twist_counit _)]
  have := normalState_markers h (fun _ : Fin 1 ↦ f i) (fun _ ↦ H) m (fun _ ↦ false)
  rw [show addLabels (fun _ : Fin 1 ↦ f i) (fun _ ↦ H) m = Function.update m (f i) (H * m (f i))
    from rfl, normalState, show twist φ ∘ (fun _ : Fin 1 ↦ false) = fun _ ↦ 𝟙 A from rfl,
    pointwise_one, Category.comp_id, Category.assoc] at this
  rw [← this, pointwise_succ, show pointwise A (n := 0) _ = 𝟙 _ from rfl, lift_id,
    Category.comp_id]
  exact congrArg _ (congrArg _ (congrArg _ (Category.comp_id _).symm))

/-- The types after markers and after joining two factors of a component determine the
components, their types and the relative reflections on the orientable ones. -/
theorem exists_data_of_labels {n r r' : ℕ}
    {f : Fin n → Fin r} {m : Fin r → CrosscapLabel} {e : Fin n → Bool} {f' : Fin n → Fin r'}
    {m' : Fin r' → CrosscapLabel} {e' : Fin n → Bool}
    (hmark : ∀ w : Fin n → CrosscapLabel, ∃ σ : Fin r ≃ Fin r',
      addLabels f' w m' ∘ σ = addLabels f w m)
    (hpair : ∀ i k, f i = f k → f' i = f' k → ∃ σ : Fin r ≃ Fin r',
      Function.update m' (f' i)
          ((if e' i = e' k then .orientable 1 else .nonorientable 1) * m' (f' i)) ∘ σ =
        Function.update m (f i)
          ((if e i = e k then .orientable 1 else .nonorientable 1) * m (f i))) :
    ∃ (σ : Fin r ≃ Fin r') (d : Fin r → Bool), (∀ i, f' i = σ (f i)) ∧ m' ∘ σ = m ∧
      ∀ i, ¬(m (f i)).IsNonorientable → e' i = xor (d (f i)) (e i) := by
  classical
  let N := ∑ j, (m j).defect + ∑ j, (m' j).defect + 1
  let w : Fin n → CrosscapLabel := fun i ↦ .orientable (N * 2 ^ (i : ℕ))
  obtain ⟨σ, hσ⟩ := hmark w
  have hw : ∀ {s : ℕ} (g : Fin n → Fin s) (j : Fin s),
      ∑ i with g i = j, (w i).defect = 2 * N * ∑ i with g i = j, 2 ^ (i : ℕ) := fun g j ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [w, CrosscapLabel.defect, mul_assoc]
  have key : ∀ j, (m j).defect = (m' (σ j)).defect ∧
      ∀ i, f i = j ↔ f' i = σ j := fun j ↦ by
    have e₁ := congrArg CrosscapLabel.defect (congrFun hσ j)
    rw [Function.comp_apply, defect_addLabels, defect_addLabels, hw, hw] at e₁
    set S := ∑ i with f i = j, 2 ^ (i : ℕ)
    set S' := ∑ i with f' i = σ j, 2 ^ (i : ℕ)
    have b₁ : (m j).defect < 2 * N := by
      have := Finset.single_le_sum (f := fun j ↦ (m j).defect) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
      simp only [N]
      omega
    have b₂ : (m' (σ j)).defect < 2 * N := by
      have := Finset.single_le_sum (f := fun j ↦ (m' j).defect) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (σ j))
      simp only [N]
      omega
    have hd : (m j).defect = (m' (σ j)).defect := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b₁, Nat.mod_eq_of_lt b₂] using
        (congrArg (· % (2 * N)) e₁).symm
    refine ⟨hd, fun i ↦ ?_⟩
    have hS : S = S' :=
      (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * N) (by omega)).symm
    have himg : ({i | f i = j} : Finset (Fin n)).image Fin.val =
        ({i | f' i = σ j} : Finset (Fin n)).image Fin.val := by
      refine Finset.geomSum_injective le_rfl ?_
      show ∑ i ∈ _, 2 ^ i = ∑ i ∈ _, 2 ^ i
      rw [Finset.sum_image fun _ _ _ _ ↦ Fin.ext, Finset.sum_image fun _ _ _ _ ↦ Fin.ext]
      exact hS
    have hset := Finset.image_injective Fin.val_injective himg
    simpa using Finset.ext_iff.1 hset i
  have hf : ∀ i, f' i = σ (f i) := fun i ↦ ((key (f i)).2 i).1 rfl
  have hn : ∀ j, (m j).IsNonorientable ↔ (m' (σ j)).IsNonorientable := fun j ↦ by
    rw [← isNonorientable_addLabels f w m j (fun _ ↦ _root_.id), ← congrFun hσ j,
      Function.comp_apply,
      isNonorientable_addLabels f' w m' (σ j) (fun _ ↦ _root_.id)]
  have hm : m' ∘ σ = m := funext fun j ↦
    (CrosscapLabel.ext_defect (key j).1 (hn j)).symm
  -- two factors of an orientable component
  have hbits : ∀ i k, f i = f k → ¬(m (f i)).IsNonorientable →
      (e i = e k ↔ e' i = e' k) := fun i k hik hi ↦ by
    obtain ⟨τ, hτ⟩ := hpair i k hik (by rw [hf, hf, hik])
    let count {s : ℕ} (v : Fin s → CrosscapLabel) : ℕ :=
      ({j | (v j).IsNonorientable} : Finset (Fin s)).card
    have hcomp : ∀ {s s' : ℕ} (v : Fin s' → CrosscapLabel) (τ : Fin s ≃ Fin s'),
        count (v ∘ τ) = count v := fun v τ ↦
      Finset.card_equiv τ (by simp)
    have hcount : ∀ {s : ℕ} (v : Fin s → CrosscapLabel) (c : Fin s) (a b : Bool),
        ¬(v c).IsNonorientable →
        count (Function.update v c ((if a = b then .orientable 1 else .nonorientable 1) * v c)) =
          count v + if a = b then 0 else 1 := fun {s} v c a b hc ↦ by
      simp only [count]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, add_zero]
        refine congrArg _ (Finset.filter_congr fun j _ ↦ ?_)
        rcases eq_or_ne j c with rfl | hj
        · rw [Function.update_self, CrosscapLabel.isNonorientable_mul]
          exact or_iff_right _root_.id
        · rw [Function.update_of_ne hj]
      · simp only [hab, ↓reduceIte]
        rw [← Finset.card_insert_of_notMem (a := c) (s := {j | (v j).IsNonorientable})
          (by simp [hc])]
        refine congrArg _ (Finset.ext fun j ↦ ?_)
        rcases eq_or_ne j c with rfl | hj
        · refine iff_of_true ?_ (Finset.mem_insert_self _ _)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
          exact (CrosscapLabel.isNonorientable_mul _ _).2 (Or.inl trivial)
        · simp [hj]
    have hi' : ¬(m' (f' i)).IsNonorientable := by
      rw [hf, ← hn]
      exact hi
    have e₁ := (congrArg count hτ).symm.trans (hcomp _ τ)
    rw [hcount m _ _ _ hi, hcount m' _ _ _ hi', show count m = count m' from hm ▸ hcomp m' σ,
      add_right_inj] at e₁
    by_cases h₁ : e i = e k <;> by_cases h₂ : e' i = e' k <;> simp [h₁, h₂] at e₁ ⊢
  refine ⟨σ, fun j ↦ if hj : ∃ i, f i = j then xor (e hj.choose) (e' hj.choose) else false, hf, hm,
    fun i hi ↦ ?_⟩
  have hex : ∃ k, f k = f i := ⟨i, rfl⟩
  simp only [dif_pos hex]
  have := hbits hex.choose i hex.choose_spec (hex.choose_spec.symm ▸ hi)
  revert this
  cases e hex.choose <;> cases e' hex.choose <;> cases e i <;> cases e' i <;> simp

/-- If a functor separates closed surfaces, normal states with one image have the same components,
types, factors and relative reflections. -/
theorem exists_data_of_map_normalState_eq (h : IsCrosscap φ θ) {E : Type w'} [Category.{w} E]
    (G : C ⥤ E) (hsep : ∀ {s s' : ℕ} (m : Fin s → CrosscapLabel) (m' : Fin s' → CrosscapLabel),
      G.map (scalarState θ m) = G.map (scalarState θ m') → ∃ σ : Fin s ≃ Fin s', m' ∘ σ = m)
    {n r r' : ℕ}
    {f : Fin n → Fin r} {m : Fin r → CrosscapLabel} {e : Fin n → Bool} {f' : Fin n → Fin r'}
    {m' : Fin r' → CrosscapLabel} {e' : Fin n → Bool}
    (heq : G.map (normalState φ θ f m e) = G.map (normalState φ θ f' m' e')) :
    ∃ (σ : Fin r ≃ Fin r') (d : Fin r → Bool), (∀ i, f' i = σ (f i)) ∧ m' ∘ σ = m ∧
      ∀ i, ¬(m (f i)).IsNonorientable → e' i = xor (d (f i)) (e i) :=
  exists_data_of_labels
    (fun w ↦ hsep _ _ (by
      rw [← normalState_markers h f w m e, ← normalState_markers h f' w m' e', G.map_comp, heq,
        ← G.map_comp]))
    fun i k hik hik' ↦ hsep _ _ (by
      rw [← normalState_pair h f m e hik, ← normalState_pair h f' m' e' hik', G.map_comp, heq,
        ← G.map_comp])

/-- Normal states with the same data are equal. -/
theorem normalState_eq_of_data (h : IsCrosscap φ θ) {n r r' : ℕ}
    {f : Fin n → Fin r} {m : Fin r → CrosscapLabel} {e : Fin n → Bool} {f' : Fin n → Fin r'}
    {m' : Fin r' → CrosscapLabel} {e' : Fin n → Bool} (σ : Fin r ≃ Fin r') (d : Fin r → Bool)
    (hf : ∀ i, f' i = σ (f i)) (hm : m' ∘ σ = m)
    (he : ∀ i, ¬(m (f i)).IsNonorientable → e' i = xor (d (f i)) (e i)) :
    normalState φ θ f m e = normalState φ θ f' m' e' := by
  obtain rfl : r = r' := Fin.equiv_iff_eq.1 ⟨σ⟩
  rw [normalState_flip h f m e d, normalState_congr_bits h f m _ e' fun i hi ↦ (he i hi).symm,
    normalState_relabel f' m' e' σ, hm]
  exact congrArg (normalState φ θ · m e') (funext fun i ↦ by simp [hf])

end Canon.FrobeniusWord
