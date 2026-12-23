import Canon.Lemmas.SatakeTheory.Existence.Joins.PairExchange

/-!
# Classes over all joins of steps

Let a functor on the tuples with separate labels have an exchange of the two orders in which two
steps are joined.  If a stratified object receives a map over one join of steps that reaches each
label of Hecke kind once, then it receives one over every map from steps, with given restrictions
to separate labels.

## Main results

* `SatakeTheory.exists_isMap_swap`: neighbouring steps are exchanged.
* `SatakeTheory.exists_isMap_order`: all orders.
* `SatakeTheory.exists_isMap_of_enumeration`: all maps from steps.
-/

universe w v u

open CategoryTheory LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap)

noncomputable section

namespace SatakeTheory

variable {X : FactorisationOperad.{w}} {m : ℕ}

section Ranks

variable {p q : Fin m} {o : Equiv.Perm (Fin m)}

/-- A rank of the joined steps and the others. -/
def pairRank (o : Equiv.Perm (Fin m)) (p : Fin m) : Fin (m + 1) → ℕ :=
  Fin.cases (2 * o p) fun a => 2 * o a + 1

theorem injective_pairRank : Function.Injective (pairRank o p) := by
  intro x x' h
  cases x using Fin.cases with
  | zero =>
    cases x' using Fin.cases with
    | zero => rfl
    | succ a' =>
      change 2 * (o p : ℕ) = 2 * o a' + 1 at h
      omega
  | succ a =>
    cases x' using Fin.cases with
    | zero =>
      change 2 * (o a : ℕ) + 1 = 2 * o p at h
      omega
    | succ a' =>
      change 2 * (o a : ℕ) + 1 = 2 * o a' + 1 at h
      exact congrArg Fin.succ (o.injective (Fin.ext (by omega)))

/-- Steps that follow each other have no others between them. -/
theorem pairRank_lt (hpq : (o q : ℕ) = o p + 1) {o' : Fin m → ℕ}
    (h : ∀ a, a ≠ p → a ≠ q → o' a = o a) (hp : (o p : ℕ) ≤ o' p ∧ o' p ≤ o q)
    (hq : (o p : ℕ) ≤ o' q ∧ o' q ≤ o q) {a a' : Fin m}
    (hne : pairPosition p q a ≠ pairPosition p q a') (hlt : o' a < o' a') :
    pairRank o p (pairPosition p q a) < pairRank o p (pairPosition p q a') := by
  have key : ∀ a, pairPosition p q a = 0 ∧ (o p : ℕ) ≤ o' a ∧ o' a ≤ o q ∨
      pairPosition p q a = a.succ ∧ o' a = o a ∧ (o a : ℕ) ≠ o p ∧ (o a : ℕ) ≠ o q := fun a => by
    by_cases ha : a = p ∨ a = q
    · refine Or.inl ⟨pairPosition_eq_zero.2 ha, ?_⟩
      rcases ha with rfl | rfl
      exacts [hp, hq]
    · obtain ⟨h₁, h₂⟩ := not_or.1 ha
      exact Or.inr ⟨if_neg ha, h a h₁ h₂, fun e => h₁ (o.injective (Fin.ext e)),
        fun e => h₂ (o.injective (Fin.ext e))⟩
  rcases key a with ⟨ha, h₁⟩ | ⟨ha, h₁⟩ <;> rcases key a' with ⟨ha', h₁'⟩ | ⟨ha', h₁'⟩ <;>
    rw [ha, ha'] at hne ⊢
  · exact (hne rfl).elim
  · change 2 * (o p : ℕ) < 2 * o a' + 1
    omega
  · change 2 * (o a : ℕ) + 1 < 2 * o p
    omega
  · change 2 * (o a : ℕ) + 1 < 2 * o a' + 1
    omega

theorem swap_apply_of_ne {a : Fin m} (hp : a ≠ p) (hq : a ≠ q) :
    o.trans (Equiv.swap (o p) (o q)) a = o a :=
  Equiv.swap_apply_of_ne_of_ne (fun h => hp (o.injective h)) fun h => hq (o.injective h)

/-- Steps that follow each other and go to different outputs are not ordered. -/
theorem word_swap_of_ne (hpq : (o q : ℕ) = o p + 1) {φ : Fin m → HeckeLabel X}
    (hφ : Function.Surjective φ) (hne : (φ q).1.1 ≠ (φ p).1.1) :
    word.{w} φ hφ (o.trans (Equiv.swap (o p) (o q))) = word φ hφ o := by
  refine hom_ext_of_before rfl (fun _ _ _ _ _ => rfl)
    fun b j (a : Fin m) (a' : Fin m) ⟨h, h', hlt⟩ => ⟨h, h', ?_⟩
  have e : (φ a).1.1 = (φ a').1.1 :=
    Option.some_injective _ (h.2.choose.trans h'.2.choose.symm)
  let o' := o.trans (Equiv.swap (o p) (o q))
  have key : ∀ x : Fin m, x = p ∧ (o' x : ℕ) = o p + 1 ∨ x = q ∧ (o' x : ℕ) = o p ∨
      (o' x : ℕ) = o x ∧ (o x : ℕ) ≠ o p ∧ (o x : ℕ) ≠ o q := fun x => by
    by_cases hp : x = p
    · rw [hp]
      exact Or.inl ⟨rfl, (congrArg Fin.val (Equiv.swap_apply_left _ _)).trans hpq⟩
    by_cases hq : x = q
    · rw [hq]
      exact Or.inr (Or.inl ⟨rfl, congrArg Fin.val (Equiv.swap_apply_right _ _)⟩)
    · exact Or.inr (Or.inr ⟨congrArg Fin.val (swap_apply_of_ne hp hq),
        fun e => hp (o.injective (Fin.ext e)), fun e => hq (o.injective (Fin.ext e))⟩)
  change (o' a : ℕ) < o' a' at hlt
  change (o a : ℕ) < o a'
  rcases key a with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ | h₁ <;>
    rcases key a' with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ | h₂
  all_goals first | exact (hne e).elim | exact (hne e.symm).elim | omega

end Ranks

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {K : SeparateTuple.{w} ⥤ 𝒳}

open StratifiedObject

/-- The value at some steps as a stratified object. -/
abbrev stratifiedSteps (hK : IsExteriorFunctor P K) (m : ℕ) : StratifiedObject P K (steps m) :=
  ofSeparate hK.isHomLift_map (separateSteps m)

/-- **Classes over a word** pass to the word in which two neighbouring steps are exchanged. -/
theorem exists_isMap_swap (E : PairExchange P K) (hP : HasMembers P) (himg : HasImages P)
    (hK : IsExteriorFunctor P K) {J : StratifiedObject P K X} {p q : Fin m}
    {o : Equiv.Perm (Fin m)} (hpq : (o q : ℕ) = o p + 1) {φ : Fin m → HeckeLabel X}
    (hφ : Function.Surjective φ)
    (h : ∃ χ, IsMap (stratifiedSteps hK m) J (word φ hφ o) χ) :
    ∃ χ, IsMap (stratifiedSteps hK m) J (word φ hφ (o.trans (Equiv.swap (o p) (o q)))) χ := by
  by_cases hb : (φ q).1.1 = (φ p).1.1
  · have hne : p ≠ q := fun e => by
      rw [e] at hpq
      omega
    obtain ⟨χ, hχ⟩ := h
    have := hχ.isHomLift
    obtain ⟨F, u, hu⟩ := himg (pairJoin hne (Equiv.refl _)) (stratifiedSteps hK m).obj
      (IsHomLift.domain_eq P (word φ hφ o) χ)
    have e : pairJoin hne (Equiv.refl _) ≫ pairRest φ hφ hb (pairRank o p) injective_pairRank =
        word φ hφ o :=
      pairJoin_pairRest hne _ φ hφ hb _ _ o (fun _ _ hne' hlt => pairRank_lt hpq
        (o' := fun a => o a) (fun _ _ _ => rfl) ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ hne' hlt)
        (fun _ => by decide) fun h => by omega
    have hp' : ((o.trans (Equiv.swap (o p) (o q)) p : Fin m) : ℕ) = o q :=
      congrArg Fin.val (Equiv.swap_apply_left _ _)
    have hq' : ((o.trans (Equiv.swap (o p) (o q)) q : Fin m) : ℕ) = o p :=
      congrArg Fin.val (Equiv.swap_apply_right _ _)
    have e' : pairJoin hne (Equiv.swap 0 1) ≫ pairRest φ hφ hb (pairRank o p) injective_pairRank =
        word φ hφ (o.trans (Equiv.swap (o p) (o q))) :=
      pairJoin_pairRest hne _ φ hφ hb _ _ _ (fun _ _ hne' hlt => pairRank_lt hpq
        (o' := fun a => (o.trans (Equiv.swap (o p) (o q)) a : Fin m))
        (fun _ h h' => congrArg Fin.val (swap_apply_of_ne h h')) (by omega) (by omega) hne' hlt)
        (fun h => by omega) fun _ => by decide
    have hT := isMap_push (stratifiedSteps hK m) hK.isHomLift_map hu
    rw [← e] at hχ
    obtain ⟨ψ, hψ, -⟩ := hT.exists_lift hu hχ
    obtain ⟨u', hu'⟩ := E.exists_isMap hP hK himg hne hT hu
    exact ⟨u' ≫ ψ, e' ▸ hu'.comp hψ⟩
  · rwa [word_swap_of_ne hpq hφ hb]

/-- **Classes over a word in one order** give classes over it in every order. -/
theorem exists_isMap_order (E : PairExchange P K) (hP : HasMembers P) (himg : HasImages P)
    (hK : IsExteriorFunctor P K) {J : StratifiedObject P K X} {φ : Fin m → HeckeLabel X}
    (hφ : Function.Surjective φ) {o : Equiv.Perm (Fin m)}
    (h : ∃ χ, IsMap (stratifiedSteps hK m) J (word φ hφ o) χ) (o' : Equiv.Perm (Fin m)) :
    ∃ χ, IsMap (stratifiedSteps hK m) J (word φ hφ o') χ := by
  obtain _ | m := m
  · rwa [Subsingleton.elim o' o]
  suffices H : ∀ τ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ),
      ∀ o, (∃ χ, IsMap (stratifiedSteps hK _) J (word φ hφ o) χ) →
        ∃ χ, IsMap (stratifiedSteps hK _) J (word φ hφ (τ * o)) χ by
    have := H (o' * o⁻¹) (Equiv.Perm.mclosure_swap_castSucc_succ m ▸ Submonoid.mem_top _) o h
    rwa [inv_mul_cancel_right] at this
  intro τ hτ
  induction hτ using Submonoid.closure_induction with
  | one => exact fun o h => (one_mul o).symm ▸ h
  | mul τ τ' _ _ ih ih' => exact fun o h => (mul_assoc τ τ' o).symm ▸ ih _ (ih' o h)
  | mem τ hτ =>
    obtain ⟨i, rfl⟩ := hτ
    intro o h
    have := exists_isMap_swap E hP himg hK (p := o.symm i.castSucc) (q := o.symm i.succ)
      (by simp) hφ h
    rwa [o.apply_symm_apply, o.apply_symm_apply] at this

theorem word_congr {φ φ' : Fin m → HeckeLabel X} {hφ : Function.Surjective φ}
    {hφ' : Function.Surjective φ'} {o o' : Equiv.Perm (Fin m)} (h : φ = φ') (ho : o = o') :
    word.{w} φ hφ o = word φ' hφ' o' := by
  subst h ho
  rfl

/-- **Classes over all maps of steps** to a tuple come from one over a map that reaches each label
of Hecke kind once. -/
theorem exists_isMap_of_enumeration (E : PairExchange P K) (hP : HasMembers P) (himg : HasImages P)
    (hK : IsExteriorFunctor P K) {J : StratifiedObject P K X} {M : ℕ} (e : Fin M ≃ HeckeLabel X)
    (h : ∃ χ, IsMap (stratifiedSteps hK M) J (word e e.surjective 1) χ) (g : steps m ⟶ X) :
    ∃ χ, IsMap (stratifiedSteps hK m) J g χ := by
  have hmap : ∀ {a b : ℕ} (f : steps.{w} a ⟶ steps b), IsMap (stratifiedSteps hK a)
      (stratifiedSteps hK b) f (K.map (ObjectProperty.homMk f)) := fun f =>
    ⟨hK.isHomLift_map _, fun r => (K.map_comp _ _).symm⟩
  obtain ⟨l, ε, φ, hφ, o, rfl⟩ := exists_select_word g
  suffices h' : ∃ χ, IsMap (stratifiedSteps hK l) J (word φ hφ o) χ by
    obtain ⟨χ, hχ⟩ := h'
    exact ⟨_, (hmap (selectSteps ε)).comp hχ⟩
  let ψ : Fin l → Fin M := e.symm ∘ φ
  let π := Tuple.sort ψ
  let ν : Fin l →o Fin M := ⟨ψ ∘ π, Tuple.monotone_sort ψ⟩
  have hν : Function.Surjective ν := (e.symm.surjective.comp hφ).comp π.surjective
  have hν' : e ∘ ν = φ ∘ π := funext fun i => e.apply_symm_apply _
  obtain ⟨χ, hχ⟩ := h
  have h₁ := (hmap (stepsMap ν hν)).comp hχ
  rw [stepsMap_word ν hν e e.surjective, word_congr (hφ' := hφ.comp π.surjective) hν' rfl] at h₁
  obtain ⟨χ', hχ'⟩ := exists_isMap_order E hP himg hK (hφ.comp π.surjective) ⟨_, h₁⟩ (π.trans o)
  have e₂ : selectSteps π.toEmbedding ≫ word (φ ∘ π) (hφ.comp π.surjective) (π.trans o) =
      word φ hφ o :=
    (selectSteps_word π _ _ _).trans (word_congr
      (funext fun i => congrArg φ (π.apply_symm_apply i))
      (by rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]))
  exact ⟨_, e₂ ▸ (hmap (selectSteps π.toEmbedding)).comp hχ'⟩

end SatakeTheory
