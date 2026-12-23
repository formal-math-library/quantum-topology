/-
Normal forms of closed virtual braids.
-/
import Canon.Lemmas.Virtual.Word.Trace

/-!
# Closed virtual braids with every crossing on strands of its own

Modulo the moves of virtual letters a word of a virtual braid is a product of contacts followed by a
permutation.  Closed up, a slot can be divided by virtual stabilisation, so every contact gets two
slots of its own; and the slots without contacts that are not closed components by themselves can be
removed.

## Main definitions and results

* `Virtual.BraidWord.form`: a product of contacts followed by a permutation.
* `Virtual.BraidWord.exists_mk_eq_form`: every class is of this form.
* `Virtual.BraidWord.IsTrace.exists_nodup`: traces allow every contact slots of its own.
* `Virtual.BraidWord.IsTrace.exists_full`: traces allow to remove the slots without contacts, up to
  strands without crossings, which `Virtual.BraidWord.liftTrace` adds.
-/

open Braid BraidGroup MarkedWord

namespace Virtual.BraidWord

variable {n m : ℕ}

/-- The slots of a contact renamed. -/
def ren (h : Fin n → Fin m) (c : Bool × Fin n × Fin n) : Bool × Fin m × Fin m :=
  (c.1, h c.2.1, h c.2.2)

/-- The product of a list of contacts. -/
noncomputable def contactProd (P : List (Bool × Fin n × Fin n)) : Class n :=
  (P.map fun c => contact c.1 c.2.1 c.2.2).prod

/-- The class of a list of contacts followed by a permutation. -/
noncomputable def form (P : List (Bool × Fin n × Fin n)) (g : Equiv.Perm (Fin n)) : Class n :=
  contactProd P * permHom n g

/-- The product of two lists of contacts. -/
theorem contactProd_append (P Q : List (Bool × Fin n × Fin n)) :
    contactProd (P ++ Q) = contactProd P * contactProd Q := by
  simp [contactProd]

/-- The product of a list of contacts with one more contact in front. -/
theorem contactProd_cons (c : Bool × Fin n × Fin n) (P : List (Bool × Fin n × Fin n)) :
    contactProd (c :: P) = contact c.1 c.2.1 c.2.2 * contactProd P := by
  simp [contactProd]

/-- A permutation moves past a product of contacts by renaming their slots. -/
theorem permHom_mul_contactProd (g : Equiv.Perm (Fin n)) (P : List (Bool × Fin n × Fin n)) :
    (permHom n g : Class n) * contactProd P = contactProd (P.map (ren g)) * permHom n g := by
  induction P with
  | nil => simp [contactProd]
  | cons c P ih =>
    rw [List.map_cons, contactProd_cons, contactProd_cons, ← mul_assoc, permHom_mul_contact,
      mul_assoc, ih, ← mul_assoc]
    rfl

/-- Adding a strand keeps the slots of the contacts of a product. -/
theorem liftHom_contactProd (P : List (Bool × Fin n × Fin n)) :
    liftHom n (contactProd P) = contactProd (P.map (ren Fin.castSucc)) := by
  unfold contactProd
  rw [map_list_prod, List.map_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun c _ => liftHom_contact c.1 c.2.1 c.2.2)

/-- Every word is, modulo the moves of virtual letters, a product of contacts between different
slots followed by a permutation. -/
theorem exists_mk_eq_form (w : BraidWord n) :
    ∃ (P : List (Bool × Fin n × Fin n)) (g : Equiv.Perm (Fin n)),
      (∀ c ∈ P, c.2.1 ≠ c.2.2) ∧ mk w = form P g := by
  induction w with
  | nil => exact ⟨[], 1, by simp, by simp [form, contactProd]⟩
  | cons a w ih =>
    obtain ⟨P, g, hP, hw⟩ := ih
    obtain ⟨i, x⟩ := a
    have hP' : ∀ c ∈ P.map (ren (adjSwap n i)), c.2.1 ≠ c.2.2 := by
      simp only [List.mem_map]
      rintro _ ⟨c, hc, rfl⟩ h
      exact hP c hc ((adjSwap n i).injective h)
    have hform : (permHom n (adjSwap n i) : Class n) * form P g =
        form (P.map (ren (adjSwap n i))) (adjSwap n i * g) := by
      rw [form, form, ← mul_assoc, permHom_mul_contactProd, mul_assoc, map_mul, Units.val_mul]
    rw [mk_cons, hw]
    cases x with
    | none => exact ⟨_, _, hP', by rw [← permHom_adjSwap, hform]⟩
    | some b =>
      refine ⟨(b, left i, right i) :: P.map (ren (adjSwap n i)), adjSwap n i * g, ?_, ?_⟩
      · rintro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [Ne, Fin.ext_iff]
          simp [left, right]
        · exact hP' c hc
      · rw [mk_some, mul_assoc, hform, form, form, contactProd_cons, mul_assoc]

/-- The slots of the contacts of a list. -/
def slots (P : List (Bool × Fin n × Fin n)) : List (Fin n) := P.flatMap fun c => [c.2.1, c.2.2]

/-- The slots of renamed contacts. -/
theorem slots_map (h : Fin n → Fin m) (P : List (Bool × Fin n × Fin n)) :
    slots (P.map (ren h)) = (slots P).map h := by
  simp [slots, List.flatMap_map, List.map_flatMap, ren]

/-- Contacts on slots of their own may be taken in any order. -/
theorem contactProd_perm {P Q : List (Bool × Fin n × Fin n)} (h : P.Perm Q) (hP : (slots P).Nodup) :
    contactProd P = contactProd Q := by
  refine (h.map _).prod_eq' ?_
  rw [List.pairwise_map]
  refine (List.nodup_flatMap.1 hP).2.imp fun {c d} hcd => ?_
  have hcd' : ∀ x ∈ [c.2.1, c.2.2], x ∉ [d.2.1, d.2.2] := fun x hx hx' => hcd hx hx'
  have h1 := hcd' c.2.1 (by simp)
  have h2 := hcd' c.2.2 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2
  exact contact_commute _ _ h1.1 h1.2 h2.1 h2.2

variable {α : Type*} {f : ∀ n, Class n → α}

/-- Renaming the slots does not change the value of a trace. -/
theorem IsTrace.form_congr (hf : IsTrace f) (h : Fin n ≃ Fin m) (P : List (Bool × Fin n × Fin n))
    (g : Equiv.Perm (Fin n)) :
    f n (form P g) = f m (form (P.map (ren h)) (h.permCongr g)) := by
  obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨h⟩
  have e : h.permCongr g = h * g * h⁻¹ := rfl
  have h1 : (permHom n h : Class n) * form P g * ↑(permHom n h)⁻¹ =
      form (P.map (ren h)) (h.permCongr g) := by
    rw [form, form, ← mul_assoc, permHom_mul_contactProd, e, map_mul, map_mul, map_inv,
      Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  rw [← h1, hf.comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- A new slot may be put in before any slot, at any place. -/
theorem IsTrace.insert (hf : IsTrace f) (x y : Class n) (a : Fin n) :
    f (n + 1) (liftHom n x * permHom (n + 1) (Equiv.swap a.castSucc (Fin.last n)) *
      liftHom n y) = f n (x * y) := by
  have hn : 0 < n := a.pos
  obtain ⟨h, hha⟩ : ∃ h : Equiv.Perm (Fin n), h ⟨n - 1, by omega⟩ = a :=
    ⟨Equiv.swap ⟨n - 1, by omega⟩ a, Equiv.swap_apply_left _ _⟩
  let i : Fin (n + 1 - 1) := ⟨n - 1, by omega⟩
  have hs : adjSwap (n + 1) i = Equiv.swap (Fin.castSucc ⟨n - 1, by omega⟩) (Fin.last n) := by
    unfold adjSwap
    congr 1
    exact Fin.ext (by simp only [Fin.val_last, i]; omega)
  have hperm : Equiv.swap a.castSucc (Fin.last n) =
      upPerm h * adjSwap (n + 1) i * (upPerm h)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, hs, Equiv.mul_swap_eq_swap_mul, upPerm_castSucc, upPerm_last, hha]
  have e : (upPerm h)⁻¹ = upPerm h⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, ← upPerm_mul, mul_inv_cancel, upPerm_one]
  have h1 : liftHom n x * permHom (n + 1) (Equiv.swap a.castSucc (Fin.last n)) * liftHom n y =
      liftHom n (x * permHom n h) * (BraidWord.mk [(i, none)] * liftHom n (permHom n h⁻¹ * y)) := by
    rw [hperm, e, map_mul, map_mul, Units.val_mul, Units.val_mul, permHom_adjSwap, map_mul, map_mul,
      liftHom_permHom, liftHom_permHom]
    simp only [mul_assoc]
  rw [h1, hf.comm, mul_assoc, ← map_mul, hf.comm, hf.stabilise _ i (by simp only [i]; omega),
    mul_assoc, ← mul_assoc y, hf.comm, mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel,
    map_one, Units.val_one, mul_one, hf.comm]

/-- The first contact of a list gets a new slot in place of any slot `a`. -/
theorem IsTrace.form_cons_insert (hf : IsTrace f) (c : Bool × Fin n × Fin n)
    (R : List (Bool × Fin n × Fin n)) (g : Equiv.Perm (Fin n)) (a : Fin n) :
    f n (form (c :: R) g) =
      f (n + 1) (form (ren (fun x => Equiv.swap a.castSucc (Fin.last n) x.castSucc) c ::
        R.map (ren Fin.castSucc)) (upPerm g * Equiv.swap a.castSucc (Fin.last n))) := by
  set t := Equiv.swap a.castSucc (Fin.last n)
  have h1 : liftHom n (contact c.1 c.2.1 c.2.2) * permHom (n + 1) t =
      permHom (n + 1) t * contact c.1 (t c.2.1.castSucc) (t c.2.2.castSucc) := by
    rw [permHom_mul_contact, liftHom_contact, Equiv.swap_apply_self, Equiv.swap_apply_self]
  rw [form, contactProd_cons, mul_assoc, ← hf.insert _ _ a, h1, mul_assoc, hf.comm, map_mul,
    liftHom_contactProd, liftHom_permHom, form, contactProd_cons, map_mul, Units.val_mul]
  simp only [mul_assoc]
  rfl

/-- The first contact of a list gets two new slots of its own. -/
theorem IsTrace.exists_form_cons (hf : IsTrace f) (c : Bool × Fin n × Fin n) (hc : c.2.1 ≠ c.2.2)
    (R : List (Bool × Fin n × Fin n)) (g : Equiv.Perm (Fin n)) :
    ∃ g', f n (form (c :: R) g) =
      f (n + 2) (form ((c.1, Fin.last (n + 1), (Fin.last n).castSucc) ::
        R.map (ren fun x => x.castSucc.castSucc)) g') := by
  obtain ⟨b, x, y⟩ := c
  have h1 : ren (fun z => Equiv.swap y.castSucc (Fin.last n) z.castSucc) (b, x, y) =
      (b, x.castSucc, Fin.last n) := by
    refine Prod.ext rfl (Prod.ext ?_ (Equiv.swap_apply_left _ _))
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hc (Fin.castSucc_injective n h))
      (Fin.castSucc_ne_last x)
  have h2 : ren (fun z => Equiv.swap x.castSucc.castSucc (Fin.last (n + 1)) z.castSucc)
      (b, x.castSucc, Fin.last n) = (b, Fin.last (n + 1), (Fin.last n).castSucc) := by
    refine Prod.ext rfl (Prod.ext (Equiv.swap_apply_left _ _) ?_)
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => Fin.castSucc_ne_last x (Fin.castSucc_injective _ h).symm) (Fin.castSucc_ne_last _)
  have h3 := hf.form_cons_insert (b, x, y) R g y
  rw [h1, hf.form_cons_insert _ _ _ x.castSucc, h2, List.map_map] at h3
  exact ⟨_, h3⟩

/-- Contacts between different slots get slots of their own. -/
theorem IsTrace.exists_nodup (hf : IsTrace f) (U Q : List (Bool × Fin n × Fin n))
    (g : Equiv.Perm (Fin n)) (hU : ∀ c ∈ U, c.2.1 ≠ c.2.2) (hQ : (slots Q).Nodup) :
    ∃ (N : ℕ) (P : List (Bool × Fin N × Fin N)) (g' : Equiv.Perm (Fin N)), (slots P).Nodup ∧
      f n (form (U ++ Q) g) = f N (form P g') := by
  induction hk : U.length generalizing n with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hk
    exact ⟨n, Q, g, hQ, rfl⟩
  | succ k ih =>
    obtain ⟨c, U, rfl⟩ := List.exists_cons_of_length_eq_add_one hk
    obtain ⟨g', hg'⟩ := hf.exists_form_cons c (hU c List.mem_cons_self) (U ++ Q) g
    set j : Fin n → Fin (n + 2) := fun x => x.castSucc.castSucc
    have hj : Function.Injective j := (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)
    have h1 : ∀ x, Fin.last (n + 1) ≠ j x := fun x => (Fin.castSucc_ne_last _).symm
    have h2 : ∀ x, (Fin.last n).castSucc ≠ j x := fun x h =>
      Fin.castSucc_ne_last x (Fin.castSucc_injective _ h).symm
    set c' : Bool × Fin (n + 2) × Fin (n + 2) := (c.1, Fin.last (n + 1), (Fin.last n).castSucc)
    have h3 : contactProd (c' :: (U ++ Q).map (ren j)) =
        contactProd (U.map (ren j) ++ c' :: Q.map (ren j)) := by
      have h4 : Commute (contact c'.1 c'.2.1 c'.2.2) (contactProd (U.map (ren j))) := by
        refine Commute.list_prod_right _ _ fun x hx => ?_
        simp only [List.mem_map] at hx
        obtain ⟨_, ⟨d, -, rfl⟩, rfl⟩ := hx
        exact contact_commute _ _ (h1 _) (h1 _) (h2 _) (h2 _)
      rw [List.map_append, contactProd_cons, contactProd_append, contactProd_append,
        contactProd_cons, ← mul_assoc, ← mul_assoc, h4.eq]
    obtain ⟨N, P, g'', hP, h⟩ := ih (U.map (ren j)) (c' :: Q.map (ren j)) g' (by
        simp only [List.mem_map]
        rintro _ ⟨d, hd, rfl⟩ h
        exact hU d (List.mem_cons_of_mem _ hd) (hj h))
      (by
        have h5 : slots (c' :: Q.map (ren j)) =
            Fin.last (n + 1) :: (Fin.last n).castSucc :: (slots Q).map j := by
          rw [← slots_map]
          rfl
        rw [h5, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hQ.map hj⟩
        · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨(Fin.castSucc_ne_last _).symm, fun x _ => (h1 x).symm⟩
        · simp only [List.mem_map, not_exists, not_and]
          exact fun x _ => (h2 x).symm)
      (by simpa using hk)
    exact ⟨N, P, g'', hP, hg'.trans (by rw [form, h3]; exact h)⟩

/-! ### Slots without contacts -/

/-- The function of closed virtual braids that adds a strand without crossings. -/
noncomputable def liftTrace (f : ∀ n, Class n → α) (n : ℕ) (x : Class n) : α :=
  f (n + 1) (liftHom n x)

/-- Two new slots may be exchanged. -/
theorem permHom_swap_mul_liftHom (x : Class n) :
    (permHom (n + 2) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) : Class (n + 2)) *
        liftHom (n + 1) (liftHom n x) =
      liftHom (n + 1) (liftHom n x) *
        permHom (n + 2) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) := by
  obtain ⟨w, rfl⟩ := mk_surjective x
  obtain ⟨P, g, -, h⟩ := exists_mk_eq_form w
  set t := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  have h1 : ∀ z : Fin n, t z.castSucc.castSucc = z.castSucc.castSucc := fun z =>
    Equiv.swap_apply_of_ne_of_ne
      (fun h => Fin.castSucc_ne_last z (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)
  have h2 : upPerm (upPerm g) * t = t * upPerm (upPerm g) := by
    rw [Equiv.mul_swap_eq_swap_mul, upPerm_last, upPerm_castSucc, upPerm_last]
  have h3 : ((P.map (ren Fin.castSucc)).map (ren Fin.castSucc)).map (ren t) =
      (P.map (ren Fin.castSucc)).map (ren Fin.castSucc) := by
    rw [List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun c _ => Prod.ext rfl (Prod.ext (h1 _) (h1 _))
  rw [h, form, map_mul, map_mul, liftHom_contactProd, liftHom_contactProd, liftHom_permHom,
    liftHom_permHom, ← mul_assoc, permHom_mul_contactProd, h3, mul_assoc, mul_assoc,
    ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, h2]

/-- Adding a strand to a trace gives a trace. -/
theorem IsTrace.liftTrace (hf : IsTrace f) : IsTrace (liftTrace f) := by
  refine ⟨fun x y => ?_, fun {n} x i hi => ?_⟩
  · unfold BraidWord.liftTrace
    rw [map_mul, hf.comm, ← map_mul]
  · let a : Fin n := ⟨i, by omega⟩
    set t := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
    have h0 : upPerm (adjSwap (n + 1) i) =
        Equiv.swap a.castSucc.castSucc (Fin.last n).castSucc := by
      rw [upPerm_adjSwap]
      unfold adjSwap
      congr 1
      exact Fin.ext hi
    have h2 : Equiv.swap a.castSucc.castSucc (Fin.last n).castSucc * t =
        t * Equiv.swap a.castSucc.castSucc (Fin.last (n + 1)) := by
      rw [Equiv.mul_swap_eq_swap_mul t, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => Fin.castSucc_ne_last a (Fin.castSucc_injective _ h)
      · exact Fin.castSucc_ne_last _
    have h3 : (permHom (n + 2) t : Class (n + 2)) * permHom (n + 2) t = 1 := by
      rw [← Units.val_mul, ← map_mul, Equiv.swap_mul_self, map_one, Units.val_one]
    have h4 := hf.insert (liftHom n x) 1 a.castSucc
    rw [map_one, mul_one, mul_one] at h4
    unfold BraidWord.liftTrace
    rw [← h4, map_mul, ← permHom_adjSwap, liftHom_permHom, h0, ← mul_one (permHom (n + 2) _).val,
      ← h3, ← mul_assoc (permHom (n + 2) _).val, ← Units.val_mul, ← map_mul, h2, map_mul,
      Units.val_mul, ← mul_assoc, ← mul_assoc, ← permHom_swap_mul_liftHom, hf.comm, ← mul_assoc,
      ← mul_assoc, h3, one_mul]

/-- Slots without contacts are removed, up to strands without crossings. -/
theorem IsTrace.exists_full (hf : IsTrace f) (P : List (Bool × Fin n × Fin n))
    (g : Equiv.Perm (Fin n)) (hP : (slots P).Nodup) :
    ∃ (l N : ℕ) (P' : List (Bool × Fin N × Fin N)) (g' : Equiv.Perm (Fin N)),
      (slots P').Nodup ∧ (∀ q, q ∈ slots P') ∧
        f n (form P g) = (BraidWord.liftTrace^[l] f) N (form P' g') := by
  induction n generalizing f with
  | zero => exact ⟨0, 0, P, g, hP, fun q => q.elim0, rfl⟩
  | succ n ih =>
    by_cases hall : ∀ q, q ∈ slots P
    · exact ⟨0, n + 1, P, g, hP, hall, rfl⟩
    obtain ⟨q, hq⟩ := not_forall.1 hall
    -- the slot without contacts becomes the last one
    rw [hf.form_congr (Equiv.swap q (Fin.last n)) P g]
    set h := Equiv.swap q (Fin.last n)
    have hlast : ∀ x ∈ slots P, h x ≠ Fin.last n := fun x hx hx' => by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hx'
      exact hq (hx' ▸ hx)
    obtain ⟨P₀, hP₀⟩ : P.map (ren h) ∈ Set.range (List.map (ren (Fin.castSucc (n := n)))) := by
      rw [Set.range_list_map]
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      have hs : ∀ x ∈ [c.2.1, c.2.2], x ∈ slots P := fun x hx => List.mem_flatMap.2 ⟨c, hc, hx⟩
      obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.2 (hlast _ (hs c.2.1 (by simp)))
      obtain ⟨y, hy⟩ := Fin.exists_castSucc_eq.2 (hlast _ (hs c.2.2 (by simp)))
      exact ⟨(c.1, x, y), Prod.ext rfl (Prod.ext hx hy)⟩
    have hnodup : (slots P₀).Nodup := by
      refine List.Nodup.of_map Fin.castSucc ?_
      rw [← slots_map, hP₀, slots_map]
      exact hP.map h.injective
    rw [← hP₀]
    have hform : ∀ g₀ : Equiv.Perm (Fin n),
        form (P₀.map (ren Fin.castSucc)) (upPerm g₀) = liftHom n (form P₀ g₀) := fun g₀ => by
      rw [form, form, map_mul, liftHom_contactProd, liftHom_permHom]
    generalize h.permCongr g = g₁
    by_cases hg : g₁ (Fin.last n) = Fin.last n
    · obtain ⟨g₀, rfl⟩ := exists_upPerm_eq g₁ hg
      obtain ⟨l, N, P', g', h1, h2, h3⟩ := ih hf.liftTrace P₀ g₀ hnodup
      exact ⟨l + 1, N, P', g', h1, h2, (congrArg (f (n + 1)) (hform g₀)).trans h3⟩
    · have ha : g₁.symm (Fin.last n) ≠ Fin.last n := fun e => hg ((Equiv.symm_apply_eq _).1 e).symm
      obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 ha
      obtain ⟨g₀, hg₀⟩ := exists_upPerm_eq (g₁ * Equiv.swap a.castSucc (Fin.last n)) (by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, ha, Equiv.apply_symm_apply])
      obtain ⟨l, N, P', g', h1, h2, h3⟩ := ih hf P₀ g₀ hnodup
      refine ⟨l, N, P', g', h1, h2, Eq.trans ?_ h3⟩
      have h4 := hf.insert (form P₀ g₀) 1 a
      rw [map_one, mul_one, mul_one, ← hform, form, mul_assoc, ← Units.val_mul, ← map_mul, hg₀,
        mul_assoc, Equiv.swap_mul_self, mul_one] at h4
      exact h4

end Virtual.BraidWord
