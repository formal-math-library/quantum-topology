import Canon.Other.Proofs.LinkHomology.BarNatan.Undotted
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The values of coloured cobordisms

Colour the circles and the ends of two smoothings with two colours. A component of a cobordism
counts for zero if two colours meet on its boundary, and otherwise for `1` in the first colour and
for `i` to the power of its degree in the second, a closed component for the sum of both. This
respects S, T and 4Tu and turns composition into a sum over the colourings in the middle: a
functor of Lee's kind, which sees whether a map is divisible by a number.

## Main definitions

* `Canon.BarNatan.colourValue`: the value of a family of components under a colouring;
* `Canon.BarNatan.colourHom`: the value of a morphism.

## Main results

* `Canon.BarNatan.colourValue_amalgamate`: gluing keeps values;
* `Canon.BarNatan.colourHom_localComp`: the value of a composite.
-/

noncomputable section

namespace Canon.BarNatan

open ComponentData Sum Cobordism

/-- The unit `i` of the Gaussian integers. -/
def gaussianI : GaussianIntˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

/-- The value of a surface of degree `e` in a colour. -/
def colourWeight (b : Bool) (e : ℤ) : GaussianInt :=
  if b then ↑(gaussianI ^ e) else 1

theorem isUnit_colourWeight (b : Bool) (e : ℤ) : IsUnit (colourWeight b e) := by
  cases b
  · exact isUnit_one
  · exact (gaussianI ^ e).isUnit

theorem colourWeight_add (b : Bool) (e e' : ℤ) :
    colourWeight b (e + e') = colourWeight b e * colourWeight b e' := by
  cases b
  · exact (mul_one _).symm
  · simp [colourWeight, zpow_add]

section Values

variable {A A' : Type*}

open scoped Classical in
/-- The value of one component under a colouring of the labels. -/
def componentColourValue (κ : A → Bool) (p : ComponentData A) : GaussianInt :=
  ∑ b : Bool, if ∀ a ∈ p.boundary, κ a = b then colourWeight b p.degree else 0

/-- The product of the values of the components. -/
def colourValue (κ : A → Bool) (F : Multiset (ComponentData A)) : GaussianInt :=
  (F.map (componentColourValue κ)).prod

open scoped Classical in
theorem componentColourValue_of_mem (κ : A → Bool) {p : ComponentData A} {a : A}
    (ha : a ∈ p.boundary) : componentColourValue κ p =
      if ∀ x ∈ p.boundary, κ x = κ a then colourWeight (κ a) p.degree else 0 :=
  Finset.sum_eq_single (κ a) (fun _ _ hb => if_neg fun h => hb (h a ha).symm)
    fun h => absurd (Finset.mem_univ _) h

theorem componentColourValue_eq_zero (κ : A → Bool) {p : ComponentData A} {a b : A}
    (ha : a ∈ p.boundary) (hb : b ∈ p.boundary) (h : κ a ≠ κ b) :
    componentColourValue κ p = 0 := by
  classical
  rw [componentColourValue_of_mem κ ha, if_neg fun h' => h (h' b hb).symm]

theorem isUnit_componentColourValue (κ : A → Bool) {p : ComponentData A} {a : A}
    (ha : a ∈ p.boundary) (h : ∀ x ∈ p.boundary, κ x = κ a) :
    IsUnit (componentColourValue κ p) := by
  classical
  rw [componentColourValue_of_mem κ ha, if_pos h]
  exact isUnit_colourWeight _ _

theorem componentColourValue_congr {κ κ' : A → Bool} {p : ComponentData A}
    (h : ∀ a ∈ p.boundary, κ a = κ' a) :
    componentColourValue κ p = componentColourValue κ' p := by
  classical
  exact Finset.sum_congr rfl fun b _ =>
    if_congr (forall₂_congr fun a ha => by rw [h a ha]) rfl rfl

theorem colourValue_cons (κ : A → Bool) (p : ComponentData A)
    (F : Multiset (ComponentData A)) :
    colourValue κ (p ::ₘ F) = componentColourValue κ p * colourValue κ F := by
  simp [colourValue]

theorem colourValue_add (κ : A → Bool) (F G : Multiset (ComponentData A)) :
    colourValue κ (F + G) = colourValue κ F * colourValue κ G := by
  simp [colourValue]

theorem colourValue_eq_zero (κ : A → Bool) {F : Multiset (ComponentData A)} {p : ComponentData A}
    (hp : p ∈ F) (h : componentColourValue κ p = 0) : colourValue κ F = 0 := by
  obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [colourValue_cons, h, zero_mul]

theorem isUnit_colourValue (κ : A → Bool) {F : Multiset (ComponentData A)}
    (h : ∀ p ∈ F, ∃ a ∈ p.boundary, ∀ x ∈ p.boundary, κ x = κ a) :
    IsUnit (colourValue κ F) := by
  induction F using Multiset.induction with
  | empty => simp [colourValue]
  | cons p F ih =>
    obtain ⟨a, ha, hp⟩ := h p (Multiset.mem_cons_self _ _)
    rw [colourValue_cons]
    exact (isUnit_componentColourValue κ ha hp).mul
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

theorem colourValue_map [DecidableEq A'] (φ : A → A') (κ : A' → Bool)
    (F : Multiset (ComponentData A)) :
    colourValue κ (F.map (ComponentData.map φ)) = colourValue (κ ∘ φ) F := by
  classical
  simp only [colourValue, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun p _ => ?_)
  simp [componentColourValue]

variable [DecidableEq A]

/-- Components that share a label multiply. -/
theorem componentColourValue_add (κ : A → Bool) {p q : ComponentData A} (h : Meets p q) :
    componentColourValue κ (p + q) = componentColourValue κ p * componentColourValue κ q := by
  classical
  obtain ⟨a, ha, hb⟩ := meets_iff.1 h
  have hpq : a ∈ (p + q).boundary := by simp [ha]
  rw [componentColourValue_of_mem κ hpq, componentColourValue_of_mem κ ha,
    componentColourValue_of_mem κ hb, ite_zero_mul_ite_zero, add_degree, colourWeight_add]
  exact if_congr (by simp [or_imp, forall_and]) rfl rfl

theorem colourValue_insertComponent (κ : A → Bool) (p : ComponentData A)
    (F : Multiset (ComponentData A)) :
    colourValue κ (insertComponent p F) = componentColourValue κ p * colourValue κ F := by
  induction F using Multiset.induction generalizing p with
  | empty =>
    simp [insertComponent, colourValue]
  | cons q F ih =>
    rw [insertComponent_cons]
    split_ifs with h
    · have hpq : ∀ r, Meets p r → Meets (p + q) r := fun r hr => by
        obtain ⟨a, ha, hr⟩ := meets_iff.1 hr
        exact meets_iff.2 ⟨a, by simp [ha], hr⟩
      have key : ∀ (G : Multiset (ComponentData A)) (u : ComponentData A),
          (∀ r ∈ G, Meets u r) →
            componentColourValue κ (u + G.sum) = componentColourValue κ u * colourValue κ G := by
        intro G
        induction G using Multiset.induction with
        | empty => intro u _; simp [colourValue]
        | cons r G ihG =>
          intro u hu
          rw [Multiset.sum_cons, ← add_assoc, ihG, colourValue_cons,
            componentColourValue_add κ (hu r (Multiset.mem_cons_self _ _)), mul_assoc]
          intro s hs
          obtain ⟨a, ha, hs⟩ := meets_iff.1 (hu s (Multiset.mem_cons_of_mem hs))
          exact meets_iff.2 ⟨a, by simp [ha], hs⟩
      rw [colourValue_cons, key _ _ fun r hr => hpq r (Multiset.mem_filter.1 hr).2,
        componentColourValue_add κ h, colourValue_cons]
      conv_rhs => rw [← Multiset.filter_add_not (Meets p) F, colourValue_add]
      ring
    · rw [colourValue_cons, ih, colourValue_cons, mul_left_comm]

/-- Gluing keeps values. -/
theorem colourValue_amalgamate (κ : A → Bool) (F : Multiset (ComponentData A)) :
    colourValue κ (amalgamate F) = colourValue κ F := by
  induction F using Multiset.induction with
  | empty => rfl
  | cons p F ih =>
    rw [amalgamate, Multiset.foldr_cons, ← amalgamate, colourValue_insertComponent, ih,
      colourValue_cons]

variable [Fintype A] [Fintype A']

open scoped Classical in
/-- Forgetting labels sums over their colours. -/
theorem sum_colourValue_eq_comap {φ : A' → A} (hφ : Function.Injective φ)
    {F : Multiset (ComponentData A)}
    (hF : ∀ a ∉ Set.range φ, F.countP (fun p => a ∈ p.boundary) = 1) (κ' : A' → Bool) :
    ∑ κ ∈ Finset.univ.filter (fun κ : A → Bool => κ ∘ φ = κ'), colourValue κ F =
      colourValue κ' (F.map (ComponentData.comap φ)) := by
  have key : ∀ s : Finset A, (∀ a ∈ s, F.countP (fun p => a ∈ p.boundary) = 1) → ∀ κ₀ : A → Bool,
      ∑ κ ∈ Finset.univ.filter (fun κ : A → Bool => ∀ a ∉ s, κ a = κ₀ a), colourValue κ F =
        colourValue κ₀ (F.map fun p => ⟨p.boundary \ s, p.degree, p.dots⟩) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _ κ₀
      rw [show (Finset.univ.filter fun κ : A → Bool => ∀ a ∉ (∅ : Finset A), κ a = κ₀ a) = {κ₀} by
        ext κ; simp [funext_iff]]
      simp
    | insert a s ha ih =>
      intro hs κ₀
      have hsum : ∀ b, (Finset.univ.filter fun κ : A → Bool =>
            ∀ x ∉ insert a s, κ x = κ₀ x).filter (fun κ => κ a = b) =
          Finset.univ.filter fun κ : A → Bool => ∀ x ∉ s, κ x = Function.update κ₀ a b x := by
        intro b
        ext κ
        simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h, rfl⟩ x hx
          rcases eq_or_ne x a with rfl | hxa
          · simp
          · rw [Function.update_of_ne hxa, h x ⟨hxa, hx⟩]
        · exact fun h => ⟨fun x hx => by rw [h x hx.2, Function.update_of_ne hx.1],
            by rw [h a ha, Function.update_self]⟩
      rw [← Finset.sum_fiberwise _ (fun κ : A → Bool => κ a),
        Finset.sum_congr rfl fun b _ => by
          rw [hsum b, ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))]]
      obtain ⟨p, hp, hap⟩ := Multiset.countP_pos.1
        (by rw [hs a (Finset.mem_insert_self _ _)]; exact Nat.one_pos)
      obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hp
      have hG : ∀ q ∈ G, a ∉ q.boundary := by
        have := hs a (Finset.mem_insert_self _ _)
        rw [Multiset.countP_cons, if_pos hap, Nat.succ_inj, Multiset.countP_eq_zero] at this
        exact this
      have hrest : ∀ b, colourValue (Function.update κ₀ a b)
          (G.map fun q => ⟨q.boundary \ s, q.degree, q.dots⟩) =
          colourValue κ₀ (G.map fun q => ⟨q.boundary \ insert a s, q.degree, q.dots⟩) := by
        intro b
        simp only [colourValue, Multiset.map_map]
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun q hq => ?_)
        simp only [Function.comp_apply]
        rw [show q.boundary \ insert a s = q.boundary \ s by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨fun h => ⟨h.1, h.2.2⟩,
            fun h => ⟨h.1, fun e => hG q hq (by rw [← e]; exact h.1), h.2⟩⟩]
        exact componentColourValue_congr fun x hx =>
          Function.update_of_ne (fun e => hG q hq (by rw [← e]; exact (Finset.mem_sdiff.1 hx).1))
            _ _
      simp only [Multiset.map_cons, colourValue_cons, hrest, ← Finset.sum_mul]
      congr 1
      simp only [componentColourValue]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · refine if_congr ⟨fun h x hx => ?_, fun h x hx => ?_⟩ rfl rfl
        · simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
          simpa [hx.2.1] using h x (Finset.mem_sdiff.2 ⟨hx.1, hx.2.2⟩)
        · rcases eq_or_ne x a with rfl | hxa
          · simp
          · simp only [Finset.mem_sdiff] at hx
            simpa [hxa] using h x (by simp [hx.1, hx.2, hxa])
      · exact fun b _ hb => if_neg fun h => hb (by simpa using h a (by simp [hap, ha]))
      · exact fun h => absurd (Finset.mem_univ _) h
  let s : Finset A := Finset.univ.filter fun a => a ∉ Set.range φ
  let κ₀ : A → Bool := Function.extend φ κ' fun _ => false
  have hκ₀ : κ₀ ∘ φ = κ' := funext fun a => by simp [κ₀, hφ.extend_apply]
  rw [show (Finset.univ.filter fun κ : A → Bool => κ ∘ φ = κ') =
      Finset.univ.filter fun κ : A → Bool => ∀ a ∉ s, κ a = κ₀ a by
    ext κ
    simp [s, ← hκ₀, funext_iff], key s (fun a ha => hF a (Finset.mem_filter.1 ha).2) κ₀,
    colourValue, colourValue, Multiset.map_map, Multiset.map_map, ← hκ₀]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun p _ => ?_)
  simp only [Function.comp_apply, componentColourValue]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine propext ?_
  simp only [Finset.mem_sdiff, mem_comap_boundary, s, Finset.mem_filter,
    Finset.mem_univ, true_and, not_not, Set.mem_range, and_imp, forall_exists_index]
  exact ⟨fun h a ha => h _ ha a rfl, fun h _ ha a e => by subst e; exact h a ha⟩

end Values

variable {n : ℕ} {S T U : Smoothing n}

/-- A colouring of the boundary of a cobordism: of the circles of both ends and of the segments. -/
abbrev boundaryColour (x : S.Circle → Bool) (y : T.Circle → Bool) (e : Fin n → Bool) :
    Atom S T → Bool :=
  Sum.elim x (Sum.elim y e)

/-- The value of a cobordism under a colouring of its boundary. -/
def cobordismColour (f : Cobordism S T) (x : S.Circle → Bool) (y : T.Circle → Bool)
    (e : Fin n → Bool) : GaussianInt :=
  colourValue (boundaryColour x y e) f.components

theorem cobordismColour_comp (f : Cobordism S T) (g : Cobordism T U) (x : S.Circle → Bool)
    (y : U.Circle → Bool) (e : Fin n → Bool) :
    cobordismColour (f.comp g) x y e =
      ∑ z, cobordismColour f x z e * cobordismColour g z y e := by
  classical
  rw [cobordismColour, comp_components, compComponents, ← sum_colourValue_eq_comap]
  · refine Finset.sum_nbij' (fun κ => κ ∘ inr ∘ inl)
      (fun z => Sum.elim x (Sum.elim z (Sum.elim y e))) (fun κ _ => Finset.mem_univ _)
      (fun z _ => ?_) (fun κ hκ => ?_) (fun z _ => rfl) fun κ hκ => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext ?_⟩
      rintro (a | a | a) <;> rfl
    · funext a
      have h := congrFun (Finset.mem_filter.1 hκ).2
      rcases a with c | c | c | i
      exacts [(h (inl c)).symm, rfl, (h (inr (inl c))).symm, (h (inr (inr i))).symm]
    · have h := congrFun (Finset.mem_filter.1 hκ).2
      rw [colourValue_amalgamate, colourValue_add, colourValue_map, colourValue_map]
      congr 1 <;> refine congrArg (colourValue · _) (funext ?_) <;> rintro (c | c | i)
      exacts [h (inl c), rfl, h (inr (inr i)), rfl, h (inr (inl c)), h (inr (inr i))]
  · exact Function.injective_id.sumMap inr_injective
  · intro a ha
    refine countP_amalgamate (Multiset.countP_pos.1 ?_)
    rw [countP_stack]
    rcases a with c | c | c | i <;> simp

theorem cobordismColour_sideBySide {C : Type} [Fintype C] [DecidableEq C] (g : Cobordism S T)
    (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty)
    (x : (S.addCircles C).Circle → Bool) (y : T.Circle → Bool) (e : Fin n → Bool) :
    cobordismColour (sideBySide g P) x y e =
      cobordismColour g (x ∘ inl) y e * cobordismColour P (x ∘ inr) Fin.elim0 Fin.elim0 := by
  show colourValue _ (_ + _) = _
  rw [colourValue_add, colourValue_map, colourValue_map]
  congr 1 <;> refine congrArg (colourValue · _) (funext ?_) <;> rintro (c | c | i) <;>
    first | rfl | exact c.elim0 | exact i.elim0

/-- Values vanish on S, T and 4Tu. -/
theorem localRelations_colour {r : LocalPicture ℤ} (hr : r ∈ localRelations ℤ)
    (l : Fin r.1 → Bool) :
    (r.2.sum fun P c => c • cobordismColour P l Fin.elim0 Fin.elim0) = 0 := by
  classical
  simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  have hclosed : ∀ g : ℕ, cobordismColour (closedSurface g 0) (Fin.elim0 : Fin 0 → Bool)
      Fin.elim0 Fin.elim0 = colourWeight false (2 - 2 * g) + colourWeight true (2 - 2 * g) := by
    intro g
    simp [cobordismColour, closedSurface, colourValue, componentColourValue,
      Fintype.univ_bool, add_comm]
  have hid : cobordismColour (Cobordism.id Smoothing.empty) (Fin.elim0 : Fin 0 → Bool) Fin.elim0
      Fin.elim0 = 1 := by
    simp [cobordismColour, colourValue, idComponents]
  rw [← Finsupp.linearCombination_apply]
  rcases hr with rfl | rfl | rfl
  · simp only at l ⊢
    rw [Finsupp.linearCombination_single, Subsingleton.elim l Fin.elim0, hclosed]
    simp [colourWeight, gaussianI]
    decide
  · simp only at l ⊢
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Subsingleton.elim l Fin.elim0, hclosed, hid]
    simp [colourWeight]
    decide
  · simp only at l ⊢
    rw [map_sub, map_sub, _root_.map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    have htube : ∀ (i j : Fin 4) (h : i ≠ j),
        cobordismColour (tube i j h) l Fin.elim0 Fin.elim0 =
          (if l j = l i then 1 else 0) *
            ∏ c ∈ ({i, j} : Finset (Fin 4))ᶜ, colourWeight (l c) 1 := by
      intro i j h
      simp only [cobordismColour, tube, colourValue_cons]
      congr 1
      · rw [componentColourValue_of_mem _ (a := inl i) (by simp)]
        simp [colourWeight]
      · simp only [colourValue, Multiset.map_map, Finset.prod_map_val]
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [Function.comp_apply, componentColourValue_of_mem _ (a := inl c) (by simp)]
        simp
    rw [htube, htube, htube, htube,
      show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} from by decide,
      show ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} from by decide,
      show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} from by decide,
      show ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} from by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)]
    cases l 0 <;> cases l 1 <;> cases l 2 <;> cases l 3 <;>
      simp [colourWeight, gaussianI] <;> decide

/-- The value of a morphism modulo S, T and 4Tu under a colouring of its boundary. -/
def colourHom (x : S.Circle → Bool) (y : T.Circle → Bool) (e : Fin n → Bool) :
    LocalHom (localRelations ℤ) S T →ₗ[ℤ] GaussianInt :=
  Submodule.liftQ _ (Finsupp.linearCombination ℤ fun f => cobordismColour f x y e) <| by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, X, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, glueLocal, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply]
    simp only [Function.comp_apply, cobordismColour_comp, cobordismColour_sideBySide,
      Finset.smul_sum, Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ => ?_
    have h := localRelations_colour hr (z ∘ inr)
    rw [Finsupp.sum] at h
    simp only [← mul_smul_comm, ← Finset.mul_sum, h, mul_zero]

theorem colourHom_localClass (f : Cobordism S T) (x : S.Circle → Bool) (y : T.Circle → Bool)
    (e : Fin n → Bool) : colourHom x y e (localClass _ f) = cobordismColour f x y e := by
  show Finsupp.linearCombination ℤ _ (Finsupp.single f 1) = _
  simp

/-- The value of a composite is the sum over the colourings in the middle. -/
theorem colourHom_localComp (u : LocalHom (localRelations ℤ) S T)
    (v : LocalHom (localRelations ℤ) T U) (x : S.Circle → Bool) (y : U.Circle → Bool)
    (e : Fin n → Bool) :
    colourHom x y e (localComp u v) = ∑ z, colourHom x z e u * colourHom z y e v := by
  induction u using Submodule.Quotient.induction_on with | _ u => ?_
  induction v using Submodule.Quotient.induction_on with | _ v => ?_
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' h h' => simp [h, h', add_mul, Finset.sum_add_distrib]
  | single f a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' h h' => simp [h, h', mul_add, Finset.sum_add_distrib]
    | single g b =>
      show Finsupp.linearCombination ℤ (fun h => cobordismColour h x y e)
          (compLinear (Finsupp.single f a) (Finsupp.single g b)) =
        ∑ z, Finsupp.linearCombination ℤ (fun h => cobordismColour h x z e) (Finsupp.single f a) *
          Finsupp.linearCombination ℤ (fun h => cobordismColour h z y e) (Finsupp.single g b)
      simp [cobordismColour_comp, Finset.smul_sum]
      exact Finset.sum_congr rfl fun z _ => mul_mul_mul_comm _ _ _ _

end Canon.BarNatan

end
