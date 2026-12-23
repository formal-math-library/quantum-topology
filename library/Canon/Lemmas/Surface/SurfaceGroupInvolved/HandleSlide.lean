/-
Groups with two generators are involved in the outer automorphisms of surface groups of genus at
least three.
-/
import Canon.Lemmas.GroupTheory.Involved
import Canon.Lemmas.Surface.SurfaceGroupInvolved.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Handle slides and finite quotients of the outer automorphism group

In genus at least three the slide of the handle `0` along the handle `1` is an automorphism that
sends the homomorphisms `φ_s : b₀ ↦ s⁻¹, b₁ ↦ p, b₂ ↦ r`, all other generators to `1`, to
`φ_(p s)` up to conjugation, and its conjugate by the exchange of the handles `1` and `2` sends
them to `φ_(r s)`.  When `p` and `r` generate a finite group `T` this gives a finite index
subgroup of the automorphism group, containing the inner ones, that maps onto `T`.

## Main result

* `Surface.surfaceGroup.exists_finiteIndex_surjective_of_three_le`
-/

noncomputable section

namespace Surface.surfaceGroup

variable {m : ℕ}

/-- A function given by cases at the second place. -/
theorem cases_one {n : ℕ} {α : Type*} (a : α) (f : Fin (n + 1) → α) :
    Fin.cases (motive := fun _ => α) a f 1 = f 0 := rfl

/-- A function given by cases at the third place. -/
theorem cases_two {n : ℕ} {α : Type*} (a : α) (f : Fin (n + 2) → α) :
    Fin.cases (motive := fun _ => α) a f 2 = f 1 := rfl

/-- The element along which the other handles are conjugated by a slide. -/
def slideConj : surfaceGroup (m + 3) := genA 0 * (genB 1)⁻¹

/-- The relation with the first two handles apart. -/
theorem prod_first_two :
    genA 0 * genB 0 * (genA 0)⁻¹ * (genB (0 : Fin (m + 3)))⁻¹ *
      (genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ *
        (List.ofFn fun i : Fin (m + 1) => genA i.succ.succ * genB i.succ.succ *
          (genA i.succ.succ)⁻¹ * (genB i.succ.succ)⁻¹).prod) = 1 := by
  have h := prod_handles (g := m + 3)
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons] at h
  exact h

/-- The slide as an endomorphism. -/
def slideHom : surfaceGroup (m + 3) →* surfaceGroup (m + 3) :=
  ofHandles
    (Fin.cases (genA 0) (Fin.cases ((genB 1)⁻¹ * genA 0 * genA 1 * genB 1)
      fun i => slideConj * genA i.succ.succ * slideConj⁻¹))
    (Fin.cases ((genB 1)⁻¹ * genA 0 * genB 0) (Fin.cases (genB 1)
      fun i => slideConj * genB i.succ.succ * slideConj⁻¹))
    (by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [show (fun i : Fin (m + 1) => slideConj * genA i.succ.succ * slideConj⁻¹ *
            (slideConj * genB i.succ.succ * slideConj⁻¹) *
            (slideConj * genA i.succ.succ * slideConj⁻¹)⁻¹ *
            (slideConj * genB i.succ.succ * slideConj⁻¹)⁻¹) =
          fun i : Fin (m + 1) => slideConj * (genA i.succ.succ * genB i.succ.succ *
            (genA i.succ.succ)⁻¹ * (genB i.succ.succ)⁻¹) * slideConj⁻¹
            from funext fun i => by group,
        prod_ofFn_conj]
      calc _ = slideConj * (genA 0 * genB 0 * (genA 0)⁻¹ * (genB (0 : Fin (m + 3)))⁻¹ *
            (genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ *
              (List.ofFn fun i : Fin (m + 1) => genA i.succ.succ * genB i.succ.succ *
                (genA i.succ.succ)⁻¹ * (genB i.succ.succ)⁻¹).prod)) * slideConj⁻¹ := by
            simp only [slideConj]; group
        _ = 1 := by rw [prod_first_two]; group)

/-- The inverse slide as an endomorphism. -/
def slideInvHom : surfaceGroup (m + 3) →* surfaceGroup (m + 3) :=
  ofHandles
    (Fin.cases (genA 0) (Fin.cases ((genA 0)⁻¹ * genB 1 * genA 1 * (genB 1)⁻¹)
      fun i => slideConj⁻¹ * genA i.succ.succ * slideConj⁻¹⁻¹))
    (Fin.cases ((genA 0)⁻¹ * genB 1 * genB 0) (Fin.cases (genB 1)
      fun i => slideConj⁻¹ * genB i.succ.succ * slideConj⁻¹⁻¹))
    (by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [show (fun i : Fin (m + 1) => slideConj⁻¹ * genA i.succ.succ * slideConj⁻¹⁻¹ *
            (slideConj⁻¹ * genB i.succ.succ * slideConj⁻¹⁻¹) *
            (slideConj⁻¹ * genA i.succ.succ * slideConj⁻¹⁻¹)⁻¹ *
            (slideConj⁻¹ * genB i.succ.succ * slideConj⁻¹⁻¹)⁻¹) =
          fun i : Fin (m + 1) => slideConj⁻¹ * (genA i.succ.succ * genB i.succ.succ *
            (genA i.succ.succ)⁻¹ * (genB i.succ.succ)⁻¹) * slideConj⁻¹⁻¹ from
            funext fun i => by group,
        prod_ofFn_conj]
      calc _ = slideConj⁻¹ * (genA 0 * genB 0 * (genA 0)⁻¹ * (genB (0 : Fin (m + 3)))⁻¹ *
            (genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ *
              (List.ofFn fun i : Fin (m + 1) => genA i.succ.succ * genB i.succ.succ *
                (genA i.succ.succ)⁻¹ * (genB i.succ.succ)⁻¹).prod)) * slideConj := by
            simp only [slideConj]; group
        _ = 1 := by rw [prod_first_two]; group)

/-- **The slide** of the handle `0` along the handle `1`. -/
def slide : MulAut (surfaceGroup (m + 3)) :=
  autOfInverse slideHom slideInvHom
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [slideHom, slideInvHom]
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [slideHom, slideInvHom, cases_one]; group
        | succ i => simp [slideHom, slideInvHom, slideConj, cases_one]; group)
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [slideHom, slideInvHom, cases_one]; group
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [slideHom, slideInvHom, cases_one]
        | succ i => simp [slideHom, slideInvHom, slideConj, cases_one]; group)
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [slideHom, slideInvHom]
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [slideHom, slideInvHom, cases_one]; group
        | succ i => simp [slideHom, slideInvHom, slideConj, cases_one]; group)
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [slideHom, slideInvHom, cases_one]; group
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [slideHom, slideInvHom, cases_one]
        | succ i => simp [slideHom, slideInvHom, slideConj, cases_one]; group)

/-- The exchange of the handles `1` and `2` as an endomorphism. -/
def exchangeHom : surfaceGroup (m + 3) →* surfaceGroup (m + 3) :=
  ofHandles
    (Fin.cases (genA 0) (Fin.cases
      (genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * genA 2 *
        (genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹)⁻¹)
      (Fin.cases (genA 1) fun i => genA i.succ.succ.succ)))
    (Fin.cases (genB 0) (Fin.cases
      (genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * genB 2 *
        (genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹)⁻¹)
      (Fin.cases (genB 1) fun i => genB i.succ.succ.succ)))
    (by
      have h := prod_handles (g := m + 3)
      simp only [List.ofFn_succ, List.prod_cons, Fin.cases_zero, Fin.cases_succ,
        Fin.succ_zero_eq_one',
        Fin.succ_one_eq_two'] at h ⊢
      rw [← h]
      group)

/-- The inverse exchange as an endomorphism. -/
def exchangeInvHom : surfaceGroup (m + 3) →* surfaceGroup (m + 3) :=
  ofHandles
    (Fin.cases (genA 0) (Fin.cases (genA 2) (Fin.cases
      ((genA 2 * genB 2 * (genA 2)⁻¹ * (genB 2)⁻¹)⁻¹ * genA 1 *
        (genA 2 * genB 2 * (genA 2)⁻¹ * (genB 2)⁻¹))
      fun i => genA i.succ.succ.succ)))
    (Fin.cases (genB 0) (Fin.cases (genB 2) (Fin.cases
      ((genA 2 * genB 2 * (genA 2)⁻¹ * (genB 2)⁻¹)⁻¹ * genB 1 *
        (genA 2 * genB 2 * (genA 2)⁻¹ * (genB 2)⁻¹))
      fun i => genB i.succ.succ.succ)))
    (by
      have h := prod_handles (g := m + 3)
      simp only [List.ofFn_succ, List.prod_cons, Fin.cases_zero, Fin.cases_succ,
        Fin.succ_zero_eq_one',
        Fin.succ_one_eq_two'] at h ⊢
      rw [← h]
      group)

/-- **The exchange** of the handles `1` and `2`. -/
def exchange : MulAut (surfaceGroup (m + 3)) :=
  autOfInverse exchangeHom exchangeInvHom
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [exchangeHom, exchangeInvHom]
      | succ i =>
        induction i using Fin.cases with
        | zero =>
          simp [exchangeHom, exchangeInvHom, cases_one, cases_two]
          group
        | succ i =>
          induction i using Fin.cases with
          | zero => simp [exchangeHom, exchangeInvHom, cases_one, cases_two]
          | succ i => simp [exchangeHom, exchangeInvHom])
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [exchangeHom, exchangeInvHom]
      | succ i =>
        induction i using Fin.cases with
        | zero =>
          simp [exchangeHom, exchangeInvHom, cases_one, cases_two]
          group
        | succ i =>
          induction i using Fin.cases with
          | zero => simp [exchangeHom, exchangeInvHom, cases_one, cases_two]
          | succ i => simp [exchangeHom, exchangeInvHom])
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [exchangeHom, exchangeInvHom]
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [exchangeHom, exchangeInvHom, cases_one, cases_two]
        | succ i =>
          induction i using Fin.cases with
          | zero =>
            simp [exchangeHom, exchangeInvHom, cases_one, cases_two]
            group
          | succ i => simp [exchangeHom, exchangeInvHom])
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [exchangeHom, exchangeInvHom]
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [exchangeHom, exchangeInvHom, cases_one, cases_two]
        | succ i =>
          induction i using Fin.cases with
          | zero =>
            simp [exchangeHom, exchangeInvHom, cases_one, cases_two]
            group
          | succ i => simp [exchangeHom, exchangeInvHom])

variable {T : Type} [Group T]

/-- The homomorphism `b₀ ↦ s⁻¹, b₁ ↦ p, b₂ ↦ r` that kills the other generators. -/
def testHom (p r s : T) : surfaceGroup (m + 3) →* T :=
  ofHandles (fun _ => 1) (Fin.cases s⁻¹ (Fin.cases p (Fin.cases r fun _ => 1))) (by simp)

/-- The slide moves a test homomorphism by left multiplication, up to conjugation. -/
theorem testHom_comp_slide (p r s : T) :
    (testHom p r s).comp (slide (m := m)).toMonoidHom =
      (MulAut.conj p⁻¹).toMonoidHom.comp (testHom p r (p * s)) := by
  refine hom_ext (fun i => ?_) fun i => ?_
  · induction i using Fin.cases with
    | zero => simp [slide, slideHom, testHom]
    | succ i =>
      induction i using Fin.cases with
      | zero => simp [slide, slideHom, testHom, cases_one]
      | succ i => simp [slide, slideHom, testHom, slideConj]
  · induction i using Fin.cases with
    | zero => simp [slide, slideHom, testHom, cases_one, mul_assoc]
    | succ i =>
      induction i using Fin.cases with
      | zero => simp [slide, slideHom, testHom, cases_one]
      | succ i => simp [slide, slideHom, testHom, slideConj, cases_one, mul_assoc]

/-- The exchange interchanges the two parameters of a test homomorphism. -/
theorem testHom_comp_exchange (p r s : T) :
    (testHom p r s).comp (exchange (m := m)).toMonoidHom = testHom r p s := by
  refine hom_ext (fun i => ?_) fun i => ?_
  · induction i using Fin.cases with
    | zero => simp [exchange, exchangeHom, testHom]
    | succ i =>
      induction i using Fin.cases with
      | zero => simp [exchange, exchangeHom, testHom, cases_one]
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [exchange, exchangeHom, testHom, cases_one, cases_two]
        | succ i => simp [exchange, exchangeHom, testHom]
  · induction i using Fin.cases with
    | zero => simp [exchange, exchangeHom, testHom]
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        simp [exchange, exchangeHom, testHom, cases_one, cases_two]
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [exchange, exchangeHom, testHom, cases_one, cases_two]
        | succ i => simp [exchange, exchangeHom, testHom]

/-- The permutations that commute with conjugation and move the test homomorphisms by left
multiplication, up to conjugation. -/
def testStabilizer (p r : T) : Subgroup (Equiv.Perm (surfaceGroup (m + 3) →* T)) where
  carrier := {e | (∀ (c : T) φ, e ((MulAut.conj c).toMonoidHom.comp φ) =
    (MulAut.conj c).toMonoidHom.comp (e φ)) ∧ ∃ u : T, ∀ s : T, ∃ c : T,
      e (testHom p r s) = (MulAut.conj c).toMonoidHom.comp (testHom p r (u * s))}
  one_mem' := ⟨fun _ _ => rfl, 1, fun s => ⟨1, MonoidHom.ext fun x => by simp⟩⟩
  mul_mem' := by
    rintro e e' ⟨he, u, hu⟩ ⟨he', u', hu'⟩
    refine ⟨fun c φ => by rw [Equiv.Perm.mul_apply, he', he]; rfl, u * u', fun s => ?_⟩
    obtain ⟨c', hc'⟩ := hu' s
    obtain ⟨c, hc⟩ := hu (u' * s)
    refine ⟨c' * c, ?_⟩
    rw [Equiv.Perm.mul_apply, hc', he, hc, mul_assoc u]
    ext x
    simp [mul_assoc]
  inv_mem' := by
    rintro e ⟨he, u, hu⟩
    refine ⟨fun c φ => by rw [Equiv.Perm.inv_eq_iff_eq, he]; simp, u⁻¹, fun s => ?_⟩
    obtain ⟨c, hc⟩ := hu (u⁻¹ * s)
    rw [mul_inv_cancel_left] at hc
    refine ⟨c⁻¹, ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, he, hc]
    ext x
    simp [mul_assoc]

/-- When `p` and `r` generate, a test homomorphism up to conjugation determines the product with
the parameter. -/
theorem eq_of_testHom_conj {p r : T} (hgen : Subgroup.closure {p, r} = ⊤) {c c' v v' : T}
    (h : (MulAut.conj c).toMonoidHom.comp (testHom (m := m) p r v) =
      (MulAut.conj c').toMonoidHom.comp (testHom p r v')) : v = v' := by
  have hB : ∀ i, c * testHom (m := m) p r v (genB i) * c⁻¹ =
      c' * testHom p r v' (genB i) * c'⁻¹ := fun i => by
    simpa using DFunLike.congr_fun h (genB i)
  have hd : ∀ y, y ∈ ({p, r} : Set T) → c'⁻¹ * c * y = y * (c'⁻¹ * c) := by
    intro y hy
    have h1 : c * y * c⁻¹ = c' * y * c'⁻¹ := by
      rcases hy with rfl | rfl
      · simpa [testHom, cases_one] using hB (Fin.succ 0)
      · simpa [testHom, cases_one, cases_two] using hB (Fin.succ (Fin.succ 0))
    calc c'⁻¹ * c * y = c'⁻¹ * (c * y * c⁻¹) * c := by group
      _ = y * (c'⁻¹ * c) := by rw [h1]; group
  have hc : ∀ y : T, c'⁻¹ * c * y = y * (c'⁻¹ * c) := fun y => by
    have hle : Subgroup.closure {p, r} ≤ Subgroup.centralizer {c'⁻¹ * c} :=
      (Subgroup.closure_le _).2 fun z hz => Subgroup.mem_centralizer_singleton_iff.2 (hd z hz).symm
    exact (Subgroup.mem_centralizer_singleton_iff.1 (hle (hgen ▸ Subgroup.mem_top y))).symm
  have h0 := hB 0
  simp only [testHom, ofHandles_genB, Fin.cases_zero] at h0
  have h1 : c'⁻¹ * c * v⁻¹ = v'⁻¹ * (c'⁻¹ * c) := by
    calc c'⁻¹ * c * v⁻¹ = c'⁻¹ * (c * v⁻¹ * c⁻¹) * c := by group
      _ = v'⁻¹ * (c'⁻¹ * c) := by rw [h0]; group
  rw [hc] at h1
  exact inv_injective (mul_right_cancel h1)

open Classical in
/-- **In genus at least three a finite group with two generators is a quotient of a subgroup of
finite index of the automorphism group, by a map that kills the inner automorphisms.** -/
theorem exists_finiteIndex_surjective_of_three_le [Finite T] {p r : T}
    (hgen : Subgroup.closure {p, r} = ⊤) (m : ℕ) :
    ∃ (H : Subgroup (MulAut (surfaceGroup (m + 3)))) (f : H →* T), H.FiniteIndex ∧
      (MulAut.conj : surfaceGroup (m + 3) →* _).range ≤ H ∧ Function.Surjective f ∧
      ∀ x : H, (x : MulAut _) ∈ (MulAut.conj : surfaceGroup (m + 3) →* _).range → f x = 1 := by
  set Q := testStabilizer (m := m) p r with hQ
  have : Finite (surfaceGroup (m + 3) →* T) := finite_monoidHom
  have hex : ∀ e : Q, ∃ u : T, ∀ s, ∃ c : T,
      (e : Equiv.Perm (surfaceGroup (m + 3) →* T)) (testHom p r s) =
      (MulAut.conj c).toMonoidHom.comp (testHom p r (u * s)) := fun e => e.2.2
  have huniq : ∀ (e : Q) {u : T} {s c : T},
      (e : Equiv.Perm (surfaceGroup (m + 3) →* T)) (testHom p r s) =
      (MulAut.conj c).toMonoidHom.comp (testHom p r (u * s)) → (hex e).choose = u := by
    intro e u s c h
    obtain ⟨c', hc'⟩ := (hex e).choose_spec s
    exact mul_right_cancel (eq_of_testHom_conj hgen (hc'.symm.trans h))
  let val : Q →* T := MonoidHom.mk' (fun e => (hex e).choose) fun e e' => by
    obtain ⟨c', hc'⟩ := (hex e').choose_spec 1
    obtain ⟨c, hc⟩ := (hex e).choose_spec ((hex e').choose * 1)
    refine huniq (e * e') (s := 1) (c := c' * c) ?_
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hc', e.2.1, hc, mul_assoc (hex e).choose]
    ext x
    simp [mul_assoc]
  set ρ := precompAction (m + 3) T with hρ
  have hcomm : ∀ (α : MulAut (surfaceGroup (m + 3))) (c : T) φ,
      ρ α ((MulAut.conj c).toMonoidHom.comp φ) = (MulAut.conj c).toMonoidHom.comp (ρ α φ) :=
    fun _ _ _ => rfl
  let S : Subgroup T := (val.comp (ρ.subgroupComap Q)).range
  have hmem : ∀ (α : MulAut (surfaceGroup (m + 3))) (u : T), (∀ s : T, ∃ c : T,
      (testHom p r s).comp α.toMonoidHom =
        (MulAut.conj c).toMonoidHom.comp (testHom p r (u * s))) → u ∈ S := by
    intro α u hu
    have hQα : ρ α⁻¹ ∈ Q := ⟨hcomm _, u, fun s => hu s⟩
    obtain ⟨c, hc⟩ := hu 1
    exact ⟨⟨α⁻¹, hQα⟩, huniq ⟨ρ α⁻¹, hQα⟩ (s := 1) (c := c) hc⟩
  have hp : ∀ (p r s : T), (testHom p r s).comp (slide (m := m)).toMonoidHom =
      (MulAut.conj p⁻¹).toMonoidHom.comp (testHom p r (p * s)) := testHom_comp_slide
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hmem slide p fun s => ⟨p⁻¹, hp p r s⟩,
      hmem (exchange * slide * exchange⁻¹) r fun s => ⟨r⁻¹, ?_⟩⟩
    have hx : ∀ p r s : T, (testHom (m := m) p r s).comp (exchange⁻¹ : MulAut _).toMonoidHom =
        testHom r p s := fun p r s => by
      conv_lhs => rw [← testHom_comp_exchange r p s]
      ext x
      simp
    calc (testHom p r s).comp (exchange * slide * exchange⁻¹ : MulAut _).toMonoidHom
        = (((testHom (m := m) p r s).comp exchange.toMonoidHom).comp slide.toMonoidHom).comp
            (exchange⁻¹ : MulAut _).toMonoidHom := rfl
      _ = _ := by rw [testHom_comp_exchange, hp, MonoidHom.comp_assoc, hx]
  obtain ⟨f, hfin, hf, hval⟩ := Group.IsInvolved.exists_of_finite_image ρ Q val fun u => by
    obtain ⟨⟨α, hα⟩, h⟩ := (hS ▸ Subgroup.mem_top u : u ∈ S)
    exact ⟨α, hα, h⟩
  have hinner : ∀ (w : surfaceGroup (m + 3)) (s : T),
      ρ (MulAut.conj w) (testHom p r s) = (MulAut.conj (testHom p r s w)⁻¹).toMonoidHom.comp
        (testHom p r (1 * s)) := fun w s => by
    ext x
    simp [hρ, precompAction, mul_assoc]
  have hconjQ : ∀ w, ρ (MulAut.conj w) ∈ Q := fun w =>
    ⟨hcomm _, 1, fun s => ⟨_, hinner w s⟩⟩
  refine ⟨_, f, hfin, ?_, hf, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact hconjQ w
  · rintro ⟨_, hx⟩ ⟨w, rfl⟩
    rw [hval _ hx]
    exact huniq _ (hinner w 1)

end Surface.surfaceGroup
