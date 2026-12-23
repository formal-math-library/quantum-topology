import Canon.Lemmas.StatementNotions.Supercohomology.Kan

/-!
# Spheres in the superspace of supercohomology

A simplex with given pointed faces exists if and only if the alternating sum of the values of these
faces vanishes, in the dimensions of the three layers, and always in other dimensions.
-/

namespace StatementNotions.Supersimplex

open Supercocycle Cochain

/-- The zero cocycle. -/
def zero (ι : Type) : Supersimplex ι where
  parity _ _ := 0
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana _ _ _ := 0
  fermion _ _ _ _ := 0
  phase _ _ _ _ _ := 1
  majorana_coboundary _ _ _ _ := by simp
  fermion_coboundary _ _ _ _ _ := by simp [fermionCoboundary]
  phase_coboundary _ _ _ _ _ _ := by
    simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary]

/-- A cocycle on a simplex is pointed if it vanishes on the boundary. -/
def IsPointed {n : ℕ} (x : Supersimplex (Fin n)) : Prop :=
  ∀ {m : ℕ} (v : Fin m → Fin n), InBoundary v → pullback v x = zero (Fin m)

variable {n : ℕ} {g : Fin (n + 1) → Supersimplex (Fin n)}

/-- A tuple in the boundary lies in a face. -/
theorem exists_face_boundary {m : ℕ} {v : Fin m → Fin (n + 1)} (hv : InBoundary v) :
    ∃ (j : Fin (n + 1)) (w : Fin m → Fin n), v = j.succAbove ∘ w := by
  obtain ⟨j, h⟩ := hv
  choose w hw using fun a => Fin.exists_succAbove_eq (h a)
  exact ⟨j, w, (funext hw).symm⟩

/-- Pointed faces agree where they meet. -/
theorem pullback_eq_of_isPointed (hg : ∀ j, IsPointed (g j)) {m : ℕ} {j k : Fin (n + 1)}
    {w w' : Fin m → Fin n} (h : j.succAbove ∘ w = k.succAbove ∘ w') :
    pullback w (g j) = pullback w' (g k) := by
  by_cases hjk : j = k
  · subst hjk
    rw [(Fin.succAbove_right_injective.comp_left h : w = w')]
  · have key {j k : Fin (n + 1)} {w w' : Fin m → Fin n} (hjk : j ≠ k)
        (h : j.succAbove ∘ w = k.succAbove ∘ w') : InBoundary w := by
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm hjk)
      exact ⟨l, fun i hi => Fin.succAbove_ne k (w' i)
        ((congrFun h i).symm.trans ((congrArg j.succAbove hi).trans hl))⟩
    rw [hg j w (key hjk h), hg k w' (key (Ne.symm hjk) h.symm)]

/-- The cocycles on the tuples in the boundary of a simplex with given pointed faces. -/
theorem exists_boundaryFamily (hg : ∀ j, IsPointed (g j)) :
    ∃ R : Family fun m (v : Fin m → Fin (n + 1)) => InBoundary v,
      ∀ (j : Fin (n + 1)) {m : ℕ} (w : Fin m → Fin n) (h : InBoundary (j.succAbove ∘ w)),
        R.val (j.succAbove ∘ w) h = pullback w (g j) := by
  choose J W hW using fun (m : ℕ) (v : Fin m → Fin (n + 1)) (hv : InBoundary v) =>
    exists_face_boundary hv
  exact ⟨{
    val := fun {m} v hv => pullback (W m v hv) (g (J m v hv))
    comp := fun {m l v} ⟨j, h⟩ φ => ⟨j, fun i => h (φ i)⟩
    val_comp := fun {m l} v hv φ => pullback_eq_of_isPointed hg (w' := W m v hv ∘ φ)
      ((hW l _ _).symm.trans (congrArg (· ∘ φ) (hW m v hv))) },
    fun j {m} w h => pullback_eq_of_isPointed hg (hW m _ h).symm⟩

/-- A tuple with fewer entries than a face has vertices lies in the boundary of a face. -/
theorem exists_isPointed {m : ℕ} (hm : m + 1 < n + 1) (v : Fin m → Fin (n + 1)) :
    ∃ (j : Fin (n + 1)) (w : Fin m → Fin n), v = j.succAbove ∘ w ∧ InBoundary w := by
  have h1 : ∃ j, ∀ i, v i ≠ j := by
    by_contra! h
    have := Fintype.card_le_of_surjective v h
    simp at this
    omega
  obtain ⟨j, w, rfl⟩ := exists_face_boundary h1
  refine ⟨j, w, rfl, ?_⟩
  by_contra h
  unfold InBoundary at h
  push Not at h
  have := Fintype.card_le_of_surjective w h
  simp at this
  omega

/-- The alternating sum of the values of the faces of a simplex. -/
def faceSum {A : Type} [AddCommGroup A] (e : Supersimplex (Fin n) → A)
    (g : Fin (n + 1) → Supersimplex (Fin n)) : A :=
  ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • e (g j)

/-- The coboundary of a value on the whole simplex is the alternating sum of the values of the
faces. -/
theorem coboundary_eval_id {A : Type} [AddCommGroup A]
    {R : Family fun m (v : Fin m → Fin (n + 1)) => InBoundary v}
    (hR : ∀ (j : Fin (n + 1)) {m : ℕ} (w : Fin m → Fin n) (h : InBoundary (j.succAbove ∘ w)),
      R.val (j.succAbove ∘ w) h = pullback w (g j)) (e : Supersimplex (Fin n) → A) :
    coboundary (R.eval e) id = faceSum e g :=
  Finset.sum_congr rfl fun j _ => congrArg _ (by
    have h : InBoundary (j.succAbove ∘ id) := ⟨j, Fin.succAbove_ne j⟩
    have h' := R.eval_comp e h id
    rw [hR] at h'
    exact h')

/-- Pointed faces fill to a simplex if the sum of their values vanishes in the dimensions of the
three layers. -/
theorem exists_filling (hg : ∀ j, IsPointed (g j))
    (h₂ : ∀ h : 3 = n, faceSum (fun x => (pullback (Fin.cast h) x).majorana 0 1 2) g = 0)
    (h₃ : ∀ h : 4 = n, faceSum (fun x => (pullback (Fin.cast h) x).fermion 0 1 2 3) g = 0)
    (h₄ : ∀ h : 5 = n,
      faceSum (fun x => Additive.ofMul ((pullback (Fin.cast h) x).phase 0 1 2 3 4)) g = 0) :
    ∃ x : Supersimplex (Fin (n + 1)), ∀ j, pullback j.succAbove x = g j := by
  obtain ⟨R, hR⟩ := exists_boundaryFamily hg
  have hR' {m : ℕ} (hm : m + 1 < n + 1) (v : Fin m → Fin (n + 1)) (h : InBoundary v) :
      R.val v h = zero (Fin m) := by
    obtain ⟨j, w, rfl, hw⟩ := exists_isPointed hm v
    rw [hR, hg j w hw]
  obtain ⟨γ, hγ, hγ'⟩ := exists_extension_boundary (R.eval fun x => x.majorana 0 1 2) 0
    (fun v => coboundary_eq_zero fun _ => rfl) (fun v hv => R.coboundary_majorana hv) fun h => by
      obtain rfl : 3 = n := by omega
      exact (coboundary_eval_id hR _).trans (h₂ rfl)
  let γ' : R.MajoranaExtension := ⟨γ, hγ _, hγ'⟩
  have hγ0 (h : 3 < n) (a b c : Fin (n + 1)) : γ'.fn a b c = 0 := by
    obtain ⟨j, w, hw, hw'⟩ := exists_isPointed (by omega : 3 + 1 < n + 1) ![a, b, c]
    have hv : InBoundary ![a, b, c] := by
      rw [hw]
      exact ⟨j, fun i => Fin.succAbove_ne j _⟩
    refine (γ'.fn_apply hv 0 1 2).trans ?_
    rw [hR' (by omega) _ hv]
    rfl
  obtain ⟨β, hβ, hβ'⟩ := exists_extension_boundary (R.eval fun x => x.fermion 0 1 2 3) γ'.square
    γ'.square_closed (fun v hv => γ'.coboundary_fermion hv) fun h => by
      obtain rfl : 4 = n := by omega
      refine ((coboundary_eval_id hR _).trans (h₃ rfl)).trans ?_
      simp [Family.MajoranaExtension.square, fermionCoboundary, hγ0]
  let β' : R.FermionExtension γ' := ⟨β, hβ _, hβ'⟩
  have hβ0 (h : 4 < n) (a b c d : Fin (n + 1)) : β'.fn a b c d = 0 := by
    obtain ⟨j, w, hw, hw'⟩ := exists_isPointed (by omega : 4 + 1 < n + 1) ![a, b, c, d]
    have hv : InBoundary ![a, b, c, d] := by
      rw [hw]
      exact ⟨j, fun i => Fin.succAbove_ne j _⟩
    refine (β'.fn_apply hv 0 1 2 3).trans ?_
    rw [hR' (by omega) _ hv]
    rfl
  obtain ⟨α, hα, hα'⟩ := exists_extension_boundary
    (R.eval fun x => Additive.ofMul (x.phase 0 1 2 3 4)) β'.square β'.square_closed
    (fun v hv => β'.coboundary_phase hv) fun h => by
      obtain rfl : 5 = n := by omega
      refine ((coboundary_eval_id hR _).trans (h₄ rfl)).trans ?_
      simp [Family.FermionExtension.square, phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary,
        hγ0, hβ0]
  obtain ⟨x, -, -, -, hx⟩ := β'.exists_cocycle α hα hα'
  refine ⟨x, fun j => ?_⟩
  have h : InBoundary (j.succAbove ∘ id) := ⟨j, Fin.succAbove_ne j⟩
  exact (hx _ h).trans (hR j id h)

end StatementNotions.Supersimplex
