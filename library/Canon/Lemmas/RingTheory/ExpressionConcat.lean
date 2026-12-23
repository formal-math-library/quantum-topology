import Canon.Lemmas.RingTheory.ExpressionGrading
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Bott–Samelson bimodules of concatenated words

For two words `w` and `v` the bimodule `BS(w ++ v)` is the tensor product over `R` of `BS(w)` and
`BS(v)`, the last slot of `w` glued to slot `0` of `v`. This file gives the maps that this rests
on, and the pairing of two maps that it allows.

* `BottSamelsonBimodule.Expression.shiftHom`: the ring map of an occurrence of one word in
  another, slot `k` going to slot `a + k`.
* `BottSamelsonBimodule.Expression.inclLeft`, `inclRight`: the occurrences of `w` and `v` in
  `w ++ v`.
* `BottSamelsonBimodule.Expression.pairMap`: the map `F ⊗ G` of `BS(w ++ v)` of a right linear
  map `F` and a left linear map `G`.
-/

open TensorProduct

namespace BottSamelsonBimodule.Expression

variable {R : Type*} [CommRing R] {ι : Type*} (s : ι → R →+* R)

/-- The word `x` occurs in the word `y` from position `a` on. -/
def IsSegment {m n : ℕ} (x : Fin m → ι) (y : Fin n → ι) (a : ℕ) : Prop :=
  ∃ h : a + m ≤ n, ∀ j : Fin m, y ⟨a + j.val, by omega⟩ = x j

variable {m n l : ℕ} {x : Fin m → ι} {y : Fin n → ι} {z : Fin l → ι} {a b : ℕ}

theorem IsSegment.le (h : IsSegment x y a) : a + m ≤ n := h.1

theorem IsSegment.trans (h : IsSegment x y a) (h' : IsSegment y z b) :
    IsSegment x z (b + a) := by
  refine ⟨by have := h.le; have := h'.le; omega, fun j => ?_⟩
  have := h.le
  rw [← h.2 j, ← h'.2 ⟨a + j.val, by omega⟩]
  exact congrArg z (Fin.ext (by simp; omega))

theorem isSegment_left (w v : List ι) : IsSegment w.get (w ++ v).get 0 :=
  ⟨by simp, fun j => by simp [List.getElem_append_left j.isLt]⟩

theorem isSegment_right (w v : List ι) : IsSegment v.get (w ++ v).get w.length :=
  ⟨by simp, fun j => by simp⟩

theorem isSegment_of_eq {w v : List ι} (h : w = v) : IsSegment w.get v.get 0 := by
  subst h
  exact ⟨by simp, fun j => by simp⟩

/-- The ring map from `BS(x)` to `BS(y)` of an occurrence of `x` in `y`: slot `k` goes to slot
`a + k`. -/
noncomputable def shiftHom (h : IsSegment x y a) : Expression s x →+* Expression s y :=
  SlotTensor.quotientLift s x
    (fun k => slot s y ⟨a + k.val, by have := h.le; omega⟩) fun j r hr => by
      have := h.le
      exact (congrArg (fun k => slot s y k r) (Fin.ext rfl)).trans
        ((SlotTensor.slotHom_castSucc_eq_succ (s := s) (x := y) ⟨a + j.val, by omega⟩
          (by rw [h.2 j]; exact hr)).trans (congrArg (fun k => slot s y k r) (Fin.ext rfl)))

@[simp]
theorem shiftHom_slot (h : IsSegment x y a) (k : Fin (m + 1)) (r : R) :
    shiftHom s h (slot s x k r) = slot s y ⟨a + k.val, by have := h.le; omega⟩ r :=
  SlotTensor.quotientLift_slotHom s x _ _ k r

theorem shiftHom_shiftHom (h : IsSegment x y a) (h' : IsSegment y z b) (u : Expression s x) :
    shiftHom s h' (shiftHom s h u) = shiftHom s (h.trans h') u := by
  refine DFunLike.congr_fun (f := (shiftHom s h').comp (shiftHom s h))
    (ringHom_ext s x fun k r => ?_) u
  simp only [RingHom.comp_apply, shiftHom_slot]
  exact congrArg (fun k => slot s z k r) (Fin.ext (by simp; omega))

/-- Two occurrences at the same position give the same map. -/
theorem shiftHom_congr (h : IsSegment x y a) (h' : IsSegment x y b) (hab : a = b) :
    shiftHom s h = shiftHom s h' := by
  subst hab
  rfl

/-- A word occurring in itself at position `0` gives the identity. -/
theorem shiftHom_self (h : IsSegment x x 0) (u : Expression s x) : shiftHom s h u = u := by
  refine DFunLike.congr_fun (f := shiftHom s h) (g := RingHom.id _)
    (ringHom_ext s x fun k r => ?_) u
  rw [shiftHom_slot, RingHom.id_apply]
  exact congrArg (fun k => slot s x k r) (Fin.ext (by simp))

section Degree

variable {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- The map of an occurrence keeps the total degree. -/
theorem shiftHom_mem_piece (h : IsSegment x y a) {d e : ℤ} (he : e + n = d + m)
    {u : Expression s x} (hu : u ∈ piece s x 𝒜 d) : shiftHom s h u ∈ piece s y 𝒜 e := by
  rw [piece] at hu
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨r, ρ, hr, hρ, rfl⟩ := hu
    rw [map_prod]
    have key : ∀ t : Finset (Fin (m + 1)),
        ∏ k ∈ t, shiftHom s h (slot s x k (r k)) ∈ piece s y 𝒜 ((∑ k ∈ t, ρ k) - n) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using one_mem_piece s y 𝒜
      | cons k t hk ih =>
        rw [Finset.prod_cons, Finset.sum_cons, shiftHom_slot]
        exact mul_mem_piece s y 𝒜 (by ring) (slot_mem_piece s y 𝒜 _ (hr k)) ih
    have h2 := key Finset.univ
    rwa [hρ, show d + m - n = e by omega] at h2
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact AddSubgroup.add_mem _ hp hq
  | neg p _ hp => rw [map_neg]; exact AddSubgroup.neg_mem _ hp

end Degree

variable (w v : List ι)

/-- The first word of a concatenation. -/
noncomputable def inclLeft : Expression s w.get →+* Expression s (w ++ v).get :=
  shiftHom s (isSegment_left w v)

/-- The second word of a concatenation. -/
noncomputable def inclRight : Expression s v.get →+* Expression s (w ++ v).get :=
  shiftHom s (isSegment_right w v)

/-- The last slot of the first word is slot `0` of the second one. -/
theorem inclLeft_slot_last (r : R) :
    inclLeft s w v (slot s w.get (Fin.last _) r) = inclRight s w v (slot s v.get 0 r) := by
  rw [inclLeft, inclRight, shiftHom_slot, shiftHom_slot]
  exact congrArg (fun k => slot s (w ++ v).get k r) (Fin.ext (by simp))

/-- A property that is additive and holds for the products of an element of the first word and
one of the second holds everywhere on `BS(w ++ v)`. -/
theorem concat_induction {p : Expression s (w ++ v).get → Prop} (h0 : p 0)
    (hadd : ∀ u u', p u → p u' → p (u + u'))
    (hmul : ∀ c d, p (inclLeft s w v c * inclRight s w v d)) (u : Expression s (w ++ v).get) :
    p u := by
  have hgen : ∀ r : Fin ((w ++ v).length + 1) → R,
      ∃ c d, ∏ k, slot s (w ++ v).get k (r k) = inclLeft s w v c * inclRight s w v d := fun r =>
    Finset.prod_induction _ (fun u => ∃ c d, u = inclLeft s w v c * inclRight s w v d)
      (by rintro _ _ ⟨c, d, rfl⟩ ⟨c', d', rfl⟩
          exact ⟨c * c', d * d', by rw [map_mul, map_mul]; ring⟩)
      ⟨1, 1, by rw [map_one, map_one, mul_one]⟩
      (fun k _ => by
        by_cases hk : k.val ≤ w.length
        · refine ⟨slot s w.get ⟨k.val, by omega⟩ (r k), 1, ?_⟩
          rw [map_one, mul_one, inclLeft, shiftHom_slot]
          exact congrArg (fun i => slot s (w ++ v).get i (r k)) (Fin.ext (by simp))
        · have hk' := k.isLt
          simp only [List.length_append] at hk'
          refine ⟨1, slot s v.get ⟨k.val - w.length, by omega⟩ (r k), ?_⟩
          rw [map_one, one_mul, inclRight, shiftHom_slot]
          exact congrArg (fun i => slot s (w ++ v).get i (r k)) (Fin.ext (by simp; omega)))
  have hneg : ∀ c d, p (-(inclLeft s w v c * inclRight s w v d)) := fun c d => by
    rw [← neg_mul, ← map_neg]
    exact hmul _ _
  refine (AddSubgroup.closure_induction
    (p := fun u _ => p u ∧ p (-u)) ?_ ?_ ?_ ?_ (closure_prod_slot s (w ++ v).get u)).1
  · rintro _ ⟨r, rfl⟩
    obtain ⟨c, d, e⟩ := hgen r
    exact e ▸ ⟨hmul c d, hneg c d⟩
  · exact ⟨h0, by rwa [neg_zero]⟩
  · exact fun _ _ _ _ h h' => ⟨hadd _ _ h.1 h'.1, by rw [neg_add]; exact hadd _ _ h.2 h'.2⟩
  · exact fun _ _ h => ⟨h.2, by rw [neg_neg]; exact h.1⟩

/-- `BS(x)` with `R` acting through the last slot. -/
def OnLastSlot (x : Fin m → ι) : Type _ := Expression s x

noncomputable instance (x : Fin m → ι) : CommRing (OnLastSlot s x) :=
  inferInstanceAs (CommRing (Expression s x))

noncomputable instance (x : Fin m → ι) : Algebra R (OnLastSlot s x) :=
  (show R →+* OnLastSlot s x from slot s x (Fin.last m)).toAlgebra

/-- The map from `R` into the tensor product over `R` of `BS(w)` and `BS(v)` through the `k`-th
slot of `BS(w ++ v)`. -/
noncomputable def splitSlot (k : Fin ((w ++ v).length + 1)) :
    R →+* OnLastSlot s w.get ⊗[R] Expression s v.get :=
  if hk : k.val ≤ w.length then
    (Algebra.TensorProduct.includeLeftRingHom :
      OnLastSlot s w.get →+* OnLastSlot s w.get ⊗[R] Expression s v.get).comp
        (show R →+* OnLastSlot s w.get from slot s w.get ⟨k.val, by omega⟩)
  else
    (Algebra.TensorProduct.includeRight (R := R) (A := OnLastSlot s w.get)
      (B := Expression s v.get)).toRingHom.comp
        (slot s v.get ⟨k.val - w.length, by
          have := k.isLt; simp only [List.length_append] at this; omega⟩)

theorem splitSlot_castSucc_eq_succ (j : Fin (w ++ v).length) (r : R)
    (hr : s ((w ++ v).get j) r = r) :
    splitSlot s w v j.castSucc r = splitSlot s w v j.succ r := by
  unfold splitSlot
  have hj := j.isLt
  simp only [List.length_append] at hj
  by_cases h1 : j.val < w.length
  · rw [dif_pos (show j.castSucc.val ≤ w.length by simp; omega),
      dif_pos (show j.succ.val ≤ w.length by simp; omega)]
    have hr' : s (w.get ⟨j.val, h1⟩) r = r := by
      simpa [List.getElem_append_left h1] using hr
    exact congrArg (fun c : OnLastSlot s w.get => c ⊗ₜ[R] (1 : Expression s v.get))
      (SlotTensor.slotHom_castSucc_eq_succ (s := s) (x := w.get) ⟨j.val, h1⟩ hr')
  · have hr' : s (v.get ⟨j.val - w.length, by omega⟩) r = r := by
      simpa [List.getElem_append_right (Nat.le_of_not_lt h1)] using hr
    have e := SlotTensor.slotHom_castSucc_eq_succ (s := s) (x := v.get)
      ⟨j.val - w.length, by omega⟩ hr'
    rw [dif_neg (show ¬ j.succ.val ≤ w.length by simp; omega)]
    by_cases h2 : j.val = w.length
    · rw [dif_pos (show j.castSucc.val ≤ w.length by simp; omega)]
      have e0 : slot s v.get 0 r =
          slot s v.get ⟨j.succ.val - w.length, by simp; omega⟩ r :=
        ((congrArg (fun i => slot s v.get i r) (Fin.ext (by simp [h2]))).trans e).trans
          (congrArg (fun i => slot s v.get i r) (Fin.ext (by simp [h2])))
      have el : slot s w.get ⟨j.castSucc.val, by simp; omega⟩ r =
          slot s w.get (Fin.last _) r :=
        congrArg (fun i => slot s w.get i r) (Fin.ext (by simp [h2]))
      change (show OnLastSlot s w.get from slot s w.get ⟨j.castSucc.val, _⟩ r) ⊗ₜ[R]
          (1 : Expression s v.get) =
        (1 : OnLastSlot s w.get) ⊗ₜ[R] slot s v.get ⟨j.succ.val - w.length, _⟩ r
      rw [← e0, el]
      have hb := TensorProduct.smul_tmul (R := R) (R' := R) r (1 : OnLastSlot s w.get)
        (1 : Expression s v.get)
      rw [Algebra.smul_def, mul_one, Algebra.smul_def, mul_one] at hb
      exact hb
    · rw [dif_neg (show ¬ j.castSucc.val ≤ w.length by simp; omega)]
      refine congrArg (fun d : Expression s v.get => (1 : OnLastSlot s w.get) ⊗ₜ[R] d)
        (((congrArg (fun i => slot s v.get i r) (Fin.ext (by simp))).trans e).trans
          (congrArg (fun i => slot s v.get i r) (Fin.ext (by simp; omega))))

/-- The ring map from `BS(w ++ v)` to the tensor product over `R` of `BS(w)` and `BS(v)`. -/
noncomputable def split :
    Expression s (w ++ v).get →+* OnLastSlot s w.get ⊗[R] Expression s v.get :=
  SlotTensor.quotientLift s (w ++ v).get (splitSlot s w v) (splitSlot_castSucc_eq_succ s w v)

theorem split_inclLeft (c : Expression s w.get) :
    split s w v (inclLeft s w v c) =
      (show OnLastSlot s w.get from c) ⊗ₜ[R] (1 : Expression s v.get) := by
  refine DFunLike.congr_fun (f := (split s w v).comp (inclLeft s w v))
    (g := (Algebra.TensorProduct.includeLeftRingHom :
      OnLastSlot s w.get →+* OnLastSlot s w.get ⊗[R] Expression s v.get).comp
        (show Expression s w.get →+* OnLastSlot s w.get from RingHom.id _))
    (ringHom_ext s w.get fun k r => ?_) c
  rw [RingHom.comp_apply, inclLeft, shiftHom_slot]
  refine (SlotTensor.quotientLift_slotHom s (w ++ v).get _ _ _ r).trans ?_
  unfold splitSlot
  rw [dif_pos (show 0 + k.val ≤ w.length by omega)]
  exact congrArg (fun c : OnLastSlot s w.get => c ⊗ₜ[R] (1 : Expression s v.get))
    (congrArg (fun i => slot s w.get i r) (Fin.ext (by simp)))

theorem split_inclRight (d : Expression s v.get) :
    split s w v (inclRight s w v d) = (1 : OnLastSlot s w.get) ⊗ₜ[R] d := by
  refine DFunLike.congr_fun (f := (split s w v).comp (inclRight s w v))
    (g := (Algebra.TensorProduct.includeRight (R := R) (A := OnLastSlot s w.get)
      (B := Expression s v.get)).toRingHom)
    (ringHom_ext s v.get fun k r => ?_) d
  rw [RingHom.comp_apply, inclRight, shiftHom_slot]
  refine (SlotTensor.quotientLift_slotHom s (w ++ v).get _ _ _ r).trans ?_
  unfold splitSlot
  by_cases hk : k.val = 0
  · rw [dif_pos (show w.length + k.val ≤ w.length by omega)]
    have hb := TensorProduct.smul_tmul (R := R) (R' := R) r (1 : OnLastSlot s w.get)
      (1 : Expression s v.get)
    rw [Algebra.smul_def, mul_one, Algebra.smul_def, mul_one] at hb
    obtain rfl : k = 0 := Fin.ext hk
    exact Eq.trans (congrArg (fun c : OnLastSlot s w.get => c ⊗ₜ[R] (1 : Expression s v.get))
      (congrArg (fun i => slot s w.get i r) (Fin.ext (by simp)))) hb
  · rw [dif_neg (show ¬ w.length + k.val ≤ w.length by omega)]
    exact congrArg (fun d : Expression s v.get => (1 : OnLastSlot s w.get) ⊗ₜ[R] d)
      (congrArg (fun i => slot s v.get i r) (Fin.ext (by simp)))

theorem split_mul (c : Expression s w.get) (d : Expression s v.get) :
    split s w v (inclLeft s w v c * inclRight s w v d) =
      (show OnLastSlot s w.get from c) ⊗ₜ[R] d := by
  rw [map_mul, split_inclLeft, split_inclRight, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

variable {w v} {w' v' : List ι}

/-- The map from the tensor product over `R` back to `BS(w ++ v)`. -/
noncomputable def unsplit :
    OnLastSlot s w.get ⊗[R] Expression s v.get →+ Expression s (w ++ v).get :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun c : OnLastSlot s w.get =>
        (AddMonoidHom.mulLeft (inclLeft s w v (show Expression s w.get from c))).comp
          (inclRight s w v).toAddMonoidHom)
      fun c c' => AddMonoidHom.ext fun d => by
        show inclLeft s w v ((show Expression s w.get from c) + (show Expression s w.get from c')) *
            inclRight s w v d = _
        rw [map_add, add_mul]
        rfl)
    fun r c d => by
      show inclLeft s w v (slot s w.get (Fin.last _) r * (show Expression s w.get from c)) *
          inclRight s w v d =
        inclLeft s w v (show Expression s w.get from c) * inclRight s w v (slot s v.get 0 r * d)
      rw [map_mul, map_mul, inclLeft_slot_last]
      ring

/-- The map `F ⊗ G` from `BS(w ++ v)` to `BS(w' ++ v')`, for a map `F` that is linear for the
action through the last slot and a map `G` that is linear for the one through slot `0`. -/
noncomputable def pairMap (F : Expression s w.get →+ Expression s w'.get)
    (hF : ∀ (r : R) c, F (slot s w.get (Fin.last _) r * c) = slot s w'.get (Fin.last _) r * F c)
    (G : Expression s v.get →+ Expression s v'.get) (hG : ∀ (r : R) d, G (r • d) = r • G d) :
    Expression s (w ++ v).get →+ Expression s (w' ++ v').get :=
  ((unsplit s).comp (TensorProduct.map
    ({ (show OnLastSlot s w.get →+ OnLastSlot s w'.get from F) with map_smul' := hF } :
      OnLastSlot s w.get →ₗ[R] OnLastSlot s w'.get)
    ({ G with map_smul' := hG } : Expression s v.get →ₗ[R] Expression s v'.get)).toAddMonoidHom).comp
      (split s w v).toAddMonoidHom

theorem pairMap_mul (F : Expression s w.get →+ Expression s w'.get)
    (hF : ∀ (r : R) c, F (slot s w.get (Fin.last _) r * c) = slot s w'.get (Fin.last _) r * F c)
    (G : Expression s v.get →+ Expression s v'.get) (hG : ∀ (r : R) d, G (r • d) = r • G d)
    (c : Expression s w.get) (d : Expression s v.get) :
    pairMap s F hF G hG (inclLeft s w v c * inclRight s w v d) =
      inclLeft s w' v' (F c) * inclRight s w' v' (G d) := by
  refine (congrArg (fun t => unsplit s (TensorProduct.map
    ({ (show OnLastSlot s w.get →+ OnLastSlot s w'.get from F) with map_smul' := hF } :
      OnLastSlot s w.get →ₗ[R] OnLastSlot s w'.get)
    ({ G with map_smul' := hG } : Expression s v.get →ₗ[R] Expression s v'.get) t))
    (split_mul s w v c d)).trans ?_
  rfl

end BottSamelsonBimodule.Expression
