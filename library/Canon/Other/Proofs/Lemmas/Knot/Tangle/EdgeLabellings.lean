import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Labellings of the pieces of a sliced diagram

Cut a coupon-free sliced diagram at its crossings and give each piece of strand one of two
labels. For prescribed labels at the slots of the crossings the number of such labellings is a
product of one matrix for each slice. The code of the diagram gives the same number: a power of
two for its free circles when the labels agree along its edges, and none otherwise. So the code
is determined by these products, which makes it easy to compare codes of related diagrams.
-/

open Matrix

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

/-- Labels of the ends on a line. -/
abbrev LineLabels (t : List (TangleEnd κ)) : Type := Fin t.length → Bool

/-- The labels of a line with given labels beside its middle part and on it. -/
def joinLabels (l m r : List (TangleEnd κ)) (a : Fin l.length ⊕ Fin r.length → Bool)
    (b : Fin m.length → Bool) : LineLabels (l ++ (m ++ r)) :=
  Sum.elim a b ∘ splitEquiv l m r

/-- The labels of a line are those of its middle part and those of the parts beside it. -/
def labelsEquiv (l m r : List (TangleEnd κ)) :
    (Fin l.length ⊕ Fin r.length → Bool) × (Fin m.length → Bool) ≃
      LineLabels (l ++ (m ++ r)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    ((splitEquiv l m r).symm.arrowCongr (Equiv.refl Bool))

lemma labelsEquiv_apply (l m r : List (TangleEnd κ)) (a : Fin l.length ⊕ Fin r.length → Bool)
    (b : Fin m.length → Bool) : labelsEquiv l m r (a, b) = joinLabels l m r a b := rfl

/-- The labellings of a slice with a crossing, `f` giving the labels at its slots and `k` the
position of slot `0`: one when the two lines agree beside it and with it, and none otherwise. -/
def crossingMatrix (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (k : Fin 4) (f : Fin 4 → Bool) :
    Matrix (LineLabels (l ++ ([a, b] ++ r))) (LineLabels (l ++ ([b, a] ++ r))) ℕ :=
  fun g h =>
    let g' := (labelsEquiv l [a, b] r).symm g
    let h' := (labelsEquiv l [b, a] r).symm h
    if g'.1 = h'.1 ∧ (g'.2 = fun j => f (![3, 0] j - k)) ∧
        (h'.2 = fun j => f (![2, 1] j - k)) then 1 else 0

/-- The labellings of a slice with a minimum. -/
def cupMatrix (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    Matrix (LineLabels (l ++ ([] ++ r))) (LineLabels (l ++ ([a, a.flip] ++ r))) ℕ :=
  fun g h =>
    let g' := (labelsEquiv l [] r).symm g
    let h' := (labelsEquiv l [a, a.flip] r).symm h
    if g'.1 = h'.1 ∧ h'.2 (0 : Fin 2) = h'.2 (1 : Fin 2) then 1 else 0

/-- The labellings of a slice with a maximum. -/
def capMatrix (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    Matrix (LineLabels (l ++ ([a, a.flip] ++ r))) (LineLabels (l ++ ([] ++ r))) ℕ :=
  fun g h =>
    let g' := (labelsEquiv l [a, a.flip] r).symm g
    let h' := (labelsEquiv l [] r).symm h
    if g'.1 = h'.1 ∧ g'.2 (0 : Fin 2) = g'.2 (1 : Fin 2) then 1 else 0

/-- The number of labellings of a slice with the given labels at the slots of its crossing and on
its two lines. -/
def Slice.labelMatrix : ∀ x : Slice κ (NoCoupon κ), (Fin 4 → Bool) →
    Matrix (LineLabels x.src) (LineLabels x.tgt) ℕ
  | ⟨l, .crossing a b o, r⟩, f => crossingMatrix l r a b (firstSlot a b o) f
  | ⟨l, .cup a, r⟩, _ => cupMatrix l r a
  | ⟨l, .cap a, r⟩, _ => capMatrix l r a
  | ⟨_, .coupon box, _⟩, _ => nomatch box

/-- The signs of the crossings in a slice. -/
def Slice.crossingSigns : Slice κ (NoCoupon κ) → List Bool
  | ⟨_, .crossing a b o, _⟩ => [crossingIsPositive a b o]
  | _ => []

/-- The signs of the crossings of a word of slices, from the bottom. -/
def crossingSigns (w : List (Slice κ (NoCoupon κ))) : List Bool := w.flatMap Slice.crossingSigns

/-- The labellings of a word of slices, the labels at the crossings given by `F` from the number
`i` on, counted according to the labels of the two outer lines. -/
def wordMatrix : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))), IsPath t w u →
    ℕ → (ℕ → Fin 4 → Bool) → Matrix (LineLabels t) (LineLabels u) ℕ
  | _, _, [], h, _, _ => h ▸ 1
  | _, _, x :: w, h, i, F =>
    h.1 ▸ (x.labelMatrix (F i) * wordMatrix w h.2 (i + x.crossingSigns.length) F)

lemma wordMatrix_append : ∀ {t u v : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (w' : List (Slice κ (NoCoupon κ))) (h : IsPath t w u) (h' : IsPath u w' v)
    (h'' : IsPath t (w ++ w') v) (i : ℕ) (F : ℕ → Fin 4 → Bool),
    wordMatrix (w ++ w') h'' i F =
      wordMatrix w h i F * wordMatrix w' h' (i + (crossingSigns w).length) F
  | t, _, v, [], w', h, h', h'', i, F => by
    cases h
    simp [wordMatrix, crossingSigns]
  | t, u, v, x :: w, w', h, h', h'', i, F => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    show x.labelMatrix (F i) * wordMatrix (w ++ w') _ _ F =
      x.labelMatrix (F i) * wordMatrix w h₂ _ F * _
    rw [wordMatrix_append w w' h₂ h', Matrix.mul_assoc]
    simp [crossingSigns, add_assoc]

namespace Pairing

variable {X Y : Type} {out : X → Bool} {out' : Y → Bool}

/-- Labels are kept by a pairing. -/
def Keeps (p : Pairing out) (φ : X → Bool) : Prop := ∀ x, φ (p.1 x) = φ x

lemma keeps_relabel (p : Pairing out) (e : Y ≃ X) (h : ∀ y, out' y = out (e y)) (φ : Y → Bool) :
    (p.relabel e h).Keeps φ ↔ p.Keeps (φ ∘ e.symm) := by
  refine ⟨fun H x => ?_, fun H y => ?_⟩
  · simpa [relabel] using H (e.symm x)
  · simpa [relabel] using H (e y)

lemma keeps_sum (p : Pairing out) (q : Pairing out') (φ : X → Bool) (ψ : Y → Bool) :
    (p.sum q).Keeps (Sum.elim φ ψ) ↔ p.Keeps φ ∧ q.Keeps ψ := by
  simp [Keeps, sum, Sum.forall]

lemma keeps_fresh {I : Type} (b : I → Bool) (φ ψ : I → Bool) :
    (fresh b).Keeps (Sum.elim φ ψ) ↔ φ = ψ := by
  simp [Keeps, fresh, Sum.forall, funext_iff]
  exact fun h i => (h i).symm

lemma keeps_congr (p : Pairing out) {φ ψ : X → Bool} (h : ∀ x, φ x = ψ x) :
    p.Keeps φ ↔ p.Keeps ψ := by
  rw [funext h]

/-- Two places joined by an arc: the ways of labelling them as the arc asks are counted by the
contracted pairing, twice over when the arc closes up. -/
lemma sum_keeps_contract {o : X ⊕ Fin 2 → Bool} (p : Pairing o)
    (h : o (Sum.inr 1) = !o (Sum.inr 0)) (φ : X → Bool) [Decidable ((p.contract h).Keeps φ)]
    [∀ c : Bool, Decidable (p.Keeps (Sum.elim φ fun _ => c))] :
    (∑ c : Bool, if p.Keeps (Sum.elim φ fun _ => c) then 1 else 0) =
      if (p.contract h).Keeps φ then 2 ^ (if p.joins then 1 else 0) else 0 := by
  have hval : ∀ x, (p.contract h).1 x = p.contractFun x := fun x => rfl
  rcases h0 : p.1 (Sum.inr 0) with y | i
  · rcases h1 : p.1 (Sum.inr 1) with z | i
    · have hj : p.joins = false := by simp [joins, h0]
      have hy : p.1 (Sum.inl y) = Sum.inr 0 := by rw [← h0, p.2.1]
      have hz : p.1 (Sum.inl z) = Sum.inr 1 := by rw [← h1, p.2.1]
      have cy : p.contractFun y = z := by simp [contractFun, hy, h1]
      have cz : p.contractFun z = y := by simp [contractFun, hz, h0]
      have key : ∀ c, p.Keeps (Sum.elim φ fun _ => c) ↔
          (p.contract h).Keeps φ ∧ φ y = c := by
        intro c
        constructor
        · intro H
          have ey : c = φ y := by simpa [hy] using H (Sum.inl y)
          have ez : c = φ z := by simpa [hz] using H (Sum.inl z)
          refine ⟨fun x => ?_, ey.symm⟩
          rw [hval]
          rcases p.inl_contractFun x with ⟨w, e1, e2⟩ | ⟨i, w, e1, e2, e3⟩
          · simpa [e1, e2] using H (Sum.inl x)
          · have a1 := H (Sum.inl x)
            have a2 := H (Sum.inr i.rev)
            rw [e1] at a1
            rw [e2] at a2
            rw [e3]
            simp only [Sum.elim_inl, Sum.elim_inr] at a1 a2
            exact a2.trans a1
        · rintro ⟨H, rfl⟩
          have e : φ z = φ y := by simpa [hval, cy] using H y
          rintro (x | i)
          · rcases hx : p.1 (Sum.inl x) with w | i
            · simpa [hval, contractFun, hx] using H x
            · have : p.1 (Sum.inr i) = Sum.inl x := by rw [← hx, p.2.1]
              fin_cases i
              · obtain rfl : y = x := Sum.inl_injective (h0.symm.trans this)
                rfl
              · obtain rfl : z = x := Sum.inl_injective (h1.symm.trans this)
                exact e.symm
          · fin_cases i
            · simp [h0]
            · simp [h1, e]
      simp only [key, hj]
      by_cases H : (p.contract h).Keeps φ
      · simp only [H, true_and, if_pos]
        cases φ y <;> simp
      · simp [H]
    · exfalso
      have := p.2.1 (Sum.inr 1)
      rw [h1] at this
      fin_cases i
      · exact absurd (h0.symm.trans this) Sum.inl_ne_inr
      · have := p.2.2 (Sum.inr 1)
        simp [h1] at this
  · obtain rfl : i = 1 := by
      fin_cases i
      · have := p.2.2 (Sum.inr 0)
        simp [h0] at this
      · rfl
    have h1 : p.1 (Sum.inr 1) = Sum.inr 0 := by rw [← h0, p.2.1]
    have hj : p.joins = true := by simp [joins, h0]
    have hx : ∀ x, p.1 (Sum.inl x) = Sum.inl (p.contractFun x) := by
      intro x
      rcases p.inl_contractFun x with ⟨w, e1, e2⟩ | ⟨i, w, e1, e2, -⟩
      · rw [e2, e1]
      · fin_cases i
        · exact absurd (h1.symm.trans e2) Sum.inr_ne_inl
        · exact absurd (h0.symm.trans e2) Sum.inr_ne_inl
    have key : ∀ c, p.Keeps (Sum.elim φ fun _ => c) ↔ (p.contract h).Keeps φ := fun c =>
      ⟨fun H x => by simpa [hval, hx] using H (Sum.inl x), fun H => by
        rintro (x | i)
        · simpa [hval, hx] using H x
        · fin_cases i <;> simp [h0, h1]⟩
    simp only [key, hj]
    by_cases H : (p.contract h).Keeps φ <;> simp [H]

end Pairing

namespace PartialCode

variable {t : List (TangleEnd κ)}

/-- The labels at the places of a partial code. -/
def placeLabels {c : ℕ} (F : ℕ → Fin 4 → Bool) (g : LineLabels t) :
    (Fin c × Fin 4) ⊕ (Fin ([] : List (TangleEnd κ)).length ⊕ Fin t.length) → Bool :=
  Sum.elim (fun x => F x.1 x.2) (Sum.elim (fun i => i.elim0) g)

open scoped Classical in
/-- The number of labellings that a partial code allows. -/
noncomputable def weight (p : PartialCode ([] : List (TangleEnd κ)) t) (F : ℕ → Fin 4 → Bool) :
    LineLabels t → ℕ :=
  fun g => if p.2.2.2.Keeps (placeLabels F g) then 2 ^ p.2.2.1 else 0

lemma placeLabels_joinLabels {c : ℕ} (l m r : List (TangleEnd κ)) (F : ℕ → Fin 4 → Bool)
    (a : Fin l.length ⊕ Fin r.length → Bool) (b : Fin m.length → Bool) :
    placeLabels (c := c) F (joinLabels l m r a b) =
      Sum.elim (Sum.elim (fun x => F x.1 x.2) (Sum.elim (fun i => i.elim0) a)) b ∘
        sideEquiv l m r := by
  funext x
  rcases x with x | x | x
  · rfl
  · exact x.elim0
  · obtain ⟨y, rfl⟩ := (splitEquiv l m r).symm.surjective x
    rcases y with y | y <;> simp [placeLabels, joinLabels, sideEquiv]

lemma keeps_relabel_sideEquiv {c : ℕ} {sign : Fin c → Bool} (l m r : List (TangleEnd κ))
    (σ : Pairing (Sum.elim (slotLeaves sign)
      (Sum.elim (fun i => !downwards ([] : List (TangleEnd κ)) i) (downwards (l ++ (m ++ r))))))
    (F : ℕ → Fin 4 → Bool) (a : Fin l.length ⊕ Fin r.length → Bool) (b : Fin m.length → Bool) :
    σ.Keeps (placeLabels F (joinLabels l m r a b)) ↔
      (σ.relabel (sideEquiv l m r).symm fun _ => rfl).Keeps
        (Sum.elim (Sum.elim (fun x => F x.1 x.2) (Sum.elim (fun i => i.elim0) a)) b) := by
  rw [Pairing.keeps_relabel, placeLabels_joinLabels, Equiv.symm_symm]

lemma weight_addCrossing (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (o : Bool)
    (p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))) (F : ℕ → Fin 4 → Bool) :
    (p.addCrossing l r a b o).weight F =
      p.weight F ᵥ* crossingMatrix l r a b (firstSlot a b o) (F p.1) := by
  classical
  obtain ⟨c, sign, n, σ⟩ := p
  funext h
  obtain ⟨⟨s, u⟩, rfl⟩ := (labelsEquiv l [b, a] r).surjective h
  set k := firstSlot a b o
  set m₀ : Fin [a, b].length → Bool := fun j => F c (![3, 0] j - k) with hm₀
  rw [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single (labelsEquiv l [a, b] r (s, m₀))]
  · simp only [weight, crossingMatrix, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero,
      true_and, addCrossing, hm₀]
    simp only [labelsEquiv_apply, keeps_relabel_sideEquiv, Pairing.keeps_relabel]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    rw [Pairing.keeps_congr _ (ψ := Sum.elim (Sum.elim
        (Sum.elim (fun x : Fin c × Fin 4 => F x.1 x.2) (Sum.elim (fun i => i.elim0) s)) m₀)
        (Sum.elim (fun j => F c (![2, 1] j - k)) u)),
      Pairing.keeps_sum, Pairing.keeps_fresh, Pairing.keeps_relabel]
    · exact ⟨fun ⟨h1, h2⟩ => ⟨⟨rfl, h2.symm⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2.symm⟩⟩
    · intro x
      simp only [Function.comp_apply, placeLabels_joinLabels, Equiv.symm_trans_apply,
        Equiv.apply_symm_apply]
      rcases x with ((⟨i, q⟩ | x | x) | j) | j | j
      · simp [crossingEquiv]
      · exact x.elim0
      · simp [crossingEquiv]
      · simp [crossingEquiv, hm₀, k]
      · simp [crossingEquiv, k]
      · simp [crossingEquiv]
  · intro g _ hg
    obtain ⟨⟨s', m⟩, rfl⟩ := (labelsEquiv l [a, b] r).surjective g
    refine mul_eq_zero_of_right _ (if_neg fun H => hg ?_)
    simp only [Equiv.symm_apply_apply] at H
    obtain ⟨rfl, rfl, -⟩ := H
    rfl
  · exact fun hg => absurd (Finset.mem_univ _) hg

lemma weight_addCup (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([] ++ r))) (F : ℕ → Fin 4 → Bool) :
    (p.addCup l r a).weight F = p.weight F ᵥ* cupMatrix l r a := by
  classical
  obtain ⟨c, sign, n, σ⟩ := p
  funext h
  obtain ⟨⟨s, u⟩, rfl⟩ := (labelsEquiv l [a, a.flip] r).surjective h
  rw [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single (labelsEquiv l [] r (s, fun i => i.elim0))]
  · simp only [weight, cupMatrix, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero,
      true_and, addCup]
    simp only [labelsEquiv_apply, keeps_relabel_sideEquiv, Pairing.keeps_relabel]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    rw [Pairing.keeps_congr _ (ψ := Sum.elim
        (Sum.elim (fun x : Fin c × Fin 4 => F x.1 x.2) (Sum.elim (fun i => i.elim0) s))
        (Sum.elim (fun _ : Fin 1 => u (0 : Fin 2)) fun _ : Fin 1 => u (1 : Fin 2))),
      Pairing.keeps_sum, Pairing.keeps_fresh]
    · simp only [funext_iff, Fin.forall_fin_one, Pairing.keeps_relabel]
      refine and_comm.trans (and_congr_right fun _ => Pairing.keeps_congr _ fun x => ?_)
      obtain ⟨y | y, rfl⟩ := (sideEquiv l [] r).symm.surjective x
      · simp
      · exact y.elim0
    · intro x
      simp only [Function.comp_apply, placeLabels_joinLabels, Equiv.symm_trans_apply,
        Equiv.apply_symm_apply]
      rcases x with x | j | j
      · simp
      · fin_cases j
        rfl
      · fin_cases j
        rfl
  · intro g _ hg
    obtain ⟨⟨s', m⟩, rfl⟩ := (labelsEquiv l [] r).surjective g
    refine mul_eq_zero_of_right _ (if_neg fun H => hg ?_)
    simp only [Equiv.symm_apply_apply] at H
    rw [H.1, show m = fun i => i.elim0 from funext fun i => i.elim0]
  · exact fun hg => absurd (Finset.mem_univ _) hg

lemma weight_addCap (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r)))
    (F : ℕ → Fin 4 → Bool) :
    (p.addCap l r a).weight F = p.weight F ᵥ* capMatrix l r a := by
  classical
  obtain ⟨c, sign, n, σ⟩ := p
  funext h
  obtain ⟨⟨s, u⟩, rfl⟩ := (labelsEquiv l [] r).surjective h
  rw [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp (labelsEquiv l [a, a.flip] r), Fintype.sum_prod_type,
    Finset.sum_eq_single s]
  · simp only [weight, capMatrix, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero,
      true_and, addCap]
    simp only [labelsEquiv_apply, keeps_relabel_sideEquiv l [a, a.flip] r]
    rw [← Finset.sum_filter, show (Finset.univ.filter fun b : Fin [a, a.flip].length → Bool =>
        b (0 : Fin 2) = b (1 : Fin 2)) = Finset.univ.image fun c : Bool => fun _ => c from ?_,
      Finset.sum_image (f := fun b : Fin [a, a.flip].length → Bool => _)
        (g := fun c : Bool => fun _ => c) (fun c _ c' _ e => congrFun e (0 : Fin 2))]
    · rw [show ∀ q : Bool → Prop, ∀ [∀ c, Decidable (q c)],
          (∑ c, if q c then 2 ^ n else 0) = 2 ^ n * ∑ c, if q c then 1 else 0 from
          fun q _ => by simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]]
      erw [Pairing.sum_keeps_contract _ _ _]
      rw [mul_ite, mul_zero, ← pow_add]
      refine if_congr ((Pairing.keeps_relabel ..).trans (Pairing.keeps_congr _ fun x => ?_)) rfl rfl
      · simp [placeLabels_joinLabels]
      · simp only [elim_sideEquiv_symm]
        simp [downwards, TangleEnd.flip]
    · ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun e => ⟨b (0 : Fin 2), funext fun (i : Fin 2) => by fin_cases i <;> simp [e]⟩,
        fun ⟨c, e⟩ => e ▸ rfl⟩
  · intro s' _ hs
    refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ (if_neg fun H => hs ?_)
    simpa using H.1
  · exact fun hg => absurd (Finset.mem_univ _) hg

/-- The labellings of a code with slices added on top. -/
theorem weight_addWord : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (h : IsPath t w u) (p : PartialCode ([] : List (TangleEnd κ)) t) (F : ℕ → Fin 4 → Bool),
    (addWord w h p).weight F = p.weight F ᵥ* wordMatrix w h p.1 F
  | _, _, [], h, p, F => by
    cases h
    simp [addWord, wordMatrix]
  | _, _, ⟨l, g, r⟩ :: w, h, p, F => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    show (addWord w h₂ (addSlice _ p)).weight F = p.weight F ᵥ* (_ * _)
    rw [weight_addWord w h₂, ← Matrix.vecMul_vecMul]
    cases g with
    | crossing a b o => exact congrArg (· ᵥ* _) (weight_addCrossing l r a b o p F)
    | cup a => exact congrArg (· ᵥ* _) (weight_addCup l r a p F)
    | cap a => exact congrArg (· ᵥ* _) (weight_addCap l r a p F)
    | coupon box => exact box.elim

/-- The signs of a code with slices added on top. -/
theorem ofFn_sign_addWord : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (h : IsPath t w u) (p : PartialCode ([] : List (TangleEnd κ)) t),
    List.ofFn (addWord w h p).2.1 = List.ofFn p.2.1 ++ crossingSigns w
  | _, _, [], h, p => by
    cases h
    simp [addWord, crossingSigns]
  | _, _, ⟨l, g, r⟩ :: w, h, p => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    show List.ofFn (addWord w h₂ (addSlice _ p)).2.1 = _
    rw [ofFn_sign_addWord w h₂]
    obtain ⟨c, sign, n, σ⟩ := p
    cases g with
    | coupon box => exact box.elim
    | crossing a b o =>
      show List.ofFn (Fin.snoc sign (crossingIsPositive a b o)) ++ crossingSigns w = _
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [crossingSigns, Slice.crossingSigns]
    | _ => simp [addSlice, addCup, addCap, crossingSigns, Slice.crossingSigns]

lemma weight_initial (F : ℕ → Fin 4 → Bool) :
    (initial ([] : List (TangleEnd κ))).weight F = fun _ => 1 := by
  classical
  funext g
  refine (if_pos ?_).trans (pow_zero 2)
  rintro (⟨i, -⟩ | i | i) <;> exact i.elim0

/-- A code with no end points is determined by its weights: two such codes whose weights agree
under a renaming of the crossings and slots have the same edges and as many free circles. -/
theorem eq_of_weight_eq (p q : PartialCode ([] : List (TangleEnd κ)) [])
    (e : Fin p.1 ≃ Fin q.1) (r : Fin 4 ≃ Fin 4)
    (h : ∀ F F' : ℕ → Fin 4 → Bool, (∀ (i : Fin p.1) s, F' i s = F (e i) (r s)) →
      p.weight F' = q.weight F) :
    p.2.2.1 = q.2.2.1 ∧ ∀ x y, p.2.2.2.1 (Sum.inl x) = Sum.inl y →
      q.2.2.2.1 (Sum.inl (Prod.map e r x)) = Sum.inl (Prod.map e r y) := by
  classical
  obtain ⟨c, sign, n, σ⟩ := p
  obtain ⟨c', sign', n', τ⟩ := q
  let g : LineLabels ([] : List (TangleEnd κ)) := fun i => i.elim0
  refine ⟨?_, fun x y hxy => ?_⟩
  · have hk : ∀ {X : Type} {out : X → Bool} (π : Pairing out) {φ : X → Bool},
        (∀ z, φ z = true) → π.Keeps φ := fun π φ hφ z => by rw [hφ, hφ]
    have H := congrFun (h (fun _ _ => true) (fun _ _ => true) fun _ _ => rfl) g
    have hall : ∀ c (z : (Fin c × Fin 4) ⊕ (Fin ([] : List (TangleEnd κ)).length ⊕
        Fin ([] : List (TangleEnd κ)).length)),
        placeLabels (fun _ _ => true) g z = true := fun c z => by
      rcases z with z | z | z
      · rfl
      · exact z.elim0
      · exact z.elim0
    exact Nat.pow_right_injective le_rfl
      ((if_pos (hk σ (hall c))).symm.trans (H.trans (if_pos (hk τ (hall c')))))
  · set X := Prod.map e r x with hX
    set Y := Prod.map e r y with hY
    let F : ℕ → Fin 4 → Bool := fun i s =>
      decide ((i = X.1 ∧ s = X.2) ∨ (i = Y.1 ∧ s = Y.2))
    let F' : ℕ → Fin 4 → Bool := fun i s =>
      if hi : i < c then F (e ⟨i, hi⟩) (r s) else false
    have hF : ∀ z : Fin c × Fin 4, F' z.1 z.2 = decide (z = x ∨ z = y) := fun z => by
      simp only [F', F, z.1.2, dite_true, Fin.eta, hX, hY, Prod.map_fst, Prod.map_snd, Fin.val_inj,
        EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff]
    have hp : σ.Keeps (placeLabels F' g) := by
      have hyx : σ.1 (Sum.inl y) = Sum.inl x := by rw [← hxy, σ.2.1]
      rintro (z | z | z)
      · rcases hz : σ.1 (Sum.inl z) with w | w | w
        · show F' w.1 w.2 = F' z.1 z.2
          have hw : σ.1 (Sum.inl w) = Sum.inl z := by rw [← hz, σ.2.1]
          rw [hF, hF, decide_eq_decide]
          constructor <;> rintro (rfl | rfl)
          · exact .inr (Sum.inl_injective (hw.symm.trans hxy))
          · exact .inl (Sum.inl_injective (hw.symm.trans hyx))
          · exact .inr (Sum.inl_injective (hz.symm.trans hxy))
          · exact .inl (Sum.inl_injective (hz.symm.trans hyx))
        · exact w.elim0
        · exact w.elim0
      · exact z.elim0
      · exact z.elim0
    have H := congrFun (h F F' fun i s => by simp [F']) g
    have hq : τ.Keeps (placeLabels F g) := by
      by_contra hn
      simp only [weight] at H
      rw [if_pos hp, if_neg hn] at H
      exact (pow_ne_zero n two_ne_zero) H
    rcases hτ : τ.1 (Sum.inl X) with w | w | w
    · have := hq (Sum.inl X)
      rw [hτ] at this
      change F w.1 w.2 = F X.1 X.2 at this
      simp only [F, Fin.val_inj, ← Prod.ext_iff, true_or, decide_true, decide_eq_true_eq,
        and_self] at this
      rcases this with h' | h'
      · have := τ.2.2 (Sum.inl X)
        rw [hτ, h'] at this
        simp at this
      · rw [h']
    · exact w.elim0
    · exact w.elim0

end PartialCode

end Canon.SlicedTangle
