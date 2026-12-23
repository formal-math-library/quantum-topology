import Canon.Lyubashenko.Proofs.Contraction.InterchangeMate

/-!
# Remote crossings and maxima commute

Two remote events that are crossings or maxima give similar words in either order.

## Main results

* `Lyubashenko.Contraction.sim_cross_cross`, `Lyubashenko.Contraction.sim_cap_cross`,
  `Lyubashenko.Contraction.sim_cap_cap`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

section Lists

variable {β : Type u}

theorem exists_split_two {L : List β} {i : ℕ} (h : i + 1 < L.length) :
    ∃ l x y r, L = l ++ x :: y :: r ∧ l.length = i := by
  obtain ⟨l, r, e, e'⟩ := exists_split (L := L) (p := i) (a := L[i]'(by omega)) (by simp)
  match r, e with
  | [], e => rw [e] at h; simp at h; omega
  | y :: r, e => exact ⟨l, _, y, r, e, e'⟩

/-- Two separate pairs of neighbouring entries. -/
theorem exists_split_four {L : List β} {i p : ℕ} (hi : i + 1 < p) (hp : p + 1 < L.length) :
    ∃ l x y m u v r, L = l ++ x :: y :: (m ++ u :: v :: r) ∧ l.length = i ∧
      i + 2 + m.length = p := by
  obtain ⟨l₁, u, v, r, rfl, rfl⟩ := exists_split_two hp
  obtain ⟨l, x, y, m, rfl, rfl⟩ := exists_split_two hi
  exact ⟨l, x, y, m, u, v, r, by simp, rfl, by simp; omega⟩

theorem getElem?_far {l m r : List β} {x y a b : β} {p : ℕ} (h : l.length + 2 + m.length = p) :
    (l ++ x :: y :: (m ++ a :: b :: r))[p]? = some a ∧
      (l ++ x :: y :: (m ++ a :: b :: r))[p + 1]? = some b := by
  rw [show l ++ x :: y :: (m ++ a :: b :: r) = (l ++ x :: y :: m) ++ a :: b :: r by simp,
    show p = (l ++ x :: y :: m).length by simp; omega]
  refine ⟨by simp, ?_⟩
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp

theorem swapAt_comm {i p : ℕ} {L : List β} (h : i + 1 < p) (hp : p + 1 < L.length) :
    swapAt (swapAt L i) p = swapAt (swapAt L p) i := by
  refine List.ext_getElem? fun n => ?_
  rw [getElem?_swapAt _ _ _ (by simpa [length_swapAt] using hp), getElem?_swapAt _ _ _ (by omega),
    getElem?_swapAt _ _ _ (by simpa [length_swapAt] using (show i + 1 < L.length by omega)),
    getElem?_swapAt _ _ _ hp, swap_swap_far h]

theorem erase2_swapAt {i k k' : ℕ} {L : List β}
    (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2) (hi : i + 1 < L.length)
    (hk : k + 1 < L.length) : erase2 (swapAt L k) i = swapAt (erase2 L i) k' := by
  have hl := length_erase2 hi
  refine List.ext_getElem? fun n => ?_
  rw [getElem?_erase2 (by simpa [length_swapAt] using hi), getElem?_swapAt _ _ _ hk,
    getElem?_swapAt _ _ _ (by omega), getElem?_erase2 hi, ins2_swap h]

theorem erase2_erase2 {i p : ℕ} {L : List β} (h : i ≤ p) (hp : p + 2 + 1 < L.length) :
    erase2 (erase2 L i) p = erase2 (erase2 L (p + 2)) i := by
  have hl := length_erase2 (L := L) (i := i) (by omega)
  have hl' := length_erase2 (L := L) (i := p + 2) (by omega)
  refine List.ext_getElem? fun n => ?_
  rw [getElem?_erase2 (by omega), getElem?_erase2 (by omega), getElem?_erase2 (by omega),
    getElem?_erase2 (by omega), ins2_ins2 h]

end Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- The strands of a maximum on a fitting line are one end and its opposite. -/
theorem Fit.cap {κ : Type u} {w : List Ev} {L : List (TangleEnd κ)} {i : ℕ}
    (hV : Valid (.cap i :: w) (L.map Prod.snd)) (h : Fit (mate (.cap i :: w)) L) :
    L[i + 1]? = L[i]?.map TangleEnd.flip := by
  have hi : i + 1 < L.length := by simpa using hV.1
  simpa [mate] using h.getElem? hV (n := i) (by omega)

/-- A crossing read at its place. -/
theorem zv_cross_read (w : List Ev) (o : Bool) {k : ℕ} {l r L : List (TangleEnd C)}
    {a b : TangleEnd C} (hk : k = l.length) (hL : L = l ++ a :: b :: r) :
    zv j α (.cross k o :: w) L = pullW [⟨l, .crossing a b o, r⟩] (zv j α w) L := by
  subst hk hL
  exact zv_cross_append w o l r a b

/-- A maximum read at its place. -/
theorem zv_cap_read (w : List Ev) {k : ℕ} {l r L : List (TangleEnd C)}
    {a b : TangleEnd C} (hk : k = l.length) (hL : L = l ++ a :: b :: r) :
    zv j α (.cap k :: w) L = pullW [⟨l, .cap a, r⟩] (zv j α w) L := by
  subst hk hL
  exact zv_cap_append w l r a b

/-- Events that read as two remote generators have one value in either order. -/
theorem zv_interchange {a : List Ev} {e₁ e₂ f₁ f₂ : Ev} (g h : Generator C (Box C))
    (l m r : List (TangleEnd C))
    (he₁ : zv j α (e₁ :: e₂ :: a) (l ++ (g.src ++ (m ++ (h.src ++ r)))) =
      pullW [⟨l, g, m ++ (h.src ++ r)⟩] (zv j α (e₂ :: a)) (l ++ (g.src ++ (m ++ (h.src ++ r)))))
    (he₂ : zv j α (e₂ :: a) (l ++ (g.tgt ++ (m ++ (h.src ++ r)))) =
      pullW [⟨l ++ (g.tgt ++ m), h, r⟩] (zv j α a) (l ++ (g.tgt ++ (m ++ (h.src ++ r)))))
    (hf₁ : zv j α (f₁ :: f₂ :: a) (l ++ (g.src ++ (m ++ (h.src ++ r)))) =
      pullW [⟨l ++ (g.src ++ m), h, r⟩] (zv j α (f₂ :: a)) (l ++ (g.src ++ (m ++ (h.src ++ r)))))
    (hf₂ : zv j α (f₂ :: a) (l ++ (g.src ++ (m ++ (h.tgt ++ r)))) =
      pullW [⟨l, g, m ++ (h.tgt ++ r)⟩] (zv j α a) (l ++ (g.src ++ (m ++ (h.tgt ++ r))))) :
    zv j α (e₁ :: e₂ :: a) (l ++ (g.src ++ (m ++ (h.src ++ r)))) =
      zv j α (f₁ :: f₂ :: a) (l ++ (g.src ++ (m ++ (h.src ++ r)))) := by
  have p₁ : IsPath (l ++ (g.src ++ (m ++ (h.src ++ r))))
      [(⟨l, g, m ++ (h.src ++ r)⟩ : Sl C)] (l ++ (g.tgt ++ (m ++ (h.src ++ r)))) := ⟨rfl, rfl⟩
  have p₂ : IsPath (l ++ (g.src ++ (m ++ (h.src ++ r))))
      [(⟨l ++ (g.src ++ m), h, r⟩ : Sl C)] (l ++ (g.src ++ (m ++ (h.tgt ++ r)))) :=
    ⟨by simp [Slice.src], by simp [IsPath, Slice.tgt]⟩
  rw [he₁, pullW_cons_congr p₁ he₂, hf₁, pullW_cons_congr p₂ hf₂]
  exact pullW_interchange g h l m r _

/-- Two remote crossings commute. -/
theorem sim_cross_cross {a : List Ev} {D : List Bool} {i p : ℕ} {o o' : Bool} (h : i + 1 < p)
    (hV : Valid (.cross i o :: .cross p o' :: a) D) :
    Sim j α D (.cross i o :: .cross p o' :: a) (.cross p o' :: .cross i o :: a) := by
  obtain ⟨hi, hp, ha⟩ := hV
  rw [length_swapAt] at hp
  refine ⟨⟨hi, by rwa [length_swapAt], ha⟩,
    ⟨hp, by rwa [length_swapAt], by rwa [← swapAt_comm h hp]⟩,
    fun n _ => mate_cross_cross a o o' h n, fun L hL _ => ?_⟩
  obtain ⟨l, x, y, m, u, v, r, rfl, rfl, hm⟩ :=
    exists_split_four (L := L) h (by simpa [← hL] using hp)
  exact zv_interchange (.crossing x y o) (.crossing u v o') l m r
    (zv_cross_read _ o rfl rfl)
    (zv_cross_read (a := u) (b := v) _ o' (by simp [Generator.tgt]; omega)
      (by simp [Generator.src, Generator.tgt]))
    (zv_cross_read _ o' (by simp [Generator.src]; omega) (by simp [Generator.src]))
    (zv_cross_read _ o rfl (by simp [Generator.src]))

/-- A maximum and a remote crossing commute. -/
theorem sim_cap_cross {a : List Ev} {D : List Bool} {i k k' : ℕ} {o : Bool}
    (h : k' + 1 < i ∧ k = k' ∨ i + 1 < k' ∧ k' = k + 2)
    (hV : Valid (.cap i :: .cross k o :: a) D) :
    Sim j α D (.cap i :: .cross k o :: a) (.cross k' o :: .cap i :: a) := by
  obtain ⟨hi, hd, hk, ha⟩ := hV
  have hk' : k' + 1 < D.length := by rw [length_erase2 hi] at hk; omega
  have hS : Valid (.cross k' o :: .cap i :: a) D := by
    refine ⟨hk', by rwa [length_swapAt], ?_, ?_⟩
    · rw [getElem?_swapAt _ _ _ hk', getElem?_swapAt _ _ _ hk',
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), hd]
    · rwa [erase2_swapAt (k' := k) (by omega) hi hk']
  refine ⟨⟨hi, hd, hk, ha⟩, hS, fun n _ => mate_cap_cross a o (by omega) n,
    fun L hL hf => ?_⟩
  have hflip := Fit.cap (hL ▸ (⟨hi, hd, hk, ha⟩ : Valid (.cap i :: .cross k o :: a) D)) hf
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨l, x, y, m, u, v, r, rfl, rfl, hm⟩ :=
      exists_split_four (L := L) h (by simpa [← hL] using hi)
    obtain rfl : v = u.flip := by
      rw [(getElem?_far hm).1, (getElem?_far hm).2] at hflip
      simpa using hflip
    exact (zv_interchange (.crossing x y o) (.cap u) l m r
      (zv_cross_read _ o rfl rfl)
      (zv_cap_read (a := u) (b := u.flip) _ (by simp [Generator.tgt]; omega)
        (by simp [Generator.src, Generator.tgt]))
      (zv_cap_read (b := u.flip) _ (by simp [Generator.src]; omega) (by simp [Generator.src]))
      (zv_cross_read _ o rfl (by simp [Generator.src]))).symm
  · obtain ⟨l, x, y, m, u, v, r, rfl, rfl, hm⟩ :=
      exists_split_four (L := L) h (by simpa [← hL] using hk')
    obtain rfl : y = x.flip := by simpa using hflip
    exact zv_interchange (.cap x) (.crossing u v o) l m r
      (zv_cap_read (b := x.flip) _ rfl rfl)
      (zv_cross_read (a := u) (b := v) _ o (by simp [Generator.tgt]; omega)
        (by simp [Generator.src, Generator.tgt]))
      (zv_cross_read _ o (by simp [Generator.src]; omega) (by simp [Generator.src]))
      (zv_cap_read (b := x.flip) _ rfl (by simp [Generator.src]))

/-- Two remote maxima commute. -/
theorem sim_cap_cap {a : List Ev} {D : List Bool} {i p : ℕ} (h : i ≤ p)
    (hV : Valid (.cap i :: .cap p :: a) D) :
    Sim j α D (.cap i :: .cap p :: a) (.cap (p + 2) :: .cap i :: a) := by
  obtain ⟨hi, hd, hp, hd', ha⟩ := hV
  have hp' : p + 2 + 1 < D.length := by rw [length_erase2 hi] at hp; omega
  obtain ⟨e0, e1⟩ : ins2 i p = p + 2 ∧ ins2 i (p + 1) = p + 2 + 1 := ins2_far (.inr ⟨h, rfl⟩)
  obtain ⟨e2, e3⟩ : ins2 (p + 2) i = i ∧ ins2 (p + 2) (i + 1) = i + 1 :=
    ins2_far (.inl ⟨by omega, rfl⟩)
  have hd₂ := hd'
  rw [getElem?_erase2 hi, getElem?_erase2 hi, e0, e1] at hd₂
  have hV : Valid (.cap i :: .cap p :: a) D := ⟨hi, hd, hp, hd', ha⟩
  refine ⟨hV, ⟨hp', hd₂, by rw [length_erase2 hp']; omega, ?_, ?_⟩,
    fun n _ => mate_cap_cap a h n, fun L hL hf => ?_⟩
  · rwa [getElem?_erase2 hp', getElem?_erase2 hp', e2, e3]
  · rwa [← erase2_erase2 h hp']
  subst hL
  simp only [List.length_map] at hp' hi
  have hflip := Fit.cap hV hf
  have hflip' := Fit.cap (w := a) (i := p)
    (L := erase2 L i) (by simpa [erase2, List.map_take, List.map_drop] using hV.2.2)
    (hf.erase2 hi)
  rw [getElem?_erase2 hi, getElem?_erase2 hi, e0, e1] at hflip'
  obtain ⟨l, x, y, m, u, v, r, rfl, rfl, hm⟩ :=
    exists_split_four (L := L) (i := i) (p := p + 2) (by omega) hp'
  obtain rfl : y = x.flip := by simpa using hflip
  obtain rfl : v = u.flip := by
    rw [(getElem?_far hm).1, (getElem?_far hm).2] at hflip'
    simpa using hflip'
  exact zv_interchange (.cap x) (.cap u) l m r
    (zv_cap_read (b := x.flip) _ rfl rfl)
    (zv_cap_read (a := u) (b := u.flip) _ (by simp [Generator.tgt]; omega)
      (by simp [Generator.src, Generator.tgt]))
    (zv_cap_read (b := u.flip) _ (by simp [Generator.src]; omega) (by simp [Generator.src]))
    (zv_cap_read (b := x.flip) _ rfl (by simp [Generator.src]))

end Lyubashenko.Contraction
