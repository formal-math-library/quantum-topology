/-
The standard chain of interleaved loops in the free model and its behaviour under adding handles.
-/
import Canon.Lemmas.StableMappingClass.Torelli.HandleEmbedding

/-!
# The standard chain

With `T m = ∏_{j ≥ m} a j * b j * (a j)⁻¹` the loops `c (2 j) = a j * b j * T (j + 1)` and
`c (2 j + 1) = a j * T (j + 1)`, `i < 2 g`, are pairwise interleaved at the marked point, in
this order.  The last is `a (g - 1)`; the loops of index at least `2 h` generate the handles
`≥ h`, and adding handles sends the chain of the first `h` handles to the chain, times `T h`.

## Main definitions

* `StableMappingClass.Tower.chainTail`, `StableMappingClass.Tower.chainLoop`.

## Main results

* `StableMappingClass.Tower.chainLoop_castLE`: the chain of the first handles.
* `StableMappingClass.Tower.ext_chainLoop`: an extended automorphism fixes the later loops.
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Handles

noncomputable section

namespace StableMappingClass.Tower

variable {g h : ℕ}

/-- The product of `a j * b j * (a j)⁻¹` over the handles `j ≥ m`, in increasing order. -/
def chainTail (g m : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  ((List.ofFn fun j : Fin g => genA j * genB j * (genA j)⁻¹).drop m).prod

/-- The tail beyond the last handle is empty. -/
theorem chainTail_of_le {m : ℕ} (hm : g ≤ m) : chainTail g m = 1 := by
  rw [chainTail, List.drop_eq_nil_of_le (by simpa using hm), List.prod_nil]

/-- The tail from a handle is its factor times the tail after it. -/
theorem chainTail_eq (j : Fin g) :
    chainTail g j = genA j * genB j * (genA j)⁻¹ * chainTail g (j + 1) := by
  rw [chainTail, chainTail, List.drop_eq_getElem_cons (by simp), List.prod_cons, List.getElem_ofFn]

/-- The loop `i` of the standard chain. -/
def chainLoop (g : ℕ) (i : Fin (2 * g)) : FreeGroup (Fin g ⊕ Fin g) :=
  if i.1 % 2 = 0 then genA ⟨i / 2, by omega⟩ * genB ⟨i / 2, by omega⟩ * chainTail g (i / 2 + 1)
  else genA ⟨i / 2, by omega⟩ * chainTail g (i / 2 + 1)

/-- An even loop of the chain. -/
theorem chainLoop_two_mul (j : Fin g) :
    chainLoop g ⟨2 * j, by omega⟩ = genA j * genB j * chainTail g (j + 1) := by
  simp [chainLoop]

/-- An odd loop of the chain. -/
theorem chainLoop_two_mul_add_one (j : Fin g) :
    chainLoop g ⟨2 * j + 1, by omega⟩ = genA j * chainTail g (j + 1) := by
  have h : ((2 * (j : ℕ) + 1) / 2) = j := by omega
  simp [chainLoop, h]

/-- An automorphism that fixes the loops from `2 m` on fixes the handles `≥ m`. -/
theorem fixes_of_fixes_chainLoop {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} {m : ℕ}
    (hθ : ∀ i : Fin (2 * g), 2 * m ≤ i.1 → θ (chainLoop g i) = chainLoop g i) :
    ∀ j : Fin g, m ≤ j.1 → θ (genA j) = genA j ∧ θ (genB j) = genB j := by
  suffices key : ∀ d, ∀ j : Fin g, g ≤ j.1 + d → m ≤ j.1 →
      θ (chainTail g (j + 1)) = chainTail g (j + 1) ∧ θ (genA j) = genA j ∧ θ (genB j) = genB j by
    exact fun j hj => (key g j (by omega) hj).2
  intro d
  induction d with
  | zero => intro j hj; omega
  | succ d ih =>
    intro j hj hm
    have ht : θ (chainTail g (j + 1)) = chainTail g (j + 1) := by
      rcases Nat.lt_or_ge (j.1 + 1) g with hlt | hge
      · obtain ⟨h1, h2, h3⟩ := ih ⟨j + 1, hlt⟩ (by change g ≤ j.1 + 1 + d; omega)
          (by change m ≤ j.1 + 1; omega)
        have e := chainTail_eq (⟨j + 1, hlt⟩ : Fin g)
        change chainTail g (j + 1) = _ at e
        rw [e, map_mul, map_mul, map_mul, map_inv, h1, h2, h3]
      · rw [chainTail_of_le hge, map_one]
    have ha := hθ ⟨2 * j + 1, by omega⟩ (by change 2 * m ≤ 2 * j.1 + 1; omega)
    rw [chainLoop_two_mul_add_one, map_mul, ht, mul_left_inj] at ha
    have hb := hθ ⟨2 * j, by omega⟩ (by change 2 * m ≤ 2 * j.1; omega)
    rw [chainLoop_two_mul, map_mul, map_mul, ht, ha, mul_left_inj, mul_right_inj] at hb
    exact ⟨ht, ha, hb⟩

/-- An automorphism that fixes the handles `≥ m` fixes their tail. -/
theorem map_chainTail {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} {m : ℕ}
    (hθ : ∀ j : Fin g, m ≤ j.1 → θ (genA j) = genA j ∧ θ (genB j) = genB j) :
    θ (chainTail g m) = chainTail g m := by
  rw [chainTail, map_list_prod, List.map_drop, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
  simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply, map_mul, map_inv]
  rw [(hθ _ (by simp)).1, (hθ _ (by simp)).2]

/-- Among the first `h` handles nothing is passed over. -/
theorem skip_castLE (hle : h ≤ g) : ∀ m, m ≤ h → skip (Fin.castLEOrderEmb hle) m = 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have hmem : (⟨m, by omega⟩ : Fin g) ∈ Set.range (Fin.castLEOrderEmb hle) :=
      ⟨⟨m, hm⟩, Fin.ext rfl⟩
    exact (skip_succ_of_mem _ (m := ⟨m, by omega⟩) hmem).trans (ih (by omega))

/-- The inclusion of the first handles sends each generator to itself. -/
theorem incl_castLE_of (hle : h ≤ g) (x : Fin h ⊕ Fin h) :
    incl (Fin.castLEOrderEmb hle) (FreeGroup.of x) =
      FreeGroup.of (Sum.map (Fin.castLE hle) (Fin.castLE hle) x) := by
  rcases x with i | i <;>
    simp [inclGen, skip_castLE hle _ i.isLt.le]

/-- The tail of the first handles followed by the tail of the others. -/
theorem chainTail_castLE (hle : h ≤ g) {m : ℕ} (hm : m ≤ h) :
    incl (Fin.castLEOrderEmb hle) (chainTail h m) * chainTail g h = chainTail g m := by
  suffices key : ∀ d m, m + d = h →
      incl (Fin.castLEOrderEmb hle) (chainTail h m) * chainTail g h = chainTail g m from
    key (h - m) m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm
    obtain rfl : m = h := by omega
    rw [chainTail_of_le le_rfl, map_one, one_mul]
  | succ d ih =>
    intro m hm
    have e₁ := chainTail_eq (⟨m, by omega⟩ : Fin h)
    have e₂ := chainTail_eq (⟨m, by omega⟩ : Fin g)
    change chainTail h m = _ at e₁
    change chainTail g m = _ at e₂
    rw [e₁, e₂, map_mul, map_mul, map_mul, map_inv, incl_castLE_of, incl_castLE_of, mul_assoc,
      mul_assoc, ih (m + 1) (by omega)]
    simp only [mul_assoc]
    rfl

/-- The chain of the first handles, followed by the tail of the others, is the chain. -/
theorem chainLoop_castLE (hle : h ≤ g) (i : Fin (2 * h)) :
    incl (Fin.castLEOrderEmb hle) (chainLoop h i) * chainTail g h =
      chainLoop g ⟨i, by omega⟩ := by
  have key : incl (Fin.castLEOrderEmb hle) (chainTail h (i.1 / 2 + 1)) * chainTail g h =
      chainTail g (i.1 / 2 + 1) := chainTail_castLE hle (by omega)
  simp only [chainLoop]
  split_ifs <;>
    (simp only [map_mul, incl_castLE_of, mul_assoc, key]; rfl)

/-- An automorphism of the first handles, extended, fixes the handles after them. -/
theorem ext_castLE_fixes (hle : h ≤ g) (α : MulAut (FreeGroup (Fin h ⊕ Fin h))) (j : Fin g)
    (hj : h ≤ j.1) :
    ext (Fin.castLEOrderEmb hle) α (genA j) = genA j ∧
      ext (Fin.castLEOrderEmb hle) α (genB j) = genB j := by
  have hn : j ∉ Set.range (Fin.castLEOrderEmb hle) := by
    rintro ⟨i, rfl⟩
    exact absurd hj (not_le.2 i.isLt)
  exact ⟨ext_of_notMem _ α hn, ext_of_notMem _ α hn⟩

/-- An extended automorphism acts on the chain of the first handles as the automorphism does and
fixes the loops after them. -/
theorem ext_chainLoop (hle : h ≤ g) (α : MulAut (FreeGroup (Fin h ⊕ Fin h))) (i : Fin (2 * g)) :
    (∀ hi : i.1 < 2 * h, ext (Fin.castLEOrderEmb hle) α (chainLoop g i) =
      incl (Fin.castLEOrderEmb hle) (α (chainLoop h ⟨i, hi⟩)) * chainTail g h) ∧
    (2 * h ≤ i.1 → ext (Fin.castLEOrderEmb hle) α (chainLoop g i) = chainLoop g i) := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have e := chainLoop_castLE hle ⟨i, hi⟩
    rw [← e, map_mul, ext_incl, map_chainTail (ext_castLE_fixes hle α)]
  · have hA := ext_castLE_fixes hle α ⟨i / 2, by omega⟩ (by change h ≤ i.1 / 2; omega)
    have hT : ext (Fin.castLEOrderEmb hle) α (chainTail g (i / 2 + 1)) =
        chainTail g (i / 2 + 1) :=
      map_chainTail fun j hj => ext_castLE_fixes hle α j (by omega)
    simp only [chainLoop]
    split_ifs <;> simp only [map_mul, hA.1, hA.2, hT]

end StableMappingClass.Tower
