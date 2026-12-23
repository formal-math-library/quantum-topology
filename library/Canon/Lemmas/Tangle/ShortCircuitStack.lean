/-
Stacking short-circuit closures: the closures of two pure braids, one on top of the other, are
the closure of one pure braid.
-/
import Canon.Tangle.StableShortCircuit
import Canon.Lemmas.Tangle.ColouredBraidShift
import Canon.Lemmas.Pivotal.ZigzagSplice

/-!
# Stacking short-circuit closures

The short-circuit closure of a pure braid `b₁` on `(2k₁ + 1)m` strands, on top of that of a pure
braid `b₂` on `(2k₂ + 1)m` strands, is the short-circuit closure of a pure braid on
`(2(k₁ + 1 + k₂) + 1)m` strands: of `b₁` on the first columns beside straight strands, after `b₂`
on the last `2k₂ + 1` columns beside straight strands. The two braids share one column, in which
the free ends of the two closures are joined. So the closures of the elements of the stable pure
braid group are closed under composition.

## Main results

* `TangleB.FT.exists_framedShortCircuitClosure_comp`,
  `TangleB.FT.exists_framedStableShortCircuitClosure_comp`.
* `TangleB.FT.comp_mem_range_framedStableShortCircuitClosure`: the composite of two closures of
  stable pure braids is the closure of a stable pure braid.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The inverse of an associator of the category of framed tangles is the class of vertical
strands between two ways of bracketing a word. -/
theorem associator_inv_eq_eqToHom (u v w : FT) :
    (α_ u v w).inv =
      eqToHom (X := u ⊗ v ⊗ w) (Y := (u ⊗ v) ⊗ w) (List.append_assoc u v w).symm :=
  rfl

/-- A braid drawn on a word is carried along an equality of words. -/
theorem colouredBraid_comp_eqToHom {v w : List Bool} (e : of v = of w) {n : ℕ}
    (hv : v.length = n) (hw : w.length = n) (β : ↥(Braid.PureBraidGroup n)) :
    colouredBraid v hv β ≫ eqToHom e = eqToHom e ≫ colouredBraid w hw β := by
  obtain rfl : v = w := e
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- An iterated stabilization of a pure braid, drawn on the word of a zigzag, is the braid drawn
on the first columns beside the straight strands on the other columns. -/
theorem colouredBraid_stabilizationLE_add (m K : ℕ)
    (β : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))) : ∀ j : ℕ,
    colouredBraid (shortCircuitWord m (K + j)) (length_shortCircuitWord m (K + j))
        (Braid.PureBraidGroup.stabilizationLE m (Nat.le_add_right K j) β) =
      Pivotal.zigzagStab (of (List.replicate m true)) (of (List.replicate m true))ᘁ
        (colouredBraid (shortCircuitWord m K) (length_shortCircuitWord m K) β) j
  | 0 => by
    rw [Braid.PureBraidGroup.stabilizationLE_self]
    rfl
  | j + 1 => by
    rw [Braid.PureBraidGroup.stabilizationLE_succ m (Nat.le_add_right K j)]
    exact (colouredBraid_stabilization m (K + j) (shortCircuitWord m (K + j)) _
      (length_shortCircuitWord m (K + j)) (length_shortCircuitWord m (K + j + 1)) _).trans
      (congrArg (fun f => f ▷ ((of (List.replicate m true))ᘁ ⊗ of (List.replicate m true)))
        (colouredBraid_stabilizationLE_add m K β j))

/-- The word of a zigzag with `k + 1 + j` bends is the word of the first `2k + 2` columns followed
by the word of a zigzag with `j` bends. -/
theorem shortCircuitWord_succ_add (m k : ℕ) : ∀ j : ℕ,
    (of (shortCircuitWord m k) ⊗ (of (List.replicate m true))ᘁ) ⊗ of (shortCircuitWord m j) =
      of (shortCircuitWord m (k + 1 + j))
  | 0 => List.append_assoc _ _ _
  | j + 1 => (List.append_assoc _ _ _).symm.trans
      (congrArg (fun w : List Bool => List.append w (List.append (α := Bool)
        ((of (List.replicate m true))ᘁ : FT) (List.replicate m true)))
        (shortCircuitWord_succ_add m k j))

/-- The lower arcs of the zigzag with `k + 1` bends on the first strand of the zigzag with `j`
bends are `k + 1` arcs on the left of all the strands of the zigzag with `j` bends. -/
theorem zigzagIns_eq (m k : ℕ) : ∀ (j : ℕ)
    (E : (of (shortCircuitWord m k) ⊗ (of (List.replicate m true))ᘁ) ⊗
      of (shortCircuitWord m j) = of (shortCircuitWord m (k + 1 + j))),
    Pivotal.zigzagIns (of (List.replicate m true)) (of (List.replicate m true))ᘁ (k + 1) j =
      ((η_ (of (List.replicate m true)) (of (List.replicate m true))ᘁ ≫
        Pivotal.zigzagCups (of (List.replicate m true)) (of (List.replicate m true))ᘁ k ▷
          (of (List.replicate m true))ᘁ) ▷ of (shortCircuitWord m j) :
        of (shortCircuitWord m j) ⟶ _) ≫ eqToHom E
  | 0, E => Category.id_comp (obj := FT) (X := of (List.replicate m true)) _
  | j + 1, E => by
    show Pivotal.zigzagIns (of (List.replicate m true)) (of (List.replicate m true))ᘁ (k + 1) j ▷
      ((of (List.replicate m true))ᘁ ⊗ of (List.replicate m true)) = _
    rw [zigzagIns_eq m k j (shortCircuitWord_succ_add m k j), comp_whiskerRight,
      whiskerRight_tensor_symm, eqToHom_whiskerRight, Category.assoc, Category.assoc,
      associator_inv_eq_eqToHom]
    refine (Category.id_comp (obj := FT) _).trans ?_
    exact congrArg (fun f => _ ≫ f) (eqToHom_trans _ _)

/-- The short-circuit closure of a pure braid `b₁` on top of that of a pure braid `b₂` is the
short-circuit closure of the product of `b₁` with the copy of `b₂` shifted beside it, sharing one
column; the shift is a homomorphism. -/
theorem exists_monoidHom_framedShortCircuitClosure_comp (m k₁ k₂ : ℕ) :
    ∃ φ : ↥(Braid.PureBraidGroup ((2 * k₂ + 1) * m)) →*
        ↥(Braid.PureBraidGroup ((2 * (k₁ + 1 + k₂) + 1) * m)),
      ∀ (b₁ : ↥(Braid.PureBraidGroup ((2 * k₁ + 1) * m)))
        (b₂ : ↥(Braid.PureBraidGroup ((2 * k₂ + 1) * m))),
        framedShortCircuitClosure m (k₁ + 1 + k₂)
            (Braid.PureBraidGroup.stabilizationLE m (Nat.le_add_right (k₁ + 1) k₂)
              (Braid.PureBraidGroup.stabilization m k₁ b₁) * φ b₂) =
          framedShortCircuitClosure m k₂ b₂ ≫ framedShortCircuitClosure m k₁ b₁ := by
  have E := shortCircuitWord_succ_add m k₁ k₂
  have hx : (List.append (List.append (shortCircuitWord m k₁)
      ((of (List.replicate m true))ᘁ : FT)) (shortCircuitWord m k₂)).length =
      (2 * (k₁ + 1 + k₂) + 1) * m :=
    (congrArg List.length E).trans (length_shortCircuitWord m (k₁ + 1 + k₂))
  have hN : (List.append (shortCircuitWord m k₁) ((of (List.replicate m true))ᘁ : FT)).length +
      (2 * k₂ + 1) * m ≤ (2 * (k₁ + 1 + k₂) + 1) * m := by
    rw [← hx, ← length_shortCircuitWord m k₂]
    exact le_of_eq (List.length_append).symm
  refine ⟨((Braid.BraidGroup.shiftHom _ hN).comp (Subgroup.subtype _)).codRestrict _
    (fun b => Braid.shiftHom_mem_pureBraidGroup _ hN b.2), fun b₁ b₂ => ?_⟩
  show framedShortCircuitClosure m (k₁ + 1 + k₂)
    (Braid.PureBraidGroup.stabilizationLE m (Nat.le_add_right (k₁ + 1) k₂)
        (Braid.PureBraidGroup.stabilization m k₁ b₁) *
      ⟨Braid.BraidGroup.shiftHom _ hN b₂.1, Braid.shiftHom_mem_pureBraidGroup _ hN b₂.2⟩) = _
  rw [← framedShortCircuitClosure_stabilization m k₁ b₁, framedShortCircuitClosure_eq,
    framedShortCircuitClosure_eq, framedShortCircuitClosure_eq, colouredBraid_mul,
    colouredBraid_stabilizationLE_add]
  refine (Pivotal.zigzag_closure_comp_closure _ _ _ _ _ ?_).symm
  have hsh := colouredBraid_shiftHom
    (List.append (shortCircuitWord m k₁) ((of (List.replicate m true))ᘁ : FT))
    (shortCircuitWord m k₂) (length_shortCircuitWord m k₂) hx hN b₂
  have h2 := colouredBraid_comp_eqToHom E hx (length_shortCircuitWord m (k₁ + 1 + k₂))
    ⟨Braid.BraidGroup.shiftHom _ hN b₂.1, Braid.shiftHom_mem_pureBraidGroup _ hN b₂.2⟩
  rw [zigzagIns_eq m k₁ k₂ E, Category.assoc, ← h2]
  refine Eq.trans ?_ (congrArg (fun f => _ ≫ f ≫ eqToHom E) hsh.symm)
  have hex := whisker_exchange
    (η_ (of (List.replicate m true)) (of (List.replicate m true))ᘁ ≫
      Pivotal.zigzagCups (of (List.replicate m true)) (of (List.replicate m true))ᘁ k₁ ▷
        (of (List.replicate m true))ᘁ)
    (colouredBraid (shortCircuitWord m k₂) (length_shortCircuitWord m k₂) b₂)
  have hid : 𝟙_ FT ◁ colouredBraid (shortCircuitWord m k₂) (length_shortCircuitWord m k₂) b₂ =
      colouredBraid (shortCircuitWord m k₂) (length_shortCircuitWord m k₂) b₂ :=
    (id_whiskerLeft _).trans ((Category.id_comp _).trans (Category.comp_id _))
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ eqToHom E) ?_).trans (Category.assoc _ _ _))
  exact (congrArg (fun f => f ≫ _) hid.symm).trans hex

/-- The short-circuit closure of a pure braid `b₁` on top of that of a pure braid `b₂` is the
short-circuit closure of a pure braid: the two braids side by side, sharing one column. -/
theorem exists_framedShortCircuitClosure_comp (m k₁ k₂ : ℕ)
    (b₁ : ↥(Braid.PureBraidGroup ((2 * k₁ + 1) * m)))
    (b₂ : ↥(Braid.PureBraidGroup ((2 * k₂ + 1) * m))) :
    ∃ b : ↥(Braid.PureBraidGroup ((2 * (k₁ + 1 + k₂) + 1) * m)),
      framedShortCircuitClosure m (k₁ + 1 + k₂) b =
        framedShortCircuitClosure m k₂ b₂ ≫ framedShortCircuitClosure m k₁ b₁ :=
  let ⟨_, h⟩ := exists_monoidHom_framedShortCircuitClosure_comp m k₁ k₂
  ⟨_, h b₁ b₂⟩

/-- The closure of an element of the stable pure braid group on top of the closure of another is
the closure of an element of the stable pure braid group. -/
theorem exists_framedStableShortCircuitClosure_comp (m : ℕ) (x₁ x₂ : Braid.StablePureBraidGroup m) :
    ∃ y : Braid.StablePureBraidGroup m, framedStableShortCircuitClosure m y =
      framedStableShortCircuitClosure m x₂ ≫ framedStableShortCircuitClosure m x₁ := by
  obtain ⟨k₁, b₁, rfl⟩ := Braid.StablePureBraidGroup.exists_of_eq x₁
  obtain ⟨k₂, b₂, rfl⟩ := Braid.StablePureBraidGroup.exists_of_eq x₂
  obtain ⟨b, hb⟩ := exists_framedShortCircuitClosure_comp m k₁ k₂ b₁ b₂
  exact ⟨Braid.StablePureBraidGroup.of m (k₁ + 1 + k₂) b, hb⟩

/-- The composite of two closures of stable pure braids is the closure of a stable pure braid:
string links given by such closures are closed under stacking. -/
theorem comp_mem_range_framedStableShortCircuitClosure {m : ℕ}
    {f g : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (hf : f ∈ Set.range (framedStableShortCircuitClosure m))
    (hg : g ∈ Set.range (framedStableShortCircuitClosure m)) :
    f ≫ g ∈ Set.range (framedStableShortCircuitClosure m) := by
  obtain ⟨x₂, rfl⟩ := hf
  obtain ⟨x₁, rfl⟩ := hg
  exact exists_framedStableShortCircuitClosure_comp m x₁ x₂

end FT

end TangleB
