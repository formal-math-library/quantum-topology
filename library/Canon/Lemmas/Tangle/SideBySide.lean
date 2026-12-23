import Canon.Lemmas.Tangle.FlowPlanar
import Canon.Lemmas.CombinatorialMap.Detach

/-!
# Two planar tangle codes side by side

Let `S` and `T` be planar tangle codes with four ends: the bottom end points `Sum.inl 0`, `Sum.inl
1` are the ends SW and SE, the top end points `Sum.inr 0`, `Sum.inr 1` the ends NW and NE.  Place
`T` on the right of `S` and join the two right ends of `S` to the two left ends of `T`.  Every
tangle code `X` with four ends whose darts are the remaining darts of `S` and `T`, with the arcs so
obtained, is planar: `TangleB.RawPD.isPlanar_of_sideBySide`.  The statement does not name a
construction of `X`, so that it can be used where the sum of tangle diagrams is defined.

The proof uses face potentials (`CombinatorialMapB.HasPotentials`,
`TangleB.RawPD.isPlanar_iff_hasPotentials`).  The two codes side by side form a map with face
potentials.  Its two vertices outside the strips are merged into one, about which the end points
follow each other in the order SW, NW, NE of `S`, then NW, NE, SE, SW of `T`, then SE of `S`.
The ends NE of `S` and NW of `T` are now neighbours and are cut out, then the ends SW of `T` and
SE of `S`; the darts that remain are the darts of `X`.
-/

open Equiv CombinatorialMapB Diagram

namespace TangleB

namespace RawPD

/-- The map of two planar tangle codes with four ends placed side by side, with the vertices
outside the two strips merged and the two right ends of the first code joined to the two left
ends of the second, has face potentials. -/
theorem exists_hasPotentials_sideBySide {S T : RawPD 2 2} (hS : S.IsPlanar) (hT : T.IsPlanar) :
    ∃ σ α : Perm (S.Dart ⊕ T.Dart), HasPotentials σ α ∧
      (∀ d, σ d = Equiv.sumCongr S.rotPerm T.rotPerm
        (Equiv.swap (Sum.inl (Sum.inr (Sum.inr 1))) (Sum.inr (Sum.inr (Sum.inl 0)))
          (Equiv.swap (Sum.inl (Sum.inr (Sum.inr 0))) (Sum.inr (Sum.inr (Sum.inr 0)))
            (Equiv.swap (Sum.inr (Sum.inr (Sum.inl 1))) (Sum.inl (Sum.inr (Sum.inl 1))) d)))) ∧
      ∀ d, α d = detach (detach (Sum.map S.edge T.edge) (Sum.inl (Sum.inr (Sum.inr 1)))
        (Sum.inr (Sum.inr (Sum.inr 0)))) (Sum.inl (Sum.inr (Sum.inl 1)))
        (Sum.inr (Sum.inr (Sum.inl 0))) d := by
  have hα₀ : ∀ d, (Equiv.sumCongr S.edgePerm T.edgePerm)
      ((Equiv.sumCongr S.edgePerm T.edgePerm) d) = d := by
    rintro (d | d)
    · exact congrArg Sum.inl (S.edge_edge d)
    · exact congrArg Sum.inr (T.edge_edge d)
  have hα₀' : ∀ d, (Equiv.sumCongr S.edgePerm T.edgePerm) d ≠ d := by
    rintro (d | d) e
    · exact S.edge_ne d (Sum.inl_injective e)
    · exact T.edge_ne d (Sum.inr_injective e)
  have h0 : HasPotentials (Equiv.sumCongr S.rotPerm T.rotPerm)
      (Equiv.sumCongr S.edgePerm T.edgePerm) :=
    hS.hasPotentials.sumCongr hT.hasPotentials
  -- the vertices outside the two strips are merged
  have h1 := h0.mul_swap hα₀ (p := Sum.inl (Sum.inr (Sum.inr 1)))
    (q := Sum.inr (Sum.inr (Sum.inl 0))) (Sum.elim (fun _ => 1) fun _ => 0)
    (by rintro (d | d) <;> rfl) (by rintro (d | d) <;> rfl) rfl rfl
  -- the top ends are joined
  have hα₁ := detach_detach hα₀ (Sum.inl (Sum.inr (Sum.inr 1))) (Sum.inr (Sum.inr (Sum.inr 0)))
  have hα₁' := detach_ne hα₀' (Sum.inl (Sum.inr (Sum.inr 1))) (Sum.inr (Sum.inr (Sum.inr 0)))
  have h2 := h1.detach hα₀ hα₀' (w := Sum.inl (Sum.inr (Sum.inr 0)))
    (x := Sum.inl (Sum.inr (Sum.inr 1))) (y := Sum.inr (Sum.inr (Sum.inr 0)))
    (α' := Function.Involutive.toPerm _ hα₁) (by simp)
    (by
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl)
    (by
      rw [Perm.mul_apply, Equiv.swap_apply_left]
      rfl)
    (fun d => rfl)
  -- the bottom ends are joined
  have hα₂ := detach_detach hα₁ (Sum.inl (Sum.inr (Sum.inl 1))) (Sum.inr (Sum.inr (Sum.inl 0)))
  have h3 := h2.detach_symm (α := Function.Involutive.toPerm _ hα₁) hα₁ hα₁'
    (w := Sum.inr (Sum.inr (Sum.inl 1))) (x := Sum.inr (Sum.inr (Sum.inl 0)))
    (y := Sum.inl (Sum.inr (Sum.inl 1))) (α' := Function.Involutive.toPerm _ hα₂) (by simp)
    (by
      rw [Perm.mul_apply, Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (a := Sum.inl (Sum.inr (Sum.inr 0)))
          (b := Sum.inr (Sum.inr (Sum.inr 0))) (x := Sum.inr (Sum.inr (Sum.inl 1))) (by simp)
          (by simp),
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl)
    (by
      rw [Perm.mul_apply, Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (a := Sum.inl (Sum.inr (Sum.inr 0)))
          (b := Sum.inr (Sum.inr (Sum.inr 0))) (x := Sum.inr (Sum.inr (Sum.inl 0))) (by simp)
          (by simp),
        Equiv.swap_apply_right]
      rfl)
    (fun d => rfl)
  exact ⟨_, _, h3, fun d => rfl, fun d => rfl⟩

/-- **Two planar tangle codes side by side.**  Let `S` and `T` be planar tangle codes with four
ends and `X` a tangle code with four ends whose darts are sent injectively by `ι` to darts of `S`
and `T`: the four ends at each crossing of `X` to the four ends at one crossing of `S` or of
`T`, the ends SW and NW of `X` to those of `S`, the ends NE and SE of `X` to those of `T`.  If
the arcs of `X` are the arcs of `S` and `T` with the end NE of `S` joined to the end NW of `T`
and the end SE of `S` joined to the end SW of `T`, then `X` is planar. -/
theorem isPlanar_of_sideBySide {S T X : RawPD 2 2} (hS : S.IsPlanar) (hT : T.IsPlanar)
    (ι : X.Dart → S.Dart ⊕ T.Dart) (hι : Function.Injective ι)
    (hc : ∀ c : X.Crossing, (∃ c', ∀ i, ι (Sum.inl (c, i)) = Sum.inl (Sum.inl (c', i))) ∨
      ∃ c', ∀ i, ι (Sum.inl (c, i)) = Sum.inr (Sum.inl (c', i)))
    (hSW : ι (Sum.inr (Sum.inl 0)) = Sum.inl (Sum.inr (Sum.inl 0)))
    (hSE : ι (Sum.inr (Sum.inl 1)) = Sum.inr (Sum.inr (Sum.inl 1)))
    (hNW : ι (Sum.inr (Sum.inr 0)) = Sum.inl (Sum.inr (Sum.inr 0)))
    (hNE : ι (Sum.inr (Sum.inr 1)) = Sum.inr (Sum.inr (Sum.inr 1)))
    (he : ∀ d, ι (X.edge d) = detach (detach (Sum.map S.edge T.edge)
      (Sum.inl (Sum.inr (Sum.inr 1))) (Sum.inr (Sum.inr (Sum.inr 0))))
      (Sum.inl (Sum.inr (Sum.inl 1))) (Sum.inr (Sum.inr (Sum.inl 0))) (ι d)) : X.IsPlanar := by
  obtain ⟨σ, α, h, hσ, hα⟩ := exists_hasPotentials_sideBySide hS hT
  refine X.isPlanar_of_hasPotentials (h.of_injective ι hι ?_ fun d => (he d).trans (hα _).symm)
  rintro (⟨c, i⟩ | p)
  · rw [rotPerm_apply_inl, hσ]
    rcases hc c with ⟨c', hc'⟩ | ⟨c', hc'⟩
    · rw [hc', hc']
      simp [Equiv.swap_apply_def, rotPerm_apply_inl]
    · rw [hc', hc']
      simp [Equiv.swap_apply_def, rotPerm_apply_inl]
  · rw [hσ]
    rcases p with k | k
    · fin_cases k
      · have e : X.rotPerm (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inr 0) := rfl
        show ι (X.rotPerm (Sum.inr (Sum.inl 0))) = _
        rw [e, hNW]
        show _ = Equiv.sumCongr S.rotPerm T.rotPerm (Equiv.swap _ _ (Equiv.swap _ _ (Equiv.swap _ _
          (ι (Sum.inr (Sum.inl 0))))))
        rw [hSW]
        simp only [Fin.isValue, Equiv.swap_apply_def, reduceCtorEq, ↓reduceIte, Sum.inl.injEq,
          Sum.inr.injEq, zero_ne_one, sumCongr_apply, Sum.map_inl]
        rfl
      · have e : X.rotPerm (Sum.inr (Sum.inl 1)) = Sum.inr (Sum.inl 0) := rfl
        show ι (X.rotPerm (Sum.inr (Sum.inl 1))) = _
        rw [e, hSW]
        show _ = Equiv.sumCongr S.rotPerm T.rotPerm (Equiv.swap _ _ (Equiv.swap _ _ (Equiv.swap _ _
          (ι (Sum.inr (Sum.inl 1))))))
        rw [hSE]
        simp only [Fin.isValue, Equiv.swap_apply_left, Equiv.swap_apply_def, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sumCongr_apply, Sum.map_inl]
        rfl
    · fin_cases k
      · have e : X.rotPerm (Sum.inr (Sum.inr 0)) = Sum.inr (Sum.inr 1) := rfl
        show ι (X.rotPerm (Sum.inr (Sum.inr 0))) = _
        rw [e, hNE]
        show _ = Equiv.sumCongr S.rotPerm T.rotPerm (Equiv.swap _ _ (Equiv.swap _ _ (Equiv.swap _ _
          (ι (Sum.inr (Sum.inr 0))))))
        rw [hNW]
        simp only [Fin.isValue, Equiv.swap_apply_def, reduceCtorEq, ↓reduceIte, Sum.inl.injEq,
          Sum.inr.injEq, sumCongr_apply, Sum.map_inr]
        rfl
      · have e : X.rotPerm (Sum.inr (Sum.inr 1)) = Sum.inr (Sum.inl 1) := rfl
        show ι (X.rotPerm (Sum.inr (Sum.inr 1))) = _
        rw [e, hSE]
        show _ = Equiv.sumCongr S.rotPerm T.rotPerm (Equiv.swap _ _ (Equiv.swap _ _ (Equiv.swap _ _
          (ι (Sum.inr (Sum.inr 1))))))
        rw [hNE]
        simp only [Fin.isValue, Equiv.swap_apply_def, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
          sumCongr_apply]
        rfl

end RawPD

end TangleB
