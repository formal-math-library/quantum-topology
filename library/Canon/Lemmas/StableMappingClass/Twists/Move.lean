/-
Moves of the branch points and the automorphisms that they give.
-/
import Canon.Lemmas.StableMappingClass.Twists.Marking

/-!
# Moves of the branch points

A move changes sequences in the free group of the surface naturally, keeping the two words of
all points. The endomorphisms of moves compose as the moves do, so each is an automorphism,
which fixes the surface word.

## Main definitions

* `StableMappingClass.Twists.Move g`: the moves.
* `StableMappingClass.Twists.Move.aut`: the automorphism of a move, in the stabiliser of the word.

## Main results

* `StableMappingClass.Twists.Move.aut_of`: the automorphism on the generators.
-/

namespace StableMappingClass.Twists

open Surface Surface.Johnson Torelli

variable {g : ℕ}

/-- A natural invertible change of the branch points that keeps their two words. -/
structure Move (g : ℕ) where
  /-- The new points. -/
  toFun : (ℕ → HandleFree g) → ℕ → HandleFree g
  /-- The change back. -/
  invFun : (ℕ → HandleFree g) → ℕ → HandleFree g
  map_hom : ∀ (f : HandleFree g →* HandleFree g) P i, f (toFun P i) = toFun (fun j => f (P j)) i
  inv_map_hom : ∀ (f : HandleFree g →* HandleFree g) P i,
    f (invFun P i) = invFun (fun j => f (P j)) i
  same : ∀ P P', Same (2 * g + 2) P P' → Same (2 * g + 2) (toFun P) (toFun P')
  inv_same : ∀ P P', Same (2 * g + 2) P P' → Same (2 * g + 2) (invFun P) (invFun P')
  lower : ∀ P, lowerWord P 0 (g + 1) = 1 → lowerWord (toFun P) 0 (g + 1) = 1
  inv_lower : ∀ P, lowerWord P 0 (g + 1) = 1 → lowerWord (invFun P) 0 (g + 1) = 1
  upper : ∀ P, upperWord (toFun P) 0 (g + 1) = upperWord P 0 (g + 1)
  left_inv : ∀ P, Same (2 * g + 2) P (invFun (toFun P))
  right_inv : ∀ P, Same (2 * g + 2) P (toFun (invFun P))

namespace Move

variable (M N : Move g)

/-- The inverse move. -/
def symm : Move g where
  toFun := M.invFun
  invFun := M.toFun
  map_hom := M.inv_map_hom
  inv_map_hom := M.map_hom
  same := M.inv_same
  inv_same := M.same
  lower := M.inv_lower
  inv_lower := M.lower
  upper P := by
    obtain ⟨c, hc⟩ := M.right_inv P
    rw [← M.upper (M.invFun P), upperWord_congr (P := fun i => c * P i)
      fun i _ h => hc i (by omega), upperWord_mul_left]
  left_inv := M.right_inv
  right_inv := M.left_inv

/-- The move `M` and then `N`. -/
def trans : Move g where
  toFun P := N.toFun (M.toFun P)
  invFun P := M.invFun (N.invFun P)
  map_hom f P i := by
    rw [N.map_hom, show (fun j => f (M.toFun P j)) = M.toFun fun j => f (P j) from
      funext (M.map_hom f P)]
  inv_map_hom f P i := by
    rw [M.inv_map_hom, show (fun j => f (N.invFun P j)) = N.invFun fun j => f (P j) from
      funext (N.inv_map_hom f P)]
  same P P' h := N.same _ _ (M.same _ _ h)
  inv_same P P' h := M.inv_same _ _ (N.inv_same _ _ h)
  lower P h := N.lower _ (M.lower _ h)
  inv_lower P h := M.inv_lower _ (N.inv_lower _ h)
  upper P := (N.upper _).trans (M.upper P)
  left_inv P := (M.left_inv P).trans (M.inv_same _ _ (N.left_inv _))
  right_inv P := (N.right_inv P).trans (N.same _ _ (M.right_inv _))

/-- The move that changes nothing. -/
protected def refl (g : ℕ) : Move g where
  toFun P := P
  invFun P := P
  map_hom _ _ _ := rfl
  inv_map_hom _ _ _ := rfl
  same _ _ h := h
  inv_same _ _ h := h
  lower _ h := h
  inv_lower _ h := h
  upper _ := rfl
  left_inv P := Same.refl _ P
  right_inv P := Same.refl _ P

/-- The endomorphism of a move. -/
def endHom : HandleFree g →* HandleFree g := markingHom g (M.toFun (stdPoints g))

/-- The endomorphism moves the standard points as the move does. -/
theorem same_endHom :
    Same (2 * g + 2) (M.toFun (stdPoints g)) fun i => M.endHom (stdPoints g i) :=
  same_markingHom (M.lower _ (lowerWord_stdPoints_top g))

/-- Composites of endomorphisms are those of composite moves. -/
theorem endHom_comp : M.endHom.comp N.endHom = (M.trans N).endHom := by
  have h₁ : Same (2 * g + 2) (fun i => M.endHom (N.toFun (stdPoints g) i))
      fun i => (M.endHom.comp N.endHom) (stdPoints g i) := by
    obtain ⟨c, hc⟩ := N.same_endHom
    exact ⟨M.endHom c, fun i hi => by simp [hc i hi]⟩
  have h₂ : Same (2 * g + 2) (N.toFun (M.toFun (stdPoints g)))
      fun i => M.endHom (N.toFun (stdPoints g) i) := by
    rw [show (fun i => M.endHom (N.toFun (stdPoints g) i)) =
      N.toFun fun j => M.endHom (stdPoints g j) from funext (N.map_hom _ _)]
    exact N.same _ _ M.same_endHom
  rw [← markingHom_map_stdPoints (M.endHom.comp N.endHom), markingHom_congr (h₂.trans h₁)]
  rfl

/-- Moves that agree on the standard points have one endomorphism. -/
theorem endHom_congr (h : Same (2 * g + 2) (M.toFun (stdPoints g)) (N.toFun (stdPoints g))) :
    M.endHom = N.endHom :=
  (markingHom_congr h).symm

/-- The move that changes nothing gives the identity. -/
theorem endHom_refl (g : ℕ) : (Move.refl g).endHom = MonoidHom.id (HandleFree g) :=
  markingHom_map_stdPoints (MonoidHom.id (HandleFree g))

/-- The automorphism of a move. -/
def mulEquiv : MulAut (HandleFree g) :=
  M.endHom.toMulEquiv M.symm.endHom
    (by
      rw [endHom_comp, ← endHom_refl g]
      exact endHom_congr _ _ (M.right_inv _).symm)
    (by
      rw [endHom_comp, ← endHom_refl g]
      exact endHom_congr _ _ (M.left_inv _).symm)

/-- The automorphism is given by the endomorphism. -/
theorem mulEquiv_apply (x : HandleFree g) : M.mulEquiv x = M.endHom x := rfl

/-- The automorphism fixes the surface word. -/
theorem mulEquiv_mem : M.mulEquiv ∈ wordStabilizer g := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, mulEquiv_apply,
    ← upperWord_stdPoints_top, map_upperWord]
  obtain ⟨c, hc⟩ := M.same_endHom
  rw [upperWord_congr (P := fun i => c * M.toFun (stdPoints g) i) fun i _ h => hc i (by omega),
    upperWord_mul_left, M.upper]

/-- **The automorphism of a move**, fixing the surface word. -/
def aut : wordStabilizer g := ⟨M.mulEquiv, M.mulEquiv_mem⟩

/-- The automorphism on the generators. -/
theorem aut_of (x : Fin g ⊕ Fin g) :
    (M.aut : MulAut (HandleFree g)) (FreeGroup.of x) =
      generatorImages g (M.toFun (stdPoints g)) x := by
  show M.endHom (FreeGroup.of x) = _
  simp [endHom, markingHom]

end Move

end StableMappingClass.Twists
