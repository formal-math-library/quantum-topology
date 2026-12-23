import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PartialPairing

/-!
# Pairing disjoint unions

Pairing two disjoint unions member by member is the disjoint union of the pairings.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

variable {R : Type} [CommRing R] {A B : Type} [Fintype A] [Fintype B] (c : R)

/-- The pairing is symmetric. -/
theorem pairCls_comm (u x : LeggedSpace R A) : pairCls c u x = pairCls c x u := by
  simp only [pairCls, LinearMap.compr₂_apply]
  rw [unionCls_comm u x, mapLegsCls_trans]
  rw [show (Equiv.sumComm A A).trans (Equiv.sumEmpty (A ⊕ A) Empty).symm =
    (Equiv.sumEmpty (A ⊕ A) Empty).symm.trans
      ((Equiv.sumComm A A).sumCongr (Equiv.refl Empty)) from Equiv.ext fun _ => rfl,
    ← mapLegsCls_trans, joinLegsCls_mapLegsCls c sumComm_involutive sumComm_ne sumComm_involutive
      sumComm_ne (Equiv.sumComm A A) (Equiv.refl Empty) (fun _ => rfl), mapLegsCls_refl]

/-- Pairing one member of a union leaves the other. -/
theorem partialPairCls_unionCls (x u : LeggedSpace R A) (v : LeggedSpace R B) :
    partialPairCls c x (unionCls R u v) =
      mapLegsCls R (Equiv.emptySum Empty B) (unionCls R (pairCls c x u) v) := by
  simp only [pairCls, partialPairCls, LinearMap.compr₂_apply]
  rw [unionCls_joinLegsCls, unionCls_mapLegsCls_left, mapLegsCls_trans,
    ← joinLegsCls_mapLegsCls c sumComm_involutive sumComm_ne sumComm_involutive sumComm_ne
      (Equiv.refl (A ⊕ A)) (Equiv.emptySum Empty B) (fun _ => rfl),
    mapLegsCls_trans, unionCls_assoc x u v, mapLegsCls_trans]
  refine congrArg _ (LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext ?_)) _)
  rintro ((a | a) | b) <;> rfl

/-- A graph without legs passes through a pairing. -/
theorem pairCls_unionCls_empty (P : LeggedSpace R Empty) (v y : LeggedSpace R B) :
    pairCls c (mapLegsCls R (Equiv.emptySum Empty B) (unionCls R P v)) y =
      mapLegsCls R (Equiv.sumEmpty Empty Empty) (unionCls R P (pairCls c v y)) := by
  conv_rhs => rw [unionCls_comm (pairCls c v y) P]
  simp only [pairCls, LinearMap.compr₂_apply]
  have hr : ∀ w : LeggedSpace R (B ⊕ B),
      unionCls R P (mapLegsCls R (Equiv.sumEmpty (B ⊕ B) Empty).symm w) = mapLegsCls R
        ((Equiv.refl Empty).sumCongr (Equiv.sumEmpty (B ⊕ B) Empty).symm) (unionCls R P w) :=
    fun w => by rw [← unionCls_mapLegsCls, mapLegsCls_refl]
  rw [unionCls_joinLegsCls, unionCls_mapLegsCls_left, mapLegsCls_trans, unionCls_comm P, hr,
    unionCls_assoc P v y, mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans,
    ← joinLegsCls_mapLegsCls c sumComm_involutive sumComm_ne sumComm_involutive
      sumComm_ne (Equiv.refl (B ⊕ B)) _ (fun _ => rfl), mapLegsCls_trans]
  refine congrArg _ (LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext ?_)) _)
  rintro ((a | b) | b)
  · exact a.elim
  · rfl
  · rfl

/-- The pairing of two unions is the union of the pairings. -/
theorem pairCls_unionCls_unionCls (u x : LeggedSpace R A) (v y : LeggedSpace R B) :
    pairCls c (unionCls R u v) (unionCls R x y) =
      mapLegsCls R (Equiv.sumEmpty Empty Empty)
        (unionCls R (pairCls c u x) (pairCls c v y)) := by
  rw [pairCls_unionCls, partialPairCls_unionCls, pairCls_unionCls_empty, pairCls_comm c x u]

end Canon.FiniteType.LeggedGraph
