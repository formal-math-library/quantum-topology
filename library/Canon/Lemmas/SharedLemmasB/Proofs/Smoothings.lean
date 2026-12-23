import Canon.Bridge.Proofs.BarNatan.Cobordism

/-!
# Bar-Natan's smoothings: the two definitions agree

`BarNatan.Smoothing k` records a crossingless diagram with `k` ends by the other end of each arc and
the set of its loops, `Canon.BarNatan.Smoothing k` by a planar matching of the ends on the top line
of a strip and the set of its circles.  These are the same data.
-/

namespace SharedLemmasB.Smoothings

open BarNatan Canon.PlanarMatching

variable {k : ℕ}

/-- The arcs of a smoothing as a planar matching of the top points of a strip. -/
def matching (O : Smoothing k) : Canon.PlanarMatching 0 k where
  partner := Sum.elim (fun i => i.elim0) fun i => Sum.inr (O.pair i)
  partner_involutive := by
    rintro (i | i)
    · exact i.elim0
    · exact congrArg Sum.inr (O.pair_pair i)
  partner_ne := by
    rintro (i | i) h
    · exact i.elim0
    · exact O.pair_ne i (Sum.inr_injective h)
  noncrossing := by
    rintro (i | i) (j | j) ⟨h₁, h₂, h₃⟩
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · simp only [boundaryPosition_inr, Sum.elim_inr] at h₁ h₂ h₃
      have hi := i.isLt
      have hj := j.isLt
      have hi' := (O.pair i).isLt
      have hj' := (O.pair j).isLt
      have h := O.noncrossing (O.pair j) (O.pair i) (Fin.lt_def.2 (by omega))
      rw [O.pair_pair, O.pair_pair] at h
      have := Fin.lt_def.1 (h (Fin.lt_def.2 (by omega)))
      omega

/-- **The two definitions are equivalent**: the loops are the circles and the arcs correspond. -/
def equiv : Smoothing k ≃ Canon.BarNatan.Smoothing k where
  toFun O := { Circle := O.Loop, matching := matching O }
  invFun S :=
    { pair := S.arc
      pair_pair := S.arc_arc
      pair_ne := S.arc_ne
      noncrossing := fun i j h₁ h₂ =>
        (not_lt.1 (S.noncrossing i j h₁ h₂)).lt_of_ne fun h => h₁.ne (S.arc.injective h.symm)
      Loop := S.Circle }
  left_inv _ := rfl
  right_inv S := by
    obtain ⟨C, M⟩ := S
    refine congrArg (fun M' => ({ Circle := C, matching := M' } : Canon.BarNatan.Smoothing k))
      (Canon.PlanarMatching.ext (funext ?_))
    rintro (i | i)
    · exact i.elim0
    · exact Canon.BarNatan.Smoothing.inr_otherEnd M i

/-- The arcs correspond. -/
theorem arc_equiv (O : Smoothing k) (i : Fin k) : (equiv O).arc i = O.pair i :=
  rfl

/-- Without ends this is the map of smoothings along which the cobordisms are compared. -/
theorem equiv_eq_otherSmoothing (O : Smoothing 0) : equiv O = otherSmoothing O := by
  refine congrArg (fun M => ({ Circle := O.Loop, matching := M } : Canon.BarNatan.Smoothing 0)) ?_
  exact Canon.PlanarMatching.ext (funext fun x => x.elim (fun i => i.elim0) fun i => i.elim0)

end SharedLemmasB.Smoothings
