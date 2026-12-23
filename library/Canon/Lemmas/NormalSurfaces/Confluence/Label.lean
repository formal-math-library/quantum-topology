/-
The final states of the reductions at the two ends of a sweep.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Flip
import Canon.Lemmas.NormalSurfaces.Confluence.SingleLink
import Canon.Lemmas.NormalSurfaces.Pattern.NoShort
import Canon.Lemmas.NormalSurfaces.Pattern.PillowFlags
import Canon.Lemmas.NormalSurfaces.Pattern.SphereCoordinates

/-!
# The empty state and a single link

A state without coloured points has weight zero and no reduction.  When the normal spheres are
the link of the only vertex, a closed open spherical state with two switches on an edge is a
single link: it has one component, and its weight is not zero.
-/

open NormalSurface TetrahedralGluing Metric

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- A state without coloured points has no weight. -/
theorem weight_eq_zero_of_pts_eq_empty (h : ∀ t, Q.pts t = ∅) : Q.weight = 0 := by
  have : IsEmpty Q.Crossing :=
    ⟨fun φ => (Set.eq_empty_iff_forall_notMem.1 (h φ.tetrahedron)) _ φ.near_mem⟩
  exact Nat.card_eq_zero.2 (Or.inl inferInstance)

/-- A state without weight has no reduction. -/
theorem not_reduction_of_weight_eq_zero [Finite τ] (h : Q.weight = 0) : ¬Q.Reduction R :=
  fun hr => absurd hr.weight_lt (h ▸ Nat.not_lt_zero _)

/-- A state with a component has weight. -/
theorem weight_ne_zero_of_numComponents [Finite τ] (h : Q.numComponents ≠ 0) : Q.weight ≠ 0 := by
  obtain ⟨⟨c⟩, -⟩ := Nat.card_ne_zero.1 h
  obtain ⟨φ, -⟩ := Quotient.exists_rep c
  exact Nat.card_ne_zero.2 ⟨⟨φ⟩, inferInstance⟩

/-- Without flips and bigons there is no reduction. -/
theorem not_reduction_of_not_flip (hc : Q.IsClosed) (ho : Q.IsOpen) (hf : ∀ S, ¬Q.Flip S) :
    ¬Q.Reduction R := by
  rintro ⟨Q', rfl | h, hb⟩
  · exact forall_not_step_iff.2 ⟨hc, ho⟩ R hb.step
  · exact hf Q' h

/-- **A state with one component that is closed and open has no flip.** -/
theorem not_flip_of_numComponents_eq_one [Finite τ] (hc : Q.IsClosed) (ho : Q.IsOpen)
    (h1 : Q.numComponents = 1) : ¬Q.Flip R := by
  intro hfl
  obtain ⟨f, p, r, hband, hh⟩ := hfl.exists_band
  obtain ⟨φ, hφ, hne⟩ := exists_endPermOf_ne_of_band hband hfl.pts_eq
  refine not_joinable_of_numComponents_eq_one hc ho h1 ?_ (fun e => ?_) hne
    (hh.joinable_endPermOf (h := hfl.pts_eq) hfl.left hband hφ)
  · exact congrArg Prod.snd (Crossing.faceSlot_endFlip (crossingCongr hfl.pts_eq φ))
  · have := sign_endPermOf hfl.pts_eq φ
    rw [e] at this
    cases hs : φ.sign <;> simp [hs] at this

/-- A state with one component that is closed and open has no reduction. -/
theorem not_reduction_of_numComponents_eq_one [Finite τ] (hc : Q.IsClosed) (ho : Q.IsOpen)
    (h1 : Q.numComponents = 1) : ¬Q.Reduction R :=
  not_reduction_of_not_flip hc ho fun _ => not_flip_of_numComponents_eq_one hc ho h1

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {Q : State g N}
  (hrev : g.HasNoReversedEdge)
  (hN : ∀ S : Set g.space, g.IsNormalSurface S →
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
  {v : g.space} (hv : ∀ t a, g.vertex t a = v)

include hrev hN hv in
/-- **A closed open spherical state with two switches on an edge is a single link.** -/
theorem numComponents_eq_one (hc : Q.IsClosed) (ho : Q.IsOpen) (hs : Q.IsSpherical) {t : Fin n}
    {p q : Fin 4} (hpq : p ≠ q) (h : Q.switchCount t p q = 2) : Q.numComponents = 1 := by
  rw [switchCount_eq_two_mul_numComponents hc ho hrev hs hN hv hpq] at h
  omega

end NormalSurfaces.State
