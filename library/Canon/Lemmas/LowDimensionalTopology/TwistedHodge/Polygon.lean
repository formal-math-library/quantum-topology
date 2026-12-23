/-
The polygon of the relator of a point of Teichmüller space as a closed chain of smooth edges.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Cone

/-!
# The polygon of the relator

Each letter of the relator gives the translate of a fixed path of its generator; an invariant
quantity summed with signs over the letters vanishes.

## Main results

* `LowDimensionalTopology.TwistedHodge.sum_letterSign_eq_zero`
* `LowDimensionalTopology.TwistedHodge.isEdge_relatorEdge`
* `LowDimensionalTopology.TwistedHodge.edgeIntegral_relatorEdge`
-/

open Complex Set MeasureTheory FlatConnection QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {g : ℕ}


/-- A path from `i` to a point of the half-plane, defined for all times. -/
def basePath (a : ℂ) (t : ℝ) : ℂ :=
  ((t * a.re : ℝ) : ℂ) + I * (Real.exp (t * Real.log a.im) : ℂ)

/-- The velocity of `basePath`. -/
def basePathDeriv (a : ℂ) (t : ℝ) : ℂ :=
  (a.re : ℂ) + I * ((Real.log a.im * Real.exp (t * Real.log a.im) : ℝ) : ℂ)

/-- The base path is an edge. -/
theorem isEdge_basePath (a : ℂ) : IsEdge (basePath a) (basePathDeriv a) where
  continuous_deriv := by unfold basePathDeriv; fun_prop
  hasDerivAt t := by
    have h1 : HasDerivAt (fun t : ℝ => ((t * a.re : ℝ) : ℂ)) ((1 * a.re : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).mul_const a.re).ofReal_comp
    have h2 := (((hasDerivAt_id t).mul_const (Real.log a.im)).exp.ofReal_comp).const_mul I
    refine (h1.add h2).congr_deriv ?_
    simp only [basePathDeriv, one_mul, id_eq]
    push_cast
    ring
  mem t := by
    show 0 < (basePath a t).im
    simp only [basePath, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul,
      zero_add]
    exact Real.exp_pos _

/-- The base path starts at `i`. -/
@[simp] theorem basePath_zero (a : ℂ) : basePath a 0 = I := by
  simp [basePath]

/-- The base path ends at the point. -/
theorem basePath_one {a : ℂ} (ha : a ∈ upperHalfPlaneSet) : basePath a 1 = a := by
  apply Complex.ext
  · simp [basePath, Real.exp_log (show 0 < a.im from ha)]
  · simp [basePath, Real.exp_log (show 0 < a.im from ha)]

/-- The translate of a path. -/
def movedPath (a : SL(2, ℝ)) (e : ℝ → ℂ) (t : ℝ) : ℂ :=
  moebius a (e t)

/-- The velocity of the translate of a path. -/
def movedPathDeriv (a : SL(2, ℝ)) (e e' : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (moebius a) (e t) * e' t

/-- The translate of an edge is an edge. -/
theorem IsEdge.moved {e e' : ℝ → ℂ} (he : IsEdge e e') (a : SL(2, ℝ)) :
    IsEdge (movedPath a e) (movedPathDeriv a e e') where
  continuous_deriv := (((differentiableOn_halfPlane_moebius a).analyticOnNhd
    isOpen_upperHalfPlaneSet).deriv.continuousOn.comp_continuous
      (continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt) he.mem).mul
    he.continuous_deriv
  hasDerivAt t :=
    (differentiableAt_moebius a (he.mem t)).hasDerivAt.comp t (he.hasDerivAt t)
  mem t := moebius_mem a (he.mem t)

/-- The reverse of an edge is an edge. -/
theorem IsEdge.reverse {e e' : ℝ → ℂ} (he : IsEdge e e') :
    IsEdge (fun t => e (1 - t)) (fun t => -e' (1 - t)) where
  continuous_deriv := (he.continuous_deriv.comp (continuous_const.sub continuous_id)).neg
  hasDerivAt t := ((he.hasDerivAt (1 - t)).scomp t ((hasDerivAt_id t).const_sub 1)).congr_deriv
    (by simp)
  mem t := he.mem (1 - t)

/-- The integral along the reverse of a path is the opposite one. -/
theorem edgeIntegral_reverse (q : ℂ → ℂ) (e e' : ℝ → ℂ) :
    edgeIntegral q (fun t => e (1 - t)) (fun t => -e' (1 - t)) = -edgeIntegral q e e' := by
  simp only [edgeIntegral, mul_neg, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t => q (e t) * e' t) 1]
  norm_num

/-- The integral of an invariant form along a translated path is the one along the path. -/
theorem edgeIntegral_moved {q : ℂ → ℂ} {a : SL(2, ℝ)}
    (hq : ∀ z ∈ upperHalfPlaneSet, deriv (moebius a) z * q (moebius a z) = q z) {e e' : ℝ → ℂ}
    (he : IsEdge e e') :
    edgeIntegral q (movedPath a e) (movedPathDeriv a e e') = edgeIntegral q e e' :=
  intervalIntegral.integral_congr fun t _ => by
    simp only [movedPath, movedPathDeriv]
    rw [← hq _ (he.mem t)]
    ring

/-- The sign of a letter. -/
def letterSign {A : Type*} [Neg A] (u : Fin g × Fin 2 → A) (y : (Fin g × Fin 2) × Bool) : A :=
  cond y.2 (u y.1) (-u y.1)

/-- **The relator has degree zero in every generator.** -/
theorem sum_letterSign_eq_zero {A : Type*} [AddCommGroup A] (u : Fin g × Fin 2 → A) :
    ∑ l : Fin (surfaceWord g).length, letterSign u ((surfaceWord g).get l) = 0 := by
  rw [Fin.sum_univ_def]
  show (List.map (letterSign u ∘ (surfaceWord g).get) _).sum = 0
  rw [← List.map_map, List.map_get_finRange]
  have : ∀ L : List (Fin g), ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        (letterSign u)).sum = 0 := fun L => by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero]
      simp [letterSign]
  exact this _

/-- The prefix of the relator, as an element of the surface group. -/
def relatorPrefix (g : ℕ) (j : ℕ) : RelatorGroup g :=
  PresentedGroup.mk _ (FreeGroup.mk ((surfaceWord g).take j))

/-- The translation of the path of the letter `l`. -/
def letterShift (g : ℕ) (l : Fin (surfaceWord g).length) : RelatorGroup g :=
  cond ((surfaceWord g).get l).2 (relatorPrefix g l)
    (relatorPrefix g l * (PresentedGroup.of ((surfaceWord g).get l).1)⁻¹)

/-- The empty prefix. -/
theorem relatorPrefix_zero : relatorPrefix g 0 = 1 :=
  map_one _

/-- The whole relator. -/
theorem relatorPrefix_length : relatorPrefix g (surfaceWord g).length = 1 := by
  rw [relatorPrefix, List.take_length]
  exact PresentedGroup.one_of_mem (mem_singleton _)

/-- One more letter. -/
theorem relatorPrefix_succ (l : Fin (surfaceWord g).length) :
    relatorPrefix g (l + 1) = cond ((surfaceWord g).get l).2
      (relatorPrefix g l * PresentedGroup.of ((surfaceWord g).get l).1)
      (relatorPrefix g l * (PresentedGroup.of ((surfaceWord g).get l).1)⁻¹) := by
  rw [relatorPrefix, List.take_succ_eq_append_getElem l.2, ← FreeGroup.mul_mk, map_mul]
  rw [List.get_eq_getElem]
  obtain ⟨x, s⟩ := (surfaceWord g)[(l : ℕ)]
  cases s
  · simp only [cond_false, relatorPrefix, PresentedGroup.of, ← map_inv]
    rfl
  · rfl

variable (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ι : (RelatorGroup g) →* SL(2, ℝ))

/-- The fixed path of a generator, moved to the place of a letter. -/
def forwardEdge (l : Fin (surfaceWord g).length) : ℝ → ℂ :=
  movedPath (ι (letterShift g l))
    (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) I))

/-- The velocity of `forwardEdge`. -/
def forwardEdgeDeriv (l : Fin (surfaceWord g).length) : ℝ → ℂ :=
  movedPathDeriv (ι (letterShift g l))
    (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) I))
    (basePathDeriv (moebius (markedGenerator h ((surfaceWord g).get l).1) I))

/-- The edge of the polygon at a letter. -/
def relatorEdge (l : Fin (surfaceWord g).length) (t : ℝ) : ℂ :=
  cond ((surfaceWord g).get l).2 (forwardEdge h ι l t) (forwardEdge h ι l (1 - t))

/-- The velocity of `relatorEdge`. -/
def relatorEdgeDeriv (l : Fin (surfaceWord g).length) (t : ℝ) : ℂ :=
  cond ((surfaceWord g).get l).2 (forwardEdgeDeriv h ι l t) (-forwardEdgeDeriv h ι l (1 - t))

/-- The corner of the polygon. -/
def relatorCorner (j : ℕ) : ℂ :=
  moebius (ι (relatorPrefix g j)) I

/-- The edges are edges. -/
theorem isEdge_relatorEdge (l : Fin (surfaceWord g).length) :
    IsEdge (relatorEdge h ι l) (relatorEdgeDeriv h ι l) := by
  have h1 : IsEdge (forwardEdge h ι l) (forwardEdgeDeriv h ι l) := (isEdge_basePath _).moved _
  have h2 := h1.reverse
  unfold relatorEdge relatorEdgeDeriv
  cases ((surfaceWord g).get l).2
  · exact h2
  · exact h1

variable {h ι}

/-- The integral along an edge is that along the forward path, with the sign of the letter. -/
theorem edgeIntegral_relatorEdge (q : ℂ → ℂ) (l : Fin (surfaceWord g).length) :
    edgeIntegral q (relatorEdge h ι l) (relatorEdgeDeriv h ι l) =
      cond ((surfaceWord g).get l).2
        (edgeIntegral q (forwardEdge h ι l) (forwardEdgeDeriv h ι l))
        (-edgeIntegral q (forwardEdge h ι l) (forwardEdgeDeriv h ι l)) := by
  unfold relatorEdge relatorEdgeDeriv
  cases ((surfaceWord g).get l).2
  · simp only [cond_false]
    exact edgeIntegral_reverse _ _ _
  · rfl

/-- The ends of the forward path and of the edge. -/
theorem forwardEdge_ends (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (l : Fin (surfaceWord g).length) :
    forwardEdge h ι l 0 = cond ((surfaceWord g).get l).2 (relatorCorner ι l)
        (relatorCorner ι (l + 1)) ∧
      forwardEdge h ι l 1 = cond ((surfaceWord g).get l).2 (relatorCorner ι (l + 1))
        (relatorCorner ι l) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hend : ∀ a, movedPath a (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) I))
      1 = moebius (a * markedGenerator h ((surfaceWord g).get l).1) I := fun a => by
    rw [movedPath, basePath_one (moebius_mem _ hI), moebius_mul _ _ hI]
  simp only [forwardEdge, hend, relatorCorner, relatorPrefix_succ, letterShift]
  simp only [movedPath, basePath_zero]
  cases ((surfaceWord g).get l).2 <;>
    simp only [cond_false, cond_true, map_mul, map_inv, hι, inv_mul_cancel_right, and_self]

/-- The ends of the edge are the successive corners. -/
theorem relatorEdge_ends (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (l : Fin (surfaceWord g).length) :
    relatorEdge h ι l 0 = relatorCorner ι l ∧ relatorEdge h ι l 1 = relatorCorner ι (l + 1) := by
  obtain ⟨h0, h1⟩ := forwardEdge_ends hι l
  revert h0 h1
  unfold relatorEdge
  cases ((surfaceWord g).get l).2 <;> intro h0 h1
  · simp only [cond_false, sub_zero, sub_self] at h0 h1 ⊢
    exact ⟨h1, h0⟩
  · exact ⟨h0, h1⟩

/-- A function of the corners telescopes to zero. -/
theorem sum_relatorCorner_sub {A : Type*} [AddCommGroup A] (R : ℂ → A) :
    ∑ l : Fin (surfaceWord g).length,
      (R (relatorCorner ι l) - R (relatorCorner ι (l + 1))) = 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => R (relatorCorner ι j) - R (relatorCorner ι (j + 1))) (surfaceWord g).length,
    Finset.sum_range_sub' (fun j => R (relatorCorner ι j)), relatorCorner, relatorCorner,
    relatorPrefix_zero, relatorPrefix_length, sub_self]

/-- **Invariant forms have integral zero round the polygon.** -/
theorem sum_relatorEdge_closed (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    {q : ℂ → ℂ}
    (hq : ∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z * q (moebius (ι γ) z) = q z) :
    ∑ l, (edgeIntegral q (relatorEdge h ι l) (relatorEdgeDeriv h ι l) +
      rayIntegral I q (relatorEdge h ι l 0) - rayIntegral I q (relatorEdge h ι l 1)) = 0 := by
  simp only [(relatorEdge_ends hι _).1, (relatorEdge_ends hι _).2, add_sub_assoc,
    Finset.sum_add_distrib, sum_relatorCorner_sub, add_zero]
  rw [← sum_letterSign_eq_zero fun x =>
    edgeIntegral q (basePath (moebius (markedGenerator h x) I))
      (basePathDeriv (moebius (markedGenerator h x) I))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [edgeIntegral_relatorEdge, forwardEdge, forwardEdgeDeriv,
    edgeIntegral_moved (hq _) (isEdge_basePath _)]
  rfl

end LowDimensionalTopology.TwistedHodge
