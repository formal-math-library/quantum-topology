import Canon.Vassiliev.Symbol
import Canon.Lemmas.Jacobi.ConvInverseChord
import Canon.Lemmas.Vassiliev.CubeProduct
import Canon.Lemmas.Vassiliev.PositiveFace
import Canon.Lemmas.RingTheory.PowerSeries.InverseCoeff

/-!
# The symbol of the inverse of a power series invariant

Let `A` be a power series invariant of knots whose coefficient of `hⁿ` is a Vassiliev invariant
of order at most `n`, with symbol the linear functional `W` on the space of closed diagrams, and
let `MM` be an invariant with `MM * A = 1`. Then `MM` has a symbol: the inverse of `W` for the
convolution product of functionals on the space of closed diagrams.

The coefficient of `hⁿ` in `MM` is a polynomial in the coefficients of `A`; its alternating sum
over a positive resolution of a singular knot with `n` double points is computed by the Leibniz
rule on the cube, and the faces of the resolution are positive resolutions of the singular knots
in which some of the double points are resolved, whose chord diagrams are the diagrams of the
remaining chords.
-/

open scoped Manifold

namespace Vassiliev

open Knot Jacobi

variable {R : Type*} [CommRing R]

/-- The alternating sum over a face of a finite sum of functions on the cube is the sum of
their alternating sums. -/
theorem Cube.faceSum_finsetSum {ι : Type*} [DecidableEq ι] {A : Type*} [AddCommGroup A]
    {α : Type*} (u : Finset α) (f : α → (ι → Bool) → A) (s : Finset ι) (ε : ι → Bool) :
    Cube.faceSum (fun η => ∑ a ∈ u, f a η) s ε = ∑ a ∈ u, Cube.faceSum (f a) s ε := by
  unfold Cube.faceSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.smul_sum

/-- A linear functional on the space of closed diagrams with value `1` on the empty diagram
takes the value `1` on the chord diagram without chords. -/
theorem apply_ofChordDiagram_ofEndpoints_zero (W : ClosedSpace R →ₗ[R] R)
    (hW : ∀ D : TangleDiagram Unit, Fintype.card D.V + Fintype.card D.L = 0 →
      W (TangleSpace.of R _ D) = 1)
    (e : Fin 0 → Bool → Fin 1 × ℝ) :
    W (TangleSpace.of R _ (ofChordDiagram (ChordDiagram.ofEndpoints e))) = 1 := by
  rw [ofChordDiagram_ofEndpoints]
  refine hW _ ?_
  change Fintype.card (Fin 0) + Fintype.card (Fin 0 × Bool) = 0
  simp

/-- If `MM * A = 1`, the constant coefficient of `A` is `1` and the coefficient of `hⁿ` in `A`
is a Vassiliev invariant of order at most `n` for every `n`, then so is the coefficient of `hⁿ`
in `MM`. -/
theorem isVassilievOfOrderLE_coeff_of_mul_eq_one
    (A MM : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries R)
    (hA0 : ∀ L, PowerSeries.constantCoeff (A L) = 1)
    (hV : ∀ n, Link.IsVassilievOfOrderLE n fun K => PowerSeries.coeff n (A K))
    (hMM : ∀ K, MM K * A K = 1) (n : ℕ) :
    Link.IsVassilievOfOrderLE n fun K => PowerSeries.coeff n (MM K) := by
  refine ⟨fun L L' h => ?_, fun k K T hk hres => ?_⟩
  · have hAA : A L = A L' := PowerSeries.ext fun m => (hV m).1 L L' h
    have hM : MM L = MM L' := left_inv_eq_right_inv (hMM L) (by rw [hAA, mul_comm, hMM L'])
    exact congrArg (PowerSeries.coeff n) hM
  · set f : ℕ → (Fin k → Bool) → R := fun p η => PowerSeries.coeff p (1 - A (T η)) with hf
    have hord : ∀ (p : ℕ) (t : Finset (Fin k)), p < t.card →
        ∀ ε, Cube.faceSum (f p) t ε = 0 := by
      intro p t hpt ε
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      have hfsub : f p = (fun _ => PowerSeries.coeff p (1 : PowerSeries R)) -
          fun η => PowerSeries.coeff p (A (T η)) := by
        funext η
        simp only [hf, map_sub, Pi.sub_apply]
      rw [hfsub, Cube.faceSum_sub, Cube.faceSum_const _ hne, zero_sub, neg_eq_zero]
      obtain ⟨s', hs't, hs'⟩ := Finset.exists_subset_card_eq (show p + 1 ≤ t.card by omega)
      exact Cube.faceSum_eq_zero_of_subset hs't
        (fun ε' => (hV p).faceSum_eq_zero hres hs' ε') ε
    have hcoeff : ∀ η, PowerSeries.coeff n (MM (T η)) =
        ∑ j ∈ Finset.range (n + 1), ∑ d ∈ Finset.Nat.antidiagonalTuple j n,
          ∏ i : Fin j, f (d i) η := fun η =>
      PowerSeries.coeff_eq_sum_prod_coeff_one_sub (hMM (T η)) (hA0 (T η)) n
    have hsum : ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        PowerSeries.coeff n (MM (T ε)) =
        Cube.faceSum (fun η => PowerSeries.coeff n (MM (T η))) Finset.univ fun _ => true := by
      rw [Cube.faceSum_univ]
      rfl
    rw [hsum]
    simp only [hcoeff]
    rw [Cube.faceSum_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Cube.faceSum_finsetSum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.Nat.mem_antidiagonalTuple] at hd
    exact Cube.faceSum_prod_eq_zero (fun i => f (d i)) d (fun i t ht ε => hord (d i) t ht ε)
      Finset.univ (by rw [hd, Finset.card_univ, Fintype.card_fin]; exact hk) _

/-- **The symbol of the inverse.** Let `A` and `MM` be power series invariants of knots in `ℝ³`
with `MM * A = 1`, the coefficient of `hⁿ` in `A` being a Vassiliev invariant of order at most
`n` for every `n`, and let the linear functional `W` on the space of closed diagrams, with value
`1` on the empty diagram, be the symbol of `A`: on every chord diagram `D` of order `n` it takes
the value at `D` of the symbol of the coefficient of `hⁿ` in `A`. Then the inverse of `W` for
the convolution product is the symbol of `MM` in the same sense. -/
theorem isSymbolAt_convInverse
    (A MM : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries R)
    (W : ClosedSpace R →ₗ[R] R)
    (hW : ∀ D : TangleDiagram Unit, Fintype.card D.V + Fintype.card D.L = 0 →
      W (TangleSpace.of R _ D) = 1)
    (hA : ∀ D : ChordDiagram.OnCircles 1,
      IsSymbolAt (fun K => PowerSeries.coeff D.order (A K)) D
        (W (TangleSpace.of R _ (ofChordDiagram D))))
    (hV : ∀ n, Link.IsVassilievOfOrderLE n fun K => PowerSeries.coeff n (A K))
    (hMM : ∀ K, MM K * A K = 1) (D : ChordDiagram.OnCircles 1) :
    IsSymbolAt (fun K => PowerSeries.coeff D.order (MM K)) D
      (convInverse W (TangleSpace.of R _ (ofChordDiagram D))) := by
  -- the constant coefficient of `A` is `1`
  have hA0 : ∀ L, PowerSeries.constantCoeff (A L) = 1 := by
    intro L
    have h0 := hA (ChordDiagram.ofEndpoints (fun j : Fin 0 => j.elim0 : Fin 0 → Bool → Fin 1 × ℝ))
    rw [ChordDiagram.order_ofEndpoints] at h0
    have h1 := apply_eq_of_isSymbolAt_of_isEmpty (fun K => PowerSeries.coeff 0 (A K)) _ _ h0 L
    rw [apply_ofChordDiagram_ofEndpoints_zero W hW] at h1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h1
  refine ⟨isVassilievOfOrderLE_coeff_of_mul_eq_one A MM hA0 hV hMM D.order,
    fun k K T hD hT => ?_⟩
  subst hD
  have hk : K.chordDiagram.order = k := MarkedSingularLink.order_chordDiagram K
  simp only [hk]
  have hres : K.IsUnsignedResolution T := by
    obtain ⟨F, hF, -, hTF⟩ := hT
    exact ⟨F, hF, hTF⟩
  -- the coefficients of `1 - A` on the cube: orders and top symbols
  set f : ℕ → (Fin k → Bool) → R := fun p η => PowerSeries.coeff p (1 - A (T η)) with hf
  set σ : Finset (Fin k) → R := fun t => (if t.card = 0 then 1 else 0) -
    W (TangleSpace.of R _
      (ofChordDiagram (ChordDiagram.ofEndpoints (ChordDiagram.subEndpoints K.chordEnds t))))
    with hσ
  have hfsub : ∀ p, f p = (fun _ => PowerSeries.coeff p (1 : PowerSeries R)) -
      fun η => PowerSeries.coeff p (A (T η)) := by
    intro p
    funext η
    simp only [hf, map_sub, Pi.sub_apply]
  have hord : ∀ (p : ℕ) (t : Finset (Fin k)), p < t.card → ∀ ε, Cube.faceSum (f p) t ε = 0 := by
    intro p t hpt ε
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    rw [hfsub, Cube.faceSum_sub, Cube.faceSum_const _ hne, zero_sub, neg_eq_zero]
    obtain ⟨s', hs't, hs'⟩ := Finset.exists_subset_card_eq (show p + 1 ≤ t.card by omega)
    exact Cube.faceSum_eq_zero_of_subset hs't
      (fun ε' => (hV p).faceSum_eq_zero hres hs' ε') ε
  have htop : ∀ (p : ℕ) (t : Finset (Fin k)), t.card = p → ∀ ε, Cube.faceSum (f p) t ε = σ t := by
    intro p t hpt ε
    subst hpt
    have hr := hA (ChordDiagram.ofEndpoints (ChordDiagram.subEndpoints K.chordEnds t))
    rw [ChordDiagram.order_ofEndpoints] at hr
    have h1 := faceSum_eq_of_isSymbolAt hT (fun K => PowerSeries.coeff t.card (A K)) t _ hr ε
    rw [hfsub, Cube.faceSum_sub, h1, hσ]
    congr 1
    rcases t.eq_empty_or_nonempty with rfl | hne
    · rw [Cube.faceSum_empty]
      simp
    · rw [Cube.faceSum_const _ hne, if_neg]
      exact Finset.card_ne_zero.mpr hne
  -- the coefficient of `hᵏ` in `MM` through the coefficients of `1 - A`
  have hcoeff : ∀ η, PowerSeries.coeff k (MM (T η)) =
      ∑ j ∈ Finset.range (k + 1), ∑ d ∈ Finset.Nat.antidiagonalTuple j k,
        ∏ i : Fin j, f (d i) η := fun η =>
    PowerSeries.coeff_eq_sum_prod_coeff_one_sub (hMM (T η)) (hA0 (T η)) k
  have hsum : ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      PowerSeries.coeff k (MM (T ε)) =
      Cube.faceSum (fun η => PowerSeries.coeff k (MM (T η))) Finset.univ fun _ => true := by
    rw [Cube.faceSum_univ]
    rfl
  rw [hsum]
  simp only [hcoeff]
  rw [Cube.faceSum_finsetSum, MarkedSingularLink.chordDiagram_eq_ofEndpoints_chordEnds,
    convInverse_ofChordDiagram_ofEndpoints W hW _ K.chordEnds_injective]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cube.faceSum_finsetSum]
  have hstep : ∀ d ∈ Finset.Nat.antidiagonalTuple j k,
      Cube.faceSum (fun η => ∏ i : Fin j, f (d i) η) Finset.univ (fun _ => true) =
        ∑ c : Fin k → Fin j,
          if ∀ i, (Finset.univ.filter fun x => c x = i).card = d i then
            ∏ i, σ (Finset.univ.filter fun x => c x = i)
          else 0 := by
    intro d hd
    rw [Finset.Nat.mem_antidiagonalTuple] at hd
    exact Cube.faceSum_prod_eq_sum (fun i => f (d i)) d (fun _ => σ)
      (fun i t ht ε => hord (d i) t ht ε) (fun i t ht ε => htop (d i) t ht ε)
      (by rw [hd, Fintype.card_fin]) _
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single fun i => (Finset.univ.filter fun x => c x = i).card]
  · rw [if_pos fun _ => rfl]
  · intro d _ hd
    rw [if_neg]
    intro h
    exact hd (funext fun i => (h i).symm)
  · intro h
    exfalso
    refine h (Finset.Nat.mem_antidiagonalTuple.mpr ?_)
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm

end Vassiliev
