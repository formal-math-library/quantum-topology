/-
The exchange of two copies of the plug while the frames and the boxes move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReframedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedBox

/-!
# The exchange of two copies of the plug for moving frames

The metrics and the frames over both copies of the plug move, for example over a disc. The own
fields are turned by the direction of the field in the moving frames. The complex structures which
exchange both copies, and their commutators with the equations, are continuous. The same is true if
the boxes move in which the fields are exchanged.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.contMDiff_exchangeUnit_frames`: the moving directions.
* `SeibergWitten.HeegaardPlug.AlignedField.isMoving_boxSide`: the sides move smoothly.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_forall_isExchange_of_frame`: **the exchange.**
-/

open Manifold Metric FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set
open scoped ContDiff Matrix Quaternion Real

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}

section Sides

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {G : U → ExactField o}
  (hG : ContMDiff (𝓘(ℝ, U).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : U × M =>
    N.exchangeUnit (G p.1).field p.2)
  {f : U → Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ}
  (hf : ∀ j, ContDiff ℝ ∞ fun x : U × EuclideanSpace ℝ (Fin 3) => f x.1 j x.2) {r : ℝ} (hr : r < B)
  (h0 : ∀ u j, ∀ p ∉ ball 0 r, f u j p = 0)
include hG hf hr h0

/-- **The sides move smoothly** if their boxes and the directions do. -/
theorem isMoving_boxSide (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (τ : ℝ)
    (A' φ' : ℝ → ℝ → M → ℍ[ℝ]) :
    ExchangeSide.IsMoving fun u => N.boxSide s m τ (G u) (f u) A' φ' where
  handle_eq _ _ := rfl
  unit_eq _ _ := rfl
  cosine₁_eq _ _ := rfl
  sine₁_eq _ _ := rfl
  contMDiff_cosine := contMDiff_const.mul (Real.contDiff_cos.comp_contMDiff
    (contMDiff_const.mul (contMDiff_const.sub (N.contMDiff_coreFunction_family hf hr h0))))
  contMDiff_sine := contMDiff_const.mul (Real.contDiff_sin.comp_contMDiff
    (contMDiff_const.mul (contMDiff_const.sub (N.contMDiff_coreFunction_family hf hr h0))))
  contMDiff_unitField := hG

end Sides

variable [CompactSpace M] [ConnectedSpace M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [ConnectedSpace M] in
/-- The field `N` is smooth in moving frames. -/
theorem contMDiff_field_inFrame {Q : DataPath M V} {G : V → ExactField o}
    (hG : ∀ z, (G z).form = N.form) (hGQ : ∀ z, Q.frame z = fun k y => -(G z).frame k y) :
    ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × M => (G p.1).field p.2 := by
  have h0 (z : V) (k : Fin 3) (y : M) : Q.frame z k y = -(G z).frame k y := congrFun₂ (hGQ z) k y
  have h1 (z : V) (k : Fin 3) (y : M) : (G z).frame k y =
      ∑ j, frameMatrix (Q.isLocalFrameOn 0) (Q.frame z) y k j • (G 0).frame j y := by
    have h2 := sum_frameMatrix_smul (Q.isLocalFrameOn 0) (Q.frame z) k y
    simp only [h0, smul_neg, Finset.sum_neg_distrib, neg_inj] at h2
    exact h2.symm
  have h2 (p : V × M) (k : Fin 3) : (G p.1).field p.2 k =
      (frameMatrix (Q.isLocalFrameOn 0) (Q.frame p.1) p.2 (k + 1) ⨯₃
        frameMatrix (Q.isLocalFrameOn 0) (Q.frame p.1) p.2 (k + 2)) ⬝ᵥ (G 0).field p.2 := by
    rw [(G p.1).field_apply, h1, h1, hG, ← hG 0, (G 0).extDeriv_apply, dotProduct_comm]
  refine contMDiff_pi_space.2 fun k => ContMDiff.congr ?_ (h2 · k)
  have h3 (i : Fin 3) := (contMDiff_pi_space.1 (G 0).contMDiff i).comp
    (contMDiff_snd (I := 𝓘(ℝ, V)) (M := V))
  have h4 (i j : Fin 3) := ((Q.contMDiff_frame (k + 1) i).mul (Q.contMDiff_frame (k + 2) j)).sub
    ((Q.contMDiff_frame (k + 1) j).mul (Q.contMDiff_frame (k + 2) i))
  simp only [cross_apply, dotProduct, Fin.sum_univ_three]
  exact (((h4 1 2).mul (h3 0)).add ((h4 2 0).mul (h3 1))).add ((h4 0 1).mul (h3 2))

omit [CompactSpace M] [ConnectedSpace M] in
/-- The directions of moving fields are smooth, if their zeros are those of `N`. -/
theorem contMDiff_exchangeUnit_prod (hB : 1 / 10 < B) (hH : H.core < B)
    {v : V → M → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × M => v p.1 p.2)
    (h0 : ∀ z x, v z x = 0 → N.field x = 0) :
    ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × M =>
      N.exchangeUnit (v p.1) p.2 := by
  intro p
  by_cases hx : v p.1 p.2 = 0
  · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    have h1 := notMem_tsupport_iff_eventuallyEq.1
      (notMem_tsupport_zeroCutoff (by linarith) hH (h0 _ _ hx))
    filter_upwards [continuous_snd.continuousAt.eventually h1] with q hq
    rw [exchangeUnit, hq, Pi.zero_apply, zero_div, zero_smul]
  · have h1 : 0 < v p.1 p.2 ⬝ᵥ v p.1 p.2 := Matrix.dotProduct_self_star_pos_iff.2 hx
    have h2 : ContDiff ℝ ∞ fun w : Fin 3 → ℝ => w ⬝ᵥ w :=
      .sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)
    have h3 : ContMDiffAt (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
        (fun p : V × M => √(v p.1 p.2 ⬝ᵥ v p.1 p.2)) p :=
      ContMDiffAt.comp (g := fun w : Fin 3 → ℝ => √(w ⬝ᵥ w)) p
        (h2.contDiffAt.sqrt h1.ne').contMDiffAt (hv p)
    exact (((contMDiff_zeroCutoff hB).comp contMDiff_snd p).div₀ h3 (Real.sqrt_pos.2 h1).ne').smul
      (hv p)

omit [ConnectedSpace M] in
/-- **The directions of the field `N`** in moving frames. -/
theorem contMDiff_exchangeUnit_frames (hB : 1 / 10 < B) (hH : H.core < B) {Q : DataPath M V}
    {G : V → ExactField o} (hG : ∀ z, (G z).form = N.form)
    (hGQ : ∀ z, Q.frame z = fun k y => -(G z).frame k y) :
    ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × M =>
      N.exchangeUnit (G p.1).field p.2 :=
  contMDiff_exchangeUnit_prod hB hH (v := fun z => (G z).field) (contMDiff_field_inFrame hG hGQ)
    fun z x => (ExactField.field_eq_zero_iff (by rw [hG])).1

/-- **The exchange for moving frames**, with one family of complex structures. -/
theorem exists_forall_isExchange_of_frame (hr : s.right + s.room < B) (hH : H.core < B)
    {Z : StripSize g} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {Q Q' : DataPath M V}
    {G G' : V → ExactField o} (hG : ∀ z, (G z).form = N.form) (hG' : ∀ z, (G' z).form = N.form)
    (hGQ : ∀ z, Q.frame z = fun k y => -(G z).frame k y)
    (hGQ' : ∀ z, Q'.frame z = fun k y => -(G' z).frame k y) {W : Type*} [TopologicalSpace W]
    [Nonempty W] {z : W → V} (hz : Continuous z) (t : V)
    (h : ∀ w, ExchangeSide.AreSides (Q.datum (z w)) (Q'.datum (z w)) Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e))
        (N.exchangeSide s m (-1) (G (z w)) 0 0) (N.exchangeSide s m 1 (G' (z w)) 0 0))
    {β : ∀ w, (Q.datum (z w)).ZeroTerm} {β' : ∀ w, (Q'.datum (z w)).ZeroTerm}
    (hβ : Continuous fun w => (Q.sliceChange (z w) t).arrowCongr (Q.sliceChange (z w) t) (β w))
    (hβ' : Continuous fun w => (Q'.sliceChange (z w) t).arrowCongr (Q'.sliceChange (z w) t) (β' w))
    (hi : ∀ w, ((Q.datum (z w)).line (.const ℝ (β w))).IsInvertible)
    (hi' : ∀ w, ((Q'.datum (z w)).line (.const ℝ (β' w))).IsInvertible) :
    ∃ J C, AreCopiesStructures (fun w => Q.sliceChange (z w) t) (fun w => Q'.sliceChange (z w) t)
      Z.green (fun w => -(Q.datum (z w)).green (β w)) Z.green
        (fun w => -(Q'.datum (z w)).green (β' w)) J C ∧
      ∀ w, N.IsExchange s Z (G (z w)) (G' (z w)) m (β w) (β' w) (J w) (C w) := by
  have h1 : 1 / 10 < B := by linarith [s.right_pos, s.nine_le_room]
  have h2 (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∉ ball 0 (s.right + s.room)) :
      s.exchangeBox p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (s.tsupport_exchangeBox_subset h)
  have h3 {G : V → ExactField o} (hG : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : V × M => N.exchangeUnit (G p.1).field p.2) (τ : ℝ) :
      ExchangeSide.IsMoving fun z => N.exchangeSide s m τ (G z) 0 0 :=
    isMoving_boxSide hG (f := fun _ _ => s.exchangeBox)
      (fun _ => s.contDiff_exchangeBox.comp contDiff_snd) hr (fun _ => h2) m τ 0 0
  exact (ExchangeSide.exists_areCopiesStructures_of_isMoving Q Q' hz t
    (h3 (contMDiff_exchangeUnit_frames h1 hH hG hGQ) (-1))
    (h3 (contMDiff_exchangeUnit_frames h1 hH hG' hGQ') 1) h hβ hβ' hi hi').elim fun C hC =>
      ⟨fun w => (h w).exchange, C, hC, fun w => ⟨h w, rfl, hC.isCopiesStructure w⟩⟩

end SeibergWitten.HeegaardPlug.AlignedField
