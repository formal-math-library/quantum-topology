/-
The tensor product of framed tangles: the framed tangle without components is a unit, the
vertical strands on a concatenated word are a tensor product of the vertical strands on the two
words, and the tensor product is associative; all three in the form in which they pass to
classes of framed tangles.
-/
import Canon.Lemmas.Tangle.FramedTensorIsotopy
import Canon.Lemmas.Tangle.FramedProductFreeIsotopy
import Canon.Lemmas.Tangle.FramingPairs
import Canon.Lemmas.Tangle.TensorUnit

/-!
# Units and associativity of the tensor product of framed tangles

* `FramedTangleB.exists_isotopic_of_image_add`: a framed tangle whose oriented image and framing
  are those of a second framed tangle moved sideways is isotopic to a framed tangle with the
  box, the oriented image and the framing of the second; the isotopy rescales the width.  With
  the framed tangle without components on one side this is the unit law of the tensor product.
* `FramedTangleB.isTensor_strands`: the vertical strands on `u ++ v` are a tensor product of the
  vertical strands on `u` and on `v`, for non-empty words.
* `FramedTangleB.IsTensor.assoc`: the two ways of placing three framed tangles side by side give
  the same box, oriented image and framing.
-/

open Set Filter Topology

namespace FramedTangleB

variable {a c a' c' : ℕ}

/-- The framed tangle without components has no framing vectors. -/
theorem framing_strands_nil : (strands []).framing = ∅ := by
  ext q
  simp only [framing, mem_union, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_or]
  exact ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨j, _⟩ => j.elim0⟩

/-- A framed tangle `P` whose oriented image and framing are those of the framed tangle `T`
moved sideways by `s`, in a box of the same height, is isotopic to a framed tangle in the box
of `T` with the oriented image and the framing of `T`, if some increasing diffeomorphism `φ` of
the line that fixes `0` carries the width of `P` to that of `T` and moves the points back by
`s` near the places of the points of `P`: the rescaling of the widths by `φ` does this.  The
numbers of components of `P` and `T` are not assumed to agree. -/
theorem exists_isotopic_of_image_add {P : FramedTangleB a' c'} {T : FramedTangleB a c} {s : ℝ}
    {φ : ℝ → ℝ} (hφ : TangleB.IsIncrDiffeo φ) (hφ0 : φ 0 = 0) (hφw : φ P.width = T.width)
    (hh : P.height = T.height)
    (hoc : P.orientedCarrier =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (s, 0, 0), q.2)) '' T.orientedCarrier)
    (hfr : P.framing =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (s, 0, 0), q.2)) '' T.framing)
    (hφs : ∀ p ∈ T.carrier, ∀ᶠ x in 𝓝 (p.1 + s), φ x = x - s) :
    ∃ Q : FramedTangleB a' c', P.IsotopicB Q ∧ Q.width = T.width ∧ Q.height = T.height ∧
      Q.orientedCarrier = T.orientedCarrier ∧ Q.framing = T.framing := by
  have key : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ T.carrier →
      ((φ (q.1 + (s, 0, 0)).1, (q.1 + (s, 0, 0)).2.1, (q.1 + (s, 0, 0)).2.2),
        (deriv φ (q.1 + (s, 0, 0)).1 * q.2.1, q.2.2.1,
          deriv (fun z : ℝ => z) (q.1 + (s, 0, 0)).2.2 * q.2.2.2)) = q := by
    intro q hq
    have hev : φ =ᶠ[𝓝 (q.1.1 + s)] fun x => x - s := hφs q.1 hq
    have h1 : φ (q.1.1 + s) = q.1.1 := by rw [hev.self_of_nhds]; ring
    have h2 : deriv φ (q.1.1 + s) = 1 := by
      rw [hev.deriv_eq]
      exact ((hasDerivAt_id _).sub_const s).deriv
    have h3 : deriv (fun z : ℝ => z) (q.1 + (s, 0, 0)).2.2 = 1 := (hasDerivAt_id _).deriv
    have e1 : (q.1 + (s, 0, 0)).1 = q.1.1 + s := rfl
    have e2 : (q.1 + (s, 0, 0)).2.1 = q.1.2.1 := add_zero _
    have e3 : (q.1 + (s, 0, 0)).2.2 = q.1.2.2 := add_zero _
    rw [h3, e1, e2, e3, h1, h2, one_mul, one_mul]
  refine ⟨P.rescale φ (fun z => z) hφ TangleB.isIncrDiffeo_id hφ0 rfl,
    P.isotopic_rescale hφ TangleB.isIncrDiffeo_id hφ0 rfl, hφw, hh, ?_, ?_⟩
  · show (P.toTangleB.rescale φ (fun z => z) hφ TangleB.isIncrDiffeo_id hφ0 rfl).orientedCarrier =
      T.orientedCarrier
    rw [TangleB.orientedCarrier_rescale, hoc, image_image]
    refine (image_congr fun q hq => key q ?_).trans (image_id _)
    rw [← T.image_fst_orientedCarrier]
    exact ⟨q, hq, rfl⟩
  · rw [framing_rescale, hfr, image_image]
    exact (image_congr fun q hq => key q (T.fst_mem_carrier_of_mem_framing hq)).trans
      (image_id _)

/-- A tensor product of a framed tangle from `u` to `v` and a framed tangle from `w` to `z`
goes from `u ++ w` to `v ++ z`. -/
theorem IsTensor.hasEnds {a₁ c₁ a₂ c₂ : ℕ} {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (hU : S.IsTensor T U) {u v w z : List Bool} (hS : S.HasEnds u v)
    (hT : T.HasEnds w z) : U.HasEnds (u ++ w) (v ++ z) :=
  ⟨by rw [hU.1.botWord_eq, hS.1, hT.1], by rw [hU.1.topWord_eq, hS.2, hT.2]⟩

/-- The vertical strands on a word go from the word to itself. -/
theorem strands_hasEnds (v : List Bool) : (strands v).HasEnds v v :=
  ⟨TangleB.strands_botWord v, TangleB.strands_topWord v⟩

/-- The framed strands of a word `u ++ v` are the framed strands of `u` with the framed strands
of `v` placed to their right, when neither word is empty. -/
theorem isTensor_strands (u v : List Bool) (hu : u ≠ []) (hv : v ≠ []) :
    (strands u).IsTensor (strands v) (strands (u ++ v)) := by
  have hp := TangleB.isTensor_strands u v hu hv
  refine ⟨hp, ?_⟩
  have e : ∀ w : List Bool, (strands w).framing =
      (fun p : ℝ × ℝ × ℝ => (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))) '' (strands w).carrier :=
    fun w => pairs_eq_of_isBlackboard _ ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  rw [e, e, e]
  show _ '' (TangleB.strands (u ++ v)).carrier = _
  rw [hp.carrier_eq, image_union, image_image, image_image]
  rfl

/-- The tensor product of framed tangles is associative: if `T₁₂` is a tensor product of `T₁`
and `T₂`, and `T₂₃` one of `T₂` and `T₃`, then a tensor product of `T₁₂` and `T₃` and a tensor
product of `T₁` and `T₂₃` lie in the same box and have the same oriented image and the same
framing. -/
theorem IsTensor.assoc {a₁ c₁ a₂ c₂ a₃ c₃ a₁₂ c₁₂ a₂₃ c₂₃ : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {T₃ : FramedTangleB a₃ c₃} {T₁₂ : FramedTangleB a₁₂ c₁₂}
    {T₂₃ : FramedTangleB a₂₃ c₂₃} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h₁₂ : T₁.IsTensor T₂ T₁₂) (h₂₃ : T₂.IsTensor T₃ T₂₃) (h : T₁₂.IsTensor T₃ T)
    (h' : T₁.IsTensor T₂₃ T') :
    T.width = T'.width ∧ T.height = T'.height ∧ T.orientedCarrier = T'.orientedCarrier ∧
      T.framing = T'.framing := by
  obtain ⟨e₁, e₂, e₃⟩ := ((h₁₂.1.assoc h₂₃.1).1 h.1).unique h'.1
  refine ⟨e₁, e₂, e₃, ?_⟩
  rw [h.2, h'.2, h₁₂.2, h₂₃.2, image_union, TangleB.image_add_image_add, union_assoc]
  have hw : T₁₂.width = T₁.width + T₂.width := h₁₂.1.width_eq
  rw [hw]
  simp [add_comm]

end FramedTangleB
