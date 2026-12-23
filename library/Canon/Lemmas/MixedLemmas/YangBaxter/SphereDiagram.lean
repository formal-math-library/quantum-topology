/-
The symplectic invariant of a framed link of the 3-sphere and the Dubrovnik form.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Parity
import Canon.Lemmas.Export.Knot.DiagramInertia
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.MixedLemmas.YangBaxter.DubrovnikField

/-!
# The symplectic invariant of a framed link of the 3-sphere and the Dubrovnik form

A framed link in the 3-sphere is given by a diagram whose blackboard framing is its framing, and by
a braid word whose closed braid, with its blackboard framing, it is.  The state sum of the vector
representation of `sp_{2N}` on the word is a value of the Dubrovnik form of Kauffman's invariant of
regular isotopy on the diagram.
-/

open scoped Manifold

open LaurentPolynomial YangBaxter

namespace MixedLemmas.VectorRep

section Writhe

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The exponent sum of a braid word is its weighted exponent sum for the weight `1`. -/
theorem weightedExponent_one {ι : Type*} (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) :
    Braid.weightedExponent (fun _ _ => 1) w lab = wordExponent w := by
  induction w generalizing lab with
  | nil => rfl
  | cons x w ih =>
    rw [Braid.weightedExponent_cons, ih, wordExponent, wordExponent, List.map_cons, List.sum_cons]
    cases x.2 <;> rfl

/-- The exponent sum of a braid word is the sum of the entries of the linking matrix of its framed
closure. -/
theorem wordExponent_eq_sum_linkingMatrix {e : Fin m → ReshetikhinTuraev.Component w}
    (h : Braid.IsFramedClosure w L e) :
    wordExponent w = ∑ c, ∑ d, L.toLink.linkingMatrix L.framing c d := by
  have h1 := QuantumInvariant.weightedExponent_eq_sum_linkingMatrix_of_isFramedClosure h
    (fun _ => ()) ()
  simpa only [and_self, if_true, weightedExponent_one] using h1

/-- The writhe of a diagram of a framed link with its blackboard framing is the sum of the entries
of the linking matrix of the link. -/
theorem writhe_eq_sum_linkingMatrix {P : Diagram.PD} {o : P.Orientation}
    (h : P.IsFramedDiagramOfSphere o (fun c => P.linking o c c) L) :
    P.writhe o = ∑ c, ∑ d, L.toLink.linkingMatrix L.framing c d := by
  obtain ⟨e, he⟩ := Export.DiagramInertia.exists_linkingMatrix_eq h
  rw [← Braid.sum_sum_linking_eq_writhe P o, Finset.sum_comm, ← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun b _ => he a b

/-- The number of crossings of a diagram has the parity of its writhe. -/
theorem neg_one_pow_numCrossings (F : Type*) [Field F] (D : Diagram.PD) (o : D.Orientation) :
    (-1 : F) ^ D.numCrossings = (-1) ^ D.writhe o := by
  rw [LinkPoly.writhe_eq_sub, zpow_sub₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast, zpow_natCast,
    div_eq_mul_inv, ← inv_pow, inv_neg_one, ← pow_add, LinkPoly.card_sign_add_card_sign D o]

end Writhe

/-- **The symplectic invariant and the Dubrovnik form in the 3-sphere.**  Let `Λ` be a function on
diagrams with the properties of the Dubrovnik form of Kauffman's invariant of regular isotopy in the
variables `a` and `z`.  Let `L` be a framed link in the 3-sphere with `m ≥ 1` components, `(P, o)` a
diagram of `L` with its blackboard framing and `w` a braid word whose closure, with its blackboard
framing, is `L`.  For `a = -q ^ (2 N + 1)` and `z = q - q⁻¹` in a field, the state sum on `w` of the
vector representation of `sp_{2N}` is `(-1) ^ (m + c) (1 + (a - a⁻¹) / z) Λ (P)`, where `c` is the
number of crossings of `P`. -/
theorem vectorFramedInvariant_eq_of_isFramedDiagramOfSphere {Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ) {F : Type*} [Field F] {N : ℕ}
    {q a z : Fˣ} (ha : (a : F) = -(q : F) ^ (2 * N + 1)) (hz : (z : F) = (q : F) - (q : F)⁻¹)
    {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (hm : 1 ≤ m) (hw : Braid.IsFramedClosure w L e)
    {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsFramedDiagramOfSphere o (fun c => P.linking o c c) L) :
    vectorFramedInvariant (-1) (2 * N) (q : F) n w =
      (-1) ^ (m + P.numCrossings) * (1 + ((a : F) - (a : F)⁻¹) / (z : F)) *
        eval₂ (eval₂ (Int.castRingHom F) z) a (Λ P) := by
  have hq2 : (q : F) ^ 2 - 1 ≠ 0 := by
    intro h0
    apply z.ne_zero
    have h1 : (q : F) - (q : F)⁻¹ = ((q : F) ^ 2 - 1) * (q : F)⁻¹ := by
      field_simp
    rw [hz, h1, h0, zero_mul]
  have hwr : P.writhe o = wordExponent w :=
    (writhe_eq_sum_linkingMatrix hP).trans (wordExponent_eq_sum_linkingMatrix hw).symm
  obtain ⟨K, D, comp, par, -, hLK, hDK, hPD, -⟩ := hP
  obtain ⟨f, L₀, hf, hL₀, -, -⟩ := hw
  have hd' : (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L₀ :=
    Braid.IsClosedBraid.isDiagramOf ⟨f, hf⟩
  have hd : P.IsDiagramOf o L₀ := ⟨D, ⟨comp, par, hPD⟩, K,
    (Knot.Link.isotopic_of_isotopic_toSphere_both hLK hL₀).symm, hDK⟩
  have hc : Diagram.numCycles (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w))) = m := by
    rw [← Braid.numComponents_closureDiagram]
    exact hd'.numComponents_eq
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    rcases n with _ | k
    · rw [numCycles_fin_zero] at hc
      omega
    · exact ⟨k, rfl⟩
  -- the Dubrovnik form does not see the difference between the two diagrams
  have hF : LinkPoly.IsDubrovnikF (isUnit_T 1).unit (C (T 1))
      (fun X : (Σ D : Diagram.PD, D.Orientation) =>
        ((((isUnit_T 1).unit ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹])) *
          Λ X.1) := ⟨Λ, hΛ, fun _ _ _ => rfl⟩
  have hchain := hF.eq_of_planarChain (hd.planarChain hd')
  beta_reduce at hchain
  have hΛeq : Λ P = Λ (Braid.closureDiagram w) := by
    rw [Braid.writhe_closureOrientation, ← wordExponent_eq_toAdd_exponentSum, hwr] at hchain
    exact ((isUnit_T 1).unit ^ (-wordExponent w)).isUnit.mul_left_cancel hchain
  -- the values in the field
  have hΛ' : LinkPoly.IsDubrovnik a (z : F)
      (fun D => eval₂ (eval₂ (Int.castRingHom F) z) a (Λ D)) := by
    have h1 := hΛ.map (eval₂ (eval₂ (Int.castRingHom F) z) a)
    rwa [map_eval₂_unit, eval₂_C, eval₂_T, zpow_one] at h1
  have htw : vectorTwist (-1) (2 * N) (q : F) = (a : F) := by
    unfold vectorTwist
    rw [ha, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_inj,
      ← zpow_natCast]
    congr 1
  have hloop : vectorLoop (-1) (2 * N) (q : F) = 1 + ((a : F) - (a : F)⁻¹) / (z : F) := by
    unfold vectorLoop
    rw [htw, hz]
  rw [vectorFramedInvariant_eq_of_isDubrovnik q.ne_zero hq2 (Or.inr ⟨N, rfl⟩) htw.symm hz hΛ' k w,
    hloop, hΛeq]
  congr 2
  -- the signs
  have hpar : (-1 : F) ^ wordExponent w =
      (-1) ^ (k + 1 + Diagram.numCycles (Braid.BraidGroup.toPerm (k + 1)
        (Braid.BraidGroup.mk (k + 1) (FreeGroup.mk w)))) := neg_one_zpow_wordExponent w
  rw [hc] at hpar
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, pow_add (-1 : F) m,
    neg_one_pow_numCrossings F P o, hwr, hpar, ← pow_add,
    show m + (k + 1 + m) = 2 * m + (k + 1) by ring, pow_add (-1 : F) (2 * m), pow_mul]
  simp

end MixedLemmas.VectorRep
