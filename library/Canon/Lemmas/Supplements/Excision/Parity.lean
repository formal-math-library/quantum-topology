/-
The maps of twisted instanton complexes and the parity of the index.
-/
import Canon.TopologicalTheories.Excision.Cobordism

/-!
# The canonical mod 2 grading of twisted instanton complexes

A framing of an operator has as many more equations than unknowns as the index of the operator, and
transport along a family of operators keeps this number.  So the instantons that the chain map of a
cobordism counts join critical points of one parity of the index, and the trajectories that the
differential counts join critical points of different parities.

## Main results

* `Supplements.index_eq_of_transportSign`: transport keeps the index of a framing.
* `Supplements.countHom_mem_closure`: a signed count respects sets of points.
* `Supplements.parity_eq_of_isCounted`, `Supplements.chainMap_mem_parityPart`: the chain map
  of a cobordism keeps the parity.
* `Supplements.parity_eq_of_isIncidence`: the differential changes the parity.
-/

open SingularInstanton InstantonWeb FarTopology.Excision Filter Set
open scoped Manifold ContDiff

namespace Supplements

section Framings

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {f g : Border U T}

/-- Framings with a relative sign have the same index. -/
theorem index_eq_of_relSign_ne_zero {D : U → T} (h : relSign D U0 T0 Q0 f g ≠ 0) :
    (f.n : ℤ) - f.m = g.n - g.m := by
  unfold relSign at h
  split_ifs at h with h'
  · have := h'.2.2
    omega
  · exact absurd rfl h

/-- **Transport keeps the index of a framing.** -/
theorem index_eq_of_transportSign {D : ℝ → U → T} {s : ℤ} (h : TransportSign D U0 T0 Q0 f g s)
    (hs : s ≠ 0) : (f.n : ℤ) - f.m = g.n - g.m := by
  obtain ⟨-, N, r, c, -, -, -, -, -, rfl⟩ := h
  have hp := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hs))
  have hc : ∀ i : Fin (N + 1), ((c i).n : ℤ) - (c i).m = (c 0).n - (c 0).m := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← ih, index_eq_of_relSign_ne_zero (hp i (Finset.mem_univ i))]
  rw [index_eq_of_relSign_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hs)),
    ← hc (Fin.last N), index_eq_of_relSign_ne_zero (right_ne_zero_of_mul hs)]

end Framings

/-- A signed count that leads from points in `S` to points in `S'` carries the group spanned by `S`
to the group spanned by `S'`. -/
theorem countHom_mem_closure {α β X : Type*} {R : α → α → ℤ → Prop} {R' : β → β → ℤ → Prop}
    {N : α → X → β → ℤ → Prop} {S : Set α} {S' : Set β}
    (h : ∀ p x q σ, p ∈ S → N p x q σ → IsUnit σ → q ∈ S') {z : SignedQuotient R}
    (hz : z ∈ AddSubgroup.closure (SignedQuotient.point R '' S)) :
    countHom R R' N z ∈ AddSubgroup.closure (SignedQuotient.point R' '' S') := by
  classical
  suffices hle : AddSubgroup.closure (SignedQuotient.point R '' S) ≤
      (AddSubgroup.closure (SignedQuotient.point R' '' S')).comap (countHom R R' N) from hle hz
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨p, hp, rfl⟩
  show countHom R R' N _ ∈ AddSubgroup.closure _
  by_cases hR : signedRelations R ≤
      (Finsupp.liftAddHom fun p => zmultiplesHom (SignedQuotient R') (countValue R' N p)).ker
  · rw [countHom, dif_pos hR, SignedQuotient.point, QuotientAddGroup.lift_mk,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
    refine finsum_induction (· ∈ AddSubgroup.closure (SignedQuotient.point R' '' S')) (zero_mem _)
      (fun _ _ => add_mem) fun x => ?_
    split_ifs with hx
    · obtain ⟨q, σ, hN, hσ, hv⟩ := hx.choose_spec.1
      rw [hv]
      exact zsmul_mem (AddSubgroup.subset_closure (mem_image_of_mem _ (h p x q σ hp hN hσ))) σ
    · exact zero_mem _
  · rw [countHom, dif_neg hR]
    exact zero_mem _

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'}

/-- **The chain map of a cobordism keeps the parity** of the index of the critical points. -/
theorem parity_eq_of_isCounted {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
    {X : CobordismData a b left right S₄ w₄ φ₄} {p : a.OrientedPoint} {q : b.OrientedPoint}
    {O : Set (MarkedConnection X.atlas univ w₄)} {σ : ℤ} (h : X.IsCounted p O q σ) (hσ : σ ≠ 0) :
    (p.framing.n : ZMod 2) - p.framing.m = q.framing.n - q.framing.m := by
  obtain ⟨c, -, -, -, hs⟩ := h
  obtain ⟨ε, f, ⟨k, l, ψ, Q, M, rfl, -⟩, hT⟩ := hs.exists
  obtain ⟨T, hT⟩ := hT.exists
  have e : (p.framing.n : ℤ) - p.framing.m =
      ((l * 2 + q.framing.n : ℕ) : ℤ) - ((k * 2 + q.framing.m : ℕ) : ℤ) :=
    index_eq_of_transportSign hT hσ
  have := congrArg (Int.cast (R := ZMod 2)) e
  simpa [show (2 : ZMod 2) = 0 from rfl] using this

/-- The chain map of a cobordism carries even chains to even ones and odd chains to odd ones. -/
theorem chainMap_mem_parityPart {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
    (X : CobordismData a b left right S₄ w₄ φ₄) {i : ZMod 2} {z : a.Chain}
    (hz : z ∈ parityPart a i) : X.chainMap z ∈ parityPart b i := by
  refine countHom_mem_closure (fun p O q σ hp h hσ => ?_) hz
  rw [mem_ofPred_eq] at hp ⊢
  rw [← hp, parity_eq_of_isCounted h hσ.ne_zero]

/-- **The differential changes the parity** of the index of the critical points. -/
theorem parity_eq_of_isIncidence {p q : a.OrientedPoint} {O : Set (ℝ → FrameOneForm a.atlas)}
    {σ : ℤ} (h : TwistedFloerData.IsIncidence p O q σ) (hσ : σ ≠ 0) :
    (p.framing.n : ZMod 2) - p.framing.m + 1 = q.framing.n - q.framing.m := by
  obtain ⟨B, -, -, -, -, -, f, g, ⟨hm, hn, -⟩, ⟨k, l, ψ, Q, M, rfl, -⟩, T₀, hT⟩ := h
  have e : ((f.n + p.framing.n : ℕ) : ℤ) - ((f.m + p.framing.m : ℕ) : ℤ) =
      ((l * 2 + q.framing.n : ℕ) : ℤ) - ((k * 2 + q.framing.m : ℕ) : ℤ) :=
    index_eq_of_transportSign (hT T₀ le_rfl) hσ
  rw [hm, hn] at e
  have := congrArg (Int.cast (R := ZMod 2)) e
  rw [sub_add_eq_add_sub, add_comm]
  simpa [show (2 : ZMod 2) = 0 from rfl] using this

end Supplements
