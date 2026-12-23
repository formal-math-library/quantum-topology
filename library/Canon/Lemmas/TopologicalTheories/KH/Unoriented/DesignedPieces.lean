/-
The homology over the states of the unoriented cube of the designed grid.
-/
import Canon.Lemmas.Dowlin.RestBlocks
import Canon.Lemmas.TopologicalTheories.KH.Assembly.SkewModel
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.DesignedVertex
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.Pieces

/-!
# The vertices of the unoriented cube

Block by block the piece of the resolution of the designed grid at a state has a model: the grid
with the processed blocks absorbed or deleted, extended by the pairs of the deleted ones
(`FarTopology.KH.nonempty_skewVertexModel`).  So over every state the resolution has cyclic
homology with annihilator the kernel of the circles of the state
(`FarTopology.KH.exists_cyclic_gen`).

## Main declarations

* `FarTopology.KH.SkewVertexModel`.

## Main results

* `FarTopology.KH.nonempty_skewVertexModel`, `FarTopology.KH.exists_cyclic_gen`.
-/

open Finset Function Grid Grid.BraidGrid Dowlin
open MvPolynomial (X)

noncomputable section

namespace FarTopology.KH

/-- The weighted boundary of a grid is its matrix on functions of the states. -/
theorem exists_hasPairsHomology_weightedMatrix {R : Type} [CommRing R] {n : ℕ}
    {S : SignAssignment n} {W : Fin n × Fin n → R}
    {π : ℤ → (Equiv.Perm (Fin n) →₀ R) →+ (Equiv.Perm (Fin n) →₀ R)}
    {l : List (R × R × ℤ)} {K : Ideal R} {e : ℤ}
    (h : HasPairsHomology l (weightedBoundary S W) π ⊥ K e) :
    ∃ π', HasPairsHomology l (weightedMatrix S W).vecMulLinear π' ⊥ K e := by
  let u := Finsupp.linearEquivFunOnFinite R R (Equiv.Perm (Fin n))
  have hu : ∀ v, (weightedMatrix S W).vecMulLinear (u v) = u (weightedBoundary S W v) := fun v => by
    funext y
    rw [Matrix.vecMulLinear_apply, vecMul_weightedMatrix,
      show Finsupp.equivFunOnFinite.symm (u v) = v from
        Finsupp.equivFunOnFinite.symm_apply_apply v]
    rfl
  exact ⟨fun d => u.toAddMonoidHom.comp ((π d).comp u.symm.toAddMonoidHom),
    h.of_homotopyEquivalence
    { toMap := u.toLinearMap
      invMap := u.symm.toLinearMap
      homotopy := 0
      homotopy' := 0
      toMap_comm := hu
      invMap_comm := fun v => u.injective (by
        simp only [LinearEquiv.coe_coe, ← hu, LinearEquiv.apply_symm_apply])
      invMap_toMap := fun v => by simp
      toMap_invMap := fun v => by simp } fun d v => by simp⟩

/-- Pushing a family along the identity changes nothing. -/
theorem push_id {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {k : ℕ}
    (F : Family R k ι) : F.push id injective_id = F := by
  refine Family.eq_of_data (fun c x y => ?_) ?_ ?_ fun i x => ?_
  · simp [Family.push]
  · rfl
  · funext i b
    simp only [Family.push]
    exact congrFun (injective_id.extend_apply _ _ i) b
  · simp only [Family.push]
    exact congrFun (injective_id.extend_apply _ _ i) x

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (f : Fin (size w) → DesignedRing w)
  (a : Fin w.length → DesignedRing w)

/-- The weights of a grid with some of the blocks at their oriented choices. -/
def orientedWeight {w : List (Fin (m - 1) × Bool)} {n r : ℕ} (b : Fin r → Fin w.length)
    (G : BlockGrid (DesignedRing w) n r) (a : Fin w.length → DesignedRing w) :
    Fin n × Fin n → DesignedRing w :=
  skewWeightAt G (RingHom.id _) (blockScalar w a ∘ b) (orientedChoice w ∘ b)
    fun i => skewSlope G i (sgn w (b i))

variable (hm : 0 < m) (S : SignAssignment (size w))

/-- A model of the piece of the resolution at the first `k` bits `v`: a grid with the other
blocks, extended by the pairs of the deleted ones. -/
structure SkewVertexModel (k r : ℕ) (hr : k + r = w.length) (v : Fin k → Bool) where
  /-- The size of the grid. -/
  n : ℕ
  /-- The grid. -/
  G : BlockGrid (DesignedRing w) n r
  /-- Its sign assignment. -/
  sign : SignAssignment n
  /-- Its degrees. -/
  d : Fin n × Fin n → ℕ
  /-- The deleted blocks. -/
  ts : List (Fin w.length)
  /-- The merged columns. -/
  col : Fin (size w) → Fin n
  /-- The merged rows. -/
  row : Fin (size w) → Fin n
  /-- No block is on the first circles. -/
  interior : G.IsInterior
  /-- With the other blocks oriented it is a merged grid. -/
  merged : IsSkewVertex w f a ts (orientedWeight (restBlock w hr) G a) d col row
  /-- The points of the other blocks. -/
  point : ∀ i, G.point i = (col (colE w (restBlock w hr i)), row (rowN w (restBlock w hr i)))
  /-- The lines of the other blocks. -/
  lines : ∀ i, G.upperRow i = X (colIdx w (.step (restBlock w hr i) (hi w (restBlock w hr i)))) ∧
    G.lowerRow i = X (colIdx w (.step (restBlock w hr i) (lo w (restBlock w hr i)))) ∧
    G.leftCol i = X (colW w (restBlock w hr i)) ∧ G.rightCol i = X (colE w (restBlock w hr i))
  /-- The deleted blocks are those of the first `k` whose bit is not that of the crossing. -/
  mem_ts : ∀ t, t ∈ ts ↔ ∃ h : (t : ℕ) < k, v ⟨t, h⟩ = !sgn w t
  /-- There are at most `k` of them. -/
  length_le : ts.length ≤ k
  /-- The model is equivalent to the piece. -/
  into : IsPairsModel
    (((skewFamily (skewGrid w f hm) (blockScalar w a) S)).pieceFamily 1 (sgn w) k (by omega) v)
    (skewPairs w a ts)
    ((skewFamily G (blockScalar w a ∘ restBlock w hr) sign).push (restBlock w hr)
      (restBlock_injective w hr))

variable {w f a} (hw : IsSkewWeights w f a)

include hw in
/-- **Before any block the designed grid is the model.** -/
theorem nonempty_skewVertexModel_zero {r : ℕ} (hr : 0 + r = w.length) (v : Fin 0 → Bool) :
    Nonempty (SkewVertexModel w f a hm S 0 r hr v) := by
  obtain rfl : r = w.length := by omega
  have he : restBlock w hr = id := funext fun i => Fin.ext (Nat.zero_add _)
  have hpush : ∀ (e : Fin w.length → Fin w.length) (hinj : Injective e), e = id →
      (skewFamily (skewGrid w f hm) (blockScalar w a ∘ e) S).push e hinj =
        skewFamily (skewGrid w f hm) (blockScalar w a) S := by
    rintro e hinj rfl
    exact push_id _
  refine ⟨⟨size w, skewGrid w f hm, S, (diagram w (oriented w)).markDegree, [], id, id, fun t => ?_,
    ?_, fun i => ?_, fun i => ?_, fun t => ?_, le_rfl, ?_⟩⟩
  · have h1 := colE_val w t
    have h2 := rowN_val w t
    change 0 < (colE w t : ℕ) ∧ 0 < (rowN w t : ℕ)
    omega
  · rw [orientedWeight, he, comp_id, comp_id]
    simp only [id]
    rw [skewWeightAt_skewGrid]
    exact isSkewVertex_nil hw
  · rw [he]; rfl
  · rw [he]
    exact ⟨upperRow_skewGrid w f hm i, lowerRow_skewGrid w f hm i, leftCol_skewGrid w f hm i,
      rightCol_skewGrid w f hm i⟩
  · simp
  · rw [hpush _ _ he]
    exact isPairsModel_zero v

variable {hm S}

include hw in
/-- **One more block.** -/
theorem SkewVertexModel.nonempty_succ {k r : ℕ} {hr : k + (r + 1) = w.length}
    {v : Fin (k + 1) → Bool}
    (M : SkewVertexModel w f a hm S k (r + 1) hr (v ∘ Fin.castSucc)) :
    Nonempty (SkewVertexModel w f a hm S (k + 1) r (by omega) v) := by
  obtain ⟨n, G, sign, d, ts, col, row, hI, hM, hpt, hlines, hts, hlen, hinto⟩ := M
  have hk : k + 1 ≤ w.length := by omega
  have he := restBlock_injective w hr
  have he' := restBlock_comp_succAbove w hr
  have h0 : restBlock w hr 0 = ⟨k, hk⟩ := Fin.ext (by simp [restBlock])
  have hmem : ∀ b, v (Fin.last k) = b → (∀ t : Fin w.length,
      (∃ h : (t : ℕ) < k + 1, v ⟨t, h⟩ = !sgn w t) ↔
        (t ∈ ts ∨ t = ⟨k, hk⟩ ∧ b = !sgn w ⟨k, hk⟩)) := by
    intro b hb t
    rw [hts]
    constructor
    · rintro ⟨h, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inl ⟨h', hv⟩
      · obtain rfl : t = ⟨k, hk⟩ := Fin.ext h'
        exact Or.inr ⟨rfl, hb ▸ hv⟩
    · rintro (⟨h, hv⟩ | ⟨rfl, hv⟩)
      · exact ⟨by omega, hv⟩
      · exact ⟨Nat.lt_succ_self k, by rw [← hv, ← hb]; rfl⟩
  by_cases hv : v (Fin.last k) = sgn w ⟨k, hk⟩
  · -- the oriented smoothing: absorb the block
    have hlines' := lines_skewAbsorb G (blockScalar w a ∘ restBlock w hr) 0 (!sgn w ⟨k, hk⟩)
    refine ⟨⟨n, skewAbsorb G (blockScalar w a ∘ restBlock w hr) 0 (!sgn w ⟨k, hk⟩), sign, d, ts,
      col, row, isInterior_skewAbsorb _ _ _ hI, ?_, fun i => ?_, fun i => ?_, fun t => ?_,
      by omega, ?_⟩⟩
    · rw [← he']
      convert hM using 1
      have hsl : ∀ i c, skewSlope (skewAbsorb G (blockScalar w a ∘ restBlock w hr) 0
          (!sgn w ⟨k, hk⟩)) i c = skewSlope G ((0 : Fin (r + 1)).succAbove i) c := fun i c => by
        obtain ⟨-, h2, h3, h4⟩ := hlines' i
        cases c <;> simp [skewSlope, h2, h3, h4]
      funext p
      simp only [orientedWeight, skewWeightAt, cornersWeight, Pi.mul_apply, Finset.prod_apply,
        Function.comp_apply, RingHom.id_apply, hsl]
      rw [Fin.prod_univ_succAbove _ (0 : Fin (r + 1))]
      simp only [skewAbsorb, Pi.mul_apply, h0, orientedChoice, Bool.not_not, Function.comp_apply]
      rw [mul_assoc]
    · rw [← he']
      exact hpt _
    · rw [← he']
      obtain ⟨h1, h2, h3, h4⟩ := hlines' i
      rw [h1, h2, h3, h4]
      exact hlines _
    · rw [hmem _ hv t]
      simp
    · have h := hinto.succ_absorb hk he 0 h0 hv
      convert h using 2 <;> first | exact he'.symm | (rw [comp_assoc]; rw [he'])
  · -- the other smoothing: delete the block
    have hv' : v (Fin.last k) = !sgn w ⟨k, hk⟩ := by
      revert hv
      cases v (Fin.last k) <;> cases sgn w ⟨k, hk⟩ <;> simp
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := G.two_le; omega⟩
    have hn : 2 ≤ n := by
      have := hM.add_length
      have hN : w.length + 2 ≤ size w := by
        have : w.length * 1 ≤ w.length * (m + 2) := Nat.mul_le_mul_left _ (by omega)
        simp only [size]
        omega
      omega
    obtain ⟨h1, h2⟩ := hI 0
    obtain ⟨i₀, hi₀⟩ := Fin.exists_succ_eq.2 (fun e => h1.ne' (by rw [e]; rfl) :
      (G.point 0).1 ≠ 0)
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succ_eq.2 (fun e => h2.ne' (by rw [e]; rfl) :
      (G.point 0).2 ≠ 0)
    have hj : G.point 0 = (i₀.succ, j₀.succ) := by rw [hi₀, hj₀]
    have hp := hpt 0
    rw [hj, h0, Prod.mk.injEq] at hp
    have hnot : (⟨k, hk⟩ : Fin w.length) ∉ ts := fun h => by
      obtain ⟨h', -⟩ := (hts _).1 h
      exact lt_irrefl k h'
    obtain ⟨T, -, -⟩ := exists_signAssignment_isSignRestriction_three n i₀.succ j₀.succ
    refine ⟨⟨n, skewDelete hj hI hn, T, mergeDegree i₀ j₀ d, ⟨k, hk⟩ :: ts,
      i₀.predAbove ∘ col, j₀.predAbove ∘ row, isInterior_skewDelete hj hI hn, ?_, fun i => ?_,
      fun i => ?_, fun t => ?_, by simp only [List.length_cons]; omega, ?_⟩⟩
    · rw [← he']
      convert hM.delete hw hnot hp.1.symm hp.2.symm using 1
      rw [orientedWeight, orientedWeight, skewWeightAt, skewWeightAt,
        mergeWeight_cornersWeight hj hI hn]
      congr 1
      funext i
      simp only [Function.comp_apply, skewSlope_skewDelete hj hI hn]
    · rw [← he']
      show mergePoint i₀ j₀ (G.point _) = _
      rw [hpt]
      rfl
    · rw [← he']
      obtain ⟨l1, l2, l3, l4⟩ := lines_skewDelete hj hI hn i
      rw [l1, l2, l3, l4]
      exact hlines _
    · rw [hmem _ hv' t, List.mem_cons]
      tauto
    · have h := hinto.succ_delete hk (S := T) he 0 h0 hj hI hn 1 hv'
      obtain ⟨l1, l2, l3, l4⟩ := hlines 0
      rw [h0] at l1 l2 l3 l4
      have hpair : skewScalar G (blockScalar w a ∘ restBlock w hr) 0 = a ⟨k, hk⟩ := by
        rw [skewScalar, comp_apply, h0, blockScalar, l2, add_assoc, CharTwo.add_self_eq_zero,
          add_zero]
      rw [hpair, l1, l2, l3, l4] at h
      show IsPairsModel _ ((_, blockSum w _, (1 : ℤ)) :: skewPairs w a ts) _
      rw [blockSum]
      convert h using 2 <;> first | exact he'.symm | (rw [comp_assoc]; rw [he'])

variable (hm S)

include hw in
/-- **Every piece has a model.** -/
theorem nonempty_skewVertexModel : ∀ (k r : ℕ) (hr : k + r = w.length) (v : Fin k → Bool),
    Nonempty (SkewVertexModel w f a hm S k r hr v)
  | 0, _, hr, v => nonempty_skewVertexModel_zero hm S hw hr v
  | k + 1, r, _, v =>
    let ⟨M⟩ := nonempty_skewVertexModel k (r + 1) (by omega) (v ∘ Fin.castSucc)
    M.nonempty_succ hw

include hw in
/-- **The homology over a state**: the algebra of its circles. -/
theorem exists_cyclic_gen (s : (Braid.closureDiagram (flipWord w)).State) :
    ∃ z : {x : (Fin w.length → Fin 3) × Equiv.Perm (Fin (size w)) //
        designedVertex w x = s} → DesignedRing w,
      LinearMap.IsCyclicHomology
        (Matrix.vecMulLinear ((skewMatrix w f a hm S).submatrix
          (Subtype.val : {x // designedVertex w x = s} → _) Subtype.val))
        ⊥ ((squareIdeal (ZMod 2) ((Braid.closureDiagram (flipWord w)).Circle s)).comap
          ((MvPolynomial.rename ((Braid.closureDiagram (flipWord w)).circleOf s)).comp
            (arcsTwo w))) z := by
  let v : Fin w.length → Bool := fun t => s (t.cast (length_flipWord w).symm)
  obtain ⟨⟨n, G, sign, d, ts, col, row, -, hM, -, -, hts, -, hinto⟩⟩ :=
    nonempty_skewVertexModel hm S hw w.length 0 (Nat.add_zero _) v
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := G.two_le; omega⟩
  have hts' : ∀ t, t ∈ ts ↔ smoothingChoice w (flipWord w) (length_flipWord w) s t = false := by
    intro t
    rw [hts]
    have hget : ((flipWord w).get (t.cast (length_flipWord w).symm)).2 = !sgn w t := by
      simp [sgn]
    simp only [smoothingChoice, hget, bne_eq_false_iff_eq, v]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨t.isLt, h.symm⟩⟩
  obtain ⟨e, -, hH⟩ := hM.exists_hasPairsHomology hw (v := flipWord w) (length_flipWord w)
    (pos_flipWord w) s hts' sign 0
  obtain ⟨π, hπ⟩ := exists_hasPairsHomology_weightedMatrix hH
  have hW : (((skewFamily G (blockScalar w a ∘ restBlock w (Nat.add_zero w.length)) sign).push
      (restBlock w (Nat.add_zero w.length)) (restBlock_injective w _)).mat (sgn w)).map
        MvPolynomial.constantCoeff =
      weightedMatrix sign (orientedWeight (restBlock w (Nat.add_zero w.length)) G a) := by
    rw [Family.map_constantCoeff_push, map_skewFamily_mat]
    congr 1
    funext p
    simp [orientedWeight, skewWeightAt, cornersWeight]
  rw [← hW] at hπ
  obtain ⟨z, hz⟩ := hinto.exists_isCyclicHomology hπ
  have hiff : ∀ x : (Fin w.length → Fin 3) × Equiv.Perm (Fin (size w)),
      designedVertex w x = s ↔ Family.cubeVertex (sgn w) w.length le_rfl x = v := by
    intro x
    constructor
    · intro h
      funext t
      exact congrFun h (t.cast (length_flipWord w).symm)
    · intro h
      funext c
      exact congrFun h (c.cast (length_flipWord w))
  let φ := Equiv.subtypeEquivRight hiff
  have hcirc : (MvPolynomial.rename ((Braid.closureDiagram (flipWord w)).circleOf s)).comp
      (arcsTwo w) = circleHom w (flipWord w) s :=
    MvPolynomial.algHom_ext fun i => by simp [circleHom, arcsTwo_X]
  refine ⟨z ∘ φ, ?_⟩
  rw [hcirc]
  have hmat : (skewMatrix w f a hm S).submatrix
        (Subtype.val : {x // designedVertex w x = s} → _) Subtype.val =
      Matrix.submatrix ((((skewFamily (skewGrid w f hm) (blockScalar w a) S).pieceFamily 1
        (sgn w) w.length le_rfl v).mat (sgn w)).map MvPolynomial.constantCoeff) φ φ := by
    rw [← Family.total_submatrix_piece]
    rfl
  rw [hmat]
  exact isCyclicHomology_submatrix φ hz

end FarTopology.KH

end
