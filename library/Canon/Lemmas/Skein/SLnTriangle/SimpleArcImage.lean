/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerInstances
import Canon.Lemmas.QuantumTrace.SLn.SmallVertex
import Canon.Lemmas.Skein.SLnTriangle.ModelBand
import Canon.Lemmas.Skein.SLnTriangle.TriangleInvariance
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# The images of the simple arcs

A simple arc of the half-plane that joins two of the bands, its end in the higher band being
higher, has as image an entry of the arcs at the corner between the bands, or, for the first and
the last band, the sum of the products of the entries at the two corners bent by a turn.  So the
image of a simple arc between two sides of a triangle is the entry of the transport matrices that
the quantum trace of the triangle prescribes.

## Main results

* `Skein.SLnTriangle.isTriangleImage_arc_first_middle`,
  `Skein.SLnTriangle.isTriangleImage_arc_middle_last`,
  `Skein.SLnTriangle.isTriangleImage_arc_first_last`: the arcs of the half-plane.
* `SLnTriangle.triangleImage_of_isSimpleArc`: the arcs of the triangle.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set SLnSkein SLnSkein.VectorCat

noncomputable section

universe w

namespace Skein.SLnTriangle

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ} {A B : Set S} {s t : Fin n}
  {W : FramedWeb I S n}

omit [FiniteDimensional ℝ E] in
/-- **The two ends of a simple arc.**  Stated anew, it is a simple arc with the states of its
ends. -/
theorem exists_ends_of_isSimpleArc (h : W.IsSimpleArc A B s t) (hA : A ⊆ I.boundary S)
    (hB : B ⊆ I.boundary S) :
    ∃ z z' : S × ℝ, z.1 ∈ A ∧ z'.1 ∈ B ∧ z ∈ W.carrier ∧ z' ∈ W.carrier ∧
      z ∈ W.states s ∧ z' ∈ W.states t ∧
      (∀ L : Word ((S × ℝ) × Bool), L.leaves.Pairwise (fun p q => p.1.2 < q.1.2) →
        (∀ p, p ∈ L.leaves ↔ p = (z, true) ∨ p = (z', false)) → IsEndWord W L) ∧
      ∀ (W' : FramedWeb I S n) (i j : Fin n), W'.frames = W.frames → W'.vertices = W.vertices →
        z ∈ W'.states i → z' ∈ W'.states j → W'.IsSimpleArc A B i j := by
  obtain ⟨γ, hp, hf, hv, hs, h0, h1, hinj, hup⟩ := h
  have hend : ∀ x : Fin 1 × Bool,
      (endFrame (fun _ : Fin 1 => γ) x).proj = (γ (endTime x.2)).proj := fun _ => rfl
  have hbd : ∀ b, (γ (endTime b)).proj.1 ∈ I.boundary S := fun b => by
    cases b
    exacts [hA h0, hB h1]
  have hsep : ∀ {b b'}, (γ (endTime b)).proj = (γ (endTime b')).proj → b = b' := fun {b b'} he => by
    have e := hinj (endTime_mem_Icc b) (endTime_mem_Icc b') (congrArg Prod.fst he)
    cases b <;> cases b' <;> simp_all [endTime]
  have hmem : ∀ b, (γ (endTime b)).proj ∈ W.carrier := fun b => by
    refine ⟨⟨(γ (endTime b)).proj, (1 : ℝ) • curveVelocity γ (Icc 0 1) (endTime b),
      (1 : ℝ) • (γ (endTime b)).2 + (0 : ℝ) • curveVelocity γ (Icc 0 1) (endTime b)⟩, ?_, rfl⟩
    rw [hf]
    exact Or.inr (mem_iUnion.2
      ⟨0, endTime b, endTime_mem_Icc b, 1, 1, 0, one_pos, one_pos, rfl⟩)
  refine ⟨(γ 0).proj, (γ 1).proj, h0, h1, hmem false, hmem true, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    exact ⟨hbd false, (0, false), rfl, rfl⟩
  · rw [hs]
    exact ⟨hbd true, (0, true), rfl, rfl⟩
  · refine fun L hL hmem' => ⟨hL, 0, 1, _, _, hp, hf, fun p d => ?_⟩
    rw [hmem']
    constructor
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
      · exact ⟨hbd false, (0, false), rfl, rfl⟩
      · exact ⟨hbd true, (0, true), rfl, rfl⟩
    · rintro ⟨-, ⟨l, b⟩, rfl, rfl⟩
      cases b
      exacts [Or.inl rfl, Or.inr rfl]
  · intro W' i j hf' hv' hi hj
    obtain ⟨u, hu⟩ := exists_webStates_eq hp (fun _ b => bif b then t else s) (hf'.trans hf)
    have key : ∀ b k, (γ (endTime b)).proj ∈ W'.states k → u 0 b = k := fun b k hk => by
      rw [hu] at hk
      obtain ⟨-, ⟨l, b'⟩, hx, rfl⟩ := hk
      rw [hend] at hx
      rw [hsep hx, Subsingleton.elim l 0]
    refine ⟨γ, hp, hf'.trans hf, hv'.trans hv, ?_, h0, h1, hinj, hup⟩
    rw [hu]
    congr 1
    funext l b
    rw [Subsingleton.elim l 0]
    cases b
    exacts [key false i hi, key true j hj]

end Ends

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}
  {P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} {A₀ A₁ : Set (EuclideanHalfSpace 2)}
  {d : Bool} {i j : Fin n}

/-- **The entries of a simple arc of the half-plane**: its lower end `lo`, of direction `d`, and
its higher end `hi` form its word, and stated anew it has the constant of the trivial arc or
zero. -/
theorem exists_value_of_isSimpleArc (hε : IsEvaluation ε)
    (hA : A₀ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : A₁ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hy : ∀ a ∈ A₀, ∀ b ∈ A₁, a.1 1 < b.1 1)
    (hh : ∀ z ∈ P.carrier, ∀ z' ∈ P.carrier, z.1 ∈ A₀ → z'.1 ∈ A₁ → z.2 < z'.2)
    (h : P.IsSimpleArc (bif d then A₀ else A₁) (bif d then A₁ else A₀)
      (bif d then i else j) (bif d then j else i)) :
    ∃ lo hi : EuclideanHalfSpace 2 × ℝ, lo.1 ∈ A₀ ∧ hi.1 ∈ A₁ ∧
      lo ∈ P.states i ∧ hi ∈ P.states j ∧
      (∀ L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool), L.leaves = [(lo, d), (hi, !d)] →
        IsEndWord P L) ∧
      ∀ (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) (k l : Fin n), W.frames = P.frames →
        W.vertices = P.vertices → lo ∈ W.states k → hi ∈ W.states l →
          ε (StatedSLnSkein.mk halfPlaneOrientation R v W) =
            if l = k.rev then (wallConst v k : R) else 0 := by
  have hcarrier : ∀ W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n, W.frames = P.frames →
      W.carrier = P.carrier := fun W hW => by rw [FramedWeb.carrier, FramedWeb.carrier, hW]
  have hval : ∀ k l : Fin n,
      ε (if k = Fin.rev l then (FramedWeb.arcConstant n v k : R) • 1 else 0) =
        if l = k.rev then (wallConst v k : R) else 0 := fun k l => by
    rw [apply_ite ε, map_smul, hε.map_one, map_zero, smul_eq_mul, mul_one,
      FramedWeb.arcConstant_eq_wallConst]
    exact if_congr (eq_comm.trans Fin.rev_eq_iff) rfl rfl
  cases d
  · obtain ⟨z, z', hz, hz', hzc, hzc', hs, hs', hL, hre⟩ := exists_ends_of_isSimpleArc h hB hA
    refine ⟨z', z, hz', hz, hs', hs, fun L e => hL L ?_ fun p => ?_, fun W k l hf hv hk hl => ?_⟩
    · rw [e]
      exact List.pairwise_pair.2 (hh z' hzc' z hzc hz' hz)
    · rw [e, List.mem_pair, or_comm]
      rfl
    · rw [StatedSLnSkein.mk_of_isSimpleArc_of_gt hB hA (hre W l k hf hv hl hk)
        (fun b hb a ha => hy a ha b hb) ?_]
      · exact hval k l
      · rw [hcarrier W hf]
        exact fun x hx y hy' hxB hyA => hh y hy' x hx hyA hxB
  · obtain ⟨z, z', hz, hz', hzc, hzc', hs, hs', hL, hre⟩ := exists_ends_of_isSimpleArc h hA hB
    refine ⟨z, z', hz, hz', hs, hs', fun L e => hL L ?_ fun p => ?_, fun W k l hf hv hk hl => ?_⟩
    · rw [e]
      exact List.pairwise_pair.2 (hh z hzc z' hzc' hz hz')
    · rw [e, List.mem_pair]
      rfl
    · rw [StatedSLnSkein.mk_of_isSimpleArc_of_lt hA hB (hre W k l hf hv hk hl) hy ?_]
      · exact hval k l
      · rw [hcarrier W hf]
        exact hh

/-- The pairing of the empty word with itself. -/
theorem mat_pair_unit :
    mat (pairLeft (R := R) (n := n) v .unit) (PUnit.unit, PUnit.unit) PUnit.unit = 1 ∧
      mat (pairRight (R := R) (n := n) v .unit) (PUnit.unit, PUnit.unit) PUnit.unit = 1 := by
  have h : (λ_ (𝟙_ (RMat R))).hom (PUnit.unit, PUnit.unit) PUnit.unit = (1 : R) := by
    rw [RMat.leftUnitor_hom]
    exact if_pos rfl
  exact ⟨h, h⟩

variable (T T') in
/-- The value on two bent strands over the first and the middle part. -/
theorem triangleValue_first_middle {x y : Bool}
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor (.gen x) (.tensor (.gen y) .unit)⟩)
    (hG : ∀ p q : Fin n, mat G PUnit.unit (p, (q, PUnit.unit)) =
      if q = Fin.rev p then (wallConst v p : R) else 0) (i j : Fin n) :
    triangleValue T T' (A := .gen x) (M := .gen y) (C := .unit) G i j PUnit.unit =
      T (!x) j i := by
  rw [triangleValue_eq_sum]
  show ∑ p : Fin n, ∑ r : PUnit.{1}, ∑ c : PUnit.{1}, ∑ a : Fin n,
    mat G PUnit.unit (a, (j, c)) • ((capMat v (p, a) PUnit.unit *
      mat (pairRight v .unit) (c, r) PUnit.unit) • ((1 : B) * T (!x) p i)) = _
  simp only [Fintype.sum_unique, PUnit.default_eq_unit]
  rw [Finset.sum_comm]
  simp [hG, (mat_pair_unit (R := R) (n := n) (v := v)).2, capMat, eq_comm (a := j),
    Fin.rev_eq_iff, smul_smul]

variable (T T') in
/-- The value on two bent strands over the middle and the last part. -/
theorem triangleValue_middle_last {x y : Bool}
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor .unit (.tensor (.gen x) (.gen y))⟩)
    (hG : ∀ p q : Fin n, mat G PUnit.unit (PUnit.unit, (p, q)) =
      if q = Fin.rev p then (wallConst v p : R) else 0) (i j : Fin n) :
    triangleValue T T' (A := .unit) (M := .gen x) (C := .gen y) G PUnit.unit i j =
      T' (!y) i j := by
  rw [triangleValue_eq_sum]
  simp only [mat_pairRight_gen]
  show ∑ p : PUnit.{1}, ∑ r : Fin n, ∑ c : Fin n, ∑ a : PUnit.{1},
    mat G PUnit.unit (a, (i, c)) • ((mat (pairLeft v .unit) (p, a) PUnit.unit *
      capMat v (c, r) PUnit.unit) • (T' (!y) r j * (1 : B))) = _
  simp [hG, (mat_pair_unit (R := R) (n := n) (v := v)).1, capMat, smul_smul]

variable (T T') in
/-- The value on two bent strands over the first and the last part. -/
theorem triangleValue_first_last {x y : Bool}
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor (.gen x) (.tensor .unit (.gen y))⟩)
    (hG : ∀ p q : Fin n, mat G PUnit.unit (p, (PUnit.unit, q)) =
      if q = Fin.rev p then (wallConst v p : R) else 0) (i j : Fin n) :
    triangleValue T T' (A := .gen x) (M := .unit) (C := .gen y) G i PUnit.unit j =
      ∑ r, (↑(wallConst v r)⁻¹ : R) • (T' (!y) r j * T (!x) r.rev i) := by
  rw [triangleValue_eq_sum]
  simp only [mat_pairRight_gen]
  show ∑ p : Fin n, ∑ r : Fin n, ∑ c : Fin n, ∑ a : Fin n,
    mat G PUnit.unit (a, (PUnit.unit, c)) • ((capMat v (p, a) PUnit.unit *
      capMat v (c, r) PUnit.unit) • (T' (!y) r j * T (!x) p i)) = _
  rw [Finset.sum_comm]
  simp [hG, capMat, smul_smul, Finset.sum_comm (γ := Fin n)]

/-- A point has only the state it is given. -/
theorem eq_of_mem_endStates {L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hL : IsEndWord P L)
    {a : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι} (ha : P.states = endStates L a)
    {q : EuclideanHalfSpace 2 × ℝ} {k l : Fin n} (hk : q ∈ P.states k)
    (hl : q ∈ endStates L a l) : k = l := by
  rw [ha] at hk
  exact endStates_disjoint L hL.1 a hk hl

/-- **An arc from the first to the middle band.** -/
theorem isTriangleImage_arc_first_middle (hε : IsEvaluation ε)
    (hA : A₀ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : A₁ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hA' : ∀ a ∈ A₀, a.1 1 < -1) (hB' : ∀ b ∈ A₁, -1 < b.1 1 ∧ b.1 1 < 0)
    (hh : ∀ z ∈ P.carrier, ∀ z' ∈ P.carrier, z.1 ∈ A₀ → z'.1 ∈ A₁ → z.2 < z'.2)
    (h : P.IsSimpleArc (bif d then A₀ else A₁) (bif d then A₁ else A₀)
      (bif d then i else j) (bif d then j else i)) :
    IsTriangleImage ε T T' P (T (!d) j i) := by
  obtain ⟨lo, hi, hlo, hhi, hsi, hsj, hL, hv⟩ := exists_value_of_isSimpleArc hε hA hB
    (fun a ha b hb => (hA' a ha).trans (hB' b hb).1) hh h
  let L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool) :=
    .tensor (.gen (lo, d)) (.tensor (.gen (hi, !d)) .unit)
  have hw : IsEndWord P L := hL L rfl
  obtain ⟨G, hG⟩ := hε.exists_isValue P L hw
  obtain ⟨⟨a, b, u⟩, hj⟩ := hw.exists_states_eq (R := R) (v := v)
  obtain rfl : i = a := eq_of_mem_endStates hw hj hsi (Or.inl ⟨rfl, rfl⟩)
  obtain rfl : j = b := eq_of_mem_endStates hw hj hsj (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hm : ∀ p q : Fin n, mat G PUnit.unit (p, (q, PUnit.unit)) =
      if q = Fin.rev p then (wallConst v p : R) else 0 := fun p q => by
    obtain ⟨W, h₁, h₂, h₃⟩ := hw.exists_restate (R := R) (v := v) (p, (q, PUnit.unit))
    rw [← hG W (p, (q, PUnit.unit)) h₁ h₂ h₃]
    exact hv W p q h₁ h₂ (by rw [h₃]; exact Or.inl ⟨rfl, rfl⟩)
      (by rw [h₃]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
  exact ⟨_, _, _, G, i, j, u,
    ⟨hw, fun p hp => (List.mem_singleton.1 hp) ▸ hA' _ hlo,
      fun p hp => (List.mem_singleton.1 hp) ▸ hB' _ hhi, fun p hp => absurd hp List.not_mem_nil⟩,
    hG, hj, (triangleValue_first_middle T T' G hm i j).symm⟩

/-- **An arc from the middle to the last band.** -/
theorem isTriangleImage_arc_middle_last (hε : IsEvaluation ε)
    (hA : A₀ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : A₁ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hA' : ∀ a ∈ A₀, -1 < a.1 1 ∧ a.1 1 < 0) (hB' : ∀ b ∈ A₁, 0 < b.1 1)
    (hh : ∀ z ∈ P.carrier, ∀ z' ∈ P.carrier, z.1 ∈ A₀ → z'.1 ∈ A₁ → z.2 < z'.2)
    (h : P.IsSimpleArc (bif d then A₀ else A₁) (bif d then A₁ else A₀)
      (bif d then i else j) (bif d then j else i)) :
    IsTriangleImage ε T T' P (T' d i j) := by
  obtain ⟨lo, hi, hlo, hhi, hsi, hsj, hL, hv⟩ := exists_value_of_isSimpleArc hε hA hB
    (fun a ha b hb => (hA' a ha).2.trans (hB' b hb)) hh h
  let L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool) :=
    .tensor .unit (.tensor (.gen (lo, d)) (.gen (hi, !d)))
  have hw : IsEndWord P L := hL L rfl
  obtain ⟨G, hG⟩ := hε.exists_isValue P L hw
  obtain ⟨⟨u, a, b⟩, hj⟩ := hw.exists_states_eq (R := R) (v := v)
  obtain rfl : i = a := eq_of_mem_endStates hw hj hsi (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain rfl : j = b := eq_of_mem_endStates hw hj hsj (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hm : ∀ p q : Fin n, mat G PUnit.unit (PUnit.unit, (p, q)) =
      if q = Fin.rev p then (wallConst v p : R) else 0 := fun p q => by
    obtain ⟨W, h₁, h₂, h₃⟩ := hw.exists_restate (R := R) (v := v) (PUnit.unit, (p, q))
    rw [← hG W (PUnit.unit, (p, q)) h₁ h₂ h₃]
    exact hv W p q h₁ h₂ (by rw [h₃]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
      (by rw [h₃]; exact Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hX := triangleValue_middle_last T T' G hm i j
  rw [Bool.not_not] at hX
  exact ⟨_, _, _, G, u, i, j,
    ⟨hw, fun p hp => absurd hp List.not_mem_nil,
      fun p hp => (List.mem_singleton.1 hp) ▸ hA' _ hlo,
      fun p hp => (List.mem_singleton.1 hp) ▸ hB' _ hhi⟩,
    hG, hj, hX.symm⟩

/-- **An arc from the first to the last band.** -/
theorem isTriangleImage_arc_first_last (hε : IsEvaluation ε)
    (hA : A₀ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : A₁ ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hA' : ∀ a ∈ A₀, a.1 1 < -1) (hB' : ∀ b ∈ A₁, 0 < b.1 1)
    (hh : ∀ z ∈ P.carrier, ∀ z' ∈ P.carrier, z.1 ∈ A₀ → z'.1 ∈ A₁ → z.2 < z'.2)
    (h : P.IsSimpleArc (bif d then A₀ else A₁) (bif d then A₁ else A₀)
      (bif d then i else j) (bif d then j else i)) :
    IsTriangleImage ε T T' P
      (∑ r, (↑(wallConst v r)⁻¹ : R) • (T' d r j * T (!d) r.rev i)) := by
  obtain ⟨lo, hi, hlo, hhi, hsi, hsj, hL, hv⟩ := exists_value_of_isSimpleArc hε hA hB
    (fun a ha b hb => (hA' a ha).trans (by linarith [hB' b hb])) hh h
  let L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool) :=
    .tensor (.gen (lo, d)) (.tensor .unit (.gen (hi, !d)))
  have hw : IsEndWord P L := hL L rfl
  obtain ⟨G, hG⟩ := hε.exists_isValue P L hw
  obtain ⟨⟨a, u, b⟩, hj⟩ := hw.exists_states_eq (R := R) (v := v)
  obtain rfl : i = a := eq_of_mem_endStates hw hj hsi (Or.inl ⟨rfl, rfl⟩)
  obtain rfl : j = b := eq_of_mem_endStates hw hj hsj (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hm : ∀ p q : Fin n, mat G PUnit.unit (p, (PUnit.unit, q)) =
      if q = Fin.rev p then (wallConst v p : R) else 0 := fun p q => by
    obtain ⟨W, h₁, h₂, h₃⟩ := hw.exists_restate (R := R) (v := v) (p, (PUnit.unit, q))
    rw [← hG W (p, (PUnit.unit, q)) h₁ h₂ h₃]
    exact hv W p q h₁ h₂ (by rw [h₃]; exact Or.inl ⟨rfl, rfl⟩)
      (by rw [h₃]; exact Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hX := triangleValue_first_last T T' G hm i j
  rw [Bool.not_not] at hX
  exact ⟨_, _, _, G, i, u, j,
    ⟨hw, fun p hp => (List.mem_singleton.1 hp) ▸ hA' _ hlo,
      fun p hp => absurd hp List.not_mem_nil,
      fun p hp => (List.mem_singleton.1 hp) ▸ hB' _ hhi⟩,
    hG, hj, hX.symm⟩

end Skein.SLnTriangle

namespace SLnTriangle

open Skein Skein.SLnTriangle Surface

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The entries of a turn followed by a crossing. -/
theorem sum_wallConst_mul_crossWeight (v : Rˣ) (x : Bool) (c d : Fin n) :
    ∑ a, (wallConst v a : R) * crossWeight v x (!x) a a.rev c d =
      if d = c.rev then (↑(curlConst n v)⁻¹ : R) * (wallConst v c : R) else 0 := by
  have h := congrFun (congrFun (cupMat_crossing (n := n) v x) PUnit.unit) (c, d)
  rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply] at h
  simp only [cupMat, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, mul_ite, mul_zero] at h
  exact h

variable {B : Type*} [Ring B] [Algebra R B] {q : Rˣ} {z : (SmallVertex n → ℤ) → B}

/-- The bottom matrices at the corners `2` and `0`, bent, give the top matrix at the corner `0`. -/
theorem sum_bent_arcs (hz : IsQuiverFamily n q z) (hn : 0 < n) (s t : Fin n) :
    ∑ r, (↑(wallConst (q ^ n) r)⁻¹ : R) •
        (bottomMatrix n (cornerFamily z 2) s r * bottomMatrix n (cornerFamily z 0) r.rev t) =
      topMatrix n (cornerFamily z 0) s t := by
  have hy := hz.isMonomialFamily (R := R) 2
  have h := fun I => sum_top_mul_bottom (R := R) hy hn I t.rev
  simp only [cornerFamily_comp_rotate, show (2 : Fin 3) + 1 = 0 from rfl, Fin.rev_rev] at h
  have h' : ∀ I, ∑ r, ((wallConst (q ^ n) I * (wallConst (q ^ n) r)⁻¹ : Rˣ) : R) •
      (topMatrix n (cornerFamily z 2) I r * bottomMatrix n (cornerFamily z 0) r.rev t) =
        if I = t.rev then 1 else 0 := fun I => by
    rcases eq_or_ne I t.rev with rfl | hI
    · exact h t.rev
    · have e := congrArg
        (((wallConst (q ^ n) I * (wallConst (q ^ n) t.rev)⁻¹ : Rˣ) : R) • ·) (h I)
      simp only [if_neg hI, smul_zero, Finset.smul_sum, smul_smul, ← Units.val_mul] at e
      rw [if_neg hI]
      refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) e
      congr 2
      group
  calc _ = ∑ I, topMatrix n (cornerFamily z 0) s I.rev *
        ∑ r, ((wallConst (q ^ n) I * (wallConst (q ^ n) r)⁻¹ : Rˣ) : R) •
          (topMatrix n (cornerFamily z 2) I r * bottomMatrix n (cornerFamily z 0) r.rev t) := by
        simp only [Finset.mul_sum, mul_smul_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [bottomMatrix_eq_sum (R := R) hy hn s r, Finset.sum_mul, Finset.smul_sum]
        simp only [cornerFamily_comp_rotate, show (2 : Fin 3) + 1 = 0 from rfl, smul_mul_assoc,
          mul_assoc, smul_smul, Units.val_mul]
        exact Finset.sum_congr rfl fun I _ => by rw [mul_comm]
    _ = _ := by simp only [h', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Fin.rev_rev]

/-- The top matrices at the corners `1` and `2`, bent, give the bottom matrix at the corner `1`. -/
theorem sum_bent_arcs_rev (hz : IsQuiverFamily n q z) (hn : 0 < n) (s t : Fin n) :
    ∑ r, (↑(wallConst (q ^ n) r)⁻¹ : R) •
        (topMatrix n (cornerFamily z 1) r s * topMatrix n (cornerFamily z 2) t r.rev) =
      bottomMatrix n (cornerFamily z 1) t s := by
  have hx : ∀ I, topMatrix n (cornerFamily z 2) t I.rev * topMatrix n (cornerFamily z 1) I s =
      ∑ p', ∑ r', crossWeight (q ^ n) false true p' r' I I.rev •
        (topMatrix n (cornerFamily z 1) r' s * topMatrix n (cornerFamily z 2) t p') := fun I =>
    isExchange_gen_iff.1 (isExchange_cornerArcs (a := 2) hz hn (.gen false) (.gen true))
      I I.rev t s
  have hc : ∀ p' r' : Fin n, ∑ I : Fin n, (wallConst (q ^ n) I : R) *
      crossWeight (q ^ n) false true p' r' I I.rev =
        if r' = Fin.rev p' then (↑(wallConst (q ^ n) r')⁻¹ : R) else 0 := fun p' r' => by
    simp only [crossWeight_comm (q ^ n) false true p' r']
    refine (sum_wallConst_mul_crossWeight (q ^ n) false p' r').trans ?_
    split_ifs with e
    · subst e
      rw [← wallConst_mul_rev_eq_curlConst (q ^ n) p', ← Units.val_mul]
      congr 1
      group
    · rfl
  rw [bottomMatrix_eq_sum (R := R) (hz.isMonomialFamily 1) hn t s]
  simp only [cornerFamily_comp_rotate, show (1 : Fin 3) + 1 = 2 from rfl, hx, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hc, ite_smul, zero_smul]
  rw [Fintype.sum_eq_single r'.rev fun p' hp' => if_neg fun e => hp' (by rw [e, Fin.rev_rev]),
    if_pos (Fin.rev_rev r').symm]

universe u

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {E : Type*} {τ : IdealTriangulation D Unit E} {w : Rˣ}

/-- **The images of the simple arcs of the triangle** are the values of the quantum trace. -/
theorem triangleImage_of_isSimpleArc {o : Manifold.Orientation (𝓡∂ 2) D}
    {ι : D → EuclideanHalfSpace 2} (hι : IsBandModel o ι)
    (hside : Function.Injective (τ.side ()))
    (hband : ∀ x ∈ (𝓡∂ 2).boundary D, ∀ k,
      x ∈ τ.edgeSet (τ.side () k) ↔ bandValue ((ι x).1 1) = sideBand k) (hn : 0 < n)
    {ε : StatedSLnSkein n halfPlaneOrientation R (w ^ n) →ₗ[R] R} (hε : IsEvaluation ε)
    (a : Fin 3) (s t : Fin n) (U : Skein.FramedWeb (𝓡∂ 2) D n) :
    let z := fun K => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ () K)
    (U.IsSimpleArc (τ.edgeSet (τ.side () a)) (τ.edgeSet (τ.side () (a + 2))) s t →
      hι.triangleImage ε (firstCornerArcs z 2) (lastCornerArcs z (2 + 2)) U =
        slnCornerValue w τ () a s t) ∧
    (U.IsSimpleArc (τ.edgeSet (τ.side () (a + 2))) (τ.edgeSet (τ.side () a)) t s →
      hι.triangleImage ε (firstCornerArcs z 2) (lastCornerArcs z (2 + 2)) U =
        slnReverseCornerValue w τ () a s t) := by
  have := τ.t2Space
  intro z
  have hz : IsQuiverFamily n w z := isQuiverFamily_triangleExponent w τ ()
    (fun g => Subsingleton.elim g ()) (τ.smallVertex_injective hside)
  have hg := hι.isBandHeight_bandAngle
  have hbd : ∀ k, τ.edgeSet (τ.side () k) ⊆ (𝓡∂ 2).boundary D := fun k x hx =>
    τ.mem_boundary_iff.2 ⟨_, IdealTriangulation.isBoundaryEdge_of_injective (T := τ)
      (fun p q h => Prod.ext rfl (hside h)) _, hx⟩
  have hval : ∀ k x, x ∈ τ.edgeSet (τ.side () k) → bandValue ((ι x).1 1) = sideBand k :=
    fun k x hx => (hband x (hbd k hx) k).1 hx
  have hpi := Real.pi_pos
  have him := fun k => hι.image_subset_boundary (hbd k)
  have h2 : ∀ y ∈ ι '' τ.edgeSet (τ.side () 2), y.1 1 < -1 := by
    rintro _ ⟨x, hx, rfl⟩
    have := hval 2 x hx
    by_contra hlt
    simp only [bandValue, sideBand, if_neg hlt] at this
    split_ifs at this <;> simp at this
    linarith
  have h1 : ∀ y ∈ ι '' τ.edgeSet (τ.side () 1), -1 < y.1 1 ∧ y.1 1 < 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have := hval 1 x hx
    have hne := hι.ne_puncture x ((hι.boundary_iff x).1 (hbd 1 hx))
    simp only [bandValue, sideBand] at this
    split_ifs at this with c1 c2 <;> simp [hpi.ne'] at this
    exact ⟨lt_of_le_of_ne (le_of_not_gt c1) (Ne.symm hne.2), c2⟩
  have h0 : ∀ y ∈ ι '' τ.edgeSet (τ.side () 0), 0 < y.1 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have := hval 0 x hx
    have hne := hι.ne_puncture x ((hι.boundary_iff x).1 (hbd 0 hx))
    simp only [bandValue, sideBand] at this
    split_ifs at this with c1 c2 <;> simp at this
    · linarith
    · exact absurd this.symm hpi.ne'
    · exact lt_of_le_of_ne (le_of_not_gt c2) (Ne.symm hne.1)
  have hlt : ∀ k l, sideBand k < sideBand l → ∀ z' ∈ ((hι.isPushMap hg).pushWeb U).carrier,
      ∀ z'' ∈ ((hι.isPushMap hg).pushWeb U).carrier, z'.1 ∈ ι '' τ.edgeSet (τ.side () k) →
        z''.1 ∈ ι '' τ.edgeSet (τ.side () l) → z'.2 < z''.2 := fun k l hkl =>
    hι.snd_lt_of_mem_pushWeb hg (hbd k) (hbd l) fun x hx y hy => by
      rwa [hval k x hx, hval l y hy]
  have hAM := hlt 2 1 (by simp [sideBand, hpi])
  have hMC := hlt 1 0 (by simp [sideBand, hpi])
  have hAC := hlt 2 0 (by simp [sideBand]; linarith)
  constructor <;> intro hU <;> have hP := hι.isSimpleArc_pushWeb hg hU
  · rw [slnCornerValue_eq_topMatrix]
    fin_cases a
    · refine (hι.triangleImage_eq hε hg U (isTriangleImage_arc_first_last (d := false) (i := t)
        (j := s) hε (him 2) (him 0) h2 h0 hAC hP)).trans ?_
      exact sum_bent_arcs hz hn s t
    · exact hι.triangleImage_eq hε hg U (isTriangleImage_arc_middle_last (d := true) (i := s)
        (j := t) hε (him 1) (him 0) h1 h0 hMC hP)
    · exact hι.triangleImage_eq hε hg U (isTriangleImage_arc_first_middle (d := true) (i := s)
        (j := t) hε (him 2) (him 1) h2 h1 hAM hP)
  · rw [slnReverseCornerValue_eq_bottomMatrix]
    fin_cases a
    · refine (hι.triangleImage_eq hε hg U (isTriangleImage_arc_first_last (d := true) (i := t)
        (j := s) hε (him 2) (him 0) h2 h0 hAC hP)).trans ?_
      exact sum_bent_arcs_rev hz hn s t
    · exact hι.triangleImage_eq hε hg U (isTriangleImage_arc_middle_last (d := false) (i := s)
        (j := t) hε (him 1) (him 0) h1 h0 hMC hP)
    · exact hι.triangleImage_eq hε hg U (isTriangleImage_arc_first_middle (d := false) (i := s)
        (j := t) hε (him 2) (him 1) h2 h1 hAM hP)

end SLnTriangle

end
