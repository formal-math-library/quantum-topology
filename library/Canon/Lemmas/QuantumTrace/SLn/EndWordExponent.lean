/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.DisjointFaces
import Canon.Lemmas.QuantumTrace.SLn.TriangleBalance
import Canon.Lemmas.Skein.SLnTriangle.ModelBand
import Canon.Lemmas.Skein.SLnTriangle.TriangleInvariance
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# The exponents of the image of a web

A band map carries the ends of a web over a side of the triangle to the ends over one interval of
the wall, with their directions and states.  So the word of these ends prescribes on the side the
exponents that the ends of the web prescribe, and the image of a web is homogeneous when the rows
of the evaluation are balanced.

## Main statements

* `SLnTriangle.wordExponent_eq_endSum`: the two prescriptions agree.
* `SLnTriangle.triangleImage_mem_span`: homogeneity of the image.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set Surface SLnSkein SLnSkein.VectorCat Skein Skein.SLnTriangle

noncomputable section

universe u

namespace SLnTriangle

variable {R : Type*} [CommRing R] {n : ℕ} {v : Rˣ} {Q : Type*}

/-- The exponent of a stated word of ends is the sum over its letters. -/
theorem wordExponent_map_eq_sum {k : Fin 3} {b : SmallVertex n} (hb : (b.1 (k + 2) : ℕ) = 0) :
    ∀ (L : Word ((Q × ℝ) × Bool)) (j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι)
      (G : (Q × ℝ) × Bool → ℤ),
      (∀ q ∈ L.leaves, ∀ i, q.1 ∈ endStates L j i →
        G q = sideExponent n i (bif q.2 then (b.1 (k + 1) : ℕ) else (b.1 k : ℕ))) →
      wordExponent v (L.map Prod.snd) j k b = (L.leaves.map G).sum
  | .unit, _, _, _ => by simp [wordExponent, signCount, Word.map, Word.leaves]
  | .gen p, i, G, hG => by
    simp only [Word.map, Word.leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rw [hG p (List.mem_singleton_self p) i ⟨rfl, rfl⟩]
    exact wordExponent_gen p.2 i hb
  | .tensor l r, j, G, hG => by
    simp only [Word.leaves, List.map_append, List.sum_append]
    rw [← wordExponent_map_eq_sum hb l j.1 G fun q hq i hi =>
        hG q (List.mem_append_left _ hq) i (Or.inl hi),
      ← wordExponent_map_eq_sum hb r j.2 G fun q hq i hi =>
        hG q (List.mem_append_right _ hq) i (Or.inr hi)]
    exact wordExponent_tensor _ _ j k b

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {E : Type*} {τ : IdealTriangulation D Unit E}

open Classical in
/-- **The word of the images of the ends over a side prescribes their exponent.** -/
theorem wordExponent_eq_endSum {nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ)}
    (hp : Skein.IsWebParam n c e) (s : Fin nE → Bool → Fin n) {Γ : D × ℝ → Q × ℝ}
    (hΓ : Function.Injective Γ) {k : Fin 3} (hk : τ.IsBoundaryEdge (τ.side () k))
    {b : SmallVertex n} (hb : (b.1 (k + 2) : ℕ) = 0) {L : Word ((Q × ℝ) × Bool)}
    (hnd : L.leaves.Nodup)
    (hL : ∀ q d, (q, d) ∈ L.leaves ↔ ∃ x, (Skein.endFrame e x).proj.1 ∈ τ.edgeSet (τ.side () k) ∧
      Γ (Skein.endFrame e x).proj = q ∧ d = !x.2)
    (j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι)
    (hj : ∀ i, endStates L j i ⊆ Γ '' Skein.webStates e s i) :
    wordExponent v (L.map Prod.snd) j k b = endSum τ e s () k b := by
  have := τ.t2Space
  let f : Fin nE × Bool → ℤ := fun x =>
    sideExponent n (s x.1 x.2) (bif x.2 then (b.1 k : ℕ) else (b.1 (k + 1) : ℕ))
  let g : Fin nE × Bool → (Q × ℝ) × Bool := fun x => (Γ (Skein.endFrame e x).proj, !x.2)
  let ends := Finset.univ.filter fun x : Fin nE × Bool =>
    (Skein.endFrame e x).proj.1 ∈ τ.edgeSet (τ.side () k)
  have hbd : ∀ x ∈ ends, (Skein.endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary D := fun x hx => by
    rw [τ.boundary_eq_iUnion_edgeSet]
    exact mem_iUnion₂.2 ⟨_, hk, (Finset.mem_filter.1 hx).2⟩
  have hinj : ∀ x y, (Skein.endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary D →
      (Skein.endFrame e y).proj = (Skein.endFrame e x).proj → y = x := fun x y hx h =>
    hp.2.2.2.2.2.2.1 y x (by rw [h]; exact hx) hx (by rw [h]) (by rw [h])
  rw [wordExponent_map_eq_sum hb L j (fun q => ∑ x ∈ ends.filter (fun x => g x = q), f x),
    ← List.sum_toFinset _ hnd]
  · exact (Finset.sum_fiberwise_of_maps_to (fun x hx => List.mem_toFinset.2
      ((hL _ _).2 ⟨x, (Finset.mem_filter.1 hx).2, rfl, rfl⟩)) f).trans rfl
  · rintro ⟨q, d⟩ hq i hi
    obtain ⟨x, hx, rfl, rfl⟩ := (hL q d).1 hq
    have hxe : x ∈ ends := Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
    obtain ⟨p, ⟨-, y, hy, rfl⟩, hp'⟩ := hj i hi
    obtain rfl := hinj x y (hbd x hxe) (hy.trans (hΓ hp'))
    rw [Finset.sum_eq_single y]
    · simp only [f]
      cases y.2 <;> rfl
    · intro z hz hne
      obtain ⟨hze, hzy⟩ := Finset.mem_filter.1 hz
      exact absurd (hinj y z (hbd y hxe) (hΓ (congrArg Prod.fst hzy))) hne
    · exact fun h => (h (Finset.mem_filter.2 ⟨hxe, rfl⟩)).elim

variable {w : Rˣ}

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] in
/-- The monomials of the small vertices of the one face. -/
theorem triangleExponent_smallVertex (hinj : Function.Injective (τ.smallVertex (n := n) ()))
    (K : SmallVertex n → ℤ) (b : SmallVertex n) :
    Skein.triangleExponent τ () K (τ.smallVertex () b) = K b := by
  classical
  rw [Skein.triangleExponent, Finset.sum_eq_single b]
  · exact if_pos rfl
  · exact fun c _ hc => if_neg fun h => hc (hinj h)
  · simp

/-- **The image of a web in the torus of the triangle is homogeneous.**  On each side it has only
the exponents prescribed by the ends, when the rows of the evaluation are balanced. -/
theorem triangleImage_mem_span {o : Manifold.Orientation (𝓡∂ 2) D}
    {ι : D → EuclideanHalfSpace 2} (hι : IsBandModel o ι)
    (hside : Function.Injective (τ.side ()))
    (hband : ∀ x ∈ (𝓡∂ 2).boundary D, ∀ k,
      x ∈ τ.edgeSet (τ.side () k) ↔ bandValue ((ι x).1 1) = sideBand k)
    {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} (hε : IsEvaluation ε)
    (hbal : ∀ W L G, IsEndWord W L → IsValue ε W L G → ∀ j, mat G PUnit.unit j ≠ 0 →
      ∃ c : ℤ, ∀ l, signCount v (L.map Prod.snd) j l = c)
    (U : Skein.FramedWeb (𝓡∂ 2) D n) {nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ)}
    {s : Fin nE → Bool → Fin n} (hp : Skein.IsWebParam n c e)
    (hf : U.frames = Skein.webFrames c e) (hs : U.states = Skein.webStates e s) :
    let z := fun K => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ () K)
    hι.triangleImage ε (firstCornerArcs z 2) (lastCornerArcs z (2 + 2)) U ∈ Submodule.span R
      (Skein.QuantumTorus.e w (τ.nForm n) '' {a | ∀ (k : Fin 3) (b : SmallVertex n),
        (b.1 (k + 2) : ℕ) = 0 → a (τ.smallVertex () b) = endSum τ e s () k b}) := by
  have := τ.t2Space
  intro z
  have hsv : Function.Injective (τ.smallVertex (n := n) ()) := τ.smallVertex_injective hside
  have hz : IsQuiverFamily n w z :=
    isQuiverFamily_triangleExponent w τ () (fun g => Subsingleton.elim g ()) hsv
  obtain ⟨A, M, C, G, sA, sM, sC, hw, hG, hj, hX⟩ := hι.isTriangleImage_triangleImage
    (T := firstCornerArcs z 2) (T' := lastCornerArcs z (2 + 2)) hε hι.isBandHeight_bandAngle U
  rw [hX]
  refine Submodule.span_le.2 ?_ (triangleValue_mem_span hz 2 (v := v) G
    (fun j => hbal _ (.tensor A (.tensor M C)) G hw.isEndWord hG j) sA sM sC)
  rintro _ ⟨K, hK, rfl⟩
  refine Submodule.subset_span ⟨_, fun k b hb => ?_, rfl⟩
  rw [triangleExponent_smallVertex hsv]
  set h := hι.isPushMap hι.isBandHeight_bandAngle
  obtain ⟨hpw, nC', nE', c', e', hp', hf', hL'⟩ := hw.isEndWord
  have hfr : Skein.webFrames c' e' = Skein.webFrames
      (fun i => IsPushMap.pushCurve (I' := 𝓡∂ 2) (bandMap ι fun x => bandAngle (ι x)) (c i))
      fun j => IsPushMap.pushCurve (I' := 𝓡∂ 2) (bandMap ι fun x => bandAngle (ι x)) (e j) := by
    rw [← hf', h.webFrames_push hp, ← hf]
    rfl
  have hleaf : ∀ q d, (q, d) ∈ (Word.tensor A (.tensor M C)).leaves ↔ ∃ x,
      (Skein.endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary D ∧
        bandMap ι (fun y => bandAngle (ι y)) (Skein.endFrame e x).proj = q ∧ d = !x.2 := by
    intro q d
    rw [hL' q d]
    constructor
    · rintro ⟨hq, y, rfl, rfl⟩
      obtain ⟨x, hx, hd⟩ := exists_endFrame_eq hp' (h.isWebParam hp) hfr hq
      rw [← hx] at hq
      exact ⟨x, (h.boundary_iff _).1 hq, hx, by rw [hd]⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      obtain ⟨y, hy, hd⟩ := exists_endFrame_eq (h.isWebParam hp) hp' hfr.symm
        ((h.boundary_iff _).2 hx)
      exact ⟨(h.boundary_iff _).2 hx, y, hy, by rw [hd]⟩
  have key : ∀ (k : Fin 3) (P : Word ((EuclideanHalfSpace 2 × ℝ) × Bool))
      (sP : ((vectorBraiding (R := R) n v).val (P.map Prod.snd)).ι), (b.1 (k + 2) : ℕ) = 0 →
      P.leaves.Nodup →
      (∀ q, q ∈ P.leaves ↔
        q ∈ (Word.tensor A (.tensor M C)).leaves ∧ bandValue (q.1.1.1 1) = sideBand k) →
      (∀ i, endStates P sP i ⊆
        endStates (R := R) (v := v) (.tensor A (.tensor M C)) (sA, (sM, sC)) i) →
      wordExponent v (P.map Prod.snd) sP k b = endSum τ e s () k b := by
    intro k P sP hb hnd hP hst
    have hke := IdealTriangulation.isBoundaryEdge_of_injective (T := τ)
      (fun p q h => Prod.ext rfl (hside h)) (τ.side () k)
    refine wordExponent_eq_endSum hp s h.injective hke hb hnd (fun q d => ?_) sP fun i => ?_
    · rw [hP (q, d), hleaf]
      constructor
      · rintro ⟨⟨x, hx, rfl, rfl⟩, hband'⟩
        exact ⟨x, (hband _ hx k).2 hband', rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩
        have hx' : (Skein.endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary D := by
          rw [τ.boundary_eq_iUnion_edgeSet]
          exact mem_iUnion₂.2 ⟨_, hke, hx⟩
        exact ⟨⟨x, hx', rfl, rfl⟩, (hband _ hx' k).1 hx⟩
    · refine (hst i).trans (subset_of_eq ?_)
      rw [← hj]
      show _ '' U.states i = _ '' _
      rw [hs]
  obtain ⟨e₁, e₂, e₃⟩ := hK b
  have hnd := hpw.imp (S := fun p q => p ≠ q) fun {p q} hpq he => lt_irrefl p.1.2 (he ▸ hpq)
  obtain ⟨hA, hMC, -⟩ := List.pairwise_append.1 hnd
  obtain ⟨hM, hC, -⟩ := List.pairwise_append.1 hMC
  have hpi := Real.pi_pos
  have hvA : ∀ p ∈ A.leaves, bandValue (p.1.1.1 1) = sideBand 2 := fun p h => by
    simp [bandValue, sideBand, hw.first p h]
  have hvM : ∀ p ∈ M.leaves, bandValue (p.1.1.1 1) = sideBand 1 := fun p h => by
    simp [bandValue, sideBand, (hw.middle p h).2, (hw.middle p h).1.not_gt]
  have hvC : ∀ p ∈ C.leaves, bandValue (p.1.1.1 1) = sideBand 0 := fun p h => by
    have := hw.last p h
    simp [bandValue, sideBand, this.not_gt, (show ¬p.1.1.1 1 < -1 by linarith)]
  have hne : Function.Injective sideBand := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [sideBand, hpi.ne'] <;> linarith
  have hmem : ∀ q, q ∈ (Word.tensor A (.tensor M C)).leaves ↔
      q ∈ A.leaves ∨ q ∈ M.leaves ∨ q ∈ C.leaves := fun q => by
    simp [Word.leaves]
  fin_cases k
  · refine (e₃ hb).trans (key 0 C sC hb hC (fun q => ?_) fun i x hx => Or.inr (Or.inr hx))
    rw [hmem]
    refine ⟨fun hq => ⟨.inr (.inr hq), hvC q hq⟩, ?_⟩
    rintro ⟨hq | hq | hq, h'⟩
    · exact absurd (hne ((hvA q hq).symm.trans h')) (by decide)
    · exact absurd (hne ((hvM q hq).symm.trans h')) (by decide)
    · exact hq
  · refine (e₂ hb).trans (key 1 M sM hb hM (fun q => ?_) fun i x hx => Or.inr (Or.inl hx))
    rw [hmem]
    refine ⟨fun hq => ⟨.inr (.inl hq), hvM q hq⟩, ?_⟩
    rintro ⟨hq | hq | hq, h'⟩
    · exact absurd (hne ((hvA q hq).symm.trans h')) (by decide)
    · exact hq
    · exact absurd (hne ((hvC q hq).symm.trans h')) (by decide)
  · refine (e₁ hb).trans (key 2 A sA hb hA (fun q => ?_) fun i x hx => Or.inl hx)
    rw [hmem]
    refine ⟨fun hq => ⟨.inl hq, hvA q hq⟩, ?_⟩
    rintro ⟨hq | hq | hq, h'⟩
    · exact hq
    · exact absurd (hne ((hvM q hq).symm.trans h')) (by decide)
    · exact absurd (hne ((hvC q hq).symm.trans h')) (by decide)

end SLnTriangle

end
