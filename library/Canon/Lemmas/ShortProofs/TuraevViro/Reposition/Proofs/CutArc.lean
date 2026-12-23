/-
The arcs of cut pants and cut cylinders, as paths of edges.
-/
import Canon.Lemmas.Bordism.ProductChart
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.InteriorPieces
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.ArcHalves
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceAnnulus
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PiecePants

/-!
# Paths along the arcs of a cut pair of pants

On a pair of pants cut through the arcs of the braiding, the first two arcs are paths of edges.
Their points lie in the closed lower half of the model, off the outgoing end after the start and
off the incoming ends before the finish.  On the cylinder cut through the arcs of the twist, the
first arc runs over the mark: the paths which the seamed trees ask for.

## Main results

* `cutPath_mem_faces`, `cutPath_injective`, `cutPath_vertex`: arcs of cut surfaces are paths of
  edges.
* `cutArc_lower`, `cutAxis_lower`: **their points** in the pants and in the cylinder.
-/

open Set Function Manifold BordismB AbstractSimplicialComplex TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Cut

variable {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {κ : Type} {q : κ → M.carrier} {U : SurfaceTriangulation false S q} {n k N : ℕ}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier}
  {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices} (hcut : IsCutThrough U ℓ γ N φ v)
include hcut

/-- The steps along an arc are edges. -/
theorem cutPath_mem_faces (i : Fin k) (d : Fin N) :
    ({v i (d.castSucc : ℕ), v i (d.succ : ℕ)} : Finset _) ∈ U.triangulation.faces := by
  simpa using (hcut.arc i d d.isLt).2.1

/-- A point of a step is the point of the arc with its parameter. -/
theorem cutPath_point {i : Fin k} {d : Fin N} {u : Fin U.triangulation.numVertices → ℝ}
    (hu : u ∈ closedFace {v i (d.castSucc : ℕ), v i (d.succ : ℕ)})
    (hU : u ∈ U.triangulation.complex.stdRealization) :
    ∃ s ∈ Icc (0 : ℝ) 1, u = Pi.single (v i d) (1 - s) + Pi.single (v i (d + 1)) s ∧
      U.triangulation.toHomeomorph ⟨u, hU⟩ = γ i ((d + s) / N) := by
  obtain ⟨hne, -, hpt⟩ := hcut.arc i d d.isLt
  simp only [Fin.val_castSucc, Fin.val_succ] at hu
  have hsum : u (v i d) + u (v i (d + 1)) = 1 := by
    rw [← hu.1.2, Finset.sum_eq_add _ _ hne
      (fun j _ hj => hu.2 j (by simp [hj.1, hj.2])) (by simp) (by simp)]
  have e : u = Pi.single (v i d) (1 - u (v i (d + 1))) + Pi.single (v i (d + 1))
      (u (v i (d + 1))) := by
    funext j
    by_cases e1 : j = v i d
    · subst e1
      simp [hne]
      linarith
    by_cases e2 : j = v i (d + 1)
    · subst e2
      simp [hne.symm]
    simp [e1, e2, hu.2 j (by simp [e1, e2])]
  refine ⟨u (v i (d + 1)), ⟨hu.1.1 _, by linarith [hu.1.1 (v i d)]⟩, e, ?_⟩
  refine (congrArg U.triangulation.toHomeomorph (Subtype.ext e)).trans
    (hpt _ ⟨hu.1.1 _, by linarith [hu.1.1 (v i d)]⟩ (e ▸ hU))

/-- The parameter of a point of a step is `0` only at the first vertex, `1` only at the last. -/
theorem cutPath_param {i : Fin k} {d : Fin N} {u : Fin U.triangulation.numVertices → ℝ}
    (hu : u ∈ closedFace {v i (d.castSucc : ℕ), v i (d.succ : ℕ)})
    (hU : u ∈ U.triangulation.complex.stdRealization) :
    ∃ t ∈ Icc (0 : ℝ) 1, U.triangulation.toHomeomorph ⟨u, hU⟩ = γ i t ∧
      (t = 0 → u = Pi.single (v i 0) 1) ∧ (t = 1 → u = Pi.single (v i N) 1) := by
  obtain ⟨s, hs, e, hpt⟩ := cutPath_point hcut hu hU
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt d.isLt
  have hd : ((d : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast d.isLt
  refine ⟨_, ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hs.1) hN.le,
      (div_le_one hN).2 (by linarith [hs.2])⟩, hpt, fun h0 => ?_, fun h1 => ?_⟩
  · have h0' : ((d : ℕ) : ℝ) + s = 0 := by
      rcases div_eq_zero_iff.1 h0 with h | h
      exacts [h, absurd h hN.ne']
    have hd0 : (d : ℕ) = 0 := by
      have : ((d : ℕ) : ℝ) = 0 := le_antisymm (by linarith [hs.1]) (Nat.cast_nonneg _)
      exact_mod_cast this
    obtain rfl : s = 0 := by rw [hd0, Nat.cast_zero, zero_add] at h0'; exact h0'
    simp [e, hd0]
  · rw [div_eq_one_iff_eq hN.ne'] at h1
    obtain rfl : s = 1 := le_antisymm hs.2 (by linarith)
    have hdN : (d : ℕ) + 1 = N := by exact_mod_cast h1
    simp [e, hdN]

/-- A vertex of an arc is the point of the arc with its parameter. -/
theorem cutPath_vertex (hN : 0 < N) (i : Fin k) {c : ℕ} (hc : c ≤ N) :
    ∃ hy : Pi.single (v i c) (1 : ℝ) ∈ U.triangulation.complex.stdRealization,
      U.triangulation.toHomeomorph ⟨_, hy⟩ = γ i (c / N) := by
  rcases hc.eq_or_lt with hcN | hlt
  · rw [hcN]
    obtain ⟨-, hf, hpt⟩ := hcut.arc i (N - 1) (by omega)
    have e : (Pi.single (v i (N - 1)) (1 - 1) + Pi.single (v i (N - 1 + 1)) 1 :
        Fin U.triangulation.numVertices → ℝ) = Pi.single (v i N) 1 := by
      simp [Nat.sub_add_cancel hN]
    have hy : Pi.single (v i N) (1 : ℝ) ∈ U.triangulation.complex.stdRealization :=
      mem_iUnion₂.2 ⟨_, hf, single_mem_closedFace (by simp [Nat.sub_add_cancel hN])⟩
    refine ⟨hy, (congrArg U.triangulation.toHomeomorph (Subtype.ext e.symm)).trans
      ((hpt 1 (right_mem_Icc.2 zero_le_one) (e.symm ▸ hy)).trans ?_)⟩
    show γ i (((N - 1 : ℕ) + 1) / N) = _
    rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
  · obtain ⟨-, hf, hpt⟩ := hcut.arc i c hlt
    have e : (Pi.single (v i c) (1 - 0) + Pi.single (v i (c + 1)) 0 :
        Fin U.triangulation.numVertices → ℝ) = Pi.single (v i c) 1 := by simp
    have hy : Pi.single (v i c) (1 : ℝ) ∈ U.triangulation.complex.stdRealization :=
      mem_iUnion₂.2 ⟨_, hf, single_mem_closedFace (by simp)⟩
    refine ⟨hy, (congrArg U.triangulation.toHomeomorph (Subtype.ext e.symm)).trans
      ((hpt 0 (left_mem_Icc.2 zero_le_one) (e.symm ▸ hy)).trans ?_)⟩
    simp

/-- The vertices along a simple arc are different. -/
theorem cutPath_injective (hN : 0 < N) {i : Fin k} (hγ : InjOn (γ i) (Icc 0 1)) :
    Injective fun c : Fin (N + 1) => v i c := by
  intro c c' h
  obtain ⟨h₁, e₁⟩ := cutPath_vertex hcut hN i (Nat.lt_succ_iff.1 c.isLt)
  obtain ⟨h₂, e₂⟩ := cutPath_vertex hcut hN i (Nat.lt_succ_iff.1 c'.isLt)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : Fin (N + 1), ((c : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun c =>
    ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast Nat.lt_succ_iff.1 c.isLt)⟩
  have e : γ i ((c : ℕ) / N) = γ i ((c' : ℕ) / N) := e₁.symm.trans
    ((congrArg U.triangulation.toHomeomorph
      (Subtype.ext (congrArg (fun w => Pi.single w (1 : ℝ)) h))).trans e₂)
  exact Fin.ext (Nat.cast_injective (R := ℝ)
    ((div_left_inj' hN'.ne').1 (hγ (hmem c) (hmem c') e)))

end Cut

variable {f : BordismB (circle.sum circle) circle} {κ : Type}
  {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
  {U : SurfaceTriangulation false f.bendIn q} {γ : Fin 3 → ℝ → f.bendIn.carrier} {N : ℕ}
  {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
  {ι : f.carrier → ℂ} (hι : IsStandardPants f ι) (hcut : IsCutThrough U pantsLoops γ N φ v)
  (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))

include hγ in
/-- The arcs are simple. -/
theorem injOn_cutArc (i : Fin 3) : InjOn (γ i) (Icc (0 : ℝ) 1) := fun s hs t ht e => by
  have e' : braidArc i s = braidArc i t := by rw [hγ i s hs, hγ i t ht, e]
  unfold braidArc at e'
  linarith [Complex.ofReal_inj.1 (slopingHalfTwist.injective.iterate _ e')]

include hι hγ in
/-- Between its ends an arc is on neither end of the pants. -/
theorem cutArc_inner (i : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∀ z, (γ i t : f.carrier) ≠ f.inCollar (halfLineMk 0, z)) ∧
      ∀ z, (γ i t : f.carrier) ≠ f.outCollar (halfLineMk 0, z) := by
  refine (BordismPresentation.Generation.isInteriorPoint_iff_notMem f (γ i t : f.carrier)).1
    ((isInteriorPoint_iff_mem_interior_range' (X := f.carrier) hι.1.2.1.continuous hι.1.1
      (γ i t)).2 ?_)
  rw [← hγ i t (Ioo_subset_Icc_self ht), hι.2.1]
  exact braidArc_mem_interior i ht

include hι hcut hγ in
/-- **The points of the first two arcs** are not above the axis, off the outgoing end after the
start and off the incoming ends before the finish. -/
theorem cutArc_lower {i : Fin 3} (hi : i ≠ 2)
    (h₁ : ∃ z, (γ i 1 : f.carrier) = f.inCollar (halfLineMk 0, z))
    (h₀ : ∃ z, (γ i 0 : f.carrier) = f.outCollar (halfLineMk 0, z))
    {d : Fin N} {u : Fin U.triangulation.numVertices → ℝ}
    (hu : u ∈ closedFace {v i (d.castSucc : ℕ), v i (d.succ : ℕ)})
    (hU : u ∈ U.triangulation.complex.stdRealization) :
    (ι (U.triangulation.toHomeomorph ⟨u, hU⟩)).im ≤ 0 ∧
      (u ≠ Pi.single (v i 0) 1 →
        ∀ z, (U.triangulation.toHomeomorph ⟨u, hU⟩ : f.carrier) ≠
          f.outCollar (halfLineMk 0, z)) ∧
      (u ≠ Pi.single (v i N) 1 →
        ∀ z, (U.triangulation.toHomeomorph ⟨u, hU⟩ : f.carrier) ≠
          f.inCollar (halfLineMk 0, z)) := by
  obtain ⟨t, ht, hpt, hstart, hfinish⟩ := cutPath_param hcut hu hU
  rw [hpt]
  refine ⟨by rw [← hγ i _ ht]; exact im_braidArc_nonpos hi ht, fun h z e' => ?_,
    fun h z e' => ?_⟩
  · rcases ht.2.eq_or_lt with rfl | h'
    · obtain ⟨w, hw⟩ := h₁
      rw [hw] at e'
      exact f.inCollar_ne_outCollar _ _ e'
    · exact (cutArc_inner hι hγ i ⟨ht.1.lt_of_ne fun h'' => h (hstart h''.symm), h'⟩).2 z e'
  · rcases ht.1.eq_or_lt with rfl | h'
    · obtain ⟨w, hw⟩ := h₀
      rw [hw] at e'
      exact f.inCollar_ne_outCollar _ _ e'.symm
    · exact (cutArc_inner hι hγ i ⟨h', ht.2.lt_of_ne fun h'' => h (hfinish h'')⟩).1 z e'

section Axis

variable {p : κ → (circle.sum circle.reverse).carrier}
  {U₁ : SurfaceTriangulation false (cylinder circle).bendIn p}
  {γ₁ : Fin 2 → ℝ → (cylinder circle).bendIn.carrier}
  {φ₁ : Fin (2 * N) → Fin U₁.triangulation.numVertices}
  {v₁ : Fin 2 → ℕ → Fin U₁.triangulation.numVertices}
  (hcut₁ : IsCutThrough U₁ annulusLoops γ₁ N φ₁ v₁)
  (hγ₁ : ∀ t ∈ Icc (0 : ℝ) 1,
    twistArc 0 t = annulusModel (S := cylinder circle) (cylinderDiffeomorph circle).symm (γ₁ 0 t))

include hγ₁ in
/-- The first arc of the twist runs once along the segment over the mark. -/
theorem cutAxis_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cylinderDiffeomorph circle (γ₁ 0 t) = (⟨t, ht⟩, (1 : Circle)) := by
  refine injective_annulusPoint ?_
  have h := hγ₁ t ht
  rw [twistArc_zero] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rfl
  · simp [annulusPoint]

include hγ₁ in
/-- The first arc of the twist is simple. -/
theorem injOn_cutAxis : InjOn (γ₁ 0) (Icc (0 : ℝ) 1) := fun s hs t ht e => by
  have e' := congrArg (fun z => ((cylinderDiffeomorph circle z).1 : ℝ)) e
  simp only [cutAxis_apply hγ₁ hs, cutAxis_apply hγ₁ ht] at e'
  exact e'

include hcut₁ hγ₁ in
/-- **The points of the first arc of the twist** are over the mark, and only its first vertex is
on the incoming end. -/
theorem cutAxis_lower {d : Fin N} {u : Fin U₁.triangulation.numVertices → ℝ}
    (hu : u ∈ closedFace {v₁ 0 (d.castSucc : ℕ), v₁ 0 (d.succ : ℕ)})
    (hU : u ∈ U₁.triangulation.complex.stdRealization) :
    (cylinderDiffeomorph circle
        (U₁.triangulation.toHomeomorph ⟨u, hU⟩ : (cylinder circle).carrier)).2 = (1 : Circle) ∧
      (u ≠ Pi.single (v₁ 0 0) 1 →
        (U₁.triangulation.toHomeomorph ⟨u, hU⟩ : (cylinder circle).carrier) ≠
          (cylinder circle).inCollar (halfLineMk 0, (1 : Circle))) := by
  obtain ⟨t, ht, hpt, hstart, -⟩ := cutPath_param hcut₁ hu hU
  rw [hpt]
  refine ⟨congrArg Prod.snd (cutAxis_apply hγ₁ ht), fun hne e => hne (hstart ?_)⟩
  let z₀ : Icc (0 : ℝ) 1 × circle.carrier := (⟨0, left_mem_Icc.2 zero_le_one⟩, (1 : Circle))
  have e₀ : (cylinder circle).inCollar (halfLineMk 0, (1 : Circle)) =
      (cylinderDiffeomorph circle).symm z₀ :=
    (isProduct_cylinder circle).2.1 _ _ _
      (by simp only [Manifold.halfLineMk]; norm_num)
  exact congrArg (fun z : Icc (0 : ℝ) 1 × circle.carrier => (z.1 : ℝ))
    ((cutAxis_apply hγ₁ ht).symm.trans ((congrArg (cylinderDiffeomorph circle) (e.trans e₀)).trans
      ((cylinderDiffeomorph circle).apply_symm_apply z₀)))

end Axis

end ShortProofs.TuraevViroExtended
