/-
The integrals of a propagator over the tori of leaves of a graph realisation.
-/
import Canon.Lemmas.Jacobi.Vacuum.Glue
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.CurveTorus
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Exists
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Model

/-!
# The leaf integrals of a realisation

For a realisation of a trivalent graph by Y-graphs, read in their planar charts, the integral of a
propagator over the torus of two leaves of different Y-graphs is one when they are the two halves
of an edge and zero otherwise, as long as the point at infinity avoids the charts.

## Main results

* `Manifold3.KKT.NormalForm.leafIntegral_planeMap`: the integrals.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Manifold Clasper

/-- The model space. -/
private abbrev Space₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- In the coordinates of the leaf the core is the unit circle, counterclockwise. -/
theorem leafCoord_leafLoop (k : Fin 3) (u : ℝ) :
    leafCoord false k (leafLoop k u) = (0, Complex.exp ((2 * π * u : ℝ) * Complex.I)) := by
  show stdFlip false (0, (starRingEnd ℂ) (slotDir k) * (leafCentre k + -slotDir k * _)) = _
  rw [mul_add, leafCentre, mul_left_comm, mul_comm _ (slotDir k), slotDir_mul_conj, mul_one,
    ← mul_assoc, mul_neg, mul_comm _ (slotDir k), slotDir_mul_conj]
  refine Prod.ext rfl ?_
  simp [stdFlip]

/-- A point of space off both circles of the Hopf link is avoided by all segments from a suitable
centre to the circles. -/
theorem exists_centre {p : Space₃} (hp : ∀ b u, hopfTurn b u ≠ p) :
    ∃ c : Space₃, ∀ b u, ∀ t ∈ Icc (0 : ℝ) 1, c + t • (hopfTurn b u - c) ≠ p := by
  set wy : ℝ := if 0 ≤ p 1 then -1 else 1 with hwy
  set wz : ℝ := if 0 ≤ p 2 then -1 else 1 with hwz
  refine ⟨p + WithLp.toLp 2 ![0, wy, wz], fun b u t ht h => ?_⟩
  have h1 := congrArg (fun v : Space₃ => v 1) h
  have h2 := congrArg (fun v : Space₃ => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons] at h1 h2
  rcases ht.2.lt_or_eq with ht1 | rfl
  · cases b
    · have h3 : hopfTurn false u 2 = 0 := by simp [hopfTurn, hopfCircle]
      rw [h3] at h2
      by_cases hz : 0 ≤ p 2 <;> simp only [hz, if_true, if_false, hwz] at h2 <;> nlinarith [ht.1]
    · have h3 : hopfTurn true u 1 = 0 := by simp [hopfTurn, hopfCircle]
      rw [h3] at h1
      by_cases hz : 0 ≤ p 1 <;> simp only [hz, if_true, if_false, hwy] at h1 <;> nlinarith [ht.1]
  · exact hp b u (by simpa using h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space₃ M] [IsManifold (𝓡 3) ∞ M]
  {φ : Space₃ → M} {e : Space₃ → M}

omit [TopologicalSpace M] [ChartedSpace Space₃ M] [IsManifold (𝓡 3) ∞ M] in
/-- In a ball whose two circles avoid the point at infinity there is a centre from which all
segments to the circles avoid it. -/
theorem exists_centre_ball (hφi : Function.Injective φ)
    (he : ∀ b u, φ (hopfTurn b u) ≠ e 0) :
    ∃ c : Space₃, ∀ b u, ∀ t ∈ Icc (0 : ℝ) 1, φ (c + t • (hopfTurn b u - c)) ≠ e 0 := by
  by_cases h : e 0 ∈ range φ
  · obtain ⟨p, hp⟩ := h
    obtain ⟨c, hc⟩ := exists_centre (p := p) fun b u hbu => he b u (by rw [hbu, hp])
    exact ⟨c, fun b u t ht h => hc b u t ht (hφi (h.trans hp.symm))⟩
  · exact ⟨0, fun b u t _ h' => h ⟨_, h'⟩⟩

variable {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
  {S : Fin m → GraphClasper o (∅ : Set M)}
  {ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
    Fin (S v).numEdges × Bool}
  {χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M}
  {leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves} {ψ : Fin m × Fin 3 → Space₃ → M}
  {node : ∀ v, Fin (S v).numNodes}
  {r : ℝ} {τ : (p : M) → Space₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The leaf integrals of a realisation**: in the planar charts of the Y-graphs the integral of
a propagator over the torus of two leaves of different Y-graphs is one for the two halves of an
edge and zero otherwise. -/
theorem leafIntegral_planeMap [T2Space M] (hη : IsPropagator o e r τ η)
    (hat : ∀ v, IsAtlas o ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends v)
      (fun _ => false) (χ v))
    (hslot : ∀ v i n, (ends v (Sum.inl (leafAt v i))).1 = (ends v (Sum.inr (Sum.inr (n, i)))).1)
    (hdisj : Set.Pairwise (D.tailSlots : Set (Fin m × Fin 3))
      (fun h h' => Disjoint (range (ψ h)) (range (ψ h'))))
    (hψ : ∀ h ∈ D.tailSlots, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ h) ∧
      Function.Injective (ψ h) ∧ (Manifold.Orientation.euclidean 3).Preserves o (ψ h) ∧
      ∀ t : ℝ,
        χ h.1 (Sum.inl (leafAt h.1 h.2)) (0, Complex.exp (t * Complex.I)) =
          ψ h (hopfCircle false 1 t) ∧
        χ (D.slotPair h).1 (Sum.inl (leafAt (D.slotPair h).1 (D.slotPair h).2))
            (0, Complex.exp (t * Complex.I)) =
          ψ h (hopfCircle true 1 t))
    (he : ∀ v, ∀ p ∈ planeModel,
      planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v) p ≠ e 0)
    {i j : Fin m} (hij : i ≠ j) (k l : Fin 3) :
    leafIntegral η (planeMap (ends i) (fun _ => false) (χ i) (node i) (leafAt i))
        (planeMap (ends j) (fun _ => false) (χ j) (node j) (leafAt j)) k l =
      if D.slotPair (i, k) = (j, l) then 1 else 0 := by
  have hcore : ∀ v k u, planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v)
      (leafLoop k u) = χ v (Sum.inl (leafAt v k)) (0, Complex.exp ((2 * π * u : ℝ) * Complex.I)) :=
    fun v k u => by
      rw [planeMap_eq_leaf (hat v) (fun i => hslot v i (node v)) (leafLoop_mem_farStrip k u),
        leafCoord_leafLoop]
  have hmem : ∀ a : Fin m × Fin 3, a ∈ D.tailSlots ∨ D.slotPair a ∈ D.tailSlots := fun a => by
    rcases lt_or_gt_of_ne (fun q => Jacobi.Vacuum.slotPair_ne D a (toLex.injective q).symm)
      with h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by rw [Jacobi.Vacuum.slotPair_slotPair]; exact h⟩)
  have hrep : ∀ a : Fin m × Fin 3, ∃ h ∈ D.tailSlots, ∃ b : Bool,
      (a = if b then D.slotPair h else h) ∧
      (fun u => planeMap (ends a.1) (fun _ => false) (χ a.1) (node a.1) (leafAt a.1)
        (leafLoop a.2 u)) = fun u => ψ h (hopfTurn b u) := by
    intro a
    rcases hmem a with h | h
    · exact ⟨a, h, false, rfl, funext fun u =>
        (hcore a.1 a.2 u).trans ((hψ a h).2.2.2 (2 * π * u)).1⟩
    · refine ⟨_, h, true, (Jacobi.Vacuum.slotPair_slotPair D a).symm, funext fun u => ?_⟩
      have h2 := ((hψ _ h).2.2.2 (2 * π * u)).2
      rw [Jacobi.Vacuum.slotPair_slotPair] at h2
      exact (hcore a.1 a.2 u).trans h2
  have hinf : ∀ h ∈ D.tailSlots, ∀ b u, ψ h (hopfTurn b u) ≠ e 0 := fun h hh b u => by
    have h1 := (hψ h hh).2.2.2 (2 * π * u)
    cases b
    · exact h1.1 ▸ hcore h.1 h.2 u ▸ he h.1 _ (leafLoop_mem h.2 u)
    · exact h1.2 ▸ hcore (D.slotPair h).1 (D.slotPair h).2 u ▸
        he (D.slotPair h).1 _ (leafLoop_mem (D.slotPair h).2 u)
  obtain ⟨h₁, hh₁, b₁, ha, hA⟩ := hrep (i, k)
  obtain ⟨h₂, hh₂, b₂, hb, hB⟩ := hrep (j, l)
  obtain ⟨hloc, hinj, hor, -⟩ := hψ h₁ hh₁
  obtain ⟨c, hc⟩ := exists_centre_ball hinj (hinf h₁ hh₁)
  have hsm : ∀ h ∈ D.tailSlots, ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ h) := fun h hh =>
    (hψ h hh).1.contMDiff
  have hT : (fun q : ℝ × ℝ =>
      (planeMap (ends i) (fun _ => false) (χ i) (node i) (leafAt i) (leafLoop k q.1),
        planeMap (ends j) (fun _ => false) (χ j) (node j) (leafAt j) (leafLoop l q.2))) =
      fun q => (ψ h₁ (hopfTurn b₁ q.1), ψ h₂ (hopfTurn b₂ q.2)) :=
    funext fun q => Prod.ext (congrFun hA q.1) (congrFun hB q.2)
  rw [leafIntegral, hT]
  by_cases hh : h₁ = h₂
  · subst hh
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, if_false, if_true] at ha hb
    · exact absurd (congrArg Prod.fst (ha.trans hb.symm)) hij
    · rw [if_pos (by rw [ha, hb]), torusIntegral_hopfTurn hη (hsm _ hh₁) hinj (hor c) hc]
    · rw [if_pos (by rw [ha, hb, Jacobi.Vacuum.slotPair_slotPair]),
        hη.torusIntegral_swap (α := fun u => ψ h₁ (hopfTurn false u))
          (β := fun v => ψ h₁ (hopfTurn true v))
          ((hsm _ hh₁).comp (contDiff_hopfTurn false).contMDiff)
          ((hsm _ hh₁).comp (contDiff_hopfTurn true).contMDiff)
          (fun u v => ⟨fun h => hopfTurn_ne u v (hinj h), hinf _ hh₁ _ _, hinf _ hh₁ _ _⟩),
        torusIntegral_hopfTurn hη (hsm _ hh₁) hinj (hor c) hc]
    · exact absurd (congrArg Prod.fst (ha.trans hb.symm)) hij
  · rw [if_neg ?_]
    · exact torusIntegral_eq_zero_of_contract hη (hsm _ hh₁) (contDiff_hopfTurn b₁)
        (hopfTurn_add_one b₁) ((hsm _ hh₂).comp (contDiff_hopfTurn b₂).contMDiff)
        (fun v => congrArg (ψ h₂) (hopfTurn_add_one b₂ v))
        (fun v hv => Set.disjoint_left.1 (hdisj (Finset.mem_coe.2 hh₁) (Finset.mem_coe.2 hh₂) hh)
          hv (mem_range_self _))
        (hinf _ hh₂ b₂) (hc b₁)
    · intro h
      have hlt := fun x hx => (Finset.mem_filter.1 (show x ∈ D.tailSlots from hx)).2
      rw [ha, hb] at h
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, if_false, if_true] at h
      · have h3 := hlt h₂ hh₂
        rw [← h, Jacobi.Vacuum.slotPair_slotPair] at h3
        exact lt_asymm (hlt h₁ hh₁) h3
      · exact hh (D.slotPair.injective h)
      · rw [Jacobi.Vacuum.slotPair_slotPair] at h
        exact hh h
      · rw [Jacobi.Vacuum.slotPair_slotPair] at h
        have h3 := hlt h₁ hh₁
        rw [h, Jacobi.Vacuum.slotPair_slotPair] at h3
        exact lt_asymm (hlt h₂ hh₂) h3

end Manifold3.KKT.NormalForm

end
