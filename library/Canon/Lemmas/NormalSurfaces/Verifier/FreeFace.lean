/-
A free face keeps gluing data from realising a closed manifold.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Free faces

Near an inner point of a free face the space of gluing data is a half-space, so by invariance of
domain it is not a closed 3-manifold.
-/

namespace NormalSurfaces

open Metric Set Topology

/-- A function on the tetrahedra that vanishes off one of them, and there wherever a coordinate
away from a free face vanishes, agrees at glued points. -/
private theorem eq_of_glued {n : ℕ} {G : PartialGluing n} {M : Type*} [Zero M] {t : Fin n}
    {a : Fin 4} (hnone : (G.pairing (t, a)).isSome ≠ true)
    {F : (Σ _ : Fin n, stdSimplex ℝ (Fin 4)) → M} (hoff : ∀ s, s.1 ≠ t → F s = 0)
    (hzero : ∀ s b, b ≠ a → (s.2 : Fin 4 → ℝ) b = 0 → F s = 0) :
    ∀ x y, G.Glued x y → F x = F y := by
  rintro x y ⟨b, g, σ, hp, hx, hg, hy⟩
  have hyb : (y.2 : Fin 4 → ℝ) g.2 = 0 := by rw [← G.pairing_opposite _ _ _ hp, hy, hx]
  have hFx : F x = 0 := by
    by_cases hxt : x.1 = t
    · refine hzero x b (fun e => hnone ?_) hx
      rw [← e, ← hxt, hp]
      rfl
    · exact hoff x hxt
  have hFy : F y = 0 := by
    by_cases hyt : y.1 = t
    · refine hzero y g.2 (fun e => hnone ?_) hyb
      have hgeq : g = (t, a) := Prod.ext (hg.trans hyt) e
      rw [← hgeq, G.pairing_symm _ _ _ hp]
      rfl
    · exact hoff y hyt
  rw [hFx, hFy]

/-- An open set containing the barycentre of a face holds coordinates with sum above one. -/
private theorem exists_one_lt_sum {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (h : (fun _ => 1 / 3) ∈ U) : ∃ u ∈ U, 1 < u 0 + u 1 + u 2 := by
  have hcont : Continuous fun ε : ℝ => (fun _ => 1 / 3 + ε : Fin 3 → ℝ) := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((hU.preimage hcont).mem_nhds (show (fun _ => 1 / 3 + (0 : ℝ)) ∈ U by simpa using h))
  have hmem : δ / 2 ∈ ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
    linarith
  exact ⟨_, hball hmem, by dsimp only; linarith⟩

/-- Two points of a tetrahedron with the same three coordinates are equal. -/
private theorem eq_of_forall_succAbove (a : Fin 4) {x y : stdSimplex ℝ (Fin 4)}
    (h : ∀ i, (x : Fin 4 → ℝ) (a.succAbove i) = (y : Fin 4 → ℝ) (a.succAbove i)) : x = y := by
  have hx : ∑ b, (x : Fin 4 → ℝ) b = 1 := x.2.2
  have hy : ∑ b, (y : Fin 4 → ℝ) b = 1 := y.2.2
  rw [Fin.sum_univ_succAbove _ a] at hx hy
  simp only [h, Fin.sum_univ_three] at hx hy
  refine Subtype.ext (funext fun b => ?_)
  rcases eq_or_ne b a with rfl | hb
  · exact (by linarith : (x : Fin 4 → ℝ) b = (y : Fin 4 → ℝ) b)
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
    exact h i

/-- The barycentre of a face. -/
private theorem exists_faceCentre (a : Fin 4) :
    ∃ x : stdSimplex ℝ (Fin 4), ∀ i, (x : Fin 4 → ℝ) (a.succAbove i) = 1 / 3 := by
  refine ⟨⟨a.insertNth 0 fun _ => 1 / 3, fun b => ?_, ?_⟩, fun i => ?_⟩
  · rcases eq_or_ne b a with rfl | hb
    · simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
      simp
  · rw [Fin.sum_univ_succAbove _ a]
    simp
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) a 0 (fun _ => 1 / 3) i

/-- If the space of gluing data is a closed 3-manifold, then every face is matched. -/
theorem isSome_pairing_of_isClosedManifold {n : ℕ} (G : PartialGluing n)
    (hG : TopManifold.IsClosedManifold 3 G.space) (f : Fin n × Fin 4) :
    (G.pairing f).isSome = true := by
  classical
  obtain ⟨t, a⟩ := f
  by_contra hnone
  -- The product of the three coordinates of the face, set to zero off the tetrahedron `t`.
  let w : stdSimplex ℝ (Fin 4) → ℝ := fun x => ∏ i : Fin 3, (x : Fin 4 → ℝ) (a.succAbove i)
  let F : (Σ _ : Fin n, stdSimplex ℝ (Fin 4)) → ℝ × (Fin 3 → ℝ) := fun s =>
    if s.1 = t then (w s.2, fun i => w s.2 * (s.2 : Fin 4 → ℝ) (a.succAbove i)) else 0
  have hzero : ∀ (s : Σ _ : Fin n, stdSimplex ℝ (Fin 4)) (b : Fin 4), b ≠ a →
      (s.2 : Fin 4 → ℝ) b = 0 → F s = 0 := by
    intro s b hb hs
    have hw : w s.2 = 0 := by
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
      exact Finset.prod_eq_zero (Finset.mem_univ i) hs
    change (if s.1 = t then (_, _) else 0) = (0 : ℝ × (Fin 3 → ℝ))
    split
    · exact Prod.ext hw (funext fun i => by simp [hw])
    · rfl
  have hF : ∀ x y, G.Glued x y → F x = F y :=
    eq_of_glued hnone (fun _ h => if_neg h) hzero
  let φ : G.space → ℝ × (Fin 3 → ℝ) := Quot.lift F hF
  have hφ : Continuous φ := by
    refine continuous_quot_lift hF (continuous_sigma fun s => ?_)
    by_cases hs : s = t
    · have hev : ∀ i : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) i :=
        fun i => (continuous_apply i).comp continuous_subtype_val
      have hw : Continuous w := continuous_finsetProd _ fun i _ => hev _
      simp only [F, if_pos hs]
      exact hw.prodMk (continuous_pi fun i => hw.mul (hev _))
    · simp only [F, if_neg hs]
      exact continuous_const
  let V : Set G.space := {p | (φ p).1 ≠ 0}
  have hV : IsOpen V := (isOpen_ne.preimage hφ.fst : _)
  let ψ : G.space → Fin 3 → ℝ := fun p i => (φ p).2 i / (φ p).1
  have hψ : ContinuousOn ψ V := continuousOn_pi.2 fun i =>
    ((continuous_apply i).comp hφ.snd).continuousOn.div hφ.fst.continuousOn fun _ hp => hp
  -- On `V` the map `ψ` reads off the three coordinates.
  have hrep : ∀ p ∈ V, ∃ x : stdSimplex ℝ (Fin 4),
      p = Quot.mk _ ⟨t, x⟩ ∧ ψ p = fun i => (x : Fin 4 → ℝ) (a.succAbove i) := by
    intro p hp
    induction p using Quot.ind with
    | mk s =>
      obtain ⟨s, x⟩ := s
      have hp' : (F ⟨s, x⟩).1 ≠ 0 := hp
      have hst : s = t := by
        by_contra hne
        simp only [F, if_neg hne] at hp'
        exact hp' rfl
      subst hst
      simp only [F, if_pos] at hp'
      refine ⟨x, rfl, funext fun i => ?_⟩
      simp only [ψ, φ, F, if_pos]
      rw [mul_comm, mul_div_assoc, div_self hp', mul_one]
  have hψinj : InjOn ψ V := by
    intro p hp q hq hpq
    obtain ⟨x, rfl, hx⟩ := hrep p hp
    obtain ⟨y, rfl, hy⟩ := hrep q hq
    rw [hx, hy] at hpq
    rw [eq_of_forall_succAbove a (congrFun hpq)]
  obtain ⟨x₀, hx₀⟩ := exists_faceCentre a
  let p₀ : G.space := Quot.mk _ ⟨t, x₀⟩
  have hp₀ : p₀ ∈ V := by
    have hw₀ : w x₀ = 1 / 27 := by
      simp only [w, hx₀, Finset.prod_const, Finset.card_fin]
      norm_num
    change (F ⟨t, x₀⟩).1 ≠ 0
    simp only [F, if_pos, hw₀]
    norm_num
  have hψp₀ : ψ p₀ = fun _ => 1 / 3 := by
    funext i
    change (F ⟨t, x₀⟩).2 i / (F ⟨t, x₀⟩).1 = _
    have hne : (F ⟨t, x₀⟩).1 ≠ 0 := hp₀
    simp only [F, if_pos] at hne ⊢
    rw [mul_comm, mul_div_assoc, div_self hne, mul_one]
    exact hx₀ i
  obtain ⟨Φ, hΦ⟩ := hG.exists_chart p₀
  let O : Set (EuclideanSpace ℝ (Fin 3)) := Φ.target ∩ Φ.symm ⁻¹' V
  have hO : IsOpen O := Φ.isOpen_inter_preimage_symm hV
  have hopen : IsOpen ((fun z => ψ (Φ.symm z)) '' O) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hO
      (hψ.comp (Φ.symm.continuousOn.mono inter_subset_left) fun z hz => hz.2) ?_
    intro z hz z' hz' h
    exact Φ.symm.injOn hz.1 hz'.1 (hψinj hz.2 hz'.2 h)
  have hmem : (fun _ => 1 / 3 : Fin 3 → ℝ) ∈ (fun z => ψ (Φ.symm z)) '' O :=
    ⟨Φ p₀, ⟨Φ.map_source hΦ, by simpa [mem_preimage, Φ.left_inv hΦ] using hp₀⟩,
      by simp only [Φ.left_inv hΦ, hψp₀]⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hsum⟩ := exists_one_lt_sum hopen hmem
  obtain ⟨x, -, hx⟩ := hrep _ hz.2
  have hx1 : ∑ b, (x : Fin 4 → ℝ) b = 1 := x.2.2
  have hle : 0 ≤ (x : Fin 4 → ℝ) a := x.2.1 a
  rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_three] at hx1
  simp only [hx] at hsum
  linarith

end NormalSurfaces
