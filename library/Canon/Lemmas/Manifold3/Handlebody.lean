/-
Facts on the standard handlebodies.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.CliffordTorus
import Canon.Lemmas.Topology.BallGluing
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The standard handlebodies

Facts on the model `Manifold3.handlebody g`: its point-set topology (compact, closed, interior,
frontier), the identification of genus zero with the closed three-ball and of genus one with the
solid torus, connectedness, the loop around the first hole which shows that positive genus is not
contractible, and the pieces of the three-sphere (hemispheres, Clifford solid tori) as standard
handlebodies.
-/

section Basic

/-!
## The standard handlebodies: topology of the model

The disc with `g` holes is compact, and its interior and frontier in `ℂ` are what the picture
shows: strict inequalities for the interior, the outer circle and the `g` inner circles for the
frontier. The handlebody of genus `g` is compact, with frontier the top, the bottom and the walls.
In genus zero it is a convex body, hence a closed three-ball; in genus one it is a thickened round
annulus, hence a solid torus. Both identifications carry the frontier to the boundary, so the
boundary surface is a two-sphere in genus zero and a torus in genus one.
-/

open Set Metric

namespace Manifold3

/-- The disc with `g` holes is a closed ball with `g` open balls taken out. -/
theorem discWithHoles_eq (g : ℕ) :
    discWithHoles g = closedBall (0 : ℂ) (g + 1) ∩ ⋂ k < g, (ball (k : ℂ) (1 / 4))ᶜ := by
  ext z
  simp [discWithHoles, dist_eq_norm]

/-- The disc with `g` holes is closed in the plane. -/
theorem isClosed_discWithHoles (g : ℕ) : IsClosed (discWithHoles g) := by
  rw [discWithHoles_eq]
  exact isClosed_closedBall.inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => isOpen_ball.isClosed_compl)

/-- The disc with `g` holes is compact. -/
theorem isCompact_discWithHoles (g : ℕ) : IsCompact (discWithHoles g) := by
  refine (isCompact_closedBall (0 : ℂ) (g + 1)).of_isClosed_subset (isClosed_discWithHoles g) ?_
  rw [discWithHoles_eq]
  exact inter_subset_left

/-- The interior of the disc with `g` holes: all the inequalities become strict. -/
theorem interior_discWithHoles (g : ℕ) :
    interior (discWithHoles g) = {z : ℂ | ‖z‖ < g + 1 ∧ ∀ k : ℕ, k < g → 1 / 4 < ‖z - k‖} := by
  rw [discWithHoles_eq, interior_inter, interior_iInter₂_lt_nat,
    interior_closedBall _ (by positivity)]
  ext z
  simp only [mem_inter_iff, mem_ball, mem_iInter, interior_compl, mem_compl_iff,
    closure_ball _ (show (1 / 4 : ℝ) ≠ 0 by norm_num), mem_closedBall, dist_eq_norm, sub_zero,
    not_le, mem_ofPred_eq]

/-- The frontier of the disc with `g` holes: its points on the outer circle or on one of the `g`
inner circles. -/
theorem frontier_discWithHoles (g : ℕ) :
    frontier (discWithHoles g) =
      {z : ℂ | z ∈ discWithHoles g ∧ (‖z‖ = g + 1 ∨ ∃ k : ℕ, k < g ∧ ‖z - k‖ = 1 / 4)} := by
  rw [(isClosed_discWithHoles g).frontier_eq, interior_discWithHoles]
  ext z
  simp only [discWithHoles, mem_sdiff, mem_ofPred_eq, not_and, not_forall, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    by_cases h : ‖z‖ < g + 1
    · obtain ⟨k, hk, hk'⟩ := h3 h
      exact Or.inr ⟨k, hk, le_antisymm hk' (h2 k hk)⟩
    · exact Or.inl (le_antisymm h1 (not_lt.1 h))
  · rintro ⟨⟨h1, h2⟩, h3 | ⟨k, hk, hk'⟩⟩
    · exact ⟨⟨h1, h2⟩, fun h => absurd h3 h.ne⟩
    · exact ⟨⟨h1, h2⟩, fun _ => ⟨k, hk, hk'.le⟩⟩

/-- The standard handlebody is compact. -/
theorem isCompact_handlebody (g : ℕ) : IsCompact (handlebody g) :=
  (isCompact_discWithHoles g).prod isCompact_Icc

/-- The standard handlebody is closed in `ℂ × ℝ`. -/
theorem isClosed_handlebody (g : ℕ) : IsClosed (handlebody g) :=
  (isCompact_handlebody g).isClosed

/-- The interior of the standard handlebody is the product of the interior of the disc with holes
and the open interval. -/
theorem interior_handlebody (g : ℕ) :
    interior (handlebody g) = interior (discWithHoles g) ×ˢ Ioo 0 1 := by
  rw [handlebody, interior_prod_eq, interior_Icc]

/-- The frontier of the standard handlebody: the bottom and the top, together with the walls over
the frontier of the disc with holes. -/
theorem frontier_handlebody (g : ℕ) :
    frontier (handlebody g) =
      discWithHoles g ×ˢ {0, 1} ∪ frontier (discWithHoles g) ×ˢ Icc 0 1 := by
  rw [handlebody, frontier_prod_eq, (isClosed_discWithHoles g).closure_eq,
    isClosed_Icc.closure_eq, frontier_Icc zero_le_one]

/-- The frontier of the standard handlebody is not empty: it contains the point `(g + 1, 0)`. -/
theorem frontier_handlebody_nonempty (g : ℕ) : (frontier (handlebody g)).Nonempty := by
  refine ⟨(((g : ℝ) + 1 : ℝ), 0), ?_⟩
  rw [frontier_handlebody]
  refine Or.inl ⟨⟨?_, fun k hk => ?_⟩, Or.inl rfl⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · have h1 : ((((g : ℝ) + 1 : ℝ) : ℂ) - (k : ℂ)) = (((g : ℝ) + 1 - k : ℝ) : ℂ) := by
      push_cast
      ring
    have h2 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

/-- The interior of the standard handlebody is not empty: it contains the point
`(g + 1 / 2, 1 / 2)`. -/
theorem interior_handlebody_nonempty (g : ℕ) : (interior (handlebody g)).Nonempty := by
  refine ⟨(((g : ℝ) + 1 / 2 : ℝ), 1 / 2), ?_⟩
  rw [interior_handlebody, interior_discWithHoles]
  refine ⟨⟨?_, fun k hk => ?_⟩, by norm_num, by norm_num⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · have h1 : ((((g : ℝ) + 1 / 2 : ℝ) : ℂ) - (k : ℂ)) = (((g : ℝ) + 1 / 2 - k : ℝ) : ℂ) := by
      push_cast
      ring
    have h2 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

/-- The disc with no hole is the closed unit disc. -/
theorem discWithHoles_zero : discWithHoles 0 = closedBall 0 1 := by
  ext z
  simp [discWithHoles]

/-- The disc with one hole is the round annulus of radii `1 / 4` and `2`. -/
theorem discWithHoles_one : discWithHoles 1 = {z : ℂ | ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖} := by
  ext z
  simp only [discWithHoles, mem_ofPred_eq, Nat.lt_one_iff, forall_eq, Nat.cast_zero, sub_zero,
    Nat.cast_one]
  norm_num

/-- The handlebody of genus zero is the solid cylinder over the closed unit disc. -/
theorem handlebody_zero : handlebody 0 = closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [handlebody, discWithHoles_zero]

/-- The handlebody of genus one is the thickened round annulus of radii `1 / 4` and `2`. -/
theorem handlebody_one :
    handlebody 1 = {z : ℂ | ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖} ×ˢ Icc (0 : ℝ) 1 := by
  rw [handlebody, discWithHoles_one]

/-- The handlebody of genus zero is convex. -/
theorem convex_handlebody_zero : Convex ℝ (handlebody 0) := by
  rw [handlebody_zero]
  exact (convex_closedBall 0 1).prod (convex_Icc 0 1)

/-- The real vector space `ℂ × ℝ` has dimension three. -/
theorem finrank_complex_prod_real : Module.finrank ℝ (ℂ × ℝ) = 3 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]

/-- The handlebody of genus zero is homeomorphic to every compact convex set with nonempty
interior in a real normed space of dimension three, its frontier going to the frontier of that
set. -/
theorem exists_homeomorph_handlebody_zero_convexBody {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 3) {t : Set F}
    (ht : Convex ℝ t) (htc : IsCompact t) (hti : (interior t).Nonempty) :
    ∃ e : handlebody 0 ≃ₜ t,
      ∀ x : handlebody 0, (x : ℂ × ℝ) ∈ frontier (handlebody 0) ↔ (e x : F) ∈ frontier t :=
  Convex.exists_homeomorph_of_finrank_eq (finrank_complex_prod_real.trans hF.symm)
    convex_handlebody_zero (isCompact_handlebody 0) (interior_handlebody_nonempty 0) ht htc hti

/-- The handlebody of genus zero is a closed three-ball: it is homeomorphic to the closed unit
ball of Euclidean three-space, its frontier going to the unit sphere. -/
theorem exists_homeomorph_handlebody_zero :
    ∃ e : handlebody 0 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ x : handlebody 0, (x : ℂ × ℝ) ∈ frontier (handlebody 0) ↔
        ‖(e x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_handlebody_zero_convexBody
    (F := EuclideanSpace ℝ (Fin 3)) (by simp) (convex_closedBall 0 1)
    (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  refine ⟨e, fun x => ?_⟩
  rw [he x, frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]

/-- The handlebody of genus one is a solid torus: it is homeomorphic to
`closedBall (0 : ℂ) 1 × Circle`, its frontier going to the boundary torus, where the disc
coordinate has norm one. -/
theorem exists_homeomorph_handlebody_one :
    ∃ e : handlebody 1 ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      ∀ x : handlebody 1, (x : ℂ × ℝ) ∈ frontier (handlebody 1) ↔ ‖((e x).1 : ℂ)‖ = 1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_thickAnnulus_solidTorus
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 2 by norm_num)
  refine ⟨(Homeomorph.setCongr handlebody_one).trans e, fun x => ?_⟩
  rw [Homeomorph.trans_apply, ← he]
  have hx : (x : ℂ × ℝ) ∈ handlebody 1 := x.2
  change (x : ℂ × ℝ) ∈ frontier (handlebody 1) ↔
    (‖(x : ℂ × ℝ).1‖ = 1 / 4 ∨ ‖(x : ℂ × ℝ).1‖ = 2 ∨ (x : ℂ × ℝ).2 = 0 ∨ (x : ℂ × ℝ).2 = 1)
  rw [frontier_handlebody, frontier_discWithHoles]
  have h1 : (x : ℂ × ℝ).1 ∈ discWithHoles 1 := hx.1
  have h2 : (x : ℂ × ℝ).2 ∈ Icc (0 : ℝ) 1 := hx.2
  simp only [mem_union, mem_prod, h1, h2, true_and, and_true, mem_insert_iff, mem_singleton_iff,
    mem_ofPred_eq, Nat.lt_one_iff, exists_eq_left, Nat.cast_zero, sub_zero, Nat.cast_one]
  norm_num
  tauto

/-- The boundary surface of the handlebody of genus zero is a two-sphere: the frontier of
`handlebody 0` is homeomorphic to the unit sphere of Euclidean three-space. -/
theorem nonempty_homeomorph_frontier_handlebody_zero :
    Nonempty (frontier (handlebody 0) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e, he⟩ := exists_homeomorph_handlebody_zero
  obtain ⟨e', -⟩ := exists_homeomorph_subset (isClosed_handlebody 0).frontier_subset
    sphere_subset_closedBall e (fun x => by rw [he, mem_sphere_zero_iff_norm])
  exact ⟨e'⟩

/-- The boundary surface of the handlebody of genus one is a torus: the frontier of
`handlebody 1` is homeomorphic to `Circle × Circle`. -/
theorem nonempty_homeomorph_frontier_handlebody_one :
    Nonempty (frontier (handlebody 1) ≃ₜ Circle × Circle) := by
  obtain ⟨e, he⟩ := exists_homeomorph_handlebody_one
  have hsub : frontier (handlebody 1) ⊆ handlebody 1 := (isClosed_handlebody 1).frontier_subset
  have hn : ∀ x : frontier (handlebody 1), ‖((e ⟨x, hsub x.2⟩).1 : ℂ)‖ = 1 := fun x =>
    (he ⟨x, hsub x.2⟩).1 x.2
  have hc : ∀ q : Circle × Circle, ((q.1 : ℂ)) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hm : ∀ q : Circle × Circle,
      ((e.symm (⟨(q.1 : ℂ), hc q⟩, q.2) : handlebody 1) : ℂ × ℝ) ∈ frontier (handlebody 1) :=
    fun q => by
      rw [he, e.apply_symm_apply]
      exact Circle.norm_coe q.1
  refine ⟨
    { toFun := fun x => (⟨((e ⟨x, hsub x.2⟩).1 : ℂ), mem_sphere_zero_iff_norm.2 (hn x)⟩,
        (e ⟨x, hsub x.2⟩).2)
      invFun := fun q => ⟨_, hm q⟩
      left_inv := fun x => by
        apply Subtype.ext
        have h1 : ((⟨((e ⟨x, hsub x.2⟩).1 : ℂ), (e ⟨x, hsub x.2⟩).1.2⟩ : closedBall (0 : ℂ) 1),
            (e ⟨x, hsub x.2⟩).2) = e ⟨x, hsub x.2⟩ := rfl
        change ((e.symm (⟨((e ⟨x, hsub x.2⟩).1 : ℂ), _⟩, (e ⟨x, hsub x.2⟩).2) : handlebody 1) :
          ℂ × ℝ) = x
        rw [h1, e.symm_apply_apply]
      right_inv := fun q => by
        refine Prod.ext (Circle.ext ?_) ?_
        · change ((e (e.symm (⟨(q.1 : ℂ), hc q⟩, q.2))).1 : ℂ) = q.1
          rw [e.apply_symm_apply]
        · change (e (e.symm (⟨(q.1 : ℂ), hc q⟩, q.2))).2 = q.2
          rw [e.apply_symm_apply]
      continuous_toFun := by
        have h1 : Continuous fun x : frontier (handlebody 1) => e ⟨x, hsub x.2⟩ :=
          e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
        exact Continuous.prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp h1)) _)
          (continuous_snd.comp h1)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (e.symm.continuous.comp ?_)) _
        exact Continuous.prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _) continuous_snd }⟩

end Manifold3

end Basic

section Connected

/-!
## Connectedness of the standard handlebodies

The disc with `g` holes is path-connected, for every `g`, and so is the standard handlebody of
genus `g`. The boundary surface of the handlebody is connected as well.
-/

open Set Metric

namespace Manifold3

/-- The disc with `g` holes is path-connected. It contains four convex pieces of the closed disc,
the parts above the line `im z = 1 / 4`, to the left of `re z = -1 / 4`, below `im z = -1 / 4`
and to the right of `re z = g - 3 / 4`, which overlap in a chain; every other point is joined to
the upper or the lower piece by a vertical segment, along which the distance to each centre
increases. -/
theorem isPathConnected_discWithHoles (g : ℕ) : IsPathConnected (discWithHoles g) := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  -- a point of the closed disc whose imaginary part is at least `1 / 4` in absolute value
  have him : ∀ z : ℂ, ‖z‖ ≤ g + 1 → 1 / 4 ≤ |z.im| → z ∈ discWithHoles g := fun z h1 h2 =>
    ⟨h1, fun k _ => by
      have h3 := Complex.abs_im_le_norm (z - k)
      rw [Complex.sub_im, Complex.natCast_im, sub_zero] at h3
      exact h2.trans h3⟩
  have hre : ∀ z : ℂ, ‖z‖ ≤ g + 1 → (∀ k : ℕ, k < g → 1 / 4 ≤ |z.re - k|) →
      z ∈ discWithHoles g := fun z h1 h2 =>
    ⟨h1, fun k hk => by
      have h3 := Complex.abs_re_le_norm (z - k)
      rw [Complex.sub_re, Complex.natCast_re] at h3
      exact (h2 k hk).trans h3⟩
  let C₁ : Set ℂ := closedBall 0 (g + 1) ∩ {z | 1 / 4 ≤ z.im}
  let C₂ : Set ℂ := closedBall 0 (g + 1) ∩ {z | z.re ≤ -(1 / 4)}
  let C₃ : Set ℂ := closedBall 0 (g + 1) ∩ {z | z.im ≤ -(1 / 4)}
  let C₄ : Set ℂ := closedBall 0 (g + 1) ∩ {z | (g : ℝ) - 3 / 4 ≤ z.re}
  have hC₁ : C₁ ⊆ discWithHoles g := fun z hz =>
    him z (mem_closedBall_zero_iff.1 hz.1) (le_trans hz.2 (le_abs_self _))
  have hC₂ : C₂ ⊆ discWithHoles g := fun z hz =>
    hre z (mem_closedBall_zero_iff.1 hz.1) fun k _ => by
      have h1 : z.re ≤ -(1 / 4) := hz.2
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  have hC₃ : C₃ ⊆ discWithHoles g := fun z hz =>
    him z (mem_closedBall_zero_iff.1 hz.1) (by
      have h1 : z.im ≤ -(1 / 4) := hz.2
      exact le_trans (by linarith) (neg_le_abs _))
  have hC₄ : C₄ ⊆ discWithHoles g := fun z hz =>
    hre z (mem_closedBall_zero_iff.1 hz.1) fun k hk => by
      have h1 : (g : ℝ) - 3 / 4 ≤ z.re := hz.2
      have h2 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      exact le_trans (by linarith) (le_abs_self _)
  have hnorm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 →
      (⟨x, y⟩ : ℂ) ∈ closedBall (0 : ℂ) (g + 1) := fun x y h => by
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
    exact ⟨by linarith, h⟩
  have hm₁ : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 → 1 / 4 ≤ y → (⟨x, y⟩ : ℂ) ∈ C₁ :=
    fun x y h h' => ⟨hnorm x y h, h'⟩
  have hm₂ : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 → x ≤ -(1 / 4) → (⟨x, y⟩ : ℂ) ∈ C₂ :=
    fun x y h h' => ⟨hnorm x y h, h'⟩
  have hm₃ : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 → y ≤ -(1 / 4) → (⟨x, y⟩ : ℂ) ∈ C₃ :=
    fun x y h h' => ⟨hnorm x y h, h'⟩
  have hm₄ : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 → (g : ℝ) - 3 / 4 ≤ x →
      (⟨x, y⟩ : ℂ) ∈ C₄ := fun x y h h' => ⟨hnorm x y h, h'⟩
  have hU : IsPathConnected (C₁ ∪ C₂ ∪ C₃ ∪ C₄) := by
    have e₁ : (-(1 / 4) : ℝ) ^ 2 + (1 / 4) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
    have e₂ : (-(1 / 4) : ℝ) ^ 2 + (-(1 / 4)) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
    have e₃ : ((g : ℝ) - 3 / 4) ^ 2 + (-(1 / 4)) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
    have c₁ : IsPathConnected C₁ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_im_ge _)).isPathConnected
        ⟨_, hm₁ _ _ e₁ le_rfl⟩
    have c₂ : IsPathConnected C₂ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_re_le _)).isPathConnected
        ⟨_, hm₂ _ _ e₁ le_rfl⟩
    have c₃ : IsPathConnected C₃ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_im_le _)).isPathConnected
        ⟨_, hm₃ _ _ e₂ le_rfl⟩
    have c₄ : IsPathConnected C₄ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_re_ge _)).isPathConnected
        ⟨_, hm₄ _ _ e₃ le_rfl⟩
    have c₁₂ : IsPathConnected (C₁ ∪ C₂) :=
      c₁.union c₂ ⟨_, hm₁ _ _ e₁ le_rfl, hm₂ _ _ e₁ le_rfl⟩
    have c₁₂₃ : IsPathConnected (C₁ ∪ C₂ ∪ C₃) :=
      c₁₂.union c₃ ⟨_, Or.inr (hm₂ _ _ e₂ le_rfl), hm₃ _ _ e₂ le_rfl⟩
    exact c₁₂₃.union c₄ ⟨_, Or.inr (hm₃ _ _ e₃ le_rfl), hm₄ _ _ e₃ le_rfl⟩
  have hUsub : C₁ ∪ C₂ ∪ C₃ ∪ C₄ ⊆ discWithHoles g :=
    union_subset (union_subset (union_subset hC₁ hC₂) hC₃) hC₄
  -- every point of the disc with holes is joined inside it to a point of the four pieces
  have hjoin : ∀ z ∈ discWithHoles g, ∃ w ∈ C₁ ∪ C₂ ∪ C₃ ∪ C₄, JoinedIn (discWithHoles g) z w := by
    intro z hz
    by_cases h1 : 1 / 4 ≤ z.im
    · exact ⟨z, Or.inl (Or.inl (Or.inl ⟨mem_closedBall_zero_iff.2 hz.1, h1⟩)), JoinedIn.refl hz⟩
    by_cases h2 : z.re ≤ -(1 / 4)
    · exact ⟨z, Or.inl (Or.inl (Or.inr ⟨mem_closedBall_zero_iff.2 hz.1, h2⟩)), JoinedIn.refl hz⟩
    by_cases h3 : z.im ≤ -(1 / 4)
    · exact ⟨z, Or.inl (Or.inr ⟨mem_closedBall_zero_iff.2 hz.1, h3⟩), JoinedIn.refl hz⟩
    by_cases h4 : (g : ℝ) - 3 / 4 ≤ z.re
    · exact ⟨z, Or.inr ⟨mem_closedBall_zero_iff.2 hz.1, h4⟩, JoinedIn.refl hz⟩
    rw [not_le] at h1 h2 h3 h4
    -- the vertical segment from `z` to the line `im = ± 1 / 4` stays in the disc with holes
    have key : ∀ s : ℝ, |z.im| ≤ |s| → |s| ≤ 1 / 4 → (⟨z.re, s⟩ : ℂ) ∈ discWithHoles g := by
      intro s hs1 hs2
      refine ⟨?_, fun k hk => ?_⟩
      · have h5 : s ^ 2 ≤ (1 / 4) ^ 2 := by
          rw [← sq_abs s]
          exact pow_le_pow_left₀ (abs_nonneg _) hs2 2
        exact mem_closedBall_zero_iff.1 (hnorm _ _ (by nlinarith))
      · refine (hz.2 k hk).trans ?_
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
          sub_zero]
        have h5 : z.im ^ 2 ≤ s ^ 2 := sq_le_sq.2 hs1
        linarith
    have hseg : ∀ c : ℝ, |c| = 1 / 4 → 0 ≤ z.im * c →
        segment ℝ z (⟨z.re, c⟩ : ℂ) ⊆ discWithHoles g := by
      rintro c hc hzc u ⟨a, b, ha, hb, hab, rfl⟩
      have hu : a • z + b • (⟨z.re, c⟩ : ℂ) = ⟨z.re, a * z.im + b * c⟩ := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          rw [← add_mul, hab, one_mul]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
      rw [hu]
      have hz4 : |z.im| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
      refine key _ ?_ ?_
      · -- `a * y + b * c` has the sign of `y` and `c`, and is at least `y` in absolute value
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hc with rfl | rfl
        · have hy : 0 ≤ z.im := by linarith
          have hb' : 0 ≤ b * (1 / 4 - z.im) := mul_nonneg hb (by linarith)
          rw [abs_of_nonneg hy, abs_of_nonneg (by positivity)]
          nlinarith
        · have hy : z.im ≤ 0 := by linarith
          have hb' : 0 ≤ b * (1 / 4 + z.im) := mul_nonneg hb (by linarith)
          have ha' : a * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hy
          rw [abs_of_nonpos hy, abs_of_nonpos (by linarith)]
          nlinarith
      · calc |a * z.im + b * c| ≤ |a * z.im| + |b * c| := abs_add_le _ _
          _ = a * |z.im| + b * |c| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * (1 / 4) + b * (1 / 4) := by
            rw [hc]
            gcongr
          _ = 1 / 4 := by rw [← add_mul, hab, one_mul]
    rcases le_total 0 z.im with hy | hy
    · have hk := key (1 / 4) (by rw [abs_of_nonneg hy]; norm_num; linarith) (by norm_num)
      exact ⟨⟨z.re, 1 / 4⟩,
        Or.inl (Or.inl (Or.inl ⟨mem_closedBall_zero_iff.2 hk.1, le_refl (1 / 4 : ℝ)⟩)),
        JoinedIn.of_segment_subset (hseg (1 / 4) (by norm_num) (by positivity))⟩
    · have hk := key (-(1 / 4)) (by rw [abs_of_nonpos hy]; norm_num; linarith) (by norm_num)
      exact ⟨⟨z.re, -(1 / 4)⟩,
        Or.inl (Or.inr ⟨mem_closedBall_zero_iff.2 hk.1, le_refl (-(1 / 4) : ℝ)⟩),
        JoinedIn.of_segment_subset (hseg (-(1 / 4)) (by norm_num) (by nlinarith))⟩
  obtain ⟨p, hp⟩ := hU.nonempty
  refine ⟨p, hUsub hp, fun {z} hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hjoin z hz
  exact ((hU.joinedIn p hp w hw).mono hUsub).trans hzw.symm

/-- The standard handlebody is path-connected. -/
theorem isPathConnected_handlebody (g : ℕ) : IsPathConnected (handlebody g) :=
  (isPathConnected_discWithHoles g).prod ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- The standard handlebody is connected. -/
theorem isConnected_handlebody (g : ℕ) : IsConnected (handlebody g) :=
  (isPathConnected_handlebody g).isConnected

/-- The boundary surface of the standard handlebody is connected: the top and the bottom are
copies of the disc with holes, and every vertical segment of the walls joins the two. -/
theorem isConnected_frontier_handlebody (g : ℕ) : IsConnected (frontier (handlebody g)) := by
  have hP := (isPathConnected_discWithHoles g).isConnected.isPreconnected
  have hsub : frontier (discWithHoles g) ⊆ discWithHoles g :=
    (isClosed_discWithHoles g).frontier_subset
  -- the top, the bottom, and the vertical segment over a point of the disc with holes
  have hT : IsPreconnected (discWithHoles g ×ˢ ({1} : Set ℝ)) := hP.prod isPreconnected_singleton
  have hB : IsPreconnected (discWithHoles g ×ˢ ({0} : Set ℝ)) := hP.prod isPreconnected_singleton
  have hV : ∀ z : ℂ, IsPreconnected (({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1) := fun z =>
    isPreconnected_singleton.prod isPreconnected_Icc
  have hTV : ∀ z ∈ discWithHoles g, IsPreconnected
      (discWithHoles g ×ˢ ({1} : Set ℝ) ∪ ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1) := fun z hz =>
    hT.union (z, 1) ⟨hz, rfl⟩ ⟨rfl, by simp⟩ (hV z)
  have hfr := frontier_handlebody g
  have hTsub : discWithHoles g ×ˢ ({1} : Set ℝ) ⊆ frontier (handlebody g) := by
    rw [hfr]
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact Or.inl ⟨hz, Or.inr ht⟩
  have hBsub : discWithHoles g ×ˢ ({0} : Set ℝ) ⊆ frontier (handlebody g) := by
    rw [hfr]
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact Or.inl ⟨hz, Or.inl ht⟩
  have hVsub : ∀ z ∈ frontier (discWithHoles g),
      ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆ frontier (handlebody g) := by
    intro z hz
    rw [hfr]
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    rw [mem_singleton_iff] at hw
    subst hw
    exact Or.inr ⟨hz, ht⟩
  -- a point of the frontier of the disc with holes
  have hz₁ : ∃ z₁, z₁ ∈ frontier (discWithHoles g) := by
    refine ⟨(((g : ℝ) + 1 : ℝ) : ℂ), ?_⟩
    rw [frontier_discWithHoles]
    have hm : (((g : ℝ) + 1 : ℝ) : ℂ) ∈ discWithHoles g :=
      ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)], fun k hk => by
        have h1 : ((((g : ℝ) + 1 : ℝ) : ℂ) - (k : ℂ)) = (((g : ℝ) + 1 - k : ℝ) : ℂ) := by
          push_cast
          ring
        have h2 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
        rw [h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith⟩
    exact ⟨hm, Or.inl (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])⟩
  obtain ⟨z₁, hz₁⟩ := hz₁
  refine ⟨⟨(z₁, 1), hTsub ⟨hsub hz₁, rfl⟩⟩, isPreconnected_of_forall (z₁, 1) ?_⟩
  rintro ⟨z, t⟩ hy
  rw [hfr] at hy
  rcases hy with ⟨hz, ht⟩ | ⟨hz, ht⟩
  · rcases ht with ht | ht
    · -- a point of the bottom: through the top, the segment over `z₁`, and the bottom
      refine ⟨discWithHoles g ×ˢ ({1} : Set ℝ) ∪ ({z₁} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ∪
        discWithHoles g ×ˢ ({0} : Set ℝ), ?_, ?_, ?_, ?_⟩
      · exact union_subset (union_subset hTsub (hVsub z₁ hz₁)) hBsub
      · exact Or.inl (Or.inl ⟨hsub hz₁, rfl⟩)
      · exact Or.inr ⟨hz, ht⟩
      · exact (hTV z₁ (hsub hz₁)).union (z₁, 0) (Or.inr ⟨rfl, by simp⟩) ⟨hsub hz₁, rfl⟩ hB
    · exact ⟨discWithHoles g ×ˢ ({1} : Set ℝ), hTsub, ⟨hsub hz₁, rfl⟩, ⟨hz, ht⟩, hT⟩
  · exact ⟨discWithHoles g ×ˢ ({1} : Set ℝ) ∪ ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1,
      union_subset hTsub (hVsub z hz), Or.inl ⟨hsub hz₁, rfl⟩, Or.inr ⟨rfl, ht⟩, hTV z (hsub hz)⟩

end Manifold3

end Connected

section Loop

/-!
## A loop around the first hole

The handlebody of genus zero is convex, hence contractible. In positive genus the circle of radius
`1 / 2` about the origin lies in the disc with holes and winds once around the hole at the origin,
while `(z, t) ↦ z / ‖z‖` is defined on the whole handlebody; so that circle is a loop which is
not null-homotopic, and the handlebody is not contractible. Consequently no contractible space is
a handlebody of positive genus.
-/

open Set Metric

namespace Manifold3

/-- The handlebody of genus zero is contractible. -/
theorem contractibleSpace_handlebody_zero : ContractibleSpace (handlebody 0) :=
  convex_handlebody_zero.contractibleSpace
    ((interior_handlebody_nonempty 0).mono interior_subset)

/-- In positive genus the origin of the plane is not in the disc with holes. -/
theorem ne_zero_of_mem_discWithHoles {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : z ∈ discWithHoles g) :
    z ≠ 0 := by
  intro h
  have h1 := hz.2 0 hg
  rw [h] at h1
  norm_num at h1

/-- The circle of radius `1 / 2` about the origin lies in the disc with holes, whatever the
genus. -/
theorem half_circle_mem_discWithHoles (g : ℕ) (z : Circle) :
    (z : ℂ) / 2 ∈ discWithHoles g := by
  have hn : ‖(z : ℂ) / 2‖ = 1 / 2 := by
    rw [norm_div, Circle.norm_coe]
    norm_num
  refine ⟨?_, fun k _ => ?_⟩
  · rw [hn]
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, sub_zero, hn]
      norm_num
    · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : ‖(k : ℂ)‖ - ‖(z : ℂ) / 2‖ ≤ ‖(z : ℂ) / 2 - k‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      rw [hn, Complex.norm_natCast] at h2
      linarith

/-- The handlebody of positive genus is not contractible: the circle of radius `1 / 2` about the
origin at height zero is a loop that is not null-homotopic. -/
theorem not_contractibleSpace_handlebody {g : ℕ} (hg : 0 < g) :
    ¬ ContractibleSpace (handlebody g) := by
  intro hc
  let γ : C(Circle, handlebody g) :=
    ⟨fun z => ⟨((z : ℂ) / 2, 0), ⟨half_circle_mem_discWithHoles g z, by simp⟩⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have hne : ∀ p : handlebody g, (p : ℂ × ℝ).1 ≠ 0 := fun p =>
    ne_zero_of_mem_discWithHoles hg p.2.1
  have hmem : ∀ p : handlebody g,
      (p : ℂ × ℝ).1 / ((‖(p : ℂ × ℝ).1‖ : ℝ) : ℂ) ∈ Submonoid.unitSphere ℂ := fun p => by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne p))]
  have hcont : Continuous fun p : handlebody g =>
      (p : ℂ × ℝ).1 / ((‖(p : ℂ × ℝ).1‖ : ℝ) : ℂ) :=
    (continuous_fst.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (continuous_norm.comp
        (continuous_fst.comp continuous_subtype_val)))
      (fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p)))
  let r : C(handlebody g, Circle) := ⟨fun p => ⟨_, hmem p⟩, hcont.subtype_mk hmem⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id γ r (fun z => ?_)
    (Circle.nullhomotopic_of_contractibleSpace γ)
  apply Circle.ext
  change (z : ℂ) / 2 / ((‖(z : ℂ) / 2‖ : ℝ) : ℂ) = z
  have hn : ‖(z : ℂ) / 2‖ = 1 / 2 := by
    rw [norm_div, Circle.norm_coe]
    norm_num
  rw [hn]
  push_cast
  ring

/-- No contractible space is homeomorphic to a handlebody of positive genus. -/
theorem isEmpty_homeomorph_handlebody_of_contractibleSpace {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] {g : ℕ} (hg : 0 < g) : IsEmpty (X ≃ₜ handlebody g) :=
  ⟨fun e => not_contractibleSpace_handlebody hg e.symm.contractibleSpace⟩

/-- A handlebody homeomorphic to the handlebody of genus zero has genus zero. -/
theorem eq_zero_of_homeomorph_handlebody_zero {g : ℕ} (e : handlebody g ≃ₜ handlebody 0) :
    g = 0 := by
  by_contra hg
  have := contractibleSpace_handlebody_zero
  exact not_contractibleSpace_handlebody (Nat.pos_of_ne_zero hg) e.contractibleSpace

end Manifold3

end Loop

section Charts

/-!
## Pieces of the three-sphere as standard handlebodies

Each closed hemisphere of the unit sphere of a four-dimensional real inner product space is
homeomorphic to the standard handlebody of genus zero, the other hemisphere corresponding to the
boundary surface. Each of the two solid tori cut out of the unit sphere of `ℂ × ℂ` by the Clifford
torus is homeomorphic to the standard handlebody of genus one, the other solid torus corresponding
to the boundary surface.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Manifold3

/-- The closed hemisphere `{x | 0 ≤ ⟪x, v⟫}` of the unit sphere of a four-dimensional real inner
product space is homeomorphic to the handlebody of genus zero; its points in the opposite
hemisphere are those sent to the boundary surface. -/
theorem exists_homeomorph_upperHemisphere_handlebody_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 4) (v : E)
    (hv : ‖v‖ = 1) :
    ∃ e : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ≃ₜ handlebody 0,
      ∀ x : {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫},
        (x : sphere (0 : E) 1) ∈ {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} ↔
          (e x : ℂ × ℝ) ∈ frontier (handlebody 0) := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (ℂ × ℝ) + 1 := by
    rw [hE, finrank_complex_prod_real]
  obtain ⟨e, he⟩ := exists_homeomorph_hemisphere_convexBody hd v hv convex_handlebody_zero
    (isCompact_handlebody 0) (interior_handlebody_nonempty 0)
  refine ⟨e, fun x => ?_⟩
  rw [← he]
  have hx : 0 ≤ ⟪((x : sphere (0 : E) 1) : E), v⟫ := x.2
  exact ⟨fun h => le_antisymm h hx, fun h => h.le⟩

/-- The closed hemisphere `{x | ⟪x, v⟫ ≤ 0}` of the unit sphere of a four-dimensional real inner
product space is homeomorphic to the handlebody of genus zero; its points in the opposite
hemisphere are those sent to the boundary surface. -/
theorem exists_homeomorph_lowerHemisphere_handlebody_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 4) (v : E)
    (hv : ‖v‖ = 1) :
    ∃ e : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} ≃ₜ handlebody 0,
      ∀ x : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0},
        (x : sphere (0 : E) 1) ∈ {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ↔
          (e x : ℂ × ℝ) ∈ frontier (handlebody 0) := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (ℂ × ℝ) + 1 := by
    rw [hE, finrank_complex_prod_real]
  obtain ⟨e, he⟩ := exists_homeomorph_hemisphere_convexBody' hd v hv convex_handlebody_zero
    (isCompact_handlebody 0) (interior_handlebody_nonempty 0)
  refine ⟨e, fun x => ?_⟩
  rw [← he]
  have hx : ⟪((x : sphere (0 : E) 1) : E), v⟫ ≤ 0 := x.2
  exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩

/-- The solid torus `‖u‖ ≤ ‖v‖` of the unit sphere of `ℂ × ℂ` is homeomorphic to the handlebody
of genus one; its points in the complementary solid torus `‖v‖ ≤ ‖u‖` are those sent to the
boundary surface. -/
theorem exists_homeomorph_cliffordSolidTorus_handlebody_one :
    ∃ e : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ≃ₜ
        handlebody 1,
      ∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖},
        (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) ∈
            {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} ↔
          (e p : ℂ × ℝ) ∈ frontier (handlebody 1) := by
  obtain ⟨c, hc⟩ := exists_homeomorph_handlebody_one
  obtain ⟨e, he⟩ := exists_homeomorph_cliffordSolidTorus
  refine ⟨e.trans c.symm, fun p => ?_⟩
  rw [hc, Homeomorph.trans_apply, c.apply_symm_apply, ← he]
  have hp : ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ ≤
    ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ := p.2
  exact ⟨fun h => le_antisymm hp h, fun h => h.ge⟩

/-- The solid torus `‖v‖ ≤ ‖u‖` of the unit sphere of `ℂ × ℂ` is homeomorphic to the handlebody
of genus one; its points in the complementary solid torus `‖u‖ ≤ ‖v‖` are those sent to the
boundary surface. -/
theorem exists_homeomorph_cliffordSolidTorus'_handlebody_one :
    ∃ e : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} ≃ₜ
        handlebody 1,
      ∀ p : {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
        (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) ∈
            {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ↔
          (e p : ℂ × ℝ) ∈ frontier (handlebody 1) := by
  obtain ⟨c, hc⟩ := exists_homeomorph_handlebody_one
  obtain ⟨e, he⟩ := exists_homeomorph_cliffordSolidTorus'
  refine ⟨e.trans c.symm, fun p => ?_⟩
  rw [hc, Homeomorph.trans_apply, c.apply_symm_apply, ← he]
  have hp : ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2‖ ≤
    ‖((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1‖ := p.2
  exact ⟨fun h => le_antisymm h hp, fun h => h.le⟩

end Manifold3

end Charts
