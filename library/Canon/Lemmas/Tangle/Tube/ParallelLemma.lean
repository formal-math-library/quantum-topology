/-
The tube lemma for parallels in every string link.
-/
import Canon.Lemmas.Tangle.Tube.ExtendedRings
import Canon.Lemmas.Tangle.Tube.MeridianLasso
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Parallels carry meridians of the upper end to meridians of the lower end

The tube lemma: in the complement of a string link the lasso around the top end of a string goes
along a parallel of the string to the lasso around the bottom end.  Strings tangent to the faces at
their ends are allowed: the rings are taken around the prolonged string and pushed onto the box.  In the group of the string link
the meridian of a string times the class of any of its parallels is that class times the meridian
of the lower end, carried up along the front edge.

## Main statements

* `TangleB.IsStringLink.lasso_top_homotopic`: the tube lemma.
* `TangleB.IsStringLink.meridianHom_of_mul_longitude`: the relation in the group.
-/

open Set unitInterval

noncomputable section

namespace TangleB

namespace Tube

/-- The class of the inverse of a product of paths. -/
theorem quotient_symm_trans {X : Type*} [TopologicalSpace X] {x y z : X}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z) :
    (a.trans b).symm = b.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]

/-- **Conjugation along a square.**  Let the loop `u` be carried to the loop `v` along the path
`k`, and let `γ` followed by `b` be homotopic to `a` followed by `k`.  Then the lasso `a u a⁻¹`
is carried along `γ` to the lasso `b v b⁻¹`. -/
theorem homotopic_conj_of_square {X : Type*} [TopologicalSpace X] {x₀ x₁ y₀ y₁ : X}
    {a : Path x₀ x₁} {b : Path y₀ y₁} {γ : Path x₀ y₀} {k : Path x₁ y₁} {u : Path x₁ x₁}
    {v : Path y₁ y₁} (h1 : u.Homotopic ((k.trans v).trans k.symm))
    (h2 : (γ.trans b).Homotopic (a.trans k)) :
    (a.trans (u.trans a.symm)).Homotopic (γ.trans ((b.trans (v.trans b.symm)).trans γ.symm)) := by
  rw [← Path.Homotopic.Quotient.eq] at h1 h2 ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1 h2 ⊢
  calc (Path.Homotopic.Quotient.mk a).trans
        ((Path.Homotopic.Quotient.mk u).trans (Path.Homotopic.Quotient.mk a).symm)
      = ((Path.Homotopic.Quotient.mk a).trans (Path.Homotopic.Quotient.mk k)).trans
          ((Path.Homotopic.Quotient.mk v).trans
            ((Path.Homotopic.Quotient.mk a).trans (Path.Homotopic.Quotient.mk k)).symm) := by
        rw [h1, quotient_symm_trans]
        simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk b)).trans
          ((Path.Homotopic.Quotient.mk v).trans
            ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk b)).symm) := by
        rw [h2]
    _ = _ := by
        rw [quotient_symm_trans]
        simp only [Path.Homotopic.Quotient.trans_assoc]

end Tube

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {j : Fin n} {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

namespace IsStringLink

/-- The nearest point of the box to a circle above the top face or below the bottom face around
an end point is the circle in that face. -/
theorem clampBox_facePoint_add (hL : L.IsStringLink p) (j : Fin n) {r : ℝ} (hr : 0 < r)
    (hrg : r < gap p j) {t : ℝ} {z : ℝ} (hz : z = 0 ∧ 1 < t ∨ z = L.height ∧ t < 0) (θ : ℝ) :
    Tube.clampBox L.height (facePoint (p j) r z θ + (0, 0, Tube.unitClamp t - t)) =
      facePoint (p j) r z θ := by
  have hmem := (hL.facePoint_mem_complement j hr hrg (hz.imp And.left And.left) θ).1
  rw [hL.1] at hmem
  refine Tube.clampBox_add_vertical hmem (fun h => ?_) (fun h => ?_)
  · rcases hz with ⟨-, h'⟩ | ⟨rfl, -⟩
    · linarith
    · rfl
  · rcases hz with ⟨rfl, -⟩ | ⟨-, h'⟩
    · rfl
    · linarith

/-- A point off all prolonged strings goes to the complement under the nearest point map of the
box. -/
theorem clampBox_mem_complement (hL : L.IsStringLink p) {q : ℝ × ℝ × ℝ}
    (hq : ∀ i τ, Tube.extString L.arc i τ ≠ q) : Tube.clampBox L.height q ∈ L.complement := by
  obtain ⟨hbox, hne⟩ := Tube.clampBox_notMem_image (Tube.IsStrands.of_isStringLink hL) hq
  refine ⟨by rw [hL.1]; exact hbox, ?_⟩
  rintro (hm | hm)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hne i hi
  · obtain ⟨k, -⟩ := mem_iUnion.1 hm
    exact k.elim0

/-- **Tube lemma.**  Let `c` be a parallel of the `j`-th string of a string link.  The lasso
around the top end of the string, based at the initial point of `c`, is homotopic in the
complement to the loop that runs along `c`, around the lasso around the bottom end of the string,
and back along `c`. -/
theorem lasso_top_homotopic (hL : L.IsStringLink p) (hc : L.IsParallel p j d c)
    {r : ℝ} (hr : 0 < r) (hrg : r < gap p j) :
    (hL.lasso j hc.1 hc.2.1 hr hrg (Or.inr rfl)).Homotopic
      (hc.path.trans ((hL.lasso j hc.1 hc.2.1 hr hrg (Or.inl rfl)).trans hc.path.symm)) := by
  have hd := hc.1
  have hd1 := hc.2.1
  obtain ⟨K, hK0, hK1, hKe, hKc⟩ := hc.2.2
  have hS := Tube.IsStrands.of_isStringLink hL
  obtain ⟨cA, η, -, hη, hmono⟩ := Tube.exists_extAxis hS j
  -- the time along the prolonged string and its nearest time on the string
  let φ : C(I, ℝ) := ⟨fun u => -(2 * η) + (u : ℝ) * (1 + 4 * η), by fun_prop⟩
  have hφ : ∀ u, φ u ∈ Icc (-(2 * η)) (1 + 2 * η) := fun u =>
    ⟨by show -(2 * η) ≤ -(2 * η) + (u : ℝ) * (1 + 4 * η); nlinarith [u.2.1],
      by show -(2 * η) + (u : ℝ) * (1 + 4 * η) ≤ 1 + 2 * η; nlinarith [u.2.2]⟩
  let τ : C(I, I) := ⟨fun u => ⟨Tube.unitClamp (φ u), Tube.unitClamp_mem _⟩,
    (Tube.continuous_unitClamp.comp φ.continuous).subtype_mk _⟩
  have hφ0 : φ 0 = -(2 * η) := by simp [φ]
  have hφ1 : φ 1 = 1 + 2 * η := by simp [φ]; ring
  have hτ0 : τ 0 = 0 := Subtype.ext
    (by show Tube.unitClamp (φ 0) = _; rw [hφ0, Tube.unitClamp_of_le (by linarith), Icc.coe_zero])
  have hτ1 : τ 1 = 1 := Subtype.ext
    (by show Tube.unitClamp (φ 1) = _; rw [hφ1, Tube.unitClamp_of_ge (by linarith), Icc.coe_one])
  let K' : C(I × I, ℝ × ℝ × ℝ) := ⟨fun x => K (x.1, τ x.2) + (0, 0, τ x.2 - φ x.2), by fun_prop⟩
  have hK'0 : ∀ u, K' (0, u) = Tube.extString L.arc j (φ u) := fun u => by
    show K (0, τ u) + _ = _
    rw [hK0]
    rfl
  have hclampK : ∀ s u : I, 0 < s → Tube.clampBox L.height (K' (s, u)) = K (s, τ u) := by
    intro s u hs
    have hmem := (hKc s (τ u) hs).1
    rw [hL.1] at hmem
    refine Tube.clampBox_add_vertical hmem (fun h => ?_) (fun h => ?_)
    · rw [show τ u = 0 from Subtype.ext (Tube.unitClamp_of_le h.le), (hKe s).1]
    · rw [show τ u = 1 from Subtype.ext (Tube.unitClamp_of_ge h.le), (hKe s).2]
  obtain ⟨s₀, hs₀, hrings⟩ := Tube.exists_rings hS hη hmono
    (fun i σ' hσ' t _ h => L.arc_injective i j σ' hσ' _ (Tube.unitClamp_mem t) h) φ hφ K' hK'0
    one_pos
  -- a small time `s`
  have hg := gap_pos hL.point_injective hL.point_mem j
  obtain ⟨s, hs0, hss₀, hsg⟩ : ∃ s : I, 0 < (s : ℝ) ∧ (s : ℝ) ≤ s₀ ∧ (s : ℝ) < gap p j :=
    ⟨⟨min (min s₀ 1) (gap p j / 2), (lt_min (lt_min hs₀ one_pos) (half_pos hg)).le,
      (min_le_left _ _).trans (min_le_right _ _)⟩, lt_min (lt_min hs₀ one_pos) (half_pos hg),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans_lt (half_lt_self hg)⟩
  have hs0' : (0 : I) < s := Subtype.coe_lt_coe.1 (by rw [Icc.coe_zero]; exact hs0)
  have hρ : 0 < (s : ℝ) * d := mul_pos hs0 hd
  have hρg : (s : ℝ) * d < gap p j := (mul_le_of_le_one_right hs0.le hd1).trans_lt hsg
  have hρ1 := hL.le_one_of_lt_gap j hρg
  obtain ⟨M, hMne, -, hMends, hMring⟩ := hrings s hss₀ fun u t h => by
    have h' := congrArg (Tube.clampBox L.height) h
    rw [Tube.clampBox_extString hS, hclampK s u hs0'] at h'
    exact (hKc s (τ u) hs0').2
      (Or.inl (mem_iUnion.2 ⟨j, Tube.unitClamp t, Tube.unitClamp_mem t, h'⟩))
  have hMc : ∀ x, Tube.clampBox L.height (M x) ∈ L.complement := fun x =>
    hL.clampBox_mem_complement fun i t => hMne x i t
  -- the rings above and below the box
  have hface : ∀ (u : I) (z : ℝ), (u = 0 ∧ z = L.height ∨ u = 1 ∧ z = 0) → ∀ θ : I,
      Tube.clampBox L.height (M (u, θ)) = facePoint (p j) ((s : ℝ) * d) z θ := by
    intro u z hu θ
    have hz : z = 0 ∧ 1 < φ u ∨ z = L.height ∧ φ u < 0 := by
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, by rw [hφ0]; linarith⟩
      · exact Or.inl ⟨rfl, by rw [hφ1]; linarith⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℝ, z' = z + (Tube.unitClamp (φ u) - φ u) := ⟨_, rfl⟩
    have hA : Tube.extAxis L.arc j cA η (φ u) = (0, 0, -1) := by
      refine Tube.extAxis_eq_down hη j cA ?_
      rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl hφ0.le
      · exact Or.inr hφ1.ge
    have hcentre : Tube.extString L.arc j (φ u) = (p j, 0, z') := by
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hz', Tube.extString, hφ0, Tube.unitClamp_of_le (show -(2 * η) ≤ 0 by linarith),
          (hL.2 j).1]
        simp
      · rw [hz', Tube.extString, hφ1, Tube.unitClamp_of_ge (show 1 ≤ 1 + 2 * η by linarith),
          (hL.2 j).2]
        simp
    have hpoint : K' (s, u) = (p j, -((s : ℝ) * d), z') := by
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show K (s, τ 0) + (0, 0, (Tube.unitClamp (φ 0)) - φ 0) = _
        rw [hτ0, (hKe s).1, hz']
        simp
      · show K (s, τ 1) + (0, 0, (Tube.unitClamp (φ 1)) - φ 1) = _
        rw [hτ1, (hKe s).2, hz']
        simp
    rw [hMring u (φ u) ⟨by linarith, by linarith⟩ (by
      rw [hcentre, hpoint, hA, Tube.dot_down]
      simp) θ, hcentre, hpoint, hA, Tube.ringPoint_down]
    conv_lhs => arg 2; rw [show ((p j - ↑s * d * Real.sin (2 * Real.pi * θ),
      -(↑s * d * Real.cos (2 * Real.pi * θ)), z') : ℝ × ℝ × ℝ) =
        facePoint (p j) (↑s * d) z θ + (0, 0, Tube.unitClamp (φ u) - φ u) by
      simp [facePoint, hz']]
    exact hL.clampBox_facePoint_add j hρ hρg hz θ
  -- the curve `K (s, τ ·)` as a path
  let k : Path (⟨(p j, -((s : ℝ) * d), L.height),
      hL.frontPoint_mem_complement j hρ hρ1 (Or.inr rfl)⟩ : L.complement)
      ⟨(p j, -((s : ℝ) * d), 0), hL.frontPoint_mem_complement j hρ hρ1 (Or.inl rfl)⟩ :=
    { toFun := fun u => ⟨K (s, τ u), hKc s (τ u) hs0'⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := Subtype.ext (by rw [hτ0]; exact (hKe s).1)
      target' := Subtype.ext (by rw [hτ1]; exact (hKe s).2) }
  have h1 : (hL.faceCircle j hρ hρg (Or.inr rfl)).Homotopic
      ((k.trans (hL.faceCircle j hρ hρg (Or.inl rfl))).trans k.symm) := by
    refine Path.Homotopic.conj_of_continuous_family
      ⟨fun x => ⟨Tube.clampBox L.height (M x), hMc x⟩,
        ((Tube.continuous_clampBox _).comp M.continuous).subtype_mk _⟩
      (fun θ => Subtype.ext (hface 0 _ (Or.inl ⟨rfl, rfl⟩) θ))
      (fun θ => Subtype.ext (hface 1 _ (Or.inr ⟨rfl, rfl⟩) θ))
      (fun u => Subtype.ext ?_) (fun u => Subtype.ext ?_)
    · show Tube.clampBox L.height (M (u, 0)) = K (s, τ u)
      rw [(hMends u).1, hclampK s u hs0']
    · show Tube.clampBox L.height (M (u, 1)) = K (s, τ u)
      rw [(hMends u).2, hclampK s u hs0']
  -- the square between `c` and `k`
  have hlerp : ∀ u : I, 1 - (u : ℝ) * (1 - (s : ℝ)) ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨by nlinarith [u.2.1, u.2.2, s.2.1, s.2.2], by nlinarith [u.2.1, u.2.2, s.2.1, s.2.2]⟩
  have hlerp0 : ∀ u : I, (0 : I) < ⟨1 - (u : ℝ) * (1 - (s : ℝ)), hlerp u⟩ := fun u =>
    Subtype.coe_lt_coe.1 (by
      rw [Icc.coe_zero]
      show 0 < 1 - (u : ℝ) * (1 - (s : ℝ))
      nlinarith [u.2.1, u.2.2, s.2.2])
  have hrep : hc.path.Homotopic (hc.path.reparam τ τ.continuous hτ0 hτ1) :=
    ⟨Path.Homotopy.reparam hc.path τ τ.continuous hτ0 hτ1⟩
  have h2 : (hc.path.trans (hL.faceStem j hd hd1 hρ hρ1 (Or.inl rfl))).Homotopic
      ((hL.faceStem j hd hd1 hρ hρ1 (Or.inr rfl)).trans k) := by
    refine (Path.Homotopic.hcomp hrep (Path.Homotopic.refl _)).trans ?_
    refine Path.Homotopic.of_square_edges
      ⟨fun x : I × I => ⟨K (⟨1 - (x.1 : ℝ) * (1 - (s : ℝ)), hlerp x.1⟩, τ x.2),
        hKc _ _ (hlerp0 x.1)⟩,
        Continuous.subtype_mk (K.continuous.comp
          ((Continuous.subtype_mk (by fun_prop) _).prodMk (τ.continuous.comp continuous_snd))) _⟩
      (fun u => ?_) (fun u => ?_) (fun u => ?_) (fun u => ?_)
    · refine Subtype.ext ?_
      show K (⟨1 - ((0 : I) : ℝ) * (1 - (s : ℝ)), _⟩, τ u) = c (τ u)
      rw [← hK1]
      congr 2
      exact Subtype.ext (by simp)
    · refine Subtype.ext ?_
      show K (⟨1 - (u : ℝ) * (1 - (s : ℝ)), _⟩, τ 1) =
        segPoint (p j, -d, 0) (p j, -((s : ℝ) * d), 0) u
      rw [hτ1, (hKe _).2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [segPoint] <;> ring
    · refine Subtype.ext ?_
      show K (⟨1 - (u : ℝ) * (1 - (s : ℝ)), _⟩, τ 0) =
        segPoint (p j, -d, L.height) (p j, -((s : ℝ) * d), L.height) u
      rw [hτ0, (hKe _).1]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [segPoint] <;> ring
    · refine Subtype.ext ?_
      show K (⟨1 - ((1 : I) : ℝ) * (1 - (s : ℝ)), _⟩, τ u) = K (s, τ u)
      congr 2
      exact Subtype.ext (by simp)
  have h3 : (hL.lasso j hd hd1 hρ hρg (Or.inr rfl)).Homotopic
      (hc.path.trans ((hL.lasso j hd hd1 hρ hρg (Or.inl rfl)).trans hc.path.symm)) :=
    Tube.homotopic_conj_of_square h1 h2
  exact ((hL.lasso_homotopic j hd hd1 hr hrg hρ hρg (Or.inr rfl)).trans h3).trans
    (Path.Homotopic.hcomp (Path.Homotopic.refl _)
      (Path.Homotopic.hcomp (hL.lasso_homotopic j hd hd1 hρ hρg hr hrg (Or.inl rfl))
        (Path.Homotopic.refl _)))

/-- **Meridians and parallels.**  In the group of a string link the meridian of a string times
the class of the loop of any of its parallels is that class times the meridian of the bottom face,
carried up along the front edge. -/
theorem meridianHom_of_mul_longitude (hL : L.IsStringLink p) (hc : L.IsParallel p j d c) :
    hL.meridianHom (FreeGroup.of j) *
        MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc))) =
      MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc))) *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (L.frontEdge.trans ((hL.meridianLoopBottom j).trans L.frontEdge.symm)))) := by
  have hg := gap_pos hL.point_injective hL.point_mem j
  have h := hL.meridianLoop_trans_longitudeLoop_homotopic hc (half_pos hg) (half_lt_self hg)
    (hL.lasso_top_homotopic hc (half_pos hg) (half_lt_self hg))
  rw [← Path.Homotopic.Quotient.eq] at h
  simp only [Path.Homotopic.Quotient.mk_trans] at h
  have key := congrArg (fun x => Path.Homotopic.Quotient.trans x
    (Path.Homotopic.Quotient.mk L.frontEdge).symm) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at key
  rw [IsStringLink.meridianHom, FreeGroup.lift_apply_of, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul]
  refine congrArg MulOpposite.op ?_
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  exact congrArg FundamentalGroup.fromPath key

end IsStringLink

end TangleB

end
