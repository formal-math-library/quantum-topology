import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrownSlam

/-!
# Straightening the bend before a slam

The bent lines move, off the grown cores, to the lifted bundle on its route, the line beside the
arm drawn over the height, and straight lines, as long as the crossings and the line beside the
arm stay on the outer side of the new ovals at the node.

## Main definitions

* `Canon.Clasper.RouteData.IsBeside`: such crossings and such a line beside the arm.

## Main results

* `Canon.Clasper.RouteData.sameType_bent`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow chartArcs slabConj SameType IsArcs)

/-- Systems of arcs that agree on the points with systems of one type are of one type. -/
theorem _root_.Canon.PlaneMotion.SameType.congr {C S : Set ℂ} {ψ ψ' : V → V}
    {A A' B B' : ℂ → ℝ → V} (h : SameType C S ψ ψ' A A') (hB : IsArcs C S B) (hB' : IsArcs C S B')
    (e : ∀ q ∈ S, B q = A q) (e' : ∀ q ∈ S, B' q = A' q) : SameType C S ψ ψ' B B' := by
  refine ⟨hB, hB', fun K hK => ?_⟩
  obtain ⟨K₀, K₁, h₀, h₁, ht⟩ := h.isotopicNear K hK
  refine ⟨K₀, K₁, ?_, ?_, ht⟩
  · rw [hK.replace_congr hB h.left fun q hq z _ => by rw [e q hq]]
    exact h₀
  · rw [hK.replace_congr hB' h.right fun q hq z _ => by rw [e' q hq]]
    exact h₁

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

/-- The crossings lifted by `Δ` and the line beside the arm over `y` keep on the outer side of
the ovals at the node. -/
structure IsBeside (Δ : ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop where
  lift : D.route.IsLift Δ
  lt_cross : ∀ a ∈ D.route.I, ∀ x, 2 < D.route.level a + Δ a x
  cross : ∀ a ∈ D.route.I, ∀ x,
    nodeTurn 2 (planePoint (D.route.level a + Δ a x) x) ∉ boxSqueeze M.δ '' starOvals
  contDiff_y : ContDiff ℝ ∞ y
  y_eq : ∀ u, 3 / 2 ≤ |u| → y u = (leafPoint (M := M)).im
  y_mem : ∀ u, y u ∈ Ioc (2 : ℝ) 3
  y_notMem : ∀ u, nodeTurn 1 (planePoint (y u) u) ∉ boxSqueeze M.δ '' starOvals

/-- The points of the lines beside the bundle. -/
def sideLines : Set ℂ := (fun b => (⟨D.side, D.route.L + b⟩ : ℂ)) '' D.offsets

open Classical in
/-- The arcs with the lines beside the bundle bent in part. -/
def slidArcs (t s k : ℝ) (Δ : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (q : ℂ) (u : ℝ) : V :=
  if q ∈ D.sideLines then D.bend t s k q u else D.arcs 1 Δ y q u

lemma bend_side (t s k b u : ℝ) :
    D.bend t s k ⟨D.side, D.route.L + b⟩ u =
      !₂[D.side + s * D.route.phi u, D.route.L + b - k * (D.route.L * D.route.kappa u),
        u - t * D.route.psi (D.side + s * D.route.phi u)] := rfl

lemma notMem_bundle_of_side {q : ℂ} (hq : q ∈ D.sideLines) :
    q ∉ D.bundle ∧ q ≠ leafPoint (M := M) ∧ q ∉ M.S := by
  obtain ⟨b, hb, rfl⟩ := hq
  obtain ⟨hb1, hb2⟩ := D.offsets_subset hb
  refine ⟨?_, fun e => ?_, fun hS => disjoint_left.1 M.others_outside hS ?_⟩
  · rintro ⟨a, -, e⟩
    have := congrArg Complex.im e
    dsimp at this
    linarith
  · have := congrArg Complex.im e
    dsimp at this
    linarith [(leafPoint_im_mem (M := M)).1, D.L_lt]
  · obtain ⟨h1, h2⟩ := D.abscissa_mem D.side (mem_insert _ _)
    exact .inr ⟨⟨by linarith, by linarith⟩, by dsimp; linarith [D.L_lt]⟩

lemma arcs_bundle (t : ℝ) (Δ : ℝ → ℝ → ℝ) (y : ℝ → ℝ) {a : ℝ} (ha : a ∈ D.route.I) (u : ℝ) :
    D.arcs t Δ y ⟨a, D.route.L⟩ u = D.route.curve t Δ a u := by
  classical
  exact if_pos ⟨a, ha, rfl⟩

lemma arcs_leafPoint (t : ℝ) (Δ : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (u : ℝ) :
    D.arcs t Δ y (leafPoint (M := M)) u = !₂[0, y u, u] := by
  classical
  rw [arcs, if_neg D.leafPoint_notMem_bundle, if_pos rfl]

lemma arcs_of_mem_S (t : ℝ) (Δ : ℝ → ℝ → ℝ) (y : ℝ → ℝ) {q : ℂ} (hq : q ∈ M.S) (u : ℝ) :
    D.arcs t Δ y q u = point q u := by
  classical
  have hout := disjoint_left.1 M.others_outside hq
  rw [arcs, if_neg ?_, if_neg ?_]
  · rintro rfl
    obtain ⟨h1, h2⟩ := leafPoint_im_mem (M := M)
    exact hout (.inr ⟨by norm_num [leafPoint], h2⟩)
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := D.abscissa_mem a (.inr ha)
    exact hout (.inr ⟨⟨by linarith, by linarith⟩, by dsimp; linarith [D.L_lt]⟩)

/-- With no bend left the lines are straight. -/
lemma arcs_eq_slidArcs (Δ : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (q : ℂ) :
    D.arcs 1 Δ y q = D.slidArcs 0 0 0 Δ y q := by
  classical
  funext u
  by_cases hm : q ∈ D.sideLines
  · obtain ⟨hb', hp', -⟩ := D.notMem_bundle_of_side hm
    rw [slidArcs, if_pos hm, arcs, if_neg hb', if_neg hp']
    simp [bend, point]
  · rw [slidArcs, if_neg hm]

/-- A bent side line stays beyond the column towards the row, at bounded abscissae. -/
lemma bend_side_mem {s k : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) (b u : ℝ) :
    D.side + s * D.route.phi u ∈ Icc (-9 / 2 : ℝ) (29 / 10) ∧
      D.route.L + b ≤ D.route.L + b - k * (D.route.L * D.route.kappa u) ∧
      D.route.L + b - k * (D.route.L * D.route.kappa u) ≤ b := by
  obtain ⟨h1, h2⟩ := D.phi_mem D.side (mem_insert _ _) u
  obtain ⟨g1, g2⟩ := D.abscissa_mem D.side (mem_insert _ _)
  obtain ⟨k0, k1⟩ := D.route.kappa_mem u
  have hkk : 0 ≤ k * D.route.kappa u := mul_nonneg hk.1 k0
  have hkk' : k * D.route.kappa u ≤ 1 := mul_le_one₀ hk.2 k0 k1
  have hL := D.L_lt
  refine ⟨⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, by nlinarith, by nlinarith⟩

/-- Along a bent side line the height lies between the descended one and the time. -/
lemma bend_side_height {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hts : t = 0 ∨ s = 1) (u : ℝ) :
    u - t * D.route.psi (D.side + s * D.route.phi u) = u ∨
      u ∈ Ioo D.route.zt D.route.ztop ∧ D.route.phi u ≠ 0 ∧
        2 < u - t * D.route.psi (D.side + s * D.route.phi u) ∧
        u - t * D.route.psi (D.side + s * D.route.phi u) ≤ u := by
  by_cases hφ : D.route.phi u = 0
  · exact .inl (by simp [hφ, D.psi_side])
  rcases hts with rfl | rfl
  · exact .inl (by simp)
  have hu : u ∈ Ioo D.route.zt D.route.ztop := by_contra fun h => hφ (D.route.phi_eq_zero u h)
  have h := D.descent D.side (mem_insert _ _) u (Ioo_subset_Icc_self hu)
  have h0 := D.route.psi_nonneg (D.side + D.route.phi u)
  rw [one_mul]
  exact .inr ⟨hu, hφ, by nlinarith [ht.2], by nlinarith [ht.1]⟩

/-- The bent side lines and the lifted route with straight lines are arcs. -/
theorem isArcs_slidArcs {Δ : ℝ → ℝ → ℝ} {y : ℝ → ℝ} (h : D.IsBeside Δ y) {t s k : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1)
    (hts : t = 0 ∨ s = 1) :
    IsArcs D.C' D.points (chartArcs D.Lo D.Hi (D.slidArcs t s k Δ y)) := by
  classical
  have hlo : D.Lo < D.Hi := by linarith [D.Lo_lt_zt, D.zt_le_ztop, D.ztop_lt]
  have hδ := M.delta_mem
  have hA := D.isArcs_arcs (t := 1) (by simp) h.lift h.contDiff_y (fun u hu => h.y_eq u ?_)
    (fun u => abs_le.2 ⟨by linarith [(h.y_mem u).1], (h.y_mem u).2⟩)
    (fun a ha u hu => ?_) fun a ha => (lt_trans two_pos (h.y_mem _).1).ne'
  rotate_left
  · rcases not_and_or.1 hu with h1 | h1
    · linarith [neg_le_abs u, not_lt.1 h1, D.Lo_lt, M.lo_lt, hδ.1]
    · linarith [le_abs_self u, not_lt.1 h1, D.hi_lt_top, M.lt_hi, hδ.1]
  · rw [one_mul, D.route.level_eq a ha u hu]
    exact ⟨by linarith [h.lt_cross a ha (a + D.route.phi u), D.Lo_lt, M.lo_lt, hδ.1],
      by linarith [h.lift.le_top a ha (a + D.route.phi u), D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  set S' := D.sideLines with hS'
  have hB : IsArcs D.C' S' (chartArcs D.Lo D.Hi fun q => D.bend t s k q) := by
    refine PlaneMotion.isArcs_chartArcs hlo (fun q _ => ?_) ?_ ?_ ?_ ?_
    · have c := (D.route.contDiff_phi.const_smul s)
      exact contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp [bend]
        exacts [contDiff_const.add (by simpa using c),
          contDiff_const.sub (contDiff_const.mul (contDiff_const.mul D.route.contDiff_kappa)),
          contDiff_id.sub (contDiff_const.mul
            (D.route.contDiff_psi.comp (contDiff_const.add (by simpa using c))))]
    · rintro _ ⟨b, -, rfl⟩ u hu
      have hu' : u ∉ Ioo D.route.zt D.route.ztop := fun hm =>
        hu ⟨D.Lo_lt_zt.trans hm.1, hm.2.trans D.ztop_lt⟩
      simp [bend_side, D.route.phi_eq_zero u hu', D.route.kappa_eq_zero u hu', D.psi_side, point]
    · rintro _ ⟨b, hb, rfl⟩ u hu
      obtain ⟨⟨x1, x2⟩, y1, y2⟩ := D.bend_side_mem hs hk b u
      obtain ⟨b1, b2⟩ := D.offsets_subset hb
      rw [bend_side]
      refine ⟨interior_subset (D.rect_subset ⟨?_, ?_⟩), ?_⟩
      · simp [shadow]
        constructor <;> linarith
      · simp [shadow]
        constructor <;> linarith [D.L_lt]
      rcases D.bend_side_height (s := s) ht hts u with e | ⟨-, -, e1, e2⟩
      · simpa [e] using hu
      · simp
        exact ⟨by linarith [D.Lo_lt, M.lo_lt, hδ.1], by linarith [hu.2]⟩
    · rintro _ ⟨b, -, rfl⟩ u hu h0
      have hc : ∀ i : Fin 3, HasDerivAt (fun w => D.bend t s k ⟨D.side, D.route.L + b⟩ w i) 0 u :=
          by
        intro i
        have hd : HasDerivAt (D.bend t s k ⟨D.side, D.route.L + b⟩) 0 u := h0 ▸ by
          refine (ContDiff.differentiable (n := ∞) ?_ (by simp) u).hasDerivAt
          exact contDiff_euclidean.2 fun i => by
            fin_cases i <;> simp [bend]
            exacts [contDiff_const.add (contDiff_const.mul D.route.contDiff_phi),
              contDiff_const.sub (contDiff_const.mul (contDiff_const.mul D.route.contDiff_kappa)),
              contDiff_id.sub (contDiff_const.mul (D.route.contDiff_psi.comp
                (contDiff_const.add (contDiff_const.mul D.route.contDiff_phi))))]
        simpa [Function.comp_def] using
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u hd
      have hx := hc 0
      have hz := hc 2
      simp only [bend_side, Matrix.cons_val_zero, Matrix.cons_val] at hx hz
      have hψ : HasDerivAt (fun w => t * D.route.psi (D.side + s * D.route.phi w)) 0 u := by
        simpa using ((((D.route.contDiff_psi.differentiable (by simp) _).hasDerivAt).comp u hx)
          ).const_mul t
      have h1' := (hasDerivAt_id' u).sub hψ
      rw [Pi.sub_def, sub_zero] at h1'
      exact one_ne_zero (h1'.unique hz)
    · rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩ u _ u' _ e
      have e0 := congrArg (fun p : V => p 0) e
      have e1 := congrArg (fun p : V => p 1) e
      have e2 := congrArg (fun p : V => p 2) e
      simp only [bend_side, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
      rw [e0] at e2
      obtain rfl : u = u' := by linarith
      exact ⟨by rw [show b = b' by linarith], rfl⟩
  have eB : ∀ q ∈ S', chartArcs D.Lo D.Hi (D.slidArcs t s k Δ y) q =
      chartArcs D.Lo D.Hi (fun q => D.bend t s k q) q := fun q hq => funext fun z =>
    congrArg (PlaneMotion.ofSlab D.Lo D.Hi) (if_pos hq)
  have eA : ∀ q ∉ S', chartArcs D.Lo D.Hi (D.slidArcs t s k Δ y) q =
      chartArcs D.Lo D.Hi (D.arcs 1 Δ y) q := fun q hq => funext fun z =>
    congrArg (PlaneMotion.ofSlab D.Lo D.Hi) (if_neg hq)
  have hsub : S' ⊆ D.points := fun q hq => .inr hq
  have hne : ∀ q ∈ S', ∀ q' ∈ D.points, q' ∉ S' → ∀ u u',
      D.bend t s k q u ≠ D.arcs 1 Δ y q' u' := by
    rintro _ ⟨b, hb, rfl⟩ q' hq' hne u u' e
    obtain ⟨⟨x1, x2⟩, y1, y2⟩ := D.bend_side_mem hs hk b u
    obtain ⟨b1, b2⟩ := D.offsets_subset hb
    have e0 := congrArg (fun p : V => p 0) e
    have e1 := congrArg (fun p : V => p 1) e
    have e2 := congrArg (fun p : V => p 2) e
    rw [bend_side] at e0 e1 e2
    rcases hq' with ((hS | hp) | ⟨a, ha, rfl⟩) | hq'
    · rw [D.arcs_of_mem_S _ _ _ hS] at e0 e1
      simp [point] at e0 e1
      exact disjoint_left.1 M.others_outside hS
        (.inr ⟨⟨by linarith, by linarith⟩, by linarith⟩)
    · rw [mem_singleton_iff.1 hp, D.arcs_leafPoint] at e1
      simp at e1
      linarith [(h.y_mem u').1]
    · simp only [D.arcs_bundle _ _ _ ha, LeafRoute.curve_apply_zero, LeafRoute.curve_apply_one,
        LeafRoute.curve_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        at e0 e1 e2
      by_cases hφ : D.route.phi u' = 0
      · obtain ⟨a1, a2⟩ := D.abscissa_mem a (.inr ha)
        have hb0 : D.route.bump Δ a u' = 0 := by
          simp only [LeafRoute.bump, hφ, add_zero]
          split_ifs
          · obtain ⟨η, hη, h0⟩ := h.lift.eq_zero a ha
            exact h0 a (by linarith [neg_le_abs a])
          · rfl
        rw [e0, hφ, add_zero, D.route.psi_eq_zero a ha, hb0] at e2
        simp only [mul_zero, sub_zero, add_zero] at e2
        subst e2
        obtain ⟨k0, k1⟩ := D.route.kappa_mem u
        nlinarith [mul_nonneg (sub_nonneg.2 hk.2) k0, D.L_lt]
      · rw [D.route.kappa_eq_one u' hφ, sub_self, mul_zero] at e1
        linarith
    · exact hne hq'
  refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z hz => ?_, fun q hq z hz => ?_,
    fun q hq q' hq' z hz z' hz' e => ?_⟩
  · by_cases hm : q ∈ S'
    · exact eB q hm ▸ hB.contDiff q hm
    · exact eA q hm ▸ hA.contDiff q hq
  · by_cases hm : q ∈ S'
    · rw [eB q hm]; exact hB.ends q hm z hz
    · rw [eA q hm]; exact hA.ends q hq z hz
  · by_cases hm : q ∈ S'
    · rw [eB q hm]; exact hB.mem q hm z hz
    · rw [eA q hm]; exact hA.mem q hq z hz
  · by_cases hm : q ∈ S'
    · rw [eB q hm]; exact hB.deriv_ne_zero q hm z hz
    · rw [eA q hm]; exact hA.deriv_ne_zero q hq z hz
  · by_cases hm : q ∈ S' <;> by_cases hm' : q' ∈ S'
    · rw [eB q hm, eB q' hm'] at e
      exact hB.injective q hm q' hm' z hz z' hz' e
    · rw [eB q hm, eA q' hm'] at e
      exact absurd (PlaneMotion.injective_ofSlab hlo e) (hne q hm q' hq' hm' _ _)
    · rw [eA q hm, eB q' hm'] at e
      exact absurd (PlaneMotion.injective_ofSlab hlo e).symm (hne q' hm' q hq hm _ _)
    · rw [eA q hm, eA q' hm'] at e
      exact hA.injective q hq q' hq' z hz z' hz' e

/-- The arcs with the side lines bent in part miss the grown cores. -/
theorem slidArcs_notMem {Δ : ℝ → ℝ → ℝ} {y : ℝ → ℝ} (h : D.IsBeside Δ y) {t s k : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1)
    (hts : t = 0 ∨ s = 1 ∧ k = 1) {q : ℂ} (hq : q ∈ D.points) (u : ℝ) :
    D.slidArcs t s k Δ y q u ∉ M.grownCores := by
  classical
  have hδ := M.delta_mem
  have hhi : 2 + M.δ < M.hi := M.lt_hi
  have hzt : M.hi < D.route.zt := D.hi_lt_top.trans D.top_lt_zt
  suffices key : ∀ p : V, D.slidArcs t s k Δ y q u = p →
      p ∉ M.cores ∧ p ∉ boxSqueeze M.δ '' starOvals by
    rintro (hm | hm)
    exacts [(key _ rfl).1 hm, (key _ rfl).2 hm]
  -- above the box of the leaf and over the column, or off the plan, or above the tree
  have hcol : ∀ p : V, shadow p ∈ leafColumn → (p ∉ slab) → p ∉ M.cores := fun p hp hps hm =>
    hps (M.column_subset p (M.cores_subset hm) hp)
  have hC : ∀ p : V, p 1 ≤ D.route.L + 4 → p ∉ M.cores := fun p hp hm =>
    D.notMem_C (shadow p) (by simpa [shadow] using hp) (M.region_subset p (M.cores_subset hm)).1
  have hhigh : ∀ p : V, M.hi < p 2 → p ∉ M.cores ∧ p ∉ boxSqueeze M.δ '' starOvals := fun p hp =>
    ⟨fun hm => absurd (M.region_subset p (M.cores_subset hm)).2.2 hp.not_gt, fun hm => by
      linarith [(LeafModel.squeezed_starOvals_bounds hm).2.2.2, le_abs_self (p 2)]⟩
  intro p e
  by_cases hside : q ∈ D.sideLines
  · rw [slidArcs, if_pos hside] at e
    obtain ⟨b, hb, rfl⟩ := hside
    obtain ⟨⟨x1, x2⟩, y1, y2⟩ := D.bend_side_mem hs hk b u
    obtain ⟨b1, b2⟩ := D.offsets_subset hb
    rw [bend_side] at e
    refine ⟨?_, fun hm => ?_⟩
    · by_cases hκ : D.route.kappa u = 0
      · refine hC p ?_
        rw [← e]
        simp [hκ]
        linarith
      have hu : u ∈ Ioo D.route.zt D.route.ztop := by_contra fun h => hκ (D.route.kappa_eq_zero u h)
      rcases D.bend_side_height (s := s) ht (hts.imp_right (·.1)) u with ez | ⟨-, hφ, e1, -⟩
      · refine (hhigh p ?_).1
        rw [← e]
        simp [ez]
        linarith [hu.1]
      rcases hts with rfl | ⟨rfl, rfl⟩
      · refine (hhigh p ?_).1
        rw [← e]
        simp
        linarith [hu.1]
      refine hcol p ?_ ?_
      · rw [← e]
        exact ⟨by simp [shadow]; constructor <;> linarith, by
          simp [shadow, D.route.kappa_eq_one u hφ, abs_le]; constructor <;> linarith⟩
      · rintro ⟨-, -, -, hs2⟩
        rw [← e] at hs2
        simp at hs2 e1
        linarith
    · have := (LeafModel.squeezed_starOvals_bounds hm).2.1
      rw [← e] at this
      simp at this
      linarith
  rw [slidArcs, if_neg hside] at e
  rcases hq with ((hS | hp) | ⟨a, ha, rfl⟩) | hq
  · rw [D.arcs_of_mem_S _ _ _ hS] at e
    subst e
    refine ⟨fun hm => M.others_avoid _ hm (by simpa using hS), fun hm => ?_⟩
    obtain ⟨h0, -, -, -⟩ := LeafModel.squeezed_starOvals_bounds hm
    obtain ⟨o, -, eo⟩ := hm
    obtain ⟨-, ⟨-, h1⟩, -⟩ := ((boxSqueeze_props hδ.1).2.1 o).2
    rw [eo] at h1
    simp [point] at h0 h1
    exact disjoint_left.1 M.others_outside hS (.inr ⟨⟨by linarith [(abs_le.1 h0).1],
      by linarith [(abs_le.1 h0).2]⟩, by linarith [hδ.2]⟩)
  · rw [mem_singleton_iff.1 hp, D.arcs_leafPoint] at e
    have e' : p = nodeTurn 1 (planePoint (y u) u) := by
      rw [← e, ClasperModels.nodeTurn_one]
      simp [planePoint]
    refine ⟨hcol p ?_ ?_, e' ▸ h.y_notMem u⟩
    · rw [← e]
      exact ⟨by norm_num [shadow], by
        simp [shadow, abs_le]; constructor <;> linarith [(h.y_mem u).1, (h.y_mem u).2]⟩
    · rintro ⟨-, ⟨-, hy'⟩, -⟩
      rw [← e] at hy'
      simp at hy'
      linarith [(h.y_mem u).1]
  · rw [D.arcs_bundle _ _ _ ha] at e
    subst e
    obtain ⟨a1, a2⟩ := D.abscissa_mem a (.inr ha)
    by_cases hκ : D.route.kappa u = 0
    · refine ⟨hC _ (by simp [hκ]), fun hm => ?_⟩
      have := (LeafModel.squeezed_starOvals_bounds hm).2.1
      simp [hκ] at this
      linarith [D.L_lt]
    have hu : u ∈ Ioo D.route.zt D.route.ztop := by_contra fun h => hκ (D.route.kappa_eq_zero u h)
    by_cases hφ : D.route.phi u = 0
    · refine hhigh _ ?_
      have hb0 : D.route.bump Δ a u = 0 := by
        simp only [LeafRoute.bump, hφ, add_zero]
        split_ifs
        · obtain ⟨η, hη, h0⟩ := h.lift.eq_zero a ha
          exact h0 a (by linarith [neg_le_abs a])
        · rfl
      simp [hφ, D.route.psi_eq_zero a ha, hb0]
      linarith [hu.1]
    have hk1 := D.route.kappa_eq_one u hφ
    obtain ⟨p1, p2⟩ := D.phi_mem a (.inr ha) u
    have hsh : shadow (D.route.curve 1 Δ a u) ∈ leafColumn :=
      ⟨by simp [shadow]; constructor <;> linarith, by simp [shadow, hk1]⟩
    by_cases hw : u ∈ Icc D.route.Za D.route.Zb
    · have ez : D.route.curve 1 Δ a u 2 =
          D.route.level a + Δ a (a + D.route.phi u) := by
        rw [LeafRoute.curve_apply_two, one_mul, D.route.level_eq a ha u hw]
        simp [LeafRoute.bump, hw.1, hw.2]
      refine ⟨hcol _ hsh fun hsl => ?_, ?_⟩
      · have := hsl.2.2.2
        linarith [h.lt_cross a ha (a + D.route.phi u)]
      · have e' : D.route.curve 1 Δ a u =
            nodeTurn 2 (planePoint (D.route.level a + Δ a (a + D.route.phi u))
              (a + D.route.phi u)) := by
          ext i
          fin_cases i <;> simp [ClasperModels.nodeTurn_two, planePoint, hk1, ← ez]
        exact e' ▸ h.cross a ha _
    · have ez : D.route.curve 1 Δ a u 2 = u - D.route.psi (a + D.route.phi u) := by
        simp [LeafRoute.bump, hw]
      refine ⟨hcol _ hsh fun hsl => ?_, fun hm => ?_⟩
      · linarith [hsl.2.2.2, D.descent a (.inr ha) u (Ioo_subset_Icc_self hu)]
      · obtain ⟨h0, -, -, h2⟩ := LeafModel.squeezed_starOvals_bounds hm
        simp only [LeafRoute.curve_apply_zero] at h0
        have := D.route.lt_outside a ha u hw
          ⟨by linarith [(abs_le.1 h0).1], by linarith [(abs_le.1 h0).2]⟩
        linarith [le_abs_self (D.route.curve 1 Δ a u 2), D.hi_lt_top]
  · exact absurd hq hside

/-- Off the grown cores the bent lines move to the lifted route, the line beside the arm over
`y` and straight lines, if every intermediate lift keeps beside the ovals at the node. -/
theorem sameType_bent {ψ : V → V} (hclosed : IsClosed M.grownCores)
    (hZ : ∀ p ∈ M.grownCores, shadow p ∈ D.C' ∧ p 2 ∈ Icc D.Lo D.Hi)
    (hψ : ContDiffOn ℝ ∞ ψ M.grownCoresᶜ) (hinj : InjOn ψ M.grownCoresᶜ)
    (hd : ∀ x ∈ M.grownCoresᶜ, Injective (fderiv ℝ ψ x))
    (hfix : ∀ p, ¬(shadow p ∈ D.C' ∧ p 2 ∈ Icc D.Lo D.Hi) → ψ p = p) {Δ : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hb : ∀ σ ∈ Icc (0 : ℝ) 1, D.IsBeside (fun a x => σ * Δ a x)
      fun u => (1 - σ) * (leafPoint (M := M)).im + σ * y u) :
    SameType D.C' D.points (slabConj D.Lo D.Hi ψ) (slabConj D.Lo D.Hi ψ)
      (chartArcs D.Lo D.Hi D.bentArcs) (chartArcs D.Lo D.Hi (D.arcs 1 Δ y)) := by
  classical
  have hlo : D.Lo < D.Hi := by linarith [D.Lo_lt_zt, D.zt_le_ztop, D.ztop_lt]
  have h1 : D.IsBeside Δ y := by simpa using hb 1 (by simp)
  have h0 := hb 0 (by simp)
  -- one step: the parameters and the lift move linearly
  have step : ∀ (t s k : ℝ → ℝ) (Δ' : ℝ → ℝ → ℝ → ℝ) (y' : ℝ → ℝ → ℝ),
      ContDiff ℝ ∞ t → ContDiff ℝ ∞ s → ContDiff ℝ ∞ k →
      (∀ a ∈ D.route.I, ContDiff ℝ ∞ fun x : ℝ × ℝ => D.route.curve 1 (Δ' x.1) a x.2) →
      ContDiff ℝ ∞ (fun x : ℝ × ℝ => y' x.1 x.2) →
      (∀ σ ∈ Icc (0 : ℝ) 1, t σ ∈ Icc (0 : ℝ) 1 ∧ s σ ∈ Icc (0 : ℝ) 1 ∧ k σ ∈ Icc (0 : ℝ) 1 ∧
        (t σ = 0 ∨ s σ = 1 ∧ k σ = 1) ∧ D.IsBeside (Δ' σ) (y' σ)) →
      SameType D.C' D.points (slabConj D.Lo D.Hi ψ) (slabConj D.Lo D.Hi ψ)
        (chartArcs D.Lo D.Hi (D.slidArcs (t 0) (s 0) (k 0) (Δ' 0) (y' 0)))
        (chartArcs D.Lo D.Hi (D.slidArcs (t 1) (s 1) (k 1) (Δ' 1) (y' 1))) := by
    intro t s k Δ' y' ct cs ck cΔ cy hp
    refine PlaneMotion.sameType_of_family hlo
      (c := fun σ => D.slidArcs (t σ) (s σ) (k σ) (Δ' σ) (y' σ)) hclosed hZ hψ hinj hd
      hfix (fun q hq => ?_) (fun σ hσ => ?_) fun σ hσ q hq u _ => ?_
    · by_cases hm : q ∈ D.sideLines
      · simp only [slidArcs, if_pos hm]
        have cu : ContDiff ℝ ∞ fun x : ℝ × ℝ => q.re + s x.1 * D.route.phi x.2 :=
          contDiff_const.add ((cs.comp contDiff_fst).mul (D.route.contDiff_phi.comp contDiff_snd))
        exact contDiff_euclidean.2 fun i => by
          fin_cases i <;> simp [bend]
          exacts [cu, contDiff_const.sub ((ck.comp contDiff_fst).mul
              (contDiff_const.mul (D.route.contDiff_kappa.comp contDiff_snd))),
            contDiff_snd.sub ((ct.comp contDiff_fst).mul (D.route.contDiff_psi.comp cu))]
      simp only [slidArcs, if_neg hm]
      rcases hq with ((hS | hp') | ⟨a, ha, rfl⟩) | hq
      · simp only [D.arcs_of_mem_S _ _ _ hS]
        exact (PlaneMotion.contDiff_point_left q).comp contDiff_snd
      · simp only [mem_singleton_iff.1 hp', D.arcs_leafPoint]
        exact contDiff_euclidean.2 fun i => by
          fin_cases i <;> simp
          exacts [contDiff_const, cy, contDiff_snd]
      · simp only [D.arcs_bundle _ _ _ ha]
        exact cΔ a ha
      · exact absurd hq hm
    · obtain ⟨i1, i2, i3, i4, i5⟩ := hp σ hσ
      exact D.isArcs_slidArcs i5 i1 i2 i3 (i4.imp_right (·.1))
    · obtain ⟨i1, i2, i3, i4, i5⟩ := hp σ hσ
      exact D.slidArcs_notMem i5 i1 i2 i3 i4 hq u
  have cid : ContDiff ℝ ∞ fun σ : ℝ => 1 - σ := contDiff_const.sub contDiff_id
  have cconst : ∀ a ∈ D.route.I, ContDiff ℝ ∞ fun x : ℝ × ℝ => D.route.curve 1 Δ a x.2 :=
    fun a ha => (LeafRoute.contDiff_curve h1.lift ha).comp (f := fun x : ℝ × ℝ => ((1 : ℝ), x.2))
      (contDiff_const.prodMk contDiff_snd)
  have cy : ContDiff ℝ ∞ fun x : ℝ × ℝ => y x.2 := h1.contDiff_y.comp contDiff_snd
  have sA := step (fun σ => 1 - σ) (fun _ => 1) (fun _ => 1) (fun σ a x => σ * Δ a x)
    (fun σ u => (1 - σ) * (leafPoint (M := M)).im + σ * y u) cid contDiff_const contDiff_const
    (fun a ha => ?_) ?_ fun σ hσ => ⟨⟨by linarith [hσ.2], by linarith [hσ.1]⟩, by simp, by simp,
      .inr ⟨rfl, rfl⟩, hb σ hσ⟩
  rotate_left
  · have hbump : ∀ σ u, D.route.bump (fun a x => σ * Δ a x) a u = σ * D.route.bump Δ a u :=
      fun σ u => by simp only [LeafRoute.bump]; split_ifs <;> simp
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [LeafRoute.curve, hbump]
      exacts [contDiff_const.add (D.route.contDiff_phi.comp contDiff_snd),
        contDiff_const.mul (contDiff_const.sub (D.route.contDiff_kappa.comp contDiff_snd)),
        (contDiff_snd.sub (D.route.contDiff_psi.comp (contDiff_const.add
          (D.route.contDiff_phi.comp contDiff_snd)))).add
          (contDiff_fst.mul ((LeafRoute.contDiff_bump h1.lift ha).comp contDiff_snd))]
  · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_fst.mul cy)
  have sB := step (fun _ => 0) (fun σ => 1 - σ) (fun _ => 1) (fun _ => Δ) (fun _ => y)
    contDiff_const cid contDiff_const cconst cy fun σ hσ =>
      ⟨by simp, ⟨by linarith [hσ.2], by linarith [hσ.1]⟩, by simp, .inl rfl, h1⟩
  have sC := step (fun _ => 0) (fun _ => 0) (fun σ => 1 - σ) (fun _ => Δ) (fun _ => y)
    contDiff_const contDiff_const cid cconst cy fun σ hσ =>
      ⟨by simp, by simp, ⟨by linarith [hσ.2], by linarith [hσ.1]⟩, .inl rfl, h1⟩
  simp only [sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] at sA sB sC
  have e₀ : ∀ q ∈ D.points, D.bentArcs q =
      D.slidArcs 1 1 1 (fun _ _ => 0) (fun _ => (leafPoint (M := M)).im) q := by
    intro q hq
    funext u
    by_cases hm : q ∈ D.sideLines
    · obtain ⟨b, hb', rfl⟩ := hm
      rw [slidArcs, if_pos ⟨b, hb', rfl⟩, bentArcs,
        if_pos ⟨mem_insert _ _, by dsimp; linarith [(D.offsets_subset hb').2]⟩]
    rw [slidArcs, if_neg hm]
    rcases hq with ((hS | hp') | ⟨a, ha, rfl⟩) | hq
    · rw [D.arcs_of_mem_S _ _ _ hS, bentArcs, if_neg fun hc => ?_]
      obtain ⟨h1', h2'⟩ := D.abscissa_mem _ hc.1
      exact disjoint_left.1 M.others_outside hS
        (.inr ⟨⟨by linarith, by linarith⟩, by linarith [hc.2, D.L_lt]⟩)
    · rw [mem_singleton_iff.1 hp', D.arcs_leafPoint, bentArcs, if_neg fun hc => by
        linarith [hc.2, (leafPoint_im_mem (M := M)).1, D.L_lt]]
      simp [point, leafPoint]
    · rw [D.arcs_bundle _ _ _ ha, bentArcs, if_pos ⟨.inr ha, le_rfl⟩]
      ext i
      fin_cases i <;> simp [bend, LeafRoute.bump]
      ring
    · exact absurd hq hm
  have e₁ : ∀ q ∈ D.points, D.arcs 1 Δ y q = D.slidArcs 0 0 0 Δ y q := fun q _ =>
    D.arcs_eq_slidArcs Δ y q
  have h := sA.trans (sB.trans sC)
  have ec : ∀ {c c' : ℂ → ℝ → V}, (∀ q ∈ D.points, c q = c' q) →
      ∀ q ∈ D.points, chartArcs D.Lo D.Hi c q = chartArcs D.Lo D.Hi c' q := fun e q hq =>
    funext fun z => by simp only [chartArcs, e q hq]
  refine h.congr ?_ ?_ (ec e₀) (ec e₁)
  · have h' := h.left
    refine ⟨fun q hq => ec e₀ q hq ▸ h'.contDiff q hq, fun q hq z hz => ?_, fun q hq z hz => ?_,
      fun q hq z hz => ?_, fun q hq q' hq' z hz z' hz' e => ?_⟩
    · rw [ec e₀ q hq]; exact h'.ends q hq z hz
    · rw [ec e₀ q hq]; exact h'.mem q hq z hz
    · rw [ec e₀ q hq]; exact h'.deriv_ne_zero q hq z hz
    · rw [ec e₀ q hq, ec e₀ q' hq'] at e; exact h'.injective q hq q' hq' z hz z' hz' e
  · have h' := h.right
    refine ⟨fun q hq => ec e₁ q hq ▸ h'.contDiff q hq, fun q hq z hz => ?_, fun q hq z hz => ?_,
      fun q hq z hz => ?_, fun q hq q' hq' z hz z' hz' e => ?_⟩
    · rw [ec e₁ q hq]; exact h'.ends q hq z hz
    · rw [ec e₁ q hq]; exact h'.mem q hq z hz
    · rw [ec e₁ q hq]; exact h'.deriv_ne_zero q hq z hz
    · rw [ec e₁ q hq, ec e₁ q' hq'] at e; exact h'.injective q hq q' hq' z hz z' hz' e

end RouteData

end Canon.Clasper
