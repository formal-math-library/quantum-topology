import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutSectors

/-!
# The parity in the sectors at the crossings of a layout

A vertical line near an arm at a crossing passes the surfaces once near the crossing, through the
triangle over the first side of the arm. So a parity of the triangles which vanishes above is zero
in the sectors round the arms of the lower strand and one in the others.

## Main definitions

* `Canon.UnorientedDiagram.Layout.probe`: the points of that line.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.parity_sector`.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset PLDisc Canon Filter
open scoped Topology

/-- Positive weights on the vertices of a set give a point of its open face. -/
theorem sum_mem_openFace {α F : Type*} [DecidableEq F] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → F} (hf : Function.Injective f) {t : Finset α} {w : α → ℝ} (hpos : ∀ v ∈ t, 0 < w v)
    (hsum : ∑ v ∈ t, w v = 1) : ∑ v ∈ t, w v • f v ∈ openFace (t.image f) := by
  refine ⟨Function.extend f w 0, forall_mem_image.2 fun v hv => ?_, ?_, ?_⟩
  · rw [hf.extend_apply]; exact hpos v hv
  all_goals
    rw [sum_image hf.injOn]
    simp only [hf.extend_apply, hsum]

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The point over a place near the arm in the direction `d`, at the height `z`. -/
def probe (c : Fin D.numCrossings) (d : Fin 4) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint ((P.crossingPoint c).1 + (axisVector d).1 / 4 + (axisVector (d + 1)).1 / 16,
    (P.crossingPoint c).2 + (axisVector d).2 / 4 + (axisVector (d + 1)).2 / 16) z

variable {P}

/-- The coordinates of a probe. -/
theorem crossCoord_probe (c : Fin D.numCrossings) (d : Fin 4) (z : ℝ) :
    P.crossCoord c d (P.probe c d z) = 1 / 4 ∧ P.crossCoord c (d + 1) (P.probe c d z) = 1 / 16 ∧
      P.probe c d z 2 = z := by
  fin_cases d <;> simp [crossCoord, probe, axisVector, spacePoint] <;> norm_num

/-- A probe moved up. -/
theorem probe_add (c : Fin D.numCrossings) (d : Fin 4) (z ε : ℝ) :
    P.probe c d z + ε • spacePoint (0, 0) 1 = P.probe c d (z + ε) := by
  ext i
  fin_cases i <;> simp [probe, spacePoint]

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The triangle over a probe and the height at which it passes. -/
theorem eq_of_probe_mem {c : Fin D.numCrossings} {d : Fin 4} {z : ℝ} (hz : |z| ≤ 1)
    {t : Finset (Spot D)} (ht : t ∈ P.triangles)
    (hX : P.probe c d z ∈ convexHull ℝ (t.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3)))) :
    t = P.sideTriangle (squareAt (P.crossingPoint c) d, d) ∧
      z = 11 / 16 * spotHeight (P.spotAt (P.crossingPoint c) d) := by
  rw [coe_image] at hX
  obtain ⟨w, hw, hwX⟩ := exists_weight_of_mem_convexHull hX
  obtain ⟨ea, eb, ez⟩ := crossCoord_probe (P := P) c d z
  obtain ⟨h1, h2⟩ := abs_coord_add (P := P) c d (P.probe c d z)
  rw [ea, eb] at h1
  norm_num at h1
  have := abs_nonneg (P.probe c d z 0 - (P.crossingPoint c).1)
  have := abs_nonneg (P.probe c d z 1 - (P.crossingPoint c).2)
  obtain rfl := hP.boxWeight_eq ht hw hwX (c := c) (by linarith) (by linarith) (by rwa [ez])
  set v := P.crossingPoint c with hv
  set s := squareAt v d with hsq
  have mem : ∀ y, 0 < P.boxWeight (P.probe c d z) y → y ∈ t := fun y hy =>
    by_contra fun g => hy.ne' (hw.eq_zero y g)
  have hs : pointHat v (P.probe c d z 0) (P.probe c d z 1) = 11 / 16 := by
    rw [pointHat, max_eq_right (by linarith)]
    linarith
  obtain ⟨wo, wu⟩ := boxWeight_crossing c hs (by norm_num)
  rw [ez] at wo wu
  have hp : Spot.point (v + axisVector d) ∈ t := mem _ (by
    rw [boxWeight_neighbour, ea, eb]
    norm_num)
  have hc : Spot.centre s ∈ t := mem _ (by
    simp only [boxWeight, centreHat]
    refine lt_max_of_lt_right ?_
    fin_cases d <;> simp [hsq, probe, squareAt, axisVector, spacePoint, ← hv] <;>
      ring_nf <;> norm_num)
  have hbox : s ∈ box D := hP.squareAt_crossingPoint_mem c d
  have hne : ∀ q, t ≠ P.wallTriangle (c, q) := fun q e => by
    simp [e, wallTriangle, hub_of_mem (hP.squareAt_crossingPoint_mem c q)] at hp
  obtain ⟨a, -, rfl⟩ : ∃ a ∈ cells D, P.sideTriangle a = t := by
    rcases mem_union.1 ht with g | g
    · exact mem_image.1 g
    · obtain ⟨k, -, rfl⟩ := mem_image.1 g
      simp [wallTriangle, hub_of_mem (hP.squareAt_crossingPoint_mem k.1 k.2)] at hp
  have hau : a.1 = s := by
    simp only [sideTriangle, mem_insert, mem_singleton] at hc
    rcases hc with g | g | g
    · exact hub_eq_hub hbox (by rw [hub_of_mem hbox]; exact g.symm)
    all_goals exact absurd (Eq.mp (congrArg Spot.IsHub g) trivial) (not_isHub_spotAt _ _)
  have foot : ∀ y ∈ P.sideTriangle a, ¬y.IsHub →
      P.spotFoot y = cornerPoint s a.2 ∧ y = P.spotAt (cornerPoint s a.2) a.2 ∨
        P.spotFoot y = cornerPoint s (a.2 + 1) := fun y hy hh => by
    simp only [sideTriangle, mem_insert, mem_singleton, hau] at hy
    rcases hy with rfl | rfl | rfl
    exacts [absurd (isHub_hub _) hh, .inl ⟨spotFoot_spotAt _ _, rfl⟩, .inr (spotFoot_spotAt _ _)]
  have c0 : cornerPoint s d = v := cornerPoint_squareAt v d
  have c1 : cornerPoint s (d + 1) = v + axisVector d := by rw [cornerPoint_add_one, c0]
  have inj := cornerPoint_injective s
  -- one of the vertices above and below the crossing is one of the triangle
  obtain ⟨y, hy, hyf, hyh⟩ : ∃ y ∈ P.sideTriangle a, P.spotFoot y = v ∧
      (y = .over c ∨ y = .under c) := by
    rcases lt_or_ge 0 ((11 / 16 + z) / 2) with g | g
    · exact ⟨_, mem _ (by rwa [wo]), rfl, .inl rfl⟩
    · exact ⟨_, mem _ (by rw [wu]; linarith), rfl, .inr rfl⟩
  have hyn : ¬y.IsHub := by rcases hyh with rfl | rfl <;> exact id
  have had : a.2 = d := by
    rcases foot _ hp id with ⟨g, -⟩ | g <;> rcases foot y hy hyn with ⟨g', -⟩ | g' <;>
      simp only [spotFoot] at g <;> rw [hyf] at g'
    · have := g.trans g'.symm
      fin_cases d <;> simp [axisVector, Prod.ext_iff] at this
    · have := inj (g.symm.trans c1.symm); have := inj (g'.symm.trans c0.symm); omega
    · exact inj (g'.symm.trans c0.symm)
    · have := inj (g.symm.trans c1.symm); have := inj (g'.symm.trans c0.symm); omega
  refine ⟨by rw [← had, ← hau], ?_⟩
  have hyA : y = P.spotAt v d := by
    rcases foot y hy hyn with ⟨-, g⟩ | g
    · rwa [had, c0] at g
    · rw [hyf, had, ← c0] at g
      exact absurd (inj g) (by omega)
  have other : ∀ y', y' ≠ y → ¬y'.IsHub → P.spotFoot y' = v →
      P.boxWeight (P.probe c d z) y' = 0 := fun y' hne' hh' hf' => hw.eq_zero _ fun hm => by
    rcases foot y' hm hh' with ⟨-, g⟩ | g
    · exact hne' (g.trans (by rw [had, c0, ← hyA]))
    · rw [hf', had, ← c0] at g
      exact absurd (inj g) (by omega)
  rcases hyh with rfl | rfl <;> rw [← hyA, spotHeight]
  · have := other (.under c) (by simp) id rfl
    linarith
  · have := other (.over c) (by simp) id rfl
    linarith

omit hP in
/-- No triangle passes over a probe above the height one. -/
theorem probe_notMem_of_one_lt (c : Fin D.numCrossings) (d : Fin 4) {z : ℝ} (hz : 1 < z)
    (t : Finset (Spot D)) :
    P.probe c d z ∉ convexHull ℝ (t.image P.spotPoint :
      Set (EuclideanSpace ℝ (Fin 3))) := fun hX => by
  rw [coe_image] at hX
  obtain ⟨w, hw, hwX⟩ := exists_weight_of_mem_convexHull hX
  have hR : (4 : ℝ) ≤ boxEnd D := by
    exact_mod_cast (show (4 : ℤ) ≤ boxEnd D by unfold boxEnd; omega)
  have hle : ∀ y, P.spotPoint y 2 ≤ 1 := fun y => by
    cases y <;> simp [spotPoint, spacePoint]
    linarith
  have := congrArg (fun X : EuclideanSpace ℝ (Fin 3) => X 2) hwX
  simp only [(crossCoord_probe (P := P) c d z).2.2, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  have := sum_le_sum fun y (_ : y ∈ t) => mul_le_mul_of_nonneg_left (hle y) (hw.nonneg y)
  simp only [mul_one, hw.sum_eq] at this
  linarith

/-- The probe lies inside the triangle of its side at one height. -/
theorem probe_mem_openFace (c : Fin D.numCrossings) (d : Fin 4) :
    P.probe c d (11 / 16 * spotHeight (P.spotAt (P.crossingPoint c) d)) ∈
      openFace ((P.sideTriangle (squareAt (P.crossingPoint c) d, d)).image P.spotPoint) := by
  set v := P.crossingPoint c with hv
  set s := squareAt v d with hs
  set A := P.spotAt v d with hA
  have hbox : s ∈ box D := hP.squareAt_crossingPoint_mem c d
  have hB : P.spotAt (v + axisVector d) (d + 2) = .point (v + axisVector d) :=
    spotAt_of_forall_ne (fun c' e => crossingPoint_ne_add c c' d e.symm) _
  let w : Spot D → ℝ := fun y =>
    if y = .centre s then 1 / 8 else if y = .point (v + axisVector d) then 3 / 16 else 11 / 16
  have hAh : A = .over c ∨ A = .under c := by
    rw [hA, hv, hP.spotAt_crossingPoint]; split_ifs <;> simp
  have ht : P.sideTriangle (s, d) = {.centre s, A, .point (v + axisVector d)} := by
    rw [sideTriangle_squareAt, sideEdge, hub_of_mem hbox, hB]
  have n1 : Spot.centre s ≠ A := by rcases hAh with e | e <;> simp [e]
  have n2 : A ≠ .point (v + axisVector d) := by rcases hAh with e | e <;> simp [e]
  obtain ⟨hsum, hco⟩ := sum_three (P := P) n1 (by simp) n2 w
  have wA : w A = 11 / 16 := by simp only [w, if_neg n1.symm, if_neg n2]
  have key := sum_mem_openFace hP.spotPoint_injective (t := P.sideTriangle (s, d)) (w := w)
    (fun y _ => by simp only [w]; split_ifs <;> norm_num)
    (by rw [ht, hsum, wA]; simp [w]; norm_num)
  convert key using 1
  ext i
  rw [ht, hco, wA]
  rcases hAh with e | e <;> simp only [e, w] <;> fin_cases i <;>
    fin_cases d <;>
    simp [spotPoint, spotHeight, probe, spacePoint, toPlane, hs, squareAt, axisVector, ← hv] <;>
    ring

/-- The vertical does not lie along the triangle of a side at a crossing. -/
theorem vertical_notMem_vectorSpan (c : Fin D.numCrossings) (d : Fin 4) :
    spacePoint (0, 0) 1 ∉ vectorSpan ℝ
      ((P.sideTriangle (squareAt (P.crossingPoint c) d, d)).image P.spotPoint :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  set h := spotHeight (P.spotAt (P.crossingPoint c) d) with hh
  set f := axisVector d + axisVector (d + 1) with hf
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun X => X 2 + h * (X 0 * (f.1 : ℝ) + X 1 * (f.2 : ℝ))
      map_add' := fun X Y => by simp; ring
      map_smul' := fun a X => by simp; ring }
  intro hm
  have hker : vectorSpan ℝ ((P.sideTriangle (squareAt (P.crossingPoint c) d, d)).image
      P.spotPoint : Set (EuclideanSpace ℝ (Fin 3))) ≤ LinearMap.ker L := by
    set v := P.crossingPoint c with hv
    have hconst : ∀ y ∈ P.sideTriangle (squareAt v d, d), L (P.spotPoint y) =
        h + h * ((v.1 : ℝ) * f.1 + (v.2 : ℝ) * f.2) := by
      intro y hy
      rw [sideTriangle_squareAt, sideEdge, hub_of_mem (hP.squareAt_crossingPoint_mem c d),
        spotAt_of_forall_ne (fun c' e => crossingPoint_ne_add c c' d e.symm) (d + 2)] at hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · fin_cases d <;> simp [L, hf, spotPoint, spacePoint, squareAt, axisVector] <;> ring
      · obtain ⟨a0, a1, a2⟩ := spotPoint_of_not_isHub (P := P) (not_isHub_spotAt (P := P) v d)
        simp [L, a0, a1, a2, spotFoot_spotAt, ← hh]
      · fin_cases d <;> simp [L, hf, spotPoint, spacePoint, toPlane, axisVector] <;> ring
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    simp [LinearMap.mem_ker, map_sub, hconst a ha, hconst b hb]
  have := LinearMap.mem_ker.1 (hker hm)
  simp [L, spacePoint] at this

/-- **The parity in a sector.** A parity of the triangles that vanishes along the rays which miss
them is one round the arms of the upper strand and zero round the others. -/
theorem parity_sector {σ : EuclideanSpace ℝ (Fin 3) → ZMod 2}
    (hconst : ∀ B : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected B →
      (∀ t ∈ P.triangles, Disjoint B (convexHull ℝ
          (t.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3))))) →
      ∀ x ∈ B, ∀ y ∈ B, σ x = σ y)
    (hflip : ∀ t ∈ P.triangles, ∀ m ∈ openFace (t.image P.spotPoint),
      (∀ t' ∈ P.triangles, t' ≠ t → m ∉ convexHull ℝ
          (t'.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∀ u ∉ vectorSpan ℝ (t.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3))),
        ∀ᶠ ε : ℝ in 𝓝[>] 0, σ (m + ε • u) + σ (m - ε • u) = 1)
    (hray : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ t ∈ P.triangles, ∀ ε : ℝ, 0 ≤ ε →
      x + ε • spacePoint (0, 0) 1 ∉ convexHull ℝ
          (t.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3)))) → σ x = 0)
    (c : Fin D.numCrossings) (d : Fin 4) {X : EuclideanSpace ℝ (Fin 3)} (hX : X ∈ P.sector c d) :
    σ X = if P.spotAt (P.crossingPoint c) d = .over c then 1 else 0 := by
  have hin : ∀ z, |z| < 1 / 2 → P.probe c d z ∈ P.sector c d := fun z hz => by
    obtain ⟨ea, eb, ez⟩ := crossCoord_probe (P := P) c d z
    simp only [sector, Set.mem_ofPred_eq, ea, eb, ez]
    constructor <;> [norm_num; linarith]
  have hsec := hconst _ (convex_sector c d).isPreconnected
    fun t ht => hP.disjoint_sector_triangle c d ht
  set h := spotHeight (P.spotAt (P.crossingPoint c) d) with hh
  -- above the height of its triangle a probe sees nothing
  have above : ∀ z, -1 ≤ z → 11 / 16 * h < z → σ (P.probe c d z) = 0 := fun z hz1 hz =>
    hray _ fun t ht ε hε => by
      rw [probe_add]
      rcases lt_or_ge 1 (z + ε) with g | g
      · exact probe_notMem_of_one_lt c d g t
      · intro hm
        have := (hP.eq_of_probe_mem (abs_le.2 ⟨by linarith, g⟩) ht hm).2
        linarith
  rcases (show P.spotAt (P.crossingPoint c) d = .over c ∨
      P.spotAt (P.crossingPoint c) d = .under c by
    rw [hP.spotAt_crossingPoint]; split_ifs <;> simp) with e | e
  · rw [if_pos e, hsec X hX _ (hin (-2 / 5) (by norm_num [abs_lt]))]
    have h1 : h = 1 := by rw [hh, e]; rfl
    have hc : (squareAt (P.crossingPoint c) d, d) ∈ cells D :=
      mem_cells.2 (.inl (hP.squareAt_crossingPoint_mem c d))
    have huniq : ∀ t' ∈ P.triangles, t' ≠ P.sideTriangle (squareAt (P.crossingPoint c) d, d) →
        P.probe c d (11 / 16 * h) ∉ convexHull ℝ
            (t'.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3))) :=
      fun t' ht' hne hm =>
        hne (hP.eq_of_probe_mem (by rw [h1]; norm_num [abs_le]) ht' hm).1
    obtain ⟨ε, hε, hε0, hε1⟩ := ((hflip _ (regionTriangles_subset _ (sideTriangle_mem hc)) _
      (hP.probe_mem_openFace c d) huniq _ (hP.vertical_notMem_vectorSpan c d)).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
    rw [probe_add, sub_eq_add_neg, ← neg_smul, probe_add, ← hh, h1,
      above _ (by linarith) (by rw [h1]; linarith), zero_add] at hε
    rw [← hε]
    refine hconst (P.probe c d '' Set.Icc (-2 / 5) (11 / 16 * 1 + -ε))
      (isPreconnected_Icc.image _ (by unfold probe spacePoint; fun_prop))
      (fun t ht => Set.disjoint_left.2 ?_) _ ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩ _
      ⟨_, ⟨by linarith, le_rfl⟩, rfl⟩
    rintro _ ⟨z, ⟨z1, z2⟩, rfl⟩ hm
    have := (hP.eq_of_probe_mem (abs_le.2 ⟨by linarith, by linarith⟩) ht hm).2
    rw [← hh, h1] at this
    linarith
  · rw [if_neg (by simp [e]), hsec X hX _ (hin (2 / 5) (by norm_num [abs_lt]))]
    exact above _ (by norm_num) (by rw [hh, e, spotHeight]; norm_num)

end IsValid

end Canon.UnorientedDiagram.Layout
