/-
Double and triple points of closed curves near polygons, from the crossings of their edges.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.NearPolygon
import Canon.Lemmas.Reidemeister.EdgeStability
import Canon.Lemmas.Reidemeister.Stability

/-!
# Double points of curves near polygons

Seen through a projection, two different points of closed polygons with the same image lie on two
crossing edges, as soon as every pair of edges is regular.  For curves near the polygons this
says: every double point is transversal, or lies near a double point of an irregular pair of
edges, or lies at a vertex at which the polygon folds back.

## Main results

* `LowDimensionalTopology.sameParam_of_edge`: the edge and the place on it give the point of the circle.
* `LowDimensionalTopology.crosses_of_double`: double points of polygons.
* `LowDimensionalTopology.zero_notMem_segment_of_noFold`: no fold at a vertex.
* `LowDimensionalTopology.exists_double_cases`, `LowDimensionalTopology.exists_triple_cases`,
  `LowDimensionalTopology.exists_deriv_cases`: general position of near curves outside the exceptions.
-/

open Set Diagram Reidemeister

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The projection of a polygon is the polygon of the projected vertices. -/
theorem polyCurve_map (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : κ × ZMod m → E) (i : κ)
    (x : ℝ) : polyCurve (fun a => π (v a)) i x =
      π (edgePoint (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m)) (Int.fract x)) := by
  rw [polyCurve_eq_edgePoint, edgePoint, edgePoint, map_add, map_smul, map_smul]

/-- A point of a circle is given by its edge and the place on that edge. -/
theorem sameParam_of_edge {i j : κ} {x y : ℝ}
    (h : ((i, ((⌊x⌋ : ℤ) : ZMod m)) : κ × ZMod m) = (j, ((⌊y⌋ : ℤ) : ZMod m)))
    (h' : Int.fract x = Int.fract y) : Reidemeister.SameParam (m : ℝ) i j x y := by
  obtain ⟨hi, hK⟩ := Prod.mk.inj h
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hK
  refine ⟨hi, -l, ?_⟩
  have e : ((⌊y⌋ : ℤ) : ℝ) - (⌊x⌋ : ℤ) = (m : ℝ) * l := by exact_mod_cast hl
  rw [← Int.floor_add_fract x, ← Int.floor_add_fract y, h']
  push_cast
  linarith

/-- **A double point of projected polygons** on a regular pair of edges is a crossing. -/
theorem crosses_of_double {v : κ × ZMod m → E} {i j : κ} {x y : ℝ}
    (h : polyCurve (fun a => π (v a)) i x = polyCurve (fun a => π (v a)) j y)
    (hne : ¬ Reidemeister.SameParam (m : ℝ) i j x y)
    (hreg : PairRegular π (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m))
      (j, ((⌊y⌋ : ℤ) : ZMod m))) :
    Crosses π (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m)) (j, ((⌊y⌋ : ℤ) : ZMod m)) ∧
      Int.fract x = xParam π (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m))
        (j, ((⌊y⌋ : ℤ) : ZMod m)) ∧
      Int.fract y = xParam π (cyclicNext κ m) v (j, ((⌊y⌋ : ℤ) : ZMod m))
        (i, ((⌊x⌋ : ℤ) : ZMod m)) := by
  rw [polyCurve_map, polyCurve_map] at h
  rcases hreg _ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ _
    ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ h with h' | h'
  · exact absurd (sameParam_of_edge h'.1 h'.2) hne
  · exact ⟨h', xParam_of_map_edgePoint_eq h'.1 h⟩

/-- Without a fold the segment between the two edge vectors at a vertex avoids zero. -/
theorem zero_notMem_segment_of_noFold {next : κ × ZMod m → κ × ZMod m} {v : κ × ZMod m → E}
    {a : κ × ZMod m} (h : NoFold π next v a) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ segment ℝ (pdir π next v a) (pdir π next v (next a)) := by
  rintro ⟨p, q, hp, hq, hpq, h0⟩
  rcases h with h | h
  · have h1 : planeDet (p • pdir π next v a + q • pdir π next v (next a))
        (pdir π next v (next a)) = 0 := by rw [h0]; simp [Diagram.planeDet]
    have h2 : planeDet (pdir π next v a)
        (p • pdir π next v a + q • pdir π next v (next a)) = 0 := by
      rw [h0]; simp [Diagram.planeDet]
    rw [planeDet_add_left, planeDet_smul_left, planeDet_smul_left, planeDet_self, mul_zero,
      add_zero] at h1
    rw [planeDet_add_right, planeDet_smul_right, planeDet_smul_right, planeDet_self, mul_zero,
      zero_add] at h2
    rcases mul_eq_zero.1 h1 with h1 | h1
    · rcases mul_eq_zero.1 h2 with h2 | h2
      · linarith
      · exact h h2
    · exact h h1
  · have key : ∀ z : EuclideanSpace ℝ (Fin 2),
        planeDot (pdir π next v a) z = pdir π next v a 0 * z 0 + pdir π next v a 1 * z 1 :=
      fun z => rfl
    have h0' : planeDot (pdir π next v a)
        (p • pdir π next v a + q • pdir π next v (next a)) = 0 := by rw [h0, key]; simp
    simp only [key, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0' h
    rcases hq.eq_or_lt with rfl | hq
    · have hp1 : p = 1 := by linarith
      subst hp1
      simp only [one_smul, zero_smul, add_zero] at h0
      simp [h0] at h
    · nlinarith [mul_nonneg hp (add_nonneg (mul_self_nonneg (pdir π next v a 0))
        (mul_self_nonneg (pdir π next v a 1))), mul_pos hq h]

variable (π) (v : κ × ZMod m → E) [Finite κ] [NeZero m]

/-- Near curves are embedded and immersed round every vertex outside `F`, where the polygon has no
fold. -/
theorem exists_injOn_outside (F : κ × ZMod m → Prop)
    (hF : ∀ a, ¬ F (cyclicNext κ m a) → NoFold π (cyclicNext κ m) v a) :
    ∃ η > 0, ∀ c, IsNearPolygon η (fun a => π (v a)) c → ∀ i (K : ℤ), ¬ F (i, (K : ZMod m)) →
      InjOn (c i) (Icc ((K : ℝ) - 3 / 4) (K + 3 / 4)) ∧
      ∀ x ∈ Icc ((K : ℝ) - 3 / 4) (K + 3 / 4), deriv (c i) x ≠ 0 := by
  refine exists_injOn_vertices (fun a => π (v a)) F fun i K hK => ?_
  have hz := zero_notMem_segment_of_noFold
    (hF (i, ((K - 1 : ℤ) : ZMod m)) (by simpa [cyclicNext] using hK))
  simpa [pdir, cyclicNext] using hz

/-- **The double points of near curves.**  If the pairs of edges outside `Exc` are regular and the
vertices outside `F` without fold, every double point is transversal, or near a double point of a
pair in `Exc`, or at a vertex in `F`. -/
theorem exists_double_cases (Exc : κ × ZMod m → κ × ZMod m → Prop) (F : κ × ZMod m → Prop)
    (hE : ∀ a b, ¬ Exc a b → PairRegular π (cyclicNext κ m) v a b)
    (hF : ∀ a, ¬ F (cyclicNext κ m a) → NoFold π (cyclicNext κ m) v a) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ c, IsNearPolygon η (fun a => π (v a)) c → ∀ i j x y, c i x = c j y →
      ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      planeDet (deriv (c i) x) (deriv (c j) y) ≠ 0 ∨
      (∃ x' y', |x - x'| < ρ ∧ |y - y'| < ρ ∧
        polyCurve (fun a => π (v a)) i x' = polyCurve (fun a => π (v a)) j y' ∧
        ¬ Reidemeister.SameParam (m : ℝ) i j x' y' ∧
        Exc (i, ((⌊x'⌋ : ℤ) : ZMod m)) (j, ((⌊y'⌋ : ℤ) : ZMod m))) ∨
      ∃ K n : ℤ, i = j ∧ F (i, (K : ZMod m)) ∧ |x - K| ≤ 3 / 4 ∧ |y + n * m - K| ≤ 3 / 4 := by
  classical
  -- the crossings keep away from the ends of their edges
  obtain ⟨r, hr, hcr⟩ : ∃ r > 0, ∀ a b, Crosses π (cyclicNext κ m) v a b →
      r ≤ xParam π (cyclicNext κ m) v a b ∧ r ≤ 1 - xParam π (cyclicNext κ m) v a b := by
    cases nonempty_fintype κ
    let g : (κ × ZMod m) × (κ × ZMod m) → ℝ := fun q =>
      if Crosses π (cyclicNext κ m) v q.1 q.2 then
        min (xParam π (cyclicNext κ m) v q.1 q.2) (1 - xParam π (cyclicNext κ m) v q.1 q.2)
      else 1
    by_cases hne : Nonempty ((κ × ZMod m) × (κ × ZMod m))
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty g, (Finset.lt_inf'_iff _).2 fun q _ => ?_,
        fun a b hab => ?_⟩
      · simp only [g]
        split_ifs with h
        · exact lt_min h.2.1.1 (by linarith [h.2.1.2])
        · exact one_pos
      · have h := Finset.inf'_le g (Finset.mem_univ (a, b))
        simp only [g, if_pos hab] at h
        exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
    · exact ⟨1, one_pos, fun a b _ => (hne ⟨(a, b)⟩).elim⟩
  set δ := min (min ρ (1 / 16)) (r / 2)
  have hδ : 0 < δ := lt_min (lt_min hρ (by norm_num)) (half_pos hr)
  have hδρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ16 : δ ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : δ ≤ r / 2 := min_le_right _ _
  -- the crossing windows
  have hwin : ∀ q : (κ × ZMod m) × (κ × ZMod m), ∃ η > 0, ∀ c,
      IsNearPolygon η (fun a => π (v a)) c → Crosses π (cyclicNext κ m) v q.1 q.2 →
      ∀ x ∈ Icc ((q.1.2.val : ℝ) + r / 2) (q.1.2.val + 1 - r / 2),
      ∀ y ∈ Icc ((q.2.2.val : ℝ) + r / 2) (q.2.2.val + 1 - r / 2),
        c q.1.1 x = c q.2.1 y → planeDet (deriv (c q.1.1) x) (deriv (c q.2.1) y) ≠ 0 := by
    rintro ⟨⟨i, K⟩, ⟨j, L⟩⟩
    by_cases hab : Crosses π (cyclicNext κ m) v (i, K) (j, L)
    · obtain ⟨η, hη, h⟩ := exists_transversal_window (fun a => π (v a)) i j (K.val : ℤ) (L.val : ℤ)
        (by simpa [pdir, cyclicNext] using hab.1)
      refine ⟨min η (r / 2), lt_min hη (half_pos hr), fun c hc _ x hx y hy e => ?_⟩
      have h2 := min_le_right η (r / 2)
      exact (h _ (min_le_left η (r / 2)) c hc x
        ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩ y
        ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩ e).1
    · exact ⟨1, one_pos, fun _ _ h => absurd h hab⟩
  obtain ⟨η₁, hη₁, hwin⟩ := exists_pos_forall_isNearPolygon (fun a => π (v a)) hwin
  obtain ⟨η₂, hη₂, hinj⟩ := exists_injOn_outside π v F hF
  obtain ⟨η₃, hη₃, hnear⟩ := exists_double_near (fun a => π (v a)) hδ
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), fun c hc i j x y e hne => ?_⟩
  have hc₁ := hc.mono (min_le_left _ _)
  have hc₂ := hc.mono ((min_le_right _ _).trans (min_le_left _ _))
  have hc₃ := hc.mono ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨x', y', hx, hy, e'⟩ := hnear c hc₃ i j x y e
  have hx' := abs_lt.1 hx
  have hy' := abs_lt.1 hy
  by_cases hS : Reidemeister.SameParam (m : ℝ) i j x' y'
  · obtain ⟨rfl, n, hn⟩ := hS
    have hr' := abs_le.1 (abs_sub_round x')
    set K := round x'
    have hxK : |x - K| ≤ 3 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hyK : |y + n * m - K| ≤ 3 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    by_cases hK : F (i, (K : ZMod m))
    · exact Or.inr (Or.inr ⟨K, n, rfl, hK, hxK, hyK⟩)
    · refine absurd ⟨rfl, n, ?_⟩ hne
      have hxK' := abs_le.1 hxK
      have hyK' := abs_le.1 hyK
      have := (hinj c hc₂ i K hK).1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (e.trans ((hc.periodic i).int_mul n y).symm)
      linarith
  by_cases hExc : Exc (i, ((⌊x'⌋ : ℤ) : ZMod m)) (j, ((⌊y'⌋ : ℤ) : ZMod m))
  · exact Or.inr (Or.inl ⟨x', y', hx.trans_le hδρ, hy.trans_le hδρ, e', hS, hExc⟩)
  refine Or.inl ?_
  obtain ⟨hcross, hfx, hfy⟩ := crosses_of_double e' hS (hE _ _ hExc)
  obtain ⟨hrx₁, hrx₂⟩ := hcr _ _ hcross
  obtain ⟨hry₁, hry₂⟩ := hcr _ _ hcross.symm
  rw [← hfx] at hrx₁ hrx₂
  rw [← hfy] at hry₁ hry₂
  obtain ⟨l₁, e₁⟩ := exists_intCast_eq_val_add m ⌊x'⌋
  obtain ⟨l₂, e₂⟩ := exists_intCast_eq_val_add m ⌊y'⌋
  have hfx' := Int.floor_add_fract x'
  have hfy' := Int.floor_add_fract y'
  have h := hwin c hc₁ ((i, ((⌊x'⌋ : ℤ) : ZMod m)), (j, ((⌊y'⌋ : ℤ) : ZMod m))) hcross
    (x - l₁ * m) ⟨by linarith, by linarith⟩ (y - l₂ * m) ⟨by linarith, by linarith⟩
    (by rw [(hc.periodic i).sub_int_mul_eq, (hc.periodic j).sub_int_mul_eq, e])
  rwa [(Reidemeister.periodic_deriv (hc.periodic i)).sub_int_mul_eq,
    (Reidemeister.periodic_deriv (hc.periodic j)).sub_int_mul_eq] at h

/-- **The triple points of near curves.**  They lie near triple points of the polygons or have two
of their points at a vertex in `F`. -/
theorem exists_triple_cases (F : κ × ZMod m → Prop)
    (hF : ∀ a, ¬ F (cyclicNext κ m a) → NoFold π (cyclicNext κ m) v a) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ c, IsNearPolygon η (fun a => π (v a)) c → ∀ i j l x y z,
      c i x = c j y → c j y = c l z → ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      ¬ Reidemeister.SameParam (m : ℝ) j l y z → ¬ Reidemeister.SameParam (m : ℝ) i l x z →
      (∃ x' y' z', |x - x'| < ρ ∧ |y - y'| < ρ ∧ |z - z'| < ρ ∧
        polyCurve (fun a => π (v a)) i x' = polyCurve (fun a => π (v a)) j y' ∧
        polyCurve (fun a => π (v a)) j y' = polyCurve (fun a => π (v a)) l z' ∧
        ¬ Reidemeister.SameParam (m : ℝ) i j x' y' ∧ ¬ Reidemeister.SameParam (m : ℝ) j l y' z' ∧
        ¬ Reidemeister.SameParam (m : ℝ) i l x' z') ∨
      ∃ K n : ℤ, (i = j ∧ F (i, (K : ZMod m)) ∧ |x - K| ≤ 3 / 4 ∧ |y + n * m - K| ≤ 3 / 4) ∨
        (j = l ∧ F (j, (K : ZMod m)) ∧ |y - K| ≤ 3 / 4 ∧ |z + n * m - K| ≤ 3 / 4) ∨
        (i = l ∧ F (i, (K : ZMod m)) ∧ |x - K| ≤ 3 / 4 ∧ |z + n * m - K| ≤ 3 / 4) := by
  set δ := min ρ (1 / 16)
  have hδ : 0 < δ := lt_min hρ (by norm_num)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδ16 : δ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨η₂, hη₂, hinj⟩ := exists_injOn_outside π v F hF
  obtain ⟨η₃, hη₃, hnear⟩ := exists_triple_near (fun a => π (v a)) hδ
  refine ⟨min η₂ η₃, lt_min hη₂ hη₃, fun c hc i j l x y z e₁ e₂ n₁ n₂ n₃ => ?_⟩
  -- two near points are one point, or are at a vertex in `F`
  have pair : ∀ {i j : κ} {x y x' y' : ℝ}, |x - x'| < δ → |y - y'| < δ → c i x = c j y →
      ¬ Reidemeister.SameParam (m : ℝ) i j x y → Reidemeister.SameParam (m : ℝ) i j x' y' →
      ∃ K n : ℤ, i = j ∧ F (i, (K : ZMod m)) ∧ |x - K| ≤ 3 / 4 ∧ |y + n * m - K| ≤ 3 / 4 := by
    intro i j x y x' y' hx hy e hne hS
    obtain ⟨rfl, n, hn⟩ := hS
    have hx' := abs_lt.1 hx
    have hy' := abs_lt.1 hy
    have hr' := abs_le.1 (abs_sub_round x')
    by_cases hK : F (i, ((round x' : ℤ) : ZMod m))
    · exact ⟨round x', n, rfl, hK, abs_le.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith, by linarith⟩⟩
    · refine absurd ⟨rfl, n, ?_⟩ hne
      have := (hinj c (hc.mono (min_le_left _ _)) i _ hK).1 ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (e.trans ((hc.periodic i).int_mul n y).symm)
      linarith
  obtain ⟨x', y', z', hx, hy, hz, e₁', e₂'⟩ :=
    hnear c (hc.mono (min_le_right _ _)) i j l x y z e₁ e₂
  by_cases h₁ : Reidemeister.SameParam (m : ℝ) i j x' y'
  · obtain ⟨K, n, h⟩ := pair hx hy e₁ n₁ h₁
    exact Or.inr ⟨K, n, Or.inl h⟩
  by_cases h₂ : Reidemeister.SameParam (m : ℝ) j l y' z'
  · obtain ⟨K, n, h⟩ := pair hy hz e₂ n₂ h₂
    exact Or.inr ⟨K, n, Or.inr (Or.inl h)⟩
  by_cases h₃ : Reidemeister.SameParam (m : ℝ) i l x' z'
  · obtain ⟨K, n, h⟩ := pair hx hz (e₁.trans e₂) n₃ h₃
    exact Or.inr ⟨K, n, Or.inr (Or.inr h)⟩
  exact Or.inl ⟨x', y', z', hx.trans_le hδρ, hy.trans_le hδρ, hz.trans_le hδρ, e₁', e₂', h₁, h₂, h₃⟩

/-- **The velocities of near curves** vanish only at vertices in `F`. -/
theorem exists_deriv_cases (F : κ × ZMod m → Prop)
    (hF : ∀ a, ¬ F (cyclicNext κ m a) → NoFold π (cyclicNext κ m) v a) :
    ∃ η > 0, ∀ c, IsNearPolygon η (fun a => π (v a)) c → ∀ i x,
      deriv (c i) x ≠ 0 ∨ F (i, ((round x : ℤ) : ZMod m)) := by
  obtain ⟨η, hη, hinj⟩ := exists_injOn_outside π v F hF
  refine ⟨η, hη, fun c hc i x => (em _).symm.imp_left fun hK => ?_⟩
  have hr := abs_le.1 (abs_sub_round x)
  exact (hinj c hc i _ hK).2 x ⟨by linarith, by linarith⟩

end LowDimensionalTopology
