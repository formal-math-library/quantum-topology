/-
Closed curves near polygons at which an edge is folded back onto the edge before it.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.PolygonDoubles
import Canon.Lemmas.Reidemeister.EventSlide
import Canon.Lemmas.Reidemeister.RobustEmbedding

/-!
# The folded position

In a folded position the edge after `g` is folded back onto `g` in the projection and ends at the
place `s₀` of it; this is the only irregularity, apart from the edges across the overlap, each of
which gives a triple point.  Curves near such polygons are in general position outside a window of
parameters round the fold, and a triple point has two branches in this window, one on either side
of the fold, and the third at a crossing with the two overlapping edges.

## Main results

* `LowDimensionalTopology.IsFoldPosition`, `LowDimensionalTopology.InFold`: the position and the window.
* `LowDimensionalTopology.exists_isFoldPosition`: vertex events of this kind give such positions.
* `LowDimensionalTopology.IsFoldPosition.exists_cases`: velocities and double points of near curves.
* `LowDimensionalTopology.IsFoldPosition.exists_triple`: triple points of near curves.
-/

open Set Diagram Reidemeister

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {v : κ × ZMod m → E} {g : κ × ZMod m} {s₀ ρ : ℝ}

/-- The projection of the edge after `g` is folded back onto that of `g` and ends at the place
`s₀` of it, no other pair of edges but that of the overlap is irregular, no other vertex has a
fold, and a point of three edges is on the overlap. -/
structure IsFoldPosition (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : κ × ZMod m → E)
    (g : κ × ZMod m) (s₀ : ℝ) : Prop where
  /-- There are at least four vertices on a polygon. -/
  four_le : 4 ≤ m
  /-- The folded edge is the shorter one. -/
  mem : s₀ ∈ Ioo (0 : ℝ) 1
  /-- The end of the folded edge. -/
  fold : π (v (cyclicNext κ m (cyclicNext κ m g))) = π (edgePoint (cyclicNext κ m) v g s₀)
  /-- The edge after the folded one leaves the line. -/
  side : lineSide π (cyclicNext κ m) v g
    (cyclicNext κ m (cyclicNext κ m (cyclicNext κ m g))) ≠ 0
  /-- The pairs outside the event are regular. -/
  regular : ∀ a b, ¬ FoldExc (cyclicNext κ m) g a b → PairRegular π (cyclicNext κ m) v a b
  /-- There is no other fold. -/
  noFold : ∀ a, a ≠ g → NoFold π (cyclicNext κ m) v a
  /-- Every point of three edges is on the overlap. -/
  only : ∀ a b c, Crosses π (cyclicNext κ m) v a b → Crosses π (cyclicNext κ m) v a c → b ≠ c →
    xParam π (cyclicNext κ m) v a b = xParam π (cyclicNext κ m) v a c →
      (a = g ∨ b = g ∨ c = g) ∧ (a = cyclicNext κ m g ∨ a = cyclicNext κ m (cyclicNext κ m g) ∨
        b = cyclicNext κ m g ∨ b = cyclicNext κ m (cyclicNext κ m g) ∨
        c = cyclicNext κ m g ∨ c = cyclicNext κ m (cyclicNext κ m g))

/-- A vertex event of the end of the edge after `g` on the edge `g` is a folded position. -/
theorem exists_isFoldPosition [Finite κ] [NeZero m] (hm : 4 ≤ m)
    (hev : IsVertexEvent π (cyclicNext κ m) v (cyclicNext κ m g) g) : ∃ s₀, IsFoldPosition π v g
        s₀ := by
  have hinj : Function.Injective (cyclicNext κ m) := cyclicNext_injective _ _
  obtain ⟨s₀, hs₀, hms⟩ := hev.exists_param hinj
  have h3 : g ≠ (cyclicNext κ m) (cyclicNext κ m (cyclicNext κ m g)) := fun h => by
    have h3 : ((3 : ℕ) : ZMod m) = 0 := by
      have h2 : g.2 = g.2 + 1 + 1 + 1 := congrArg Prod.snd h
      push_cast
      linear_combination -h2
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 m).1 h3)
    omega
  refine ⟨s₀, hm, hs₀, hms, hev.lineSide_ne_zero_out hinj h3, fun a b hE => ?_, fun a ha => ?_,
    fun a b c hb hc hbc e => hev.of_xParam_eq hinj hb hc hbc e⟩
  · have hx : ¬ VertexExc (cyclicNext κ m) (cyclicNext κ m g) g a b := fun hx => hE (by
      rcases hx with hx | hx | hx | hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr hx)))
    rcases hev.pairStable hinj hx with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact h.pairRegular
    · exact h.pairRegular
    · exact pairRegular_self h
    · exact h.pairRegular
    · exact h.pairRegular.symm
  · refine noFold_of_not_mem_segment (hev.pdir_ne_zero a) (hev.pdir_ne_zero (cyclicNext κ m a))
      (fun hmem => ?_) fun hmem => ?_
    · exact ha (hev.uniq _ _ ⟨hev.emb.next_next_ne a, hev.next_ne (cyclicNext κ m a), hmem⟩).2
    · obtain ⟨h1, h2⟩ := hev.uniq a (cyclicNext κ m a)
        ⟨(hev.next_ne a).symm, (hev.emb.next_next_ne a).symm, hmem⟩
      exact h3 ((congrArg (cyclicNext κ m) h1).symm.trans h2).symm

/-- The parameter of the vertex at which the polygon folds back. -/
def foldParam (g : κ × ZMod m) : ℤ := g.2.val + 1

/-- The parameter `x` of the polygon `i` is in the window `[a, b]` round the fold. -/
def InFold (g : κ × ZMod m) (a b : ℝ) (i : κ) (x : ℝ) : Prop :=
  i = g.1 ∧ ∃ t ∈ Icc a b, ∃ l : ℤ, x = foldParam g + t + l * m

/-- Places less than a period apart are one place if they differ by periods. -/
theorem eq_of_add_int_mul {t u : ℝ} {a b : ℤ} (h : t + a * m = u + b * m)
    (hlt : |t - u| < m) : t = u ∧ a = b := by
  have hm : (0 : ℝ) < m := (abs_nonneg _).trans_lt hlt
  have e : t - u = ((b - a : ℤ) : ℝ) * m := by push_cast; linarith
  rw [e, abs_mul, abs_of_pos hm, mul_lt_iff_lt_one_left hm] at hlt
  have h0 : b - a = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  exact ⟨by rw [h0] at e; simp at e; linarith, by omega⟩

variable [NeZero m]

/-- The vertices round the fold. -/
theorem foldParam_edges (g : κ × ZMod m) :
    g = (g.1, ((foldParam g + (-1) : ℤ) : ZMod m)) ∧
      cyclicNext κ m g = (g.1, ((foldParam g + 0 : ℤ) : ZMod m)) ∧
      cyclicNext κ m (cyclicNext κ m g) = (g.1, ((foldParam g + 1 : ℤ) : ZMod m)) := by
  refine ⟨Prod.ext rfl ?_, Prod.ext rfl ?_, Prod.ext rfl ?_⟩ <;>
    simp [foldParam, cyclicNext]

omit [NeZero m] in
/-- A parameter on a given edge near the fold. -/
theorem exists_eq_of_edge {i : κ} {x : ℝ} {d : ℤ}
    (h : ((i, ((⌊x⌋ : ℤ) : ZMod m)) : κ × ZMod m) =
      (g.1, ((foldParam g + d : ℤ) : ZMod m))) :
    i = g.1 ∧ ∃ l : ℤ, x = foldParam g + (d + Int.fract x) + l * m := by
  obtain ⟨hi, hK⟩ := Prod.mk.inj h
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hK
  refine ⟨hi, -l, ?_⟩
  have e : ((foldParam g + d : ℤ) : ℝ) - (⌊x⌋ : ℤ) = (m : ℝ) * l := by exact_mod_cast hl
  push_cast at e ⊢
  linarith [Int.floor_add_fract x]

/-- A parameter given by an edge and the place on it. -/
theorem exists_eq_of_val {i : κ} {x : ℝ} {a : κ × ZMod m}
    (h : ((i, ((⌊x⌋ : ℤ) : ZMod m)) : κ × ZMod m) = a) :
    i = a.1 ∧ ∃ l : ℤ, x = (a.2.val : ℝ) + Int.fract x + l * m := by
  subst h
  obtain ⟨l, hl⟩ := exists_intCast_eq_val_add m ⌊x⌋
  exact ⟨rfl, l, by linarith [Int.floor_add_fract x]⟩

namespace IsFoldPosition

/-- The overlap of the edge `g` and the edge after it. -/
theorem mem_of_edge_next (h : IsFoldPosition π v g s₀) {i j : κ} {x y : ℝ}
    (ha : ((i, ((⌊x⌋ : ℤ) : ZMod m)) : κ × ZMod m) = g)
    (hb : ((j, ((⌊y⌋ : ℤ) : ZMod m)) : κ × ZMod m) = cyclicNext κ m g)
    (e : polyCurve (fun a => π (v a)) i x = polyCurve (fun a => π (v a)) j y) :
    InFold g (-(1 - s₀)) 1 i x ∧ InFold g (-(1 - s₀)) 1 j y := by
  obtain ⟨hg, hn, -⟩ := foldParam_edges g
  obtain ⟨hi, l, hx⟩ := exists_eq_of_edge (ha.trans hg)
  obtain ⟨hj, l', hy⟩ := exists_eq_of_edge (hb.trans hn)
  push_cast at hx hy
  have hq : 0 < 1 - s₀ := by linarith [h.mem.2]
  have hd : pdir π (cyclicNext κ m) v g ≠ 0 := fun h0 => h.side
      (by simp [lineSide, h0, Diagram.planeDet])
  rw [polyCurve_map, polyCurve_map, ha, hb, map_edgePoint_next_of_fold h.fold, map_edgePoint,
    map_edgePoint, add_right_inj, ← sub_eq_zero, ← sub_smul] at e
  have hs : Int.fract x = 1 - (1 - s₀) * Int.fract y :=
    sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hd)
  have h1 := mul_le_mul_of_nonneg_left (Int.fract_lt_one y).le hq.le
  have h2 := Int.fract_nonneg y
  have h3 := Int.fract_lt_one x
  exact ⟨⟨hi, -1 + Int.fract x, ⟨by linarith, by linarith⟩, l, hx⟩,
    ⟨hj, 0 + Int.fract y, ⟨by linarith, by linarith [Int.fract_lt_one y]⟩, l', hy⟩⟩

/-- The edge after the folded one starts at the end of the overlap. -/
theorem mem_of_edge_next_next (h : IsFoldPosition π v g s₀) {i j : κ} {x y : ℝ}
    (ha : ((i, ((⌊x⌋ : ℤ) : ZMod m)) : κ × ZMod m) = g)
    (hb : ((j, ((⌊y⌋ : ℤ) : ZMod m)) : κ × ZMod m) = (cyclicNext κ m) (cyclicNext κ m g))
    (e : polyCurve (fun a => π (v a)) i x = polyCurve (fun a => π (v a)) j y) :
    InFold g (-(1 - s₀)) 1 i x ∧ InFold g (-(1 - s₀)) 1 j y := by
  obtain ⟨hg, -, hn⟩ := foldParam_edges g
  obtain ⟨hi, l, hx⟩ := exists_eq_of_edge (ha.trans hg)
  obtain ⟨hj, l', hy⟩ := exists_eq_of_edge (hb.trans hn)
  push_cast at hx hy
  obtain ⟨hd, hd1, hd2⟩ := xParam_of_start v h.fold h.side
  rw [polyCurve_map, polyCurve_map, ha, hb] at e
  have hne : planeDet (pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g)))
      (pdir π (cyclicNext κ m) v g) ≠ 0 := by
    rw [hd]; exact neg_ne_zero.2 h.side
  obtain ⟨e1, e2⟩ := xParam_of_map_edgePoint_eq hne e.symm
  rw [hd1] at e1
  rw [hd2] at e2
  exact ⟨⟨hi, -1 + Int.fract x, ⟨by linarith, by linarith [h.mem.2]⟩, l, hx⟩,
    ⟨hj, 1 + Int.fract y, ⟨by linarith [h.mem.2], by linarith⟩, l', hy⟩⟩

/-- **Double points in the folded position** are on the overlap or are crossings. -/
theorem double (h : IsFoldPosition π v g s₀) {i j : κ} {x y : ℝ}
    (e : polyCurve (fun a => π (v a)) i x = polyCurve (fun a => π (v a)) j y)
    (hne : ¬ Reidemeister.SameParam (m : ℝ) i j x y) :
    (InFold g (-(1 - s₀)) 1 i x ∧ InFold g (-(1 - s₀)) 1 j y) ∨
      (Crosses π (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m)) (j, ((⌊y⌋ : ℤ) : ZMod m)) ∧
        Int.fract x =
          xParam π (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m)) (j, ((⌊y⌋ : ℤ) : ZMod m)) ∧
        Int.fract y =
          xParam π (cyclicNext κ m) v (j, ((⌊y⌋ : ℤ) : ZMod m)) (i, ((⌊x⌋ : ℤ) : ZMod m))) := by
  by_cases hE : FoldExc (cyclicNext κ m) g (i, ((⌊x⌋ : ℤ) : ZMod m)) (j, ((⌊y⌋ : ℤ) : ZMod m))
  · refine Or.inl ?_
    rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h.mem_of_edge_next ha hb e
    · exact (h.mem_of_edge_next hb ha e.symm).symm
    · exact (h.mem_of_edge_next_next hb ha e.symm).symm
    · exact h.mem_of_edge_next_next ha hb e
  · exact Or.inr (crosses_of_double e hne (h.regular _ _ hE))

omit [NeZero m] in
/-- A parameter near one in the window is in a slightly larger window. -/
theorem inFold_of_near {a b a' b' : ℝ} {i : κ} {x x' : ℝ} (hx : InFold g a b i x')
    (h : |x - x'| ≤ ρ) (ha : a' ≤ a - ρ) (hb : b + ρ ≤ b') : InFold g a' b' i x := by
  obtain ⟨hi, t, ht, l, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨hi, x - foldParam g - l * m, ⟨by linarith [ht.1], by linarith [ht.2]⟩, l, by ring⟩

/-- A parameter near a vertex with the fold is in the window. -/
theorem inFold_of_vertex {a b : ℝ} {i : κ} {x : ℝ} {K : ℤ}
    (hK : ((i, (K : ZMod m)) : κ × ZMod m) = cyclicNext κ m g) (hx : |x - K| ≤ 3 / 4)
        (ha : a ≤ -(3 / 4))
    (hb : 3 / 4 ≤ b) : InFold g a b i x := by
  obtain ⟨-, hn, -⟩ := foldParam_edges g
  obtain ⟨hi, hK'⟩ := Prod.mk.inj (hK.trans hn)
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hK'
  have e : ((foldParam g + 0 : ℤ) : ℝ) - (K : ℝ) = (m : ℝ) * l := by exact_mod_cast hl
  push_cast at e
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  exact ⟨hi, x - K, ⟨by linarith, by linarith⟩, -l, by push_cast; linarith⟩

variable [Finite κ]

/-- **General position of near curves outside the window.** -/
theorem exists_cases (h : IsFoldPosition π v g s₀) (hρ : 0 < ρ) (hρs : 2 * ρ ≤ s₀)
    (hρ8 : ρ ≤ 1 / 8) :
    ∃ η > 0, ∀ c, IsNearPolygon η (fun a => π (v a)) c →
      (∀ i x, deriv (c i) x ≠ 0 ∨ InFold g (-1 + ρ) (1 + ρ) i x) ∧
      ∀ i j x y, c i x = c j y → ¬ Reidemeister.SameParam (m : ℝ) i j x y →
        planeDet (deriv (c i) x) (deriv (c j) y) ≠ 0 ∨
          InFold g (-1 + ρ) (1 + ρ) i x ∧ InFold g (-1 + ρ) (1 + ρ) j y := by
  have hF : ∀ a, ¬ (cyclicNext κ m a = cyclicNext κ m g) → NoFold π (cyclicNext κ m) v a :=
    fun a ha => h.noFold a fun e => ha (by rw [e])
  obtain ⟨η₁, hη₁, hd⟩ := exists_deriv_cases π v (fun a => a = cyclicNext κ m g) hF
  obtain ⟨η₂, hη₂, hp⟩ := exists_double_cases π v (FoldExc (cyclicNext κ m) g)
      (fun a => a = cyclicNext κ m g)
    h.regular hF hρ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun c hc => ⟨fun i x => ?_, fun i j x y e hne => ?_⟩⟩
  · refine (hd c (hc.mono (min_le_left _ _)) i x).imp_right fun hK => ?_
    exact inFold_of_vertex hK ((abs_sub_round x).trans (by norm_num)) (by linarith) (by linarith)
  · rcases hp c (hc.mono (min_le_right _ _)) i j x y e hne with
      h' | ⟨x', y', hx, hy, e', hne', hE⟩ | ⟨K, n, rfl, hK, hx, hy⟩
    · exact Or.inl h'
    · refine Or.inr ?_
      rcases h.double e' hne' with h' | ⟨hc', -⟩
      · exact ⟨inFold_of_near h'.1 hx.le (by linarith) (by linarith),
          inFold_of_near h'.2 hy.le (by linarith) (by linarith)⟩
      · exfalso
        rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at hc'
        · exact not_crosses_next v g hc'
        · exact not_crosses_next v g hc'.symm
        · exact not_crosses_of_fold h.fold h.side hc'
        · exact not_crosses_of_fold h.fold h.side hc'.symm
    · refine Or.inr ⟨inFold_of_vertex hK hx (by linarith) (by linarith), ?_⟩
      obtain ⟨hi, t, ht, l, hl⟩ := inFold_of_vertex (a := -1 + ρ) (b := 1 + ρ) hK hy
        (by linarith) (by linarith)
      exact ⟨hi, t, ht, l - n, by push_cast; linarith⟩

/-- The crossings keep away from the ends of their edges. -/
theorem exists_margin (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : κ × ZMod m → E) :
    ∃ r > 0, ∀ a b, Crosses π (cyclicNext κ m) v a b →
      r ≤ xParam π (cyclicNext κ m) v a b ∧ r ≤ 1 - xParam π (cyclicNext κ m) v a b := by
  classical
  obtain ⟨r, hr, hle⟩ := exists_pos_forall_le_of_finite
    (fun ab : (κ × ZMod m) × (κ × ZMod m) => if Crosses π (cyclicNext κ m) v ab.1 ab.2 then
      min (xParam π (cyclicNext κ m) v ab.1 ab.2) (1 - xParam π (cyclicNext κ m) v ab.1 ab.2) else
          1) fun ab => by
    split_ifs with hab
    · exact lt_min hab.2.1.1 (by linarith [hab.2.1.2])
    · exact one_pos
  refine ⟨r, hr, fun a b hab => ?_⟩
  have := hle (a, b)
  rw [if_pos hab] at this
  exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩

/-- **Triple points of near curves.**  If the double points in the window of a near curve have
one branch on either side of `xs`, a triple point consists of two branches in the window at a
crossing edge `h` of the overlap and the branch on `h`. -/
theorem exists_triple (h : IsFoldPosition π v g s₀) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ η > 0, ∀ c, IsNearPolygon η (fun a => π (v a)) c →
      ∀ xs, |xs| < ρ →
      (∀ t ∈ Icc (-1 + ρ) (1 + ρ), ∀ u ∈ Icc (-1 + ρ) (1 + ρ), t < u →
        c g.1 (foldParam g + t) = c g.1 (foldParam g + u) → t < xs ∧ xs < u) →
      ∀ i j l x y z, c i x = c j y → c j y = c l z →
        ¬ Reidemeister.SameParam (m : ℝ) i j x y → ¬ Reidemeister.SameParam (m : ℝ) j l y z →
        ¬ Reidemeister.SameParam (m : ℝ) i l x z →
        ∃ (a : κ × ZMod m) (t u w : ℝ), Crosses π (cyclicNext κ m) v (cyclicNext κ m g) a ∧
          |t + (1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) a| < ρ ∧
          |u - xParam π (cyclicNext κ m) v (cyclicNext κ m g) a| < ρ ∧ |w - xParam π
              (cyclicNext κ m) v a g| < ρ ∧
          c g.1 (foldParam g + t) = c g.1 (foldParam g + u) ∧
          c g.1 (foldParam g + u) = c a.1 (a.2.val + w) ∧
          ∀ p, p = (i, x) ∨ p = (j, y) ∨ p = (l, z) →
            Reidemeister.SameParam (m : ℝ) g.1 p.1 (foldParam g + t) p.2 ∨
            Reidemeister.SameParam (m : ℝ) g.1 p.1 (foldParam g + u) p.2 ∨
            Reidemeister.SameParam (m : ℝ) a.1 p.1 (a.2.val + w) p.2 := by
  have hm : (4 : ℝ) ≤ m := by exact_mod_cast h.four_le
  obtain ⟨r, hr, hcr⟩ := exists_margin π v
  obtain ⟨hs₀, hs₁⟩ := h.mem
  refine ⟨min (min (1 / 16) (r / 8)) (s₀ / 2), by positivity, fun ρ hρ hρ₀ => ?_⟩
  obtain ⟨⟨hρ16, hρr⟩, hρs⟩ := (le_min_iff.1 hρ₀).imp_left le_min_iff.1
  have hF : ∀ a, ¬ (cyclicNext κ m a = cyclicNext κ m g) → NoFold π (cyclicNext κ m) v a :=
    fun a ha => h.noFold a fun e => ha (by rw [e])
  obtain ⟨η₁, hη₁, hinj⟩ := exists_injOn_outside π v (fun a => a = cyclicNext κ m g) hF
  obtain ⟨η₂, hη₂, hnear⟩ := exists_triple_near (fun a => π (v a)) hρ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂,
    fun c hc xs hxs hsep i j l x y z e₁ e₂ n₁ n₂ n₃ => ?_⟩
  obtain ⟨hxs₁, hxs₂⟩ := abs_lt.1 hxs
  obtain ⟨x', y', z', hx, hy, hz, e₁', e₂'⟩ :=
    hnear c (hc.mono (min_le_right _ _)) i j l x y z e₁ e₂
  -- a pair of branches is in the window or at a crossing
  have pair : ∀ {i j : κ} {x y x' y' : ℝ}, |x - x'| < ρ → |y - y'| < ρ → c i x = c j y →
      ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      polyCurve (fun a => π (v a)) i x' = polyCurve (fun a => π (v a)) j y' →
      (InFold g (-1 + ρ) (1 + ρ) i x ∧ InFold g (-1 + ρ) (1 + ρ) j y) ∨
      (Crosses π (cyclicNext κ m) v (i, ((⌊x'⌋ : ℤ) : ZMod m)) (j, ((⌊y'⌋ : ℤ) : ZMod m)) ∧
        Int.fract x' =
          xParam π (cyclicNext κ m) v (i, ((⌊x'⌋ : ℤ) : ZMod m)) (j, ((⌊y'⌋ : ℤ) : ZMod m)) ∧
        Int.fract y' =
          xParam π (cyclicNext κ m) v (j, ((⌊y'⌋ : ℤ) : ZMod m)) (i, ((⌊x'⌋ : ℤ) : ZMod m))) := by
    intro i j x y x' y' hx hy e hne e'
    by_cases hS : Reidemeister.SameParam (m : ℝ) i j x' y'
    · obtain ⟨rfl, n, hn⟩ := hS
      obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
      obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hy
      obtain ⟨hr₁, hr₂⟩ := abs_le.1 (abs_sub_round x')
      by_cases hK : ((i, ((round x' : ℤ) : ZMod m)) : κ × ZMod m) = cyclicNext κ m g
      · refine Or.inl ⟨inFold_of_vertex hK (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
          (by linarith), ?_⟩
        obtain ⟨hi, t, ht, l, hl⟩ := inFold_of_vertex (a := -1 + ρ) (b := 1 + ρ) (x := y + n * m)
          hK (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith)
        exact ⟨hi, t, ht, l - n, by push_cast; linarith⟩
      · refine absurd ⟨rfl, n, ?_⟩ hne
        have := (hinj c (hc.mono (min_le_left _ _)) i _ hK).1 ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (e.trans ((hc.periodic i).int_mul n y).symm)
        linarith
    · rcases h.double e' hS with h' | h'
      · exact Or.inl ⟨inFold_of_near h'.1 hx.le (by linarith) (by linarith),
          inFold_of_near h'.2 hy.le (by linarith) (by linarith)⟩
      · exact Or.inr h'
  have shift : ∀ t (b : ℤ), c g.1 (foldParam g + t + b * m) = c g.1 (foldParam g + t) :=
    fun t b => (hc.periodic g.1).int_mul b _
  -- the case in which the first two branches are in the window
  have main : ∀ {i j l : κ} {x y z x' y' z' : ℝ} {t u : ℝ} {a b : ℤ},
      |x - x'| < ρ → |y - y'| < ρ → |z - z'| < ρ → c i x = c j y → c j y = c l z →
      ¬ Reidemeister.SameParam (m : ℝ) j l y z → ¬ Reidemeister.SameParam (m : ℝ) i l x z →
      polyCurve (fun a => π (v a)) i x' = polyCurve (fun a => π (v a)) j y' →
      polyCurve (fun a => π (v a)) j y' = polyCurve (fun a => π (v a)) l z' →
      i = g.1 → j = g.1 → x = foldParam g + t + a * m → y = foldParam g + u + b * m →
      t ∈ Icc (-1 + ρ) (1 + ρ) → u ∈ Icc (-1 + ρ) (1 + ρ) → t < u →
        ∃ (d : κ × ZMod m) (w : ℝ) (n : ℤ), Crosses π (cyclicNext κ m) v (cyclicNext κ m g) d ∧
          |t + (1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) d| < ρ ∧
          |u - xParam π (cyclicNext κ m) v (cyclicNext κ m g) d| < ρ ∧ |w - xParam π
              (cyclicNext κ m) v d g| < ρ ∧
          l = d.1 ∧ z = d.2.val + w + n * m := by
    intro i j l x y z x' y' z' t u a b hx hy hz e₁ e₂ n₂ n₃ e₁' e₂' hi hj hxt hyu ht hu htu
    subst i j
    have ec : c g.1 (foldParam g + t) = c g.1 (foldParam g + u) := by
      rw [← shift t a, ← shift u b, ← hxt, ← hyu, e₁]
    obtain ⟨htxs, hxsu⟩ := hsep t ht u hu htu ec
    -- the third branch is not in the window
    have third : ¬ InFold g (-1 + ρ) (1 + ρ) l z := by
      rintro ⟨rfl, w, hw, n, hzw⟩
      have ew : c g.1 (foldParam g + u) = c g.1 (foldParam g + w) := by
        rw [← shift u b, ← shift w n, ← hyu, ← hzw, e₂]
      rcases lt_trichotomy w u with hwu | rfl | hwu
      · rcases lt_trichotomy w t with hwt | rfl | hwt
        · have := hsep w hw t ht hwt (ew.symm.trans ec.symm); linarith
        · exact n₃ ⟨rfl, a - n, by push_cast; linarith⟩
        · have := hsep t ht w hw hwt (ec.trans ew); have := hsep w hw u hu hwu ew.symm; linarith
      · exact n₂ ⟨rfl, b - n, by push_cast; linarith⟩
      · have := hsep u hu w hw hwu ew; linarith
    obtain ⟨hxz, fx, fz⟩ := ((pair hx hz (e₁.trans e₂) n₃ (e₁'.trans e₂')).resolve_left
      fun h' => third h'.2)
    obtain ⟨hyz, fy, fz'⟩ := ((pair hy hz e₂ n₂ e₂').resolve_left fun h' => third h'.2)
    obtain ⟨hrx₁, hrx₂⟩ := hcr _ _ hxz
    rw [← fx] at hrx₁ hrx₂
    obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
    obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hy
    set A : κ × ZMod m := (g.1, ((⌊x'⌋ : ℤ) : ZMod m)) with hA
    set B : κ × ZMod m := (g.1, ((⌊y'⌋ : ℤ) : ZMod m)) with hB
    set D : κ × ZMod m := (l, ((⌊z'⌋ : ℤ) : ZMod m)) with hD
    have hAB : A ≠ B := fun e => by
      have hS := sameParam_of_edge (m := m) e (by rw [fx, fy, e])
      obtain ⟨-, n, hn⟩ := hS
      -- then both are near `xs`, that is, near a vertex
      have k : t + (a : ℝ) * m - (u + b * m) = (x - x') - (y - y') + n * m := by
        rw [hxt, hyu] at *; linarith
      have ht' : |t - u| < 3 := abs_lt.2 ⟨by linarith [ht.1, hu.2], by linarith⟩
      obtain ⟨k1, k2⟩ := eq_of_add_int_mul (m := m) (t := t - u - ((x - x') - (y - y')))
        (u := 0) (a := a - b) (b := n) (by push_cast; linarith)
        (abs_lt.2 ⟨by linarith [(abs_lt.1 ht').1], by linarith⟩)
      have hK := Int.floor_add_fract x'
      have e' : (((⌊x'⌋ - foldParam g - a * m : ℤ)) : ℝ) = t - (x - x') - Int.fract x' := by
        push_cast; linarith
      rcases lt_or_ge ((⌊x'⌋ - foldParam g - a * m : ℤ)) 0 with g' | g'
      · have h1 : ⌊x'⌋ - foldParam g - a * m ≤ -1 := by omega
        have : (((⌊x'⌋ - foldParam g - a * m : ℤ)) : ℝ) ≤ -1 := by exact_mod_cast h1
        linarith
      · have : (0 : ℝ) ≤ (((⌊x'⌋ - foldParam g - a * m : ℤ)) : ℝ) := by exact_mod_cast g'
        linarith
    obtain ⟨hnd, hcase⟩ := fold_only h.mem h.fold h.side h.only hxz.symm hyz.symm hAB
      (fz.symm.trans fz')
    obtain ⟨hg, hn, -⟩ := foldParam_edges g
    rcases hcase with ⟨hAg, hBn⟩ | ⟨hAn, -⟩
    · obtain ⟨hgd, q1, q2⟩ := hnd.of_fold h.mem h.fold
      rw [hAg] at fx fz
      rw [hBn] at fy
      obtain ⟨-, la, hla⟩ := exists_eq_of_edge (hAg.trans hg)
      obtain ⟨-, lb, hlb⟩ := exists_eq_of_edge (hBn.trans hn)
      obtain ⟨hl, n, hn'⟩ := exists_eq_of_val (hD : D = _).symm
      push_cast at hla hlb
      have ha := eq_of_add_int_mul (m := m) (t := t - (x - x')) (u := -1 + Int.fract x') (a := a)
        (b := la) (by linarith) (abs_lt.2 ⟨by linarith [ht.1, Int.fract_lt_one x'],
          by linarith [ht.2, Int.fract_nonneg x']⟩)
      have hb := eq_of_add_int_mul (m := m) (t := u - (y - y')) (u := 0 + Int.fract y') (a := b)
        (b := lb) (by linarith) (abs_lt.2 ⟨by linarith [hu.1, Int.fract_lt_one y'],
          by linarith [hu.2, Int.fract_nonneg y']⟩)
      refine ⟨D, z - D.2.val - n * m, n, hnd, ?_, ?_, ?_, hl, by ring⟩
      · rw [show t + (1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) D = x - x' by
          linarith [ha.1]]
        exact hx
      · rw [show u - xParam π (cyclicNext κ m) v (cyclicNext κ m g) D = y - y' by linarith [hb.1]]
        exact hy
      · rw [show z - (D.2.val : ℝ) - n * m - xParam π (cyclicNext κ m) v D g = z - z' by linarith]
        exact hz
    · exfalso
      obtain ⟨-, la, hla⟩ := exists_eq_of_edge (hAn.trans hn)
      push_cast at hla
      have ha := eq_of_add_int_mul (m := m) (t := t - (x - x')) (u := 0 + Int.fract x') (a := a)
        (b := la) (by linarith) (abs_lt.2 ⟨by linarith [ht.1, Int.fract_lt_one x'],
          by linarith [ht.2, Int.fract_nonneg x']⟩)
      linarith [ha.1]
  -- some pair is in the window
  have finish : ∀ {i j l : κ} {x y z x' y' z' : ℝ},
      |x - x'| < ρ → |y - y'| < ρ → |z - z'| < ρ → c i x = c j y → c j y = c l z →
      ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      ¬ Reidemeister.SameParam (m : ℝ) j l y z → ¬ Reidemeister.SameParam (m : ℝ) i l x z →
      polyCurve (fun a => π (v a)) i x' = polyCurve (fun a => π (v a)) j y' →
      polyCurve (fun a => π (v a)) j y' = polyCurve (fun a => π (v a)) l z' →
      InFold g (-1 + ρ) (1 + ρ) i x → InFold g (-1 + ρ) (1 + ρ) j y →
      ∃ (a : κ × ZMod m) (t u w : ℝ), Crosses π (cyclicNext κ m) v (cyclicNext κ m g) a ∧
        |t + (1 - s₀) * xParam π (cyclicNext κ m) v (cyclicNext κ m g) a| < ρ ∧
        |u - xParam π (cyclicNext κ m) v (cyclicNext κ m g) a| < ρ ∧ |w - xParam π
            (cyclicNext κ m) v a g| < ρ ∧
        c g.1 (foldParam g + t) = c g.1 (foldParam g + u) ∧
        c g.1 (foldParam g + u) = c a.1 (a.2.val + w) ∧
        ∀ p, p = (i, x) ∨ p = (j, y) ∨ p = (l, z) →
          Reidemeister.SameParam (m : ℝ) g.1 p.1 (foldParam g + t) p.2 ∨
          Reidemeister.SameParam (m : ℝ) g.1 p.1 (foldParam g + u) p.2 ∨
          Reidemeister.SameParam (m : ℝ) a.1 p.1 (a.2.val + w) p.2 := by
    intro i j l x y z x' y' z' hx hy hz e₁ e₂ n₁ n₂ n₃ e₁' e₂'
      ⟨hi, t, ht, a, hxt⟩ ⟨hj, u, hu, b, hyu⟩
    subst i j
    have hper : ∀ (d : κ × ZMod m) w (n : ℤ), c d.1 (d.2.val + w + n * m) = c d.1 (d.2.val + w) :=
      fun d w n => (hc.periodic d.1).int_mul n _
    rcases lt_trichotomy t u with htu | rfl | htu
    · obtain ⟨d, w, n, hd, h1, h2, h3, rfl, hzw⟩ :=
        main hx hy hz e₁ e₂ n₂ n₃ e₁' e₂' rfl rfl hxt hyu ht hu htu
      refine ⟨d, t, u, w, hd, h1, h2, h3, ?_, ?_, ?_⟩
      · rw [← shift t a, ← shift u b, ← hxt, ← hyu, e₁]
      · rw [← shift u b, ← hper d w n, ← hyu, ← hzw, e₂]
      · rintro p (rfl | rfl | rfl)
        · exact Or.inl ⟨rfl, -a, by push_cast; linarith⟩
        · exact Or.inr (Or.inl ⟨rfl, -b, by push_cast; linarith⟩)
        · exact Or.inr (Or.inr ⟨rfl, -n, by push_cast; linarith⟩)
    · exact absurd ⟨rfl, a - b, by push_cast; linarith⟩ n₁
    · obtain ⟨d, w, n, hd, h1, h2, h3, rfl, hzw⟩ := main hy hx hz e₁.symm (e₁.trans e₂) n₃ n₂
        e₁'.symm (e₁'.trans e₂') rfl rfl hyu hxt hu ht htu
      refine ⟨d, u, t, w, hd, h1, h2, h3, ?_, ?_, ?_⟩
      · rw [← shift u b, ← shift t a, ← hxt, ← hyu, e₁]
      · rw [← shift t a, ← hper d w n, ← hxt, ← hzw, e₁, e₂]
      · rintro p (rfl | rfl | rfl)
        · exact Or.inr (Or.inl ⟨rfl, -a, by push_cast; linarith⟩)
        · exact Or.inl ⟨rfl, -b, by push_cast; linarith⟩
        · exact Or.inr (Or.inr ⟨rfl, -n, by push_cast; linarith⟩)
  have symm' : ∀ {i j : κ} {x y : ℝ}, ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      ¬ Reidemeister.SameParam (m : ℝ) j i y x := fun hne ⟨e, n, hn⟩ =>
    hne ⟨e.symm, -n, by push_cast; linarith⟩
  rcases pair hx hy e₁ n₁ e₁' with ⟨hX, hY⟩ | ⟨hab, fa, -⟩
  · exact finish hx hy hz e₁ e₂ n₁ n₂ n₃ e₁' e₂' hX hY
  rcases pair hy hz e₂ n₂ e₂' with ⟨hY, hZ⟩ | ⟨hbd, -, -⟩
  · obtain ⟨a, t, u, w, h1, h2, h3, h4, h5, h6, h7⟩ := finish hy hz hx e₂ (e₁.trans e₂).symm n₂
      (symm' n₃) (symm' n₁) e₂' (e₁'.trans e₂').symm hY hZ
    exact ⟨a, t, u, w, h1, h2, h3, h4, h5, h6, fun p hp => h7 p (by tauto)⟩
  rcases pair hx hz (e₁.trans e₂) n₃ (e₁'.trans e₂') with ⟨hX, hZ⟩ | ⟨had, fa', -⟩
  · obtain ⟨a, t, u, w, h1, h2, h3, h4, h5, h6, h7⟩ := finish hx hz hy (e₁.trans e₂) e₂.symm n₃
      (symm' n₂) n₁ (e₁'.trans e₂') e₂'.symm hX hZ
    exact ⟨a, t, u, w, h1, h2, h3, h4, h5, h6, fun p hp => h7 p (by tauto)⟩
  exfalso
  obtain ⟨-, hcase⟩ := fold_only h.mem h.fold h.side h.only hab had
    (fun e => not_crosses_self (π := π) v _ (e ▸ hbd)) (fa.symm.trans fa')
  rcases hcase with ⟨hb, hd⟩ | ⟨hb, hd⟩ <;> rw [hb, hd] at hbd
  · exact not_crosses_next v g hbd
  · exact not_crosses_next v g hbd.symm

end IsFoldPosition

end LowDimensionalTopology
