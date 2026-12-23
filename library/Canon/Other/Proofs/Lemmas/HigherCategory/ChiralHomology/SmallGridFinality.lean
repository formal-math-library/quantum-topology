import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SmallGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.RealCubes
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Small grids are final over multi-simplices

The projection of small grids to multi-simplices is surjective on objects, and over each map of
multi-simplices the small grids lifting it form a category covered by cubes: the positions of the
discs of the finest ones form convex regions. So these categories have contractible nerves.

## Main results

* `Canon.SmallGrid.toBase_surjective`
* `Canon.SmallGrid.isWeakEquivalence_nerve_structuredArrow_toOver`
-/

open CategoryTheory Limits Opposite Set Filter Topology

namespace Canon.SmallGrid

variable {n : ℕ} {k : MultiSimplex n}

/-- Positions with intervals of half length `r` around them which form a small grid. -/
def IsSpaced (q : (Σ i : Fin n, Fin (k i).len) → ℝ) (r : ℝ) : Prop :=
  (∀ i (e e' : Fin (k i).len), e < e' → q ⟨i, e⟩ + 2 * ((n + 1) * r) ≤ q ⟨i, e'⟩) ∧
    (∀ i e, |q ⟨i, e⟩| + (n + 1) * r ≤ 1 / (n + 1)) ∧ (n + 1) * r ≤ 1 / (n + 1 : ℝ)

theorem IsSpaced.anti {X Y : RealCube (Σ i : Fin n, Fin (k i).len)} (h : X ≤ Y)
    (hY : IsSpaced Y.centre Y.radius) : IsSpaced X.centre X.radius := by
  rw [RealCube.le_iff] at h
  have hd : 0 ≤ dist X.centre Y.centre := dist_nonneg
  have hs : X.radius ≤ Y.radius := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : ∀ j, |X.centre j - Y.centre j| ≤ Y.radius - X.radius := fun j ↦ by
    have := dist_le_pi_dist X.centre Y.centre j
    rw [Real.dist_eq] at this
    linarith
  refine ⟨fun i e e' he ↦ ?_, fun i e ↦ ?_, ?_⟩
  · have h₁ := abs_le.1 (hc ⟨i, e⟩)
    have h₂ := abs_le.1 (hc ⟨i, e'⟩)
    nlinarith [hY.1 i e e' he, h₁.2, h₂.1]
  · have := abs_sub_abs_le_abs_sub (X.centre ⟨i, e⟩) (Y.centre ⟨i, e⟩)
    nlinarith [hY.2.1 i e, hc ⟨i, e⟩]
  · nlinarith [hY.2.2]

/-- The small grid given by a cube. -/
def ofCube (X : RealCube (Σ i : Fin n, Fin (k i).len)) (hX : IsSpaced X.centre X.radius) :
    SmallGrid n where
  index := k
  coord i e := X.centre ⟨i, e⟩
  side := X.radius
  side_pos := X.radius_pos
  spaced := hX.1
  small := hX.2.1
  side_le := hX.2.2

/-- The positions in small grids of index `k`: strictly increasing and near the origin. -/
def IsPosition (q : (Σ i : Fin n, Fin (k i).len) → ℝ) : Prop :=
  (∀ i (e e' : Fin (k i).len), e < e' → q ⟨i, e⟩ < q ⟨i, e'⟩) ∧
    ∀ i e, |q ⟨i, e⟩| < 1 / (n + 1)

/-- The positions inside the intervals of a small grid along a map of indices. -/
def IsInside (c : SmallGrid n) (θ : c.index ⟶ k) (q : (Σ i : Fin n, Fin (k i).len) → ℝ) : Prop :=
  ∀ i e γ, SegalGamma.Covers (θ i) γ e → |q ⟨i, e⟩ - c.coord i γ| < c.side

theorem eventually_add_mul_le {a b : ℝ} (m : ℝ) (h : a < b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), a + m * r ≤ b :=
  ((Continuous.tendsto' (by fun_prop) (0 : ℝ) a (by simp)).eventually_le_const h).filter_mono
    nhdsWithin_le_nhds

theorem eventually_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin

theorem IsPosition.eventually_isSpaced {q : (Σ i : Fin n, Fin (k i).len) → ℝ}
    (hq : IsPosition q) : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsSpaced q r := by
  refine (eventually_all.2 fun i ↦ eventually_all.2 fun e ↦ eventually_all.2 fun e' ↦ ?_).and
    ((eventually_all.2 fun i ↦ eventually_all.2 fun e ↦ ?_).and ?_)
  · by_cases he : e < e'
    · exact (eventually_add_mul_le (2 * (n + 1)) (hq.1 i e e' he)).mono fun r hr _ ↦ by linarith
    · exact .of_forall fun _ h ↦ absurd h he
  · exact eventually_add_mul_le _ (hq.2 i e)
  · exact (eventually_add_mul_le (a := 0) (b := 1 / (n + 1 : ℝ)) ((n : ℝ) + 1) (by positivity)).mono
      fun r hr ↦ by linarith

theorem isPosition_of_mem {X : RealCube (Σ i : Fin n, Fin (k i).len)}
    (hX : IsSpaced X.centre X.radius) {q : (Σ i : Fin n, Fin (k i).len) → ℝ} (hq : q ∈ X.toSet) :
    IsPosition q := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : ∀ j, |q j - X.centre j| < X.radius := fun j ↦ by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist q X.centre j).trans_lt (Metric.mem_ball.1 hq)
  refine ⟨fun i e e' he ↦ ?_, fun i e ↦ ?_⟩
  · have h₁ := abs_lt.1 (hc ⟨i, e⟩)
    have h₂ := abs_lt.1 (hc ⟨i, e'⟩)
    nlinarith [hX.1 i e e' he, X.radius_pos, h₁.2, h₂.1]
  · have := abs_sub_abs_le_abs_sub (q ⟨i, e⟩) (X.centre ⟨i, e⟩)
    nlinarith [hX.2.1 i e, X.radius_pos, hc ⟨i, e⟩]

theorem convex_isPosition (k : MultiSimplex n) :
    Convex ℝ {q : (Σ i : Fin n, Fin (k i).len) → ℝ | IsPosition q} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i e e' he ↦ ?_, fun i e ↦ ?_⟩
  · exact convex_halfSpace_lt (f := fun q : (Σ i : Fin n, Fin (k i).len) → ℝ ↦
      q ⟨i, e⟩ - q ⟨i, e'⟩) ⟨fun _ _ ↦ by simp; ring, fun _ _ ↦ by simp; ring⟩ 0
      (sub_neg.2 (hx.1 i e e' he)) (sub_neg.2 (hy.1 i e e' he)) ha hb hab |> sub_neg.1
  · exact abs_lt.2 (convex_Ioo (-(1 / (n + 1 : ℝ))) (1 / (n + 1)) (abs_lt.1 (hx.2 i e))
      (abs_lt.1 (hy.2 i e)) ha hb hab)

theorem convex_isInside (c : SmallGrid n) (θ : c.index ⟶ k) :
    Convex ℝ {q | IsInside c θ q} := fun x hx y hy a b ha hb hab i e γ h ↦ by
  have := convex_ball (c.coord i γ) c.side (Metric.mem_ball.2 (by
    rw [Real.dist_eq]; exact hx i e γ h))
    (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact hy i e γ h)) ha hb hab
  rwa [Metric.mem_ball, Real.dist_eq] at this

/-- Every small grid has positions inside it along every map of indices. -/
theorem exists_isPosition_isInside (c : SmallGrid n) (θ : c.index ⟶ k) :
    ∃ q, IsPosition q ∧ IsInside c θ q := by
  -- the target of an edge, weakly increasing
  let count : ∀ i, Fin (k i).len → ℕ := fun i e ↦
    (Finset.univ.filter fun γ : Fin (c.index i).len ↦ ((θ i).toOrderHom γ.succ : ℕ) ≤ e).card
  let base : ∀ i, Fin (k i).len → ℝ := fun i e ↦ if h : 0 < (c.index i).len then
    c.coord i ⟨min (count i e) ((c.index i).len - 1), by omega⟩ else 0
  have hcoord : ∀ i, Monotone (c.coord i) := fun i e e' he ↦ he.eq_or_lt.elim
    (fun h ↦ h ▸ le_rfl) fun h ↦ by linarith [c.spaced i e e' h, c.radius_pos]
  have hmono : ∀ i, Monotone (base i) := fun i e e' he ↦ by
    by_cases h : 0 < (c.index i).len
    · simp only [base, h, dite_true]
      refine hcoord i (Fin.le_def.2 (min_le_min_right _ (Finset.card_le_card fun γ hγ ↦ ?_)))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      exact hγ.trans he
    · simp [base, h]
  have hcov : ∀ i e γ, SegalGamma.Covers (θ i) γ e → base i e = c.coord i γ := fun i e γ hγ ↦ by
    have hlen : 0 < (c.index i).len := Fin.pos γ
    have hcount : count i e = γ := by
      have : (Finset.univ.filter fun γ' : Fin (c.index i).len ↦
          ((θ i).toOrderHom γ'.succ : ℕ) ≤ e) = Finset.Iio γ := by
        ext γ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        refine ⟨fun h ↦ not_le.1 fun hle ↦ ?_, fun h ↦ ?_⟩
        · have := (θ i).toOrderHom.monotone (Fin.succ_le_succ_iff.2 hle)
          exact absurd (hγ.2.trans_le ((Fin.le_def.1 this).trans h)) (lt_irrefl _)
        · exact (Fin.le_def.1 ((θ i).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 h))).trans hγ.1
      simp only [count, this, Fin.card_Iio]
    simp only [base, hlen, dite_true]
    exact congrArg (c.coord i) (Fin.ext (by rw [Fin.val_mk, hcount]; omega))
  have hbd : ∀ i e, |base i e| < 1 / (n + 1) := fun i e ↦ by
    by_cases h : 0 < (c.index i).len
    · simp only [base, h, dite_true]
      linarith [c.small i ⟨min (count i e) ((c.index i).len - 1), by omega⟩, c.radius_pos]
    · simp only [base, h, dite_false, abs_zero]
      positivity
  have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∀ e : Fin (k i).len, 0 < δ ∧
      |base i e + e * δ| < 1 / (n + 1) ∧ (e * δ < c.side) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun e ↦ eventually_pos.and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (.and ?_ ?_))
    · exact ((Continuous.tendsto' (by fun_prop) (0 : ℝ) |base i e| (by simp)).eventually_lt_const
        (hbd i e))
    · exact ((Continuous.tendsto' (by fun_prop) (0 : ℝ) 0 (by simp)).eventually_lt_const
        c.side_pos)
  obtain ⟨δ, hδ⟩ := key.exists
  refine ⟨fun j ↦ base j.1 j.2 + j.2 * δ, ⟨fun i e e' he ↦ ?_, fun i e ↦ (hδ i e).2.1⟩,
    fun i e γ h ↦ ?_⟩
  · have hee : (e : ℝ) < e' := Nat.cast_lt.2 he
    exact add_lt_add_of_le_of_lt (hmono i he.le) (mul_lt_mul_of_pos_right hee (hδ i e).1)
  · show |base i e + (e : ℝ) * δ - c.coord i γ| < c.side
    rw [hcov i e γ h, add_sub_cancel_left, abs_of_nonneg]
    · exact (hδ i e).2.2
    · exact mul_nonneg (Nat.cast_nonneg _) (hδ i e).1.le

/-- Every multi-simplex indexes some small grid. -/
theorem exists_index_eq (k : MultiSimplex n) : ∃ c : SmallGrid n, c.index = k := by
  have hq : IsPosition fun j : Σ i : Fin n, Fin (k i).len ↦
      ((j.2 : ℕ) : ℝ) / (((k j.1).len + 1) * (n + 1)) := by
    refine ⟨fun i e e' he ↦ div_lt_div_of_pos_right (Nat.cast_lt.2 he) (by positivity),
      fun i e ↦ ?_⟩
    have he : ((e : ℕ) : ℝ) < ((k i).len : ℝ) + 1 := by
      have : ((e : ℕ) : ℝ) < ((k i).len : ℝ) := Nat.cast_lt.2 e.2
      linarith
    rw [abs_of_nonneg (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < n + 1 by positivity]
  obtain ⟨r, hr, hs⟩ := (eventually_pos.and hq.eventually_isSpaced).exists
  exact ⟨ofCube ⟨_, r, hr⟩ hs, rfl⟩

/-- Every multi-simplex is the index of a small grid. -/
theorem toBase_surjective (n : ℕ) : Function.Surjective (toBase n).obj := fun b ↦ by
  obtain ⟨c, hc⟩ := exists_index_eq b.unop
  exact ⟨c, congrArg op hc⟩

/-- The small grids over a map into a multi-simplex form a category with contractible nerve. -/
theorem isWeakEquivalence_nerve_structuredArrow_toOver (b : (MultiSimplex n)ᵒᵖ) (l : Over b) :
    IsWeakEquivalence (terminal.from
      (nerve (StructuredArrow l (CostructuredArrow.toOver (toBase n) b)))) := by
  let p : RealCube (Σ i : Fin n, Fin (l.left.unop i).len) → Prop := fun X ↦
    IsSpaced X.centre X.radius
  let E := StructuredArrow l (CostructuredArrow.toOver (toBase n) b)
  have hnest : ∀ {X Y : {X // p X}}, X ≤ Y →
      Nests (ofCube X.1 X.2) (ofCube Y.1 Y.2) (𝟙 l.left.unop) := fun {X Y} h ↦ by
    have h' : dist X.1.centre Y.1.centre + X.1.radius ≤ Y.1.radius := h
    refine ⟨show X.1.radius ≤ Y.1.radius by
      linarith [dist_nonneg (x := X.1.centre) (y := Y.1.centre)],
      fun i e γ hc ↦ ?_⟩
    obtain rfl : γ = e := hc.unique ⟨le_rfl, Nat.lt_succ_self _⟩
    show |X.1.centre ⟨i, γ⟩ - Y.1.centre ⟨i, γ⟩| + X.1.radius ≤ Y.1.radius
    have := dist_le_pi_dist X.1.centre Y.1.centre ⟨i, γ⟩
    rw [Real.dist_eq] at this
    linarith
  let J : {X // p X} ⥤ E :=
    { obj := fun X ↦ StructuredArrow.mk
        (Y := CostructuredArrow.mk (S := toBase n) (Y := ofCube X.1 X.2) l.hom)
        (Over.homMk (𝟙 l.left) (Category.id_comp _))
      map := fun {X Y} f ↦ StructuredArrow.homMk
        (CostructuredArrow.homMk ⟨𝟙 _, hnest (leOfHom f)⟩ (Category.id_comp _))
        (Over.OverMorphism.ext (Category.id_comp _))
      map_id := fun _ ↦ StructuredArrow.ext _ _ (CostructuredArrow.hom_ext _ _ rfl)
      map_comp := fun _ _ ↦ StructuredArrow.ext _ _ (CostructuredArrow.hom_ext _ _
        (Subtype.ext (Category.id_comp _).symm)) }
  have hthin : ∀ (X : {X // p X}) (e : E), Subsingleton (J.obj X ⟶ e) := fun X e ↦ ⟨fun f g ↦ by
    have base : ∀ f : J.obj X ⟶ e, f.right.left.1.op = e.hom.left := fun f ↦
      (Category.id_comp _).symm.trans (congrArg (fun q ↦ q.left) (StructuredArrow.w f))
    exact StructuredArrow.ext _ _ (CostructuredArrow.hom_ext _ _
      (Subtype.ext (Quiver.Hom.op_inj ((base f).trans (base g).symm))))⟩
  have hom : ∀ (X : {X // p X}) (e : E),
      Nests (ofCube X.1 X.2) e.right.left e.hom.left.unop → Nonempty (J.obj X ⟶ e) := fun X e h ↦
    ⟨StructuredArrow.homMk (CostructuredArrow.homMk ⟨e.hom.left.unop, h⟩ (Over.w e.hom))
      (Over.OverMorphism.ext (Category.id_comp _))⟩
  have mem : ∀ (e : E) q, (∃ X, Nonempty (J.obj X ⟶ e) ∧ q ∈ X.1.toSet) ↔
      IsPosition q ∧ IsInside e.right.left e.hom.left.unop q := fun e q ↦ by
    constructor
    · rintro ⟨X, ⟨f⟩, hq⟩
      refine ⟨isPosition_of_mem X.2 hq, fun i j γ hγ ↦ ?_⟩
      have hf : f.right.left.1 = e.hom.left.unop := by
        have : f.right.left.1.op = e.hom.left :=
          (Category.id_comp _).symm.trans (congrArg (fun q ↦ q.left) (StructuredArrow.w f))
        exact congrArg Quiver.Hom.unop this
      have h₁ : |X.1.centre ⟨i, j⟩ - e.right.left.coord i γ| + X.1.radius ≤ e.right.left.side :=
        f.right.left.2.2 i j γ (hf ▸ hγ)
      have h₂ : |q ⟨i, j⟩ - X.1.centre ⟨i, j⟩| < X.1.radius := by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist q X.1.centre _).trans_lt (Metric.mem_ball.1 hq)
      linarith [abs_sub_le (q ⟨i, j⟩) (X.1.centre ⟨i, j⟩) (e.right.left.coord i γ)]
    · rintro ⟨hq, hin⟩
      have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 + 1 * r ≤ e.right.left.side :=
        eventually_add_mul_le 1 e.right.left.side_pos
      have hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i (j : Fin (l.left.unop i).len) γ,
          SegalGamma.Covers (e.hom.left.unop i) γ j →
            |q ⟨i, j⟩ - e.right.left.coord i γ| + 1 * r ≤ e.right.left.side := by
        refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ eventually_all.2 fun γ ↦ ?_
        by_cases h : SegalGamma.Covers (e.hom.left.unop i) γ j
        · exact (eventually_add_mul_le 1 (hin i j γ h)).mono fun r hr _ ↦ hr
        · exact .of_forall fun _ h' ↦ absurd h' h
      obtain ⟨r, hr, hsp, hle, hcov⟩ :=
        (eventually_pos.and (hq.eventually_isSpaced.and (hs.and hi))).exists
      refine ⟨⟨⟨q, r, hr⟩, hsp⟩, hom _ e ⟨?_, fun i j γ hγ ↦ ?_⟩, Metric.mem_ball_self hr⟩
      · show r ≤ e.right.left.side
        linarith
      · show |q ⟨i, j⟩ - e.right.left.coord i γ| + r ≤ e.right.left.side
        linarith [hcov i j γ hγ]
  refine RealCube.isWeakEquivalence_terminalFrom_nerve_of_cubes J IsSpaced.anti hthin ?_ ?_
    (fun e ↦ ?_) fun e ↦ ?_
  · obtain ⟨c, hc⟩ := exists_index_eq l.left.unop
    obtain ⟨q, hq, -⟩ := exists_isPosition_isInside c (eqToHom hc)
    obtain ⟨r, hr, hs⟩ := (eventually_pos.and hq.eventually_isSpaced).exists
    exact ⟨⟨q, r, hr⟩, hs⟩
  · have h : {q | ∃ X, p X ∧ q ∈ X.toSet} = {q | IsPosition q} := by
      ext q
      refine ⟨fun ⟨X, hX, hq⟩ ↦ isPosition_of_mem hX hq, fun hq ↦ ?_⟩
      obtain ⟨r, hr, hs⟩ := (eventually_pos.and
        (IsPosition.eventually_isSpaced hq)).exists
      exact ⟨⟨q, r, hr⟩, hs, Metric.mem_ball_self hr⟩
    exact h ▸ convex_isPosition _
  · obtain ⟨q, hq⟩ := exists_isPosition_isInside e.right.left e.hom.left.unop
    obtain ⟨X, hX, -⟩ := (mem e q).2 hq
    exact ⟨X, hX⟩
  · exact (Set.ext (mem e) : {q | ∃ X, Nonempty (J.obj X ⟶ e) ∧ q ∈ X.1.toSet} = _) ▸
      (convex_isPosition _).inter (convex_isInside _ _)

end Canon.SmallGrid
