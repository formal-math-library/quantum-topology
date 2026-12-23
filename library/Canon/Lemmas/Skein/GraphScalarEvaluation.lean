/-
The weight of a relative graph for a character of the fundamental group: the product, over the
edges and loops of the graph, of the values of the character at the loops obtained by closing the
curves along them with chosen base paths.  The weight is unchanged by a regluing, multiplicative
for the stacking product and, for a character whose values are `n`-th roots of `1`, depends only on
the class of the graph.  Multiplied with the tensor evaluation with trivial holonomy it gives the
evaluation of the relative skein algebra at a scalar representation.  Used by the tests of the
relative skein algebra.
-/
import Canon.Lemmas.Skein.BasePointSkein

universe u v

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

namespace CharacterWeight

section Weight

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {G : Type v} [CommGroup G]
  (ζ : FundamentalGroup X x₀ →* G) (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- The weight of a class of paths from `a` to `b` for a character `ζ` of the fundamental group
and base paths `c`: the value of `ζ` at the loop that runs along the base path to `a`, then along
the path, then back along the base path to `b`. -/
def pathWeight {a b : X} (q : Path.Homotopic.Quotient a b) : G :=
  ζ (FundamentalGroup.fromPath (((c a).trans q).trans (c b).symm))

/-- The weight of a concatenation of classes of paths is the product of the weights. -/
theorem pathWeight_trans {a b d : X} (q : Path.Homotopic.Quotient a b)
    (q' : Path.Homotopic.Quotient b d) :
    pathWeight ζ c (q.trans q') = pathWeight ζ c q * pathWeight ζ c q' := by
  have h : FundamentalGroup.fromPath (((c a).trans (q.trans q')).trans (c d).symm) =
      FundamentalGroup.fromPath (((c b).trans q').trans (c d).symm) *
        FundamentalGroup.fromPath (((c a).trans q).trans (c b).symm) := by
    rw [FundamentalGroup.mul_def]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (c b).symm (c b),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  unfold pathWeight
  rw [h, map_mul, mul_comm]

/-- The weight of the class of a constant path is `1`. -/
theorem pathWeight_refl (a : X) : pathWeight ζ c (Path.Homotopic.Quotient.refl a) = 1 := by
  unfold pathWeight
  rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  exact map_one ζ

/-- The weight of a loop at the base point is the value of the character. -/
theorem pathWeight_toPath (γ : FundamentalGroup X x₀) :
    pathWeight ζ c (FundamentalGroup.toPath γ) = ζ γ := by
  have h : FundamentalGroup.fromPath (((c x₀).trans (FundamentalGroup.toPath γ)).trans
      (c x₀).symm) =
        (FundamentalGroup.fromPath (c x₀))⁻¹ * (γ * FundamentalGroup.fromPath (c x₀)) := by
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  unfold pathWeight
  rw [h, map_mul, map_mul, map_inv, mul_comm (ζ γ), inv_mul_cancel_left]

/-- The weight of a curve: the weight of its class of paths from its beginning to its end. -/
def curveWeight (q : C(I, X)) : G :=
  pathWeight ζ c (Path.Homotopic.Quotient.mk (⟨q, rfl, rfl⟩ : Path (q 0) (q 1)))

/-- The weight of the curve of a path is the weight of the class of the path. -/
theorem curveWeight_of_path {a b : X} (p : Path a b) :
    curveWeight ζ c p.toContinuousMap = pathWeight ζ c (Path.Homotopic.Quotient.mk p) := by
  obtain ⟨f, rfl, rfl⟩ := p
  rfl

/-- The weight of a constant curve is `1`. -/
theorem curveWeight_const (x : X) : curveWeight ζ c (ContinuousMap.const I x) = 1 :=
  (curveWeight_of_path ζ c (Path.refl x)).trans (pathWeight_refl ζ c x)

/-- The weights of the images of two paths in the unit interval, the second beginning where the
first ends, multiply to the weight of the image of any path from the beginning of the first to
the end of the second. -/
theorem curveWeight_comp_mul (Γ : C(I, X)) {a b d : I} (p : Path a b) (p' : Path b d)
    (p'' : Path a d) :
    curveWeight ζ c (Γ.comp p.toContinuousMap) * curveWeight ζ c (Γ.comp p'.toContinuousMap) =
      curveWeight ζ c (Γ.comp p''.toContinuousMap) := by
  have h := Path.Homotopic.map (homotopic_of_unitInterval (p.trans p') p'') Γ
  rw [← Path.Homotopic.Quotient.eq, Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
  have h' := congrArg (pathWeight ζ c) h
  rw [pathWeight_trans] at h'
  exact ((congrArg₂ (· * ·) (curveWeight_of_path ζ c (p.map Γ.continuous))
    (curveWeight_of_path ζ c (p'.map Γ.continuous))).trans h').trans
      (curveWeight_of_path ζ c (p''.map Γ.continuous)).symm

/-- **The square lemma**: for a map of the square, the weight of the bottom side times the weight
of the right side is the weight of the left side times the weight of the top side. -/
theorem curveWeight_square (K : C(I × I, X)) :
    curveWeight ζ c (K.comp (.prodMk (.const I 0) (.id I))) *
        curveWeight ζ c (K.comp (.prodMk (.id I) (.const I 1))) =
      curveWeight ζ c (K.comp (.prodMk (.id I) (.const I 0))) *
        curveWeight ζ c (K.comp (.prodMk (.const I 1) (.id I))) := by
  let idP : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let P₁ : Path ((0, 0) : I × I) (0, 1) := (Path.refl 0).prod idP
  let P₂ : Path ((0, 1) : I × I) (1, 1) := idP.prod (Path.refl 1)
  let P₃ : Path ((0, 0) : I × I) (1, 0) := idP.prod (Path.refl 0)
  let P₄ : Path ((1, 0) : I × I) (1, 1) := (Path.refl 1).prod idP
  have h : (P₁.trans P₂).Homotopic (P₃.trans P₄) :=
    homotopic_of_fst_snd _ _ (homotopic_of_unitInterval _ _) (homotopic_of_unitInterval _ _)
  have h' := Path.Homotopic.map h K
  rw [← Path.Homotopic.Quotient.eq, Path.map_trans, Path.map_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h'
  have h'' := congrArg (pathWeight ζ c) h'
  rw [pathWeight_trans, pathWeight_trans] at h''
  exact ((congrArg₂ (· * ·) (curveWeight_of_path ζ c (P₁.map K.continuous))
    (curveWeight_of_path ζ c (P₂.map K.continuous))).trans h'').trans
      (congrArg₂ (· * ·) (curveWeight_of_path ζ c (P₃.map K.continuous))
        (curveWeight_of_path ζ c (P₄.map K.continuous))).symm

/-- The segment of the unit interval from `0` to `s`. -/
def segment (s : I) : Path (0 : I) s where
  toFun t := ⟨(s : ℝ) * t, mul_nonneg s.2.1 t.2.1, mul_le_one₀ s.2.2 t.2.1 t.2.2⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (mul_zero _)
  target' := Subtype.ext (mul_one _)

/-- The weight of the part of a curve from its beginning to the parameter `s`. -/
def potential (Γ : C(I, X)) (s : I) : G :=
  curveWeight ζ c (Γ.comp (segment s).toContinuousMap)

/-- The potential of a curve at the parameter `0` is `1`. -/
theorem potential_zero (Γ : C(I, X)) : potential ζ c Γ 0 = 1 := by
  have h : Γ.comp (segment 0).toContinuousMap = ContinuousMap.const I (Γ 0) :=
    ContinuousMap.ext fun t ↦ congrArg Γ (Subtype.ext (zero_mul _))
  unfold potential
  rw [h, curveWeight_const]

/-- The potential of a curve at the parameter `1` is the weight of the curve. -/
theorem potential_one (Γ : C(I, X)) : potential ζ c Γ 1 = curveWeight ζ c Γ := by
  have h : Γ.comp (segment 1).toContinuousMap = Γ :=
    ContinuousMap.ext fun t ↦ congrArg Γ (Subtype.ext (one_mul _))
  unfold potential
  rw [h]

/-- The weight of a curve run through a reparametrisation `ρ` of the unit interval is the
quotient of the values of the potential at the end and at the beginning of `ρ`. -/
theorem potential_mul_curveWeight_comp (Γ : C(I, X)) (ρ : C(I, I)) :
    potential ζ c Γ (ρ 0) * curveWeight ζ c (Γ.comp ρ) = potential ζ c Γ (ρ 1) :=
  curveWeight_comp_mul ζ c Γ (segment (ρ 0)) (⟨ρ, rfl, rfl⟩ : Path (ρ 0) (ρ 1)) (segment (ρ 1))

end Weight

/-- A strictly increasing continuous map of the unit interval to itself takes every value between
its values at `0` and `1` at an interior point. -/
theorem exists_param_eq {ρ : I → I} (hc : Continuous ρ) {s : I} (h0 : ρ 0 < s) (h1 : s < ρ 1) :
    ∃ t : I, 0 < t ∧ t < 1 ∧ ρ t = s := by
  have hc' : Continuous fun t : I ↦ (ρ t : ℝ) := continuous_subtype_val.comp hc
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc' (show (s : ℝ) ∈ Set.Icc (ρ 0 : ℝ) (ρ 1)
    from ⟨le_of_lt h0, le_of_lt h1⟩)
  have ht' : ρ t = s := Subtype.ext ht
  refine ⟨t, ?_, ?_, ht'⟩
  · refine lt_of_le_of_ne unitInterval.nonneg' fun h ↦ ?_
    rw [← h] at ht'
    exact absurd ht' (ne_of_lt h0)
  · refine lt_of_le_of_ne unitInterval.le_one' fun h ↦ ?_
    rw [h] at ht'
    exact absurd ht' (ne_of_gt h1)

/-- A point of the unit interval strictly between two points. -/
theorem exists_between_unitInterval {a b : I} (h : a < b) : ∃ s : I, a < s ∧ s < b := by
  have h' : (a : ℝ) < b := h
  exact ⟨⟨((a : ℝ) + b) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩,
    show (a : ℝ) < ((a : ℝ) + b) / 2 by linarith, show ((a : ℝ) + b) / 2 < b by linarith⟩

end CharacterWeight

open CharacterWeight

section Telescoping

namespace Regluing

variable {B D : SikoraGraph} {del : Set B.V} {J : B.E → B.E → Prop} (R : Regluing B D del J)

/-- Two edges of the given graph that end at the same point of an edge or loop of the reglued
graph are equal. -/
theorem eq_of_param_one_eq {e e' : B.E} (hs : R.strand e = R.strand e')
    (hp : R.param e 1 = R.param e' 1) : e = e' := by
  have h1 : max (R.param e 0) (R.param e' 0) < R.param e 1 :=
    max_lt (R.param_zero_lt_one e) (hp ▸ R.param_zero_lt_one e')
  obtain ⟨s, hs0, hs1⟩ := exists_between_unitInterval h1
  obtain ⟨t, ht0, ht1, ht⟩ := exists_param_eq (R.cont e) (lt_of_le_of_lt (le_max_left _ _) hs0) hs1
  obtain ⟨t', -, -, ht'⟩ := exists_param_eq (R.cont e') (lt_of_le_of_lt (le_max_right _ _) hs0)
    (hp ▸ hs1)
  exact (R.inj e e' t t' hs (ht.trans ht'.symm) ht0 ht1).1

/-- Two edges of the given graph that begin at the same point of an edge or loop of the reglued
graph are equal. -/
theorem eq_of_param_zero_eq {e e' : B.E} (hs : R.strand e = R.strand e')
    (hp : R.param e 0 = R.param e' 0) : e = e' := by
  have h1 : R.param e 0 < min (R.param e 1) (R.param e' 1) :=
    lt_min (R.param_zero_lt_one e) (hp ▸ R.param_zero_lt_one e')
  obtain ⟨s, hs0, hs1⟩ := exists_between_unitInterval h1
  obtain ⟨t, ht0, ht1, ht⟩ := exists_param_eq (R.cont e) hs0 (lt_of_lt_of_le hs1 (min_le_left _ _))
  obtain ⟨t', -, -, ht'⟩ := exists_param_eq (R.cont e') (hp ▸ hs0)
    (lt_of_lt_of_le hs1 (min_le_right _ _))
  exact (R.inj e e' t t' hs (ht.trans ht'.symm) ht0 ht1).1

/-- **Telescoping along an edge or loop of the reglued graph**: for a function `P` of the
parameter, the product over the edges of the given graph that lie on `a` of the quotients of the
values of `P` at their two ends is the quotient of the values of `P` at `1` and `0`. -/
theorem prod_fibre {G : Type*} [CommGroup G] [Fintype B.E] [DecidableEq (D.E ⊕ D.L)]
    (a : D.E ⊕ D.L) (ha : ∀ l, a ≠ .inr (R.loop l)) (P : I → G) :
    ∏ e ∈ Finset.univ.filter (fun e ↦ R.strand e = a),
      (P (R.param e 0))⁻¹ * P (R.param e 1) = (P 0)⁻¹ * P 1 := by
  classical
  set F := Finset.univ.filter (fun e ↦ R.strand e = a) with hF
  have hmem : ∀ e, e ∈ F ↔ R.strand e = a := fun e ↦ by simp [hF]
  have hA : ∏ e ∈ F, P (R.param e 0) = ∏ s ∈ F.image (fun e ↦ R.param e 0), P s :=
    (Finset.prod_image fun e he e' he' h ↦
      R.eq_of_param_zero_eq (((hmem e).1 he).trans ((hmem e').1 he').symm) h).symm
  have hB : ∏ e ∈ F, P (R.param e 1) = ∏ s ∈ F.image (fun e ↦ R.param e 1), P s :=
    (Finset.prod_image fun e he e' he' h ↦
      R.eq_of_param_one_eq (((hmem e).1 he).trans ((hmem e').1 he').symm) h).symm
  have h0 : (0 : I) ∈ F.image (fun e ↦ R.param e 0) := by
    rcases R.cover a 0 with ⟨e, t, he, ht⟩ | ⟨l, hl⟩
    · refine Finset.mem_image.2 ⟨e, (hmem e).2 he, ?_⟩
      exact le_antisymm (((R.mono e).monotone unitInterval.nonneg').trans ht.le)
        unitInterval.nonneg'
    · exact absurd hl (ha l)
  have h1 : (1 : I) ∈ F.image (fun e ↦ R.param e 1) := by
    rcases R.cover a 1 with ⟨e, t, he, ht⟩ | ⟨l, hl⟩
    · refine Finset.mem_image.2 ⟨e, (hmem e).2 he, ?_⟩
      exact le_antisymm unitInterval.le_one'
        (ht.ge.trans ((R.mono e).monotone unitInterval.le_one'))
    · exact absurd hl (ha l)
  have hE : (F.image (fun e ↦ R.param e 0)).erase 0 = (F.image (fun e ↦ R.param e 1)).erase 1 := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hs0, e', he', rfl⟩
      have hdel : B.src e' ∈ del := by
        by_contra h
        obtain ⟨_, -, h0', -⟩ := R.src e' h
        exact hs0 h0'
      obtain ⟨e, hJ⟩ := R.pred e' hdel
      obtain ⟨hst, h | ⟨-, -, h⟩⟩ := R.join e e' hJ
      · exact ⟨R.param_zero_ne_one e', e, (hmem e).2 (hst.trans ((hmem e').1 he')), h⟩
      · exact absurd h hs0
    · rintro ⟨hs1, e, he, rfl⟩
      have hdel : B.tgt e ∈ del := by
        by_contra h
        obtain ⟨_, -, h1', -⟩ := R.tgt e h
        exact hs1 h1'
      obtain ⟨e', hJ⟩ := R.succ e hdel
      obtain ⟨hst, h | ⟨-, h, -⟩⟩ := R.join e e' hJ
      · exact ⟨R.param_one_ne_zero e, e', (hmem e').2 (hst.symm.trans ((hmem e).1 he)), h.symm⟩
      · exact absurd h hs1
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hA, hB,
    ← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h1, hE, mul_inv,
    mul_mul_mul_comm, inv_mul_cancel, mul_one]

end Regluing

end Telescoping

section CellWeight

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {G : Type v} [CommGroup G]
  (ζ : FundamentalGroup X x₀ →* G) (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- The weight of a function on the unit interval: the weight of the curve if it is continuous,
and `1` otherwise. -/
def funWeight (q : I → X) : G := by
  classical exact if h : Continuous q then curveWeight ζ c ⟨q, h⟩ else 1

/-- The weight of a continuous function on the unit interval is the weight of its curve. -/
theorem funWeight_of_continuous (q : C(I, X)) : funWeight ζ c q = curveWeight ζ c q :=
  dif_pos q.continuous

/-- The weight of a cell map to `Y`, seen in `X` through `π`: the product of the weights of its
edges and of its loops. -/
def CellMap.weight {Y : Type u} (π : Y → X) (C : CellMap Y) : G :=
  (∏ᶠ e : C.1.E, funWeight ζ c fun t ↦ π (C.2 (.inr (.inl (e, t))))) *
    ∏ᶠ l : C.1.L, funWeight ζ c fun t ↦ π (C.2 (.inr (.inr (l, t))))

/-- The curve in `X` along the edge or loop `a` of a graph in `Y`, seen through `π`. -/
def SikoraGraph.cellCurve {Y : Type u} [TopologicalSpace Y] (π : C(Y, X)) {D : SikoraGraph}
    (m : C(D.Realization, Y)) (a : D.E ⊕ D.L) : C(I, X) :=
  ⟨fun t ↦ π (m (D.cellPoint a t)), π.continuous.comp (m.continuous.comp (continuous_cellPoint a))⟩

/-- The weight of the cell map of a graph in `Y`: the product of the weights of the curves along
its edges and loops. -/
theorem CellMap.weight_ofMap {Y : Type u} [TopologicalSpace Y] (π : C(Y, X)) (D : SikoraGraph)
    (m : C(D.Realization, Y)) :
    (ofMap D m).weight ζ c π = (∏ᶠ e : D.E, curveWeight ζ c (cellCurve π m (.inl e))) *
      ∏ᶠ l : D.L, curveWeight ζ c (cellCurve π m (.inr l)) :=
  congrArg₂ (· * ·) (finprod_congr fun e ↦ funWeight_of_continuous ζ c (cellCurve π m (.inl e)))
    (finprod_congr fun l ↦ funWeight_of_continuous ζ c (cellCurve π m (.inr l)))

/-- **The weight is unchanged by a regluing**: the weight of a graph obtained from a cell map by
removing vertices and joining edges, given by the combinatorial data of the regluing, is the
weight of the cell map. -/
theorem CellMap.weight_of_regluing {Y : Type u} [TopologicalSpace Y] (π : C(Y, X))
    {C : CellMap Y} {del : Set C.1.V} {J : C.1.E → C.1.E → Prop} {D : SikoraGraph}
    {m : C(D.Realization, Y)} (R : Regluing C.1 D del J)
    (hme : ∀ e t, m (D.cellPoint (R.strand e) (R.param e t)) = C.2 (.inr (.inl (e, t))))
    (hml : ∀ l t, m (D.cellPoint (.inr (R.loop l)) t) = C.2 (.inr (.inr (l, t)))) :
    (ofMap D m).weight ζ c π = C.weight ζ c π := by
  classical
  have := Fintype.ofFinite C.1.E
  have := Fintype.ofFinite C.1.L
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.L
  let Γ : D.E ⊕ D.L → C(I, X) := cellCurve π m
  let wE : C.1.E → G := fun e ↦ curveWeight ζ c ((Γ (R.strand e)).comp ⟨R.param e, R.cont e⟩)
  let wL : C.1.L → G := fun l ↦ curveWeight ζ c (Γ (.inr (R.loop l)))
  have hwE : ∀ e, (funWeight ζ c fun t ↦ π (C.2 (.inr (.inl (e, t))))) = wE e := by
    intro e
    have : (fun t ↦ π (C.2 (.inr (.inl (e, t))))) =
        ((Γ (R.strand e)).comp ⟨R.param e, R.cont e⟩ : C(I, X)) :=
      funext fun t ↦ congrArg π (hme e t).symm
    rw [this]
    exact funWeight_of_continuous ζ c _
  have hwL : ∀ l, (funWeight ζ c fun t ↦ π (C.2 (.inr (.inr (l, t))))) = wL l := by
    intro l
    have : (fun t ↦ π (C.2 (.inr (.inr (l, t))))) = (Γ (.inr (R.loop l)) : C(I, X)) :=
      funext fun t ↦ congrArg π (hml l t).symm
    rw [this]
    exact funWeight_of_continuous ζ c _
  have hcell : ∀ a : D.E ⊕ D.L, curveWeight ζ c (Γ a) =
      (∏ e ∈ Finset.univ.filter (fun e ↦ R.strand e = a), wE e) *
        ∏ l ∈ Finset.univ.filter (fun l ↦ (.inr (R.loop l) : D.E ⊕ D.L) = a), wL l := by
    intro a
    by_cases ha : ∃ l, a = .inr (R.loop l)
    · obtain ⟨l₀, rfl⟩ := ha
      have h1 : Finset.univ.filter (fun e ↦ R.strand e = .inr (R.loop l₀)) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun e _ ↦ R.strand_ne e l₀
      have h2 : Finset.univ.filter
          (fun l ↦ (.inr (R.loop l) : D.E ⊕ D.L) = .inr (R.loop l₀)) = {l₀} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ R.loop_injective (Sum.inr_injective h), fun h ↦ h ▸ rfl⟩
      rw [h1, h2, Finset.prod_empty, one_mul, Finset.prod_singleton]
    · have ha' : ∀ l, a ≠ .inr (R.loop l) := fun l hl ↦ ha ⟨l, hl⟩
      have h2 : Finset.univ.filter (fun l ↦ (.inr (R.loop l) : D.E ⊕ D.L) = a) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun l _ hl ↦ ha ⟨l, hl.symm⟩
      rw [h2, Finset.prod_empty, mul_one]
      have hP := R.prod_fibre a ha' (potential ζ c (Γ a))
      rw [potential_zero, potential_one, inv_one, one_mul] at hP
      rw [← hP]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hea : R.strand e = a := (Finset.mem_filter.1 he).2
      have := potential_mul_curveWeight_comp ζ c (Γ a) ⟨R.param e, R.cont e⟩
      rw [inv_mul_eq_iff_eq_mul]
      change _ = potential ζ c (Γ a) (R.param e 0) *
        curveWeight ζ c ((Γ (R.strand e)).comp ⟨R.param e, R.cont e⟩)
      rw [hea]
      exact this.symm
  rw [CellMap.weight_ofMap]
  unfold CellMap.weight
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, Finset.prod_congr rfl fun e _ ↦ hwE e,
    Finset.prod_congr rfl fun l _ ↦ hwL l]
  have hsum : (∏ e : D.E, curveWeight ζ c (cellCurve π m (.inl e))) *
      ∏ l : D.L, curveWeight ζ c (cellCurve π m (.inr l)) =
        ∏ a : D.E ⊕ D.L, curveWeight ζ c (Γ a) :=
    (Fintype.prod_sum_type fun a ↦ curveWeight ζ c (Γ a)).symm
  rw [hsum, Finset.prod_congr rfl fun a _ ↦ hcell a, Finset.prod_mul_distrib,
    Finset.prod_fiberwise, Finset.prod_fiberwise]

/-- The weight is unchanged by a regluing in which every edge that begins at a removed vertex
continues an edge and every edge that ends at a removed vertex is continued by an edge. -/
theorem CellMap.weight_of_isRegluing {Y : Type u} [TopologicalSpace Y] (π : C(Y, X))
    {C : CellMap Y} {del : Set C.1.V} {J : C.1.E → C.1.E → Prop} {D : SikoraGraph}
    {m : C(D.Realization, Y)} (h : C.IsRegluing del J D m)
    (H1 : ∀ e, C.1.src e ∈ del → ∃ e', J e' e) (H2 : ∀ e, C.1.tgt e ∈ del → ∃ e', J e e') :
    (ofMap D m).weight ζ c π = C.weight ζ c π := by
  obtain ⟨vert, strand, param, loop, hparam, hloop, hsl, hcover, hinj, heqv, hJ, hsrc, htgt, -,
    hme, hml⟩ := h
  exact CellMap.weight_of_regluing ζ c π (⟨vert, strand, param, loop, fun e ↦ (hparam e).1,
    fun e ↦ (hparam e).2, hloop, hsl, hcover, hinj, heqv, hJ, hsrc, htgt, H1, H2⟩ :
      Regluing C.1 D del J) hme hml

end CellWeight

section Valence

/-- In a graph whose inner vertices are `n`-valent sources or sinks, a function on the vertices
with values of order dividing `n` that is `1` at the two ends has product `1` over the
beginnings of the edges and over the ends of the edges. -/
theorem SikoraGraph.IsGnPrime.prod_vertex_eq_one {D : SikoraGraph} {n : ℕ} {s t : D.V}
    (hD : D.IsGnPrime n s t) {G : Type*} [CommGroup G] [Fintype D.E] (T : D.V → G)
    (hs : T s = 1) (ht : T t = 1) (hT : ∀ v, T v ^ n = 1) :
    ∏ e, T (D.src e) = 1 ∧ ∏ e, T (D.tgt e) = 1 := by
  classical
  have := Fintype.ofFinite D.V
  have key : ∀ (end_ : D.E → D.V), (∀ v, v ≠ s → v ≠ t →
      Set.ncard {e | end_ e = v} = n ∨ ∀ e, end_ e ≠ v) → ∏ e, T (end_ e) = 1 := by
    intro end_ h
    rw [← Finset.prod_fiberwise Finset.univ end_ fun e ↦ T (end_ e)]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [Finset.prod_congr rfl (g := fun _ ↦ T v) fun e he ↦
      congrArg T (Finset.mem_filter.1 he).2, Finset.prod_const]
    by_cases hvs : v = s
    · rw [hvs, hs, one_pow]
    by_cases hvt : v = t
    · rw [hvt, ht, one_pow]
    rcases h v hvs hvt with h | h
    · have hc : (Finset.univ.filter fun e ↦ end_ e = v).card = n := by
        rw [← h, ← Set.ncard_coe_finset]
        congr 1
        ext e
        simp
      rw [hc, hT]
    · have hc : (Finset.univ.filter fun e ↦ end_ e = v) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun e _ ↦ h e
      rw [hc, Finset.card_empty, pow_zero]
  refine ⟨key D.src fun v hvs hvt ↦ ?_, key D.tgt fun v hvs hvt ↦ ?_⟩
  · rcases hD.other v hvs hvt with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  · rcases hD.other v hvs hvt with h | h
    · exact Or.inr h.2
    · exact Or.inl h.1

end Valence

section Twist

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ} {G : Type v} [CommGroup G]
  (ζ : FundamentalGroup X x₀ →* G) (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

namespace RelGraphRep

/-- The weight of a relative graph in `X × [0, 1]` for a character `ζ` of the fundamental group
of `X`: the product of the weights of the curves in `X` along its edges and loops. -/
def weight (f : RelGraphRep X x₀ n) : G :=
  (ofMap f.graph f.map).weight ζ c (ContinuousMap.fst : C(X × I, X))

/-- The weight of a relative graph as the product of the weights of the curves along its edges
and loops. -/
theorem weight_eq (f : RelGraphRep X x₀ n) :
    f.weight ζ c = (∏ᶠ e : f.graph.E, curveWeight ζ c (cellCurve .fst f.map (.inl e))) *
      ∏ᶠ l : f.graph.L, curveWeight ζ c (cellCurve .fst f.map (.inr l)) :=
  CellMap.weight_ofMap ζ c _ _ _

variable {ζ} in
/-- **The weight depends only on the class of the relative graph**, for a character whose values
have order dividing `n`. -/
theorem weight_eq_of_homotopicRel (hζ : ∀ γ, ζ γ ^ n = 1) {f g : RelGraphRep X x₀ n}
    (φ : Iso f.graph g.graph)
    (H : (g.map.comp φ.realize).HomotopicRel f.map {f.graph.vertex f.s, f.graph.vertex f.t}) :
    f.weight ζ c = g.weight ζ c := by
  classical
  obtain ⟨H⟩ := H
  have := Fintype.ofFinite f.graph.E
  have := Fintype.ofFinite f.graph.L
  let D := f.graph
  let π : C(X × I, X) := ContinuousMap.fst
  let m₀ : C(D.Realization, X × I) := g.map.comp φ.realize
  -- the track of a point of the graph during the homotopy
  let track : D.Realization → C(I, X) := fun x ↦
    ⟨fun r ↦ (H (r, x)).1, continuous_fst.comp (H.continuous.comp (by fun_prop))⟩
  let K : D.E ⊕ D.L → C(I × I, X) := fun a ↦
    ⟨fun p ↦ (H (p.1, D.cellPoint a p.2)).1, continuous_fst.comp (H.continuous.comp
      (continuous_fst.prodMk ((continuous_cellPoint a).comp continuous_snd)))⟩
  have hsq : ∀ a, curveWeight ζ c (cellCurve π m₀ a) * curveWeight ζ c (track (D.cellPoint a 1)) =
      curveWeight ζ c (track (D.cellPoint a 0)) * curveWeight ζ c (cellCurve π f.map a) := by
    intro a
    have h := curveWeight_square ζ c (K a)
    have e1 : (K a).comp (ContinuousMap.prodMk (ContinuousMap.const I 0) (ContinuousMap.id I)) =
        cellCurve π m₀ a := ContinuousMap.ext fun r ↦ congrArg Prod.fst (H.apply_zero _)
    have e2 : (K a).comp (ContinuousMap.prodMk (ContinuousMap.const I 1) (ContinuousMap.id I)) =
        cellCurve π f.map a := ContinuousMap.ext fun r ↦ congrArg Prod.fst (H.apply_one _)
    rw [e1, e2] at h
    exact h
  have hV : ∀ v, curveWeight ζ c (track (D.vertex v)) ^ n = 1 := fun v ↦ hζ _
  have hconst : ∀ x ∈ ({f.graph.vertex f.s, f.graph.vertex f.t} : Set D.Realization),
      curveWeight ζ c (track x) = 1 := by
    intro x hx
    have : track x = ContinuousMap.const I (m₀ x).1 :=
      ContinuousMap.ext fun r ↦ congrArg Prod.fst (H.eq_fst r hx)
    rw [this, curveWeight_const]
  obtain ⟨hsrc, htgt⟩ := f.isGnPrime.prod_vertex_eq_one
    (fun v ↦ curveWeight ζ c (track (D.vertex v))) (hconst _ (Or.inl rfl))
    (hconst _ (Or.inr rfl)) hV
  have hE : ∏ e : D.E, curveWeight ζ c (cellCurve π m₀ (.inl e)) =
      ∏ e : D.E, curveWeight ζ c (cellCurve π f.map (.inl e)) := by
    have h1 : (∏ e : D.E, curveWeight ζ c (cellCurve π m₀ (.inl e))) *
        ∏ e : D.E, curveWeight ζ c (track (D.vertex (D.tgt e))) =
        (∏ e : D.E, curveWeight ζ c (track (D.vertex (D.src e)))) *
          ∏ e : D.E, curveWeight ζ c (cellCurve π f.map (.inl e)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have h := hsq (.inl e)
      have e0 : D.cellPoint (.inl e) 0 = D.vertex (D.src e) := Quot.sound (Glue.src e)
      have e1 : D.cellPoint (.inl e) 1 = D.vertex (D.tgt e) := Quot.sound (Glue.tgt e)
      rw [e0, e1] at h
      exact h
    rw [hsrc, htgt, mul_one, one_mul] at h1
    exact h1
  have hL : ∀ l : D.L, curveWeight ζ c (cellCurve π m₀ (.inr l)) =
      curveWeight ζ c (cellCurve π f.map (.inr l)) := by
    intro l
    have h := hsq (.inr l)
    have e0 : D.cellPoint (.inr l) 0 = D.cellPoint (.inr l) 1 := Quot.sound (Glue.loop l)
    rw [e0, mul_comm] at h
    exact mul_left_cancel h
  have hg : g.weight ζ c = (∏ e : D.E, curveWeight ζ c (cellCurve π m₀ (.inl e))) *
      ∏ l : D.L, curveWeight ζ c (cellCurve π m₀ (.inr l)) := by
    rw [weight_eq, ← finprod_comp_equiv φ.E, ← finprod_comp_equiv φ.L,
      finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    rfl
  rw [hg, weight_eq, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, hE,
    Finset.prod_congr rfl fun l _ ↦ hL l]

end RelGraphRep

/-- A finite product over a disjoint sum of two types is the product of the two products. -/
theorem finprod_sum_type {A B : Type*} [Finite A] [Finite B] (F : A ⊕ B → G) :
    ∏ᶠ x, F x = (∏ᶠ a, F (.inl a)) * ∏ᶠ b, F (.inr b) := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    Fintype.prod_sum_type]

namespace RelGraphRep

/-- **The weight is multiplicative for the stacking product**. -/
theorem weight_of_isStackingOf {f g h : RelGraphRep X x₀ n} (hst : IsStackingOf f g h) :
    h.weight ζ c = f.weight ζ c * g.weight ζ c := by
  classical
  have H1 : ∀ e : f.graph.E ⊕ g.graph.E, Sum.map f.graph.src g.graph.src e ∈
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) →
      ∃ e', Sum.map f.graph.tgt g.graph.tgt e' = .inl f.t ∧
        Sum.map f.graph.src g.graph.src e = .inr g.s := by
    rintro (e | e) (he | he)
    · exact absurd (Sum.inl_injective he) (f.isGnPrime.sink.2 e)
    · exact absurd he Sum.inl_ne_inr
    · exact absurd he Sum.inr_ne_inl
    · exact ⟨.inl f.lastEdge, congrArg Sum.inl f.tgt_lastEdge, he⟩
  have H2 : ∀ e : f.graph.E ⊕ g.graph.E, Sum.map f.graph.tgt g.graph.tgt e ∈
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) →
      ∃ e', Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
        Sum.map f.graph.src g.graph.src e' = .inr g.s := by
    rintro (e | e) (he | he)
    · exact ⟨.inr g.firstEdge, he, congrArg Sum.inr g.src_firstEdge⟩
    · exact absurd he Sum.inl_ne_inr
    · exact absurd he Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective he) (g.isGnPrime.source.2 e)
  refine (CellMap.weight_of_isRegluing ζ c ContinuousMap.fst hst H1 H2).trans ?_
  rw [weight_eq, weight_eq, mul_mul_mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (finprod_sum_type (A := f.graph.E) (B := g.graph.E) _).trans (congrArg₂ (· * ·)
      (finprod_congr fun e ↦ ?_) (finprod_congr fun e ↦ ?_))
    · exact funWeight_of_continuous ζ c (cellCurve .fst f.map (.inl e))
    · exact funWeight_of_continuous ζ c (cellCurve .fst g.map (.inl e))
  · refine (finprod_sum_type (A := f.graph.L) (B := g.graph.L) _).trans (congrArg₂ (· * ·)
      (finprod_congr fun l ↦ ?_) (finprod_congr fun l ↦ ?_))
    · exact funWeight_of_continuous ζ c (cellCurve .fst f.map (.inr l))
    · exact funWeight_of_continuous ζ c (cellCurve .fst g.map (.inr l))

end RelGraphRep

/-- **The graphs of a family of skein related relative graphs have the weight of its base**. -/
theorem RelSkeinFamily.weight_term (F : RelSkeinFamily X x₀ n) (τ : Equiv.Perm (Fin n)) :
    (F.term τ).weight ζ c = F.base.weight ζ c := by
  obtain ⟨R, -, hme, hml⟩ := F.exists_regluing τ
  exact CellMap.weight_of_regluing ζ c ContinuousMap.fst R hme hml

variable {ζ} in
/-- The weight of a class of relative graphs, for a character whose values have order dividing
`n`. -/
def RelGraphIn.weight (hζ : ∀ γ, ζ γ ^ n = 1) (a : RelGraphIn X x₀ n) : G :=
  Quot.lift (fun f : RelGraphRep X x₀ n ↦ f.weight ζ c)
    (fun _ _ ⟨φ, H⟩ ↦ RelGraphRep.weight_eq_of_homotopicRel c hζ φ H) a

variable {ζ} in
/-- The weight of the single edge along a loop is the value of the character at the loop. -/
theorem RelGraphIn.weight_edgeGraph (hζ : ∀ γ, ζ γ ^ n = 1) (γ : FundamentalGroup.Concat X x₀) :
    RelGraphIn.weight c hζ (edgeGraph n γ) = ζ γ.unop := by
  let p := Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ.unop)
  have hp : Path.Homotopic.Quotient.mk p = FundamentalGroup.toPath γ.unop := Quotient.out_eq _
  change (∏ᶠ e : Unit, funWeight ζ c fun t ↦ p t) * (∏ᶠ l : Empty, _) = _
  rw [finprod_unique, finprod_of_isEmpty, mul_one]
  refine (funWeight_of_continuous ζ c p.toContinuousMap).trans ?_
  rw [curveWeight_of_path, hp, pathWeight_toPath]

variable {ζ} in
/-- The weight of the single edge with a loop is the value of the character at the loop. -/
theorem RelGraphIn.weight_edgeLoopGraph (hζ : ∀ γ, ζ γ ^ n = 1)
    (γ : FundamentalGroup.Concat X x₀) :
    RelGraphIn.weight c hζ (edgeLoopGraph n γ) = ζ γ.unop := by
  let p := Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ.unop)
  have hp : Path.Homotopic.Quotient.mk p = FundamentalGroup.toPath γ.unop := Quotient.out_eq _
  change (∏ᶠ e : Unit, funWeight ζ c fun _ ↦ x₀) * (∏ᶠ l : Unit, funWeight ζ c fun t ↦ p t) = _
  rw [finprod_unique, finprod_unique]
  have h1 : funWeight ζ c (fun _ : I ↦ x₀) = 1 :=
    (funWeight_of_continuous ζ c (ContinuousMap.const I x₀)).trans (curveWeight_const ζ c x₀)
  rw [h1, one_mul]
  refine (funWeight_of_continuous ζ c p.toContinuousMap).trans ?_
  rw [curveWeight_of_path, hp, pathWeight_toPath]

end Twist

section ScalarEvaluation

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ} (R : Type v) [CommRing R]
  {ζ : FundamentalGroup X x₀ →* Rˣ} (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)
  (hζ : ∀ γ, ζ γ ^ n = 1)

/-- The tensor evaluation of a class of relative graphs at the scalar representation `γ ↦ ζ γ`:
the evaluation with trivial holonomy times the weight of the class. -/
def RelGraphIn.scalarMatrix (a : RelGraphIn X x₀ n) : Matrix (Fin n) (Fin n) R :=
  ((RelGraphIn.weight c hζ a : Rˣ) : R) • a.stateMatrix R

/-- The evaluation at a scalar representation is multiplicative for the stacking product. -/
theorem RelGraphIn.scalarMatrix_of_isStackingOf {f g h : RelGraphRep X x₀ n}
    (hst : IsStackingOf f g h) :
    RelGraphIn.scalarMatrix R c hζ (Quot.mk _ h) =
      RelGraphIn.scalarMatrix R c hζ (Quot.mk _ f) *
        RelGraphIn.scalarMatrix R c hζ (Quot.mk _ g) := by
  unfold RelGraphIn.scalarMatrix
  rw [RelGraphIn.stateMatrix_of_isStackingOf R hst, smul_mul_smul_comm, ← Units.val_mul]
  exact congrArg (fun u : Rˣ ↦ (u : R) • _) (RelGraphRep.weight_of_isStackingOf ζ c hst)

/-- The evaluation at a scalar representation satisfies the skein relations. -/
theorem RelGraphIn.scalarMatrix_of_relSkeinFamily (F : RelSkeinFamily X x₀ n) :
    RelGraphIn.scalarMatrix R c hζ (Quot.mk _ F.base) = ∑ τ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign τ : ℤ) • RelGraphIn.scalarMatrix R c hζ (Quot.mk _ (F.term τ)) := by
  unfold RelGraphIn.scalarMatrix
  rw [RelGraphIn.stateMatrix_of_relSkeinFamily R F, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [smul_comm]
  exact congrArg (fun u : Rˣ ↦ (Equiv.Perm.sign τ : ℤ) • ((u : R) • _))
    (RelSkeinFamily.weight_term ζ c F τ).symm

/-- The evaluation at a scalar representation of the single edge along a loop `γ` is `ζ γ` times
the identity matrix. -/
theorem RelGraphIn.scalarMatrix_edgeGraph (γ : FundamentalGroup.Concat X x₀) :
    RelGraphIn.scalarMatrix R c hζ (edgeGraph n γ) =
      ((ζ γ.unop : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  unfold RelGraphIn.scalarMatrix
  rw [RelGraphIn.weight_edgeGraph, RelGraphIn.stateMatrix_edgeGraph]

/-- The evaluation at a scalar representation of the single edge with a loop along `γ` is `ζ γ`
times `n`. -/
theorem RelGraphIn.scalarMatrix_edgeLoopGraph (γ : FundamentalGroup.Concat X x₀) :
    RelGraphIn.scalarMatrix R c hζ (edgeLoopGraph n γ) =
      ((ζ γ.unop : Rˣ) : R) • (n : Matrix (Fin n) (Fin n) R) := by
  unfold RelGraphIn.scalarMatrix
  rw [RelGraphIn.weight_edgeLoopGraph, RelGraphIn.stateMatrix_edgeLoopGraph]

/-- The tensor evaluation at a scalar representation as an algebra map from the relative graph
algebra to the matrices of size `n`. -/
def scalarStateHom : RelGraphAlgebra X R n x₀ →ₐ[R] Matrix (Fin n) (Fin n) R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a : RelGraphIn X x₀ n ↦ a.scalarMatrix R c hζ, by
    have hι : ∀ a : RelGraphIn X x₀ n,
        FreeAlgebra.lift R (fun a : RelGraphIn X x₀ n ↦ a.scalarMatrix R c hζ)
          (FreeAlgebra.ι R a) = a.scalarMatrix R c hζ := fun a ↦ FreeAlgebra.lift_ι_apply _ _
    rintro p q (⟨f, g, h, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hι _).trans ((RelGraphIn.scalarMatrix_of_isStackingOf R c hζ hst).trans
        ((congrArg₂ (· * ·) (hι _) (hι _)).symm.trans (map_mul (FreeAlgebra.lift R _) _ _).symm))
    · refine (hι _).trans ((RelGraphIn.scalarMatrix_edgeGraph R c hζ 1).trans ?_)
      rw [MulOpposite.unop_one, map_one, Units.val_one, one_smul]
      exact (map_one (FreeAlgebra.lift R _)).symm⟩

/-- The value of the evaluation at a scalar representation at the class of a relative graph in
the relative graph algebra. -/
theorem scalarStateHom_of (a : RelGraphIn X x₀ n) :
    scalarStateHom R c hζ (RelGraphAlgebra.of X R n x₀ a) = a.scalarMatrix R c hζ := by
  rw [scalarStateHom, RelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The tensor evaluation at a scalar representation as an algebra map from the relative skein
algebra to the matrices of size `n`. -/
def scalarStateEval : RelGraphSkeinAlgebra X R n x₀ →ₐ[R] Matrix (Fin n) (Fin n) R :=
  RingQuot.liftAlgHom R ⟨scalarStateHom R c hζ, by
    rintro p q (⟨F, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (scalarStateHom_of R c hζ _).trans ((RelGraphIn.scalarMatrix_of_relSkeinFamily R c hζ
        F).trans ((Finset.sum_congr rfl fun τ _ ↦ ((map_zsmul (scalarStateHom R c hζ) _ _).trans
          (congrArg _ (scalarStateHom_of R c hζ _))).symm).trans
            (map_sum (scalarStateHom R c hζ) _ _).symm))
    · refine (scalarStateHom_of R c hζ _).trans
        ((RelGraphIn.scalarMatrix_edgeLoopGraph R c hζ 1).trans ?_)
      rw [MulOpposite.unop_one, map_one, Units.val_one, one_smul]
      exact (map_natCast (scalarStateHom R c hζ) n).symm⟩

/-- The value of the evaluation at a scalar representation at the class of a relative graph in
the relative skein algebra. -/
theorem scalarStateEval_of (a : RelGraphIn X x₀ n) :
    scalarStateEval R c hζ (RelGraphSkeinAlgebra.of X R n x₀ a) = a.scalarMatrix R c hζ := by
  rw [scalarStateEval, RelGraphSkeinAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply,
    scalarStateHom_of]

end ScalarEvaluation

/-- **The relative skein algebra of a path connected space has an evaluation at every scalar
representation**: for a character `ζ` of the fundamental group with values `n`-th roots of `1`,
an algebra map to the matrices of size `n` that sends the edge `E_γ` to `ζ γ` times the identity
matrix and the edge with a loop `EL_γ` to `ζ γ` times `n`, the trace of the scalar matrix
`ζ γ`. -/
theorem exists_relGraphSkeinAlgebra_scalarEval {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (R : Type v) [CommRing R] (n : ℕ) (x₀ : X)
    (ζ : FundamentalGroup X x₀ →* Rˣ) (hζ : ∀ γ, ζ γ ^ n = 1) :
    ∃ φ : RelGraphSkeinAlgebra X R n x₀ →ₐ[R] Matrix (Fin n) (Fin n) R,
      (∀ γ : FundamentalGroup.Concat X x₀,
        φ (RelGraphSkeinAlgebra.of X R n x₀ (edgeGraph n γ)) =
          ((ζ γ.unop : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R)) ∧
      ∀ γ : FundamentalGroup.Concat X x₀,
        φ (RelGraphSkeinAlgebra.of X R n x₀ (edgeLoopGraph n γ)) =
          ((ζ γ.unop : Rˣ) : R) • (n : Matrix (Fin n) (Fin n) R) :=
  let c : ∀ x : X, Path.Homotopic.Quotient x₀ x := fun x ↦
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  ⟨scalarStateEval R c hζ,
    fun γ ↦ (scalarStateEval_of R c hζ _).trans (RelGraphIn.scalarMatrix_edgeGraph R c hζ γ),
    fun γ ↦ (scalarStateEval_of R c hζ _).trans (RelGraphIn.scalarMatrix_edgeLoopGraph R c hζ γ)⟩

end Skein

end
