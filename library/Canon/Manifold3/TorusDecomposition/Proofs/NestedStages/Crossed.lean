import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Crossed stages

A stage is crossed if a path between two components of the next edge runs in the stage outside
the next stage.  The next stage then carries a map to the circle that turns once along such a path
closed up inside it, and the parities of the turns of these maps along the segments of the mesh
are independent: a product of them with all parities even has a square root on the mesh, but on
the last stage of the product only the last map turns.  So there are no more crossed stages than
segments in the mesh.

## Main results

* `NormalSurfaces.TorusFiniteness.ncard_crossed_le`
-/

noncomputable section

open Set Filter Topology Geometry Canon.Chartwise
open scoped Manifold ContDiff Real

namespace NormalSurfaces.TorusFiniteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Parity of turns along a segment -/

/-- Square roots on a connected set that agree at a point agree. -/
private theorem eqOn_of_sq_eq {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsPreconnected C)
    {u v : X → Circle} (hu : ContinuousOn u C) (hv : ContinuousOn v C)
    (hsq : ∀ x ∈ C, u x ^ 2 = v x ^ 2) {a : X} (ha : a ∈ C) (hua : u a = v a) : EqOn u v C :=
  fun x hx => Circle.coe_injective <| hC.eq_of_sq_eq
    (f := fun y => (u y : ℂ)) (g := fun y => (v y : ℂ))
    (continuous_subtype_val.comp_continuousOn hu) (continuous_subtype_val.comp_continuousOn hv)
    (fun y hy => by simpa using congrArg (fun z : Circle => (z : ℂ)) (hsq y hy))
    (fun {y} _ => Circle.coe_ne_zero _) ha (congrArg _ hua) hx

private theorem exp_sum {ι : Type*} (J : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ j ∈ J, f j) = ∏ j ∈ J, Circle.exp (f j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

/-- On a convex set a map to the circle has a square root with any given value at a point. -/
private theorem exists_sqrt {C : Set E} (hC : Convex ℝ C) {G : E → Circle}
    (hG : ContinuousOn G C) {v : E} (hv : v ∈ C) (hv1 : G v = 1) :
    ∃ r : E → Circle, ContinuousOn r C ∧ (∀ x ∈ C, r x ^ 2 = G x) ∧ r v = 1 := by
  classical
  have : ContractibleSpace C := hC.contractibleSpace ⟨v, hv⟩
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hG.domRestrict⟩ ⟨v, hv⟩ 0 (by simp [hv1])
  have h2 : ∀ t : ℝ, Circle.exp (t / 2) ^ 2 = Circle.exp t := fun t => by
    rw [pow_two, ← Circle.exp_add, add_halves]
  refine ⟨fun x => if hx : x ∈ C then Circle.exp ((F ⟨x, hx⟩ - F ⟨v, hv⟩) / 2) else 1, ?_,
    fun x hx => ?_, by simp [hv]⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (Circle.exp.continuous.comp
      ((F.continuous.sub (continuous_const (y := F ⟨v, hv⟩))).div_const 2)).congr
      fun x => by simp [x.2]
  · simp only [dif_pos hx]
    rw [h2, Circle.exp_sub, show Circle.exp (F ⟨x, hx⟩) = G x from congrFun hF ⟨x, hx⟩,
      show Circle.exp (F ⟨v, hv⟩) = G v from congrFun hF ⟨v, hv⟩, hv1, div_one]

open Classical in
/-- Zero if a map to the circle has on the hull of `s` a square root that is one on `s`. -/
private def turnParity (G : E → Circle) (s : Finset E) : ZMod 2 :=
  if ∃ r : E → Circle, ContinuousOn r (convexHull ℝ (s : Set E)) ∧
      (∀ x ∈ convexHull ℝ (s : Set E), r x ^ 2 = G x) ∧ ∀ v ∈ s, r v = 1 then 0 else 1

private theorem turnParity_one (s : Finset E) : turnParity (fun _ => 1) s = 0 := by
  classical
  exact if_pos ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pow 2, fun _ _ => rfl⟩

open Classical in
/-- The parity is read off at the other end of a segment from a root that is one at one end. -/
private theorem turnParity_eq {G : E → Circle} {s : Finset E} {p q : E} (hp : p ∈ s)
    (hs : ∀ v ∈ s, v = p ∨ v = q) (hq : q ∈ s) {r : E → Circle}
    (hr : ContinuousOn r (convexHull ℝ (s : Set E)))
    (hsq : ∀ x ∈ convexHull ℝ (s : Set E), r x ^ 2 = G x) (hrp : r p = 1) :
    turnParity G s = if r q = 1 then 0 else 1 := by
  classical
  by_cases h : r q = 1
  · rw [if_pos h]
    exact if_pos ⟨r, hr, hsq, fun v hv => (hs v hv).elim (· ▸ hrp) (· ▸ h)⟩
  · rw [if_neg h]
    refine if_neg fun ⟨r', hr', hsq', hone⟩ => h ?_
    rw [eqOn_of_sq_eq (convex_convexHull ℝ _).isPreconnected hr hr'
      (fun x hx => by rw [hsq x hx, hsq' x hx]) (subset_convexHull ℝ _ hp)
      (hrp.trans (hone p hp).symm) (subset_convexHull ℝ _ hq)]
    exact hone q hq

/-- The parity is additive on maps that are one at the ends. -/
private theorem turnParity_mul {G G' : E → Circle} {s : Finset E} (h2 : s.card = 2)
    (hG : ContinuousOn G (convexHull ℝ (s : Set E)))
    (hG' : ContinuousOn G' (convexHull ℝ (s : Set E)))
    (h1 : ∀ v ∈ s, G v = 1) (h1' : ∀ v ∈ s, G' v = 1) :
    turnParity (fun x => G x * G' x) s = turnParity G s + turnParity G' s := by
  classical
  obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1 h2
  have hp : p ∈ ({p, q} : Finset E) := by simp
  have hq : q ∈ ({p, q} : Finset E) := by simp
  have hs : ∀ v ∈ ({p, q} : Finset E), v = p ∨ v = q := fun v hv => by simpa using hv
  have hqC : q ∈ convexHull ℝ ((({p, q} : Finset E)) : Set E) := subset_convexHull ℝ _ hq
  have hC := convex_convexHull ℝ (({p, q} : Finset E) : Set E)
  obtain ⟨r, hr, hsq, hrp⟩ := exists_sqrt hC hG (subset_convexHull ℝ _ hp) (h1 p hp)
  obtain ⟨r', hr', hsq', hrp'⟩ := exists_sqrt hC hG' (subset_convexHull ℝ _ hp) (h1' p hp)
  rw [turnParity_eq hp hs hq hr hsq hrp, turnParity_eq hp hs hq hr' hsq' hrp',
    turnParity_eq hp hs hq (r := fun x => r x * r' x) (hr.mul hr')
      (fun x hx => by rw [mul_pow, hsq x hx, hsq' x hx]) (by rw [hrp, hrp', one_mul])]
  by_cases ha : r q = 1
  · simp [ha]
  by_cases hb : r' q = 1
  · simp [hb]
  have hneg : ∀ z : Circle, z ^ 2 = 1 → z ≠ 1 → (z : ℂ) = -1 := fun z hz hne =>
    (sq_eq_one_iff.1 (by simpa using congrArg (fun w : Circle => (w : ℂ)) hz)).resolve_left
      fun h => hne (Circle.coe_injective (by simpa using h))
  have hab : r q * r' q = 1 := Circle.coe_injective <| by
    simp [hneg _ ((hsq q hqC).trans (h1 q hq)) ha, hneg _ ((hsq' q hqC).trans (h1' q hq)) hb]
  rw [if_neg ha, if_neg hb, if_pos hab, CharTwo.add_self_eq_zero]

private theorem turnParity_prod {ι : Type*} (J : Finset ι) {G : ι → E → Circle} {s : Finset E}
    (h2 : s.card = 2) (hG : ∀ j ∈ J, ContinuousOn (G j) (convexHull ℝ (s : Set E)))
    (h1 : ∀ j ∈ J, ∀ v ∈ s, G j v = 1) :
    turnParity (fun x => ∏ j ∈ J, G j x) s = ∑ j ∈ J, turnParity (G j) s := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using turnParity_one s
  | insert a J ha ih =>
    simp only [Finset.forall_mem_insert] at hG h1
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [turnParity_mul h2 hG.1 (continuousOn_finsetProd J hG.2) h1.1
      (fun v hv => Finset.prod_eq_one fun j hj => h1.2 j hj v hv), ih hG.2 h1.2]

/-- A map to the circle, one at the vertices, with even turns on all segments has a square root
on the space of a finite complex. -/
private theorem exists_sqrt_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {G : E → Circle}
    (hG : ContinuousOn G K.space) (h1 : ∀ s ∈ K.faces, ∀ v ∈ s, G v = 1)
    (heven : ∀ s ∈ K.faces, s.card = 2 → turnParity G s = 0) :
    ∃ R : E → Circle, ContinuousOn R K.space ∧ ∀ x ∈ K.space, R x ^ 2 = G x := by
  classical
  have hroot : ∀ s ∈ K.faces, ∃ r : E → Circle, ContinuousOn r (convexHull ℝ (s : Set E)) ∧
      (∀ x ∈ convexHull ℝ (s : Set E), r x ^ 2 = G x) ∧ ∀ v ∈ s, r v = 1 := by
    intro s hs
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨r, hr, hsq, hrv⟩ := exists_sqrt (convex_convexHull ℝ (s : Set E))
      (hG.mono (K.convexHull_subset_space hs)) (subset_convexHull ℝ _ hv) (h1 s hs v hv)
    refine ⟨r, hr, hsq, fun w hw => ?_⟩
    rcases eq_or_ne w v with rfl | hne
    · exact hrv
    have hvws : ({v, w} : Finset E) ⊆ s := by simp [Finset.insert_subset_iff, hv, hw]
    have hvwK : {v, w} ∈ K.faces := K.down_closed hs hvws (by simp)
    obtain ⟨r', hr', hsq', hone⟩ : ∃ r' : E → Circle,
        ContinuousOn r' (convexHull ℝ (({v, w} : Finset E) : Set E)) ∧
        (∀ x ∈ convexHull ℝ (({v, w} : Finset E) : Set E), r' x ^ 2 = G x) ∧
        ∀ u ∈ ({v, w} : Finset E), r' u = 1 := by
      by_contra h
      exact one_ne_zero ((if_neg h).symm.trans
        (heven _ hvwK (Finset.card_pair hne.symm)) : (1 : ZMod 2) = 0)
    have hsub : convexHull ℝ (({v, w} : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) :=
      convexHull_mono (Finset.coe_subset.2 hvws)
    rw [eqOn_of_sq_eq (convex_convexHull ℝ _).isPreconnected (hr.mono hsub) hr'
      (fun x hx => by rw [hsq x (hsub hx), hsq' x hx])
      (subset_convexHull ℝ _ (show v ∈ ({v, w} : Finset E) by simp))
      (hrv.trans (hone v (by simp)).symm)
      (subset_convexHull ℝ _ (show w ∈ ({v, w} : Finset E) by simp))]
    exact hone w (by simp)
  choose! r hr hsq hone using hroot
  have hagree : ∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      x ∈ convexHull ℝ (t : Set E) → r s x = r t x := by
    intro s hs t ht x hxs hxt
    have hx : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
    obtain ⟨v, hv⟩ : (s ∩ t).Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨x, hx⟩
    have hs' : convexHull ℝ ((s ∩ t : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) :=
      convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left)
    have ht' : convexHull ℝ ((s ∩ t : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) :=
      convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right)
    exact eqOn_of_sq_eq (convex_convexHull ℝ _).isPreconnected ((hr s hs).mono hs')
      ((hr t ht).mono ht') (fun y hy => by rw [hsq s hs y (hs' hy), hsq t ht y (ht' hy)])
      (subset_convexHull ℝ _ hv) ((hone s hs v (Finset.mem_inter.1 hv).1).trans
        (hone t ht v (Finset.mem_inter.1 hv).2).symm) hx
  have hS : ∀ x ∈ K.space, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) := fun x hx =>
    SimplicialComplex.mem_space_iff.1 hx
  choose! S hSK hxS using hS
  have heq : ∀ s ∈ K.faces, EqOn (fun x => r (S x) x) (r s) (convexHull ℝ (s : Set E)) :=
    fun s hs x hx => hagree _ (hSK x (K.convexHull_subset_space hs hx)) s hs x
      (hxS x (K.convexHull_subset_space hs hx)) hx
  refine ⟨fun x => r (S x) x, ?_, fun x hx => hsq _ (hSK x hx) x (hxS x hx)⟩
  have : Finite K.faces := hK.to_subtype
  have hsp : K.space = ⋃ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) := by
    ext x
    simp [SimplicialComplex.mem_space_iff]
  rw [hsp]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun s => ((s : Finset E).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
    fun s => (hr s s.2).congr (heq s s.2)

/-! ### The map of a crossed stage -/

variable {N : Type*} [TopologicalSpace N]

/-- Over a compact set of zeros, a point `b` off the component of `a` gives a map to the circle
that is one outside the side and at finitely many given points, with a lift on the side that
differs by a whole turn at `a` and `b`. -/
private theorem exists_turning_map [T2Space N] {k : N → ℝ} (hk : Continuous k)
    (hK : IsCompact {x | 0 ≤ k x}) {a b : N} (ha : k a = 0) (hb : k b = 0)
    (hab : b ∉ connectedComponentIn {x | k x = 0} a) {F : Set N} (hF : F.Finite) :
    ∃ (g : N → Circle) (θ : N → ℝ), Continuous g ∧ ContinuousOn θ {x | 0 ≤ k x} ∧
      (∀ x, k x ≤ 0 → g x = 1) ∧ (∀ x ∈ F, g x = 1) ∧
      (∀ x, 0 ≤ k x → Circle.exp (θ x) = g x) ∧ θ b = θ a + 2 * π := by
  classical
  set Z := {x | k x = 0}
  have hZ : IsCompact Z :=
    hK.of_isClosed_subset (isClosed_eq hk continuous_const) fun x hx => hx.ge
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ
  obtain ⟨C, hC, haC, hbC⟩ : ∃ C : Set Z, IsClopen C ∧ ⟨a, ha⟩ ∈ C ∧ ⟨b, hb⟩ ∉ C := by
    by_contra! h
    refine hab ?_
    rw [connectedComponentIn_eq_image (show a ∈ Z from ha)]
    refine ⟨⟨b, hb⟩, ?_, rfl⟩
    rw [connectedComponent_eq_iInter_isClopen]
    exact mem_iInter.2 fun C => h C.1 C.2.1 C.2.2
  have hA : IsCompact (Subtype.val '' C) := hC.1.isCompact.image continuous_subtype_val
  have hB : IsCompact (Subtype.val '' Cᶜ) :=
    hC.compl.1.isCompact.image continuous_subtype_val
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hA hB
    (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  have hfr : ∀ x ∈ frontier U, k x ≠ 0 := by
    intro x hx h0
    rw [hU.frontier_eq] at hx
    by_cases hxC : (⟨x, h0⟩ : Z) ∈ C
    · exact hx.2 (hAU ⟨_, hxC, rfl⟩)
    · exact (hUV.closure_left hV).notMem_of_mem_left hx.1 (hBV ⟨_, hxC, rfl⟩)
  have haU : a ∈ U := hAU ⟨_, haC, rfl⟩
  have hbU : b ∉ U := fun h => hUV.notMem_of_mem_left h (hBV ⟨_, hbC, rfl⟩)
  obtain ⟨ε, hε, hεM⟩ :
      ∃ ε > (0 : ℝ), ∀ x, x ∈ frontier U ∨ x ∈ F → 0 ≤ k x → k x = 0 ∨ ε ≤ k x := by
    set M := (frontier U ∩ {x | 0 ≤ k x}) ∪ {x ∈ F | 0 < k x}
    have hM : IsCompact M :=
      (hK.inter_left isClosed_frontier).union (hF.sep _).isCompact
    have hpos : ∀ x ∈ M, 0 < k x := fun x hx => hx.elim
      (fun h => lt_of_le_of_ne h.2 (hfr x h.1).symm) fun h => h.2
    have hin : ∀ x, x ∈ frontier U ∨ x ∈ F → 0 ≤ k x → k x ≠ 0 → x ∈ M := fun x hx h0 hne =>
      hx.elim (fun h => .inl ⟨h, h0⟩) fun h => .inr ⟨h, lt_of_le_of_ne h0 hne.symm⟩
    rcases M.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx h0 => .inl (by_contra fun h => (he ▸ hin x hx h0 h :))⟩
    obtain ⟨m, hm, hle⟩ := hM.exists_isMinOn hne hk.continuousOn
    exact ⟨k m, hpos m hm, fun x hx h0 => or_iff_not_imp_left.2 fun h => hle (hin x hx h0 h)⟩
  set c : N → ℝ := fun x => 2 * π * max 0 (min 1 (k x / ε)) with hcdef
  have hc : Continuous c := by fun_prop
  have hneg : ∀ x, k x ≤ 0 → c x = 0 := fun x hx => by
    simp [hcdef, max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg hx hε.le))]
  have htop : ∀ x, ε ≤ k x → c x = 2 * π := fun x hx => by
    simp [hcdef, min_eq_left ((one_le_div hε).2 hx)]
  have hval : ∀ x, x ∈ frontier U ∨ x ∈ F → Circle.exp (c x) = 1 := fun x hx => by
    rcases le_or_gt (k x) 0 with h0 | h0
    · rw [hneg x h0, Circle.exp_zero]
    · rw [htop x ((hεM x hx h0.le).resolve_left h0.ne'), Circle.exp_two_pi]
  refine ⟨U.piecewise (fun x => Circle.exp (c x)) fun _ => 1,
    U.piecewise (fun x => c x - 2 * π) fun _ => 0,
    Continuous.piecewise (fun x hx => hval x (.inl hx)) (Circle.exp.continuous.comp hc)
      continuous_const,
    ContinuousOn.piecewise (fun x hx => ?_) (hc.sub continuous_const).continuousOn
      continuousOn_const, fun x hx => ?_, fun x hx => ?_, fun x _ => ?_, ?_⟩
  · rw [htop x ((hεM x (.inl hx.2) hx.1).resolve_left (hfr x hx.2)), sub_self]
  · by_cases h : x ∈ U <;> simp [h, hneg x hx]
  · by_cases h : x ∈ U <;> simp [h, hval x (.inr hx)]
  · by_cases h : x ∈ U <;> simp [h]
  · simp [haU, hbU, hneg a ha.le]

/-! ### The count -/

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N} {h : ℕ → N → ℝ} {n : ℕ}
  {K : SimplicialComplex ℝ E} {φ : E → N}

/-- **Crossed stages.** Of nested stages in a mesh, those between whose next edge's components a
path runs outside the next stage are at most as many as the segments of the mesh. -/
theorem ncard_crossed_le [T2Space N] (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) :
    {j | 1 ≤ j ∧ j < n ∧ ∃ a b : N, h (j + 1) a = 0 ∧ h (j + 1) b = 0 ∧
        b ∉ connectedComponentIn {x | h (j + 1) x = 0} a ∧
        ∃ p : Path a b, ∀ t, 0 ≤ h j (p t) ∧ h (j + 1) (p t) ≤ 0}.ncard ≤
      {s | s ∈ K.faces ∧ s.card = 2}.ncard := by
  classical
  set X := {j | 1 ≤ j ∧ j < n ∧ ∃ a b : N, h (j + 1) a = 0 ∧ h (j + 1) b = 0 ∧
        b ∉ connectedComponentIn {x | h (j + 1) x = 0} a ∧
        ∃ p : Path a b, ∀ t, 0 ≤ h j (p t) ∧ h (j + 1) (p t) ≤ 0}
  set Eg := {s | s ∈ K.faces ∧ s.card = 2}
  have : Fintype X := ((finite_lt_nat n).subset fun j hj => hj.2.1).fintype
  have : Fintype Eg := (hm.isMesh.finite.subset fun s hs => hs.1).fintype
  have hφ : ContinuousOn φ K.space := by
    obtain ⟨W, -, hKW, hW⟩ := hm.isMesh.contMDiffOn
    exact hW.continuousOn.mono hKW
  have hvert : (φ '' ⋃ s ∈ K.faces, (s : Set E)).Finite :=
    (hm.isMesh.finite.biUnion fun s _ => s.finite_toSet).image φ
  -- the maps of the crossed stages
  have hdata : ∀ j : X, ∃ (g : N → Circle) (θ : N → ℝ) (a b : N) (p : Path a b),
      Continuous g ∧ ContinuousOn θ {x | 0 ≤ h (j + 1) x} ∧ (∀ s ∈ K.faces, ∀ v ∈ s, g (φ v) = 1) ∧
      (∀ x, 0 ≤ h (j + 1) x → Circle.exp (θ x) = g x) ∧ h (j + 1) a = 0 ∧ h (j + 1) b = 0 ∧
      θ b = θ a + 2 * π ∧ ∀ t, 0 ≤ h j (p t) ∧ g (p t) = 1 := by
    rintro ⟨j, -, hjn, a, b, ha, hb, hab, p, hp⟩
    have hside := hc.isCompactSide (j + 1) hjn
    obtain ⟨g, θ, hg, hθ, hneg, hF, hlift, hturn⟩ :=
      exists_turning_map hside.contMDiff.continuous hside.isCompact ha hb hab hvert
    exact ⟨g, θ, a, b, p, hg, hθ,
      fun s hs v hv => hF _ (mem_image_of_mem φ (mem_biUnion hs hv)), hlift, ha, hb, hturn,
      fun t => ⟨(hp t).1, hneg _ (hp t).2⟩⟩
  choose g θ a b p hg hθ hg1 hlift ha hb hturn hp using hdata
  let w : X → Eg → ZMod 2 := fun j s => turnParity (g j ∘ φ) s
  suffices hind : LinearIndependent (ZMod 2) w by
    have := hind.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  push Not at hne
  set J := Finset.univ.filter fun j : X => c j ≠ 0
  have hJ : J.Nonempty := hne.imp fun j hj => by simp [J, hj]
  have hw : ∀ s : Eg, ∑ j ∈ J, w j s = 0 := fun s => by
    have hs := congrFun hsum s
    rw [Finset.sum_apply] at hs
    simp only [J, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hs
    rcases (show c j = 0 ∨ c j = 1 from (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _) with e | e <;>
      simp [e]
  have hgφ : ∀ j, ContinuousOn (g j ∘ φ) K.space := fun j => (hg j).comp_continuousOn hφ
  obtain ⟨R, hR, hRsq⟩ := exists_sqrt_space hm.isMesh.finite
    (G := fun x => ∏ j ∈ J, (g j ∘ φ) x) (continuousOn_finsetProd J fun j _ => hgφ j)
    (fun s hs v hv => Finset.prod_eq_one fun j _ => hg1 j s hs v hv) fun s hs h2 => by
      rw [turnParity_prod J h2 (fun j _ => (hgφ j).mono (K.convexHull_subset_space hs))
        fun j _ v hv => hg1 j s hs v hv]
      exact hw ⟨s, hs, h2⟩
  -- on the last stage of the product only its map turns
  obtain ⟨i, hiJ, hmax⟩ := J.exists_max_image (fun j => (j : ℕ)) hJ
  have hin : (i : ℕ) < n := i.2.2.1
  set S := {x | 0 ≤ h i x}
  have hSK : S ⊆ φ '' K.space := (hc.subset_interior hm hin.le).trans interior_subset
  have hsub : ∀ k ∈ J.erase i, S ⊆ {x | 0 ≤ h (k + 1) x} := fun k hk => by
    refine hc.subset_of_le ?_ hin.le
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmax k (Finset.mem_erase.1 hk).2)
      fun e => (Finset.mem_erase.1 hk).1 (Subtype.ext e))
  let π' := Function.invFunOn φ K.space
  have hπK : MapsTo π' S K.space := fun x hx => Function.invFunOn_mem (hSK hx)
  have hπ : ∀ x ∈ S, φ (π' x) = x := fun x hx => Function.invFunOn_eq (hSK hx)
  have hπc : ContinuousOn π' S :=
    (Canon.continuousOn_invFunOn hm.isMesh.isSmoothComplex.isCompact_space hφ hm.isMesh.injOn).mono
      hSK
  let u : N → Circle := fun x => R (π' x) / Circle.exp ((∑ k ∈ J.erase i, θ k x) / 2)
  have hu : ContinuousOn u S :=
    (hR.comp hπc hπK).div' (Circle.exp.continuous.comp_continuousOn
      ((continuousOn_finsetSum _ fun k hk => (hθ k).mono (hsub k hk)).div_const 2))
  have h2 : ∀ t : ℝ, Circle.exp (t / 2) ^ 2 = Circle.exp t := fun t => by
    rw [pow_two, ← Circle.exp_add, add_halves]
  have husq : ∀ x ∈ S, u x ^ 2 = g i x := fun x hx => by
    rw [div_pow, hRsq _ (hπK hx), h2, div_eq_iff_eq_mul, ← Finset.mul_prod_erase J _ hiJ]
    simp only [Function.comp_apply, hπ x hx]
    congr 1
    rw [exp_sum]
    exact Finset.prod_congr rfl fun k hk => (hlift k x (hsub k hk hx)).symm
  have hpS : range (p i) ⊆ S := range_subset_iff.2 fun t => (hp i t).1
  have hpa : a i ∈ range (p i) := ⟨0, (p i).source⟩
  have hpb : b i ∈ range (p i) := ⟨1, (p i).target⟩
  have hp1 : ∀ x ∈ range (p i), g i x = 1 := forall_mem_range.2 fun t => (hp i t).2
  have hab : u (b i) = u (a i) :=
    eqOn_of_sq_eq (isPreconnected_range (p i).continuous) (hu.mono hpS) continuousOn_const
      (fun x hx => by rw [husq x (hpS hx), husq _ (hpS hpa), hp1 x hx, hp1 _ hpa]) hpa rfl hpb
  have hnext : {x | 0 ≤ h (i + 1) x} ⊆ S := hc.subset_of_le (Nat.le_succ _) hin
  have hab' : u (b i) = u (a i) * Circle.exp ((θ i (b i) - θ i (a i)) / 2) :=
    eqOn_of_sq_eq (v := fun x => u (a i) * Circle.exp ((θ i x - θ i (a i)) / 2))
      (hc.isConnected _ hin).isPreconnected (hu.mono hnext)
      (continuousOn_const.mul (Circle.exp.continuous.comp_continuousOn
        (((hθ i).sub continuousOn_const).div_const 2)))
      (fun x hx => by
        rw [husq x (hnext hx), mul_pow, husq _ (hpS hpa), hp1 _ hpa, one_mul, h2, Circle.exp_sub,
          hlift i x hx, hlift i _ (ha i).ge, hp1 _ hpa, div_one])
      (ha i).ge (by simp) (hb i).ge
  rw [hab, hturn i, add_sub_cancel_left, mul_div_cancel_left₀ _ (two_ne_zero), left_eq_mul] at hab'
  have := congrArg (fun z : Circle => (z : ℂ)) hab'
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
  norm_num at this

end NormalSurfaces.TorusFiniteness

end
