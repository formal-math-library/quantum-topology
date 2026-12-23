/-
The index of the equation with a moving operator, as the index of two bounded operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EquationOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingEnd
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The index of a moving equation

The bounded solutions and the right hand sides of `v' + A(t) v + B(t) v = f` give an index.  It is
the index of the projection of the closed space of the pairs `(f, v)` to the right hand sides, and
with a Green operator `G` for a term `B₀` it is the index of `1 + (B - B₀) G`.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.pathIndex i A B`: the index.
* `FarTopology.InstantonClosed.Cylinder.weakGraph i A B`: the pairs of a right hand side and a
  bounded solution.
* `FarTopology.InstantonClosed.Cylinder.graphMap i A B`: the projection to the right hand sides.

## Main results

* `FarTopology.InstantonClosed.Cylinder.pathIndex_eq_index_equationMap`: with a Green operator.
* `FarTopology.InstantonClosed.Cylinder.isFredholm_graphMap`: finite kernel and cokernel give a
  Fredholm operator.
* `FarTopology.InstantonClosed.Cylinder.isCompactOperator_mulOp_comp`: compact terms.
-/

open Set Filter Topology Module
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (i : S →ₗ[ℝ] H) (A : ℝ → S →ₗ[ℝ] H) (B : ℝ → H →L[ℝ] H)

/-- The pairs of a bounded right hand side and a bounded solution. -/
def weakGraph : Submodule ℝ ((ℝ →ᵇ H) × (ℝ →ᵇ H)) where
  carrier := {p | IsWeakPath i A B p.1 p.2}
  zero_mem' φ t := by simpa using hasDerivAt_const t (0 : ℝ)
  add_mem' h h' := h.add h'
  smul_mem' c _ h := h.smul c

/-- The bounded solutions of the homogeneous equation. -/
def pathSolutions : Submodule ℝ (ℝ →ᵇ H) where
  carrier := {v | IsWeakPath i A B 0 v}
  zero_mem' φ t := by simpa using hasDerivAt_const t (0 : ℝ)
  add_mem' h h' := by
    have h'' := h.add h'
    rwa [add_zero] at h''
  smul_mem' c x h := by
    have h' := h.smul c
    rwa [smul_zero] at h'

/-- The right hand sides of bounded solutions. -/
def pathRightHandSides : Submodule ℝ (ℝ →ᵇ H) :=
  (weakGraph i A B).map (LinearMap.fst ℝ (ℝ →ᵇ H) (ℝ →ᵇ H))

/-- The index: the dimension of the solutions less the codimension of the right hand sides. -/
def pathIndex : ℤ :=
  finrank ℝ (pathSolutions i A B) - finrank ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B)

/-- The projection of the pairs to the right hand sides. -/
def graphMap : weakGraph i A B →L[ℝ] (ℝ →ᵇ H) :=
  ContinuousLinearMap.fst ℝ (ℝ →ᵇ H) (ℝ →ᵇ H) ∘L (weakGraph i A B).subtypeL

variable {i A B}

/-- Membership of the pairs. -/
theorem mem_weakGraph {f v : ℝ →ᵇ H} : (f, v) ∈ weakGraph i A B ↔ IsWeakPath i A B f v :=
  Iff.rfl

/-- Membership of the solutions. -/
theorem mem_pathSolutions {v : ℝ →ᵇ H} : v ∈ pathSolutions i A B ↔ IsWeakPath i A B 0 v :=
  Iff.rfl

/-- Membership of the right hand sides. -/
theorem mem_pathRightHandSides {f : ℝ →ᵇ H} :
    f ∈ pathRightHandSides i A B ↔ ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v :=
  ⟨fun ⟨⟨_, v⟩, h, he⟩ => ⟨v, he ▸ h⟩, fun ⟨v, h⟩ => ⟨(f, v), h, rfl⟩⟩

/-- For an operator that does not move the right hand sides are those of the constant equation. -/
theorem pathRightHandSides_const (A₀ : S →ₗ[ℝ] H) :
    pathRightHandSides i (fun _ => A₀) B = rightHandSides i A₀ B := by
  ext f
  exact mem_pathRightHandSides

/-- For an operator that does not move it is the index of the constant equation. -/
theorem pathIndex_const (A₀ : S →ₗ[ℝ] H) : pathIndex i (fun _ => A₀) B = index i A₀ B := by
  have hsol : pathSolutions i (fun _ => A₀) B = solutions i A₀ B := by
    ext v
    exact Iff.rfl
  rw [pathIndex, index, hsol,
    (Submodule.quotEquivOfEq _ _ (pathRightHandSides_const A₀)).finrank_eq]

/-- The pairs form a closed space. -/
theorem isClosed_weakGraph (hA : ∀ φ, Continuous fun t => A t φ)
    (B : ℝ →ᵇ (H →L[ℝ] H)) :
    IsClosed (weakGraph i A B : Set ((ℝ →ᵇ H) × (ℝ →ᵇ H))) := by
  refine IsSeqClosed.isClosed fun p q hp hq φ t => ?_
  obtain ⟨Ca, hCa⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).exists_bound_of_continuousOn
    (hA φ).continuousOn
  have hf : Tendsto (fun n => ‖(p n).1 - q.1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_fst.tendsto q).comp hq)
  have hv : Tendsto (fun n => ‖(p n).2 - q.2‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_snd.tendsto q).comp hq)
  have hpt : ∀ (s : ℝ), Tendsto (fun n => (p n).2 s) atTop (𝓝 (q.2 s)) := fun s =>
    ((BoundedContinuousFunction.evalCLM ℝ s).continuous.tendsto q.2).comp
      ((continuous_snd.tendsto q).comp hq)
  have hlim : Tendsto (fun n => ‖(p n).1 - q.1‖ * ‖i φ‖ +
      ‖(p n).2 - q.2‖ * (|Ca| + ‖B‖ * ‖i φ‖)) atTop (𝓝 0) := by
    simpa using (hf.mul_const ‖i φ‖).add (hv.mul_const (|Ca| + ‖B‖ * ‖i φ‖))
  have huni : TendstoUniformlyOn
      (fun n s => ⟪(p n).1 s, i φ⟫ - ⟪(p n).2 s, A s φ⟫ - ⟪B s ((p n).2 s), i φ⟫)
      (fun s => ⟪q.1 s, i φ⟫ - ⟪q.2 s, A s φ⟫ - ⟪B s (q.2 s), i φ⟫) atTop
      (Ioo (t - 1) (t + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hlim.eventually (Iio_mem_nhds hη)] with n hn s hs
    refine lt_of_le_of_lt ?_ hn
    have h1 := ((abs_real_inner_le_norm (((p n).1 - q.1) s) (i φ))).trans
      (mul_le_mul_of_nonneg_right (((p n).1 - q.1).norm_coe_le_norm s) (norm_nonneg _))
    have h2 := ((abs_real_inner_le_norm (((p n).2 - q.2) s) (A s φ))).trans
      (mul_le_mul (((p n).2 - q.2).norm_coe_le_norm s)
        ((hCa s (Ioo_subset_Icc_self hs)).trans (le_abs_self Ca)) (norm_nonneg _) (norm_nonneg _))
    have h3 := ((abs_real_inner_le_norm (B s (((p n).2 - q.2) s)) (i φ))).trans
      (mul_le_mul_of_nonneg_right (((B s).le_opNorm _).trans
        (mul_le_mul (B.norm_coe_le_norm s) (((p n).2 - q.2).norm_coe_le_norm s) (norm_nonneg _)
          (norm_nonneg B))) (norm_nonneg _))
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, map_sub, inner_sub_left]
      at h1 h2 h3
    rw [dist_comm, Real.dist_eq]
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_of_eq rfl) <;>
      nlinarith [abs_le.1 h1, abs_le.1 h2, abs_le.1 h3]
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo huni
    (Eventually.of_forall fun n s _ => hp n φ s)
    (fun s _ => (hpt s).inner tendsto_const_nhds) ⟨by linarith, by linarith⟩

/-- The kernel of the projection is the space of solutions. -/
def graphKerEquiv : (graphMap i A B).ker ≃ₗ[ℝ] pathSolutions i A B where
  toFun p := ⟨p.1.1.2, by
    have h0 : p.1.1.1 = 0 := p.2
    have h := mem_weakGraph.1 p.1.2
    rw [h0] at h
    exact h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨⟨(0, v), v.2⟩, rfl⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext (p.2 : p.1.1.1 = 0).symm rfl))
  right_inv _ := rfl

/-- The range of the projection is the space of right hand sides. -/
theorem range_graphMap : (graphMap i A B).range = pathRightHandSides i A B := by
  ext f
  exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨p, hp, he⟩ => ⟨⟨p, hp⟩, he⟩⟩

/-- The index is that of the projection. -/
theorem pathIndex_eq_index_graphMap : pathIndex i A B = (graphMap i A B).toLinearMap.index := by
  rw [pathIndex, LinearMap.index_eq_finrank_sub, (graphKerEquiv).finrank_eq,
    (Submodule.quotEquivOfEq _ _ range_graphMap).finrank_eq]

/-- A bounded operator between Banach spaces with kernel and cokernel of finite dimension is
Fredholm. -/
theorem isFredholm_of_finite_ker_coker {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {Φ : X →L[ℝ] Y}
    (hker : FiniteDimensional ℝ Φ.ker) (hcoker : FiniteDimensional ℝ (Y ⧸ Φ.range)) :
    ContinuousLinearMap.IsFredholm Φ := by
  refine FloerAnalysis.isFredholm_of_semiFredholm hker ?_ hcoker
  obtain ⟨X₁, hX₁, hc⟩ := FloerAnalysis.exists_isClosed_isCompl Φ.ker
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  obtain ⟨W, hW⟩ := Φ.range.exists_isCompl
  have : FiniteDimensional ℝ W :=
    (Submodule.quotientEquivOfIsCompl _ _ hW).finiteDimensional
  have hr : (Φ ∘L X₁.subtypeL).range = Φ.range := by
    refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, c, hc', rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have ha0 : Φ a = 0 := ha
    exact ⟨⟨c, hc'⟩, by simp [ha0]⟩
  have h := (Φ ∘L X₁.subtypeL).closed_complemented_range_of_isCompl_of_ker_eq_bot W (hr ▸ hW)
    W.closed_of_finiteDimensional (LinearMap.ker_eq_bot'.2 fun x hx =>
      Subtype.ext ((Submodule.disjoint_def.1 hc.disjoint) x hx x.2))
  rwa [hr] at h

/-- **The projection is Fredholm** if the solutions have finite dimension and the right hand
sides finite codimension up to a finite-dimensional space. -/
theorem isFredholm_graphMap [CompleteSpace H] [CompleteSpace (weakGraph i A B)]
    (hsol : ∃ K : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ K ∧
      ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → v ∈ K)
    (hrhs : ∃ V : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ V ∧
      ∀ f : ℝ →ᵇ H, ∃ v g : ℝ →ᵇ H, IsWeakPath i A B g v ∧ f - g ∈ V) :
    ContinuousLinearMap.IsFredholm (graphMap i A B) := by
  obtain ⟨K, hK, hsolK⟩ := hsol
  obtain ⟨V, hV, hfill⟩ := hrhs
  have : FiniteDimensional ℝ (pathSolutions i A B) :=
    Submodule.finiteDimensional_of_le (S₂ := K) hsolK
  refine isFredholm_of_finite_ker_coker graphKerEquiv.symm.finiteDimensional ?_
  refine Module.Finite.of_surjective ((graphMap i A B).range.mkQ ∘ₗ V.subtype) fun q => ?_
  obtain ⟨f, rfl⟩ := (graphMap i A B).range.mkQ_surjective q
  obtain ⟨v, g, hv, hfg⟩ := hfill f
  refine ⟨⟨f - g, hfg⟩, ?_⟩
  have hg : g ∈ (graphMap i A B).range := ⟨⟨(g, v), hv⟩, rfl⟩
  simp [(Submodule.Quotient.mk_eq_zero _).2 hg]

section Green

variable {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} {B₀ : ℝ →ᵇ (H →L[ℝ] H)}
  (hG : IsPathOperator i A B₀ G) (B : ℝ →ᵇ (H →L[ℝ] H))

include hG in
/-- A bounded solution is the Green operator of what remains of the right hand side. -/
theorem isWeakPath_iff_eq_apply {f v : ℝ →ᵇ H} :
    IsWeakPath i A B f v ↔ G (f - mulOp (B - B₀) v) = v := by
  refine ⟨fun h => hG.apply_eq ?_, fun h => ?_⟩
  · convert h.change B₀ using 1
    funext t
    simp
    abel
  · have h' := (hG.isWeak (f - mulOp (B - B₀) v)).change (⇑B)
    rw [h] at h'
    convert h' using 1
    funext t
    simp

include hG in
/-- The right hand sides are the range of the operator. -/
theorem range_equationMap_path :
    (equationMap G (B - B₀)).range = pathRightHandSides i A B := by
  ext f
  rw [mem_pathRightHandSides]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨G g, (isWeakPath_iff_eq_apply hG B).2 ?_⟩
    simp [equationMap]
  · rintro ⟨v, hv⟩
    refine ⟨f - mulOp (B - B₀) v, ?_⟩
    have h := (isWeakPath_iff_eq_apply hG B).1 hv
    simp [equationMap, h]

include hG in
/-- The kernel of the operator is the space of solutions. -/
def pathKerEquiv : (equationMap G (B - B₀)).ker ≃ₗ[ℝ] pathSolutions i A B where
  toFun g := ⟨G g, (isWeakPath_iff_eq_apply hG B (f := 0)).2 (by
    have h : (g : ℝ →ᵇ H) + mulOp (B - B₀) (G g) = 0 := g.2
    show G (0 - mulOp (B - B₀) (G g)) = G g
    rw [zero_sub, ← eq_neg_of_add_eq_zero_left h])⟩
  map_add' g g' := Subtype.ext (map_add G (g : ℝ →ᵇ H) g')
  map_smul' c g := Subtype.ext (map_smul G c (g : ℝ →ᵇ H))
  invFun v := ⟨-mulOp (B - B₀) v, by
    have h : G (0 - mulOp (B - B₀) v) = v := (isWeakPath_iff_eq_apply hG B).1 v.2
    rw [zero_sub] at h
    show -mulOp (B - B₀) (v : ℝ →ᵇ H) + mulOp (B - B₀) (G (-mulOp (B - B₀) v)) = 0
    rw [h, neg_add_cancel]⟩
  left_inv g := Subtype.ext (by
    have h : (g : ℝ →ᵇ H) + mulOp (B - B₀) (G g) = 0 := g.2
    exact (eq_neg_of_add_eq_zero_left h).symm)
  right_inv v := Subtype.ext (by
    have h : G (0 - mulOp (B - B₀) v) = v := (isWeakPath_iff_eq_apply hG B).1 v.2
    rwa [zero_sub] at h)

include hG in
/-- **With a Green operator** the index is that of one operator on right hand sides. -/
theorem pathIndex_eq_index_equationMap :
    pathIndex i A B = (equationMap G (B - B₀)).toLinearMap.index := by
  rw [pathIndex, LinearMap.index_eq_finrank_sub, (pathKerEquiv hG B).finrank_eq,
    (Submodule.quotEquivOfEq _ _ (range_equationMap_path hG B)).finrank_eq]

end Green

/-- A term small at infinity after a Green operator is compact. -/
theorem isCompactOperator_mulOp_comp [CompleteSpace H] {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hlow : ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
        ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s|) (m : ℝ →ᵇ (H →L[ℝ] H))
    (hm : ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖m t‖ ≤ η) :
    IsCompactOperator (mulOp m ∘L G) := by
  choose K hK hKle using fun n : ℕ => exists_finiteRank_of_low hlow m hm
    (ContinuousLinearMap.id ℝ (ℝ →ᵇ H)) (Nat.one_div_pos_of_nat (n := n))
  refine isCompactOperator_of_tendsto (l := atTop) (F := K) ?_ (.of_forall fun n => ?_)
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [norm_sub_rev]
    simpa using hKle n
  · have := hK n
    let R := LinearMap.range (K n).toLinearMap
    have : ProperSpace R := FiniteDimensional.proper ℝ R
    let k : (ℝ →ᵇ H) →L[ℝ] R := (K n).codRestrict R fun x => ⟨x, rfl⟩
    exact (IsCompactOperator.clm_comp (f := (id : R → R))
      ((isCompactOperator_id_iff_locallyCompactSpace).2 inferInstance) R.subtypeL).comp_clm k

end FarTopology.InstantonClosed.Cylinder
