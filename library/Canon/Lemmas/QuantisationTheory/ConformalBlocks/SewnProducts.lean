/-
Sewn products of forms on the modules at the points.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Compatible
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.SmallParameter

/-!
# Sewing products of forms

A form on each module gives, multiplied over the points, a form at every pointed curve.  Multiples
of these products are sewn from multiples, one for each label, with the sum of the series
`h(t) t ^ (Δ μ + d) a μ ⟨γ μ d⟩` as scalar: every label and every degree enters with its power of
`t`.  On the torus plumbed from the sphere two such indices can each be sewn with a factor of their
own and with no common one.

## Main results

* `FarTopology.ConformalBlocks.isSewnAt_dualProduct`: products are sewn from products.
* `FarTopology.ConformalBlocks.eq_of_isSewnAt_dualProduct`: the scalar is the sum of the series.
* `FarTopology.ConformalBlocks.exists_isSewnNear_each_not_common`: a common factor is more than
  one factor for each index.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT LieAlgebra QuantumGroup ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

/-- The label `4` of `sl(2)` at level `4`, of conformal weight one. -/
private def labelFour : LevelLabel (le_rfl : 2 ≤ 2) 4 :=
  ⟨fun _ => 4, (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
    ⟨fun _ => by norm_num, by simp⟩⟩

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The product over the points of forms on the modules, at every pointed curve. -/
def dualProduct (φ : ∀ w : Weight N K, Module.Dual ℂ (slModule hN w)) {S : MarkedSurface}
    (l : S.points → Weight N K) : FormFamily hN l := fun _ _ =>
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap
    fun i => φ (pointWeight hN l i))

/-- The value of two forms on a tensor of two modules. -/
def dualPair (φ : ∀ w : Weight N K, Module.Dual ℂ (slModule hN w)) (w w' : Weight N K) :
    slModule hN w ⊗[ℂ] slModule hN w' →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (φ w) (φ w')

variable {φ : ∀ w : Weight N K, Module.Dual ℂ (slModule hN w)}

/-- Forms given on every module commute with transport. -/
theorem dual_moduleCast {w w' : Weight N K} (h : w = w') (v : slModule hN w) :
    φ w' (moduleCast hN h v) = φ w v := by
  subst h
  rfl

/-- The value of a product on a pure tensor. -/
theorem dualProduct_tprod {S : MarkedSurface} {m : ℕ} (l : S.points → Weight N K)
    (c : PointedCurve S m) (u : ∀ i, slModule hN (pointWeight hN l i)) :
    dualProduct φ l m c (PiTensorProduct.tprod ℂ u) =
      (∏ y, φ _ (u (Sum.inl y))) * ∏ k, φ _ (u (Sum.inr k)) := by
  classical
  simp only [dualProduct, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  exact Fintype.prod_sum_type _

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ} {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {h : ℂ → ℂ} {t : ℝ}
  {l : S'.points → LevelLabel hN K} {c : PointedCurve S m}

/-- **A product at the glued tensor**: the two factors at `p` and `q` split off. -/
theorem dualProduct_sewingTensor (μ : LevelLabel hN K) (d : ℤ) (c' : PointedCurve S' m)
    {u' : ∀ i, slModule hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i)}
    {u : ∀ i, slModule hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)}
    (hu : ∀ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
        (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u (Sum.inl x)) =
          u' (Sum.inl y))
    (hk : ∀ k, u (Sum.inr k) = u' (Sum.inr k)) :
    dualProduct φ (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m c
        (sewingTensor G γ l μ d u) =
      dualPair φ μ.weight (LabelSet.dual μ).weight (γ μ d) *
        dualProduct φ (labelWeight (MarkedSurface.Labeled.mk S' l)) m c'
          (PiTensorProduct.tprod ℂ u') := by
  classical
  rw [sewingTensor]
  generalize γ μ d = z
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg _ ((congrArg _ (map_zero _)).trans (map_zero _))).trans (map_zero _)).trans
      ((congrArg (· * _) (map_zero _)).trans (zero_mul _)).symm
  | add a b ha hb =>
    exact ((congrArg _ ((congrArg _ (map_add _ a b)).trans (map_add _ _ _))).trans
      (map_add _ _ _)).trans ((congrArg₂ (· + ·) ha hb).trans
        ((congrArg (· * _) (map_add _ a b)).trans (add_mul _ _ _)).symm)
  | tmul a b =>
    rw [dualPair, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    refine (dualProduct_tprod _ _ _).trans (Eq.trans ?_
      (congrArg (_ * ·) (dualProduct_tprod _ _ _).symm))
    rw [← mul_assoc]
    congr 1
    · let π : S'.points → S.points := fun y => ⟨G.collapse y, ((G.mem_points_iff y).1 y.2).2⟩
      have hπ : ∀ y, π y ≠ p ∧ π y ≠ q := fun y => by
        have h := G.bijOn_collapse.mapsTo ((G.mem_points_iff y).1 y.2).1
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        exact ⟨fun e => h.1 (congrArg Subtype.val e), fun e => h.2 (congrArg Subtype.val e)⟩
      have hpq : p ≠ q := G.isGlueingMap.1
      refine ((Finset.prod_compl_mul_prod ({p, q} : Finset S.points) _).symm.trans
        ((congrArg (_ * ·) (Finset.prod_pair hpq)).trans (mul_comm _ _))).trans ?_
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · exact (congrArg _ ((@Function.update_of_ne _ _ (Classical.decEq _) _ _
          (fun h => hpq (Sum.inl_injective h)) _ _).trans
            (@Function.update_self _ _ (Classical.decEq _) _ _ _))).trans (dual_moduleCast _ _)
      · exact (congrArg _ (@Function.update_self _ _ (Classical.decEq _) _ _ _)).trans
          (dual_moduleCast _ _)
      · refine (Finset.prod_bij (fun y _ => π y) (fun y _ => ?_) (fun y _ y' _ e =>
          Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff y).1 y.2).1
            ((G.mem_points_iff y').1 y'.2).1 (congrArg Subtype.val e)))
          (fun x hx => ?_) fun y _ => ?_).symm
        · simpa [not_or] using hπ y
        · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hx.1 hx.2
          exact ⟨y, Finset.mem_univ _, Subtype.ext hy⟩
        · refine (congrArg _ (hu y (π y) rfl).symm).trans ((dual_moduleCast _ _).trans ?_)
          exact congrArg _ (((@Function.update_of_ne _ _ (Classical.decEq _) _ _
            (fun h => (hπ y).2 (Sum.inl_injective h)) _ _).trans
              (@Function.update_of_ne _ _ (Classical.decEq _) _ _
                (fun h => (hπ y).1 (Sum.inl_injective h)) _ _))).symm
    · refine Finset.prod_congr rfl fun k _ => ?_
      exact congrArg _ (((@Function.update_of_ne _ _ (Classical.decEq _) _ _
        Sum.inr_ne_inl _ _).trans
          (@Function.update_of_ne _ _ (Classical.decEq _) _ _ Sum.inr_ne_inl _ _)).trans (hk k))

/-- The series of the multiples `a μ` of a product. -/
theorem sewnTerm_dualProduct (a : LevelLabel hN K → ℂ) (c' : PointedCurve S' m)
    {u' : ∀ i, slModule hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i)}
    {u : ∀ μ i, slModule hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)}
    (hu : ∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
        (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u μ (Sum.inl x)) =
          u' (Sum.inl y))
    (hk : ∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k)) (i : LevelLabel hN K × ℕ) :
    sewnTerm G γ h l c (fun μ => a μ • dualProduct φ _) u t i =
      sewingCoefficient h i.1.weight t i.2 *
          (a i.1 * dualPair φ i.1.weight (LabelSet.dual i.1).weight (γ i.1 i.2)) *
        dualProduct φ (labelWeight (MarkedSurface.Labeled.mk S' l)) m c'
          (PiTensorProduct.tprod ℂ u') := by
  have e := dualProduct_sewingTensor (φ := φ) (γ := γ) (c := c) i.1 (i.2 : ℤ) c' (hu i.1) (hk i.1)
  change sewingCoefficient h i.1.weight t i.2 * (a i.1 * _) = _
  rw [e]
  ring

/-- **Products are sewn from products**: with the multiple `a μ` at the label `μ`, the scalar is
the sum of the series over all labels and degrees. -/
theorem isSewnAt_dualProduct {a : LevelLabel hN K → ℂ} {s : ℂ}
    (hs : HasSum (fun i : LevelLabel hN K × ℕ => sewingCoefficient h i.1.weight t i.2 *
      (a i.1 * dualPair φ i.1.weight (LabelSet.dual i.1).weight (γ i.1 i.2))) s) :
    IsSewnAt G γ h t l c (s • dualProduct φ _) fun μ => a μ • dualProduct φ _ :=
  fun c' _ _ _ hu hk => (hs.mul_right _).congr_fun (sewnTerm_dualProduct a c' hu hk)

/-- **The scalar is the sum of the series**, where a plumbed curve exists. -/
theorem eq_of_isSewnAt_dualProduct (hφ : ∀ w, φ w (slHighestVector hN w) = 1)
    {a : LevelLabel hN K → ℂ} {b s : ℂ}
    (hs : HasSum (fun i : LevelLabel hN K × ℕ => sewingCoefficient h i.1.weight t i.2 *
      (a i.1 * dualPair φ i.1.weight (LabelSet.dual i.1).weight (γ i.1 i.2))) s)
    {c' : PointedCurve S' m} (hc : PointedCurve.IsPlumbed G c t c')
    (H : IsSewnAt G γ h t l c (b • dualProduct φ _) fun μ => a μ • dualProduct φ _) : b = s := by
  let u' : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i) :=
    fun i => slHighestVector hN _
  obtain ⟨u, hu, hk⟩ := exists_compatible_tensor G l u'
  have e := (H c' hc u' u hu hk).unique (isSewnAt_dualProduct hs c' hc u' u hu hk)
  have e1 : dualProduct φ (labelWeight (MarkedSurface.Labeled.mk S' l)) m c'
      (PiTensorProduct.tprod ℂ u') = 1 := by
    refine (dualProduct_tprod _ _ _).trans ?_
    rw [Fintype.prod_eq_one _ fun y => hφ _, Fintype.prod_eq_one _ fun k => hφ _, one_mul]
  change b * _ = s * _ at e
  rwa [e1, mul_one, mul_one] at e

open PlumbedTorus BordismB.SphereTorus in
/-- **One factor for all indices**: on the torus plumbed from the sphere there are two indices
each of which is sewn with a factor of its own, though no factor serves both. -/
theorem exists_isSewnNear_each_not_common
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    ∃ (γ : SewingFamily (le_rfl : 2 ≤ 2) 4)
      (l : (markedTorusWith ∅ r').points → LevelLabel (le_rfl : 2 ≤ 2) 4)
      (Φ : FormFamily le_rfl (labelWeight (MarkedSurface.Labeled.mk _ l)))
      (Ψ : Bool → ∀ μ, FormFamily le_rfl
        (labelWeight (MarkedSurface.Labeled.mk _ ((glueing r r').label l μ)))),
      (∀ i, IsSewnNear (glueing r r') γ (sphereCurve r) (fun _ : Unit => l) (fun _ => Φ)
        fun _ => Ψ i) ∧
      ¬ IsSewnNear (glueing r r') γ (sphereCurve r) (fun _ : Bool => l) (fun _ => Φ) Ψ := by
  classical
  let v : ∀ w : Weight 2 4, slModule le_rfl w := slHighestVector le_rfl
  choose φ hφ using fun w : Weight 2 4 => Module.Projective.exists_dual_eq_one ℂ
    (isIntegrableHighestWeight_slRep (le_rfl : 2 ≤ 2) w).2.1
  let γ : SewingFamily (le_rfl : 2 ≤ 2) 4 := fun μ d =>
    if d = 0 then v μ.weight ⊗ₜ v (LabelSet.dual μ).weight else 0
  let l : (markedTorusWith ∅ r').points → LevelLabel (le_rfl : 2 ≤ 2) 4 :=
    fun y => (Finset.notMem_empty _ y.2).elim
  let a : Bool → LevelLabel (le_rfl : 2 ≤ 2) 4 → ℂ := fun i μ =>
    if μ = LabelSet.one then 1 else if μ = labelFour ∧ i then 1 else 0
  have h4 : labelFour ≠ LabelSet.one := fun e =>
    four_ne_zero (congrFun (congrArg Subtype.val e) 0)
  have hsum : ∀ i h t, HasSum (fun j : LevelLabel (le_rfl : 2 ≤ 2) 4 × ℕ =>
      sewingCoefficient h j.1.weight t j.2 *
        (a i j.1 * dualPair φ j.1.weight (LabelSet.dual j.1).weight (γ j.1 j.2)))
      (h t * (1 + if i then (t : ℂ) else 0)) := by
    intro i h t
    have e : ∀ μ, dualPair φ μ.weight (LabelSet.dual μ).weight (γ μ ((0 : ℕ) : ℤ)) = 1 :=
      fun μ => by
      simp [γ, dualPair, v, hφ]
    convert hasSum_sum_of_ne_finset_zero
      (L := SummationFilter.unconditional _)
      (s := {(LabelSet.one, 0), (labelFour, 0)}) (fun j hj => ?_) using 1
    · rw [Finset.sum_pair fun e => h4 (congrArg Prod.fst e).symm]
      simp only [e, mul_one, a, if_neg h4, true_and]
      have w0 : conformalWeight (LabelSet.one : LevelLabel (le_rfl : 2 ≤ 2) 4).weight = 0 := by
        simp [conformalWeight, LabelSet.one, LevelLabel.weight]
      have w4 : conformalWeight labelFour.weight = 1 := by
        simp [conformalWeight, labelFour, LevelLabel.weight]
        norm_num
      cases i <;> simp [sewingCoefficient, w0, w4, mul_add]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      by_cases hd : j.2 = 0
      · have h1 : j.1 ≠ LabelSet.one := fun e => hj.1 (Prod.ext e hd)
        have h2 : j.1 ≠ labelFour := fun e => hj.2 (Prod.ext e hd)
        simp [a, h1, h2]
      · simp [γ, hd]
  refine ⟨γ, l, dualProduct φ _, fun i μ => a i μ • dualProduct φ _, fun i => ?_, ?_⟩
  · refine ⟨fun z => (1 + if i then z else 0)⁻¹, ⟨?_, ?_⟩, ?_⟩
    · cases i
      · simpa using analyticAt_const (𝕜 := ℂ) (x := (0 : ℂ)) (v := (1 : ℂ))
      · exact (analyticAt_const.add analyticAt_id).inv (by simp)
    · cases i <;> simp
    · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) _ => ?_
      have hne : (1 : ℂ) + (if i then (t : ℂ) else 0) ≠ 0 := by
        cases i
        · simp
        · simpa using (by exact_mod_cast (by positivity : (1 : ℝ) + t ≠ 0) : (1 : ℂ) + t ≠ 0)
      have := isSewnAt_dualProduct (G := glueing r r') (l := l) (c := sphereCurve r)
        (hsum i (fun z => (1 + if i then z else 0)⁻¹) t)
      rwa [inv_mul_cancel₀ hne, one_smul] at this
  · rintro ⟨h, -, hev⟩
    obtain ⟨t, ht, hmem⟩ :=
      (hev.and (Ioc_mem_nhdsGT (Real.exp_pos _ : (0 : ℝ) < parameter))).exists
    obtain ⟨c', hc⟩ := exists_isPlumbed_of_le r r' hmem.1 hmem.2
    have key : ∀ i : Bool, (1 : ℂ) = h t * (1 + if i then (t : ℂ) else 0) := fun i =>
      eq_of_isSewnAt_dualProduct hφ (hsum i h t) hc (by rw [one_smul]; exact ht i)
    have e0 := key false
    have e1 := key true
    simp only [Bool.false_eq_true, if_false, if_true, add_zero, mul_one] at e0 e1
    rw [← e0, one_mul] at e1
    exact hmem.1.ne' (by exact_mod_cast (by linear_combination -e1 : (t : ℂ) = 0))

end FarTopology.ConformalBlocks

end
