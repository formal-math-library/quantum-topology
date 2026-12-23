/-
Tensor products of families of topological vector spaces: the sections on an open set.
-/
import Canon.Lemmas.Analysis.ProjectiveTensor.Relations
import Canon.Lemmas.Supergeometry.TensorSheaf.Extension

/-!
# Sections of tensor products of families

For families `V` and `V'` of topological vector spaces over a supermanifold and two bilinear maps
`r : V × A → V` and `l : A × V' → V'`, such as the actions of a family of algebras `A`, the sections
of the tensor product of `V` and `V'` over `A` on an open set are the completed projective tensor
product of the sections of `V` and `V'`, in which functions and sections of `A` may be moved from one
factor to the other.

## Main definitions and results

* `Supermanifold.ModuleSheaf.TensorSections r l U`: the completed projective tensor product, a
  module over the functions.
* `Supermanifold.ModuleSheaf.TensorSections.lift`: the continuous linear map of a balanced continuous
  bilinear map.
* `Supermanifold.ModuleSheaf.TensorSections.continuous_smul`: the multiplication by functions is
  continuous in both arguments.
-/

open TopologicalSpace CompletedProjectiveTensorProduct
open scoped Topology

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}}

section SmulRight

variable (V : ModuleSheaf S) {U U' : Opens S.space}

/-- The multiplication by functions from the right, by the sign rule. -/
def smulRight (a : S.functions U) (x : V.sections U) : V.sections U :=
  evenPart a • x + oddComponent a • V.parity U x

theorem smulRight_smul (a b : S.functions U) (x : V.sections U) :
    V.smulRight a (b • x) = b • V.smulRight a x := by
  rw [smulRight, V.parity_smul, smul_smul, smul_smul,
    (S.functions U).even_comm _ b (parity_evenPart a),
    (S.functions U).odd_comm _ _ (parity_oddComponent a), (S.functions U).parity_parity, smulRight,
    smul_add, smul_smul, smul_smul]

theorem parity_smulRight (a : S.functions U) (x : V.sections U) :
    V.parity U (V.smulRight a x) = V.smulRight ((S.functions U).parity a) (V.parity U x) := by
  rw [smulRight, map_add, V.parity_smul, V.parity_smul, smulRight]
  exact congrArg₂ (· • _ + · • _) (map_evenPart ⟨(S.functions U).parity.toAlgHom, fun _ => rfl⟩ a)
    (map_oddComponent ⟨(S.functions U).parity.toAlgHom, fun _ => rfl⟩ a)

theorem restrict_smulRight (h : U' ≤ U) (a : S.functions U) (x : V.sections U) :
    V.restrict h (V.smulRight a x) = V.smulRight (S.restrict h a) (V.restrict h x) := by
  rw [smulRight, map_add, V.restrict_smul, V.restrict_smul, V.restrict_parity, map_evenPart,
    map_oddComponent, smulRight]

end SmulRight

variable {A V V' : ModuleSheaf S} (r : Bilinear V A V) (l : Bilinear A V' V') (U : Opens S.space)

/-- The relations of the tensor product: functions and sections of `A` may be moved from one factor
to the other. -/
def tensorRelations : Submodule ℝ (ProjectiveTensorProduct ℝ (V.sections U) (V'.sections U)) :=
  Submodule.span ℝ
    ({u | ∃ (a : S.functions U) (x : V.sections U) (y : V'.sections U),
      u = .tmul x (a • y) - .tmul (V.smulRight a x) y} ∪
    {u | ∃ (a : A.sections U) (x : V.sections U) (y : V'.sections U),
      u = .tmul (r.app U x a) y - .tmul x (l.app U a y)})

/-- The completed projective tensor product of the sections on an open set, over the functions and
over `A`. -/
def TensorSections : Type u := Modulo (tensorRelations r l U)

namespace TensorSections

instance : AddCommGroup (TensorSections r l U) := inferInstanceAs (AddCommGroup (Modulo _))

instance : Module ℝ (TensorSections r l U) := inferInstanceAs (Module ℝ (Modulo _))

instance : UniformSpace (TensorSections r l U) := inferInstanceAs (UniformSpace (Modulo _))

instance : IsUniformAddGroup (TensorSections r l U) := inferInstanceAs (IsUniformAddGroup (Modulo _))

instance : CompleteSpace (TensorSections r l U) := inferInstanceAs (CompleteSpace (Modulo _))

instance : T2Space (TensorSections r l U) := inferInstanceAs (T2Space (Modulo _))

instance : LocallyConvexSpace ℝ (TensorSections r l U) :=
  inferInstanceAs (LocallyConvexSpace ℝ (Modulo (tensorRelations r l U)))

instance : ContinuousSMul ℝ (TensorSections r l U) := inferInstanceAs (ContinuousSMul ℝ (Modulo _))

variable {r l U}

/-- The pure tensors. -/
def tmul : V.sections U →ₗ[ℝ] V'.sections U →ₗ[ℝ] TensorSections r l U := Modulo.tmulHom _

theorem continuous_tmul {X : Type*} [TopologicalSpace X] {f : X → V.sections U}
    {g : X → V'.sections U} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (tmul (f x) (g x) : TensorSections r l U) :=
  (Modulo.continuous_tmul _).comp (hf.prodMk hg)

theorem tmul_smul (a : S.functions U) (x : V.sections U) (y : V'.sections U) :
    (tmul x (a • y) : TensorSections r l U) = tmul (V.smulRight a x) y :=
  sub_eq_zero.1 ((map_sub (Modulo.of _) _ _).symm.trans
    (Modulo.of_eq_zero _ (Submodule.subset_span (Or.inl ⟨a, x, y, rfl⟩))))

theorem tmul_app (a : A.sections U) (x : V.sections U) (y : V'.sections U) :
    (tmul (r.app U x a) y : TensorSections r l U) = tmul x (l.app U a y) :=
  sub_eq_zero.1 ((map_sub (Modulo.of _) _ _).symm.trans
    (Modulo.of_eq_zero _ (Submodule.subset_span (Or.inr ⟨a, x, y, rfl⟩))))

/-- A closed condition that is stable under addition and holds for the pure tensors always holds. -/
theorem induction_on {P : TensorSections r l U → Prop} (t : TensorSections r l U)
    (hP : IsClosed {t | P t}) (h : ∀ x y, P (tmul x y)) (h' : ∀ t t', P t → P t' → P (t + t')) :
    P t :=
  Modulo.induction_on _ t hP h h'

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- Continuous linear maps that agree on the pure tensors are equal. -/
theorem hom_ext [TopologicalSpace G] [T2Space G] {L L' : TensorSections r l U →L[ℝ] G}
    (h : ∀ x y, L (tmul x y) = L' (tmul x y)) : L = L' := Modulo.hom_ext _ h

/-- Linear maps that are bounded together on the pure tensors are small together near zero. -/
theorem eventually_forall_seminorm_le [TopologicalSpace G] {ι : Type*} {p : Seminorm ℝ G}
    (hp : Continuous p) {L : ι → TensorSections r l U →L[ℝ] G} {q : Seminorm ℝ (V.sections U)}
    {q' : Seminorm ℝ (V'.sections U)} (hq : Continuous q) (hq' : Continuous q')
    (h : ∀ i x y, p (L i (tmul x y)) ≤ q x * q' y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : TensorSections r l U), ∀ i, p (L i t) ≤ ε :=
  Modulo.eventually_forall_seminorm_le hp hq hq' h hε

section Lift

variable [UniformSpace G] [IsUniformAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
  [CompleteSpace G] [T0Space G] (B : V.sections U →ₗ[ℝ] V'.sections U →ₗ[ℝ] G)
  (hB : Continuous fun z : V.sections U × V'.sections U => B z.1 z.2)
  (h : ∀ (a : S.functions U) x y, B x (a • y) = B (V.smulRight a x) y)
  (h' : ∀ a x y, B (r.app U x a) y = B x (l.app U a y))

/-- The continuous linear map of a balanced continuous bilinear map. -/
def lift : TensorSections r l U →L[ℝ] G :=
  Modulo.lift B hB (Submodule.span_le.2 (by
    rintro _ (⟨a, x, y, rfl⟩ | ⟨c, x, y, rfl⟩)
    exacts [(map_sub (TensorProduct.lift B) _ _).trans (sub_eq_zero.2 (h a x y)),
      (map_sub (TensorProduct.lift B) _ _).trans (sub_eq_zero.2 (h' c x y))]))

theorem lift_tmul (x y) : lift B hB h h' (tmul x y) = B x y := Modulo.lift_tmul B hB _ x y

end Lift

section Map

variable {U₁ : Opens S.space} (L : V.sections U →ₗ[ℝ] V.sections U₁)
  (L' : V'.sections U →ₗ[ℝ] V'.sections U₁) (hL : Continuous L) (hL' : Continuous L')
  (h : ∀ (a : S.functions U) x y, (tmul (L x) (L' (a • y)) : TensorSections r l U₁) =
    tmul (L (V.smulRight a x)) (L' y))
  (h' : ∀ a x y, (tmul (L (r.app U x a)) (L' y) : TensorSections r l U₁) =
    tmul (L x) (L' (l.app U a y)))

/-- The tensor product of two continuous linear maps. -/
def map : TensorSections r l U →L[ℝ] TensorSections r l U₁ :=
  lift (tmul.compl₁₂ L L') (by
    simp only [LinearMap.compl₁₂_apply]
    exact continuous_tmul (hL.comp continuous_fst) (hL'.comp continuous_snd))
    (by simpa only [LinearMap.compl₁₂_apply] using h)
    (by simpa only [LinearMap.compl₁₂_apply] using h')

theorem map_tmul (x y) : map L L' hL hL' h h' (tmul x y) = tmul (L x) (L' y) :=
  lift_tmul _ _ _ _ x y

end Map

/-- The restriction of sections. -/
def restrict {U₁ : Opens S.space} (h : U₁ ≤ U) : TensorSections r l U →L[ℝ] TensorSections r l U₁ :=
  map (V.restrict h) (V'.restrict h) (V.continuous_restrict h) (V'.continuous_restrict h)
    (fun a x y => by rw [V'.restrict_smul, tmul_smul, V.restrict_smulRight])
    (fun a x y => by rw [← r.natural, tmul_app, l.natural])

theorem restrict_tmul {U₁ : Opens S.space} (h : U₁ ≤ U) (x : V.sections U) (y : V'.sections U) :
    restrict h (tmul x y : TensorSections r l U) = tmul (V.restrict h x) (V'.restrict h y) :=
  map_tmul _ _ _ _ _ _ x y

/-- The grading involution. -/
def parity : TensorSections r l U →L[ℝ] TensorSections r l U :=
  map (V.parity U) (V'.parity U) (V.continuous_parity U) (V'.continuous_parity U)
    (fun a x y => by rw [V'.parity_smul, tmul_smul, V.parity_smulRight])
    (fun a x y => by rw [r.app_parity, tmul_app, l.app_parity])

theorem parity_tmul (x : V.sections U) (y : V'.sections U) :
    parity (tmul x y : TensorSections r l U) = tmul (V.parity U x) (V'.parity U y) :=
  map_tmul _ _ _ _ _ _ x y

/-- The multiplication by a function. -/
def act (a : S.functions U) : TensorSections r l U →L[ℝ] TensorSections r l U :=
  map (Algebra.lsmul ℝ ℝ (V.sections U) a) .id (V.continuous_const_smul U a) continuous_id
    (fun b x y => (tmul_smul b _ y).trans (congrArg (tmul · y) (V.smulRight_smul b a x)))
    (fun b x y => (congrArg (tmul · y) (r.app_smul_left U a x b)).symm.trans (tmul_app b _ y))

theorem act_tmul (a : S.functions U) (x : V.sections U) (y : V'.sections U) :
    act a (tmul x y : TensorSections r l U) = tmul (a • x) y := map_tmul _ _ _ _ _ _ x y

instance : Module (S.functions U) (TensorSections r l U) where
  smul a t := act a t
  one_smul := DFunLike.congr_fun (hom_ext (L := act (1 : S.functions U))
    (L' := .id ℝ (TensorSections r l U)) fun x y => by rw [act_tmul, one_smul]; rfl)
  mul_smul a b := DFunLike.congr_fun (hom_ext (L := act (a * b)) (L' := (act a).comp (act b))
    fun x y => by rw [act_tmul, mul_smul, ContinuousLinearMap.comp_apply, act_tmul, act_tmul])
  smul_zero a := map_zero (act a)
  smul_add a := map_add (act a)
  add_smul a b := DFunLike.congr_fun (hom_ext (L := act (a + b)) (L' := act a + act b)
    fun x y => by
      rw [act_tmul, add_smul, map_add, LinearMap.add_apply, add_apply, act_tmul, act_tmul])
  zero_smul := DFunLike.congr_fun (hom_ext (L := act 0) (L' := 0) fun x y => by
    rw [act_tmul, zero_smul, map_zero]; rfl)

theorem smul_tmul (a : S.functions U) (x : V.sections U) (y : V'.sections U) :
    a • (tmul x y : TensorSections r l U) = tmul (a • x) y := act_tmul a x y

instance : IsScalarTower ℝ (S.functions U) (TensorSections r l U) where
  smul_assoc c a := DFunLike.congr_fun (hom_ext (L := act (c • a)) (L' := c • act a) fun x y => by
    rw [act_tmul, smul_assoc, map_smul, LinearMap.smul_apply, smul_apply, act_tmul])

/-- Small functions multiply small sections to small ones, uniformly. -/
theorem exists_eventually_forall_le {p : Seminorm ℝ (TensorSections r l U)} (hp : Continuous p) :
    ∃ N ∈ @nhds _ (functionsTopology S U) (0 : S.functions U), ∀ ε > 0,
      ∀ᶠ t in 𝓝 (0 : TensorSections r l U), ∀ a : N, p (a.1 • t) ≤ ε := by
  let := functionsTopology S U
  have := isTopologicalAddGroup_functions U
  have := continuousSMul_functions U
  have := locallyConvexSpace_functions U
  obtain ⟨q, q', hq, hq', h⟩ := ProjectiveTensorProduct.exists_seminorm_bound
    (tmul : V.sections U →ₗ[ℝ] V'.sections U →ₗ[ℝ] TensorSections r l U)
    (continuous_tmul continuous_fst continuous_snd).continuousAt hp
  obtain ⟨q₀, q₁, h₀, h₁, h₂⟩ := ProjectiveTensorProduct.exists_seminorm_bound
    (Algebra.lsmul ℝ ℝ (V.sections U) : S.functions U →ₐ[ℝ] _).toLinearMap
    (V.continuous_smul U).continuousAt hq
  have hN : ∀ᶠ a in 𝓝 (0 : S.functions U), q₀ a < 1 :=
    h₀.continuousAt.eventually_lt continuousAt_const ((map_zero q₀).trans_lt one_pos)
  refine ⟨{a | q₀ a < 1}, hN, fun ε hε => ?_⟩
  refine eventually_forall_seminorm_le hp (L := fun a : {a | q₀ a < 1} => act a.1) h₁ hq'
    (fun a x y => ?_) hε
  refine (congrArg p (act_tmul a.1 x y)).trans_le ((h _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((h₂ a.1 x).trans (mul_le_of_le_one_left (apply_nonneg _ _) a.2.le)) (apply_nonneg _ _)

/-- The multiplication by functions is continuous in both arguments. -/
theorem continuous_smul :
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (functionsTopology S U) inferInstance) _
      fun p : S.functions U × TensorSections r l U => p.1 • p.2 := by
  let := functionsTopology S U
  have := isTopologicalAddGroup_functions U
  have hT := PolynormableSpace.withSeminorms ℝ (TensorSections r l U)
  have key (t : TensorSections r l U) : ContinuousAt (fun a : S.functions U => a • t) 0 := by
    refine induction_on (P := fun t => ContinuousAt (fun a : S.functions U => a • t) 0) t
      (isClosed_of_closure_subset fun t ht => (hT.tendsto_nhds _ _).2 fun p ε hε => ?_)
      (fun x y => ?_) fun t t' h h' => by simp only [smul_add]; exact h.add h'
    · obtain ⟨N, hN, h⟩ := exists_eventually_forall_le p.2
      have h0 := h (ε / 2) (half_pos hε)
      rw [← sub_self t] at h0
      obtain ⟨t', h1 : ∀ a : N, p.1 (a.1 • (t - t')) ≤ ε / 2, h2⟩ := mem_closure_iff_nhds.1 ht _
        ((continuous_const.sub continuous_id).continuousAt.eventually h0)
      filter_upwards [hN, (hT.tendsto_nhds _ _).1 h2 p (ε / 2) (half_pos hε)] with a ha h3
      rw [zero_smul, sub_zero] at h3 ⊢
      rw [← sub_add_cancel t t', smul_add]
      exact (map_add_le_add p.1 _ _).trans_lt (by linarith [h1 ⟨a, ha⟩])
    · simp only [smul_tmul]
      exact (continuous_tmul ((V.continuous_smul U).comp (continuous_id.prodMk continuous_const))
        continuous_const).continuousAt
  refine continuous_of_continuousAt_zero₂
    (AddMonoidHom.smul : S.functions U →+ TensorSections r l U →+ TensorSections r l U)
    ((hT.tendsto_nhds _ _).2 fun p ε hε => ?_) (fun a => (act a).continuous.continuousAt) key
  obtain ⟨N, hN, h⟩ := exists_eventually_forall_le p.2
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hN (h (ε / 2) (half_pos hε))] with x hx
  simpa using (hx.2 ⟨x.1, hx.1⟩).trans_lt (half_lt_self hε)

end TensorSections

end Supermanifold.ModuleSheaf

end
