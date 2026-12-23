import Canon.Lemmas.Supergeometry.FlatHom
import Canon.Lemmas.Supergeometry.LocalSections

/-!
# The universal property of the family of linear maps

Every bilinear map from a family and a locally constant family to another locally constant family is
given by the evaluation of linear maps.

## Main results

* `Supermanifold.LocalSystem.existsUnique_operator`: the universal property.
-/

open TopologicalSpace Set Filter Topology Function SuperCommAlgebra
open scoped TensorProduct

noncomputable section

universe u

namespace Supermanifold.LocalSystem

open ModuleSheaf

variable {S : Supermanifold.{u}} {F G : LocalSystem S.space} {s : S.space} {N U : Opens S.space}

/-- Two bilinear maps agree if they do so on the locally constant sections near a point. -/
theorem app_eq_app_of_extend {X V Y : ModuleSheaf S} (β : Bilinear X F.sheaf Y)
    (b : Bilinear V F.sheaf Y) (hN : ∀ t ∈ N, F.IsRegular s t) {x : X.sections N} {v : V.sections N}
    (h : ∀ w, β.app N x (extend hN w) = b.app N v (extend hN w)) (hU : U ≤ N)
    (e : F.sheaf.sections U) :
    β.app U (X.restrict hU x) e = b.app U (V.restrict hU v) e := by
  have h' (w : F.fibre s) :
      β.app N (X.parity N x) (extend hN w) = b.app N (V.parity N v) (extend hN w) := by
    rw [← F.parity_parity s w, ← parity_extend, ← β.app_parity, ← b.app_parity, h]
  obtain ⟨a, rfl⟩ := (isBasis_extend hN (Module.finBasis ℝ _)).exists_eq_sum hU e
  simp only [map_sum, β.app_smul_right, b.app_smul_right, ← X.restrict_parity, ← V.restrict_parity,
    β.natural, b.natural, h, h']

/-- The extension of the evaluation of linear maps to coefficients. -/
theorem tensorMul_id {A : SuperCommAlgebra.{u}} {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [Module.Finite ℝ F] [AddCommGroup G] [Module ℝ G] (P : Module.End ℝ (F →ₗ[ℝ] G))
    (z : A ⊗[ℝ] (F →ₗ[ℝ] G)) (v : F) :
    tensorMul A P .id z (1 ⊗ₜ v) = lTensorHomEquivHomLTensor ℝ F A G z v := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add z z' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a f =>
    rw [lTensorHomEquivHomLTensor_apply]
    exact tensorMul_tmul_one _ a f v

/-- The linear maps of a locally constant family are determined by their values. -/
theorem ext_evaluation (hN : ∀ t ∈ N, F.IsRegular s t) (hU : U ≤ N)
    {x y : (hom F G).sheaf.sections U}
    (h : ∀ w, (evaluation F G).onSections.app U x (F.sheaf.restrict hU (extend hN w)) =
      (evaluation F G).onSections.app U y (F.sheaf.restrict hU (extend hN w))) : x = y := by
  refine Subtype.ext (funext fun t => (lTensorHomEquivHomLTensor ℝ _ _ _).injective
    (LinearMap.ext fun w => ?_))
  obtain ⟨w, rfl⟩ := (hN t.1 (hU t.2)).bijective.2 w
  exact (tensorMul_id _ _ _).symm.trans ((congrFun (congrArg Subtype.val (h w)) t).trans
    (tensorMul_id _ _ _))

theorem continuous_sum_smul {W : ModuleSheaf S} {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {a : X → ι → S.functions N}
    (ha : @Continuous _ _ _ (@Pi.topologicalSpace ι _ fun _ => functionsTopology S N) a)
    (w : ι → W.sections N) : Continuous fun x => ∑ i, a x i • w i := by
  let := functionsTopology S N
  exact continuous_finsetSum _ fun i _ => (W.continuous_smul N).comp
    (((continuous_apply i).comp ha).prodMk continuous_const)

/-- Near every point, a bilinear map is given by the evaluation of linear maps. -/
theorem exists_evaluation_extend (hN : ∀ t ∈ N, (evaluation F G).IsRegular s t) {V : ModuleSheaf S}
    (b : Bilinear V F.sheaf G.sheaf) : ∃ L : V.sections N → (hom F G).sheaf.sections N,
      Continuous L ∧ ∀ v w,
        (evaluation F G).onSections.app N (L v) (extend (fun t ht => (hN t ht).right) w) =
          b.app N v (extend (fun t ht => (hN t ht).right) w) := by
  let := functionsTopology S N
  let e := Module.finBasis ℝ (F.fibre s)
  let g := Module.finBasis ℝ (G.fibre s)
  let c := (isBasis_extend (fun t ht => (hN t ht).target) g N le_rfl).homeomorph
  let d k v := c.symm (b.app N v (extend (fun t ht => (hN t ht).right) (e k)))
  refine ⟨fun v => ∑ k, ∑ i, d k v i •
    extend (fun t ht => (hN t ht).left) ((e.coord k).smulRight (g i)), ?_, fun v =>
    LinearMap.congr_fun (e.ext (f₁ := (evaluation F G).onSections.app N _ ∘ₗ extend _)
      (f₂ := b.app N v ∘ₗ extend _) fun k => ?_)⟩
  · exact continuous_finsetSum _ fun k _ => continuous_sum_smul (c.symm.continuous.comp
      ((b.continuous N).comp (continuous_id.prodMk (continuous_const (y := extend _ (e k)))))) _
  · have hd : b.app N v (extend (fun t ht => (hN t ht).right) (e k)) = ∑ i, d k v i •
        extend (fun t ht => (hN t ht).target) (g i) := (c.apply_symm_apply _).symm.trans
      ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun i _ =>
        congrArg (d k v i • ·) (G.sheaf.restrict_refl N _)))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hd]
    simp only [map_sum, LinearMap.sum_apply, Bilinear.app_smul_left]
    refine (Fintype.sum_eq_single k fun j hj => Finset.sum_eq_zero fun i _ => ?_).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    · refine (congrArg (d j v i • ·) (Product.mul_extend hN _ _)).trans ?_
      have h : (e.coord j).smulRight (g i) (e k) = 0 := by simp [hj.symm]
      exact (congrArg (d j v i • extend _ ·) h).trans (by rw [map_zero, smul_zero])
    · refine congrArg (d k v i • ·) ((Product.mul_extend hN _ _).trans (congrArg (extend _) ?_))
      have h : (e.coord k).smulRight (g i) (e k) = g i := by simp
      exact h

/-- A section and a bilinear map give a unique section of the family of linear maps. -/
theorem existsUnique_evaluation (F G : LocalSystem S.space) {V : ModuleSheaf S}
    (b : Bilinear V F.sheaf G.sheaf) (v : V.sections U) :
    ∃! x : (hom F G).sheaf.sections U, ∀ (W : Opens S.space) (h : W ≤ U) e,
      (evaluation F G).onSections.app W ((hom F G).sheaf.restrict h x) e =
        b.app W (V.restrict h v) e := by
  refine (hom F G).sheaf.existsUnique_of_near (P := fun W hW x => ∀ W' (h : W' ≤ W) e,
    (evaluation F G).onSections.app W' ((hom F G).sheaf.restrict h x) e =
      b.app W' (V.restrict (h.trans hW) v) e) (fun h hW x hx W' h' e => ?_) (fun x hx W hW e => ?_)
      fun s hs => ?_
  · rw [ModuleSheaf.restrict_restrict]
    exact hx W' (h'.trans h) e
  · refine G.sheaf.ext_near fun s hs => ?_
    obtain ⟨N, hN, hs', h⟩ := hx s (hW hs)
    refine ⟨W ⊓ N, inf_le_left, ⟨hs, hs'⟩, ?_⟩
    rw [← Bilinear.natural, ← Bilinear.natural, ModuleSheaf.restrict_restrict, V.restrict_restrict,
      ← h _ inf_le_right, ModuleSheaf.restrict_restrict]
  · obtain ⟨N, hs', hN⟩ := exists_opens ((evaluation F G).eventually_isRegular s)
    have h (t) (ht : t ∈ U ⊓ N) : (evaluation F G).IsRegular s t := hN t ht.2
    refine ⟨U ⊓ N, inf_le_left, ⟨hs, hs'⟩, ?_, fun W hW x y hx hy => ?_⟩
    · obtain ⟨L, -, hL⟩ := exists_evaluation_extend h b
      refine ⟨L (V.restrict inf_le_left v), fun W hW e => (app_eq_app_of_extend _ b
        (fun t ht => (h t ht).right) (hL _) hW e).trans ?_⟩
      rw [V.restrict_restrict]
    · refine ext_evaluation (fun t ht => (hN t ht).right) (hW.trans inf_le_right) fun w => ?_
      rw [← (hom F G).sheaf.restrict_refl W x, ← (hom F G).sheaf.restrict_refl W y, hx W le_rfl,
        hy W le_rfl]

/-- Every bilinear map to a locally constant family is given by the evaluation of linear maps. -/
theorem existsUnique_operator (F G : LocalSystem S.space) {V : ModuleSheaf S}
    (b : Bilinear V F.sheaf G.sheaf) : ∃! L : Operator V (hom F G).sheaf, ∀ U v e,
      (evaluation F G).onSections.app U (L.app U v) e = b.app U v e := by
  choose L hL hu using fun U (v : V.sections U) => existsUnique_evaluation F G b v
  refine ⟨{
    app U :=
      { toFun := L U
        map_add' := fun v v' => (hu U _ _ fun W h e => ?_).symm
        map_smul' := fun c v => (hu U _ _ fun W h e => ?_).symm }
    continuous := fun U => (hom F G).sheaf.continuous_of_near fun s hs => ?_
    natural := fun h v => (hu _ _ _ fun W h' e => ?_).symm
    map_smul := fun U a v => (hu U _ _ fun W h e => ?_).symm
    map_parity := fun U v => (hu U _ _ fun W h e => ?_).symm }, fun U v e => ?_, fun L' hL' => ?_⟩
  · rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hL, hL]
  · rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hL]
    rfl
  · obtain ⟨N, hs', hN⟩ := exists_opens ((evaluation F G).eventually_isRegular s)
    have h (t) (ht : t ∈ U ⊓ N) : (evaluation F G).IsRegular s t := hN t ht.2
    obtain ⟨L', hc, hL'⟩ := exists_evaluation_extend h b
    refine ⟨U ⊓ N, inf_le_left, ⟨hs, hs'⟩, (hc.comp (V.continuous_restrict inf_le_left)).congr
      fun v => ext_evaluation (fun t ht => (h t ht).right) le_rfl fun w => ?_⟩
    exact (hL' _ w).trans (hL U v _ inf_le_left _).symm
  · rw [ModuleSheaf.restrict_restrict, V.restrict_restrict]
    exact hL _ v _ _ e
  · rw [ModuleSheaf.restrict_smul, V.restrict_smul, Bilinear.app_smul_left, Bilinear.app_smul_left]
    exact congrArg (S.restrict h a • ·) (hL U v _ h e)
  · rw [ModuleSheaf.restrict_parity, V.restrict_parity, ← F.sheaf.parity_parity W e,
      ← Bilinear.app_parity, ← Bilinear.app_parity]
    exact congrArg (G.sheaf.parity W) (hL U v _ h _)
  · have := hL U v U le_rfl e
    rwa [ModuleSheaf.restrict_refl, V.restrict_refl] at this
  · ext U v
    exact hu U v _ fun W h e => by rw [← L'.natural, hL']

end Supermanifold.LocalSystem

end
