/-
Every manifold has a classifying map of its stabilised tangent bundle.
-/
import Canon.Lemmas.Checks.TangentialTypes.GaussMaps
import Canon.Lemmas.Manifold.P1Lift.Classifier

/-!
# Classifying maps of stabilised tangent bundles exist

The bundle `ℝᵏ ⊕ TM` of an oriented manifold, of rank three, has a Gauss map: a family of injective
linear maps of its fibres to `ℝ^∞`.  Their images, with the orientations that they inherit, give a
map to the oriented Grassmannian which classifies the bundle.

## Main results

* `Manifold.P1Fibre.nonempty_tangentClassifier`
-/

open Bundle CobordismProgram Module Set TopCat Topology
open scoped Manifold

noncomputable section

namespace Manifold.P1Fibre

section Core

variable {B ι E : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Z : VectorBundleCore ℝ B E ι) {k d : ℕ} (φ : ((Fin k → ℝ) × E) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

/-- The sum of a trivial bundle and a bundle that is given by a cocycle, in coordinates. -/
def stableCore : VectorBundleCore ℝ B (EuclideanSpace ℝ (Fin d)) ι where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j x := (φ : _ →L[ℝ] _) ∘L
    ((ContinuousLinearMap.id ℝ (Fin k → ℝ)).prodMap (Z.coordChange i j x)) ∘L (φ.symm : _ →L[ℝ] _)
  coordChange_self i x hx v := by
    have h : Z.coordChange i i x = .id ℝ E := ContinuousLinearMap.ext (Z.coordChange_self i x hx)
    simp [h]
  continuousOn_coordChange i j := continuousOn_const.clm_comp
    ((continuousOn_const.prod_mapL ℝ (Z.continuousOn_coordChange i j)).clm_comp continuousOn_const)
  coordChange_comp i j l x hx v := by
    have h := Z.coordChange_comp i j l x hx
    simp [Prod.map, h]

/-- The coordinates of the sum depend continuously on the points of the two bundles. -/
theorem continuous_stableCore : Continuous fun q : (Fin k → ℝ) × TotalSpace E Z.Fiber =>
    (⟨q.2.proj, φ (q.1, q.2.2)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin d)) (stableCore Z φ).Fiber) := by
  refine continuous_iff_continuousAt.2 fun q₀ =>
    (FiberBundle.continuousAt_totalSpace _ _).2 ⟨?_, ?_⟩
  · exact ((FiberBundle.continuous_proj E Z.Fiber).comp continuous_snd).continuousAt
  · have h1 : ContinuousAt (trivializationAt E Z.Fiber q₀.2.proj) q₀.2 :=
      (trivializationAt E Z.Fiber q₀.2.proj).continuousAt
        ((trivializationAt E Z.Fiber q₀.2.proj).mem_source.2 (mem_baseSet_trivializationAt _ _ _))
    have h2 : ContinuousAt (fun q : (Fin k → ℝ) × TotalSpace E Z.Fiber =>
        φ (q.1, (trivializationAt E Z.Fiber q₀.2.proj q.2).2)) q₀ :=
      φ.continuous.continuousAt.comp (continuousAt_fst.prodMk
        (continuousAt_snd.comp (ContinuousAt.comp h1 continuousAt_snd)))
    refine h2.congr (.of_forall fun q => ?_)
    change _ = φ (((ContinuousLinearMap.id ℝ (Fin k → ℝ)).prodMap (Z.coordChange
      (Z.indexAt q.2.proj) (Z.indexAt q₀.2.proj) q.2.proj)) (φ.symm (φ (q.1, q.2.2))))
    rw [φ.symm_apply_apply]
    rfl

end Core

section Basis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k n m : ℕ}

/-- The standard basis of `ℝᵏ` followed by a basis of `V`. -/
def stabilizedBasis (h : k + n = m) (b : Basis (Fin n) ℝ V) : Basis (Fin m) ℝ ((Fin k → ℝ) × V) :=
  ((Pi.basisFun ℝ (Fin k)).prod b).reindex (finSumFinEquiv.trans (finCongr h))

/-- The determinant of the change of the basis of `V` is that of the change of the longer basis. -/
theorem det_stabilizedBasis (h : k + n = m) (b c : Basis (Fin n) ℝ V) :
    (stabilizedBasis h b).det (stabilizedBasis h c) = b.det c := by
  rw [Basis.det_apply, Basis.det_apply]
  have h1 : (stabilizedBasis h b).toMatrix (stabilizedBasis h c) =
      (Matrix.fromBlocks 1 0 0 (b.toMatrix c)).reindex (finSumFinEquiv.trans (finCongr h))
        (finSumFinEquiv.trans (finCongr h)) := by
    ext i j
    obtain ⟨i, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
    rw [stabilizedBasis, stabilizedBasis, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Basis.toMatrix_apply,
      Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Basis.prod_repr_inl, Basis.toMatrix_apply, Matrix.one_apply, Pi.single_apply]
  rw [h1, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- The orientation of `ℝᵏ × V` that an orientation of `V` gives. -/
theorem exists_stabilizedOrientation (h : k + n = m) (b₀ : Basis (Fin n) ℝ V)
    (o : _root_.Orientation ℝ V (Fin n)) : ∃ O : _root_.Orientation ℝ ((Fin k → ℝ) × V) (Fin m),
      ∀ b : Basis (Fin n) ℝ V, (stabilizedBasis h b).orientation = O ↔ b.orientation = o := by
  have key (b : Basis (Fin n) ℝ V) : (stabilizedBasis h b).orientation =
      (stabilizedBasis h b₀).orientation ↔ b.orientation = b₀.orientation := by
    rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos, det_stabilizedBasis]
  rcases b₀.orientation_eq_or_eq_neg o with rfl | rfl
  · exact ⟨_, key⟩
  · refine ⟨-(stabilizedBasis h b₀).orientation, fun b => ?_⟩
    rw [← Basis.orientation_ne_iff_eq_neg, ← Basis.orientation_ne_iff_eq_neg, Ne, Ne, key]

end Basis

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- The vectors of the longer basis. -/
theorem stabilizedBasis_apply {k : ℕ} (h : k + finrank ℝ E = 3) {x : M}
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (j : Fin 3) :
    stabilizedBasis h b j = stabilizedFrame h b j := by
  rw [stabilizedBasis, Basis.reindex_apply, stabilizedFrame, Equiv.symm_trans_apply]
  change _ = Fin.append _ _ ((finCongr h).symm j)
  induction (finCongr h).symm j using Fin.addCases with
  | left i => simp
  | right i => simp

variable (I M) in
/-- The bundle `ℝᵏ ⊕ TM` has a Gauss map. -/
theorem exists_gaussMap [T2Space M] [SigmaCompactSpace M] {k : ℕ} (h : k + finrank ℝ E = 3) :
    ∃ G : ∀ x : M, ((Fin k → ℝ) × TangentSpace I x) →ₗ[ℝ] ℕ →₀ ℝ,
      (∀ x, Function.Injective (G x)) ∧
      (∀ n, Continuous fun q : (Fin k → ℝ) × TangentBundle I M => G q.2.proj (q.1, q.2.2) n) ∧
      ∀ x₀, ∃ q, ∀ᶠ x in 𝓝 x₀, ∀ v n, q ≤ n → G x v n = 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let φ : ((Fin k → ℝ) × E) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [h])
  let ξ : VectorBundleOfRank ℝ M 3 := { E := (stableCore (tangentBundleCore I M) φ).Fiber }
  obtain ⟨g, hg⟩ := Checks.TangentialTypes.exists_isGaussMap ξ
  exact ⟨fun x => g x ∘ₗ φ.toLinearMap, fun x => (hg.injective x).comp φ.injective,
    fun n => (hg.continuous_coord n).comp (continuous_stableCore (tangentBundleCore I M) φ),
    fun x₀ => (hg.exists_bound x₀).imp fun q hq => hq.mono fun x hx v n hn => hx _ n hn⟩

omit [FiniteDimensional ℝ E] in
/-- Near every point an oriented manifold has a continuous frame which is positive at all points or
at none. -/
theorem exists_localFrame (o : Orientation I M) (x₀ : M)
    (b₀ : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀)) :
    ∃ U ∈ 𝓝 x₀, ∃ b : ∀ t : U, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I t.1),
      (∀ j, Continuous fun t : U => (⟨t.1, b t j⟩ : TangentBundle I M)) ∧
        ∀ t, (b t).orientation = o.toFun t.1 ↔ b₀.orientation = o.toFun x₀ := by
  let τ := trivializationAt E (TangentSpace I) x₀
  obtain ⟨U, hU, hUo, hx₀⟩ := eventually_nhds_iff.1 ((o.locally_const x₀).and
    (τ.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)))
  choose A hA ho using fun t : U => (hU t t.2).1
  refine ⟨U, hUo.mem_nhds hx₀, fun t => b₀.map (A t).symm, fun j => ?_, fun t => ?_⟩
  · have h1 : Continuous fun t : U => τ.toOpenPartialHomeomorph.symm (t.1, b₀ j) :=
      τ.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_subtype_val.prodMk continuous_const) fun t => by
          rw [τ.target_eq]
          exact ⟨(hU t t.2).2, mem_univ _⟩
    refine h1.congr fun t => ?_
    have h2 : τ ⟨t.1, (A t).symm (b₀ j)⟩ = (t.1, b₀ j) :=
      Prod.ext rfl ((hA t _).symm.trans ((A t).apply_symm_apply _))
    exact (congrArg τ.toOpenPartialHomeomorph.symm h2.symm).trans
      (τ.toOpenPartialHomeomorph.left_inv (τ.mem_source.2 (hU t t.2).2))
  · have h1 : (b₀.map (A t).symm).orientation = o.toFun t.1 ↔
        _root_.Orientation.map _ (A t) (b₀.map (A t).symm).orientation = o.toFun x₀ := by
      rw [← ho t]
      exact (_root_.Orientation.map _ (A t)).injective.eq_iff.symm
    refine h1.trans ?_
    rw [← Basis.orientation_map, show (b₀.map (A t).symm).map (A t) = b₀ from
      Basis.eq_of_apply_eq fun j => by simp]

/-- **Every manifold has a classifying map** of its stabilised tangent bundle. -/
theorem nonempty_tangentClassifier [T2Space M] [SigmaCompactSpace M] (o : Orientation I M) {k : ℕ}
    (h : k + finrank ℝ E = 3) : Nonempty (TangentClassifier o k) := by
  obtain ⟨G, hG, hc, hb⟩ := exists_gaussMap I M h
  choose O hO using fun x : M => exists_stabilizedOrientation (V := TangentSpace I x) h
    (finBasis ℝ E) (o.toFun x)
  let e (x : M) := LinearEquiv.ofInjective (G x) (hG x)
  let B (x : M) : Basis (Fin 3) ℝ ((Fin k → ℝ) × TangentSpace I x) :=
    (stabilizedBasis h (finBasis ℝ E)).adjustToOrientation (O x)
  have hB (x : M) : (B x).orientation = O x := Basis.orientation_adjustToOrientation _ _
  let F (x : M) : infiniteOrientedGrassmannian 3 := planeOf ((B x).map (e x))
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨q, hq⟩ := hb x₀
    obtain ⟨U, hU, b, hbc, hbo⟩ := exists_localFrame o x₀ (finBasis ℝ E)
    refine ContinuousOn.continuousAt ?_ (Filter.inter_mem hU hq)
    rw [continuousOn_iff_continuous_domRestrict]
    let S : Set M := U ∩ {x | ∀ v n, q ≤ n → G x v n = 0}
    let a (t : S) := stabilizedBasis h (b ⟨t, t.2.1⟩)
    obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝˣ, ∀ t, ((a t).unitsSMul s).orientation = O t := by
      have h1 (t : S) := (hO t _).trans (hbo ⟨t, t.2.1⟩)
      by_cases hP : (finBasis ℝ E).orientation = (o.toFun x₀ : _root_.Orientation ℝ E _)
      · refine ⟨1, fun t => Eq.trans (congrArg _ ?_) ((h1 t).2 hP)⟩
        exact Basis.eq_of_apply_eq fun j => ((a t).unitsSMul_apply j).trans (one_smul ℝˣ _)
      · refine ⟨Function.update 1 0 (-1), fun t => ?_⟩
        rw [Basis.orientation_neg_single]
        exact ((Basis.orientation_ne_iff_eq_neg _ _).1 fun h2 => hP ((h1 t).1 h2.symm)).symm
    let v (t : S) (j : Fin 3) : EuclideanSpace ℝ (Fin q) :=
      WithLp.toLp 2 fun m : Fin q => s j * G t (a t j) m
    have hv : Continuous v := continuous_pi fun j => (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun m => by
        have h1 : Continuous fun t : S => ((a t j).1, (⟨t.1, (a t j).2⟩ : TangentBundle I M)) := by
          simp only [a, stabilizedBasis_apply, stabilizedFrame]
          induction Fin.cast h.symm j using Fin.addCases with
          | left i =>
            simp only [Fin.append_left]
            exact continuous_const.prodMk
              ((Trivialization.continuous_zeroSection ℝ).comp continuous_subtype_val)
          | right i =>
            simp only [Fin.append_right]
            exact continuous_const.prodMk
              ((hbc i).comp (continuous_subtype_val.subtype_mk fun t => t.2.1))
        exact continuous_const.mul ((hc m).comp h1))
    have hvc (t : S) (j : Fin 3) : finiteCoordinates q (v t j) = G t ((a t).unitsSMul s j) := by
      ext m
      rw [finiteCoordinates_apply, Basis.unitsSMul_apply]
      split
      · exact (congrArg (fun w : ℕ →₀ ℝ => w m) ((G t).map_smul (s j : ℝ) (a t j))).symm
      · next hm => exact (t.2.2 _ m (not_lt.1 hm)).symm
    have hvi (t : S) : LinearIndependent ℝ (v t) := by
      refine LinearIndependent.of_comp (finiteCoordinates q) ?_
      rw [show finiteCoordinates q ∘ v t = _ from funext (hvc t)]
      exact ((a t).unitsSMul s).linearIndependent.map' (G t) (LinearMap.ker_eq_bot.2 (hG t))
    have hFt (t : S) : F t = orientedSpan (fun j => finiteCoordinates q (v t j))
        (independent_finiteCoordinates (hvi t)) := by
      have h1 : ((B t).map (e t)).orientation (M := LinearMap.range (G t)) =
          (((a t).unitsSMul s).map (e t)).orientation (M := LinearMap.range (G t)) := by
        rw [Basis.orientation_map, Basis.orientation_map, hB, hs]
      obtain ⟨g, hg, h2⟩ := (Basis.orientation_eq_iff_exists_matrix _ _).1 h1
      refine planeOf_eq_iff.2 ⟨g, hg, fun j => Eq.trans ?_ (h2 j)⟩
      exact (congrArg Subtype.val (Basis.span_apply _ j)).trans (hvc t j)
    have h1 := continuous_plane.comp (continuous_framed hv hvi
      (A := fun _ => ⟨1, 1, one_pos, by simp⟩) continuous_const)
    exact h1.congr fun t => (hFt t).symm
  refine ⟨⟨F, hF⟩, e, ?_, h, fun x b => ⟨(stabilizedBasis h b).map (e x), fun j => ?_, ?_⟩⟩
  · exact continuous_induced_rng.2 ((hF.comp ((FiberBundle.continuous_proj E
      (TangentSpace I)).comp continuous_snd)).prodMk (continuous_pi hc))
  · exact (Basis.map_apply _ _ _).trans (congrArg (e x) (stabilizedBasis_apply h b j))
  · refine Iff.trans ?_ (hO x b)
    have h1 : ((stabilizedBasis h b).map (e x)).orientation (M := LinearMap.range (G x)) =
        ((B x).map (e x)).orientation (M := LinearMap.range (G x)) ↔
          (stabilizedBasis h b).orientation = (B x).orientation := by
      rw [Basis.orientation_map, Basis.orientation_map]
      exact (_root_.Orientation.map (Fin 3) (e x)).injective.eq_iff
    exact h1.trans (by rw [hB]; rfl)

end Manifold

end Manifold.P1Fibre
