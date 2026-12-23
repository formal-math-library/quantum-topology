/-
Push-forward of forms on the states at the points of curves under diffeomorphisms.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Image

/-!
# Push-forward of forms

A diffeomorphism of marked surfaces which carries the weights renumbers the factors of the state
spaces.  The push-forward of a form is its composite with this renumbering: it carries vacua of a
curve to vacua of an image and intertwines the operators of motions.

## Main definitions and results

* `FarTopology.ConformalBlocks.pullTensor`, `FarTopology.ConformalBlocks.pushForm`.
* `FarTopology.ConformalBlocks.isPushforward_iff`: the push-forward is `pushForm`.
* `FarTopology.ConformalBlocks.pushForm_mem_vacua`: vacua go to vacua.
* `FarTopology.ConformalBlocks.pullTensor_connectionOperator`: the operators correspond.
* `FarTopology.ConformalBlocks.IsPropagation.pushForm`: propagation is respected.
-/

open Filter Topology BordismB BordismB.MarkedSurface CFT LieAlgebra
open scoped TensorProduct Manifold ContDiff

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S T U : MarkedSurface} {m m' : ℕ}
  {φ : Morphism.MarkedDiffeo S T} {l : S.points → Weight N K} {l' : T.points → Weight N K}

/-- A map natural in the weight commutes with the identification of modules of equal weights. -/
theorem moduleCast_natural (F : ∀ w : Weight N K, Module.End ℂ (slModule hN w)) {w w' : Weight N K}
    (h : w = w') (x : slModule hN w) : moduleCast hN h (F w x) = F w' (moduleCast hN h x) := by
  subst h
  rfl

/-- Identifications of modules of equal weights compose. -/
theorem moduleCast_trans {w w' w'' : Weight N K} (h : w = w') (h' : w' = w'')
    (x : slModule hN w) : moduleCast hN h' (moduleCast hN h x) = moduleCast hN (h.trans h') x := by
  subst h h'
  rfl

/-- Casts of pairs compose. -/
theorem map_moduleCast_trans {w w' w'' v v' v'' : Weight N K} (h : w = w') (h' : w' = w'')
    (g : v = v') (g' : v' = v'') (z : slModule hN w ⊗[ℂ] slModule hN v) :
    TensorProduct.map (moduleCast hN h').toLinearMap (moduleCast hN g').toLinearMap
        (TensorProduct.map (moduleCast hN h).toLinearMap (moduleCast hN g).toLinearMap z) =
      TensorProduct.map (moduleCast hN (h.trans h')).toLinearMap
        (moduleCast hN (g.trans g')).toLinearMap z := by
  subst h h' g g'
  simp [moduleCast]

/-- The weights at corresponding indices agree. -/
theorem pointWeight_indexEquiv
    (hl : ∀ p : S.points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (i : PointIndex S m) :
    pointWeight hN l' (indexEquiv φ m i) = pointWeight hN l i := by
  rcases i with p | k
  · exact hl p
  · rfl

variable (hN φ l l')
  (hl : ∀ p : S.points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)

/-- The renumbering of the factors of the state space along a diffeomorphism. -/
def pullTensor : StateSpace hN l' m ≃ₗ[ℂ] StateSpace hN l m :=
  (PiTensorProduct.reindex ℂ (fun i => slModule hN (pointWeight hN l' i))
      (indexEquiv φ m).symm).trans
    (PiTensorProduct.congr fun i => moduleCast hN (pointWeight_indexEquiv hl i))

/-- The push-forward of forms along a diffeomorphism. -/
def pushForm : Module.Dual ℂ (StateSpace hN l m) ≃ₗ[ℂ] Module.Dual ℂ (StateSpace hN l' m) :=
  (pullTensor hN φ l l' hl).dualMap

variable {hN φ l l'}

/-- The renumbering of a pure tensor. -/
theorem pullTensor_tprod (u : ∀ i, slModule hN (pointWeight hN l' i)) :
    pullTensor hN φ l l' hl (PiTensorProduct.tprod ℂ u) = PiTensorProduct.tprod ℂ
      fun i => moduleCast hN (pointWeight_indexEquiv hl i) (u (indexEquiv φ m i)) := by
  rw [pullTensor, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod]
  exact PiTensorProduct.congr_tprod _ _

/-- **The push-forward relation** is the map `pushForm`. -/
theorem isPushforward_iff {Φ : Module.Dual ℂ (StateSpace hN l m)}
    {Φ' : Module.Dual ℂ (StateSpace hN l' m)} :
    IsPushforward hN φ l l' hl Φ Φ' ↔ Φ' = pushForm hN φ l l' hl Φ := by
  refine ⟨fun h => PiTensorProduct.ext (MultilinearMap.ext fun u => ?_), ?_⟩
  · exact (h (fun i => moduleCast hN (pointWeight_indexEquiv hl i) (u (indexEquiv φ m i))) u
      (fun _ => rfl) fun _ => rfl).trans (congrArg Φ (pullTensor_tprod hl u)).symm
  · rintro rfl u u' h₁ h₂
    refine congrArg Φ ((pullTensor_tprod hl u').trans
      (congrArg _ (funext fun i => ?_)))
    rcases i with p | k
    · exact h₁ p
    · exact h₂ k

/-- The renumbering commutes with maps of the factors which correspond. -/
theorem pullTensor_map {f : ∀ i, Module.End ℂ (slModule hN (pointWeight (m := m) hN l i))}
    {f' : ∀ i, Module.End ℂ (slModule hN (pointWeight (m := m) hN l' i))}
    (hf : ∀ i x, moduleCast hN (pointWeight_indexEquiv hl i) (f' (indexEquiv φ m i) x) =
      f i (moduleCast hN (pointWeight_indexEquiv hl i) x))
    (v : StateSpace hN l' m) :
    pullTensor hN φ l l' hl (PiTensorProduct.map f' v) =
      PiTensorProduct.map f (pullTensor hN φ l l' hl v) := by
  suffices h : (pullTensor hN φ l l' hl).toLinearMap ∘ₗ PiTensorProduct.map f' =
      PiTensorProduct.map f ∘ₗ (pullTensor hN φ l l' hl).toLinearMap from LinearMap.congr_fun h v
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, pullTensor_tprod]
  exact congrArg _ (funext fun i => hf i _)

/-- The renumbering commutes with one operator natural in the weight, at corresponding
indices. -/
theorem pullTensor_map_update [DecidableEq (PointIndex S m)] [DecidableEq (PointIndex T m)]
    (F : ∀ w : Weight N K, Module.End ℂ (slModule hN w)) (i : PointIndex S m)
    (v : StateSpace hN l' m) :
    pullTensor hN φ l l' hl (PiTensorProduct.map (Function.update (fun _ => LinearMap.id)
        (indexEquiv φ m i) (F _)) v) =
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (F _))
        (pullTensor hN φ l l' hl v) := by
  refine pullTensor_map hl (fun k x => ?_) v
  rcases eq_or_ne k i with rfl | hk
  · simp only [Function.update_self]
    exact moduleCast_natural F _ x
  · simp [hk]

/-- The renumbering carries the operator of a motion to that of the renumbered series. -/
theorem pullTensor_motionOperator (ℓ : PointIndex T m → LaurentSeries ℂ)
    (v : StateSpace hN l' m) :
    pullTensor hN φ l l' hl (motionOperator hN l' ℓ v) =
      motionOperator hN l (fun i => ℓ (indexEquiv φ m i)) (pullTensor hN φ l l' hl v) := by
  simp only [motionOperator, LinearMap.sum_apply, map_sum]
  rw [← (indexEquiv φ m).sum_comp]
  exact Finset.sum_congr rfl fun i _ => @pullTensor_map_update _ _ _ _ _ _ _ _ _ hl
    (Classical.decEq _) (Classical.decEq _) (fun w => fieldOperator hN w (ℓ (indexEquiv φ m i))) i v

/-- **The renumbering carries the operators of the connection to one another.** -/
theorem pullTensor_connectionOperator (ℓ σ : PointIndex T m → LaurentSeries ℂ)
    (v : StateSpace hN l' m) :
    pullTensor hN φ l l' hl (connectionOperator hN l' ℓ σ v) =
      connectionOperator hN l (fun i => ℓ (indexEquiv φ m i)) (fun i => σ (indexEquiv φ m i))
        (pullTensor hN φ l l' hl v) := by
  simp only [connectionOperator, LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul,
    LinearMap.id_apply, pullTensor_motionOperator hl ℓ]
  rw [(indexEquiv φ m).sum_comp fun j => (σ j * ℓ j).coeff (-1)]

/-- The inverse of a coordinate of an image is the inverse coordinate followed by the map. -/
theorem PointedCurve.IsImage.coordInv_eventuallyEq {c : PointedCurve S m} {c' : PointedCurve T m}
    (h : PointedCurve.IsImage φ c c') (i : PointIndex S m) :
    c'.coordInv (indexEquiv φ m i) =ᶠ[𝓝 0] φ.1 ∘ c.coordInv i := by
  obtain ⟨-, hs, h0⟩ := c.insertion.2 i
  obtain ⟨-, hs', -⟩ := c'.insertion.2 (indexEquiv φ m i)
  have ht : (c.insertion.coord i).target ∈ 𝓝 (0 : ℂ) :=
    h0 ▸ (c.insertion.coord i).open_target.mem_nhds ((c.insertion.coord i).map_source hs)
  have hc : Tendsto (c.insertion.coord i).symm (𝓝 0) (𝓝 (c.insertion.point i)) := by
    rw [← h0]
    have := ((c.insertion.coord i).continuousAt_symm ((c.insertion.coord i).map_source hs)).tendsto
    rwa [(c.insertion.coord i).left_inv hs] at this
  have hφ : Tendsto φ.1 (𝓝 (c.point i)) (𝓝 (c'.point (indexEquiv φ m i))) :=
    h.point_eq i ▸ φ.1.continuous.tendsto _
  filter_upwards [ht, hc.eventually (h.coord_eventuallyEq i),
    (hφ.comp hc).eventually ((c'.insertion.coord _).open_source.mem_nhds hs')] with s hst he hm
  show (c'.insertion.coord (indexEquiv φ m i)).symm s = φ.1 ((c.insertion.coord i).symm s)
  refine (congrArg _ (he.trans ((c.insertion.coord i).right_inv hst)).symm).trans ?_
  exact (c'.insertion.coord _).left_inv hm

/-- **The push-forward of a vacuum of a curve is a vacuum of an image.** -/
theorem pushForm_mem_vacua {c : PointedCurve S m} {c' : PointedCurve T m}
    (h : PointedCurve.IsImage φ c c') {Φ : Module.Dual ℂ (StateSpace hN l m)}
    (hΦ : Φ ∈ vacua hN c l) : pushForm hN φ l l' hl Φ ∈ vacua hN c' l' := by
  let := Classical.decEq (PointIndex S m)
  let := Classical.decEq (PointIndex T m)
  rw [vacua, Submodule.mem_dualAnnihilator] at hΦ ⊢
  intro w hw
  refine hΦ _ ?_
  show (pullTensor hN φ l l' hl).toLinearMap w ∈ _
  induction hw using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb
  | mem w hw =>
    obtain ⟨x, f, e, v, hf, he, rfl⟩ := hw
    refine Submodule.subset_span ⟨x, f ∘ φ.1, fun i => e (indexEquiv φ m i),
      pullTensor hN φ l l' hl v, fun p hp => ?_, fun i => ?_, ?_⟩
    · refine (hf (φ.1 p) fun ⟨j, hj⟩ => ?_).comp p (h.1 p)
      obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective j
      exact hp ⟨i, φ.1.injective ((h.point_eq i).symm.trans hj)⟩
    · filter_upwards [he (indexEquiv φ m i),
        mem_nhdsWithin_of_mem_nhds (h.coordInv_eventuallyEq i)] with s hs hs'
      exact Eq.mp (congrArg (fun z => HasSum _ z) (congrArg f hs')) hs
    · rw [map_sum, ← (indexEquiv φ m).sum_comp]
      exact Finset.sum_congr rfl fun i _ => pullTensor_map_update hl
        (fun w => (slRep hN w).toLieHom
          (AffineLaurent.loop _ _ (e (indexEquiv φ m i) ⊗ₜ x))) i v

/-- **Push-forwards respect propagation of vacua.** -/
theorem IsPropagation.pushForm {j : Fin m ↪ Fin m'} {Φ : Module.Dual ℂ (StateSpace hN l m)}
    {Φ' : Module.Dual ℂ (StateSpace hN l m')} (h : IsPropagation hN j l Φ Φ') :
    IsPropagation hN j l' (ConformalBlocks.pushForm hN φ l l' hl Φ)
      (ConformalBlocks.pushForm hN φ l l' hl Φ') := by
  intro u u' h₁ h₂ h₃
  refine (congrArg Φ' (pullTensor_tprod hl u')).trans (Eq.trans ?_
    (congrArg Φ (pullTensor_tprod hl u)).symm)
  exact h _ _ (fun p => congrArg (moduleCast hN (hl p)) (h₁ (markedEquiv φ p))) h₂ h₃

/-- **Push-forwards compose.** -/
theorem IsPushforward.trans {ψ : Morphism.MarkedDiffeo T U} {l'' : U.points → Weight N K}
    (hl' : ∀ p : T.points, l'' ⟨ψ.1 p, (ψ.2.apply_mem_points_iff p).2 p.2⟩ = l' p)
    {Φ : Module.Dual ℂ (StateSpace hN l m)} {Φ' : Module.Dual ℂ (StateSpace hN l' m)}
    {Φ'' : Module.Dual ℂ (StateSpace hN l'' m)} (h : IsPushforward hN φ l l' hl Φ Φ')
    (h' : IsPushforward hN ψ l' l'' hl' Φ' Φ'') :
    IsPushforward hN (φ.trans ψ) l l''
      (fun p => (hl' (markedEquiv φ p)).trans (hl p)) Φ Φ'' := by
  intro u u'' h₁ h₂
  refine (h' (fun i => moduleCast hN (pointWeight_indexEquiv hl' i) (u'' (indexEquiv ψ m i))) u''
    (fun _ => rfl) fun _ => rfl).trans (h u _ (fun p => ?_) h₂)
  refine Eq.trans ?_ (h₁ p)
  exact moduleCast_trans _ _ _

end FarTopology.ConformalBlocks

end
