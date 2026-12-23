/-
The sewing tensors read at the two branches, and the independence of their leading terms.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Reindex
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Compatible
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.SlModule
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Connection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Branches
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Collapsed

/-!
# The leading terms of the sewn series

The points of a curve on the surface which is glued are the two branches and the points of the
glued surface.  Read so, the value of a vacuum at a sewing tensor is its pairing at the branches
with values in forms of the glued surface.  When each component has a further point, the values at
the sewing tensors of degree zero of vacua for different labels are independent.

## Main definitions

* `FarTopology.ConformalBlocks.branchIndex`: the points under the branches and the other points.

## Main results

* `FarTopology.ConformalBlocks.branchForm_branchValue`.
* `FarTopology.ConformalBlocks.eq_zero_of_sum_sewingTensor_zero`.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Relabel

variable {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)]

/-- A tensor put at the two branches is, relabelled, the tensor put at their two indices. -/
theorem reindex_symm_branchInsert (e : Option (Option κ) ≃ ι) (u : ∀ i, H i)
    (z : H (e (some none)) ⊗[ℂ] H (e none)) :
    (PiTensorProduct.reindex ℂ H e.symm).symm
        (branchInsert (fun k => H (e k)) z
          (PiTensorProduct.tprod ℂ fun k => u (e (some (some k))))) =
      insertPair (fun h => Option.some_ne_none _ (e.injective h)) u z := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  induction z with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [branchInsert_tmul, insertNone_tprod (H := fun k => H (e (some k))), insertNone_tprod]
    refine Eq.trans ?_ (PiTensorProduct.reindex_tprod (R := ℂ) (s := H) e.symm _).symm
    refine congrArg _ (funext fun k => ?_)
    have hne : ∀ {x y : Option (Option κ)}, x ≠ y → e x ≠ e y := fun h h' => h (e.injective h')
    rcases k with _ | _ | k
    · exact (Function.update_self _ _ _).symm
    · exact ((Function.update_of_ne (hne (Option.some_ne_none _)) _ _).trans
        (Function.update_self _ _ _)).symm
    · exact ((Function.update_of_ne (hne (Option.some_ne_none _)) _ _).trans
        (Function.update_of_ne (hne fun h => Option.some_ne_none k (Option.some_injective _ h))
          _ _)).symm

variable [Fintype κ] [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {β : LinearMap.BilinForm ℂ g} {hβ : β.lieInvariant g} {hβs : β.IsSymm} {ℓ : ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

omit [DecidableEq κ] [Fintype κ] [DecidableEq ι] in
/-- The relations do not depend on the decision of equality of indices. -/
theorem mem_dualAnnihilator_conformalRelations_congr (d d' : DecidableEq ι)
    (P : InsertionData X ι) (ρ : ∀ i, AffineLaurent.LevelModule hβ hβs ℓ (H i))
    {φ : Module.Dual ℂ (⨂[ℂ] i, H i)}
    (hφ : φ ∈ (@conformalRelations g _ _ β hβ hβs ℓ X _ _ _ ι _ d H _ _ P ρ).dualAnnihilator) :
    φ ∈ (@conformalRelations g _ _ β hβ hβs ℓ X _ _ _ ι _ d' H _ _ P ρ).dualAnnihilator := by
  obtain rfl : d = d' := Subsingleton.elim d d'
  exact hφ

/-- Forms killed by the relations are, relabelled, killed by the relabelled relations. -/
theorem comp_reindex_symm_mem_dualAnnihilator
    (P : InsertionData X ι) (ρ : ∀ i, AffineLaurent.LevelModule hβ hβs ℓ (H i)) (e : κ ≃ ι)
    {φ : Module.Dual ℂ (⨂[ℂ] i, H i)} (hφ : φ ∈ (conformalRelations P ρ).dualAnnihilator) :
    φ ∘ₗ (PiTensorProduct.reindex ℂ H e.symm).symm.toLinearMap ∈
      (conformalRelations (P.reindex e) fun k => ρ (e k)).dualAnnihilator := by
  rw [conformalRelations_eq_tupleRelations, mem_dualAnnihilator_tupleRelations] at hφ ⊢
  intro d hd x
  rw [InsertionData.mem_expansions_reindex] at hd
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := (PiTensorProduct.reindex ℂ H e.symm).surjective t
  have h := tupleAction_reindex ρ e (fun i => d (e.symm i)) x t
  simp only [Equiv.symm_apply_apply] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (hφ _ hd x) t

end Relabel

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The indices of the points of a curve on the surface which is glued: the second branch, the
first branch, and the points under those of the glued surface. -/
def branchIndex (G : S.Glueing p q g S') : Option (Option (PointIndex S' m)) → PointIndex S m
  | none => Sum.inl q
  | some none => Sum.inl p
  | some (some i) => glueingPointIndex G i

/-- Each point is a branch or lies under one point of the glued surface. -/
theorem bijective_branchIndex (G : S.Glueing p q g S') :
    Function.Bijective (branchIndex (m := m) G) := by
  have hne : ∀ y : S'.points, G.collapse y ≠ p ∧ G.collapse y ≠ q := fun y => by
    simpa [not_or] using G.bijOn_collapse.mapsTo ((G.mem_points_iff _).1 y.2).1
  constructor
  · rintro (_ | _ | y | k) (_ | _ | y' | k') h
    all_goals simp only [branchIndex, glueingPointIndex, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq,
      Sum.inr.injEq, id_eq, Subtype.ext_iff] at h
    all_goals first
      | rfl
      | exact absurd h (Subtype.coe_injective.ne G.isGlueingMap.1)
      | exact absurd h.symm (Subtype.coe_injective.ne G.isGlueingMap.1)
      | exact absurd h (hne _).1
      | exact absurd h (hne _).2
      | exact absurd h.symm (hne _).1
      | exact absurd h.symm (hne _).2
      | exact congrArg (some ∘ some ∘ Sum.inl) (Subtype.ext (G.bijOn_collapse.injOn
          ((G.mem_points_iff _).1 y.2).1 ((G.mem_points_iff _).1 y'.2).1 h))
      | exact congrArg (some ∘ some ∘ Sum.inr) (Fin.ext h)
      | exact congrArg (some ∘ some ∘ Sum.inr) h
  · rintro (x | k)
    · rcases eq_or_ne x q with rfl | hq
      · exact ⟨none, rfl⟩
      rcases eq_or_ne x p with rfl | hp
      · exact ⟨some none, rfl⟩
      obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hp hq
      exact ⟨some (some (Sum.inl y)), congrArg Sum.inl (Subtype.ext hy)⟩
    · exact ⟨some (some (Sum.inr k)), rfl⟩

/-- The branches and the other points as all the points. -/
def branchPointEquiv (G : S.Glueing p q g S') :
    Option (Option (PointIndex S' m)) ≃ PointIndex S m :=
  Equiv.ofBijective (branchIndex G) (bijective_branchIndex G)

/-- The weight at a branch or at another point, for the label `μ` at the node. -/
def branchWeight (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K)
    (j : Option (Option (PointIndex S' m))) : Weight N K :=
  pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) (branchPointEquiv G j)

/-- The weights away from the branches are those of the glued surface. -/
theorem branchWeight_some_some (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K)
    (μ : LevelLabel hN K) (i : PointIndex S' m) :
    branchWeight G l μ (some (some i)) =
      pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i := by
  cases i with
  | inl y => exact congrArg LevelLabel.weight (G.label_collapse l μ y _ rfl)
  | inr k => rfl

/-- The weight at the first branch. -/
theorem branchWeight_some_none (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K)
    (μ : LevelLabel hN K) : branchWeight (m := m) G l μ (some none) = μ.weight :=
  congrArg LevelLabel.weight (G.label_left l μ)

/-- The weight at the second branch. -/
theorem branchWeight_none (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K)
    (μ : LevelLabel hN K) : branchWeight (m := m) G l μ none = (LabelSet.dual μ).weight :=
  congrArg LevelLabel.weight (G.label_right l μ)

/-- A change between modules of equal weights is an intertwiner. -/
theorem moduleCast_apply_slRep {w w' : Weight N K} (h : w = w')
    (u : AffineLaurent (slTraceForm N) (slTraceForm_lieInvariant N) (slTraceForm_isSymm N))
    (x : slModule hN w) :
    moduleCast hN h ((slRep hN w).toLieHom u x) =
      (slRep hN w').toLieHom u (moduleCast hN h x) := by
  subst h
  rfl

/-- A form on the tensors at all points, read at the branches and the other points. -/
def branchValue (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K)
    (Ψ : Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m)) :
    Module.Dual ℂ (⨂[ℂ] j, slModule hN (branchWeight (m := m) G l μ j)) :=
  Ψ ∘ₗ (PiTensorProduct.reindex ℂ
    (fun i => slModule hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i))
    (branchPointEquiv G).symm).symm.toLinearMap

open scoped Classical in
/-- A vacuum read at the branches is killed by the relations of the relabelled points. -/
theorem branchValue_mem (G : S.Glueing p q g S') (c : PointedCurve S m)
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K)
    {Ψ : Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m)}
    (hΨ : Ψ ∈ vacua hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))) :
    branchValue G l μ Ψ ∈ (conformalRelations (c.insertion.reindex (branchPointEquiv G))
      fun j => slRep hN (branchWeight G l μ j)).dualAnnihilator := by
  unfold vacua at hΨ
  have hΨ' : Ψ ∈ (conformalRelations c.insertion fun i => slRep hN (pointWeight hN
      (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)).dualAnnihilator := by
    exact mem_dualAnnihilator_conformalRelations_congr (H := fun i => slModule hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)) _ _ _ _ hΨ
  exact comp_reindex_symm_mem_dualAnnihilator (H := fun i => slModule hN
    (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)) c.insertion
    (fun i => slRep hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i))
    (branchPointEquiv G) hΨ'

open scoped Classical in
/-- **Values at the sewing tensors.**  On compatible tensors the value of a form at a sewing
tensor is its pairing at the branches with the sewing element, read on the glued surface. -/
theorem branchForm_branchValue (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) (d : ℤ)
    (Ψ : Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m))
    (u' : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i))
    (hu : ∀ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
        (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u (Sum.inl x)) =
          u' (Sum.inl y))
    (hk : ∀ k, u (Sum.inr k) = u' (Sum.inr k)) :
    branchForm (branchValue G l μ Ψ)
      (fun i => moduleCast hN (branchWeight_some_some G l μ i))
      (TensorProduct.map (moduleCast hN (branchWeight_some_none G l μ).symm).toLinearMap
        (moduleCast hN (branchWeight_none G l μ).symm).toLinearMap (γ μ d))
      (PiTensorProduct.tprod ℂ u') = Ψ (sewingTensor G γ l μ d u) := by
  have hu' : (PiTensorProduct.congr fun i => moduleCast hN
      (branchWeight_some_some (m := m) G l μ i)).symm (PiTensorProduct.tprod ℂ u') =
        PiTensorProduct.tprod ℂ fun i => u (branchPointEquiv G (some (some i))) := by
    refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (PiTensorProduct.congr_tprod _ _).symm)
    refine congrArg _ (funext fun i => ?_)
    cases i with
    | inl y => exact (hu y _ rfl).symm
    | inr k => exact (hk k).symm
  rw [branchForm_apply, hu']
  unfold sewingTensor
  exact congrArg Ψ ((reindex_symm_branchInsert (H := fun i => slModule hN
    (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i))
    (branchPointEquiv G) u _).trans
    (insertPair_congr_decEq _ _ _ _ _))

/-- The sewing element of degree zero is a non-zero tensor of the top levels, also after a change
between modules of equal weights. -/
theorem exists_topInclusion_eq_map_moduleCast {n : ℕ} {hN : 2 ≤ n + 2}
    {w w' v v' : Weight (n + 2) K}
    (hw : w = v) (hw' : w' = v') {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w'}
    (h : IsSewingElements hN w w' γ) :
    ∃ z : topSpace (slRep hN v) ⊗[ℂ] topSpace (slRep hN v'), z ≠ 0 ∧
      TensorProduct.map (moduleCast hN hw).toLinearMap (moduleCast hN hw').toLinearMap (γ 0) =
        topInclusion (slRep hN v) (slRep hN v') z := by
  subst hw hw'
  obtain ⟨z, hz, -⟩ := exists_invariant_topInclusion (isSmoothModule_slRep hN w)
    (isSmoothModule_slRep hN w') h.1 fun m d x => h.2.2.2 m d x
  refine ⟨z, fun h0 => h.2.1 (by rw [hz, h0, map_zero]), ?_⟩
  simp only [moduleCast, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_coe,
    id_eq]
  exact hz

open scoped Classical in
/-- **Independence of the leading terms.**  Let each component have a further point.  When the
values of vacua at the sewing tensors of degree zero sum to zero on all compatible tensors, the
vacua vanish. -/
theorem eq_zero_of_sum_sewingTensor_zero (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    (c : PointedCurve S m)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (l : S'.points → LevelLabel hN K)
    (Ψ : ∀ μ, Module.Dual ℂ
      (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m))
    (hΨ : ∀ μ, Ψ μ ∈ vacua hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))))
    (s : Finset (LevelLabel hN K))
    (h : ∀ (u' : ∀ i, slModule hN
        (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
      (u : ∀ μ i, slModule hN
        (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)),
      (∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
        moduleCast hN
          (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
          (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u μ (Sum.inl x)) =
            u' (Sum.inl y)) →
      (∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k)) →
        ∑ μ ∈ s, Ψ μ (sewingTensor G γ l μ 0 (u μ)) = 0) :
    ∀ μ ∈ s, Ψ μ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hint : ∀ w : Weight (n + 2) K, IsIntegrableModule (slRep hN w)
      ((labelEquiv n K).symm w).1 (slHighestVector hN w) := fun w => by
    obtain ⟨a, rfl⟩ := (labelEquiv n K).surjective w
    rw [Equiv.symm_apply_apply]
    exact isIntegrableModule_slRep hN a
  choose z hz0 hz using fun μ => exists_topInclusion_eq_map_moduleCast
    (branchWeight_some_none (m := m) G l μ).symm (branchWeight_none (m := m) G l μ).symm (hγ μ)
  have hlam : Function.Injective fun μ : LevelLabel hN K =>
      ((labelEquiv n K).symm (branchWeight (m := m) G l μ (some none))).1 := fun μ μ' e => by
    have h' := (labelEquiv n K).symm.injective (Subtype.ext e)
    rw [branchWeight_some_none, branchWeight_some_none] at h'
    exact h'
  obtain ⟨k, hk⟩ := hp p.1
  obtain ⟨k', hk'⟩ := hp q.1
  have hzero := eq_zero_of_sum_branchForm
    (σ := fun μ j => slRep hN (branchWeight G l μ j))
    (τ := fun i => slRep hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
    (c.insertion.reindex (branchPointEquiv G))
    ⟨Sum.inr k, ?_⟩ ⟨Sum.inr k', ?_⟩ (fun _ _ => rfl)
    (fun μ => hint _) (fun μ => hint _)
    (fun μ i => moduleCast hN (branchWeight_some_some G l μ i))
    (fun μ i => moduleCast_apply_slRep _)
    (fun μ => branchValue G l μ (Ψ μ)) (fun μ => branchValue_mem G c l μ (hΨ μ)) hlam s z
    (fun μ _ => hz0 μ) ?_
  · intro μ hμ
    exact LinearMap.ext fun t => by
      have := LinearMap.congr_fun (hzero μ hμ)
        (PiTensorProduct.reindex ℂ _ (branchPointEquiv G).symm t)
      exact ((congrArg (Ψ μ) (LinearEquiv.symm_apply_apply _ t)).symm.trans this).trans
        (LinearMap.zero_apply _)
  · show c.point (Sum.inr k) ∈ connectedComponent (c.point (Sum.inl p))
    exact (congrArg (fun y => c.point (Sum.inr k) ∈ connectedComponent y) (c.point_inl p)).mpr hk
  · show c.point (Sum.inr k') ∈ connectedComponent (c.point (Sum.inl q))
    exact (congrArg (fun y => c.point (Sum.inr k') ∈ connectedComponent y) (c.point_inl q)).mpr hk'
  refine PiTensorProduct.ext (MultilinearMap.ext fun u' => ?_)
  obtain ⟨u, hu, hku⟩ := exists_compatible_tensor G l u'
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.zero_apply, ← hz]
  exact (Finset.sum_congr rfl fun μ _ =>
    branchForm_branchValue G γ l μ 0 (Ψ μ) u' (u μ) (hu μ) (hku μ)).trans (h u' u hu hku)

end FarTopology.ConformalBlocks
