/-
Fillings between drilled manifolds.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Drilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Filling

/-!
# Filling a drilled circle

A piece drilled along solid tori is filled, at the end of the first of them, to a piece drilled
along the others.

## Main definitions

* `SeibergWitten.TorsionSide.Drilling.filling`

## Main results

* `SeibergWitten.TorsionSide.Drilling.mapH_core_filling`: the core goes to that of the tube.
-/

open scoped Manifold ContDiff Topology
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The lift of a map through an embedding which contains its image. -/
def liftThrough {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} (hg : Topology.IsEmbedding g) (f : C(X, Z))
    (h : ∀ x, f x ∈ range g) : C(X, Y) :=
  ⟨fun x => hg.toHomeomorph.symm ⟨f x, h x⟩,
    hg.toHomeomorph.symm.continuous.comp (f.continuous.subtype_mk h)⟩

/-- Lifting and then embedding gives the map back. -/
theorem comp_liftThrough {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} (hg : Topology.IsEmbedding g) (f : C(X, Z))
    (h : ∀ x, f x ∈ range g) : g.comp (liftThrough hg f h) = f :=
  ContinuousMap.ext fun x => congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨f x, h x⟩)

/-- Left cancellation of orientation-preserving local diffeomorphisms. -/
theorem preserves_of_comp_left {E F G : TorusManifold} {f : C(E.carrier, F.carrier)}
    {g : C(F.carrier, G.carrier)} (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g)
    (hg' : F.orientation.Preserves G.orientation g)
    (h : E.orientation.Preserves G.orientation (g ∘ f)) :
    E.orientation.Preserves F.orientation f := by
  rw [Manifold.Orientation.preserves_iff] at hg' h ⊢
  intro x
  obtain ⟨A, hA, hAo⟩ := h x
  obtain ⟨B, hB, hBo⟩ := hg' (f x)
  refine ⟨A.trans B.symm, fun v => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, hA, hB,
      mfderiv_comp x ((hg (f x)).mdifferentiableAt (by simp))
        ((hf x).mdifferentiableAt (by simp))]
    rfl
  · rw [Manifold.Orientation.map_trans_apply, hAo]
    exact (Equiv.symm_apply_eq (_root_.Orientation.map _ B)).2 hBo.symm

namespace Drilling

variable {M E E' : TorusManifold} {n : ℕ} {T : TorusTubes M (n + 1)}
  (d : Drilling T E) (d' : Drilling T.tail E')

theorem incl_mem_range (x : E.carrier) : d.incl x ∈ range d'.incl := by
  rw [d'.range_incl]
  intro h
  obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
  exact d.range_incl.le (mem_range_self x) (mem_iUnion.2 ⟨i.succ, q, hq, e⟩)

theorem tube_mem_range (q : Circle × ℂ) : T.tube 0 q ∈ range d'.incl := by
  rw [d'.range_incl]
  intro h
  obtain ⟨i, q', -, e⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (T.disjoint_tube (Fin.succ_ne_zero i)) ⟨q', e⟩ ⟨q, rfl⟩

/-- The inclusion of the piece drilled once more. -/
def step : C(E.carrier, E'.carrier) :=
  liftThrough d'.isOpenEmbedding_incl.isEmbedding d.incl (d.incl_mem_range d')

theorem incl_comp_step : d'.incl.comp (d.step d') = d.incl :=
  comp_liftThrough _ _ _

/-- The first solid torus, in the piece drilled along the others. -/
def firstTube : C(Circle × ℂ, E'.carrier) :=
  liftThrough d'.isOpenEmbedding_incl.isEmbedding (T.tube 0) d'.tube_mem_range

theorem incl_comp_firstTube : d'.incl.comp d'.firstTube = T.tube 0 :=
  comp_liftThrough _ _ _

theorem incl_step (x : E.carrier) : d'.incl (d.step d' x) = d.incl x :=
  congrArg (fun f : C(E.carrier, M.carrier) => f x) (d.incl_comp_step d')

theorem incl_firstTube (q : Circle × ℂ) : d'.incl (d'.firstTube q) = T.tube 0 q :=
  congrArg (fun f : C(Circle × ℂ, M.carrier) => f q) d'.incl_comp_firstTube

/-- The end of `E` over an end of `E'`. -/
private def oldEnd (y : Fin E'.numEnds) : {i // i ≠ d.endEquiv (Sum.inl 0)} :=
  ⟨d.endEquiv (Sum.map Fin.succ id (d'.endEquiv.symm y)), fun h => by
    rcases hy : d'.endEquiv.symm y with i | j <;> rw [hy] at h
    · exact Fin.succ_ne_zero i (Sum.inl_injective (d.endEquiv.injective h))
    · exact Sum.inr_ne_inl (d.endEquiv.injective h)⟩

private theorem bijective_oldEnd : Function.Bijective (d.oldEnd d') := by
  refine ⟨fun y y' h => d'.endEquiv.symm.injective ?_, fun ⟨i, hi⟩ => ?_⟩
  · exact (Fin.succ_injective n).sumMap Function.injective_id
      (d.endEquiv.injective (congrArg Subtype.val h))
  · obtain ⟨x, rfl⟩ := d.endEquiv.surjective i
    obtain x | j := x
    · obtain rfl | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ x
      · exact absurd rfl hi
      · exact ⟨d'.endEquiv (Sum.inl k), Subtype.ext (by simp [oldEnd])⟩
    · exact ⟨d'.endEquiv (Sum.inr j), Subtype.ext (by simp [oldEnd])⟩

private theorem step_torusEnd (y : Fin E'.numEnds) (p : Torus × ℝ) :
    d.step d' (E.torusEnd (d.oldEnd d' y).1 p) = E'.torusEnd y p := by
  refine d'.isOpenEmbedding_incl.injective ?_
  obtain ⟨x, rfl⟩ := d'.endEquiv.surjective y
  rw [incl_step, d'.incl_torusEnd,
    show (d.oldEnd d' (d'.endEquiv x)).1 = d.endEquiv (Sum.map Fin.succ id x) by simp [oldEnd],
    d.incl_torusEnd]
  obtain i | j := x <;> rfl

/-- **Filling the first drilled circle.** -/
def filling : TorusFilling E E' where
  incl := d.step d'
  isOpenEmbedding_incl := .of_comp _ d'.isOpenEmbedding_incl
    (by rw [← ContinuousMap.coe_comp, d.incl_comp_step d']; exact d.isOpenEmbedding_incl)
  isLocalDiffeomorph_incl := isLocalDiffeomorph_of_comp_left (d.step d').continuous
    d'.isLocalDiffeomorph_incl
    (by rw [← ContinuousMap.coe_comp, d.incl_comp_step d']; exact d.isLocalDiffeomorph_incl)
  preserves_incl := preserves_of_comp_left
    (isLocalDiffeomorph_of_comp_left (d.step d').continuous d'.isLocalDiffeomorph_incl
      (by rw [← ContinuousMap.coe_comp, d.incl_comp_step d']; exact d.isLocalDiffeomorph_incl))
    d'.isLocalDiffeomorph_incl d'.preserves_incl
    (by rw [← ContinuousMap.coe_comp, d.incl_comp_step d']; exact d.preserves_incl)
  slot := d.endEquiv (Sum.inl 0)
  endEquiv := (Equiv.ofBijective _ (d.bijective_oldEnd d')).symm
  incl_torusEnd i p := by
    obtain ⟨y, rfl⟩ := (d.bijective_oldEnd d').surjective i
    rw [Equiv.ofBijective_symm_apply_apply, d.step_torusEnd d']
  solidTorus := d'.firstTube
  isOpenEmbedding_solidTorus := .of_comp _ d'.isOpenEmbedding_incl
    (by rw [← ContinuousMap.coe_comp, d'.incl_comp_firstTube]; exact T.isOpenEmbedding_tube 0)
  isLocalDiffeomorph_solidTorus := isLocalDiffeomorph_of_comp_left d'.firstTube.continuous
    d'.isLocalDiffeomorph_incl
    (by rw [← ContinuousMap.coe_comp, d'.incl_comp_firstTube]; exact T.isLocalDiffeomorph_tube 0)
  range_union := eq_univ_of_forall fun x => by
    by_cases h : d'.incl x ∈ T.coreSet
    · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · exact Or.inr ⟨q, d'.isOpenEmbedding_incl.injective ((d'.incl_firstTube q).trans e)⟩
      · have hk : d'.incl x ∈ T.tail.coreSet := mem_iUnion.2 ⟨k, q, hq, e⟩
        exact absurd hk (d'.range_incl.le (mem_range_self x))
    · obtain ⟨e, he⟩ := d.range_incl.ge h
      exact Or.inl ⟨e, d'.isOpenEmbedding_incl.injective ((d.incl_step d' e).trans he)⟩
  range_inter := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨e, rfl⟩, q, hq⟩
      have he : T.tube 0 q = d.incl e := by rw [← d.incl_step d', ← hq, incl_firstTube]
      have hq0 : q.2 ≠ 0 := fun h0 => d.range_incl.le (mem_range_self e)
        (by rw [← he]; exact (T.tube_mem_coreSet_iff 0 q).2 h0)
      obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq0
      exact ⟨_, mem_range_self p, congrArg (d.step d')
        (d.isOpenEmbedding_incl.injective ((d.incl_torusEnd _ p).trans he))⟩
    · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨mem_range_self _, coreCoordinates p, d'.isOpenEmbedding_incl.injective ?_⟩
      rw [incl_step, incl_firstTube, d.incl_torusEnd]
      rfl
  image_compl_core := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨e, he⟩ := d.range_incl.ge fun h => hq ((T.tube_mem_coreSet_iff 0 q).1 h)
      exact ⟨⟨e, d'.isOpenEmbedding_incl.injective
        ((d.incl_step d' e).trans (he.trans (d'.incl_firstTube q).symm))⟩, mem_range_self q⟩
    · rintro x ⟨⟨e, rfl⟩, q, hq⟩
      refine ⟨q, fun h0 => d.range_incl.le (mem_range_self e) ?_, hq⟩
      rw [← d.incl_step d' e, ← hq, incl_firstTube]
      exact (T.tube_mem_coreSet_iff 0 q).2 h0

/-- The core of the filling goes to the core of the tube. -/
theorem mapH_core_filling :
    TorusManifold.mapH d'.incl (d.filling d').core = TorusManifold.coreClass (T.tube 0) := by
  rw [TorusFilling.core, TorusManifold.coreClass, TorusManifold.mapH_classMap,
    ← integralH1.map_comp_apply, ← ContinuousMap.comp_assoc]
  show M.classMap (integralH1.map ((d'.incl.comp d'.firstTube).comp _) _) = _
  rw [incl_comp_firstTube, TorusManifold.coreClass]

/-- Filling then including is including. -/
theorem mapH_comp_filling :
    (TorusManifold.mapH d'.incl).comp (d.filling d').inclH = TorusManifold.mapH d.incl := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := E.surjective_classMap x
  show TorusManifold.mapH d'.incl (TorusManifold.mapH (d.step d') (E.classMap c)) = _
  rw [TorusManifold.mapH_classMap, TorusManifold.mapH_classMap, TorusManifold.mapH_classMap,
    ← integralH1.map_comp_apply, incl_comp_step]

end Drilling

end SeibergWitten.TorsionSide

end
