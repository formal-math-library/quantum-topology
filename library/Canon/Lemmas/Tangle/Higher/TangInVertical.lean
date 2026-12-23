import Canon.Lemmas.Tangle.Higher.BoxFamily
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.LinearSlice
import Canon.Lemmas.Tangle.Higher.Point
import Canon.Lemmas.Tangle.Higher.TangentSpaceAtKer

/-!
# Straight families over discrete sets of points

Over a set `S` of points of a framed manifold `V` all of whose subsets are closed the straight
segments `S × B`, with `B` the box, are cut transversally in every chart, and their Gauss planes
are the plane of the first `r` coordinates.
-/

open scoped Manifold ContDiff

open HigherBord

namespace HigherTangle

universe u

variable {r : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]

section Family

variable {d l : ℕ} {q : Fin d → ℕ} (S : Set V) (I : ∀ i : Fin d, IntSimplex (q i) l)

/-- The manifold of the straight tangle over `S`. -/
def straightSet : Set (V × (Fin d → ℝ) × ExtSimplex l) :=
  {x | x.1 ∈ S ∧ x.2 ∈ boxFamily I}

variable {S}

/-- Near each of its points the straight family is, in the chart, an affine subspace. -/
theorem exists_isOpen_familyInChart_straightSet (hS : ∀ T ⊆ S, IsClosed T) {x : V × (Fin d → ℝ) × ExtSimplex l}
    (hx : x ∈ straightSet S I) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧ coordinatesAt x.1 x ∈ W ∧
      familyInChart x.1 (straightSet S I) ∩ W =
        {z : Ambient r d l | (z.1, ∑ j, z.2.2 j) = ((coordinatesAt (r := r) x.1 x).1, (1 : ℝ))} ∩
          W := by
  have : T1Space V := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin r)) V
  obtain ⟨v, t, s⟩ := x
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r I
  set φ := extChartAt (𝓡 r) v with hφ
  have hρ : IsClosed (S \ {v}) := hS _ Set.sdiff_subset
  have ht : IsOpen (φ.target ∩ φ.symm ⁻¹' (S \ {v})ᶜ) :=
    (continuousOn_extChartAt_symm (I := 𝓡 r) v).isOpen_inter_preimage
      (isOpen_extChartAt_target v) hρ.isOpen_compl
  refine ⟨W ∩ (fun z : Ambient r d l => (WithLp.toLp 2 z.1 : EuclideanSpace ℝ (Fin r))) ⁻¹'
      (φ.target ∩ φ.symm ⁻¹' (S \ {v})ᶜ),
    hW.inter (ht.preimage ((PiLp.continuous_toLp 2 _).comp continuous_fst)),
    ⟨(hWI (_, t, s)).2 hx.2, ?_⟩, ?_⟩
  · refine ⟨φ.map_source (mem_extChartAt_source v), ?_⟩
    show φ.symm (φ v) ∉ S \ {v}
    rw [φ.left_inv (mem_extChartAt_source v)]
    exact fun h => h.2 rfl
  ext z
  constructor
  · rintro ⟨⟨y, ⟨⟨hy, -⟩, hys⟩, rfl⟩, hz, hzt, hzS⟩
    refine ⟨?_, hz, hzt, hzS⟩
    have hyv : y.1 = v := by
      by_contra hne
      refine hzS ?_
      show φ.symm (φ y.1) ∈ S \ {v}
      rw [φ.left_inv hys]
      exact ⟨hy, hne⟩
    exact Prod.ext (congrArg (fun w => (coordinatesAt (r := r) v ((w, t, s) :
      V × (Fin d → ℝ) × ExtSimplex l)).1) hyv) y.2.2.2
  · rintro ⟨hzL, hz, hzt⟩
    change (z.1, ∑ j, z.2.2 j) = _ at hzL
    have h1 : z.1 = fun i => φ v i := congrArg Prod.fst hzL
    have h2 : ∑ j, z.2.2 j = 1 := congrArg Prod.snd hzL
    have he : coordinatesAt v ((v, z.2.1, ⟨z.2.2, h2⟩) : V × (Fin d → ℝ) × ExtSimplex l) = z :=
      Prod.ext h1.symm rfl
    exact ⟨⟨(v, z.2.1, ⟨z.2.2, h2⟩), ⟨⟨hx.1, (hWI (z.1, z.2.1, ⟨z.2.2, h2⟩)).1 hz⟩, mem_extChartAt_source v⟩, he⟩,
      hz, hzt⟩

/-- The linear map `(v, w, s) ↦ (v, s_0 + ⋯ + s_l)` on the ambient space. -/
noncomputable def straightMap (r d l : ℕ) : Ambient r d l →L[ℝ] (Fin r → ℝ) × ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((∑ j : Fin (l + 1), ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The value of `straightMap`. -/
theorem straightMap_apply (z : Ambient r d l) : straightMap r d l z = (z.1, ∑ j, z.2.2 j) := by
  simp [straightMap]

/-- Any linear map that maps the directions `(0, w, h)` with `∑ h = 0` onto `T` is submersive on
the straight family. -/
theorem isSubmersiveOnAt_straightSet (hS : ∀ T ⊆ S, IsClosed T) {x : V × (Fin d → ℝ) × ExtSimplex l}
    (hx : x ∈ straightSet S I) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : Ambient r d l →ₗ[ℝ] G) (T : Submodule ℝ G)
    (hmaps : ∀ v : Ambient r d l, (v.1, ∑ j, v.2.2 j) = (0, (0 : ℝ)) → p v ∈ T)
    (hT : ∀ w ∈ T, ∃ v : Ambient r d l, (v.1, ∑ j, v.2.2 j) = (0, (0 : ℝ)) ∧ p v = w) :
    IsSubmersiveOnAt (d + l) (familyInChart x.1 (straightSet S I)) p T (coordinatesAt x.1 x) := by
  obtain ⟨W, hW, hxW, hMW⟩ := exists_isOpen_familyInChart_straightSet (r := r) I hS hx
  refine isSubmersiveOnAt_of_linear (c := r + 1) (by simp) (by rw [finrank_ambient]; omega)
    (straightMap r d l) ?_ ((coordinatesAt (r := r) x.1 x).1, 1) hW
    (by simpa only [straightMap_apply] using hMW) hxW p T
    ⟨x, ⟨hx, mem_extChartAt_source x.1⟩, rfl⟩
    (fun v hv => hmaps v (by simpa [straightMap_apply] using hv)) fun w hw => ?_
  · rintro ⟨a, c⟩
    exact ⟨(a, 0, Pi.single 0 c), by simp [straightMap_apply]⟩
  · obtain ⟨v, hv, hpv⟩ := hT w hw
    exact ⟨v, by simpa [straightMap_apply] using hv, hpv⟩

/-- A local equation of a member of the straight family. -/
theorem isLocalEquationAt_member_straightSet (hS : ∀ T ⊆ S, IsClosed T) (s : ExtSimplex l)
    (x : V × EuclideanSpace ℝ (Fin d)) (hx : x ∈ member (straightSet S I) s) :
    IsLocalEquationAt ((𝓡 r).prod (𝓡 d)) (member (straightSet S I) s) x
      fun u i => u.1 i - extChartAt (𝓡 r) x.1 x.1 i := by
  have : T1Space V := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin r)) V
  obtain ⟨v, t⟩ := x
  set U : Set (V × EuclideanSpace ℝ (Fin d)) :=
    {q | ((fun j => q.2 j), s) ∈ boxFamily I} ∩ Prod.fst ⁻¹' (S \ {v})ᶜ
  have hU : IsOpen U :=
    (isOpen_member_box I s).inter ((hS _ Set.sdiff_subset).isOpen_compl.preimage continuous_fst)
  have hxU : (v, t) ∈ U := ⟨hx.2, fun h => h.2 rfl⟩
  have hMU : member (straightSet S I) s ∩ U = {q | q.1 = v} ∩ U := by
    ext q
    constructor
    · rintro ⟨⟨hq, -⟩, hU⟩
      exact ⟨by_contra fun hne => hU.2 ⟨hq, hne⟩, hU⟩
    · rintro ⟨hq, hU⟩
      exact ⟨⟨(show q.1 = v from hq) ▸ hx.1, hU.1⟩, hU⟩
  rw [← isLocalEquationAt_inter_iff hU hxU, hMU, isLocalEquationAt_inter_iff hU hxU]
  have hchart : extChartAt ((𝓡 r).prod (𝓡 d)) (v, t) =
      (extChartAt (𝓡 r) v).prod (extChartAt (𝓡 d) t) :=
    extChartAt_prod (v, t)
  have hd : ∀ p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d) =>
          fun i => u.1 i - extChartAt (𝓡 r) v v i)
        (((EuclideanSpace.equiv (Fin r) ℝ : EuclideanSpace ℝ (Fin r) →L[ℝ] Fin r → ℝ)).comp
          (ContinuousLinearMap.fst ℝ _ _)) p := fun p =>
    (((EuclideanSpace.equiv (Fin r) ℝ : EuclideanSpace ℝ (Fin r) →L[ℝ] Fin r → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin r))
        (EuclideanSpace ℝ (Fin d)))).hasFDerivAt.sub_const _
  have hr : Set.range ((𝓡 r).prod (𝓡 d)) = Set.univ := by
    rw [ModelWithCorners.range_prod]
    simp
  refine ⟨?_, fun w => ⟨(WithLp.toLp 2 w, 0), ?_⟩, Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
  · exact contDiff_pi.2 fun i =>
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contDiff).comp
        contDiff_fst).sub contDiff_const
  · rw [hr, posTangentConeAt_univ, (hd _).fderiv]
    exact ⟨Set.mem_univ _, Set.mem_univ _, rfl⟩
  · ext ⟨a, b⟩
    simp only [hchart, PartialEquiv.prod_symm, PartialEquiv.prod_target, Set.mem_inter_iff,
      Set.mem_preimage, PartialEquiv.prod_coe, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_singleton_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
    refine and_congr_left fun h => ⟨fun ha => ?_, fun ha => ?_⟩
    · have h1 := (extChartAt (𝓡 r) v).right_inv h.1
      rw [ha] at h1
      exact fun i => congrArg (fun y : EuclideanSpace ℝ (Fin r) => y i) h1.symm
    · rw [show a = extChartAt (𝓡 r) v v from PiLp.ext ha,
        (extChartAt (𝓡 r) v).left_inv (mem_extChartAt_source v)]

variable [IsManifold (𝓡 r) ∞ V]

/-- The Gauss plane of a straight family is the plane of the first `r` coordinates. -/
theorem mem_gaussPlane_straightSet_iff
    (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))) (hS : ∀ T ⊆ S, IsClosed T)
    (s : ExtSimplex l) (x : V × EuclideanSpace ℝ (Fin d)) (hx : x ∈ member (straightSet S I) s)
    (u : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    u ∈ (boxFraming τ d).gaussPlane (member (straightSet S I) s) x ↔
      ∀ j, u (Sum.inr j) = 0 := by
  have hker : ∀ w : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d),
      w ∈ (tangentSpaceAt ((𝓡 r).prod (𝓡 d)) (member (straightSet S I) s) x :
          Submodule ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d))) ↔ w.1 = 0 := by
    intro w
    rw [tangentSpaceAt_eq_ker hx (isLocalEquationAt_member_straightSet I hS s x hx)]
    refine LinearMap.mem_ker.trans ?_
    change fderiv ℝ (fun u : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d) =>
      fun i => u.1 i - extChartAt (𝓡 r) x.1 x.1 i) _ w = 0 ↔ _
    have hd : ∀ p, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d) =>
        fun i => u.1 i - extChartAt (𝓡 r) x.1 x.1 i)
        (((EuclideanSpace.equiv (Fin r) ℝ : EuclideanSpace ℝ (Fin r) →L[ℝ] Fin r → ℝ)).comp
          (ContinuousLinearMap.fst ℝ _ _)) p := fun p =>
      (((EuclideanSpace.equiv (Fin r) ℝ : EuclideanSpace ℝ (Fin r) →L[ℝ] Fin r → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin r))
          (EuclideanSpace ℝ (Fin d)))).hasFDerivAt.sub_const _
    rw [(hd _).fderiv]
    exact (EuclideanSpace.equiv (Fin r) ℝ).map_eq_zero_iff
  rw [StableFraming.gaussPlane, Submodule.mem_orthogonal]
  constructor
  · intro h j
    have h1 := h (euclideanPair r d (0, EuclideanSpace.single j 1))
      ⟨((0, EuclideanSpace.single j 1), 0), ⟨(hker _).2 rfl, Submodule.mem_top⟩, ?_⟩
    · simpa [PiLp.inner_apply, Fintype.sum_sum_type, euclideanPair_inl, euclideanPair_inr,
        Pi.single_apply] using h1
    · show euclideanPair r d (τ.1 x.1 (0, 0), EuclideanSpace.single j 1) = _
      rw [show ((0 : TangentSpace (𝓡 r) x.1), (0 : Fin 0 → ℝ)) = 0 from rfl, map_zero]
  · rintro h _ ⟨⟨w, z⟩, ⟨hw, -⟩, rfl⟩
    have h0 : τ.1 x.1 (w.1, z.1) = 0 :=
      (congrArg (τ.1 x.1) (show ((w.1 : TangentSpace (𝓡 r) x.1), z.1) = 0 from
        Prod.ext ((hker _).1 hw) (Subsingleton.elim _ _))).trans (map_zero _)
    show inner ℝ (euclideanPair r d (τ.1 x.1 (w.1, z.1), w.2)) u = 0
    simp [PiLp.inner_apply, Fintype.sum_sum_type, euclideanPair_inl, euclideanPair_inr, h0, h]

end Family

end HigherTangle
