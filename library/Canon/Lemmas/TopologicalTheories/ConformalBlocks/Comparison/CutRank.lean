/-
The rank of the first cohomology of the components along cuts of marked surfaces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Cuts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Lagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapClasses
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.PushLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Collapsed
import Canon.Lemmas.Manifold.MovePoints

/-!
# The rank along cuts

The rank bound of a marked surface is kept by diffeomorphisms and unions, and cutting does not
raise it.  A cut with connected cut surface lowers the rank: the pinched surface has a loop which
crosses the seam once, so it has a class which dies on the cut surface and lives on the glued
one, and the ranks of both are even.

## Main results

* `FarTopology.ConformalBlocks.mem_componentClasses_iff`: the summands, by values on loops.
* `FarTopology.ConformalBlocks.hasRankLE_iff`: diffeomorphisms keep the bound.
* `FarTopology.ConformalBlocks.exists_hasRankLE`: there is a bound.
* `FarTopology.ConformalBlocks.HasRankLE.union`: unions keep it.
* `FarTopology.ConformalBlocks.hasRankLE_of_glueing`: cutting does not raise it.
* `FarTopology.ConformalBlocks.hasRankLE_source`: a non-separating cut lowers it.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Filter Module SingularSimplex
open SingularCochain
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **The summand of a component consists of the classes which vanish on the loops outside it.** -/
theorem mem_componentClasses_iff {M : BordismB.ClosedOrientedManifold 2} {x : M.carrier}
    {a : singularCohomologyB ℤ M.carrier ℤ 1} :
    a ∈ M.componentClasses x ↔ ∀ (z : M.carrier) (γ : Path z z),
      z ∉ connectedComponent x → singularCohomologyB.evalLoop ℤ ℤ γ a = 0 := by
  constructor
  · intro ha z γ hz
    refine singularCohomologyB.evalLoop_eq_zero_of_map_eq_zero _ (fun _ => rfl)
      (LinearMap.mem_ker.1 ha) γ fun t ht => hz ?_
    rw [connectedComponent_eq ht]
    exact (isPreconnected_range γ.continuous).subset_connectedComponent (mem_range_self t)
      ⟨0, γ.source⟩
  · refine fun h => LinearMap.mem_ker.2
      (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun z γ => ?_)
    rw [singularCohomologyB.evalLoop_map]
    exact h _ _ z.2

/-- A class has a cut: the same values on the loops in a component and none outside. -/
theorem exists_cut_class {X : Type} [TopologicalSpace X] (P : X)
    (b : singularCohomologyB ℤ X ℤ 1) :
    ∃ b' : singularCohomologyB ℤ X ℤ 1, ∀ (z : X) (γ : Path z z),
      (z ∈ connectedComponent P →
        singularCohomologyB.evalLoop ℤ ℤ γ b' = singularCohomologyB.evalLoop ℤ ℤ γ b) ∧
      (z ∉ connectedComponent P → singularCohomologyB.evalLoop ℤ ℤ γ b' = 0) := by
  obtain ⟨θ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  refine ⟨Submodule.Quotient.mk ⟨componentCut P 1 θ.1, componentCut_mem_singularCocycles ℤ P θ.2⟩,
    fun z γ => ?_⟩
  rw [singularCohomologyB.evalLoop_mk, singularCohomologyB.evalLoop_mk]
  have hin : SingularSimplex.InComponent P (ofPath γ) ↔ z ∈ connectedComponent P := by
    refine mem_connectedComponent_iff_of_mem ?_ P
    refine (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ ?_
    rw [toMap_ofPath]
    exact mem_range_self _
  exact ⟨fun hz => componentCut_apply_of_inComponent _ (hin.2 hz),
    fun hz => componentCut_apply_of_not_inComponent _ fun h => hz (hin.1 h)⟩

/-- A diffeomorphism of marked surfaces does not lower the rank. -/
theorem HasRankLE.of_markedDiffeo {S T : MarkedSurface} (f : Morphism.MarkedDiffeo S T) {k : ℕ}
    (h : HasRankLE k S) : HasRankLE k T := fun y => by
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.surface.carrier
  have hmem : ∀ a ∈ T.surface.componentClasses y,
      pullClass f a ∈ S.surface.componentClasses (f.1.symm y) := fun a ha => by
    refine pullClass_mem_componentClasses f ?_
    rw [f.1.apply_symm_apply]
    exact ha
  refine (LinearMap.finrank_le_finrank_of_injective (f := (pullClass f).restrict hmem)
    fun a b hab => Subtype.ext ?_).trans (h _)
  have := congrArg (pullClass ⟨f.1.symm, f.2.symm⟩) (congrArg Subtype.val hab)
  exact (pullClass_pullClass_symm ⟨f.1.symm, f.2.symm⟩ a.1).symm.trans
    (this.trans (pullClass_pullClass_symm ⟨f.1.symm, f.2.symm⟩ b.1))

/-- **Diffeomorphisms keep the rank.** -/
theorem hasRankLE_iff {S T : MarkedSurface} (f : Morphism.MarkedDiffeo S T) (k : ℕ) :
    HasRankLE k S ↔ HasRankLE k T :=
  ⟨HasRankLE.of_markedDiffeo f, HasRankLE.of_markedDiffeo ⟨f.1.symm, f.2.symm⟩⟩

/-- **Every marked surface has a rank bound.** -/
theorem exists_hasRankLE (S : MarkedSurface) : ∃ k, HasRankLE k S :=
  ⟨finrank ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1), fun x => by
    have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.surface.carrier
    exact (Submodule.finrank_le _).trans (by omega)⟩

/-- A summand of a sum of surfaces is not larger than the summand of the piece. -/
theorem finrank_componentClasses_sum_le {M A B : BordismB.ClosedOrientedManifold 2}
    (i : C(A.carrier, M.carrier)) (j : C(B.carrier, M.carrier)) (r : C(M.carrier, A.carrier))
    (hr : ∀ a, r (i a) = a) (hi : IsClopen (range i)) (hij : ∀ w, w ∈ range i ∨ w ∈ range j)
    (hd : Disjoint (range i) (range j)) (x : A.carrier) :
    finrank ℤ (M.componentClasses (i x)) ≤ finrank ℤ (A.componentClasses x) := by
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) A.carrier
  have hsub : connectedComponent (i x) ⊆ range i := hi.connectedComponent_subset ⟨x, rfl⟩
  have hcomp : ∀ z, i z ∈ connectedComponent (i x) → z ∈ connectedComponent x := fun z hz => by
    have h := r.continuous.mapsTo_connectedComponent (i x) hz
    rwa [hr, hr] at h
  have hmem : ∀ a ∈ M.componentClasses (i x),
      singularCohomologyB.map ℤ ℤ 1 i a ∈ A.componentClasses x :=
    fun a ha => mem_componentClasses_iff.2 fun z γ hz => by
      rw [singularCohomologyB.evalLoop_map]
      exact mem_componentClasses_iff.1 ha _ _ fun h => hz (hcomp z h)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (singularCohomologyB.map ℤ ℤ 1 i).restrict hmem) fun a b hab => Subtype.ext ?_
  have hab' : singularCohomologyB.map ℤ ℤ 1 i (a.1 - b.1) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hab
  refine sub_eq_zero.1
    (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun w γ => ?_)
  rcases hij w with hw | hw
  · obtain ⟨z, rfl⟩ := hw
    have hrange : ∀ t, γ t ∈ range i := fun t =>
      (isPreconnected_range γ.continuous).subset_isClopen hi ⟨i z, ⟨0, γ.source⟩, z, rfl⟩
        (mem_range_self t)
    let γ' : Path z z := (γ.map r.continuous).cast (hr z).symm (hr z).symm
    have hγ : γ = γ'.map i.continuous := Path.ext (funext fun t => by
      obtain ⟨u, hu⟩ := hrange t
      show γ t = i (r (γ t))
      rw [← hu, hr])
    rw [hγ, ← singularCohomologyB.evalLoop_map i γ', hab', map_zero]
  · exact mem_componentClasses_iff.1 (a - b : M.componentClasses (i x)).2 w γ
      fun h => disjoint_left.1 hd (hsub h) hw

/-- **Unions keep the rank.** -/
theorem HasRankLE.union {k : ℕ} {S T : MarkedSurface} (hS : HasRankLE k S) (hT : HasRankLE k T) :
    HasRankLE k (S.union T) := by
  have hd : Disjoint (range (Sum.inl : S.surface.carrier → _ ⊕ T.surface.carrier))
      (range Sum.inr) := isCompl_range_inl_range_inr.disjoint
  rintro (x | y)
  · exact (finrank_componentClasses_sum_le (M := S.surface.sum T.surface)
      ⟨Sum.inl, continuous_inl⟩ (B := T.surface) ⟨Sum.inr, continuous_inr⟩
      ⟨Sum.elim id fun _ => x, continuous_id.sumElim continuous_const⟩ (fun _ => rfl)
      isClopen_range_inl (fun w => w.rec (fun a => Or.inl ⟨a, rfl⟩) fun b => Or.inr ⟨b, rfl⟩)
      hd x).trans (hS x)
  · exact (finrank_componentClasses_sum_le (M := S.surface.sum T.surface)
      ⟨Sum.inr, continuous_inr⟩ (B := S.surface) ⟨Sum.inl, continuous_inl⟩
      ⟨Sum.elim (fun _ => y) id, continuous_const.sumElim continuous_id⟩ (fun _ => rfl)
      isClopen_range_inr (fun w => w.rec (fun a => Or.inr ⟨a, rfl⟩) fun b => Or.inl ⟨b, rfl⟩)
      hd.symm y).trans (hT y)

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The glued surface maps onto the pinched one. -/
theorem surjective_pinchMap_collapse (G : S.Glueing p q c S') :
    Function.Surjective fun y => pinchMap (p : S.surface.carrier) q (G.collapse y) := by
  intro z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  by_cases hx : x = p ∨ x = q
  · refine ⟨G.seam (S.ray p), ?_⟩
    show pinchMap (p : S.surface.carrier) q (G.collapse (G.seam (S.ray p))) = pinchMap _ _ x
    rw [G.collapse_seam]
    rcases hx with rfl | rfl
    exacts [rfl, pinchMap_left_eq_right _ _]
  · obtain ⟨y, -, rfl⟩ := G.bijOn_collapse.surjOn fun h => hx h
    exact ⟨y, rfl⟩

/-- The preimage of a component of the pinched surface is a component. -/
theorem preimage_connectedComponent_pinchMap (G : S.Glueing p q c S') (y : S'.surface.carrier) :
    (fun w => pinchMap (p : S.surface.carrier) q (G.collapse w)) ⁻¹'
        connectedComponent (pinchMap (p : S.surface.carrier) q (G.collapse y)) =
      connectedComponent y := by
  have := CurveGlueing.t2Space_pinch (p : S.surface.carrier) (q : S.surface.carrier)
  have hseam : (fun w => pinchMap (p : S.surface.carrier) q (G.collapse w)) ⁻¹'
      {pinchMap (p : S.surface.carrier) q p} = range G.seam := by
    ext w
    rw [mem_preimage, mem_singleton_iff, pinchMap_eq_iff, G.mem_range_seam_iff]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    exacts [h, h, (G.collapse_ne_right w h).elim]
  refine (G.continuous_pinch.isClosedMap.isQuotientMap G.continuous_pinch
    (surjective_pinchMap_collapse G)).isCoinducing.preimage_connectedComponent (fun z => ?_) y
  obtain ⟨w, rfl⟩ := surjective_pinchMap_collapse G z
  show IsConnected ((fun v => pinchMap (p : S.surface.carrier) q (G.collapse v)) ⁻¹'
    {pinchMap (p : S.surface.carrier) q (G.collapse w)})
  by_cases hw : w ∈ range G.seam
  · have e : pinchMap (p : S.surface.carrier) q (G.collapse w) =
        pinchMap (p : S.surface.carrier) q p := by rw [(G.mem_range_seam_iff w).1 hw]
    rw [e, hseam]
    exact ⟨⟨w, hw⟩, isPreconnected_range_seam G⟩
  · have e : (fun w => pinchMap (p : S.surface.carrier) q (G.collapse w)) ⁻¹'
        {pinchMap (p : S.surface.carrier) q (G.collapse w)} = {w} := by
      ext v
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, pinchMap_eq_iff]
      refine ⟨?_, fun h => Or.inl (by rw [h])⟩
      have hwp : G.collapse w ≠ p := fun h => hw ((G.mem_range_seam_iff w).2 h)
      rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · refine G.bijOn_collapse.injOn (fun hv => hwp ?_) hw h
        rw [← h, (G.mem_range_seam_iff v).1 hv]
      · exact (G.collapse_ne_right w h).elim
      · exact (G.collapse_ne_right v h).elim
    rw [e]
    exact isConnected_singleton

/-- An image is not larger than the image under a map with smaller kernel. -/
theorem finrank_map_le_finrank_map {R V A B : Type*} [CommRing R] [Nontrivial R]
    [IsNoetherianRing R] [AddCommGroup V] [AddCommGroup A] [AddCommGroup B] [Module R V]
    [Module R A] [Module R B] [Module.Finite R B] {N : V →ₗ[R] A}
    {Q : V →ₗ[R] B} (hker : ∀ b, Q b = 0 → N b = 0) (U : Submodule R V) :
    finrank R (U.map N) ≤ finrank R (U.map Q) := by
  have hle : LinearMap.ker (Q.domRestrict U) ≤ LinearMap.ker (N.domRestrict U) :=
    fun b hb => hker b hb
  have h1 : finrank R (LinearMap.range (N.domRestrict U)) ≤
      finrank R (LinearMap.range (Q.domRestrict U)) := by
    rw [← (N.domRestrict U).quotKerEquivRange.finrank_eq,
      ← (Q.domRestrict U).quotKerEquivRange.finrank_eq]
    have : Module.Finite R (U ⧸ LinearMap.ker (Q.domRestrict U)) :=
      Module.Finite.equiv (Q.domRestrict U).quotKerEquivRange.symm
    exact LinearMap.finrank_le_finrank_of_surjective (f := Submodule.factor hle)
      (Submodule.factor_surjective hle)
  rwa [LinearMap.range_domRestrict, LinearMap.range_domRestrict] at h1

/-- **Cutting does not raise the rank.** -/
theorem hasRankLE_of_glueing (G : S.Glueing p q c S') {k : ℕ} (h : HasRankLE k S') :
    HasRankLE k S := fun x => by
  set n := pinchMap (p : S.surface.carrier) q
  set K : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) :=
    ⟨fun w => n (G.collapse w), G.continuous_pinch⟩ with hK
  obtain ⟨y, hy⟩ := surjective_pinchMap_collapse G (n x)
  change K y = n x at hy
  set N := singularCohomologyB.map ℤ ℤ 1 n
  set Q := singularCohomologyB.map ℤ ℤ 1 K
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S'.surface.carrier
  set Bx : Submodule ℤ (singularCohomologyB ℤ (Pinch (p : S.surface.carrier) q) ℤ 1) :=
    (S'.surface.componentClasses y).comap Q
  have hle : S.surface.componentClasses x ≤ Bx.map N := fun a ha => by
    obtain ⟨b, hb⟩ := exists_map_pinchMap_eq G.isGlueingMap.1 a
    obtain ⟨b', hb'⟩ := exists_cut_class (n x) b
    suffices h2 : Q b' ∈ S'.surface.componentClasses y ∧ N b' - a = 0 from
      ⟨b', h2.1, sub_eq_zero.1 h2.2⟩
    refine ⟨mem_componentClasses_iff.2 fun w γ hw => ?_,
      singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun z γ => ?_⟩
    · rw [singularCohomologyB.evalLoop_map]
      refine (hb' _ _).2 fun hmem => hw ?_
      rw [← preimage_connectedComponent_pinchMap G y]
      show K w ∈ connectedComponent (K y)
      rwa [hy]
    · rw [map_sub, sub_eq_zero]
      refine (singularCohomologyB.evalLoop_map n γ b').trans ?_
      by_cases hz : n z ∈ connectedComponent (n x)
      · rw [(hb' _ _).1 hz, ← singularCohomologyB.evalLoop_map, hb]
      · rw [(hb' _ _).2 hz, mem_componentClasses_iff.1 ha z γ fun h' =>
          hz (n.continuous.mapsTo_connectedComponent x h')]
  have hker : ∀ b, Q b = 0 → N b = 0 := fun b hb =>
    map_pinchMap_eq_zero_of_map_collapse_eq_zero G hb
  have hsurj : finrank ℤ (Bx.map N) ≤ finrank ℤ (S'.surface.componentClasses y) :=
    (finrank_map_le_finrank_map hker Bx).trans (Submodule.finrank_mono (Submodule.map_comap_le _ _))
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.surface.carrier
  exact ((Submodule.finrank_mono hle).trans hsurj).trans (h y)

/-- The class of the circle with value one on the standard loop dies on lifted loops. -/
theorem evalLoop_map_exp_eq_zero {X : Type} [TopologicalSpace X] (g : C(X, ℝ))
    (κ : singularCohomologyB ℤ Circle ℤ 1) {x : X} (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ ℤ γ
      (singularCohomologyB.map ℤ ℤ 1 (Circle.exp.comp g) κ) = 0 := by
  rw [singularCohomologyB.evalLoop_map]
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq κ
  have hφ : (φ : singularCochain Circle ℤ 1) ∈ oneCocycles Circle ℤ :=
    (mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ _ _).le φ.2)
  rw [singularCohomologyB.evalLoop_mk]
  have hh : Path.Homotopic (γ.map g.continuous) (Path.refl (g x)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have e : γ.map (Circle.exp.comp g).continuous =
      (γ.map g.continuous).map Circle.exp.continuous := Path.ext rfl
  rw [e, map_ofPath_eq_of_homotopic hφ (hh.map Circle.exp)]
  exact map_ofPath_refl hφ _

/-- The complement of the seam is path connected if the cut surface is connected. -/
theorem isPathConnected_compl_range_seam (G : S.Glueing p q c S')
    [ConnectedSpace S.surface.carrier] : IsPathConnected (range G.seam)ᶜ := by
  have : LocallyPathConnectedSpace S'.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hPQ : IsPreconnected ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ :
      Set S.surface.carrier) := by
    rw [compl_eq_univ_sdiff]
    refine Manifold.isPreconnected_diff_finite (I := 𝓡 2) ?_ isOpen_univ isPreconnected_univ
      (fun x _ => BoundarylessManifold.isInteriorPoint) (toFinite _)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  refine (G.isClosed_range_seam.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ : ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ :
        Set S.surface.carrier).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
      have hfin : (univ : Set S.surface.carrier).Finite := hne ▸ toFinite _
      have : Finite S.surface.carrier := finite_univ_iff.1 hfin
      have : Subsingleton S.surface.carrier := PreconnectedSpace.trivial_of_discrete
      exact G.isGlueingMap.1 (Subtype.ext (Subsingleton.elim _ _))
    obtain ⟨y, hy, -⟩ := G.bijOn_collapse.surjOn hx
    exact ⟨y, hy⟩
  · intro A B hA hB hcov ⟨a, ha, haA⟩ ⟨b, hb, hbB⟩
    have hopen : ∀ U : Set S'.surface.carrier, IsOpen U →
        IsOpen (G.collapse '' ((range G.seam)ᶜ ∩ U)) := fun U hU =>
      isOpen_iff_mem_nhds.2 (by
        rintro _ ⟨y, hy, rfl⟩
        exact G.nhds_le_map_collapse hy.1 (image_mem_map
          ((G.isClosed_range_seam.isOpen_compl.inter hU).mem_nhds hy)))
    obtain ⟨x, hx, ⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩ := hPQ _ _ (hopen A hA) (hopen B hB)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := G.bijOn_collapse.surjOn hx
        exact (hcov hy).imp (fun h => mem_image_of_mem _ ⟨hy, h⟩)
          fun h => mem_image_of_mem _ ⟨hy, h⟩)
      ⟨_, G.bijOn_collapse.mapsTo ha, mem_image_of_mem _ ⟨ha, haA⟩⟩
      ⟨_, G.bijOn_collapse.mapsTo hb, mem_image_of_mem _ ⟨hb, hbB⟩⟩
    obtain rfl : v = u := G.bijOn_collapse.injOn hv.1 hu.1 hvu
    exact ⟨v, hv.1, hu.2, hv.2⟩

/-- A curve through polar coordinates leaves the point. -/
theorem eventually_polar_ne {P : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    {x : S.surface.carrier} (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) (hx : P 0 = x)
    {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) x}
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), P (polar r 0) ≠ x := by
  have h := tendsto_inv_smul_extChartAt_sub (hP.mdifferentiableAt (by simp)) hx hA
    (f := fun r => P (polar r 0)) (ρ := id) (ϑ := fun _ => 0) (θ₀ := 0)
    (l := 𝓝[>] (0 : ℝ)) tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ => rfl)
  have hne : (A (polar 1 0) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 => by
    have h1 : (polar 1 0 : EuclideanSpace ℝ (Fin 2)) = 0 := A.injective (h0.trans A.map_zero.symm)
    simpa [polar] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  filter_upwards [h.eventually_ne hne] with r hr he
  rw [he, sub_self, smul_zero] at hr
  exact hr rfl

/-- **A loop crosses the seam once**: a class of the pinched surface dies on the surface and not
on the glued surface. -/
theorem exists_class_crossing_seam (G : S.Glueing p q c S') [ConnectedSpace S.surface.carrier] :
    ∃ b, singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b = 0 ∧
      singularCohomologyB.map ℤ ℤ 1
        (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
          C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) b ≠ 0 := by
  have hne : (p : S.surface.carrier) ≠ q := fun e => G.isGlueingMap.1 (Subtype.ext e)
  obtain ⟨Up, hUp, Cp, hCp, Uq, hUq, Cq, hCq, hd, hpC, hqC⟩ :
      ∃ Up, IsOpen Up ∧ ∃ Cp, IsClosed Cp ∧ ∃ Uq, IsOpen Uq ∧ ∃ Cq, IsClosed Cq ∧
        Disjoint Cp Cq ∧ ((p : S.surface.carrier) ∈ Up ∧ Up ⊆ Cp) ∧
        ((q : S.surface.carrier) ∈ Uq ∧ Uq ⊆ Cq) := by
    obtain ⟨U, hU, hUo, V, hV, hVo, hUV⟩ := exists_open_nhds_disjoint_closure hne
    exact ⟨U, hUo, closure U, isClosed_closure, V, hVo, closure V, isClosed_closure, hUV,
      ⟨hU, subset_closure⟩, hV, subset_closure⟩
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed hCp hCq hd
  let e : C(ℝ, Circle) := Circle.exp.comp ⟨fun s => 2 * Real.pi * s, by fun_prop⟩
  have he01 : e 0 = 1 ∧ e 1 = 1 := by
    constructor <;> simp [e]
  set n := pinchMap (p : S.surface.carrier) q
  set K : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) :=
    ⟨fun w => n (G.collapse w), G.continuous_pinch⟩
  have hgp : e (g p) = 1 := by rw [hg0 (hpC.2 hpC.1)]; exact he01.1
  have hgq : e (g q) = 1 := by rw [hg1 (hqC.2 hqC.1)]; exact he01.2
  let F : C(Pinch (p : S.surface.carrier) q, Circle) :=
    ⟨Quotient.lift (fun x => e (g x)) (by
      rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [rfl, hgp.trans hgq.symm, hgq.trans hgp.symm]),
      (e.continuous.comp g.continuous).quotient_lift _⟩
  obtain ⟨κ, -, hκ, -⟩ := exists_kronecker_circle_eq (R := ℤ) (1 : ℤ)
  refine ⟨singularCohomologyB.map ℤ ℤ 1 F κ,
    singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun x γ => ?_, fun h0 => ?_⟩
  · have h := evalLoop_map_exp_eq_zero
      (ContinuousMap.comp ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ g) κ γ
    rw [singularCohomologyB.evalLoop_map] at h
    rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map]
    exact h
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, -, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  have hline : Tendsto (fun r : ℝ => polar r 0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_polar_zero (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
  have hev : ∀ (R : EuclideanSpace ℝ (Fin 2) → S.surface.carrier) (x : S.surface.carrier)
      (U : Set S.surface.carrier), Continuous R → R 0 = x → IsOpen U → x ∈ U →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), R (polar r 0) ∈ U := fun R x U hR hx hU hxU =>
    ((hR.tendsto 0).comp hline).eventually (hU.mem_nhds (hx ▸ hxU))
  obtain ⟨Φ, hΦ0, hΦ⟩ := hΨ 0
  obtain ⟨d, hd0, hdΦ⟩ := Metric.mem_nhds_iff.1 (Φ.open_source.mem_nhds hΦ0)
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε ∧ r < d ∧
      (P (polar r 0) ∈ Up ∧ P (polar r 0) ≠ p) ∧ Q (polar r 0) ∈ Uq ∧ Q (polar r 0) ≠ q := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd0),
      hev P p Up hP.continuous hP0 hUp hpC.1, eventually_polar_ne hP hP0 hA,
      hev Q q Uq hQ.continuous hQ0 hUq hqC.1, eventually_polar_ne hQ hQ0 hB]
      with r h1 h2 h3 h4 h5 h6 using ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩
  obtain ⟨δ, hδ0, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hall
  set r₀ := δ / 2 with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hsmall : ∀ r, 0 < r → r ≤ r₀ → r < ε ∧ r < d ∧
      (P (polar r 0) ∈ Up ∧ P (polar r 0) ≠ p) ∧ Q (polar r 0) ∈ Uq ∧ Q (polar r 0) ≠ q :=
    fun r h1 h2 => hδ ⟨h1, by linarith⟩
  have hmem : ∀ t : unitInterval, |(2 * (t : ℝ) - 1) * r₀| ≤ r₀ := fun t => by
    rw [abs_le]
    constructor <;> nlinarith [t.2.1, t.2.2]
  have hneg : ∀ r, r < 0 → -r₀ ≤ r → G.collapse (Ψ (r, 0)) = Q (polar (-r) 0) := fun r h1 h2 => by
    rw [hQlaw r 0 (by linarith [(hsmall r₀ hr₀0 le_rfl).1]) h1, neg_zero]
  have hone : ∀ r, |r| ≤ r₀ → F (K (Ψ (r, 0))) = 1 := fun r hr => by
    show e (g (G.collapse (Ψ (r, 0)))) = 1
    rcases lt_trichotomy r 0 with h | rfl | h
    · rw [hneg r h (by linarith [(abs_le.1 hr).1]),
        hg1 (hqC.2 (hsmall (-r) (by linarith) (by linarith [(abs_le.1 hr).1])).2.2.2.1)]
      exact he01.2
    · rw [hΨ0, G.collapse_seam]
      exact hgp
    · have hs := hsmall r h (le_of_abs_le hr)
      rw [hPlaw r 0 h hs.1, hg0 (hpC.2 hs.2.2.1.1)]
      exact he01.1
  obtain ⟨-, -, ⟨haU, hap⟩, hbU, hbq⟩ := hsmall r₀ hr₀0 le_rfl
  set a := Ψ (r₀, 0) with ha
  set b := Ψ (-r₀, 0) with hb
  have hca : G.collapse a = P (polar r₀ 0) := hPlaw r₀ 0 hr₀0 (hsmall r₀ hr₀0 le_rfl).1
  have hcb : G.collapse b = Q (polar r₀ 0) := by
    rw [hb, hneg (-r₀) (by linarith) le_rfl, neg_neg]
  have hao : a ∉ range G.seam := fun h => hap (hca ▸ (G.mem_range_seam_iff a).1 h)
  have hbo : b ∉ range G.seam := fun h => disjoint_left.1 hd (hpC.2 hpC.1)
    (hqC.2 ((G.mem_range_seam_iff b).1 h ▸ hcb ▸ hbU))
  let σ : Path b a :=
    { toFun := fun t => Ψ ((2 * (t : ℝ) - 1) * r₀, 0)
      continuous_toFun := by
        refine ((Φ.contMDiffOn_toFun.continuousOn).congr hΦ).comp_continuous (by fun_prop)
          fun t => hdΦ ?_
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, norm_zero,
          max_lt_iff]
        exact ⟨(hmem t).trans_lt (hsmall r₀ hr₀0 le_rfl).2.1, hd0⟩
      source' := by simp [b]
      target' := by norm_num [a] }
  obtain ⟨β, hβ⟩ := (isPathConnected_compl_range_seam G).joinedIn a hao b hbo
  let γ : Path b b := σ.trans β
  let L : Path (0 : ℝ) (2 * Real.pi) :=
    { toFun := fun t => 2 * Real.pi * g (G.collapse (β t))
      continuous_toFun := continuous_const.mul (g.continuous.comp
        (G.contMDiffOn_collapse.continuousOn.comp_continuous β.continuous hβ))
      source' := by simp [β.source, hca, hg0 (hpC.2 haU)]
      target' := by simp [β.target, hcb, hg1 (hqC.2 hbU)] }
  let L₀ : Path (0 : ℝ) (2 * Real.pi) :=
    { toFun := fun t => (t : ℝ) * (2 * Real.pi)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h := congrArg (singularCohomologyB.evalLoop ℤ ℤ γ) h0
  rw [map_zero, singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map] at h
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq κ
  have hφ : (φ : singularCochain Circle ℤ 1) ∈ oneCocycles Circle ℤ :=
    (mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ _ _).le φ.2)
  rw [singularCohomologyB.evalLoop_mk, Path.map_trans, Path.map_trans, map_ofPath_trans hφ] at h
  have hb1 : (1 : Circle) = F (K b) := (hone (-r₀) (by rw [abs_neg, abs_of_pos hr₀0])).symm
  have ha1 : (1 : Circle) = F (K a) := (hone r₀ (abs_of_pos hr₀0).le).symm
  have hσ : (σ.map K.continuous).map F.continuous = (Path.refl (1 : Circle)).cast hb1.symm
      ha1.symm := Path.ext (funext fun t => hone _ (hmem t))
  have hexp : Circle.exp (0 : ℝ) = 1 ∧ Circle.exp (2 * Real.pi) = 1 := by simp
  have hβ' : (β.map K.continuous).map F.continuous = (L.map Circle.exp.continuous).cast
      (ha1.symm.trans hexp.1.symm) (hb1.symm.trans hexp.2.symm) := Path.ext rfl
  have hL₀ : L₀.map Circle.exp.continuous = (Circle.loop 0 1).cast rfl
      (hexp.2.trans hexp.1.symm) := Path.ext (funext fun t => by simp [L₀, Circle.loop])
  rw [hσ, hβ', ofPath_cast, ofPath_cast, map_ofPath_refl hφ, zero_add,
    map_ofPath_eq_of_homotopic hφ
      ((SimplyConnectedSpace.paths_homotopic L L₀).map Circle.exp), hL₀, ofPath_cast] at h
  exact one_ne_zero (hκ.symm.trans h)

/-- An image is smaller than the image under a map with strictly smaller kernel. -/
theorem finrank_range_lt_finrank_range {R V A B : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup V] [AddCommGroup A] [AddCommGroup B] [Module R V]
    [Module R A] [Module R B] [Module.Finite R B] [Module.IsTorsionFree R B] {N : V →ₗ[R] A}
    {Q : V →ₗ[R] B} (hker : ∀ b, Q b = 0 → N b = 0) {b₀ : V} (hN : N b₀ = 0) (hQ : Q b₀ ≠ 0) :
    finrank R (LinearMap.range N) < finrank R (LinearMap.range Q) := by
  let e := Q.quotKerEquivRange.symm.toLinearMap
  let T : LinearMap.range Q →ₗ[R] LinearMap.range N :=
    N.quotKerEquivRange.toLinearMap ∘ₗ
      Submodule.factor (p := LinearMap.ker Q) (p' := LinearMap.ker N) (fun b hb => hker b hb) ∘ₗ e
  have hle : LinearMap.ker Q ≤ LinearMap.ker N := fun b hb => hker b hb
  have hT : Function.Surjective T :=
    N.quotKerEquivRange.surjective.comp ((Submodule.factor_surjective hle).comp
      Q.quotKerEquivRange.symm.surjective)
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker T)
  rw [(T.quotKerEquivOfSurjective hT).finrank_eq] at h
  have hmem : (⟨Q b₀, b₀, rfl⟩ : LinearMap.range Q) ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    have he : e ⟨Q b₀, b₀, rfl⟩ = Submodule.Quotient.mk b₀ :=
      Q.quotKerEquivRange.symm_apply_eq.2 (Subtype.ext rfl)
    show N.quotKerEquivRange (Submodule.factor hle (e ⟨Q b₀, b₀, rfl⟩)) = 0
    rw [he]
    exact Subtype.ext hN
  have : Nontrivial (LinearMap.ker T) :=
    ⟨⟨⟨_, hmem⟩, 0, fun h0 => hQ (congrArg (fun z : LinearMap.ker T => (z.1 : B)) h0)⟩⟩
  have hpos : 0 < finrank R (LinearMap.ker T) := Module.finrank_pos
  omega

/-- The first cohomology of a closed surface has even rank. -/
theorem even_finrank_cohomology (S : MarkedSurface) :
    Even (finrank ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)) := by
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.surface.carrier
  have := isTorsionFree_singularCohomologyB_one S.surface.carrier
  exact CurveGlueing.even_finrank_of_isAlt
    (ClosedOrientedManifold.IsCupPairing.isAlt (S := S.surface) S.isCupPairing_cupForm)
    fun _ => CurveGlueing.eq_zero_of_forall_apply_eq_zero S.isCupPairing_cupForm

/-- A connected surface has one summand, the whole cohomology. -/
theorem componentClasses_eq_top_of_connected {M : BordismB.ClosedOrientedManifold 2}
    [PreconnectedSpace M.carrier] (x : M.carrier) : M.componentClasses x = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_componentClasses_iff.2 fun z _ hz =>
    absurd (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ z) hz

/-- A surface glued from a connected one is connected. -/
theorem connectedSpace_of_glueing (G : S.Glueing p q c S') [ConnectedSpace S.surface.carrier] :
    ConnectedSpace S'.surface.carrier := by
  refine connectedSpace_iff_connectedComponent.2 ⟨G.seam (S.ray p), ?_⟩
  rw [← preimage_connectedComponent_pinchMap G]
  have h : connectedComponent (pinchMap (p : S.surface.carrier) q
      (G.collapse (G.seam (S.ray p)))) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    exact (pinchMap (p : S.surface.carrier) q).continuous.mapsTo_connectedComponent _
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ w)
  rw [h, preimage_univ]

/-- **A cut with connected cut surface lowers the rank by two.** -/
theorem hasRankLE_source {Y : MarkedSurface} {k : ℕ} (D : SurfaceCut Y)
    [ConnectedSpace D.source.surface.carrier] (h : HasRankLE (k + 1) Y) :
    HasRankLE k D.source := fun x => by
  have := connectedSpace_of_glueing D.glueing
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) D.target.surface.carrier
  have := isTorsionFree_singularCohomologyB_one D.target.surface.carrier
  obtain ⟨b, hN, hQ⟩ := exists_class_crossing_seam D.glueing
  have h1 := finrank_range_lt_finrank_range
    (fun _ hb => map_pinchMap_eq_zero_of_map_collapse_eq_zero D.glueing hb) hN hQ
  rw [LinearMap.range_eq_top.2 (exists_map_pinchMap_eq D.glueing.isGlueingMap.1), finrank_top]
    at h1
  have h2 := h1.trans_le (Submodule.finrank_le _)
  have h3 := (hasRankLE_iff D.diffeo (k + 1)).1 h (D.glueing.seam (D.source.ray D.fst))
  rw [componentClasses_eq_top_of_connected, finrank_top] at h3
  rw [componentClasses_eq_top_of_connected, finrank_top]
  obtain ⟨i, hi⟩ := even_finrank_cohomology D.source
  obtain ⟨j, hj⟩ := even_finrank_cohomology D.target
  omega

end FarTopology.ConformalBlocks
