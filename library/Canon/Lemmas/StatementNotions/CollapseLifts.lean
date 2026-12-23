/-
Lifts of the open tetrahedra of a triangulated collapsed manifold.
-/
import Canon.Lemmas.Ptolemy.SignsExistence
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.BoundaryLocallyConnected

/-!
# Lifts of open tetrahedra into a collapsed manifold

A homeomorphism of a glued space onto a compact 3-manifold with collapsed boundary carries the
open tetrahedra, finitely many points excepted, into the interior, where it has exactly one
continuous lift.

## Main results

* `Ptolemy.finite_conePoints`: there are finitely many cone points.
* `Ptolemy.exists_openTetrahedron_lift`: the lift of an open tetrahedron off the cone points.
* `Ptolemy.eventuallyEq_of_lift`: two lifts near a point off the boundary agree near it.
* `Ptolemy.exists_sign_of_openTetrahedron`, `Ptolemy.hasLocalSign_unique_of_lift`: all lifts of
  one tetrahedron have exactly one local sign.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {τ : Type v} (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

/-- A compact `C¹` manifold has finitely many cone points. -/
theorem finite_conePoints [CompactSpace M] [IsManifold (𝓡∂ 3) 1 M] :
    (BoundaryCollapse.conePoints M).Finite := by
  set B := (𝓡∂ 3).boundary M
  have : LocallyConnectedSpace B := Manifold.locallyConnectedSpace_boundary
  have hB : IsClosed B := ModelWithCorners.isClosed_boundary (n := 1) one_ne_zero
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : Finite (ConnectedComponents B) := finite_of_compact_of_discrete
  let r : ConnectedComponents B → BoundaryCollapse M :=
    Quotient.lift (fun x : B => Quot.mk _ x.1) fun x y e => by
      refine Quot.sound ⟨x.2, ?_⟩
      rw [connectedComponentIn_eq_image x.2]
      exact ⟨y, (show connectedComponent x = connectedComponent y from e) ▸ mem_connectedComponent,
        rfl⟩
  refine (finite_range r).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩

/-- Near `z` a map lifts the tetrahedron `t`. -/
def LiftsAt (t : τ) (f : EuclideanSpace ℝ (Fin 3) → M) (z : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ hz : simplexPoint z ∈ stdSimplex ℝ (Fin 4),
    (Quot.mk _ (f z) : BoundaryCollapse M) = h (Quot.mk _ ⟨t, ⟨simplexPoint z, hz⟩⟩)

variable {g h} in
/-- Two lifts near a point which one of them sends off the boundary agree near it. -/
theorem eventuallyEq_of_lift {t : τ} {f f' : EuclideanSpace ℝ (Fin 3) → M}
    {y : EuclideanSpace ℝ (Fin 3)} (hf : ∀ᶠ z in 𝓝 y, LiftsAt g h t f z)
    (hf' : ∀ᶠ z in 𝓝 y, LiftsAt g h t f' z)
    (hy : ∀ᶠ z in 𝓝 y, f' z ∉ (𝓡∂ 3).boundary M) : f =ᶠ[𝓝 y] f' := by
  filter_upwards [hf, hf', hy] with z ⟨hz, e⟩ ⟨_, e'⟩ hb
  have hfz : f z ∉ (𝓡∂ 3).boundary M := fun hb' => hb <|
    BoundaryCollapse.preimage_conePoints.subset
      (show Quot.mk _ (f' z) ∈ BoundaryCollapse.conePoints M from ⟨f z, hb', e.trans e'.symm⟩)
  have := congrArg BoundaryCollapse.interiorLift (e.trans e'.symm)
  rw [BoundaryCollapse.interiorLift_mk hfz, BoundaryCollapse.interiorLift_mk hb] at this
  exact Option.some_inj.1 this

/-- An open tetrahedron off finitely many of its points, those over cone points, has a
continuous injective lift into the interior. -/
theorem exists_openTetrahedron_lift [CompactSpace M] [IsManifold (𝓡∂ 3) 1 M] (t : τ) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → M),
      F.Finite ∧ IsPreconnected (openTetrahedron \ F) ∧
      IsOpen (openTetrahedron \ F) ∧ (openTetrahedron \ F).Nonempty ∧
      ContinuousOn f (openTetrahedron \ F) ∧ InjOn f (openTetrahedron \ F) ∧
      (∀ y ∈ openTetrahedron \ F, f y ∉ (𝓡∂ 3).boundary M ∧ LiftsAt g h t f y) ∧
      ∀ y ∈ openTetrahedron, ∀ f' : EuclideanSpace ℝ (Fin 3) → M,
        f' y ∉ (𝓡∂ 3).boundary M → LiftsAt g h t f' y → y ∉ F := by
  classical
  obtain ⟨m₀, -⟩ := Quot.exists_rep (h (Quot.mk _ ⟨t, TetrahedralGluing.simplexCentre⟩))
  let O := openTetrahedron
  let hmem := fun y : O => (mem_domain_of_mem_openTetrahedron y.2).1
  let q : O → g.space := fun y => Quot.mk _ ⟨t, ⟨simplexPoint y, hmem y⟩⟩
  have hq : Continuous q := continuous_quot_mk.comp
    ((continuous_sigmaMk (i := t) (σ := fun _ : τ => ↥(stdSimplex ℝ (Fin 4)))).comp
      ((continuous_simplexPoint.comp continuous_subtype_val).subtype_mk hmem))
  have hinj : Function.Injective q := fun y z e => by
    have h1 := TetrahedralGluing.eq_of_mk_eq_of_interior (p := ⟨t, ⟨simplexPoint y, hmem y⟩⟩)
      (fun c => (y.2 c).ne') e
    exact Subtype.ext (simplexPoint_injective
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)))
  let P : Set O := (h ∘ q) ⁻¹' BoundaryCollapse.conePoints M
  have hP : P.Finite := finite_conePoints.preimage ((h.injective.comp hinj).injOn)
  set F : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' P
  have hF : F.Finite := hP.image _
  have hopen : IsOpen (O \ F) := isOpen_openTetrahedron.sdiff hF.isClosed
  have hne : (O \ F).Nonempty := by
    have hy₀ : (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)) ∈ O :=
      fun i => Fin.cases (by norm_num [simplexPoint]) (fun j => by norm_num [simplexPoint]) i
    have hinf : O.Infinite :=
      infinite_of_mem_nhds _ (isOpen_openTetrahedron.mem_nhds hy₀)
    exact (hinf.sdiff hF).nonempty
  have hpre : IsPreconnected (O \ F) :=
    Manifold.isPreconnected_diff_finite (I := 𝓡 3)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      isOpen_openTetrahedron convex_openTetrahedron.isPreconnected
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hF
  have hout : ∀ y : ↥(O \ F), h (q ⟨y, y.2.1⟩) ∉ BoundaryCollapse.conePoints M := fun y hy =>
    y.2.2 ⟨⟨y, y.2.1⟩, hy, rfl⟩
  let e := BoundaryCollapse.interiorHomeo (M := M) BoundaryCollapse.isOpen_compl_conePoints
  let f₀ : ↥(O \ F) → M := fun y => (e.symm ⟨_, hout y⟩).1
  have hf₀ : Continuous f₀ := continuous_subtype_val.comp (e.symm.continuous.comp
    ((h.continuous.comp (hq.comp (continuous_subtype_val.subtype_mk fun y => y.2.1))).subtype_mk _))
  let f : EuclideanSpace ℝ (Fin 3) → M := fun y => if hy : y ∈ O \ F then f₀ ⟨y, hy⟩ else m₀
  have hfe : ∀ y (hy : y ∈ O \ F), f y = f₀ ⟨y, hy⟩ := fun y hy => dif_pos hy
  have hmk : ∀ y : ↥(O \ F), (Quot.mk _ (f₀ y) : BoundaryCollapse M) = h (q ⟨y, y.2.1⟩) :=
    fun y => congrArg Subtype.val (e.apply_symm_apply ⟨_, hout y⟩)
  refine ⟨F, f, hF, hpre, hopen, hne, ?_, ?_, fun y hy => ⟨?_, hmem ⟨y, hy.1⟩, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hf₀.congr fun y => (hfe y y.2).symm
  · intro y hy z hz e'
    rw [hfe y hy, hfe z hz] at e'
    have := (hmk ⟨y, hy⟩).symm.trans ((congrArg (Quot.mk _) e').trans (hmk ⟨z, hz⟩))
    exact congrArg Subtype.val (hinj (h.injective this))
  · rw [hfe y hy]
    exact fun hb => hout ⟨y, hy⟩ ⟨_, hb, hmk ⟨y, hy⟩⟩
  · rw [hfe y hy]
    exact hmk ⟨y, hy⟩
  · rintro y hy f' hb ⟨_, e'⟩ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, ex⟩ := hz
    exact hb (BoundaryCollapse.preimage_conePoints.subset
      (show Quot.mk _ (f' z.1) ∈ BoundaryCollapse.conePoints M from ⟨x, hx, ex.trans e'.symm⟩))

/-- All lifts of one tetrahedron have one local sign at all points of the open tetrahedron. -/
theorem exists_sign_of_openTetrahedron [CompactSpace M] [IsManifold (𝓡∂ 3) 1 M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (t : τ) :
    ∃ s : ℤ, ∀ (y : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → M),
      y ∈ openTetrahedron → f y ∉ (𝓡∂ 3).boundary M → (∀ᶠ z in 𝓝 y, LiftsAt g h t f z) →
      o.HasLocalSign f y s := by
  obtain ⟨F, f₀, -, hpre, hop, ⟨y₀, hy₀⟩, hc, hi, hl, hF⟩ := exists_openTetrahedron_lift g h t
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o hop hc hi hy₀
  refine ⟨s, fun y f hy hb hev => ?_⟩
  have hy' : y ∈ openTetrahedron \ F := ⟨hy, hF y hy f hb hev.self_of_nhds⟩
  exact (hs.of_isPreconnected (by norm_num) hop hc hi hpre subset_rfl hy₀ (z := y) hy').congr
    (eventuallyEq_of_lift hev (eventually_of_mem (hop.mem_nhds hy') fun z hz => (hl z hz).2)
      (eventually_of_mem (hop.mem_nhds hy') fun z hz => (hl z hz).1)).symm

variable {g h} in
/-- A lift has only one sign at a point of the open tetrahedron. -/
theorem hasLocalSign_unique_of_lift [CompactSpace M] [IsManifold (𝓡∂ 3) 1 M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {t : τ} {s s' : ℤ}
    {y : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → M} (hy : y ∈ openTetrahedron)
    (hb : f y ∉ (𝓡∂ 3).boundary M) (hev : ∀ᶠ z in 𝓝 y, LiftsAt g h t f z)
    (hs : o.HasLocalSign f y s) (hs' : o.HasLocalSign f y s') : s = s' := by
  obtain ⟨F, f₀, -, -, hop, -, hc, hi, hl, hF⟩ := exists_openTetrahedron_lift g h t
  have hy' : y ∈ openTetrahedron \ F := ⟨hy, hF y hy f hb hev.self_of_nhds⟩
  have e := eventuallyEq_of_lift hev (eventually_of_mem (hop.mem_nhds hy') fun z hz => (hl z hz).2)
    (eventually_of_mem (hop.mem_nhds hy') fun z hz => (hl z hz).1)
  exact (hs.congr e).unique hop hc hi hy' (hs'.congr e)

end Ptolemy

end
