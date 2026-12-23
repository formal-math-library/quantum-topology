/-
The zero surgery along the lift as the boundary of the completed cover of a degree.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.CoverPhase
import Canon.Lemmas.TopologicalTheories.CG.Assembly.SurgeryWinding
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.Compatible
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionManifold
import Canon.Lemmas.TopologicalTheories.CG.PieceP.BoundaryLift
import Canon.Lemmas.TopologicalTheories.CG.PieceP.CompletionPiece
import Canon.Lemmas.Knot.HalfSolvable.Exterior

/-!
# The boundary of the piece

Let `P` be the trace of a filling over a slice disc, `S` its sphere and `a` a degree off `S` that
is the winding of the core coordinate on the boundary.  The zero surgery along the lift of the knot
to the branched cover embeds onto the boundary of the completion of the cover of `a`, off the
branch set, so that on the complement of the lift it is homotopic to a given lift and, up to a
sign, the degree upstairs restricts to a given degree of the zero surgery.

## Main results

* `FarTopology.CG.connectedSpace_of_isLiftMeridian`: the zero surgery along the lift is connected.
* `FarTopology.CG.DegreeCover.exists_pieceBoundary`: the boundary of the piece.
* `FarTopology.CG.DegreeCover.exists_signedDegree`: the degree off the branch set with that sign.
-/

open Set Metric Function Topology Filter TopManifold TopManifold.SolidTorusGluing
open AlgebraicTopology SingularHomology CassonGordon SingularSimplex Manifold3
open Knot.CassonGordon Knot.IsZeroSurgeryOfLift
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {K : Link (𝓡 3) Sphere₃ 1}

section Completion

variable {n : ℕ}

namespace DegreeCover

variable {X : Type} [TopologicalSpace X] {a : singularCochain X ℤ 1}

/-- A power of the deck transformation moves a lift of a part to a lift of the same part. -/
theorem range_zpow_deck_comp (C : DegreeCover a n) (j : ℤ) {Y : Type} {g : Y → C.E} {B : Set X}
    (hg : range g = C.proj ⁻¹' B) :
    range (fun y => (C.deck ^ j) (g y)) = C.proj ⁻¹' B := by
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    rw [mem_preimage, C.proj_zpow]
    exact hg.subset (mem_range_self y)
  · intro hw
    obtain ⟨y, hy⟩ := hg.superset (show (C.deck ^ j).symm w ∈ C.proj ⁻¹' B by
      rw [mem_preimage, ← C.proj_zpow j, (C.deck ^ j).apply_symm_apply]
      exact hw)
    exact ⟨y, by simp only [hy, (C.deck ^ j).apply_symm_apply]⟩

/-- A power of the deck transformation does not change the degree of loops. -/
theorem degree_zpow_deck_comp [NeZero n] (C : DegreeCover a n) (j : ℤ) {Y : Type}
    [TopologicalSpace Y] (g : C(Y, C.E)) {y : Y} (γ : Path y y) :
    C.degree (ofPath (γ.map (((C.deck ^ j : C.E ≃ₜ C.E) : C(C.E, C.E)).comp g).continuous)) =
      C.degree (ofPath (γ.map g.continuous)) := by
  have h₁ := C.apply_map_path (γ.map (((C.deck ^ j : C.E ≃ₜ C.E) : C(C.E, C.E)).comp g).continuous)
  have h₀ := C.apply_map_path (γ.map g.continuous)
  rw [sub_self, add_zero] at h₁ h₀
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne n)) ?_
  rw [← h₁, ← h₀]
  exact congrArg a (ext_toMap fun s => by
    rw [toMap_ofPath, toMap_ofPath]
    exact C.proj_zpow j _)

/-- A map into the completion that misses the branch set is a map into the cover. -/
theorem exists_ofCover_comp_eq {P : Type} [TopologicalSpace P] {S : Set P}
    {a : singularCochain ↥Sᶜ ℤ 1} (C : DegreeCover a n) {Y : Type} [TopologicalSpace Y]
    (v : C(Y, Completion C.proj)) (hv : ∀ y, Completion.proj (v y) ∉ S) :
    ∃ w : C(Y, C.E), ∀ y, Completion.ofCover (w y) = v y := by
  have hof := Completion.isOpenEmbedding_ofCover (p := ⇑C.proj) C.proj.continuous
  let w : C(Y, C.E) :=
    ⟨fun y => hof.isEmbedding.toHomeomorph.symm
        ⟨v y, Completion.exists_ofCover_of_proj_notMem (hv y)⟩,
      hof.isEmbedding.toHomeomorph.symm.continuous.comp (v.continuous.subtype_mk _)⟩
  exact ⟨w, fun y => congrArg Subtype.val (hof.isEmbedding.toHomeomorph.apply_symm_apply _)⟩

/-- The lift of a boundary in the completion. -/
theorem completionLift_boundary {P : Type} [TopologicalSpace P] {S : Set P}
    {a : singularCochain ↥Sᶜ ℤ 1} (C : DegreeCover a n) {B : Set P} (hSB : Disjoint S B)
    (hbd : ∀ w, w ∈ boundary 4 (Completion C.proj) ↔ Completion.proj w ∈ B) {Y : Type}
    [TopologicalSpace Y] {ι : C(Y, C.E)} (hι : IsEmbedding ι)
    (hr : range ι = C.proj ⁻¹' (Subtype.val ⁻¹' B)) :
    IsEmbedding (fun y => Completion.ofCover (p := C.proj) (ι y)) ∧
      range (fun y => Completion.ofCover (p := C.proj) (ι y)) = boundary 4 (Completion C.proj) ∧
      Disjoint (Completion.proj (p := C.proj) ⁻¹' S)
        (range fun y => Completion.ofCover (p := C.proj) (ι y)) := by
  have hof := Completion.isOpenEmbedding_ofCover (p := ⇑C.proj) C.proj.continuous
  have hin : ∀ y, Completion.proj (Completion.ofCover (p := C.proj) (ι y)) ∈ B := fun y =>
    hr.subset (mem_range_self y)
  refine ⟨hof.isEmbedding.comp hι,
    subset_antisymm (range_subset_iff.2 fun y => (hbd _).2 (hin y)) fun w hw => ?_,
    disjoint_left.2 fun w hw ⟨y, hy⟩ => disjoint_left.1 hSB hw (hy ▸ hin y)⟩
  obtain ⟨x, rfl⟩ := Completion.exists_ofCover_of_proj_notMem (u := w)
    fun h => disjoint_left.1 hSB h ((hbd w).1 hw)
  obtain ⟨y, rfl⟩ := hr.superset ((hbd _).1 hw)
  exact ⟨y, rfl⟩

end DegreeCover

end Completion

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {o : Manifold.Orientation (𝓡 3) M} {p : M → Sphere₃}
  {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}

/-- **The zero surgery along the lift is connected and compact**: the complement of the lift is
connected and dense in it. -/
theorem connectedSpace_of_isLiftMeridian (hc : IsSmoothCyclicBranchedCover n K o p)
    (hN : IsLiftMeridian K o p oN f μ) : ConnectedSpace N ∧ CompactSpace N := by
  obtain ⟨-, ν, ψ, γ, -, hψ, hf, -, -⟩ := hN
  obtain ⟨-, hcpt, hsrc, ν', hν', htgt, -, -⟩ := hψ
  have := hc.pathConnectedSpace_preimage_compl
  have hr : range f = ψ.target := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [hf]
      exact ψ.map_source (hsrc.symm ▸ x.2)
    · intro hy
      exact ⟨⟨ψ.symm y, hsrc ▸ ψ.map_target hy⟩, (hf _).trans (ψ.right_inv hy)⟩
  have hd : DenseRange f := by
    show Dense (range f)
    rw [hr, htgt]
    intro y
    by_cases hy : y ∈ ν' '' ({0} ×ˢ univ)
    swap
    · exact subset_closure hy
    obtain ⟨⟨_, v⟩, ⟨rfl, -⟩, rfl⟩ := hy
    have hmem : ((0 : ℂ), v) ∈ ν'.source := hν'.symm ▸ ⟨mem_ball_self one_pos, mem_univ _⟩
    have ht : Tendsto (fun s : ℝ => ν' ((s : ℂ), v)) (𝓝[>] 0) (𝓝 (ν' ((0 : ℂ), v))) := by
      have hg : Tendsto (fun s : ℝ => ((s : ℂ), v)) (𝓝 0) (𝓝 ((0 : ℂ), v)) := by
        simpa using (by fun_prop : Continuous fun s : ℝ => ((s : ℂ), v)).tendsto 0
      exact (((ν'.contMDiffOn_toFun.continuousOn).continuousAt
        (ν'.open_source.mem_nhds hmem)).tendsto.comp hg).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rintro ⟨⟨w, v'⟩, ⟨hw, -⟩, h⟩
    obtain rfl : w = 0 := hw
    have hv' : ((0 : ℂ), v') ∈ ν'.source := hν'.symm ▸ ⟨mem_ball_self one_pos, mem_univ _⟩
    have hsv : ((s : ℂ), v) ∈ ν'.source := hν'.symm ▸ ⟨mem_ball_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      exact hs.2), mem_univ _⟩
    have h' := congrArg Prod.fst (ν'.toPartialEquiv.injOn hv' hsv h)
    exact hs.1.ne' (Complex.ofReal_eq_zero.1 h'.symm)
  refine ⟨connectedSpace_iff_univ.2 ?_, hcpt⟩
  rw [← hd.closure_range]
  exact (isConnected_range f.continuous).closure

variable {T : Tube K}

/-- The zero surgery along the lift as a covering of the zero surgery on the knot, with the winding
of a given core coordinate on it. -/
theorem exists_windingCover (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hn : n ≠ 0)
    (hc : IsSmoothCyclicBranchedCover n K o p) (hN : IsLiftMeridian K o p oN f μ)
    [Finite (integralH1 M)] {d : integralH1 N →+ ℤ} (hd : d μ = 1)
    {U : C(T.ZeroSurgerySpace, Circle)} (hU : ∀ q, U (T.newTorus q) = q.2) :
    ∃ (U' : C(T.ZeroSurgerySpace, Circle)) (Θ : C(↥(K.carrier)ᶜ, T.ZeroSurgerySpace))
      (π : C(N, T.ZeroSurgerySpace)) (φ : C(N, Circle)) (ε : ℤ),
      (∀ c, Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map U c) =
        Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map U' c)) ∧
      (∃ z, Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map U' z) = 1) ∧
      (∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), Θ ⟨x, h⟩ = T.toSurgery x) ∧
      IsCoveringMap π ∧ (∀ a, φ a ^ n = U' (π a)) ∧ Injective (fun a => (π a, φ a)) ∧
      (∀ m v, v ^ n = U' m → ∃ a, π a = m ∧ φ a = v) ∧
      (π.comp f).Homotopic (Θ.comp hc.coverMap) ∧ IsUnit ε ∧
      ∀ x, Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (integralH1.map U' (integralH1.map π x)) = n * (ε * d x) := by
  obtain ⟨U', Θ, π, φ, hU', hΘ, -, hπ, hroot, hinj, hsurj, hπf, hunit⟩ :=
    exists_boundaryCover T hT ho hn hc hN
  obtain ⟨ε, hε, hεd⟩ := exists_sign_degree_eq hc hN hroot hunit hd
  obtain ⟨m, -, hm⟩ := exists_surgeryCore hT
  refine ⟨U', Θ, π, φ, ε, fun c => by rw [map_eq_of_newTorus hT hU hU'],
    ⟨integralH1.map m integralH1.circleGenerator, ?_⟩, hΘ, hπ, hroot, hinj,
    hsurj, hπf, hε, fun x => (hεd x).2⟩
  rw [← integralH1.map_comp_apply, hm hU', integralH1.map_id, LinearMap.id_apply,
    integralH1.circleHomologyOneEquiv_circleGenerator]

/-- The zero surgery along the lift inside the cover of a degree that is on the boundary the
winding of a core coordinate. -/
theorem DegreeCover.exists_surgeryLift {X : Type} [TopologicalSpace X] [T2Space X]
    {aS : singularCochain X ℤ 1} (haS : aS ∈ singularCocyclesB ℤ X ℤ 1)
    {iS₀ : C(T.ZeroSurgerySpace, X)} (hiS₀ : Injective iS₀)
    {U : C(T.ZeroSurgerySpace, Circle)} (hU : ∀ q, U (T.newTorus q) = q.2)
    (hloop : ∀ {x : T.ZeroSurgerySpace} (γ : Path x x),
      aS (ofPath (γ.map iS₀.continuous)) = phaseCochain U (ofPath γ))
    [NeZero n] (C : DegreeCover aS n) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hc : IsSmoothCyclicBranchedCover n K o p) (hN : IsLiftMeridian K o p oN f μ)
    [Finite (integralH1 M)] {d : integralH1 N →+ ℤ} (hd : d μ = 1) :
    ∃ (Θ : C(↥(K.carrier)ᶜ, T.ZeroSurgerySpace)) (π : C(N, T.ZeroSurgerySpace)) (ι : C(N, C.E))
      (ε : ℤ), (∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), Θ ⟨x, h⟩ = T.toSurgery x) ∧
      (π.comp f).Homotopic (Θ.comp hc.coverMap) ∧ IsEmbedding ι ∧
      range ι = C.proj ⁻¹' range iS₀ ∧ (∀ b, C.proj (ι b) = iS₀ (π b)) ∧ IsUnit ε ∧
      ∀ (x : N) (γ : Path x x),
        C.degree (ofPath (γ.map ι.continuous)) =
          ε * d (chainClass (Finsupp.single (ofPath γ) 1)) := by
  obtain ⟨U', Θ, π, φ, ε, hw, ⟨z, hz⟩, hΘ, hπ, hroot, hinj, hsurj, hπf, hε, hεd⟩ :=
    exists_windingCover hT ho (NeZero.ne n) hc hN hd hU
  obtain ⟨hconn, hcpt⟩ := connectedSpace_of_isLiftMeridian hc hN
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 hconn
  have := Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace T
  obtain ⟨ι, hι, hιr, hιp, hιd⟩ := C.exists_boundaryLift haS hiS₀ (U := U')
    (fun y γ => by rw [hloop γ, ← circleHomologyOneEquiv_map_chainClass_ofPath, hw])
    hz hπ hroot hinj hsurj (d := d) (ε := ε) hεd
  exact ⟨Θ, π, ι, ε, hΘ, hπf, hι, hιr, hιp, hε, hιd⟩

/-- The zero surgery along the lift inside the cover, moved so that on the complement of the lift
it is homotopic to a given lift. -/
theorem DegreeCover.exists_adjustedLift {X : Type} [TopologicalSpace X] [T2Space X]
    {aS : singularCochain X ℤ 1} (haS : aS ∈ singularCocyclesB ℤ X ℤ 1)
    {iS₀ : C(T.ZeroSurgerySpace, X)} (hiS₀ : Injective iS₀)
    {U : C(T.ZeroSurgerySpace, Circle)} (hU : ∀ q, U (T.newTorus q) = q.2)
    (hloop : ∀ {x : T.ZeroSurgerySpace} (γ : Path x x),
      aS (ofPath (γ.map iS₀.continuous)) = phaseCochain U (ofPath γ))
    [NeZero n] (C : DegreeCover aS n) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hc : IsSmoothCyclicBranchedCover n K o p) (hN : IsLiftMeridian K o p oN f μ)
    [Finite (integralH1 M)] {d : integralH1 N →+ ℤ} (hd : d μ = 1) {l : C(↥(K.carrier)ᶜ, X)}
    (hl : ∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), iS₀ (T.toSurgery x) = l ⟨x, h⟩)
    {v : C(↥((p ⁻¹' K.carrier)ᶜ), C.E)} (hv : ∀ m, C.proj (v m) = l (hc.coverMap m)) :
    ∃ (ι : C(N, C.E)) (ε : ℤ), IsEmbedding ι ∧ range ι = C.proj ⁻¹' range iS₀ ∧
      (ι.comp f).Homotopic v ∧ IsUnit ε ∧
      ∀ (x : N) (γ : Path x x), d (chainClass (Finsupp.single (ofPath γ) 1)) =
        ε * C.degree (ofPath (γ.map ι.continuous)) := by
  obtain ⟨Θ, π, ι₀, ε, hΘ, hπf, hι₀, hι₀r, hι₀p, hε, hι₀d⟩ :=
    C.exists_surgeryLift haS hiS₀ hU hloop hT ho hc hN hd
  have := hc.pathConnectedSpace_preimage_compl
  obtain ⟨j, -, hjh⟩ := exists_boundaryLift_homotopic Θ hΘ (i := iS₀) (l := l) hl hπf
    C.isCoveringMap C.proj_deck C.exists_zpow_deck_eq hι₀p (v := v) hv
  refine ⟨((C.deck ^ j : C.E ≃ₜ C.E) : C(C.E, C.E)).comp ι₀, ε,
    (C.deck ^ j).isEmbedding.comp hι₀, C.range_zpow_deck_comp j hι₀r, hjh, hε, fun x γ => ?_⟩
  rw [C.degree_zpow_deck_comp j ι₀ γ, hι₀d, ← mul_assoc, Int.isUnit_mul_self hε, one_mul]

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q] {e : C(Sphere₃, Q)}
  {D : Set Q}

/-- The sphere in the trace lies off the boundary, and the boundary of the completion over it is
over the boundary. -/
theorem DegreeCover.mem_boundary_trace_iff (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) {k : Fin 1 × Circle → Sphere₃}
    (hD : IsSliceDisc D (e '' range k)) (hk : ∀ i t, k (i, Circle.exp t) = K i t)
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1} [NeZero n] (C : DegreeCover aS n)
    (hC : IsTotallyBranched C.proj C.deck) :
    Disjoint (traceSphere T e D) (boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus)) ∧
      ∀ w, w ∈ boundary 4 (Completion C.proj) ↔
        Completion.proj w ∈ boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus) := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  obtain ⟨hScl, hflat, hSb⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb hD hk
  exact ⟨hSb, hC.mem_boundary_iff C.isCoveringMap (NeZero.pos n) C.card_fiber
    (isTopologicalManifold_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
      isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset)
    ⟨by norm_num, hScl, fun x hx => Or.inl (hflat x hx)⟩⟩

/-- **The boundary of the piece.**  The zero surgery along the lift embeds onto the boundary of
the completion, off the branch set, homotopic on the complement of the lift to a given lift of
the projection, and a sign times the degree upstairs reads a degree that is one on the
meridian. -/
theorem DegreeCover.exists_pieceBoundary (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) {k : Fin 1 × Circle → Sphere₃}
    (hD : IsSliceDisc D (e '' range k)) (hk : ∀ i t, k (i, Circle.exp t) = K i t)
    (hT : T.IsZeroFramed) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus)} (heP : IsEmbedding eP)
    (hePb : range eP = boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus))
    (hext : ∀ x : T.exterior, eP (T.toSurgery x) = inlMap _ _ (e x))
    {iS₀ : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ)} (hiS₀ : ∀ x, (iS₀ x).1 = eP x)
    {U : C(T.ZeroSurgerySpace, Circle)} (hU : ∀ q, U (T.newTorus q) = q.2)
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (haS : aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1)
    (hloop : ∀ {x : T.ZeroSurgerySpace} (γ : Path x x),
      aS (ofPath (γ.map iS₀.continuous)) = phaseCochain U (ofPath γ))
    [NeZero n] (C : DegreeCover aS n) (hC : IsTotallyBranched C.proj C.deck)
    (hc : IsSmoothCyclicBranchedCover n K o p) (hN : IsLiftMeridian K o p oN f μ)
    [Finite (integralH1 M)] {d : integralH1 N →+ ℤ} (hd : d μ = 1)
    (v : C(↥((p ⁻¹' K.carrier)ᶜ), Completion C.proj))
    (hv : ∀ m, Completion.proj (v m) = inlMap (e ∘ T.circleTubeMap) handleTorus (e (p m))) :
    ∃ iN : C(N, Completion C.proj), IsEmbedding iN ∧
      range iN = boundary 4 (Completion C.proj) ∧
      Disjoint (Completion.proj (p := C.proj) ⁻¹' traceSphere T e D) (range iN) ∧
      (iN.comp f).Homotopic v ∧
      ∃ (ι : C(N, C.E)) (ε : ℤ), IsUnit ε ∧ (∀ x, iN x = Completion.ofCover (ι x)) ∧
        ∀ (x : N) (γ : Path x x), d (chainClass (Finsupp.single (ofPath γ) 1)) =
          ε * C.degree (ofPath (γ.map ι.continuous)) := by
  have hb := C.mem_boundary_trace_iff hQ he heb hD hk hC
  have : T2Space (Glued (e ∘ T.circleTubeMap) handleTorus) := t2Space_glued hQ
    (he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding) isTopologicalManifold_handle
    isEmbedding_handleTorus
  have hiY : Injective iS₀ := fun a b h => heP.injective (by rw [← hiS₀, ← hiS₀, h])
  obtain ⟨vE, hvE⟩ := C.exists_ofCover_comp_eq v fun m => by
    rw [hv]
    exact inlMap_notMem_traceSphere he heb hD hk m.2
  let l : C(↥(K.carrier)ᶜ, ↥(traceSphere T e D)ᶜ) :=
    ⟨fun y => ⟨inlMap _ _ (e y), inlMap_notMem_traceSphere he heb hD hk y.2⟩,
      ((inlMap _ _).continuous.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨ι, ε, hι, hιr, hιh, hε, hιd⟩ := C.exists_adjustedLift haS hiY hU hloop hT ho hc hN hd
    (l := l) (fun x h => Subtype.ext ((hiS₀ _).trans (hext x))) (v := vE) fun m => Subtype.ext (by
      show (C.proj (vE m)).1 = _
      rw [← Completion.proj_ofCover (p := ⇑C.proj), hvE, hv]
      rfl)
  let oc : C(C.E, Completion C.proj) := ⟨Completion.ofCover,
    (Completion.isOpenEmbedding_ofCover C.proj.continuous).continuous⟩
  have hr : range iS₀ = Subtype.val ⁻¹' range eP := Set.ext fun y => ⟨fun ⟨x, hx⟩ =>
    ⟨x, (hiS₀ x).symm.trans (congrArg Subtype.val hx)⟩,
    fun ⟨x, hx⟩ => ⟨x, Subtype.ext ((hiS₀ x).trans hx)⟩⟩
  rw [hr, hePb] at hιr
  have hlift := C.completionLift_boundary hb.1 hb.2 hι hιr
  refine ⟨oc.comp ι, hlift.1, hlift.2.1, hlift.2.2, ?_, ι, ε, hε, fun x => rfl, hιd⟩
  have hv' : v = oc.comp vE := ContinuousMap.ext fun m => (hvE m).symm
  rw [hv', ContinuousMap.comp_assoc]
  exact (ContinuousMap.Homotopic.refl oc).comp hιh

/-- **The signed degree off the branch set.**  For a unit `ε` and a map into the cover reading
`ε` times the degree as `d`, a cocycle off the branch set is `ε` times the degree, reads `d` on the
loops and is one on loops near every point of the branch set. -/
theorem DegreeCover.exists_signedDegree {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    {S : Set P} {a : singularCochain ↥Sᶜ ℤ 1} [NeZero n] (C : DegreeCover a n)
    (ha : a ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : P) ∈ U) ∧ a (ofPath γ) = 1)
    {iN : C(Y, Completion C.proj)} {ι : C(Y, C.E)} (hι : ∀ x, iN x = Completion.ofCover (ι x))
    {ε : ℤ} (hε : IsUnit ε) {d : integralH1 Y →+ ℤ}
    (hd : ∀ (x : Y) (γ : Path x x), d (chainClass (Finsupp.single (ofPath γ) 1)) =
      ε * C.degree (ofPath (γ.map ι.continuous))) :
    ∃ (iS : C(Y, ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ))
      (aSn : singularCochain ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ ℤ 1),
      (∀ x, (iS x : Completion C.proj) = iN x) ∧
      aSn ∈ singularCocyclesB ℤ ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ ℤ 1 ∧
      (∀ g : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ),
        (∀ z, (g z : Completion C.proj) = Completion.ofCover z) →
          ∀ e, aSn (singularSimplexMap 1 g e) = ε * C.degree e) ∧
      (∀ (x : Y) (γ : Path x x), d (chainClass (Finsupp.single (ofPath γ) 1)) =
        aSn (singularSimplexMap 1 iS (ofPath γ))) ∧
      ∀ v ∈ Completion.proj (p := C.proj) ⁻¹' S, ∀ U ∈ 𝓝 v,
        ∃ (y : ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ) (γ : Path y y),
          (∀ t, (γ t : Completion C.proj) ∈ U) ∧ aSn (ofPath γ) = 1 := by
  obtain ⟨h, dS, hh, hdS, hdeg, hnear⟩ := C.exists_complDegree ha hmer
  let hC : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ) := h
  have hg : ∀ g : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ),
      (∀ z, (g z : Completion C.proj) = Completion.ofCover z) → g = hC := fun g hg =>
    ContinuousMap.ext fun z => Subtype.ext ((hg z).trans (hh z).symm)
  refine ⟨hC.comp ι, ε • dS, fun x => (hh _).trans (hι x).symm, Submodule.smul_mem _ ε hdS,
    fun g hg' e => ?_, fun x γ => ?_, fun v hv U hU => ?_⟩
  · rw [hg g hg', Pi.smul_apply, smul_eq_mul, hdeg]
  · rw [hd, Pi.smul_apply, smul_eq_mul, ← hdeg]
    congr 2
  · obtain ⟨y, γ, hγU, hγ⟩ := hnear v hv U hU
    rcases Int.isUnit_iff.1 hε with rfl | rfl
    · exact ⟨y, γ, hγU, by rw [Pi.smul_apply, one_smul, hγ]⟩
    · refine ⟨y, γ.symm, fun t => hγU _, ?_⟩
      rw [Pi.smul_apply, SingularCochain.map_ofPath_symm
        ((singularCocycles_one_eq ℤ _ ℤ).le hdS), hγ]
      rfl

end FarTopology.CG

end
