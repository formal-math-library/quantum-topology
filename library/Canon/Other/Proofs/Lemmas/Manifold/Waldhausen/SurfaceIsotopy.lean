import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Marking
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceStraightening
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SameCusps
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryLoop
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption

/-!
# Homeomorphisms of bordered surfaces

A homeomorphism of a connected surface with boundary that fixes the boundary and the classes of
the paths between boundary points is isotopic to the identity relative to the boundary.

Route: near the boundary the homeomorphism becomes the identity, elsewhere smooth. It keeps the
cusp pairs of the edges of a triangulation with its vertices on the boundary, so an isotopy puts
every edge back and the Alexander trick does the rest.

## Main results

* `Canon.MarkedSurface.isIsotopicToIdRel_of_fixesPathClasses`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology unitInterval

namespace Canon

/-- Path classes stay fixed under composition with an isotopy relative to the set. -/
theorem FixesPathClasses.trans_isIsotopicToIdRel {X : Type*} [TopologicalSpace X] {A : Set X}
    {f φ : X ≃ₜ X} (hφ : IsIsotopicToIdRel A φ) (hf : FixesPathClasses A (f : C(X, X))) :
    FixesPathClasses A (φ.trans f : C(X, X)) := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hφ
  have hφA : ∀ x ∈ A, φ x = x := fun x hx => by
    simpa [hFA 1 x hx] using (congrArg Prod.snd (hF1 x)).symm
  intro x hx y hy p
  obtain ⟨hfx, hfy, hp⟩ := hf x hx y hy p
  refine ⟨(congrArg f (hφA x hx)).trans hfx, (congrArg f (hφA y hy)).trans hfy,
    Path.Homotopic.trans ⟨?_⟩ hp⟩
  refine { toFun := fun q => f (F (σ q.1, p q.2)).2
           continuous_toFun := by fun_prop
           map_zero_left := fun u => ?_
           map_one_left := fun u => ?_
           prop' := fun t u hu => ?_ }
  · show f (F (σ 0, p u)).2 = f (φ (p u))
    rw [unitInterval.symm_zero, hF1]
  · show f (F (σ 1, p u)).2 = f (p u)
    rw [unitInterval.symm_one, hF0]
  · show f (F (σ t, p u)).2 = f (φ (p u))
    have hu' : p u ∈ A := by rcases hu with rfl | rfl <;> simpa
    rw [hFA _ _ hu', hφA _ hu']

/-- A partial diffeomorphism restricts to an open set. -/
private lemma exists_partialDiffeomorph_source_subset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] (Φ : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) M ℂ ∞)
    {x : M} (hx : x ∈ Φ.source) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ Ψ : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) M ℂ ∞, x ∈ Ψ.source ∧ Ψ.source ⊆ U := by
  let e := Φ.toOpenPartialHomeomorph.restr U
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
            contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }, ?_, ?_⟩
  · exact ⟨hx, hU.interior_eq.symm ▸ hxU⟩
  · exact fun y hy => interior_subset hy.2

namespace MarkedSurface

/-- A homeomorphism of a surface that is the identity near the boundary becomes, by a motion
relative to the boundary, an orientation preserving diffeomorphism. -/
private theorem exists_diffeomorph_rel (P : MarkedSurface) [ConnectedSpace P.carrier]
    (hb : P.boundary.Nonempty) {f : P.carrier ≃ₜ P.carrier} {U : Set P.carrier} (hU : IsOpen U)
    (hAU : P.boundary ⊆ U) (hfU : ∀ x ∈ U, f x = x) :
    ∃ (φ : P.carrier ≃ₜ P.carrier) (e : P.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ P.carrier),
      IsIsotopicToIdRel P.boundary φ ∧
      IsOrientationPreserving P.orientation P.orientation e ∧ ∀ x, e x = f (φ x) := by
  have hA : IsClosed P.boundary := by
    rw [MarkedSurface.boundary, ← manifoldBoundary_eq_boundary]
    exact isClosed_manifoldBoundary
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨W, hW, hAW, hWV⟩ := normal_exists_closure_subset hA hV hAV
  have hint : ∀ x, x ∉ P.boundary → (𝓡∂ 2).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  have hfid : ∀ x ∈ U, f =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem (hU.mem_nhds hx) hfU
  have hfint : ∀ x, x ∉ P.boundary → f x ∉ P.boundary := fun x hx h =>
    hx ((f.injective (hfU _ (hAU h))) ▸ h)
  obtain ⟨T, hT, hTb, hT0, hTU, hTd⟩ := exists_motion_localDiffeomorphAt (J := 𝓡∂ 2) f
    (K := closure V) (C := Vᶜ) (U := (closure W)ᶜ) isClosed_closure
    (fun x hx => ((Diffeomorph.refl (𝓡∂ 2) P.carrier ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
      (hfid x (hVU hx)))
    hV.isClosed_compl.isCompact
    (fun x hx => by
      obtain ⟨Φ, hΦ⟩ := exists_planeDiffeomorph (hint x fun h => hx (hAV h))
      exact exists_partialDiffeomorph_source_subset Φ hΦ isClosed_closure.isOpen_compl
        fun h => hx (hWV h))
    (fun x hx => exists_planeDiffeomorph (hint _ (hfint x fun h => hx (hAV h))))
  let φ : P.carrier ≃ₜ P.carrier := (show Continuous (Equiv.ofBijective _ (hTb 1)) from
    hT.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  have hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ T 1) := fun x => hTd x (by
    by_cases h : x ∈ V
    exacts [.inl (subset_closure h), .inr h])
  let e := hd.diffeomorphOfBijective (f.bijective.comp (hTb 1))
  have hTA : ∀ t, ∀ x ∈ P.boundary, T t x = x := fun t x hx =>
    hTU t x fun h => h (subset_closure (hAW hx))
  refine ⟨φ, e, IsIsotopicToIdRel.of_bijective T hT hTb hT0 (fun _ => rfl) hTA, fun y => ?_,
    fun _ => rfl⟩
  obtain ⟨a, ha⟩ := hb
  have hea : (e : P.carrier → P.carrier) =ᶠ[𝓝 a] id := by
    filter_upwards [hW.mem_nhds (hAW ha), hU.mem_nhds (hAU ha)] with x hx hxU
    show f (T 1 x) = x
    rw [hTU 1 x fun h => h (subset_closure hx), hfU x hxU]
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun x _ => (e.contMDiff.of_le (by simp)) x)
    (fun x _ => bijective_differential (e.isLocalDiffeomorph x) (by simp)) (mem_univ a)
    ((preservesOrientationAt_id a).congr hea) (mem_univ y)

end MarkedSurface

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {A : Type*}
  {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} [TopologicalSpace A] [DiscreteTopology A]

/-- A lift is carried along a family of paths free of marked points inside. -/
private lemma exists_liftJoins_of_family {H : I × ℝ → S.carrier}
    (hH : ContinuousOn H (univ ×ˢ Icc 0 1)) {v v' : S.carrier} (hv : v ∈ S.marked)
    (hv' : v' ∈ S.marked) (h₀ : ∀ t, H (t, 0) = v) (h₁ : ∀ t, H (t, 1) = v')
    (hm : ∀ t, MapsTo (fun s => H (t, s)) (Ioo 0 1) (S.marked : Set S.carrier)ᶜ)
    {γ : ℝ → S.carrier} (h0 : EqOn γ (fun s => H (0, s)) (Ioo 0 1))
    {G : ℝ → T.CrossingSpace w} {c c' : T.Cusp w} (hj : T.LiftJoins w γ G c c') :
    ∃ G', T.LiftJoins w (fun s => H (1, s)) G' c c' := by
  obtain ⟨d, d', G', hd, hd'⟩ := exists_lift_family (T := T) (w := w) hH hv hv' h₀ h₁ hm hj.1
    fun s hs => (hj.2.1 s hs).trans (h0 hs)
  obtain ⟨rfl, rfl⟩ := hd.unique (hj.congr h0)
  exact ⟨G', hd'⟩

/-- Interior arcs with the same ends that are homotopic relative to them have the same cusp pairs,
the surface being pushed off its boundary. -/
private theorem cuspPairs_subset_of_homotopy (hV : S.BoundaryMarked)
    {h : I → S.carrier → S.carrier} (hh : Continuous fun p : I × S.carrier => h p.1 p.2)
    (h0 : ∀ x, h 0 x = x) (hA : ∀ s, s ≠ 0 → ∀ x, h s x ∉ S.boundary) {a b : IdealArc S}
    {H : I × ℝ → S.carrier} (hH : ContinuousOn H (univ ×ˢ Icc 0 1))
    (hHa : ∀ u ∈ Icc (0 : ℝ) 1, H (0, u) = a u) (hHb : ∀ u ∈ Icc (0 : ℝ) 1, H (1, u) = b u)
    (he₀ : ∀ t, H (t, 0) = a 0) (he₁ : ∀ t, H (t, 1) = a 1) :
    T.cuspPairs w a ⊆ T.cuspPairs w b := by
  let τ : ℝ → I := fun u => projIcc 0 1 zero_le_one (u * (1 - u))
  let μ : I → ℝ → I := fun t u => t * τ u
  have hτ : ∀ u ∈ Ioo (0 : ℝ) 1, τ u ≠ 0 := fun u hu => by
    intro e
    have h1 : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.2 hu.2)
    have h2 : u * (1 - u) ≤ 1 := by nlinarith [hu.1, hu.2]
    have := congrArg Subtype.val ((projIcc_of_mem zero_le_one ⟨h1.le, h2⟩).symm.trans e)
    exact h1.ne' this
  have hτ0 : τ 0 = 0 ∧ τ 1 = 0 := by
    constructor <;> exact Subtype.ext (by simp [τ])
  have hμ : Continuous fun p : I × ℝ => μ p.1 p.2 :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop)))) _
  have hmarked : ∀ t, ∀ u ∈ Ioo (0 : ℝ) 1, h (τ u) (H (t, u)) ∉ S.marked := fun t u hu hm =>
    hA _ (hτ u hu) _ (hV hm)
  -- one end of the family is pushed off gradually
  have push : ∀ γ : ℝ → S.carrier, ContinuousOn γ (Icc 0 1) →
      (∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ S.marked) →
      ContinuousOn (fun p : I × ℝ => h (μ p.1 p.2) (γ p.2)) (univ ×ˢ Icc 0 1) ∧
      ∀ t, MapsTo (fun u => h (μ t u) (γ u)) (Ioo 0 1) (S.marked : Set S.carrier)ᶜ := by
    refine fun γ hγ hm => ⟨hh.comp_continuousOn (hμ.continuousOn.prodMk
      (hγ.comp continuousOn_snd fun p hp => hp.2)), fun t u hu hmk => ?_⟩
    by_cases e : μ t u = 0
    · simp only [e, h0] at hmk
      exact hm u hu hmk
    · exact hA _ e _ (hV hmk)
  have hμ0 : ∀ t, μ t 0 = 0 ∧ μ t 1 = 0 := fun t => by simp [μ, hτ0.1, hτ0.2]
  rintro z ⟨G, c, c', hj, rfl⟩
  obtain ⟨hac, ham⟩ := push a a.continuousOn a.notMem_marked
  obtain ⟨G₁, hj₁⟩ := exists_liftJoins_of_family hac a.zero_mem a.one_mem
    (fun t => by simp [(hμ0 t).1, h0]) (fun t => by simp [(hμ0 t).2, h0]) ham
    (fun u hu => by simp [μ, h0]) hj
  obtain ⟨G₂, hj₂⟩ := exists_liftJoins_of_family (H := fun p => h (τ p.2) (H p))
    (hh.comp_continuousOn
      (((continuous_projIcc (h := zero_le_one' ℝ)).comp (by fun_prop)).continuousOn.prodMk hH))
    a.zero_mem a.one_mem (fun t => by simp [hτ0.1, h0, he₀]) (fun t => by simp [hτ0.2, h0, he₁])
    hmarked (fun u hu => by simp [μ, hHa u (Ioo_subset_Icc_self hu)]) hj₁
  obtain ⟨hbc, hbm⟩ := push b b.continuousOn b.notMem_marked
  have hb0 : b 0 = a 0 := (hHb 0 (left_mem_Icc.2 zero_le_one)).symm.trans (he₀ 1)
  have hb1 : b 1 = a 1 := (hHb 1 (right_mem_Icc.2 zero_le_one)).symm.trans (he₁ 1)
  obtain ⟨G₃, hj₃⟩ := exists_liftJoins_of_family (H := fun p => h (μ (σ p.1) p.2) (b p.2))
    (hbc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun p hp => ⟨trivial, hp.2⟩)
    a.zero_mem a.one_mem (fun t => by simp [(hμ0 _).1, h0, hb0])
    (fun t => by simp [(hμ0 _).2, h0, hb1]) (fun t => hbm (σ t))
    (fun u hu => by simp [μ, hHb u (Ioo_subset_Icc_self hu)]) hj₂
  exact ⟨G₃, c, c', hj₃.congr fun u hu => by simp [μ, h0], rfl⟩

/-- A boundary edge exists on a surface with boundary. -/
private lemma exists_isBoundary_edge (T : IdealTriangulation S) {x : S.carrier}
    (hx : x ∈ S.boundary) : ∃ i, (T.edge i).IsBoundary :=
  (T.exists_mem_image_isBoundary hx).imp fun _ h => h.1

end IdealTriangulation

namespace MarkedSurface

/-- **Bordered surfaces**: a homeomorphism of a connected surface with boundary that fixes the
boundary and the classes of the paths between boundary points is isotopic to the identity relative
to the boundary. -/
theorem isIsotopicToIdRel_of_fixesPathClasses (P : MarkedSurface) [ConnectedSpace P.carrier]
    (hb : P.boundary.Nonempty) {f : P.carrier ≃ₜ P.carrier}
    (hf : FixesPathClasses P.boundary (f : C(P.carrier, P.carrier))) :
    IsIsotopicToIdRel P.boundary f := by
  have := P.secondCountableTopology_carrier
  have hM : IsTopologicalManifoldWithBoundary 2 P.carrier :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hbd : manifoldBoundary 2 P.carrier = P.boundary := manifoldBoundary_eq_boundary
  have hA : IsClosed P.boundary := hbd ▸ isClosed_manifoldBoundary
  obtain ⟨c, hc, hc0, hcA⟩ := hM.exists_boundaryCollar
  revert c
  rw [hbd]
  intro c hc hc0 hcA
  obtain ⟨φ, hφ, U, hU, hAU, hfU⟩ :=
    exists_isIsotopicToIdRel_eqOn_nhds hA hc hc0 fun x hx => hf.apply_eq hx
  obtain ⟨ψ, e, hψ, ho, he⟩ := P.exists_diffeomorph_rel hb hU hAU (f := φ.trans f) hfU
  have hg : FixesPathClasses P.boundary ((ψ.trans (φ.trans f)) : C(P.carrier, P.carrier)) :=
    FixesPathClasses.trans_isIsotopicToIdRel hψ (FixesPathClasses.trans_isIsotopicToIdRel hφ hf)
  suffices key : IsIsotopicToIdRel P.boundary (ψ.trans (φ.trans f)) by
    have h := hφ.symm.trans (hψ.symm.trans key)
    rwa [show φ.symm.trans (ψ.symm.trans (ψ.trans (φ.trans f))) = f from
      Homeomorph.ext fun x => by simp] at h
  have hge : ψ.trans (φ.trans f) = e.toHomeomorph := Homeomorph.ext fun x => (he x).symm
  rw [hge] at hg ⊢
  have hfix : ∀ x ∈ P.boundary, e x = x := fun x hx => hg.apply_eq hx
  obtain ⟨V, hV, -, h3, ⟨T⟩⟩ := P.exists_boundaryMarks (fun x => ⟨hb.some,
    (PreconnectedSpace.connectedComponent_eq_univ x).symm ▸ mem_univ _, hb.some_mem⟩) finite_empty
  have : ConnectedSpace (P.withMarked V).carrier := ‹ConnectedSpace P.carrier›
  let E : (P.withMarked V).Iso (P.withMarked V) :=
    { toDiffeomorph := e
      isOrientationPreserving := ho
      image_marked := (image_congr fun x hx => hfix x (hV hx)).trans (image_id _) }
  obtain ⟨h, hh, -, h0, hpush⟩ := exists_pushOff_collar hA hc hc0 hcA
  let : TopologicalSpace ModularWord := ⊥
  have : DiscreteTopology ModularWord := ⟨rfl⟩
  have hcusp : ∀ i, T.cuspPairs T.fareyCocycle ((T.map E).edge i) =
      T.cuspPairs T.fareyCocycle (T.edge i) := by
    intro i
    rcases (T.edge i).isInterior_or_isBoundary with hi | hi
    · let a := T.edge i
      let p : Path (a 0) (a 1) :=
        { toFun := fun u => a u
          continuous_toFun := a.continuousOn.comp_continuous continuous_subtype_val fun u => u.2
          source' := rfl
          target' := rfl }
      obtain ⟨hp0, hp1, ⟨F⟩⟩ := hg _ (hV a.zero_mem) _ (hV a.one_mem) p
      let H : I × ℝ → P.carrier := fun q => F (q.1, projIcc 0 1 zero_le_one q.2)
      have hH : Continuous H :=
        F.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
      have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, H (0, u) = e (a u) := fun u hu => by
        show F (0, projIcc 0 1 zero_le_one u) = _
        rw [F.apply_zero, projIcc_of_mem _ hu]
        rfl
      have hH1 : ∀ u ∈ Icc (0 : ℝ) 1, H (1, u) = a u := fun u hu => by
        show F (1, projIcc 0 1 zero_le_one u) = _
        rw [F.apply_one, projIcc_of_mem _ hu]
        rfl
      have hs : ∀ t, H (t, 0) = a 0 ∧ H (t, 1) = a 1 := fun t => by
        constructor
        · show F (t, projIcc 0 1 zero_le_one 0) = _
          rw [projIcc_left]
          exact Path.Homotopy.source F t
        · show F (t, projIcc 0 1 zero_le_one 1) = _
          rw [projIcc_right]
          exact Path.Homotopy.target F t
      refine Subset.antisymm ?_ ?_
      · refine IdealTriangulation.cuspPairs_subset_of_homotopy hV hh h0 hpush hH.continuousOn
          (a := a.map E) hH0 hH1 (fun t => ?_) fun t => ?_
        · exact (hs t).1.trans hp0.symm
        · exact (hs t).2.trans hp1.symm
      · exact IdealTriangulation.cuspPairs_subset_of_homotopy hV hh h0 hpush
          (H := fun q => H (σ q.1, q.2)) (b := a.map E) (hH.comp (by fun_prop)).continuousOn
          (fun u hu => by simpa using hH1 u hu) (fun u hu => by simp [hH0 u hu]; rfl)
          (fun t => (hs _).1) fun t => (hs _).2
    · refine IdealTriangulation.cuspPairs_eq_of_isotopicToId .refl ?_
      show _ '' ((T.edge i).map E).inner = _
      rw [IdealArc.inner_map]
      exact ((image_id _).trans ((image_congr fun x hx => hfix x (hi hx)).trans (image_id _)))
  have hre : IdealTriangulation.IsReindexing T (T.map E) (Equiv.refl (Fin T.numEdges)) :=
    IdealTriangulation.isReindexing_of_cuspPairs_eq hcusp
  obtain ⟨χ, hχ, hχe⟩ := hre
  have hiso : MarkedSurface.IsIsotopicToId (S := P.withMarked V) e.toHomeomorph :=
    T.isIsotopicToId_of_image_edge E (T.exists_isBoundary_edge hb.some_mem) hχ fun i =>
      (congrArg (χ '' ·) (IdealArc.inner_map E (T.edge i)).symm).trans (hχe i)
  exact T.isIsotopicToIdRel_boundary (fun x hx => le_trans (by norm_num) (h3 x hx)) hiso hfix

end MarkedSurface

end Canon

end
