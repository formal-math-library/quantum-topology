/-
Compact surfaces in the sphere whose loops do not wind are discs.
-/
import Canon.Lemmas.SkeinStructure.Guts.SphereCaps
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Compact surfaces in the sphere whose loops do not wind

Let `F` be a compact connected surface in the 2-sphere on which the loops wind round no point, so
that every map to the punctured plane has a logarithm.  Then `F` does not separate the sphere, so
one circle of its boundary bounds a cap that is all of `F`: the surface is a closed disc.

## Main results

* `SkeinStructure.Guts.exists_log_of_loops_null`: maps to the punctured plane with null loops have
  logarithms.
* `SkeinStructure.Guts.isPreconnected_compl_of_log`: Eilenberg's criterion on the sphere.
* `SkeinStructure.Guts.exists_disc_of_isPreconnected_compl`: the surface is a disc.
-/

open Set Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A map to the punctured plane under which every loop becomes null-homotopic has a
logarithm. -/
theorem exists_log_of_loops_null {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, {z : ℂ // z ≠ 0})) (a₀ : A)
    (h : ∀ γ : Path a₀ a₀, (γ.map f.continuous).Homotopic (Path.refl (f a₀))) :
    ∃ L : C(A, ℂ), ∀ a, Complex.exp (L a) = f a := by
  have he : (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (Complex.log (f a₀)) = f a₀ :=
    Subtype.ext (Complex.exp_log (f a₀).2)
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le he (by
      rintro g ⟨x, rfl⟩
      obtain ⟨γ, rfl⟩ := Quotient.exists_rep (FundamentalGroup.toPath x)
      exact ⟨1, by
        rw [map_one]
        exact (Quotient.sound (h γ)).symm⟩)
  exact ⟨L, fun a => congrArg Subtype.val (congrFun hL a)⟩

variable {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}

/-- The 2-sphere is connected. -/
theorem isConnected_sphere2 :
    IsConnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have h := isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
    (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
  exact @isConnected_univ _ _ (isConnected_iff_connectedSpace.1 h)

/-- **Eilenberg's criterion on the sphere.**  A compact proper subset on which all maps to the
punctured plane have logarithms does not separate the sphere. -/
theorem isPreconnected_compl_of_log (hF : IsCompact F)
    (h : ∀ f : C(F, {z : ℂ // z ≠ 0}), ∃ L : C(F, ℂ), ∀ a, Complex.exp (L a) = f a) :
    IsPreconnected Fᶜ := by
  classical
  rcases (Fᶜ).eq_empty_or_nonempty with h0 | ⟨o, ho⟩
  · rw [h0]; exact isPreconnected_empty
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_planeChart o
  have hsub : F ⊆ Φ.source := fun x hx => hΦ ▸ fun e => ho (by rwa [mem_singleton_iff.1 e] at hx)
  have hK : IsCompact (Φ '' F) := hF.image_of_continuousOn (Φ.continuousOn.mono hsub)
  have hmem : ∀ y : ℂ, Φ.symm y ∈ Φ.source := fun y => Φ.map_target (by simp [hΦt])
  have hcompl : IsPreconnected (Φ '' F)ᶜ := by
    refine Jordan.isPreconnected_compl_of_forall_hasLogOn hK fun f hf hf0 => ?_
    obtain ⟨L, hL⟩ := h ⟨fun x => ⟨f (Φ x), hf0 _ (mem_image_of_mem Φ x.2)⟩,
      Continuous.subtype_mk ((hf.comp (Φ.continuousOn.mono hsub) (mapsTo_image Φ F)).domRestrict) _⟩
    refine ⟨fun y => if hy : Φ.symm y ∈ F then L ⟨_, hy⟩ else 0, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hin : ∀ y : Φ '' F, Φ.symm y ∈ F := by
        rintro ⟨_, x, hx, rfl⟩
        simpa [Φ.left_inv (hsub hx)] using hx
      refine (L.continuous.comp ((Φ.continuousOn_symm.comp_continuous continuous_subtype_val
        fun y => by simp [hΦt]).subtype_mk hin)).congr fun y => ?_
      simp [hin y]
    · rintro _ ⟨x, hx, rfl⟩
      have := hL ⟨x, hx⟩
      simp only [Φ.left_inv (hsub hx), dif_pos hx]
      exact this.symm
  have himg : IsPreconnected (Φ.symm '' (Φ '' F)ᶜ) :=
    hcompl.image _ (Φ.continuousOn_symm.mono (by simp [hΦt]))
  have heq : Φ.symm '' (Φ '' F)ᶜ = Fᶜ \ {o} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun hx => hy ⟨_, hx, Φ.right_inv (by simp [hΦt])⟩, ?_⟩
      have := hmem y
      rwa [hΦ] at this
    · rintro ⟨hx, hxo⟩
      have hxs : x ∈ Φ.source := by rwa [hΦ]
      refine ⟨Φ x, ?_, Φ.left_inv hxs⟩
      rintro ⟨y, hy, hyx⟩
      exact hx (Φ.injOn (hsub hy) hxs hyx ▸ hy)
  rw [heq] at himg
  refine himg.subset_closure sdiff_subset fun x hx => ?_
  rcases eq_or_ne x o with rfl | hxo
  · have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      connectedSpace_iff_univ.2 isConnected_sphere2
    have hnt : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        ⟨hemispherePoint 1 (by norm_num) ⟨0, by simp⟩,
      hemispherePoint (-1) (by norm_num) ⟨0, by simp⟩, fun e => by
        have := congrArg (fun p : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => p.1 2) e
        simp [hemispherePoint] at this
        linarith⟩
    have hd : Dense ({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      dense_compl_singleton_iff_not_open.2 (not_isOpen_singleton x)
    rw [Set.sdiff_eq]
    exact hd.open_subset_closure_inter hF.isClosed.isOpen_compl hx
  · exact subset_closure ⟨hx, hxo⟩

/-- A point of a surface in the sphere off its boundary is an interior point. -/
theorem mem_nhds_of_notMem_boundary (hF : TopManifold.IsTopologicalManifold 2 F)
    {x : F} (hx : x ∉ TopManifold.boundary 2 F) : F ∈ 𝓝 (x : sphere (0 :
        EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨Ψ, hΨ⟩ := not_not.1 (mt (hF.mem_boundary_iff x).2 hx)
  obtain ⟨o, ho⟩ : ∃ o : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), o ≠ x := by
    have hne := isConnected_sphere2.nonempty
    by_cases h : (x : sphere (0 :
        EuclideanSpace ℝ (Fin 3)) 1) = hemispherePoint 1 (by norm_num) ⟨0, by simp⟩
    · exact ⟨hemispherePoint (-1) (by norm_num) ⟨0, by simp⟩, fun e => by
        have := congrArg (fun p : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => p.1 2) (e.trans h)
        simp [hemispherePoint] at this
        linarith⟩
    · exact ⟨_, Ne.symm h⟩
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_planeChart o
  have hxs : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ Φ.source := hΦ ▸ Ne.symm ho
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    Ψ.target ∩ Ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source)
  have hW : IsOpen W := Ψ.isOpen_inter_preimage_symm
    (Φ.open_source.preimage continuous_subtype_val)
  have hcont : ContinuousOn (fun u => Φ ((Ψ.symm u : F) :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) W :=
    Φ.continuousOn.comp (continuous_subtype_val.comp_continuousOn
      (Ψ.continuousOn_symm.mono inter_subset_left)) fun u hu => hu.2
  have hinj : InjOn (fun u => Φ (Ψ.symm u : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) W :=
      fun u hu v hv e =>
    Ψ.symm.injOn hu.1 hv.1 (Subtype.ext (Φ.injOn hu.2 hv.2 e))
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by simp [Complex.finrank_real_complex]) hW hcont hinj
  have hΦU : IsOpen (Φ.symm '' ((fun u => Φ (Ψ.symm u : (sphere (0 :
      EuclideanSpace ℝ (Fin 3)) 1))) '' W)) :=
    Φ.symm.isOpen_image_of_subset_source hopen (by simp [hΦt])
  refine mem_of_superset (hΦU.mem_nhds ⟨Φ x, ⟨Ψ x, ⟨Ψ.map_source hΨ, ?_⟩, ?_⟩, Φ.left_inv hxs⟩) ?_
  · simpa [Ψ.left_inv hΨ] using hxs
  · simp [Ψ.left_inv hΨ]
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [Φ.left_inv hu.2]
    exact Subtype.prop _

/-- A set open in a surface is not made of boundary points only. -/
theorem exists_notMem_boundary {n : ℕ} {M : Type*} [TopologicalSpace M] [NeZero n] {U : Set M}
    (hU : IsOpen U) (hne : U.Nonempty) : ¬ U ⊆ TopManifold.boundary n M := by
  obtain ⟨x, hx⟩ := hne
  intro hsub
  obtain ⟨Φ, hxΦ, h0⟩ := hsub hx
  let e : ℝ → EuclideanHalfSpace n := fun s =>
    ⟨(Φ x).1 + EuclideanSpace.single 0 (max s 0), by simp [h0]⟩
  have hec : Continuous e :=
    Continuous.subtype_mk (continuous_const.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
        ((continuous_single 0).comp (continuous_id.max (continuous_const (y := (0 : ℝ))))))) _
  have he0 : e 0 = Φ x := Subtype.ext (by simp [e])
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), e s ∈ Φ.target ∧ Φ.symm (e s) ∈ U := by
    refine (hec.tendsto 0).eventually (p := fun v => v ∈ Φ.target ∧ Φ.symm v ∈ U) ?_
    rw [he0]
    exact (Φ.open_target.eventually_mem (Φ.map_source hxΦ)).and
      ((Φ.continuousAt_symm (Φ.map_source hxΦ)).eventually
        (by rw [Φ.left_inv hxΦ]; exact hU.mem_nhds hx))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ht, hUmem⟩ := @hball (ε / 2) (by simp [abs_of_pos hε, hε])
  have := (TopManifold.mem_boundary_iff_of_mem_source Φ (Φ.map_target ht)).1 (hsub hUmem)
  rw [Φ.right_inv ht] at this
  simp [e, h0, max_eq_left (half_pos hε).le] at this
  linarith

/-- **A compact surface in the sphere that does not separate it is a disc**, the boundary of
the surface being the rim. -/
theorem exists_disc_of_isPreconnected_compl
    (hF : TopManifold.IsTopologicalManifold 2 F) (hcpt : IsCompact F) (hconn : IsConnected F)
    (hne : F ≠ univ) (hO : IsPreconnected Fᶜ) :
    ∃ e : closedBall (0 : ℂ) 1 →
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), IsEmbedding e ∧ range e = F ∧
      ∀ z (h : e z ∈ F), (⟨e z, h⟩ : F) ∈ TopManifold.boundary 2 F ↔ ‖(z : ℂ)‖ = 1 := by
  classical
  have : CompactSpace F := isCompact_iff_compactSpace.1 hcpt
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨o, ho⟩ := nonempty_compl.2 hne
  -- there is a boundary point
  obtain ⟨b, hb⟩ : (TopManifold.boundary 2 F).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hopen : IsOpen F := isOpen_iff_mem_nhds.2 fun x hx =>
      mem_nhds_of_notMem_boundary hF (x := ⟨x, hx⟩) (by simp [hemp])
    have hC : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        connectedSpace_iff_univ.2 isConnected_sphere2
    exact hne (IsClopen.eq_univ ⟨hcpt.isClosed, hopen⟩ hconn.nonempty)
  -- its circle
  let Y := TopManifold.boundary 2 F
  have hY : TopManifold.IsTopologicalManifold 1 Y := hF.isTopologicalManifold_boundary
  have := hY.secondCountableTopology
  have := hY.locallyPathConnectedSpace
  have hYc : IsClosed Y := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    obtain ⟨Ψ, hΨ⟩ := not_not.1 (mt (hF.mem_boundary_iff x).2 hx)
    exact mem_of_superset (Ψ.open_source.mem_nhds hΨ)
      fun y hy => TopManifold.notMem_boundary_of_mem_source Ψ hy
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  let K : Set Y := connectedComponent ⟨b, hb⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have harcs : ∀ x : K, ∃ g : ℝ → K, IsOpenEmbedding g ∧ x ∈ range g := by
    rintro ⟨x, hx⟩
    obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_boundary (n := 1) x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ψ.open_target _ (Ψ.map_source hΨ)
    let L : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
      ((EuclideanSpace.equiv (Fin 1) ℝ).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm.toHomeomorph
    let U := OpenPartialHomeomorph.univBall (Ψ x) ε
    let g : ℝ → Y := fun t => Ψ.symm (U (L t))
    have hUt : ∀ v, U v ∈ Ψ.target := fun v => hball (by
      rw [← OpenPartialHomeomorph.univBall_target (Ψ x) hε]
      exact U.map_source (by simp [U]))
    have hgc : Continuous g := Ψ.continuousOn_symm.comp_continuous
      ((OpenPartialHomeomorph.continuous_univBall _ _).comp L.continuous) fun t => hUt _
    have hgi : Function.Injective g := fun s t e =>
      L.injective (U.injOn (by simp [U]) (by simp [U]) (Ψ.symm.injOn (hUt _) (hUt _) e))
    have hgo : IsOpenMap g := fun S hS => by
      have h1 : IsOpen (U '' (L '' S)) :=
        U.isOpen_image_of_subset_source (L.isOpenMap S hS) (by simp [U])
      have h2 := Ψ.symm.isOpen_image_of_subset_source h1
        (by rintro _ ⟨v, -, rfl⟩; exact hUt v)
      rwa [image_image, image_image] at h2
    have hmem : ∀ t, g t ∈ K := by
      have hxg : x ∈ range g := ⟨L.symm 0, by simp [g, U, Ψ.left_inv hΨ]⟩
      intro t
      have hsub := (isPreconnected_range hgc).subset_connectedComponent hxg
      show g t ∈ connectedComponent _
      rw [connectedComponent_eq hx]
      exact hsub ⟨t, rfl⟩
    refine ⟨codRestrict g K hmem, ?_, ?_⟩
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hgc.codRestrict hmem)
        (hgi.codRestrict hmem) fun S hS => ?_
      have : codRestrict g K hmem '' S = Subtype.val ⁻¹' (g '' S) := by
        ext ⟨y, hy⟩
        simp [Subtype.ext_iff]
      rw [this]
      exact (hgo S hS).preimage continuous_subtype_val
    · exact ⟨L.symm 0, Subtype.ext (by simp [g, U, Ψ.left_inv hΨ])⟩
  obtain ⟨φ⟩ : Nonempty (K ≃ₜ Circle) := by
    rcases OpenArc.nonempty_homeomorph_real_or_circle harcs with ⟨⟨φ⟩⟩ | h
    · exact absurd φ.compactSpace (not_compactSpace_iff.2 inferInstance)
    · exact h
  let γ : Circle → (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun u => (((φ.symm u).1 : Y) : F)
  have hγc : Continuous γ := continuous_subtype_val.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp φ.symm.continuous))
  have hγi : Function.Injective γ := fun u v e =>
    φ.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext e)))
  have hγF : ∀ u, γ u ∈ F := fun u => ((φ.symm u).1 : Y).1.2
  have hγb : ∀ u, (⟨γ u, hγF u⟩ : F) ∈ TopManifold.boundary 2 F := fun u => (φ.symm u).1.2
  -- the cap
  obtain ⟨f, hfc, hfi, hfγ, hfC⟩ :=
    exists_cap hγc hγi (o := o) (fun ⟨u, hu⟩ => ho (hu ▸ hγF u))
  have hfF : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ F := fun z hz => by
    by_contra h
    exact hfC _ hO ho (disjoint_left.2 fun x hx ⟨u, hu⟩ => hx (hu ▸ hγF u)) z hz h
  let e : closedBall (0 : ℂ) 1 → (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun z => f z
  have hec : Continuous e := hfc.domRestrict
  have hei : Function.Injective e := fun z w h => Subtype.ext (hfi z.2 w.2 h)
  have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (⟨e z, hfF z z.2⟩ : F) ∈ TopManifold.boundary 2 F := fun z hz => by
    have he : e z = γ ⟨z, by simpa [Submonoid.unitSphere] using hz⟩ :=
      hfγ ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
    simp only [he]
    exact hγb _
  have hopen : IsOpen (f '' ball 0 1) := by
    obtain ⟨Φ, hΦ, hΦt⟩ := exists_planeChart o
    have hs : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ Φ.source := fun z hz => by
      rw [hΦ]
      exact fun e' => ho (by rw [← mem_singleton_iff.1 e']; exact hfF z hz)
    have h1 : IsOpen ((fun z => Φ (f z)) '' ball 0 1) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball
        ((Φ.continuousOn.comp hfc hs).mono ball_subset_closedBall)
        fun z hz w hw h => hfi (ball_subset_closedBall hz) (ball_subset_closedBall hw)
          (Φ.injOn (hs z (ball_subset_closedBall hz)) (hs w (ball_subset_closedBall hw)) h)
    have h2 := Φ.symm.isOpen_image_of_subset_source h1 (by simp [hΦt])
    rw [image_image] at h2
    convert h2 using 1
    exact image_congr fun z hz => (Φ.left_inv (hs z (ball_subset_closedBall hz))).symm
  have hint : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
      (⟨e z, hfF z z.2⟩ : F) ∉ TopManifold.boundary 2 F := fun z hz hb' => by
    let E : ball (0 : ℂ) 1 → F := fun w => ⟨f w, hfF w (ball_subset_closedBall w.2)⟩
    have hE : IsOpenEmbedding E := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((hfc.mono ball_subset_closedBall).domRestrict.subtype_mk _)
        (fun v w h => Subtype.ext (hfi (ball_subset_closedBall v.2) (ball_subset_closedBall w.2)
          (congrArg Subtype.val h))) fun S hS => ?_
      obtain ⟨Φ, hΦ, hΦt⟩ := exists_planeChart o
      have hs : ∀ w ∈ ball (0 : ℂ) 1, f w ∈ Φ.source := fun w hw => by
        rw [hΦ]
        exact fun e' => ho (by
          rw [← mem_singleton_iff.1 e']; exact hfF w (ball_subset_closedBall hw))
      obtain ⟨T, hT, rfl⟩ := hS
      have h1 : IsOpen ((fun w => Φ (f w)) '' (T ∩ ball 0 1)) :=
        Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hT.inter isOpen_ball)
          ((Φ.continuousOn.comp (hfc.mono ball_subset_closedBall) hs).mono inter_subset_right)
          fun v hv w hw h => hfi (ball_subset_closedBall hv.2) (ball_subset_closedBall hw.2)
            (Φ.injOn (hs v hv.2) (hs w hw.2) h)
      have h2 := Φ.symm.isOpen_image_of_subset_source h1 (by simp [hΦt])
      convert h2.preimage (continuous_subtype_val (p := fun x => x ∈ F)) using 1
      ext ⟨x, hx⟩
      simp only [mem_image, mem_preimage, E, Subtype.mk.injEq, exists_exists_and_eq_and]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, ⟨hw, w.2⟩, Φ.left_inv (hs w w.2)⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw.2⟩, hw.1, (Φ.left_inv (hs w hw.2)).symm⟩
    let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
    let χ := (hE.toOpenPartialHomeomorph E).symm.trans
      ((L.isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _)
    exact TopManifold.notMem_boundary_of_mem_source χ (x := ⟨e z, hfF z z.2⟩)
      ⟨⟨⟨z, mem_ball_zero_iff.2 hz⟩, trivial, rfl⟩, trivial⟩ hb'
  have hsurj : F ⊆ range e := by
    intro y hy
    by_contra hyr
    have hU : IsOpen (Subtype.val ⁻¹' (range e)ᶜ : Set F) :=
      (isCompact_range hec).isClosed.isOpen_compl.preimage continuous_subtype_val
    refine exists_notMem_boundary (n := 2) hU ⟨⟨y, hy⟩, hyr⟩ fun w hw => ?_
    by_contra hwb
    have hcpre := TopManifold.isPreconnected_compl_boundary hF
    obtain ⟨v, -, ⟨u, hu, huv⟩, hv⟩ := hcpre (Subtype.val ⁻¹' (f '' ball 0 1))
      (Subtype.val ⁻¹' (range e)ᶜ) (hopen.preimage continuous_subtype_val) hU
      (fun v hv => by
        by_cases hr : (v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∈ range e
        · obtain ⟨z, hz⟩ := hr
          rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h1 | h1
          · exact Or.inl ⟨z, mem_ball_zero_iff.2 h1, hz⟩
          · exact absurd (hrim z h1) (by simpa [hz] using hv)
        · exact Or.inr hr)
      ⟨⟨e ⟨0, by simp⟩, hfF 0 (by simp)⟩, hint _ (by simp), 0, by simp, rfl⟩ ⟨w, hwb, hw⟩
    exact hv ⟨⟨u, ball_subset_closedBall hu⟩, huv⟩
  have hcomp : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨e, (hec.isClosedEmbedding hei).isEmbedding,
    Subset.antisymm (range_subset_iff.2 fun z => hfF z z.2) hsurj, fun z h => ?_⟩
  refine ⟨fun hb' => ?_, fun h1 => hrim z h1⟩
  by_contra h1
  exact hint z (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) h1) hb'

end SkeinStructure.Guts

end
