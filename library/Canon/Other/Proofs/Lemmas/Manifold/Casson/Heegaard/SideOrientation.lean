import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistWords.Marking
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart

/-!
# The orientation of a splitting surface as the boundary of the first handlebody

The planes of positive charts that keep the sides form an oriented atlas of the surface of a
Heegaard splitting: a change of such charts keeps the two half spaces, so it has on the plane the
sense that it has in space. Conversely a positive plane in the surface extends to such a chart.

## Main definitions

* `Canon.CassonHeegaard.sideOrientation`

## Main results

* `Canon.CassonHeegaard.IsSideChart.isPositiveAt_plane`
* `Canon.CassonHeegaard.exists_isSideChart_of_isPositiveAt`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon

/-- Space as the plane times the line. -/
def planeLineHomeomorph : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q.1 0, q.1 1, q.2]
  invFun w := (!₂[w 0, w 1], w 2)
  left_inv q := Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) (by simp)
  right_inv w := by ext i; fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)).prodMk (by fun_prop)

/-- A local homeomorphism of the plane times the identity of the line. -/
def prodLine (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  (planeLineHomeomorph.symm.toOpenPartialHomeomorph.trans
    (g.prod (OpenPartialHomeomorph.refl ℝ))).trans planeLineHomeomorph.toOpenPartialHomeomorph

theorem mem_prodLine_source
    {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ (prodLine g).source ↔ !₂[v 0, v 1] ∈ g.source := by
  simp [prodLine, planeLineHomeomorph]

theorem prodLine_apply
    (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 3)) :
    prodLine g v = !₂[g !₂[v 0, v 1] 0, g !₂[v 0, v 1] 1, v 2] := rfl

theorem isOrientationPreservingAt_prodLine_iff
    {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ g.source) :
    IsOrientationPreservingAt (prodLine g) !₂[p 0, p 1, 0] ↔ IsOrientationPreservingAt g p :=
  isOrientationPreservingAt_prod_height_iff hp

/-- A local homeomorphism of space that keeps the two half spaces has at a point of the plane
between them the sense of its restriction to the plane. -/
theorem isOrientationPreservingAt_iff_of_plane
    {T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ g.source) (hpT : !₂[p 0, p 1, 0] ∈ T.source)
    (hplane : ∀ v ∈ T.source, !₂[v 0, v 1] ∈ g.source → v 2 = 0 →
      T v = !₂[g !₂[v 0, v 1] 0, g !₂[v 0, v 1] 1, 0])
    (hsides : ∀ v ∈ T.source, (T v 2 ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ T v 2 ↔ 0 ≤ v 2)) :
    IsOrientationPreservingAt T !₂[p 0, p 1, 0] ↔ IsOrientationPreservingAt g p := by
  set q : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, 0] with hq
  set T₀ := prodLine g
  have hq₀ : q ∈ T₀.source := by
    rw [mem_prodLine_source, show (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) = p by
      ext i; fin_cases i <;> simp [q]]
    exact hp
  have hTq : T q = T₀ q := by
    rw [hplane q hpT (mem_prodLine_source.1 hq₀) (by simp [q]), prodLine_apply]
    simp [q]
  have hinv : ∀ w ∈ T₀.target, T₀.symm w 2 = w 2 := fun w hw => by
    conv_rhs => rw [← T₀.right_inv hw]
    rw [prodLine_apply]
    simp
  set O : Set (EuclideanSpace ℝ (Fin 3)) := T.source ∩ T₀.source ∩ T ⁻¹' T₀.target
  have hO : IsOpen O :=
    (T.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (T.open_source.inter T₀.open_source) T₀.open_target
  have hqO : q ∈ O := ⟨⟨hpT, hq₀⟩, by
    show T q ∈ T₀.target
    rw [hTq]
    exact T₀.map_source hq₀⟩
  set k := fun v => T₀.symm (T v)
  have hkc : ContinuousOn k O :=
    T₀.continuousOn_symm.comp (T.continuousOn.mono fun v hv => hv.1.1) fun v hv => hv.2
  have hki : InjOn k O := fun v hv w hw e =>
    T.injOn hv.1.1 hw.1.1 (T₀.symm.injOn hv.2 hw.2 e)
  have hkq : k q = q := by simp only [k, hTq, T₀.left_inv hq₀]
  have hk : IsOrientationPreservingAt k q := by
    have h := isOrientationPreservingAt_of_sameSides (i := 2)
      (f := fun v => k (q + v) - q) (W := (fun v => q + v) ⁻¹' O)
      ((hO.preimage (by fun_prop)).mem_nhds (by simpa using hqO))
      ((hkc.comp (f := fun v => q + v) (by fun_prop) fun v hv => hv).sub continuousOn_const)
      (fun v hv w hw e => add_left_cancel (hki hv hw (sub_left_injective e)))
      (fun v hv hv0 => ?_) (fun v hv hv0 => ?_) (fun v hv hv0 => ?_)
    · filter_upwards [h] with r ⟨F, hF, hF'⟩
      exact ⟨F, fun u => (hF u).trans (by simp [hkq]), hF'⟩
    · have hw : (q + v) 2 = 0 := by simp [q, hv0]
      have hm := mem_prodLine_source.1 hv.1.2
      rw [sub_eq_iff_eq_add', show k (q + v) = T₀.symm (T (q + v)) from rfl,
        hplane _ hv.1.1 hm hw, show (!₂[g !₂[(q + v) 0, (q + v) 1] 0, g !₂[(q + v) 0, (q + v) 1] 1,
          (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) = T₀ (q + v) by rw [prodLine_apply, hw]]
      exact T₀.left_inv hv.1.2
    · have h2 : (q + v) 2 = v 2 := by simp [q]
      simp only [PiLp.sub_apply, k, hinv _ hv.2, show q 2 = 0 by simp [q], sub_zero]
      exact lt_of_not_ge fun hge => hv0.not_ge (h2 ▸ (hsides _ hv.1.1).2.1 hge)
    · have h2 : (q + v) 2 = v 2 := by simp [q]
      simp only [PiLp.sub_apply, k, hinv _ hv.2, show q 2 = 0 by simp [q], sub_zero]
      exact lt_of_not_ge fun hge => hv0.not_ge (h2 ▸ (hsides _ hv.1.1).1.1 hge)
  obtain ⟨F, hF⟩ := exists_hasLocalClass T₀.continuousOn T₀.injOn (T₀.open_source.mem_nhds hq₀)
  have hT : HasLocalClass T q F := by
    have h := HasLocalClass.comp (g := T₀) (f := k) (hkq.symm ▸ hF) hk
      (hkc.continuousAt (hO.mem_nhds hqO))
      (hkq.symm ▸ OpenPartialHomeomorph.eventually_continuousAt T₀ hq₀) ?_
    · rw [sphereClassComp_sphereToPunctured] at h
      exact h.congr (eventuallyEq_of_mem (hO.mem_nhds hqO) fun v hv => T₀.right_inv hv.2)
    · rw [hkq]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (T₀.open_source.mem_nhds hq₀),
        self_mem_nhdsWithin] with y hy hne h using hne (T₀.injOn hy hq₀ h)
  rw [← isOrientationPreservingAt_prodLine_iff hp]
  exact ⟨fun h => hF.of_homotopic (hT.homotopic h), fun h => hT.of_homotopic (hF.homotopic h)⟩

namespace CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}
  {φ ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The plane between the half spaces of a side chart, as a map into the surface. -/
def IsSideChart.plane (h : IsSideChart o U V φ) (z : ℂ) : ↥(U ∩ V) :=
  ⟨φ !₂[z.re, z.im, 0], h.preimage_left.ge (show (!₂[z.re, z.im, (0 : ℝ)] :
    EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 by simp), h.preimage_right.ge (show 0 ≤ (!₂[z.re, z.im,
    (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 2 by simp)⟩

theorem IsSideChart.isOpenEmbedding_plane (h : IsSideChart o U V φ) :
    IsOpenEmbedding h.plane := by
  have hin : Continuous fun z : ℂ => (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  refine .of_continuous_injective_isOpenMap
    ((h.isOpenEmbedding.continuous.comp hin).subtype_mk _) (fun z w e => ?_) fun W hW => ?_
  · have := h.isOpenEmbedding.injective (congrArg Subtype.val e)
    exact Complex.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) this)
      (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) this)
  set π : EuclideanSpace ℝ (Fin 3) → ℂ := fun v => ⟨v 0, v 1⟩
  have hπ : Continuous π := by
    have : π = fun v : EuclideanSpace ℝ (Fin 3) => ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) :=
      funext fun v => Complex.ext (by simp [π]) (by simp [π])
    rw [this]; fun_prop
  refine ⟨φ '' (π ⁻¹' W), h.isOpenEmbedding.isOpenMap _ (hW.preimage hπ), ?_⟩
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, hvx⟩
    have h2 : v 2 = 0 := le_antisymm (h.preimage_left.le (show φ v ∈ U from hvx ▸ x.2.1))
      (h.preimage_right.le (show φ v ∈ V from hvx ▸ x.2.2))
    refine ⟨π v, hv, Subtype.ext ((congrArg φ ?_).trans hvx)⟩
    ext i; fin_cases i <;> simp [π, h2]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, by simpa [π] using hz, rfl⟩

/-- The planes of two side charts change into each other with positive sense. -/
theorem IsSideChart.isPlaneOrientationPreservingAt_change (h : IsSideChart o U V φ)
    (h' : IsSideChart o U V ψ) {z : ℂ} (hz : h.plane z ∈ range h'.plane) :
    IsPlaneOrientationPreservingAt
      ((h'.isOpenEmbedding_plane.toOpenPartialHomeomorph h'.plane).symm ∘ h.plane) z := by
  set Φ := h.isOpenEmbedding.toOpenPartialHomeomorph φ
  set Ψ := h'.isOpenEmbedding.toOpenPartialHomeomorph ψ
  set T := Φ.trans Ψ.symm
  set c := Complex.orthonormalBasisOneI.repr.toHomeomorph
  set e := (h.isOpenEmbedding_plane.toOpenPartialHomeomorph h.plane).trans
    (h'.isOpenEmbedding_plane.toOpenPartialHomeomorph h'.plane).symm
  set g := (c.symm.toOpenPartialHomeomorph.trans e).trans c.toOpenPartialHomeomorph
  have hc : ∀ w, c w 0 = w.re ∧ c w 1 = w.im := fun w => by
    simp [c, Complex.orthonormalBasisOneI_repr_apply]
  have hcs : ∀ a b : ℝ, c.symm !₂[a, b] = ⟨a, b⟩ := fun a b => by
    rw [Homeomorph.symm_apply_eq]
    ext i; fin_cases i <;> simp [hc]
  have hg : c z ∈ g.source := by simpa [g, e] using hz
  have hT : ∀ {v}, v ∈ T.source → ψ (T v) = φ v := fun {v} hv => Ψ.right_inv hv.2
  have hsides : ∀ v ∈ T.source, (T v 2 ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ T v 2 ↔ 0 ≤ v 2) := fun v hv =>
    ⟨(Set.ext_iff.1 h'.preimage_left (T v)).symm.trans
      ((iff_of_eq (congrArg (· ∈ U) (hT hv))).trans (Set.ext_iff.1 h.preimage_left v)),
    (Set.ext_iff.1 h'.preimage_right (T v)).symm.trans
      ((iff_of_eq (congrArg (· ∈ V) (hT hv))).trans (Set.ext_iff.1 h.preimage_right v))⟩
  have hplane : ∀ v ∈ T.source, !₂[v 0, v 1] ∈ g.source → v 2 = 0 →
      T v = !₂[g !₂[v 0, v 1] 0, g !₂[v 0, v 1] 1, 0] := fun v hv hvg hv2 => by
    have hr : h.plane ⟨v 0, v 1⟩ ∈ range h'.plane := by simpa [g, e, hcs] using hvg
    refine h'.isOpenEmbedding.injective ((hT hv).trans ?_)
    have he : g !₂[v 0, v 1] = c ((h'.isOpenEmbedding_plane.toOpenPartialHomeomorph h'.plane).symm
        (h.plane ⟨v 0, v 1⟩)) := by simp [g, e, hcs]
    rw [he, (hc _).1, (hc _).2]
    refine Eq.trans ?_ (congrArg Subtype.val
      ((h'.isOpenEmbedding_plane.toOpenPartialHomeomorph h'.plane).right_inv
        (by simpa using hr))).symm
    show φ v = φ _
    congr 1
    ext i; fin_cases i <;> simp [hv2]
  have hzT : !₂[(c z) 0, (c z) 1, 0] ∈ T.source := by
    obtain ⟨w, hw⟩ := hz
    refine ⟨by simp [Φ], ?_⟩
    show φ _ ∈ Ψ.target
    rw [(hc z).1, (hc z).2, show φ !₂[z.re, z.im, 0] = ψ !₂[w.re, w.im, 0] from
      (congrArg Subtype.val hw).symm]
    exact Ψ.map_source (by simp [Ψ])
  set q : EuclideanSpace ℝ (Fin 3) := !₂[(c z) 0, (c z) 1, 0]
  have hTtop : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (standardOrientation 3) T q := by
    have hid : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
        (standardOrientation 3) id (T q) :=
      ⟨ContinuousLinearEquiv.refl ℝ _, preservesOrientation_id _, by
        simpa [chartAt_self_eq, Function.id_def] using isOrientationPreservingAt_id (T q)⟩
    have hΨ : IsTopologicallyOrientationPreservingAt o (standardOrientation 3) Ψ.symm (φ q) := by
      rw [← hT hzT]
      exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
        h'.isOpenEmbedding.continuous.continuousOn h'.isOpenEmbedding.injective.injOn
        Ψ.open_target (Ψ.map_source (by simp [Ψ])) Ψ.continuousOn_symm Ψ.symm.injOn
        (h'.orientation.at _)).1 (hid.congr (Eventually.of_forall fun v =>
          (Ψ.left_inv (by simp [Ψ])).symm))
    exact ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
      h.isOpenEmbedding.continuous.continuousOn h.isOpenEmbedding.injective.injOn
      Ψ.open_target hzT.2 Ψ.continuousOn_symm Ψ.symm.injOn (h.orientation.at q)).2 hΨ)
  obtain ⟨L, hL, hd⟩ := hTtop
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, chartAt_self_eq] at hd
  have h3 : IsOrientationPreservingAt T q := by
    have hdet := (preservesOrientation_self_iff_det_pos _ _).1 hL
    refine HasLocalClass.congr (((isOrientationPreservingAt_linear_iff L _).2 hdet).comp hd
      (L.symm.continuous.continuousAt.comp (T.continuousAt hzT))
      (Eventually.of_forall fun v => L.continuous.continuousAt)
      (eventually_mem_nhdsWithin.mono fun v hv e => hv (L.injective e)))
      (Eventually.of_forall fun v => L.apply_symm_apply (T v))
  have h2 := (isOrientationPreservingAt_iff_of_plane hg hzT hplane hsides).1 h3
  exact HasLocalClass.congr h2 (Eventually.of_forall fun v => rfl)

variable [T2Space M] [ConnectedSpace M]

/-- The surface of a splitting oriented as the boundary of the first handlebody, outward normal
first: its charts are the planes of the side charts. -/
def sideOrientation (o : ManifoldOrientation (𝓡 3) M) (h : IsHeegaardSplitting g U V) :
    SurfaceOrientation ↥(U ∩ V) where
  charts := {e | ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (hφ : IsSideChart o U V φ),
    e = (hφ.isOpenEmbedding_plane.toOpenPartialHomeomorph hφ.plane).symm}
  exists_chart x _ := by
    obtain ⟨φ, hφ, h0⟩ := exists_isSideChart o h x.2
    refine ⟨_, ⟨φ, hφ, rfl⟩, ?_⟩
    simp only [OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨0, Subtype.ext ((congrArg φ ?_).trans h0)⟩
    ext i; fin_cases i <;> simp
  compatible := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x ⟨⟨z, -, rfl⟩, hx⟩
    simp only [OpenPartialHomeomorph.symm_symm]
    convert hφ.isPlaneOrientationPreservingAt_change hψ (by simpa using hx) using 1
    all_goals first
      | rfl
      | exact IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ hφ.isOpenEmbedding_plane

variable {h : IsHeegaardSplitting g U V}

/-- The plane of a side chart is positive. -/
theorem IsSideChart.isPositiveAt_plane (hφ : IsSideChart o U V φ) (h : IsHeegaardSplitting g U V)
    (z : ℂ) : (sideOrientation o h).IsPositiveAt hφ.plane z := by
  refine ⟨⟨(hφ.isOpenEmbedding_plane.toOpenPartialHomeomorph hφ.plane).symm.trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp, trivial⟩,
    hφ.isOpenEmbedding_plane.continuous.continuousAt, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩ hz
  exact hφ.isPlaneOrientationPreservingAt_change hψ (by simpa using hz)

/-- A positive plane in the surface extends to a side chart inside a given open set, with the
axes reparametrised keeping their directions. -/
theorem exists_isSideChart_of_isPositiveAt {f : ℂ → ↥(U ∩ V)} (hf : IsOpenEmbedding f)
    (hpos : (sideOrientation o h).IsPositiveAt f 0) {N : Set M} (hN : IsOpen N)
    (h0 : (f 0 : M) ∈ N) :
    ∃ φ, IsSideChart o U V φ ∧ range φ ⊆ N ∧ φ 0 = f 0 ∧ ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ →
      (∃ r : ℝ, (0 < s → 0 < r) ∧ (s < 0 → r < 0) ∧
        φ (EuclideanSpace.single 0 r) = f s) ∧
      ∃ r : ℝ, (0 < s → 0 < r) ∧ (s < 0 → r < 0) ∧
        φ (EuclideanSpace.single 1 r) = f (s * Complex.I) := by
  obtain ⟨φ₀, hφ₀, hφ₀0⟩ := exists_isSideChart o h (f 0).2
  have hz0 : (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i; fin_cases i <;> simp
  have hP0 : hφ₀.plane 0 = f 0 := Subtype.ext (by
    show φ₀ !₂[(0 : ℂ).re, (0 : ℂ).im, 0] = _
    rw [Complex.zero_re, Complex.zero_im, hz0, hφ₀0])
  set P := hφ₀.isOpenEmbedding_plane.toOpenPartialHomeomorph hφ₀.plane
  set e := (hf.toOpenPartialHomeomorph f).trans P.symm
  have he0 : (0 : ℂ) ∈ e.source := ⟨mem_univ _, ⟨0, mem_univ _, hP0⟩⟩
  have hee : e 0 = 0 := by
    show P.symm (f 0) = 0
    rw [← hP0]
    exact P.left_inv (mem_univ _)
  have hmem : f 0 ∈ P.symm.source := ⟨0, mem_univ _, hP0⟩
  have hepos : IsPlaneOrientationPreservingAt (P.symm ∘ f) 0 :=
    hpos.2.2 P.symm ⟨φ₀, hφ₀, rfl⟩ hmem
  set c := Complex.orthonormalBasisOneI.repr.toHomeomorph
  set g := (c.symm.toOpenPartialHomeomorph.trans e).trans c.toOpenPartialHomeomorph
  have hc : ∀ w, c w 0 = w.re ∧ c w 1 = w.im := fun w => by
    simp [c, Complex.orthonormalBasisOneI_repr_apply]
  have hcs : ∀ a b : ℝ, c.symm !₂[a, b] = ⟨a, b⟩ := fun a b => by
    rw [Homeomorph.symm_apply_eq]
    ext i; fin_cases i <;> simp [hc]
  have hg0 : c 0 ∈ g.source := by simpa [g] using he0
  have hc0 : (!₂[c 0 0, c 0 1, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp only [(hc 0).1, (hc 0).2, Complex.zero_re, Complex.zero_im, hz0]
  have hg : IsOrientationPreservingAt g (c 0) :=
    HasLocalClass.congr hepos (Eventually.of_forall fun v => rfl)
  have hT₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (prodLine g).source := by
    rw [mem_prodLine_source]
    simpa [g, hcs] using (show (⟨0, 0⟩ : ℂ) ∈ e.source from he0)
  have hT₀pos : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (standardOrientation 3) (prodLine g) 0 :=
    ⟨ContinuousLinearEquiv.refl ℝ _, preservesOrientation_id _, by
      simpa [chartAt_self_eq, hc0] using (isOrientationPreservingAt_prodLine_iff hg0).2 hg⟩
  have hline : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → v ∈ (prodLine g).source →
      φ₀ (prodLine g v) = f ⟨v 0, v 1⟩ := fun v hv hvs => by
    have hvs' : (⟨v 0, v 1⟩ : ℂ) ∈ e.source := by
      simpa [g, hcs] using mem_prodLine_source.1 hvs
    refine Eq.trans ?_ (congrArg Subtype.val (P.right_inv (x := f ⟨v 0, v 1⟩) hvs'.2))
    show φ₀ _ = φ₀ _
    congr 1
    rw [prodLine_apply, hv, show g !₂[v 0, v 1] = c (e ⟨v 0, v 1⟩) by simp [g, hcs],
      (hc _).1, (hc _).2]
    rfl
  set Φ₀ := hφ₀.isOpenEmbedding.toOpenPartialHomeomorph φ₀
  set j := ((prodLine g).trans Φ₀).trans (OpenPartialHomeomorph.ofSet N hN)
  have hj0 : φ₀ (prodLine g 0) = f 0 := (hline 0 (by simp) hT₀).trans (congrArg _ (congrArg f
    (Complex.ext (by simp) (by simp))))
  have hj : (0 : EuclideanSpace ℝ (Fin 3)) ∈ j.source :=
    ⟨⟨hT₀, mem_univ _⟩, show φ₀ (prodLine g 0) ∈ N from hj0 ▸ h0⟩
  have hjo : IsTopologicallyOrientationPreservingAt (standardOrientation 3) o j 0 :=
    (isTopologicallyOrientationPreservingAt_comp_iff (prodLine g).open_source hT₀
      (prodLine g).continuousOn (prodLine g).injOn isOpen_univ (mem_univ _)
      hφ₀.isOpenEmbedding.continuous.continuousOn hφ₀.isOpenEmbedding.injective.injOn hT₀pos).2
      (hφ₀.orientation.at _)
  obtain ⟨ψ, k, δ, hψ, hψo, hδ, hk, hax⟩ := exists_chart_push (φ := id) IsOpenEmbedding.id
    (isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨continuous_id, fun x =>
      ⟨ContinuousLinearEquiv.refl ℝ _, preservesOrientation_id _, by
        simpa [chartAt_self_eq, Function.id_def] using isOrientationPreservingAt_id x⟩⟩) j hj hjo
  have hψv : ∀ v, ψ v = φ₀ (prodLine g (k v • v)) := fun v => (hk v).2.2
  have hψ2 : ∀ v, (prodLine g (k v • v)) 2 = k v * v 2 := fun v => by
    rw [prodLine_apply]; simp
  refine ⟨ψ, ⟨hψ, hψo, ?_, ?_⟩, ?_, ?_, δ, hδ, fun s hs => ?_⟩
  · ext v
    rw [mem_preimage, hψv, ← mem_preimage, hφ₀.preimage_left, mem_ofPred_eq, hψ2,
      mul_nonpos_iff_pos_imp_nonpos, mem_ofPred_eq]
    exact ⟨fun hv => hv.1 (hk v).1, fun hv => ⟨fun _ => hv, fun _ => (hk v).1.le⟩⟩
  · ext v
    rw [mem_preimage, hψv, ← mem_preimage, hφ₀.preimage_right, mem_ofPred_eq, hψ2,
      mul_nonneg_iff_of_pos_left (hk v).1, mem_ofPred_eq]
  · rintro _ ⟨v, rfl⟩
    rw [hψv]
    exact (hk v).2.1.2
  · rw [hψv, smul_zero, hj0]
  · refine ⟨?_, ?_⟩
    · obtain ⟨hsrc, r, hr1, hr2, hr⟩ := hax 0 s hs
      exact ⟨r, hr1, hr2, hr.trans ((hline _ (by simp) hsrc.1.1).trans (congrArg _ (congrArg f
        (Complex.ext (by simp) (by simp)))))⟩
    · obtain ⟨hsrc, r, hr1, hr2, hr⟩ := hax 1 s hs
      exact ⟨r, hr1, hr2, hr.trans ((hline _ (by simp) hsrc.1.1).trans (congrArg _ (congrArg f
        (Complex.ext (by simp) (by simp)))))⟩

end CassonHeegaard

end Canon
