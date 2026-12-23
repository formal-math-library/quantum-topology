/-
Orientation of maps over maps of the compactified plane.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.PlanarChartLocalSign
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarLocalDegree
import Canon.Lemmas.Topology.SphereFixInfty
import Canon.Lemmas.Topology.SphereMappingClass
import Canon.Manifold.Orientation.Sphere

/-!
# Isotopy and orientation on the sphere

A homeomorphism of the compactified plane is isotopic to the identity exactly when its local sign
at a finite point is positive.  Hence a homeomorphism of an oriented surface over it, for a map to
the sphere that is locally injective on a large enough set, preserves orientation exactly then.

## Main results

* `Homeomorph.isotopicB_refl_iff_isOrientationPreservingAt`: a homeomorphism of the sphere is
  isotopic to the identity exactly when it preserves orientation at one finite point.
* `Manifold.Orientation.homeomorphPreserves_iff_isotopicB_refl`: maps over maps of the sphere.
* `Surface.BirmanHilden.sphereOrientation_homeomorphPreserves_iff`: the case of the round
  sphere over the compactified plane.
-/

open OnePoint Set Filter Topology Module
open scoped Manifold unitInterval ComplexConjugate

noncomputable section

namespace Homeomorph

/-- Reading a point of the sphere in the plane is continuous away from `∞`. -/
theorem continuousAt_elim_zero {x : OnePoint ℂ} (hx : x ≠ ∞) :
    ContinuousAt (fun y : OnePoint ℂ => y.elim (0 : ℂ) id) x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

/-- A Möbius transformation preserves orientation at a finite point with finite image. -/
theorem IsMoebius.isOrientationPreservingAt {f : OnePoint ℂ ≃ₜ OnePoint ℂ} (hf : IsMoebius f)
    {z : ℂ} (hz : f z ≠ ∞) :
    IsOrientationPreservingAt (fun w : ℂ => (f w).elim 0 id) z := by
  obtain ⟨M, hM⟩ := hf
  have hd : M 1 0 * z + M 1 1 ≠ 0 := fun h => hz (by rw [hM, smul_some_eq_ite, if_pos h])
  have hev : ∀ᶠ w in 𝓝 z, M 1 0 * w + M 1 1 ≠ 0 :=
    (show Continuous fun w : ℂ => M 1 0 * w + M 1 1 by fun_prop).continuousAt.eventually_ne hd
  have heq : (fun w : ℂ => (M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1)) =ᶠ[𝓝 z]
      fun w : ℂ => (f w).elim 0 id := by
    filter_upwards [hev] with w hw
    rw [hM, smul_some_eq_ite, if_neg hw]
    rfl
  refine IsOrientationPreservingAt.congr ?_ heq
  have h1 : HasDerivAt (fun w : ℂ => M 0 0 * w + M 0 1) (M 0 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (M 0 0)).add_const (M 0 1)
  have h2 : HasDerivAt (fun w : ℂ => M 1 0 * w + M 1 1) (M 1 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (M 1 0)).add_const (M 1 1)
  refine Complex.isOrientationPreservingAt_of_hasDerivAt (h1.div h2 hd) (div_ne_zero ?_ (pow_ne_zero 2 hd))
    (hev.mono fun w hw => ContinuousAt.div (by fun_prop) (by fun_prop) hw)
  have h := M.det_ne_zero
  rw [Matrix.det_fin_two] at h
  convert h using 1
  ring

/-- A homeomorphism of the sphere that is isotopic to the identity preserves orientation at every
finite point with finite image. -/
theorem IsotopicB.isOrientationPreservingAt {g : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hg : g.IsotopicB (Homeomorph.refl _)) {z : ℂ} (hz : g z ≠ ∞) :
    IsOrientationPreservingAt (fun w : ℂ => (g w).elim 0 id) z := by
  obtain ⟨F, hF0, hF1, hF⟩ := isotopic_iff.1 hg.symm
  obtain ⟨L, hL, hL0, hLM, hLc⟩ := exists_isMoebius_follows (fun t => F (t, ∞)) (by fun_prop)
    (hF0 ∞)
  obtain ⟨Li, hLi, -, hLi2⟩ := DiscPush.exists_continuous_inverse hL fun t => (L t).bijective
  -- the isotopy corrected so that it fixes `∞`, read in the plane
  have hKne : ∀ (t : I) (w : ℂ), Li (t, F (t, (w : OnePoint ℂ))) ≠ ∞ := fun t w h => by
    have h1 := hLi2 t (F (t, (w : OnePoint ℂ)))
    rw [h, hLc] at h1
    exact coe_ne_infty w ((hF t).homeomorph.injective h1).symm
  let k : I → ℂ → ℂ := fun t w => (Li (t, F (t, (w : OnePoint ℂ)))).elim 0 id
  have hk : ∀ t w, L t (k t w : OnePoint ℂ) = F (t, (w : OnePoint ℂ)) := fun t w => by
    obtain ⟨v, hv⟩ := ne_infty_iff_exists.1 (hKne t w)
    show L t (((Li (t, F (t, (w : OnePoint ℂ)))).elim 0 id : ℂ) : OnePoint ℂ) = _
    rw [← hv]
    show L t (v : OnePoint ℂ) = _
    rw [hv, hLi2]
  have hkc : Continuous fun p : I × ℂ => k p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (x := p)
      (f := fun p : I × ℂ => Li (p.1, F (p.1, (p.2 : OnePoint ℂ))))
      (continuousAt_elim_zero (hKne p.1 p.2)) ?_
    exact (hLi.comp (continuous_fst.prodMk (F.continuous.comp
      (continuous_fst.prodMk (continuous_coe.comp continuous_snd))))).continuousAt
  have hkinj : ∀ t, Function.Injective (k t) := fun t a b hab => coe_injective
    ((hF t).homeomorph.injective (show F (t, (a : OnePoint ℂ)) = F (t, (b : OnePoint ℂ)) by
      rw [← hk t a, hab, hk t b]))
  have hk0 : ∀ w, k 0 w = w := fun w => coe_injective <| by
    have h := hk 0 w
    rwa [hL0, hF0] at h
  have hk1 : IsOrientationPreservingAt (k 1) z := by
    refine isOrientationPreservingAt_of_homotopy
      (hkc.comp (Continuous.prodMk_right 1)).continuousAt one_pos
      (fun t y => k (projIcc 0 1 zero_le_one (1 - t)) y - k (projIcc 0 1 zero_le_one (1 - t)) z)
      ?_ (fun y _ => ?_) (fun y _ => ?_) fun t _ y hy h =>
        hy.2 (hkinj _ (sub_eq_zero.1 h))
    · have h1 : Continuous fun p : ℝ × ℂ => (projIcc (0 : ℝ) 1 zero_le_one (1 - p.1), p.2) :=
        (continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk continuous_snd
      have h2 : Continuous fun p : ℝ × ℂ => (projIcc (0 : ℝ) 1 zero_le_one (1 - p.1), z) :=
        (continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk continuous_const
      exact ((hkc.comp h1).sub (hkc.comp h2)).continuousOn
    · simp
    · simp [hk0]
  have hval : ∀ w, L 1 (k 1 w : OnePoint ℂ) = g w := fun w => (hk 1 w).trans (hF1 _)
  refine (((hLM 1).isOrientationPreservingAt (z := k 1 z) (by rwa [hval])).comp hk1).congr ?_
  exact Eventually.of_forall fun w => by simp [hval]

/-- The part of the plane that a homeomorphism of the sphere keeps finite is open, and there the
homeomorphism is continuous and injective. -/
theorem isOpen_continuousOn_injOn_plane (g : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    IsOpen {w : ℂ | g w ≠ ∞} ∧ ContinuousOn (fun w : ℂ => (g w).elim 0 id) {w : ℂ | g w ≠ ∞} ∧
      InjOn (fun w : ℂ => (g w).elim 0 id) {w : ℂ | g w ≠ ∞} := by
  refine ⟨isOpen_ne_fun (g.continuous.comp continuous_coe) continuous_const, fun w hw =>
    (ContinuousAt.comp (x := w) (f := fun v : ℂ => g v) (continuousAt_elim_zero hw)
      (g.continuous.comp continuous_coe).continuousAt).continuousWithinAt, fun a ha b hb hab => ?_⟩
  obtain ⟨a', ha'⟩ := ne_infty_iff_exists.1 ha
  obtain ⟨b', hb'⟩ := ne_infty_iff_exists.1 hb
  simp only [← ha', ← hb'] at hab
  exact coe_injective (g.injective (by rw [← ha', ← hb', show a' = b' from hab]))

/-- **A homeomorphism of the sphere is isotopic to the identity exactly when it preserves
orientation** at some, equivalently every, finite point with finite image. -/
theorem isotopicB_refl_iff_isOrientationPreservingAt (g : OnePoint ℂ ≃ₜ OnePoint ℂ) {z : ℂ}
    (hz : g z ≠ ∞) :
    g.IsotopicB (Homeomorph.refl _) ↔
      IsOrientationPreservingAt (fun w : ℂ => (g w).elim 0 id) z := by
  refine ⟨fun hg => hg.isOrientationPreservingAt hz, fun h => ?_⟩
  refine (isotopicB_refl_or_conj_onePoint g).resolve_right fun hg =>
    Complex.not_isOrientationPreservingAt_conj h ?_
  have h1 := hg.trans_homeomorph (IsotopicB.refl Complex.conjCLE.toHomeomorph.onePointCongr)
  rw [show Complex.conjCLE.toHomeomorph.onePointCongr.trans
      Complex.conjCLE.toHomeomorph.onePointCongr = Homeomorph.refl (OnePoint ℂ) by
    ext x; induction x using OnePoint.rec <;> simp] at h1
  obtain ⟨v, hv⟩ := ne_infty_iff_exists.1 hz
  refine (h1.isOrientationPreservingAt (z := z) ?_).congr ?_
  · simp [← hv]
  · filter_upwards [(isOpen_continuousOn_injOn_plane g).1.mem_nhds hz] with w hw
    obtain ⟨u, hu⟩ := ne_infty_iff_exists.1 hw
    simp [← hu]

end Homeomorph

namespace Manifold

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] [IsManifold (𝓡 2) 1 M']

section

variable {q : M → OnePoint ℂ} {P : Set M}

omit [IsManifold (𝓡 2) 1 M] in
/-- A map to the sphere that is locally injective on a set `P` on which it is finite, read in a
planar chart, is injective and continuous near the coordinates of a point of `P`. -/
theorem exists_planarRead (hq : Continuous q) (hP : IsOpen P) (hfin : ∀ y ∈ P, q y ≠ ∞)
    (hinj : ∀ y ∈ P, ∃ U ∈ 𝓝 y, InjOn q U) (x₀ : M) {x : M} (hx : x ∈ P)
    (hxs : x ∈ (planarChart (𝓡 2) x₀).source) :
    ∃ V, IsOpen V ∧ planarChart (𝓡 2) x₀ x ∈ V ∧
      ContinuousOn ((fun y => (q y).elim 0 id) ∘ (planarChart (𝓡 2) x₀).symm) V ∧
      InjOn ((fun y => (q y).elim 0 id) ∘ (planarChart (𝓡 2) x₀).symm) V := by
  obtain ⟨U, hxU, hUi⟩ := hinj x hx
  set Φ := planarChart (𝓡 2) x₀
  refine ⟨Φ.target ∩ Φ.symm ⁻¹' (interior U ∩ P),
    Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target (isOpen_interior.inter hP),
    ⟨Φ.map_source hxs, by
      rw [mem_preimage, Φ.left_inv hxs]
      exact ⟨mem_interior_iff_mem_nhds.2 hxU, hx⟩⟩, fun w hw => ?_, fun a ha b hb h => ?_⟩
  · exact (((Homeomorph.continuousAt_elim_zero (hfin _ hw.2.2)).comp hq.continuousAt).comp
      (Φ.continuousAt_symm hw.1)).continuousWithinAt
  · obtain ⟨a', ha'⟩ := ne_infty_iff_exists.1 (hfin _ ha.2.2)
    obtain ⟨b', hb'⟩ := ne_infty_iff_exists.1 (hfin _ hb.2.2)
    simp only [Function.comp_apply, ← ha', ← hb'] at h
    exact Φ.symm.injOn ha.1 hb.1 (hUi (interior_subset ha.2.1) (interior_subset hb.2.1)
      (by rw [← ha', ← hb', show a' = b' from h]))

/-- The sign of such a map, corrected by the orientation, is the same at any two points of `P`,
if `P` is preconnected. -/
theorem Orientation.sign_mul_localSign_eq (o : Orientation (𝓡 2) M) (hq : Continuous q)
    (hP : IsOpen P) (hPc : IsPreconnected P) (hfin : ∀ y ∈ P, q y ≠ ∞)
    (hinj : ∀ y ∈ P, ∃ U ∈ 𝓝 y, InjOn q U)
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) {x y : M} (hx : x ∈ P) (hy : y ∈ P) :
    o.sign ω x * Complex.localSign ((fun y => (q y).elim 0 id) ∘ (planarChart (𝓡 2) x).symm)
        (planarChart (𝓡 2) x x) =
      o.sign ω y * Complex.localSign ((fun y => (q y).elim 0 id) ∘ (planarChart (𝓡 2) y).symm)
        (planarChart (𝓡 2) y y) := by
  refine hPc.induction₂ (fun a b =>
    o.sign ω a * Complex.localSign ((fun y => (q y).elim 0 id) ∘ (planarChart (𝓡 2) a).symm)
        (planarChart (𝓡 2) a a) =
      o.sign ω b * Complex.localSign ((fun y => (q y).elim 0 id) ∘ (planarChart (𝓡 2) b).symm)
        (planarChart (𝓡 2) b b))
    (fun x₀ hx₀ => mem_nhdsWithin_of_mem_nhds ?_) (fun a b c _ _ _ h1 h2 => h1.trans h2)
    (fun a b _ _ h => h.symm) hx hy
  set Φ := planarChart (𝓡 2) x₀
  have hs₀ : x₀ ∈ Φ.source :=
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨V, hV, hxV, hVc, hVi⟩ := exists_planarRead hq hP hfin hinj x₀ hx₀ hs₀
  filter_upwards [o.eventually_sign_mul_det_pos ω x₀, Φ.open_source.mem_nhds hs₀,
    (Φ.continuousAt hs₀).preimage_mem_nhds (hV.mem_nhds hxV),
    (Φ.continuousAt hs₀).eventually (Complex.eventually_localSign_eq hV hVc hVi hxV)]
    with x hdet hxs hxV' heq
  set Ψ := planarChart (𝓡 2) x
  have hxx : x ∈ Ψ.source :=
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  set T := Ψ.symm.trans Φ
  have hmem : Ψ x ∈ T.source :=
    ⟨Ψ.map_source hxx, by show Ψ.symm (Ψ x) ∈ Φ.source; rwa [Ψ.left_inv hxx]⟩
  have hval : T (Ψ x) = Φ x := congrArg Φ (Ψ.left_inv hxx)
  have hev : ((fun y => (q y).elim 0 id) ∘ Φ.symm) ∘ T =ᶠ[𝓝 (Ψ x)]
      (fun y => (q y).elim 0 id) ∘ Ψ.symm := by
    filter_upwards [T.open_source.mem_nhds hmem] with w hw
    show ((q (Φ.symm (Φ (Ψ.symm w)))).elim 0 id : ℂ) = (q (Ψ.symm w)).elim 0 id
    rw [Φ.left_inv (show Ψ.symm w ∈ Φ.source from hw.2)]
  rw [← Complex.localSign_congr hev, Complex.localSign_comp T.open_source T.continuousOn T.injOn
    hV hVc hVi hmem (by rwa [hval]), hval, heq]
  have hjac := localSign_planarChart_mul_det_pos hxx hxs
  change 0 < Complex.localSign T (Ψ x) * _ at hjac
  rcases Complex.localSign_eq_one_or T (Ψ x) with h1 | h1 <;> rw [h1] at hjac ⊢ <;>
    unfold Orientation.sign at hdet ⊢ <;> split_ifs at hdet ⊢ <;> nlinarith

/-- **Orientation of a map over a map of the sphere.**  Let `q` map an oriented connected
surface to the sphere, finite and locally injective on an open preconnected set `P`.  A
homeomorphism `f` of the surface over `g` that has a point of `P` with image in `P` preserves
orientation exactly when `g` is isotopic to the identity. -/
theorem Orientation.homeomorphPreserves_iff_isotopicB_refl [PreconnectedSpace M]
    (o : Orientation (𝓡 2) M) (hq : Continuous q) (hP : IsOpen P) (hPc : IsPreconnected P)
    (hfin : ∀ y ∈ P, q y ≠ ∞) (hinj : ∀ y ∈ P, ∃ U ∈ 𝓝 y, InjOn q U)
    (f : M ≃ₜ M) (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hfg : ∀ y, q (f y) = g (q y))
    {x : M} (hxP : x ∈ P) (hfxP : f x ∈ P) :
    o.HomeomorphPreserves o f ↔ g.IsotopicB (Homeomorph.refl _) := by
  obtain ⟨z, hz⟩ := ne_infty_iff_exists.1 (hfin x hxP)
  have hgz : g z ≠ ∞ := by rw [hz, ← hfg]; exact hfin _ hfxP
  let ω := (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  set Φ := planarChart (𝓡 2) x
  set Ψ := planarChart (𝓡 2) (f x)
  have hxs : x ∈ Φ.source :=
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  have hfs : f x ∈ Ψ.source :=
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨V, hV, hxV, hVc, hVi⟩ := exists_planarRead hq hP hfin hinj x hxP hxs
  obtain ⟨W, hW, hfW, hWc, hWi⟩ := exists_planarRead hq hP hfin hinj (f x) hfxP hfs
  obtain ⟨hgo, hgc, hgi⟩ := Homeomorph.isOpen_continuousOn_injOn_plane g
  have hqx : ((fun y => (q y).elim 0 id) ∘ Φ.symm) (Φ x) = z := by
    show ((q (Φ.symm (Φ x))).elim 0 id : ℂ) = z
    rw [Φ.left_inv hxs, ← hz]
    rfl
  have hrx : (Ψ ∘ f ∘ Φ.symm) (Φ x) = Ψ (f x) := congrArg (fun y => Ψ (f y)) (Φ.left_inv hxs)
  have hmem := OpenPartialHomeomorph.mem_planarDom (f := f) hxs hfs
  have hev : (fun w : ℂ => ((g w).elim 0 id : ℂ)) ∘ ((fun y => (q y).elim 0 id) ∘ Φ.symm)
      =ᶠ[𝓝 (Φ x)] ((fun y => (q y).elim 0 id) ∘ Ψ.symm) ∘ (Ψ ∘ f ∘ Φ.symm) := by
    filter_upwards [(OpenPartialHomeomorph.isOpen_planarDom f.continuous).mem_nhds hmem,
      (Φ.continuousAt_symm (Φ.map_source hxs)).preimage_mem_nhds
        (hP.mem_nhds
          (show Φ.symm (Φ x) ∈ P by rw [Φ.left_inv hxs]; exact hxP))] with w hw hwP
    obtain ⟨v, hv⟩ := ne_infty_iff_exists.1 (hfin _ hwP)
    show ((g ((q (Φ.symm w)).elim 0 id : ℂ)).elim 0 id : ℂ) =
      (q (Ψ.symm (Ψ (f (Φ.symm w))))).elim 0 id
    rw [Ψ.left_inv hw.2, hfg, ← hv]
    rfl
  have h1 := Complex.localSign_congr hev
  rw [Complex.localSign_comp hV hVc hVi hgo hgc hgi hxV (by rw [hqx]; exact hgz), hqx,
    Complex.localSign_comp (OpenPartialHomeomorph.isOpen_planarDom f.continuous)
      (OpenPartialHomeomorph.continuousOn_planarRead f.continuous)
      (OpenPartialHomeomorph.injOn_planarRead f.injective) hW hWc hWi hmem (by rwa [hrx]),
    hrx] at h1
  have h2 := o.sign_mul_localSign_eq hq hP hPc hfin hinj ω hxP hfxP
  rw [Homeomorph.isotopicB_refl_iff_isOrientationPreservingAt g hgz]
  refine Iff.symm ?_
  set gs := Complex.localSign (fun w : ℂ => ((g w).elim 0 id : ℂ)) z
  set rs := Complex.localSign (Ψ ∘ f ∘ Φ.symm) (Φ x)
  set qx := Complex.localSign ((fun y => (q y).elim 0 id) ∘ Φ.symm) (Φ x)
  set qf := Complex.localSign ((fun y => (q y).elim 0 id) ∘ Ψ.symm) (Ψ (f x))
  have key : gs = rs * (o.sign ω x * o.sign ω (f x)) := by
    linear_combination qx * h1 + rs * o.sign ω x * qf * h2 -
      gs * mul_self_eq_one_iff.2 (Complex.localSign_eq_one_or _ _ : qx = 1 ∨ qx = -1) -
      rs * qf * qx * mul_self_eq_one_iff.2 (o.sign_eq_one_or ω x) +
      rs * o.sign ω x * o.sign ω (f x) *
        mul_self_eq_one_iff.2 (Complex.localSign_eq_one_or _ _ : qf = 1 ∨ qf = -1)
  constructor
  · intro hg
    refine Orientation.homeomorphPreserves_of_localSign_eq ω fun y => ?_
    have h3 := o.localSign_planarChart_mul_sign_eq o f ω y x
    change _ = rs * (o.sign ω x * o.sign ω (f x)) at h3
    rw [← key, show gs = 1 from if_pos hg] at h3
    rcases sign_unit_mul (o.sign_eq_one_or ω y) (o.sign_eq_one_or ω (f y)) with h4 | h4 <;>
      rw [h4] at h3 ⊢ <;> linarith
  · intro hf
    have h3 : rs = o.sign ω x * o.sign ω (f x) := Orientation.localSign_planarChart_eq hf ω x
    rw [h3, mul_self_eq_one_iff.2
      (sign_unit_mul (o.sign_eq_one_or ω x) (o.sign_eq_one_or ω (f x)))] at key
    by_contra hg
    rw [show gs = -1 from if_neg hg] at key
    norm_num at key

end

end Manifold

namespace Surface.BirmanHilden

/-- **Orientation on the round sphere.**  A homeomorphism of the round sphere preserves
orientation exactly when, carried to the compactified plane by any homeomorphism, it is isotopic
to the identity. -/
theorem sphereOrientation_homeomorphPreserves_iff
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ OnePoint ℂ)
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (Manifold.sphereOrientation 2).HomeomorphPreserves (Manifold.sphereOrientation 2) h ↔
      (e.symm.trans (h.trans e)).IsotopicB (Homeomorph.refl _) := by
  have hP : e ⁻¹' {∞}ᶜ = e.symm '' range ((↑) : ℂ → OnePoint ℂ) := by
    rw [e.image_symm, ← OnePoint.compl_infty]
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  set g := e.symm.trans (h.trans e) with hg
  obtain ⟨z, hz⟩ : ∃ z : ℂ, g z ≠ ∞ := by
    by_contra! H
    exact zero_ne_one (coe_injective (g.injective ((H 0).trans (H 1).symm)))
  refine (Manifold.sphereOrientation 2).homeomorphPreserves_iff_isotopicB_refl e.continuous
    (P := e ⁻¹' {∞}ᶜ) (isOpen_compl_singleton.preimage e.continuous)
    (hP ▸ (isPreconnected_range continuous_coe).image _ e.symm.continuous.continuousOn)
    (fun y hy => hy) (fun y _ => ⟨univ, univ_mem, e.injective.injOn⟩) h g
    (fun y => by simp [hg]) (x := e.symm z) (by simp) ?_
  simpa [hg] using hz

end Surface.BirmanHilden

end
