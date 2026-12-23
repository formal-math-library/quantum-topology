/-
Lifts of topological orientation-preserving homeomorphisms keep the order of the cusps.
-/
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.Manifold.Orientation.PlanarChartLocalSign
import Canon.Lemmas.Surface.CurveGraph.Uniformization
import Canon.Lemmas.Surface.PuncturedType
import Canon.QuantumTeichmuller.ModularGroupoid

/-!
# Orientation and lifts of homeomorphisms

The universal cover of an oriented surface, drawn in the disc, has one sign: the local degree of
the drawing read in planar charts, corrected by the orientation.  Hence a lift of a homeomorphism
that preserves orientation, in the sense of local degrees, keeps the cyclic order of the cusps,
and carries a lifted triangulation to the lift of its image.

* `FareySet.IdealTriangulation.sbtw_map_iff_of_homeomorphPreserves`: the order is kept.
* `FareySet.IdealTriangulation.exists_orderNormalizer_congr`: the image of a triangulation.
* `Surface.IsPuncturedSurface.exists_idealTriangulation_forall_not_isBoundaryEdge`: the
  triangulation to start from.
-/

noncomputable section

open scoped Manifold Topology
open Filter Set Manifold

namespace FareySet

variable {S E : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace E] {o : Manifold.Orientation (𝓡 2) S} {p : E → S}
  {d : E → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- The sheet over a chart, read in the drawing, is continuous and injective. -/
theorem continuousOn_injOn_sheet (hd : Continuous d) (hi : Function.Injective d)
    (P : OpenPartialHomeomorph E S) (Φ : OpenPartialHomeomorph S ℂ) :
    ContinuousOn (fun z => d ((Φ.symm.trans P.symm) z)) (Φ.symm.trans P.symm).source ∧
      InjOn (fun z => d ((Φ.symm.trans P.symm) z)) (Φ.symm.trans P.symm).source :=
  ⟨hd.comp_continuousOn (Φ.symm.trans P.symm).continuousOn,
    fun _ ha _ hb e => (Φ.symm.trans P.symm).injOn ha hb (hi e)⟩

omit [IsManifold (𝓡 2) 1 S] in
/-- Read through a sheet and a planar chart, the local sign of a parametrisation of the cover in
the drawing is the product of the sign of the sheet and of the sign in the chart. -/
theorem localSign_comp_sheet (hd : Continuous d) (hi : Function.Injective d)
    (hp : Continuous p) {P : OpenPartialHomeomorph E S} (hP : p = P) (x₀ : S) {g : ℂ → E}
    {U : Set ℂ} (hU : IsOpen U) (hg : ContinuousOn g U) (hgi : InjOn g U) {w : ℂ} (hw : w ∈ U)
    (hwP : g w ∈ P.source) (hwx : p (g w) ∈ (planarChart (𝓡 2) x₀).source) :
    Complex.localSign (fun z => d (g z)) w =
      Complex.localSign (fun z => d (((planarChart (𝓡 2) x₀).symm.trans P.symm) z))
          (planarChart (𝓡 2) x₀ (p (g w))) *
        Complex.localSign (fun z => planarChart (𝓡 2) x₀ (p (g z))) w := by
  set Φ := planarChart (𝓡 2) x₀
  obtain ⟨hQc, hQi⟩ := continuousOn_injOn_sheet hd hi P Φ
  set U' := U ∩ g ⁻¹' (P.source ∩ p ⁻¹' Φ.source) with hU'
  have hU'o : IsOpen U' :=
    hg.isOpen_inter_preimage hU (P.open_source.inter (Φ.open_source.preimage hp))
  have hw' : w ∈ U' := ⟨hw, hwP, hwx⟩
  have hfc : ContinuousOn (fun z => Φ (p (g z))) U' :=
    Φ.continuousOn.comp (hp.comp_continuousOn (hg.mono inter_subset_left)) fun z hz => hz.2.2
  have hfi : InjOn (fun z => Φ (p (g z))) U' := fun a ha b hb e => by
    have e' := Φ.injOn ha.2.2 hb.2.2 e
    rw [hP] at e'
    exact hgi ha.1 hb.1 (P.injOn ha.2.1 hb.2.1 e')
  have hmem : ∀ z ∈ U', Φ (p (g z)) ∈ (Φ.symm.trans P.symm).source := fun z hz => by
    refine ⟨Φ.map_source hz.2.2, ?_⟩
    change Φ.symm (Φ (p (g z))) ∈ P.target
    rw [Φ.left_inv hz.2.2, hP]
    exact P.map_source hz.2.1
  have hev : (fun z => d (g z)) =ᶠ[𝓝 w]
      (fun z => d ((Φ.symm.trans P.symm) z)) ∘ fun z => Φ (p (g z)) := by
    filter_upwards [hU'o.mem_nhds hw'] with z hz
    change d (g z) = d (P.symm (Φ.symm (Φ (p (g z)))))
    rw [Φ.left_inv hz.2.2, hP, P.left_inv hz.2.1]
  rw [Complex.localSign_congr hev, Complex.localSign_comp hU'o hfc hfi
    (Φ.symm.trans P.symm).open_source hQc hQi hw' (hmem w hw')]

/-- **The drawing has one sign.**  The sign of a sheet in the drawing, corrected by the
orientation, is the same at all points of a connected cover. -/
theorem sign_mul_localSign_sheet_eq [PreconnectedSpace E] (hd : Continuous d)
    (hi : Function.Injective d) (hp : Continuous p)
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {P : E → OpenPartialHomeomorph E S} (hP : ∀ e, e ∈ (P e).source ∧ p = P e) (e e' : E) :
    o.sign ω (p e) * Complex.localSign
        (fun z => d (((planarChart (𝓡 2) (p e)).symm.trans (P e).symm) z))
        (planarChart (𝓡 2) (p e) (p e)) =
      o.sign ω (p e') * Complex.localSign
        (fun z => d (((planarChart (𝓡 2) (p e')).symm.trans (P e').symm) z))
        (planarChart (𝓡 2) (p e') (p e')) := by
  set η : E → ℝ := fun e => o.sign ω (p e) * Complex.localSign
    (fun z => d (((planarChart (𝓡 2) (p e)).symm.trans (P e).symm) z))
    (planarChart (𝓡 2) (p e) (p e))
  have hmem : ∀ x : S, x ∈ (planarChart (𝓡 2) x).source := fun x =>
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  have loc : ∀ e₀, ∀ᶠ e in 𝓝 e₀, η e = η e₀ := by
    intro e₀
    set Φ₀ := planarChart (𝓡 2) (p e₀)
    obtain ⟨hQc, hQi⟩ := continuousOn_injOn_sheet hd hi (P e₀) Φ₀
    have h₀ : Φ₀ (p e₀) ∈ (Φ₀.symm.trans (P e₀).symm).source := by
      refine ⟨Φ₀.map_source (hmem _), ?_⟩
      change Φ₀.symm (Φ₀ (p e₀)) ∈ (P e₀).target
      rw [Φ₀.left_inv (hmem _), (hP e₀).2]
      exact (P e₀).map_source (hP e₀).1
    filter_upwards [(P e₀).open_source.mem_nhds (hP e₀).1,
      hp.continuousAt.eventually (o.eventually_sign_mul_det_pos ω (p e₀)),
      hp.continuousAt.preimage_mem_nhds (Φ₀.open_source.mem_nhds (hmem (p e₀))),
      ((Φ₀.continuousAt (hmem _)).comp hp.continuousAt).eventually
        (Complex.eventually_localSign_eq (Φ₀.symm.trans (P e₀).symm).open_source hQc hQi h₀)]
      with e hes hdet hex heq
    set Φ := planarChart (𝓡 2) (p e)
    set Q := Φ.symm.trans (P e).symm
    have hQm : Φ (p e) ∈ Q.source := by
      refine ⟨Φ.map_source (hmem _), ?_⟩
      change Φ.symm (Φ (p e)) ∈ (P e).target
      rw [Φ.left_inv (hmem _), (hP e).2]
      exact (P e).map_source (hP e).1
    have hQe : Q (Φ (p e)) = e := by
      change (P e).symm (Φ.symm (Φ (p e))) = e
      rw [Φ.left_inv (hmem _), (hP e).2, (P e).left_inv (hP e).1]
    have h := localSign_comp_sheet hd hi hp (hP e₀).2 (p e₀) Q.open_source Q.continuousOn Q.injOn
      hQm (by rwa [hQe]) (by rwa [hQe])
    rw [hQe] at h
    have hev : (fun z => Φ₀ (p (Q z))) =ᶠ[𝓝 (Φ (p e))] Φ₀ ∘ Φ.symm := by
      filter_upwards [Q.open_source.mem_nhds hQm] with z hz
      change Φ₀ (p ((P e).symm (Φ.symm z))) = Φ₀ (Φ.symm z)
      rw [(hP e).2, (P e).right_inv (show Φ.symm z ∈ (P e).target from hz.2)]
    rw [Complex.localSign_congr hev] at h
    have hjac := localSign_planarChart_mul_det_pos (hmem (p e)) hex
    have hT := sign_unit_eq_of_mul_pos (Complex.localSign_eq_one_or _ _)
      (sign_unit_mul (o.sign_eq_one_or ω (p e)) (o.sign_eq_one_or ω (p e₀))) hjac hdet
    rw [hT] at h
    simp only [Function.comp_apply] at heq
    rw [heq] at h
    change o.sign ω (p e) * _ = o.sign ω (p e₀) * _
    rw [h]
    linear_combination (Complex.localSign (fun z => d ((Φ₀.symm.trans (P e₀).symm) z))
      (Φ₀ (p e₀)) * o.sign ω (p e₀)) * mul_self_eq_one_iff.2 (o.sign_eq_one_or ω (p e))
  exact isPreconnected_univ.induction₂ (fun a b => η a = η b)
    (fun x _ => mem_nhdsWithin_of_mem_nhds ((loc x).mono fun y hy => hy.symm))
    (fun a b c _ _ _ h₁ h₂ => h₁.trans h₂) (fun a b _ _ h => h.symm) (mem_univ e) (mem_univ e')

/-- A lift of a homeomorphism changes the local sign of a parametrisation of the cover in the
drawing by the local sign of the homeomorphism, read in planar charts and corrected by the
orientation. -/
theorem localSign_lift_comp_eq_mul [PreconnectedSpace E] (o : Manifold.Orientation (𝓡 2) S)
    (hd : Continuous d) (hi : Function.Injective d) (hp : IsLocalHomeomorph p)
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) {φ : S ≃ₜ S} {Ψ : E ≃ₜ E}
    (hΨ : ∀ e, p (Ψ e) = φ (p e)) {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hgi : InjOn g U) {w : ℂ} (hw : w ∈ U) :
    Complex.localSign (fun z => d (Ψ (g z))) w =
      Complex.localSign (planarChart (𝓡 2) (φ (p (g w))) ∘ φ ∘
        (planarChart (𝓡 2) (p (g w))).symm) (planarChart (𝓡 2) (p (g w)) (p (g w))) *
      (o.sign ω (p (g w)) * o.sign ω (φ (p (g w)))) *
      Complex.localSign (fun z => d (g z)) w := by
  choose P hP using hp
  have hpc : Continuous p := IsLocalHomeomorph.continuous fun e => ⟨P e, hP e⟩
  have hmem : ∀ x : S, x ∈ (planarChart (𝓡 2) x).source := fun x =>
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  set e := g w
  set x := p e
  set Φ := planarChart (𝓡 2) x
  set Ψ' := planarChart (𝓡 2) (φ x)
  have h₁ := localSign_comp_sheet hd hi hpc (hP e).2 x hU hg hgi hw (hP e).1 (hmem x)
  have h₂ := localSign_comp_sheet hd hi hpc (hP (Ψ e)).2 (φ x) hU
    (g := fun z => Ψ (g z)) (Ψ.continuous.comp_continuousOn hg)
    (fun a ha b hb h => hgi ha hb (Ψ.injective h)) hw (hP (Ψ e)).1
    (by rw [hΨ]; exact hmem (φ x))
  rw [hΨ] at h₂
  -- near `w` the chart reading of the lifted map is the reading of `φ` after the first one
  set U' := U ∩ g ⁻¹' ((P e).source ∩ p ⁻¹' Φ.source)
  have hU'o : IsOpen U' :=
    hg.isOpen_inter_preimage hU ((P e).open_source.inter (Φ.open_source.preimage hpc))
  have hw' : w ∈ U' := ⟨hw, (hP e).1, hmem x⟩
  have hfc : ContinuousOn (fun z => Φ (p (g z))) U' :=
    Φ.continuousOn.comp (hpc.comp_continuousOn (hg.mono inter_subset_left)) fun z hz => hz.2.2
  have hfi : InjOn (fun z => Φ (p (g z))) U' := fun a ha b hb h => by
    have h' := Φ.injOn ha.2.2 hb.2.2 h
    rw [(hP e).2] at h'
    exact hgi ha.1 hb.1 ((P e).injOn ha.2.1 hb.2.1 h')
  have hmem' := OpenPartialHomeomorph.mem_planarDom (f := φ) (hmem x) (hmem (φ x))
  have hev : (fun z => Ψ' (p (Ψ (g z)))) =ᶠ[𝓝 w]
      (Ψ' ∘ φ ∘ Φ.symm) ∘ fun z => Φ (p (g z)) := by
    filter_upwards [hU'o.mem_nhds hw'] with z hz
    change Ψ' (p (Ψ (g z))) = Ψ' (φ (Φ.symm (Φ (p (g z)))))
    rw [Φ.left_inv hz.2.2, hΨ]
  rw [Complex.localSign_congr hev, Complex.localSign_comp hU'o hfc hfi
    (OpenPartialHomeomorph.isOpen_planarDom φ.continuous)
    (OpenPartialHomeomorph.continuousOn_planarRead φ.continuous)
    (OpenPartialHomeomorph.injOn_planarRead φ.injective) hw' hmem'] at h₂
  have h₃ := sign_mul_localSign_sheet_eq (o := o) hd hi hpc ω hP (Ψ e) e
  rw [hΨ] at h₃
  rw [h₁, h₂]
  set X := Complex.localSign (fun z => Φ (p (g z))) w
  set R := Complex.localSign (Ψ' ∘ φ ∘ Φ.symm) (Φ x)
  set K := Complex.localSign (fun z => d ((Ψ'.symm.trans (P (Ψ e)).symm) z)) (Ψ' (φ x))
  linear_combination (o.sign ω (φ x) * R * X) * h₃ -
    (K * R * X) * mul_self_eq_one_iff.2 (o.sign_eq_one_or ω (φ x))

/-- A lift of a homeomorphism preserving orientation keeps the local sign of every
parametrisation of the cover in the drawing. -/
theorem localSign_lift_comp [PreconnectedSpace E] (hd : Continuous d) (hi : Function.Injective d)
    (hp : IsLocalHomeomorph p) {φ : S ≃ₜ S} (hφ : o.HomeomorphPreserves o φ) {Ψ : E ≃ₜ E}
    (hΨ : ∀ e, p (Ψ e) = φ (p e)) {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hgi : InjOn g U) {w : ℂ} (hw : w ∈ U) :
    Complex.localSign (fun z => d (Ψ (g z))) w = Complex.localSign (fun z => d (g z)) w := by
  let ω := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  rw [localSign_lift_comp_eq_mul o hd hi hp ω hΨ hU hg hgi hw,
    Orientation.localSign_planarChart_eq hφ ω, mul_self_eq_one_iff.2
      (sign_unit_mul (o.sign_eq_one_or ω _) (o.sign_eq_one_or ω _)), one_mul]

namespace IdealTriangulation

variable {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {cusp : C → Filter E}

/-- **A lift of a homeomorphism which preserves orientation keeps the cyclic order of the
cusps.** -/
theorem sbtw_map_iff_of_homeomorphPreserves (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    (hφ : o.HomeomorphPreserves o φ) {Ψ : E ≃ₜ E} (hΨ : ∀ e, p (Ψ e) = φ (p e))
    {Φ : Equiv.Perm C} (hΦ : ∀ c, Filter.map Ψ (cusp c) = cusp (Φ c)) (a b c : C) :
    sbtw (Φ a) (Φ b) (Φ c) ↔ sbtw a b c := by
  obtain ⟨h, θ, hc, hi, hlt, hlim, hθ⟩ := T.exists_disc
  exact sbtw_map_iff_of_localSign T hc hi hlt hlim hθ hΦ (fun g U hU hg hgi w hw =>
    localSign_lift_comp hc hi T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph hφ hΨ hU hg
      hgi hw) a b c

/-- **The image of a triangulation.**  A homeomorphism which preserves orientation gives a
symmetry of the Farey set such that, for every triangulation of the surface under a lifted one,
the image triangulation is under the image of the lifted one, with the corners moved by the
symmetry. -/
theorem exists_orderNormalizer_congr (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    (hφ : o.HomeomorphPreserves o φ) :
    ∃ Φ : orderNormalizer G C, ∀ (n : ℕ) (A : Surface.IdealTriangulation S (Fin n) ι)
      (π : C × C × C → Fin n × Fin 3),
      IsCornerMap G T.label A.side π → HasFaceLifts p cusp T.label A π →
        IsCornerMap G (Φ • T).label (A.congr φ).side (fun q => π ((Φ : Equiv.Perm C).symm q.1,
            (Φ : Equiv.Perm C).symm q.2.1, (Φ : Equiv.Perm C).symm q.2.2)) ∧
          HasFaceLifts p cusp (Φ • T).label (A.congr φ) (fun q => π ((Φ : Equiv.Perm C).symm q.1,
            (Φ : Equiv.Perm C).symm q.2.1, (Φ : Equiv.Perm C).symm q.2.2)) := by
  have hp := T.isQuotientCoveringMap
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨Ψ, -, hΨ, -⟩ := hp.exists_lift_homeomorph φ
  obtain ⟨Φ₀, hΦ₀⟩ := T.exists_perm_cusp hΨ
  have hΨ' : ∀ e, φ.symm (p e) = p (Ψ.symm e) := fun e => by
    rw [φ.symm_apply_eq, ← hΨ, Ψ.apply_symm_apply]
  have hΦ' : ∀ c, Filter.map Ψ.symm (cusp c) = cusp (Φ₀.symm c) := fun c => by
    conv_lhs => rw [← Φ₀.apply_symm_apply c, ← hΦ₀, Filter.map_map, Homeomorph.symm_comp_self,
      Filter.map_id]
  have hsb := sbtw_map_iff_of_homeomorphPreserves T hφ hΨ hΦ₀
  have hmem : Φ₀ ∈ orderNormalizer G C := by
    refine ⟨fun a b c => ?_, fun g => T.exists_smul_cusp_eq φ Ψ (fun e => (hΨ e).symm) hΦ₀ g,
      fun g' => ?_⟩
    · rw [btw_iff_not_sbtw, btw_iff_not_sbtw, hsb]
    · obtain ⟨g, hg⟩ := T.exists_smul_cusp_eq φ.symm Ψ.symm hΨ' hΦ' g'
      refine ⟨g, fun x => Φ₀.symm.injective ?_⟩
      rw [Φ₀.symm_apply_apply, hg, Φ₀.symm_apply_apply]
  refine ⟨⟨Φ₀, hmem⟩, fun n A π hπ hL => ?_⟩
  have hlab : ∀ x y : C, ((⟨Φ₀, hmem⟩ : orderNormalizer G C) • T).label s(x, y) =
      T.label s(Φ₀.symm x, Φ₀.symm y) := fun x y => rfl
  have hcor : ∀ v x y : C, IsCorner ((⟨Φ₀, hmem⟩ : orderNormalizer G C) • T).label v x y ↔
      IsCorner T.label (Φ₀.symm v) (Φ₀.symm x) (Φ₀.symm y) := by
    intro v x y
    simp only [IsCorner, hlab]
    rw [← hsb (Φ₀.symm v), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  refine ⟨⟨fun v x y h => ?_, fun v x y h => ?_, fun q => ?_, fun v x y v' x' y' h h' => ?_⟩,
    fun v x y h => ?_⟩
  · rw [hlab]
    exact hπ.label_eq _ _ _ ((hcor v x y).1 h)
  · exact hπ.rotate _ _ _ ((hcor v x y).1 h)
  · obtain ⟨v, x, y, h, hq⟩ := hπ.surj q
    refine ⟨Φ₀ v, Φ₀ x, Φ₀ y, (hcor _ _ _).2 ?_, ?_⟩
    · simpa using h
    · simpa using hq
  · rw [hπ.eq_iff _ _ _ _ _ _ ((hcor v x y).1 h) ((hcor v' x' y').1 h')]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨g', hg'⟩ := T.exists_smul_cusp_eq φ Ψ (fun e => (hΨ e).symm) hΦ₀ g
      refine ⟨g', ?_⟩
      have hg₁ := congrArg (Prod.map Φ₀ (Prod.map Φ₀
        Φ₀)) hg
      simpa [hg'] using hg₁
    · rintro ⟨g', hg'⟩
      obtain ⟨g, hg⟩ := T.exists_smul_cusp_eq φ.symm Ψ.symm hΨ' hΦ' g'
      refine ⟨g, ?_⟩
      have hg₁ := congrArg (Prod.map Φ₀.symm (Prod.map Φ₀.symm
        Φ₀.symm)) hg'
      simpa [hg] using hg₁
  · obtain ⟨L, hLc, hLp, t₁, t₂, t₃⟩ := hL _ _ _ ((hcor v x y).1 h)
    have hto : ∀ c, Tendsto Ψ (cusp (Φ₀.symm c)) (cusp c) := fun c => by
      have := (hΦ₀ (Φ₀.symm c)).le
      rwa [Equiv.apply_symm_apply] at this
    exact ⟨fun z => Ψ (L z), Ψ.continuous.comp hLc, fun z => by rw [hΨ, hLp]; rfl,
      (hto v).comp t₁, (hto x).comp t₂, (hto y).comp t₃⟩

end IdealTriangulation

end FareySet

namespace Surface

/-- **A triangulation to start from.**  A punctured surface of negative Euler characteristic has
an ideal triangulation without boundary edges. -/
theorem IsPuncturedSurface.exists_idealTriangulation_forall_not_isBoundaryEdge {S Sbar : Type}
    [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hn : 0 < n) (hχ : 2 < 2 * g + n) :
    ∃ (N : ℕ) (E : Type) (A : IdealTriangulation S (Fin N) E), ∀ e, ¬ A.IsBoundaryEdge e := by
  obtain ⟨E, A, hA⟩ := hS.isOfType.exists_idealTriangulation_glued hn hχ
  refine ⟨_, E, A, fun e => ?_⟩
  rintro ⟨b, hb, huniq⟩
  obtain ⟨c, hc, hne⟩ := hA b
  exact hne (huniq c (hc.symm.trans hb)).symm

end Surface

end
