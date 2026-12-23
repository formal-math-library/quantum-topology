/-
A curve of the torus that bounds a disc shrinks into every neighbourhood of a point.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.Intersection

/-!
# Shrinking a curve that bounds a disc on the torus

A simple closed curve `β` of the torus `Circle × Circle` that bounds a disc is null-homotopic, so
it lifts to a Jordan curve `J` of the plane along the covering
`x + i y ↦ (Circle.exp x, Circle.exp y)`, and the covering is injective on the closed cell of
`J`, hence on an open set `V` around it.  A homeomorphism of the plane makes `J` a round circle
about the origin, and a round circle shrinks to any smaller one by an isotopy of the plane
supported in a slightly larger disc.  Read through the covering on `V`, this isotopy moves `β`
into any prescribed neighbourhood of the image of the centre
(`Surface.TorusEven.exists_isotopic_subset_of_boundsDisk`).
-/

open Topology Set Metric

namespace Surface.TorusEven

/-- The covering of the torus by the plane: `x + i y ↦ (Circle.exp x, Circle.exp y)`. -/
private noncomputable def cover (w : ℂ) : Circle × Circle :=
  (Circle.exp w.re, Circle.exp w.im)

/-- The covering of the torus by the plane is continuous. -/
private theorem continuous_cover : Continuous cover :=
  (Circle.exp.continuous.comp Complex.continuous_re).prodMk
    (Circle.exp.continuous.comp Complex.continuous_im)

/-- The covering of the torus by the plane is an open map. -/
private theorem isOpenMap_cover : IsOpenMap cover := by
  have h : cover = Prod.map Circle.exp Circle.exp ∘ Complex.equivRealProdCLM := by
    funext z
    simp [cover]
  rw [h]
  exact (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap

/-- The covering of the torus by the plane is injective near every point. -/
private theorem exists_mem_nhds_injOn_cover (x : ℂ) : ∃ u ∈ 𝓝 x, InjOn cover u := by
  refine ⟨{w : ℂ | |w.re - x.re| < Real.pi ∧ |w.im - x.im| < Real.pi}, ?_, ?_⟩
  · have h1 : Continuous fun w : ℂ => |w.re - x.re| := by fun_prop
    have h2 : Continuous fun w : ℂ => |w.im - x.im| := by fun_prop
    have hopen : IsOpen {w : ℂ | |w.re - x.re| < Real.pi ∧ |w.im - x.im| < Real.pi} :=
      (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
    exact hopen.mem_nhds ⟨by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩
  · rintro w ⟨hw1, hw2⟩ w' ⟨hw1', hw2'⟩ h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    have hpi := Real.pi_pos
    have hm0 : m = 0 := by
      have h1 : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        have e : (m : ℝ) * (2 * Real.pi) = (w.re - x.re) - (w'.re - x.re) := by linarith
        rw [e]
        exact (abs_sub _ _).trans_lt (by linarith)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
      have h2 : |(m : ℝ)| < 1 := by nlinarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    have hn0 : n = 0 := by
      have h1 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        have e : (n : ℝ) * (2 * Real.pi) = (w.im - x.im) - (w'.im - x.im) := by linarith
        rw [e]
        exact (abs_sub _ _).trans_lt (by linarith)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
      have h2 : |(n : ℝ)| < 1 := by nlinarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    apply Complex.ext
    · simpa [hm0] using hm
    · simpa [hn0] using hn

/-- A null-homotopic injective loop on the torus lifts to a Jordan curve of the plane, and the
covering is injective on the closed cell of that curve. -/
private theorem exists_lift_injOn_cell {γ : C(Circle, Circle × Circle)}
    (hinj : Function.Injective γ) (hnull : γ.Nullhomotopic) :
    ∃ γ' : Circle → ℂ, Continuous γ' ∧ Function.Injective γ' ∧ (∀ ζ, cover (γ' ζ) = γ ζ) ∧
      InjOn cover (Jordan.cell (range γ')) :=
  Jordan.exists_lift_injOn_cell_torus γ.continuous hinj hnull

/-- A simple closed curve of the torus that bounds a disc can be moved by an isotopy into any
neighbourhood of a suitable point. -/
theorem exists_isotopic_subset_of_boundsDisk {β : Set (Circle × Circle)} (hβ : BoundsDisk β) :
    ∃ x₀ : Circle × Circle, ∀ U ∈ 𝓝 x₀, ∃ β', IsotopicWithCompactSupport β β' ∧ β' ⊆ U := by
  obtain ⟨γ, hγ, rfl, hnull⟩ := hβ.isContractibleCurve
  obtain ⟨γ', hγ'c, hγ'inj, hpγ, hinjcell⟩ := exists_lift_injOn_cell hγ.injective hnull
  have hJ : Jordan.IsJordanCurve (range γ') := ⟨γ', hγ'c, hγ'inj, rfl⟩
  -- the covering is injective on an open set around the cell of the lifted curve
  obtain ⟨V₀, hV₀, hinjV₀⟩ := hinjcell.exists_mem_nhdsSet hJ.isCompact_cell
    (fun x _ => continuous_cover.continuousAt) fun x _ => exists_mem_nhds_injOn_cover x
  obtain ⟨V, hVo, hcellV, hVV₀⟩ := mem_nhdsSet_iff_exists.1 hV₀
  have hinjV : InjOn cover V := hinjV₀.mono hVV₀
  -- a homeomorphism of the plane that makes the lifted curve a round circle about the origin
  obtain ⟨c, hc⟩ := hJ.isConnected_inside.nonempty
  set T : ℂ ≃ₜ ℂ := Homeomorph.addRight (-c) with hT
  have hJT : Jordan.IsJordanCurve (T '' range γ') := hJ.image T
  have h0in : (0 : ℂ) ∈ Jordan.inside (T '' range γ') := by
    rw [Jordan.inside_image]
    exact ⟨c, hc, by simp [hT]⟩
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hJT.isOpen_inside.mem_nhds h0in)
  obtain ⟨b, hb⟩ := (hJT.isCompact.isBounded.subset_ball_lt 0 0)
  obtain ⟨K, -, -, hK1, -⟩ :=
    exists_isotopy_sphere_of_isJordanCurve hJT ha hball hb.2
  set ρ : ℝ := 17 * a / 18
  have hρ0 : 0 < ρ := by positivity
  set Ψ : ℂ ≃ₜ ℂ := T.trans (K 1)
  have hΨJ : Ψ '' range γ' = sphere 0 ρ := by
    rw [← hK1, ← image_comp]
    rfl
  have hΨcell : Ψ '' Jordan.cell (range γ') = closedBall 0 ρ := by
    rw [← Jordan.cell_image, hΨJ, Jordan.cell, Jordan.inside_sphere hρ0]
    ext z
    simp only [mem_union, mem_ball_zero_iff, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
    exact le_iff_lt_or_eq.symm
  -- a slightly larger disc in the image of the open set
  obtain ⟨η, hη, hηV⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_cthickening_subset_open
    (Ψ.isOpenMap V hVo) (hΨcell ▸ image_mono hcellV)
  rw [cthickening_closedBall hη.le hρ0.le] at hηV
  -- the chart of the torus given by the covering on the open set
  set k : Circle × Circle → ℂ := Function.invFunOn cover V
  have hkj : ∀ z ∈ V, k (cover z) = z := fun z hz => hinjV.leftInvOn_invFunOn hz
  have hjk : ∀ x ∈ cover '' V, cover (k x) = x := fun x hx => Function.invFunOn_eq hx
  have hkU : MapsTo k (cover '' V) V := fun x hx => Function.invFunOn_mem hx
  have hkc : ContinuousOn k (cover '' V) :=
    (isOpenMap_cover.domRestrict hVo).continuousOn_image_of_leftInvOn fun z hz => hkj z hz
  refine ⟨cover (Ψ.symm 0), fun U hU => ?_⟩
  -- a small round circle whose image lies in the given neighbourhood
  have hpre : (fun w => cover (Ψ.symm w)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (continuous_cover.comp Ψ.symm.continuous).continuousAt.preimage_mem_nhds hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hpre
  set ρ' : ℝ := min (ε / 2) (ρ / 2)
  have hρ'0 : 0 < ρ' := lt_min (by positivity) (by positivity)
  have hρ'ε : ρ' < ε := (min_le_left _ _).trans_lt (by linarith)
  have hρ'ρ : ρ' ≤ ρ / 2 := min_le_right _ _
  -- the round circle of radius `ρ` shrinks to the one of radius `ρ'`
  obtain ⟨R, hRc, hR0, hR1, -, hRfix⟩ :=
    exists_isotopy_sphere_of_isJordanCurve (Jordan.isJordanCurve_sphere hρ0)
      (a := 18 * ρ' / 17) (b := η + ρ) (by positivity)
      (by
        rw [Jordan.inside_sphere hρ0]
        exact closedBall_subset_ball (by linarith))
      (sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)))
  have hR1' : R 1 '' sphere 0 ρ = sphere 0 ρ' := by
    rw [hR1]
    congr 1
    ring
  -- the isotopy of the plane, read back through the homeomorphism
  set L : unitInterval → ℂ ≃ₜ ℂ := fun t => (Ψ.trans (R t)).trans Ψ.symm with hL
  have hLc : Continuous fun q : unitInterval × ℂ => L q.1 q.2 :=
    Ψ.symm.continuous.comp (hRc.comp (continuous_fst.prodMk (Ψ.continuous.comp continuous_snd)))
  have hL0 : L 0 = Homeomorph.refl ℂ := by
    ext z
    simp [hL, hR0]
  have hA : IsCompact (Ψ.symm '' closedBall 0 (η + ρ)) :=
    (isCompact_closedBall 0 _).image Ψ.symm.continuous
  have hAV : Ψ.symm '' closedBall 0 (η + ρ) ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hηV hw
    rwa [Ψ.symm_apply_apply]
  have hLsupp : ∀ t z, z ∉ Ψ.symm '' closedBall 0 (η + ρ) → L t z = z := by
    intro t z hz
    have h1 : η + ρ ≤ ‖Ψ z‖ := by
      by_contra hcon
      exact hz ⟨Ψ z, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, Ψ.symm_apply_apply z⟩
    show Ψ.symm (R t (Ψ z)) = z
    rw [hRfix t _ h1, Ψ.symm_apply_apply]
  -- the isotopy of the torus
  obtain ⟨h, hhc, hh0, hhimg⟩ := Jordan.exists_isotopy_conjugate (M := Circle × Circle)
    (isOpenMap_cover V hVo) continuous_cover.continuousOn hkc (mapsTo_image cover V) hkU hkj hjk
    hLc hL0 hA hAV hLsupp
  have hrange : cover '' range γ' = range γ := by
    rw [← range_comp]
    exact congrArg range (funext hpγ)
  refine ⟨h 1 '' range γ, IsotopicWithCompactSupport.of_family h hhc hh0 isCompact_univ
    (fun _ x hx => absurd (mem_univ x) hx) (range γ), ?_⟩
  rw [← hrange, hhimg 1 (range γ') ((Jordan.subset_cell _).trans hcellV)]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hz' : Ψ z ∈ sphere (0 : ℂ) ρ := hΨJ ▸ mem_image_of_mem Ψ hz
  have hw : R 1 (Ψ z) ∈ sphere (0 : ℂ) ρ' := hR1' ▸ mem_image_of_mem (R 1) hz'
  have hmem : R 1 (Ψ z) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]
    exact hρ'ε
  exact hεU hmem

end Surface.TorusEven
