import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.AxisProjection
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SolidTorusCompletion
import Canon.Other.Proofs.Lemmas.Topology.DegreeObstruction
import Mathlib.Topology.ExtendFrom

/-!
# The image of a fundamental domain of a cusped manifold in a filling

An equivariant map of hyperbolic space from a cusped group onto the group of a filling is changed
high in each cusp to a retraction composed with the lift of the inclusion, and then extended over
the cores of the filling. The extended map is at bounded distance from the identity, hence onto. So
the image of a fundamental domain of the cusped group fills one of the group of the filling, up to
the parts into which the cusps are retracted, which can be made arbitrarily small.

## Main results

* `Canon.UpperHalfSpace3.exists_eq_of_dist_le`: a continuous map at bounded distance from the
  identity is onto.
* `Canon.CuspCover.measure_le_of_collapse`: the filling may keep cusps.
-/

noncomputable section

open MeasureTheory Set Topology Filter
open scoped MatrixGroups ENNReal

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- A continuous map of hyperbolic space at bounded distance from the identity is onto. -/
theorem exists_eq_of_dist_le {G : UpperHalfSpace3 → UpperHalfSpace3} (hG : Continuous G) {C : ℝ}
    (hC : ∀ z, dist (G z) z ≤ C) (w : UpperHalfSpace3) : ∃ z, G z = w := by
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC w)
  let τ : UpperHalfSpace3 → Icc (0 : ℝ) 1 := fun z => projIcc 0 1 zero_le_one (dist z w - (C + 1))
  let G' : UpperHalfSpace3 → UpperHalfSpace3 := fun z => segmentPoint (G z) z (τ z)
  have hG' : Continuous G' := continuous_segmentPoint_comp hG continuous_id
    (continuous_projIcc.comp ((continuous_id.dist continuous_const).sub continuous_const))
  let ψ : UpperHalfSpace3 ≃ₜ ℝ × ℂ := LatticeCusp.axisChart
  let f : ℝ × ℂ → ℝ × ℂ := fun v => ψ (G' (ψ.symm (v + ψ w))) - ψ w
  have hf : Continuous f := by fun_prop
  have hid : ∀ᶠ v in cocompact (ℝ × ℂ), f v = v := by
    have hK : IsCompact ((fun z => ψ z - ψ w) '' Metric.closedBall w (C + 2)) :=
      (isCompact_closedBall w _).image (by fun_prop)
    filter_upwards [hK.compl_mem_cocompact] with v hv
    have hfar : C + 2 < dist (ψ.symm (v + ψ w)) w := by
      by_contra! hle
      exact hv ⟨_, Metric.mem_closedBall.2 hle, by simp⟩
    have h1 : 1 ≤ dist (ψ.symm (v + ψ w)) w - (C + 1) := by linarith
    have hτ : (τ (ψ.symm (v + ψ w)) : ℝ) = 1 := by simp only [τ, projIcc_of_right_le _ h1]
    simp [f, G', hτ, segmentPoint_one_right]
  obtain ⟨v, hv⟩ := exists_eq_zero_of_eventually_eq_id hf hid
  set z := ψ.symm (v + ψ w)
  have hz : G' z = w := ψ.injective (sub_eq_zero.1 hv)
  refine ⟨z, ?_⟩
  have hzC : dist z w ≤ C := by
    have h1 := dist_segmentPoint_le (G z) z (τ z).2
    rw [show segmentPoint (G z) z (τ z) = w from hz] at h1
    rw [dist_comm]
    exact h1.trans (hC z)
  have h1 : dist z w - (C + 1) ≤ 0 := by linarith
  have hτ : (τ z : ℝ) = 0 := by simp only [τ, projIcc_of_le_left _ h1]
  rw [← hz]
  simp only [G', hτ, segmentPoint_zero_left]

end UpperHalfSpace3

variable {ι : Type*} {Γ Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}

namespace CuspCover

variable [Finite ι]

open Classical in
/-- Maps of the horoballs that commute with their translations and agree near the horospheres
with an equivariant map replace it there by an equivariant map. -/
theorem exists_equivariant_piecewise (K : CuspCover Γ ι) (φ : Γ →* Δ)
    {T : ι → ℝ} (hT : ∀ i, K.height i < T i) {F : UpperHalfSpace3 → UpperHalfSpace3}
    (hF : Continuous F)
    (heF : ∀ (γ : Γ) x, F (γ • x) = φ γ • F x) {P : ι → UpperHalfSpace3 → UpperHalfSpace3}
    (hP : ∀ i, Continuous (P i))
    (heP : ∀ i m n y, P i (K.translation i m n • y) = φ (K.translation i m n) • P i y)
    (hPF : ∀ i y, ((K.frame i)⁻¹ • y).height < T i → P i y = F y) :
    ∃ F' : UpperHalfSpace3 → UpperHalfSpace3, Continuous F' ∧
      (∀ (γ : Γ) x, F' (γ • x) = φ γ • F' x) ∧
      (∀ x, F' x = F x ∨
        ∃ (i : ι) (γ : Γ), K.height i < ((K.frame i)⁻¹ • γ • x).height ∧
          F' x = (φ γ)⁻¹ • P i (γ • x)) ∧
      ∀ i x, K.height i < ((K.frame i)⁻¹ • x).height → F' x = P i x := by
  let F' : UpperHalfSpace3 → UpperHalfSpace3 := fun x =>
    if hx : ∃ p : ι × Γ, K.height p.1 < ((K.frame p.1)⁻¹ • p.2 • x).height
    then (φ hx.choose.2)⁻¹ • P hx.choose.1 (hx.choose.2 • x) else F x
  have key : ∀ (i : ι) (γ : Γ) x, K.height i < ((K.frame i)⁻¹ • γ • x).height →
      F' x = (φ γ)⁻¹ • P i (γ • x) := by
    intro i γ x hx
    have hex : ∃ p : ι × Γ, K.height p.1 < ((K.frame p.1)⁻¹ • p.2 • x).height := ⟨(i, γ), hx⟩
    simp only [F', dif_pos hex]
    have hy := hex.choose_spec
    generalize hex.choose = p at hy ⊢
    obtain ⟨k, δ⟩ := p
    obtain ⟨rfl, m, n, rfl⟩ := K.eq_translation_mul_of_mem hx hy
    rw [mul_smul, heP, map_mul, mul_inv_rev, mul_smul, inv_smul_smul]
  have hout : ∀ x, (∀ (i : ι) (γ : Γ), ((K.frame i)⁻¹ • γ • x).height ≤ K.height i) → F' x = F x :=
    fun x hx => dif_neg fun ⟨p, hp⟩ => (hx p.1 p.2).not_gt hp
  refine ⟨F', continuous_iff_continuousAt.2 fun x => ?_, fun γ x => ?_, fun x => ?_,
    fun i x hx => ?_⟩
  · by_cases hx : ∃ (i : ι) (γ : Γ), K.height i < ((K.frame i)⁻¹ • γ • x).height
    · obtain ⟨i, γ, hx⟩ := hx
      have hc : Continuous fun y => (φ γ)⁻¹ • P i (γ • y) :=
        (continuous_const_smul _).comp ((hP i).comp (continuous_const_smul γ))
      have hopen : IsOpen {y : UpperHalfSpace3 | K.height i < ((K.frame i)⁻¹ • γ • y).height} :=
        isOpen_lt continuous_const
        (continuous_height.comp ((continuous_const_smul _).comp (continuous_const_smul γ)))
      exact hc.continuousAt.congr
        (eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy => (key i γ y hy).symm)
    · push Not at hx
      refine hF.continuousAt.congr ?_
      filter_upwards [IsHoroballTruncationBy.eventually_forall_height_lt (g := K.frame) (Γ := Γ)
        (d := K.height) (d' := T)
        (fun i => ⟨K.height_pos i, hT i⟩) fun i γ => hx i γ] with y hy
      by_cases hy' : ∃ (i : ι) (γ : Γ), K.height i < ((K.frame i)⁻¹ • γ • y).height
      · obtain ⟨i, γ, hy'⟩ := hy'
        rw [key i γ y hy', hPF i _ (hy i γ), heF, inv_smul_smul]
      · push Not at hy'
        exact (hout y hy').symm
  · by_cases hx : ∃ (i : ι) (δ : Γ), K.height i < ((K.frame i)⁻¹ • δ • γ • x).height
    · obtain ⟨i, δ, hx⟩ := hx
      rw [key i δ _ hx, key i (δ * γ) x (by rwa [mul_smul]), mul_smul, map_mul, mul_inv_rev,
        mul_smul, smul_inv_smul]
    · push Not at hx
      rw [hout _ hx, hout x fun i δ => ?_, heF]
      have := hx i (δ * γ⁻¹)
      rwa [mul_smul, inv_smul_smul] at this
  · by_cases hx : ∃ (i : ι) (γ : Γ), K.height i < ((K.frame i)⁻¹ • γ • x).height
    · obtain ⟨i, γ, hx⟩ := hx
      exact .inr ⟨i, γ, hx, key i γ x hx⟩
    · push Not at hx
      exact .inl (hout x hx)
  · simpa using key i 1 x (by rwa [one_smul])

/-- An equivariant map that high in each cusp can be moved along segments inside `C i` to its
composite with `R i` is changed to one that is `R i ∘ F₀` there, each value of which is a translate
of an old value or of a point of some `C i`. -/
theorem exists_collapsedMap (K : CuspCover Γ ι) (φ : Γ →* Δ)
    {F F₀ : UpperHalfSpace3 → UpperHalfSpace3} (hF : Continuous F)
    (heF : ∀ (γ : Γ) x, F (γ • x) = φ γ • F x)
    (h₀ : Continuous F₀) (he₀ : ∀ (γ : Γ) x, F₀ (γ • x) = φ γ • F₀ x)
    (R : ι → C(UpperHalfSpace3, UpperHalfSpace3))
    (hR : ∀ i m n y, φ (K.translation i m n) • R i y = R i (φ (K.translation i m n) • y))
    {C : ι → Set UpperHalfSpace3}
    (hRconv : ∀ i y y', ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (R i y) (R i y') τ ∈ C i)
    {T : ι → ℝ} (hT : ∀ i, K.height i < T i)
    (hlim : ∀ i x, T i < ((K.frame i)⁻¹ • x).height →
      ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (F x) (R i (F x)) τ ∈ C i) :
    ∃ F' : UpperHalfSpace3 → UpperHalfSpace3, Continuous F' ∧
      (∀ (γ : Γ) x, F' (γ • x) = φ γ • F' x) ∧
      (∀ i x, T i + 2 < ((K.frame i)⁻¹ • x).height → F' x = R i (F₀ x)) ∧
      ∀ x, ∃ δ : Δ, (∃ y, δ • F' x = F y) ∨ ∃ i, δ • F' x ∈ C i := by
  let τ : ι → UpperHalfSpace3 → Icc (0 : ℝ) 1 := fun i x =>
    projIcc 0 1 zero_le_one (((K.frame i)⁻¹ • x).height - T i)
  let σ : ι → UpperHalfSpace3 → Icc (0 : ℝ) 1 := fun i x =>
    projIcc 0 1 zero_le_one (((K.frame i)⁻¹ • x).height - T i - 1)
  let P : ι → UpperHalfSpace3 → UpperHalfSpace3 := fun i x =>
    if ((K.frame i)⁻¹ • x).height ≤ T i + 1
    then segmentPoint (F x) (R i (F x)) (τ i x)
    else segmentPoint (R i (F x)) (R i (F₀ x)) (σ i x)
  have hht : ∀ i, Continuous fun x : UpperHalfSpace3 => ((K.frame i)⁻¹ • x).height := fun i =>
    continuous_height.comp (continuous_const_smul _)
  have hP : ∀ i, Continuous (P i) := fun i => by
    have h1 : Continuous fun x => segmentPoint (F x) (R i (F x)) (τ i x) :=
      continuous_segmentPoint_comp hF ((R i).continuous.comp hF)
        (continuous_projIcc.comp ((hht i).sub continuous_const))
    have h2 : Continuous fun x => segmentPoint (R i (F x)) (R i (F₀ x)) (σ i x) :=
      continuous_segmentPoint_comp ((R i).continuous.comp hF) ((R i).continuous.comp h₀)
        (continuous_projIcc.comp (((hht i).sub continuous_const).sub continuous_const))
    refine Continuous.if_le h1 h2 (hht i) continuous_const fun x hx => ?_
    simp [τ, σ, hx, segmentPoint_zero_left, segmentPoint_one_right]
  have hseg : ∀ (δ : Δ) p q (u : Icc (0 : ℝ) 1),
      δ • segmentPoint p q u = segmentPoint (δ • p) (δ • q) u :=
    fun δ p q u => map_segmentPoint δ.1 p q u.2
  have heP : ∀ i m n y, P i (K.translation i m n • y) = φ (K.translation i m n) • P i y := by
    intro i m n y
    simp only [P, τ, σ, K.height_translation_smul, heF, he₀]
    split_ifs <;> rw [hseg] <;> simp only [hR]
  have hPF : ∀ i y, ((K.frame i)⁻¹ • y).height < T i → P i y = F y := fun i y hy => by
    have h1 : ((K.frame i)⁻¹ • y).height ≤ T i + 1 := by linarith
    simp only [P, if_pos h1, τ, projIcc_of_le_left _ (sub_nonpos.2 hy.le), segmentPoint_zero_left]
  obtain ⟨F', hc, he, hcases, hhigh⟩ := K.exists_equivariant_piecewise φ hT hF heF hP heP hPF
  refine ⟨F', hc, he, fun i x hx => ?_, fun x => ?_⟩
  · have h1 : ¬((K.frame i)⁻¹ • x).height ≤ T i + 1 := by linarith
    have h2 : 1 ≤ ((K.frame i)⁻¹ • x).height - T i - 1 := by linarith
    rw [hhigh i x (by linarith [hT i])]
    simp only [P, if_neg h1, σ, projIcc_of_right_le _ h2, segmentPoint_one_right]
  · rcases hcases x with hx | ⟨i, γ, -, hx⟩
    · exact ⟨1, .inl ⟨x, by rw [one_smul, hx]⟩⟩
    refine ⟨φ γ, ?_⟩
    rw [hx, smul_inv_smul]
    by_cases h1 : ((K.frame i)⁻¹ • γ • x).height ≤ T i
    · refine .inl ⟨γ • x, ?_⟩
      have h3 : ((K.frame i)⁻¹ • γ • x).height ≤ T i + 1 := by linarith
      simp only [P, if_pos h3, τ, projIcc_of_le_left _ (sub_nonpos.2 h1), segmentPoint_zero_left]
    refine .inr ⟨i, ?_⟩
    by_cases h2 : ((K.frame i)⁻¹ • γ • x).height ≤ T i + 1
    · simp only [P, if_pos h2]
      exact hlim i _ (lt_of_not_ge h1) _ (τ i _).2
    · simp only [P, if_neg h2]
      exact hRconv i _ _ _ (σ i _).2

end CuspCover

/-- An equivariant map that is `R i ∘ F₀` high in each cusp extends, through the lift `F₀`,
continuously over the cores. The extension is at bounded distance from the identity if the quotient
is compact up to the cusps where it is the identity. -/
theorem exists_extension_cores [Finite ι] {X : Type*} [TopologicalSpace X]
    (hΔ : IsUniformizingGroup Δ X) (φ : Γ →* Δ) (hφ : Function.Surjective φ)
    {F₀ F' : UpperHalfSpace3 → UpperHalfSpace3} (h₀ : IsLocalHomeomorph F₀)
    (he₀ : ∀ (γ : Γ) x, F₀ (γ • x) = φ γ • F₀ x)
    (hfib : ∀ x y, F₀ x = F₀ y → ∃ γ : Γ, γ • x = y) (hdense : Dense (range F₀))
    (hcore : ∀ z ∉ range F₀, ∀ T : ℝ, ∃ (i : ι) (δ : Δ), ∃ V ∈ 𝓝 z,
      V ∩ range F₀ ⊆ (fun x => δ • F₀ x) '' {x | T < ((g i)⁻¹ • x).height})
    (U : Set ι) (hK : ∀ T : ℝ, ∃ K : Set UpperHalfSpace3, IsCompact K ∧ ∀ z, ∃ δ : Δ,
      δ • z ∈ K ∨ ∃ i ∈ U, δ • z ∈ F₀ '' {x | T < ((g i)⁻¹ • x).height})
    (hc : Continuous F') (he : ∀ (γ : Γ) x, F' (γ • x) = φ γ • F' x)
    (R : ι → C(UpperHalfSpace3, UpperHalfSpace3))
    {T : ι → ℝ} (hhigh : ∀ i x, T i < ((g i)⁻¹ • x).height → F' x = R i (F₀ x))
    (hfix : ∀ i ∈ U, ∀ x, T i < ((g i)⁻¹ • x).height → R i (F₀ x) = F₀ x) :
    ∃ G : UpperHalfSpace3 → UpperHalfSpace3, Continuous G ∧ (∃ C, ∀ z, dist (G z) z ≤ C) ∧
      ∀ z, (∃ x, G z = F' x) ∨ ∃ (i : ι) (δ : Δ), G z ∈ (δ • ·) '' range (R i) := by
  let g₀ : UpperHalfSpace3 → UpperHalfSpace3 := fun z => F' (Function.invFun F₀ z)
  have hg₀ : ∀ x, g₀ (F₀ x) = F' x := fun x => by
    obtain ⟨γ, hγ⟩ := hfib _ _ (Function.invFun_eq (f := F₀) ⟨x, rfl⟩).symm
    have h1 : φ γ • F₀ x = F₀ x := by
      rw [← he₀, hγ, Function.invFun_eq (f := F₀) ⟨x, rfl⟩]
    show F' (Function.invFun F₀ (F₀ x)) = F' x
    rw [← hγ, he, hΔ.eq_one_of_smul_eq _ _ h1, one_smul]
  have hopen : IsOpen (range F₀) := h₀.isOpenMap.isOpen_range
  have hon : ContinuousOn g₀ (range F₀) := by
    refine (continuousOn_open_iff hopen).2 fun U hU => ?_
    have : range F₀ ∩ g₀ ⁻¹' U = F₀ '' (F' ⁻¹' U) := by
      ext z
      refine ⟨fun ⟨⟨x, hx⟩, hz⟩ => ⟨x, ?_, hx⟩, ?_⟩
      · rw [mem_preimage, ← hg₀, hx]
        exact hz
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_range_self x, by rwa [mem_preimage, hg₀]⟩
    rw [this]
    exact h₀.isOpenMap _ (hU.preimage hc)
  obtain ⟨T₁, hT₁⟩ := (finite_range T).bddAbove
  have hlimit : ∀ z, z ∉ range F₀ → ∃ (i : ι) (δ : Δ),
      Tendsto g₀ (𝓝[range F₀] z) (𝓝 (δ • R i (δ⁻¹ • z))) := fun z hz => by
    obtain ⟨i, δ, V, hV, hsub⟩ := hcore z hz T₁
    refine ⟨i, δ, Tendsto.congr' ?_ ((((continuous_const_smul δ).comp ((R i).continuous.comp
      (continuous_const_smul δ⁻¹))).tendsto z).mono_left nhdsWithin_le_nhds)⟩
    filter_upwards [inter_mem_nhdsWithin (range F₀) hV] with w hw
    obtain ⟨x, hx, rfl⟩ := hsub ⟨hw.2, hw.1⟩
    obtain ⟨γ, rfl⟩ := hφ δ
    show φ γ • R i ((φ γ)⁻¹ • φ γ • F₀ x) = g₀ (φ γ • F₀ x)
    rw [inv_smul_smul, ← he₀, hg₀, he, hhigh i x ((hT₁ (mem_range_self i)).trans_lt hx)]
  have hextend : ∀ z, ∃ y, Tendsto g₀ (𝓝[range F₀] z) (𝓝 y) := fun z => by
    by_cases hz : z ∈ range F₀
    · exact ⟨_, hon z hz⟩
    · obtain ⟨i, δ, hlim⟩ := hlimit z hz
      exact ⟨_, hlim⟩
  set G := extendFrom (range F₀) g₀
  have hG : Continuous G := continuous_extendFrom hdense hextend
  have hGF : ∀ x, G (F₀ x) = F' x := fun x =>
    (extendFrom_eq (hdense _) (hon _ (mem_range_self x))).trans (hg₀ x)
  have heG : ∀ (δ : Δ) z, G (δ • z) = δ • G z := fun δ => congrFun <| Continuous.ext_on hdense
    (hG.comp (continuous_const_smul δ)) ((continuous_const_smul δ).comp hG) fun z hz => by
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨γ, rfl⟩ := hφ δ
      show G (φ γ • F₀ x) = φ γ • G (F₀ x)
      rw [← he₀, hGF, hGF, he]
  refine ⟨G, hG, ?_, fun z => ?_⟩
  · obtain ⟨K, hKc, hKmeet⟩ := hK T₁
    obtain ⟨C, hC⟩ := (hKc.image (hG.dist continuous_id)).bddAbove
    refine ⟨max C 0, fun z => ?_⟩
    obtain ⟨δ, hδ⟩ := hKmeet z
    have hd : dist (G (δ • z)) (δ • z) = dist (G z) z := by
      rw [heG]
      exact δ.1.dist_eq _ _
    rw [← hd]
    rcases hδ with hz | ⟨i, hi, x, hx, hxz⟩
    · exact le_max_of_le_left (hC ⟨_, hz, rfl⟩)
    · have hx' : T i < ((g i)⁻¹ • x).height := (hT₁ (mem_range_self i)).trans_lt hx
      rw [← hxz, hGF, hhigh i x hx', hfix i hi x hx', dist_self]
      exact le_max_right _ _
  · by_cases hz : z ∈ range F₀
    · obtain ⟨x, rfl⟩ := hz
      exact .inl ⟨x, hGF x⟩
    · obtain ⟨i, δ, hlim⟩ := hlimit z hz
      exact .inr ⟨i, δ, _, mem_range_self _, (extendFrom_eq (hdense z) hlim).symm⟩

/-- The image of a fundamental domain under an equivariant map onto the group of a filling is at
least as large as a fundamental domain of that group, if each cusp can be retracted, equivariantly
for the images of its translations, into sets that modulo that group are arbitrarily small, by maps
that are the identity high in the cusps that the filling keeps. -/
theorem CuspCover.measure_le_of_collapse [Finite ι] (K : CuspCover Γ ι)
    {X : Type*} [TopologicalSpace X] (hΔ : IsUniformizingGroup Δ X)
    (φ : Γ →* Δ) (hφ : Function.Surjective φ)
    {F₀ : UpperHalfSpace3 → UpperHalfSpace3} (h₀ : IsLocalHomeomorph F₀)
    (he₀ : ∀ (γ : Γ) x, F₀ (γ.1 x) = (φ γ).1 (F₀ x))
    (hfib : ∀ x y, F₀ x = F₀ y → ∃ γ : Γ, γ.1 x = y) (hdense : Dense (Set.range F₀))
    (hcore : ∀ z ∉ Set.range F₀, ∀ T : ℝ, ∃ (i : ι) (δ : Δ), ∃ V ∈ 𝓝 z,
      V ∩ Set.range F₀ ⊆ (fun x => δ.1 (F₀ x)) '' {x | T < ((K.frame i)⁻¹ • x).height})
    (U : Set ι) (hK : ∀ T : ℝ, ∃ L : Set UpperHalfSpace3, IsCompact L ∧ ∀ z, ∃ δ : Δ,
      δ.1 z ∈ L ∨ ∃ i ∈ U, δ.1 z ∈ F₀ '' {x | T < ((K.frame i)⁻¹ • x).height})
    {F : UpperHalfSpace3 → UpperHalfSpace3} (hF : Continuous F)
    (heF : ∀ (γ : Γ) x, F (γ.1 x) = (φ γ).1 (F x))
    (hcusp : ∀ i, ∀ ε > (0 : ℝ), ∃ (R : C(UpperHalfSpace3, UpperHalfSpace3))
      (C A : Set UpperHalfSpace3) (T : ℝ), hyperbolicMeasure A ≤ ENNReal.ofReal ε ∧
        (∀ m n y, (φ (K.translation i m n)).1 (R y) = R ((φ (K.translation i m n)).1 y)) ∧
        (∀ x, T < ((K.frame i)⁻¹ • x).height →
          ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (F x) (R (F x)) τ ∈ C) ∧
        (∀ y y', ∀ τ ∈ Icc (0 : ℝ) 1, segmentPoint (R y) (R y') τ ∈ C) ∧
        (∀ y ∈ C, ∃ δ : Δ, δ.1 y ∈ A) ∧
        (i ∈ U → ∀ x, T < ((K.frame i)⁻¹ • x).height → R (F₀ x) = F₀ x))
    {s D : Set UpperHalfSpace3} (hsu : ∀ x, ∃ γ : Γ, γ.1 x ∈ s)
    (hD : IsFundamentalDomain Δ D hyperbolicMeasure) :
    hyperbolicMeasure D ≤ hyperbolicMeasure (F '' s) := by
  have := Fintype.ofFinite ι
  have main : ∀ ε > (0 : ℝ), hyperbolicMeasure D ≤
      hyperbolicMeasure (F '' s) + ∑ _i : ι, ENNReal.ofReal ε := by
    intro ε hε
    choose R C A T₀ hA hR hcollar hconv hCA hfix using fun i => hcusp i ε hε
    obtain ⟨F', hc, he, hhigh, hgood⟩ := K.exists_collapsedMap φ hF heF h₀.continuous he₀ R hR
      hconv (T := fun i => max (T₀ i) (K.height i + 1)) (fun i => lt_max_of_lt_right (lt_add_one _))
      fun i x hx => hcollar i x ((le_max_left _ _).trans_lt hx)
    obtain ⟨G, hG, ⟨B, hB⟩, hGgood⟩ := exists_extension_cores hΔ φ hφ h₀ he₀ hfib hdense hcore
      U hK hc he R hhigh fun i hi x hx =>
        hfix i hi x ((le_max_left (T₀ i) (K.height i + 1)).trans_lt (by linarith))
    have hnear : ∀ (i : ι) (δ : Δ) w, δ • w ∈ C i →
        ∃ δ' : Δ, δ' • w ∈ F '' s ∪ ⋃ i, A i := by
      intro i δ w hw
      obtain ⟨δ', hδ'⟩ := hCA i _ hw
      exact ⟨δ' * δ, .inr (mem_iUnion.2 ⟨i, by rwa [mul_smul]⟩)⟩
    refine le_trans (hΔ.measure_le hD fun w => ?_) ((measure_union_le _ _).trans
      (add_le_add_right ((measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun i _ => hA i)) _))
    obtain ⟨z, rfl⟩ := exists_eq_of_dist_le hG hB w
    rcases hGgood z with ⟨x, hx⟩ | ⟨i, δ, r, ⟨y, rfl⟩, hx⟩
    · rw [hx]
      obtain ⟨δ, ⟨y, hy⟩ | ⟨i, hi⟩⟩ := hgood x
      · obtain ⟨γ, hγ⟩ := hsu y
        exact ⟨φ γ * δ, .inl ⟨γ • y, hγ, by rw [mul_smul, hy]; exact heF γ y⟩⟩
      · exact hnear i δ _ hi
    · refine hnear i δ⁻¹ _ ?_
      have h1 := hconv i y y 0 (left_mem_Icc.2 zero_le_one)
      rwa [segmentPoint_zero_left, ← inv_smul_smul δ (R i y), show δ • R i y = G z from hx] at h1
  have hlim0 : Tendsto (fun ε => hyperbolicMeasure (F '' s) + ∑ _i : ι, ENNReal.ofReal ε)
      (𝓝[>] 0) (𝓝 (hyperbolicMeasure (F '' s))) := by
    have h1 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal tendsto_id).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun (_ : ι) _ => h1)
  exact ge_of_tendsto hlim0 (eventually_nhdsWithin_of_forall main)

end Canon

end
