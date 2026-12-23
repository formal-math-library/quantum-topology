/-
An ambient isotopy which follows a moving open piece of a manifold near a compact set.
-/
import Canon.Lemmas.Knot.IsotopyFlow
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LevelFamily

/-!
# Following a moving piece of codimension zero

Let `F t`, `t ∈ ℝ`, be a smooth family of injective maps of an open set `U` of interior points of
`M` into the interior of `N`, with bijective differentials, and `K ⊆ U` compact.  A smooth family
of diffeomorphisms of `N`, starting at the identity and fixing the boundary, carries `F 0` near `K`
to `F s`, where `s = smoothTransition t` at the time `t`.

On `ℝ × N` the velocity of the piece is cut off near the track of `K` and added to the time
field; the flow, read at the times `smoothTransition t`, is the family.

## Main results

* `Manifold.exists_supported_family_following`: the family.
* `Manifold.exists_supported_isotopy_eqOn`: a smooth isotopy, cut off outside a compact set.
-/

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [IsManifold J ∞ N] [T2Space N] in
/-- A family with bijective differentials, read as a map of the products with the time, has
bijective differentials; the time component of its differential is the time. -/
theorem bijective_mfderiv_prodMk_fst_uncurry {F : ℝ → M → N} {q : ℝ × M}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) J (uncurry F) q)
    (hd : Bijective (mfderiv I J (F q.1) q.2)) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (fun p => (p.1, uncurry F p)) q) ∧
      ∀ v : ℝ × E, (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J)
        (fun p => (p.1, uncurry F p)) q v : ℝ × E').1 = v.1 := by
  let D : ℝ × E →L[ℝ] E' := mfderiv (𝓘(ℝ, ℝ).prod I) J (uncurry F) q
  let L : E →L[ℝ] E' := mfderiv I J (F q.1) q.2
  have hv : ∀ v : ℝ × E, (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J)
      (fun p => (p.1, uncurry F p)) q v : ℝ × E') = (v.1, D v) := fun v => by
    rw [mfderiv_prodMk mdifferentiableAt_fst hF, mfderiv_fst]
    rfl
  have hD : ∀ w : E, D (0, w) = L w := fun w => by
    refine (mfderiv_prod_eq_add_apply hF).trans ?_
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  have hsplit : ∀ v : ℝ × E, D v = D (v.1, 0) + L v.2 := fun v => by
    rw [← hD, ← map_add]
    congr 1
    simp
  refine ⟨⟨fun (v w : ℝ × E) h => ?_, fun z => ?_⟩, fun v => (congrArg Prod.fst (hv v) :)⟩
  · have h' : ((v.1, D v) : ℝ × E') = (w.1, D w) := (hv v).symm.trans (h.trans (hv w))
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h'
    rw [hsplit v, hsplit w, h1, add_right_inj] at h2
    exact Prod.ext h1 (hd.1 h2)
  · let z' : ℝ × E' := z
    obtain ⟨w, hw⟩ : ∃ w : E, L w = z'.2 - D (z'.1, 0) := hd.2 (z'.2 - D (z'.1, 0))
    refine ⟨(z'.1, w), (hv _).trans (Prod.ext rfl ?_)⟩
    show D (z'.1, w) = z'.2
    rw [hsplit, hw, add_sub_cancel]

/-- **Following a moving piece of codimension zero.**  If the piece `F t` stays in the open set `O`
of interior points of `N`, then a smooth family of diffeomorphisms of `N` which starts at the
identity and moves only a compact part of `O` carries, near the compact set `K`, the piece `F 0` to
the pieces `F s` in turn, for `s` from `0` to `1`. -/
theorem exists_supported_family_following [SigmaCompactSpace N] {F : ℝ → M → N} {U K : Set M}
    {O : Set N} (hU : IsOpen U) (hUint : ∀ x ∈ U, I.IsInteriorPoint x) (hK : IsCompact K)
    (hKU : K ⊆ U) (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ (uncurry F) (univ ×ˢ U))
    (hinj : ∀ t, InjOn (F t) U) (hd : ∀ t, ∀ x ∈ U, Bijective (mfderiv I J (F t) x))
    (hO : IsOpen O) (hOint : O ⊆ J.interior N) (hint : ∀ t, ∀ x ∈ U, F t x ∈ O) :
    ∃ θ : ℝ → N ≃ₘ^∞⟮J, J⟯ N, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × N => θ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × N => (θ q.1).symm q.2) ∧
      (∀ y, θ 0 y = y) ∧ (∃ C ⊆ O, IsCompact C ∧ ∀ t, ∀ y ∉ C, θ t y = y) ∧
      ∀ t, ∀ x ∈ K, ⇑(θ t) ∘ F 0 =ᶠ[𝓝 x] F (Real.smoothTransition t) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · exact ⟨fun _ => Diffeomorph.refl J N ∞, contMDiff_snd, contMDiff_snd, fun _ => rfl,
      ⟨∅, empty_subset _, isCompact_empty, fun _ _ _ => rfl⟩,
      fun _ x hx => absurd hx (notMem_empty x)⟩
  have : Nonempty (ℝ × M) := ⟨(0, x₀)⟩
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  set I₁ := 𝓘(ℝ, ℝ).prod I
  set J₁ := 𝓘(ℝ, ℝ).prod J
  have hUo : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  -- the piece read on the product with the time
  let Ψ : ℝ × M → ℝ × N := fun p => (p.1, uncurry F p)
  have hΨ : ContMDiffOn I₁ J₁ ∞ Ψ (univ ×ˢ U) := contMDiffOn_fst.prodMk hF
  have hΨinj : InjOn Ψ (univ ×ˢ U) := by
    rintro ⟨t, x⟩ hx ⟨s, y⟩ hy he
    obtain rfl : t = s := (congrArg Prod.fst he :)
    exact Prod.ext rfl (hinj t hx.2 hy.2 (congrArg Prod.snd he :))
  have hΨd : ∀ q ∈ (univ : Set ℝ) ×ˢ U, Bijective (mfderiv I₁ J₁ Ψ q) ∧
      ∀ v : ℝ × E, (mfderiv I₁ J₁ Ψ q v : ℝ × E').1 = v.1 := fun q hq =>
    bijective_mfderiv_prodMk_fst_uncurry
      ((hF.contMDiffAt (hUo.mem_nhds hq)).mdifferentiableAt (by simp)) (hd q.1 q.2 hq.2)
  have hloc : ∀ q ∈ (univ : Set ℝ) ×ˢ U, IsLocalDiffeomorphAt I₁ J₁ ∞ Ψ q := fun q hq => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ ?_ (hΨd q hq).1
    · show q ∈ I₁.interior (ℝ × M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hUint q.2 hq.2⟩
    · filter_upwards [hUo.mem_nhds hq] with p hp using hΨ.contMDiffAt (hUo.mem_nhds hp)
  -- the velocity of the piece
  set Ω : Set (ℝ × N) := Ψ '' (univ ×ˢ U)
  have hΩ : IsOpen Ω := isOpen_image_of_forall_isLocalDiffeomorphAt hUo hloc
  let inv : ℝ × N → ℝ × M := invFunOn Ψ (univ ×ˢ U)
  have hinv : ContMDiffOn J₁ I₁ ∞ inv Ω := by
    rintro _ ⟨q, hq, rfl⟩
    exact (isLocalDiffeomorphAt_invFunOn hUo hΨinj hq
      (hloc q hq)).contMDiffAt.contMDiffWithinAt
  let Z : (p : ℝ × N) → TangentSpace J₁ p := fun p =>
    (mfderiv I₁ J₁ Ψ (inv p) ((1 : ℝ), (0 : E)) : ℝ × E')
  have hZ : ContMDiffOn J₁ J₁.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle J₁ (ℝ × N))) Ω := by
    have h1 := hΨ.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hUo.uniqueMDiffOn
    have h2 : ContMDiffOn J₁ J₁.tangent ∞ (fun p => tangentMapWithin I₁ J₁ Ψ (univ ×ˢ U)
        (⟨inv p, ((1 : ℝ), (0 : E))⟩ : TangentBundle I₁ (ℝ × M))) Ω :=
      h1.comp ((contMDiff_timeField (I := I)).comp_contMDiffOn hinv) fun p hp => invFunOn_mem hp
    refine h2.congr fun p hp => ?_
    have e1 : Ψ (inv p) = p := invFunOn_eq hp
    rw [tangentMapWithin, mfderivWithin_of_isOpen hUo (invFunOn_mem hp)]
    exact congrArg (fun y : ℝ × N => (⟨y, Z p⟩ : TangentBundle J₁ (ℝ × N))) e1.symm
  have hZ1 : ∀ p ∈ Ω, (Z p : ℝ × E').1 = 1 := fun p hp =>
    (hΨd _ (invFunOn_mem hp)).2 ((1 : ℝ), (0 : E))
  -- the track and the cut-offs
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  set G : Set (ℝ × N) := Ψ '' (Icc (-1 : ℝ) 2 ×ˢ K')
  have hG : IsCompact G := (isCompact_Icc.prod hK').image_of_continuousOn
    (hΨ.continuousOn.mono (prod_mono (subset_univ _) hK'U))
  have hΩ' : IsOpen (Ω ∩ Ioo (-3 : ℝ) 4 ×ˢ O) := hΩ.inter (isOpen_Ioo.prod hO)
  obtain ⟨B, hB, hGB, hBΩ⟩ := exists_compact_between hG hΩ' (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨mem_image_of_mem Ψ ⟨mem_univ _, hK'U hq.2⟩,
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hint q.1 q.2 (hK'U hq.2)⟩)
  set K₀ : Set N := Prod.snd '' B
  have hK₀ : IsCompact K₀ := hB.image continuous_snd
  obtain ⟨K₁, hK₁, hK₀K₁, hK₁O⟩ := exists_compact_between hK₀ hO
    (by rintro _ ⟨p, hp, rfl⟩; exact (hBΩ hp).2.2)
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J₁ (n := (⊤ : ℕ∞))
    hG.isClosed hGB
  obtain ⟨η, hη1, hη0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J (n := (⊤ : ℕ∞))
    hK₀.isClosed hK₀K₁
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := IsotopyFlow.exists_contDiff_cutoff
  let T : (p : ℝ × N) → TangentSpace J₁ p := fun _ => ((1 : ℝ), (0 : E'))
  let V : (p : ℝ × N) → TangentSpace J₁ p := fun p =>
    (χ p.1 * η p.2) • T p + ρ p • (Z p - T p)
  have hTs : ContMDiff J₁ J₁.tangent ∞ (fun p => (⟨p, T p⟩ : TangentBundle J₁ (ℝ × N))) :=
    contMDiff_timeField
  have ha : ContMDiff J₁ 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => χ p.1 * η p.2 :=
    (hχ.contMDiff.comp contMDiff_fst).mul (η.contMDiff.comp contMDiff_snd)
  have haT := ha.smul_section hTs
  have hV : ContMDiff J₁ J₁.tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle J₁ (ℝ × N))) := by
    intro p
    by_cases hp : p ∈ Ω
    · exact ((haT.contMDiffOn (s := Ω)).add_section
        ((ρ.contMDiff.contMDiffOn (s := Ω)).smul_section
          (hZ.sub_section (hTs.contMDiffOn (s := Ω))))).contMDiffAt (hΩ.mem_nhds hp)
    · refine (haT p).congr_of_eventuallyEq ?_
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun h => hp (hBΩ h).1] with y hy
      refine congrArg (fun v => (⟨y, v⟩ : TangentBundle J₁ (ℝ × N))) ?_
      show (χ y.1 * η y.2) • T y + ρ y • (Z y - T y) = (χ y.1 * η y.2) • T y
      rw [hρ0 y hy, zero_smul, add_zero]
  have hV1 : ∀ p : ℝ × N, (V p : ℝ × E').1 = χ p.1 * η p.2 := fun p => by
    show χ p.1 * η p.2 * 1 + ρ p * ((Z p : ℝ × E').1 - 1) = _
    by_cases hp : p ∈ B
    · rw [hZ1 p (hBΩ hp).1]
      ring
    · rw [hρ0 p hp]
      ring
  have hV2 : ∀ p : ℝ × N, p.2 ∉ K₀ → (V p : ℝ × E').2 = 0 := fun p hp => by
    show (χ p.1 * η p.2) • (0 : E') + ρ p • ((Z p : ℝ × E').2 - 0) = 0
    rw [hρ0 p fun h => hp (mem_image_of_mem _ h), zero_smul, smul_zero, add_zero]
  have hV0 : ∀ p, p ∉ Icc (-3 : ℝ) 4 ×ˢ K₁ → V p = 0 := fun p hp => by
    have h1 : ρ p = 0 := hρ0 p fun h => hp ⟨⟨(hBΩ h).2.1.1.le, (hBΩ h).2.1.2.le⟩,
      interior_subset (hK₀K₁ (mem_image_of_mem _ h))⟩
    have h2 : χ p.1 * η p.2 = 0 := by
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · rw [hχ0 _ fun h => hp ⟨by linarith [h.1], by linarith [h.2]⟩, zero_mul]
      · rw [hη0 _ hp, mul_zero]
    simp only [V, h1, h2, zero_smul, add_zero]
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, hΘu⟩ := exists_contMDiff_flow hV
    (K := Icc (-3 : ℝ) 4 ×ˢ K₁) (isCompact_Icc.prod hK₁)
    (fun p hp => by
      show p ∈ J₁.interior (ℝ × N)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hOint (hK₁O hp.2)⟩) hV0
  -- points outside `K₀` stay, the others move at unit speed in time
  have hstay : ∀ p : ℝ × N, p.2 ∉ K₀ → ∀ r, (Θ r p).2 = p.2 := fun p hp r => by
    have := snd_eq_of_isMIntegralCurve hK₀.isClosed hV2 (hΘc p) (t₀ := 0)
      (by simpa [hΘ0] using hp) r
    simpa [hΘ0] using this
  have hkeep : ∀ p : ℝ × N, p.2 ∈ K₀ → ∀ r, (Θ r p).2 ∈ K₀ := fun p hp r => by
    by_contra h
    have := snd_eq_of_isMIntegralCurve hK₀.isClosed hV2 (hΘc p) (t₀ := r) h 0
    simp only [hΘ0] at this
    exact h (this ▸ hp)
  have hfst : ∀ p : ℝ × N, p.2 ∈ K₀ → ∀ r, p.1 ∈ Ioo (-1 : ℝ) 2 → p.1 + r ∈ Ioo (-1 : ℝ) 2 →
      (Θ r p).1 = p.1 + r := by
    intro p hp r h0 hr
    have hu : ∀ t, HasDerivAt (fun t => (Θ t p).1) (χ ((Θ t p).1)) t := fun t => by
      have h := IsotopyFlow.hasDerivAt_fst_of_isMIntegralCurve (hΘc p) t
      rwa [hV1, show η (Θ t p).2 = 1 from hη1.self_of_nhdsSet _ (hkeep p hp t), mul_one] at h
    have := IsotopyFlow.eq_add_of_hasDerivAt_cutoff hχ hχ1 hχ0 hu (t := r)
      (by simpa [hΘ0] using h0) (by simpa [hΘ0] using hr)
    simpa [hΘ0] using this
  have hτ : ∀ t, Real.smoothTransition t ∈ Ioo (-1 : ℝ) 2 := fun t =>
    ⟨by linarith [Real.smoothTransition.nonneg t], by linarith [Real.smoothTransition.le_one t]⟩
  have hinv' : ∀ r ∈ Ioo (-1 : ℝ) 2, ∀ y,
      (Θ (-r) (r, (Θ r (0, y)).2)).2 = y ∧ (Θ r (0, (Θ (-r) (r, y)).2)).2 = y := by
    intro r hr y
    by_cases hy : y ∈ K₀
    · have h1 : Θ r (0, y) = (r, (Θ r (0, y)).2) :=
        Prod.ext (by simpa using hfst (0, y) hy r (by norm_num) (by simpa using hr)) rfl
      have h2 : Θ (-r) (r, y) = (0, (Θ (-r) (r, y)).2) :=
        Prod.ext (by simpa using hfst (r, y) hy (-r) hr (by norm_num)) rfl
      constructor
      · rw [← h1, ← hΘadd, neg_add_cancel, hΘ0]
      · rw [← h2, ← hΘadd, add_neg_cancel, hΘ0]
    · constructor
      · rw [hstay (0, y) hy r, hstay (r, y) hy (-r)]
      · rw [hstay (r, y) hy (-r), hstay (0, y) hy r]
  let θ : ℝ → N ≃ₘ^∞⟮J, J⟯ N := fun t =>
    { toFun := fun y => (Θ (Real.smoothTransition t) (0, y)).2
      invFun := fun y => (Θ (-Real.smoothTransition t) (Real.smoothTransition t, y)).2
      left_inv := fun y => (hinv' _ (hτ t) y).1
      right_inv := fun y => (hinv' _ (hτ t) y).2
      contMDiff_toFun := contMDiff_snd.comp
        (hΘ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)))
      contMDiff_invFun := contMDiff_snd.comp
        (hΘ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))) }
  have hτs : ContMDiff J₁ 𝓘(ℝ, ℝ) ∞ fun q : ℝ × N => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  refine ⟨θ, contMDiff_snd.comp (hΘ.comp (hτs.prodMk (contMDiff_const.prodMk contMDiff_snd))),
    contMDiff_snd.comp (hΘ.comp ((contDiff_neg.contMDiff.comp hτs).prodMk
      (hτs.prodMk contMDiff_snd))), fun y => ?_,
    ⟨K₀, hK₀K₁.trans (interior_subset.trans hK₁O), hK₀, fun t y hy => hstay (0, y) hy _⟩,
    fun t x hx => ?_⟩
  · show (Θ (Real.smoothTransition 0) (0, y)).2 = y
    rw [Real.smoothTransition.zero, hΘ0]
  -- the moving points are orbits
  filter_upwards [isOpen_interior.mem_nhds (hKK' hx)] with z hz
  have hzU : z ∈ U := hK'U (interior_subset hz)
  let γ : ℝ → ℝ × N := fun s => Ψ (s, z)
  have hγ : IsMIntegralCurveOn γ V (Ioo (-1 : ℝ) 2) := by
    intro s hs
    have hq : (s, z) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _, hzU⟩
    have hVZ : V (γ s) = Z (γ s) := by
      have hsG : γ s ∈ G := mem_image_of_mem Ψ ⟨⟨hs.1.le, hs.2.le⟩, interior_subset hz⟩
      have hsK : (γ s).2 ∈ K₀ := mem_image_of_mem _ (interior_subset (hGB hsG))
      show (χ s * η (γ s).2) • T (γ s) + ρ (γ s) • (Z (γ s) - T (γ s)) = Z (γ s)
      rw [hρ1.self_of_nhdsSet _ hsG, hχ1 s ⟨hs.1.le, hs.2.le⟩, hη1.self_of_nhdsSet _ hsK, one_mul,
        one_smul, one_smul, add_sub_cancel]
    have h := ((hΨ.contMDiffAt (hUo.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) z s))
    refine (h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
    rw [hVZ]
    show mfderiv I₁ J₁ Ψ (s, z) ((1 : ℝ), (0 : E)) =
      (1 : ℝ) • (mfderiv I₁ J₁ Ψ (inv (Ψ (s, z))) ((1 : ℝ), (0 : E)) : ℝ × E')
    rw [show inv (Ψ (s, z)) = (s, z) from hΨinj.leftInvOn_invFunOn hq, one_smul]
  exact (congrArg Prod.snd (hΘu γ (-1) 2 (by norm_num) hγ _ (hτ t))).symm

/-- Following a moving piece of codimension zero by diffeomorphisms that fix the boundary. -/
theorem exists_diffeomorph_family_following [SigmaCompactSpace N] {F : ℝ → M → N} {U K : Set M}
    (hU : IsOpen U) (hUint : ∀ x ∈ U, I.IsInteriorPoint x) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ (uncurry F) (univ ×ˢ U))
    (hinj : ∀ t, InjOn (F t) U) (hd : ∀ t, ∀ x ∈ U, Bijective (mfderiv I J (F t) x))
    (hint : ∀ t, ∀ x ∈ U, J.IsInteriorPoint (F t x)) :
    ∃ θ : ℝ → N ≃ₘ^∞⟮J, J⟯ N, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × N => θ q.1 q.2) ∧
      (∀ y, θ 0 y = y) ∧ (∀ t, ∀ y ∈ J.boundary N, θ t y = y) ∧
      ∀ x ∈ K, ⇑(θ 1) ∘ F 0 =ᶠ[𝓝 x] F 1 := by
  obtain ⟨θ, h1, -, h2, ⟨C, hC, -, h3⟩, h4⟩ := exists_supported_family_following hU hUint hK hKU hF
    hinj hd (J.isOpen_interior (n := ∞) (by simp)) subset_rfl hint
  refine ⟨θ, h1, h2, fun t y hy => h3 t y fun h =>
    (J.isInteriorPoint_iff_not_isBoundaryPoint y).1 (hC h) hy, fun x hx => ?_⟩
  simpa using h4 1 x hx

/-- **Cutting off an isotopy.**  On a compact set a smooth isotopy of a manifold without boundary
ends like one that moves only a compact set. -/
theorem exists_supported_isotopy_eqOn [SigmaCompactSpace N] [BoundarylessManifold J N]
    {F : ℝ → N ≃ₜ N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × N => F q.1 q.2)
    (hF' : ∀ t, ContMDiff J J ∞ (F t).symm) (hF0 : F 0 = 1) {K : Set N} (hK : IsCompact K) :
    ∃ θ : ℝ → N ≃ₘ^∞⟮J, J⟯ N, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × N => θ q.1 q.2) ∧
      (∀ y, θ 0 y = y) ∧ (∃ C, IsCompact C ∧ ∀ t, ∀ y ∉ C, θ t y = y) ∧ EqOn (θ 1) (F 1) K := by
  let φ : ℝ → N ≃ₘ^∞⟮J, J⟯ N := fun t =>
    ⟨(F t).toEquiv, hF.comp (contMDiff_const.prodMk contMDiff_id), hF' t⟩
  obtain ⟨θ, h1, -, h2, ⟨C, -, hC, h3⟩, h4⟩ := exists_supported_family_following (I := J) (J := J)
    (F := fun t => F t) isOpen_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hK
    (subset_univ K) hF.contMDiffOn (fun t => (F t).injective.injOn)
    (fun t x _ => ((φ t).mfderivToContinuousLinearEquiv (by simp) x).bijective) isOpen_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun _ _ _ => mem_univ _
  refine ⟨θ, h1, h2, ⟨C, hC, h3⟩, fun x hx => ?_⟩
  have h := (h4 1 x hx).self_of_nhds
  rwa [hF0, Real.smoothTransition.one] at h

end Manifold
