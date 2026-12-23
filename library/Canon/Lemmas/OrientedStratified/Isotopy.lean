/-
Isotopies of oriented topological manifolds preserve the orientation.
-/
import Canon.Lemmas.SpineCalculus.IsotopyOrientation
import Canon.Lemmas.TQFT.Defect.SignedLift
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Isotopies preserve the orientation

In signed charts an injective continuous map between oriented manifolds is an isomorphism near a
point as soon as it has the right local degree there, and this does not change along an isotopy.

## Main results

* `MaximalAtlas.isIsoAt_iff_hasLocalDegree`: isomorphisms near a point and the local degree.
* `MaximalAtlas.isIsoAt_isotopy`: the maps of an isotopy are isomorphisms.
-/

open Set Filter Topology Metric SignedModel OrientedStratified
open scoped Manifold

noncomputable section

namespace SignedModel

variable {j : ℕ} {σ τ : ℤˣ} {g g' : (Fin j → ℝ) → Fin j → ℝ} {x : Fin j → ℝ}

/-- The local degree belongs to the germ. -/
theorem HasLocalDegree.congr (h : HasLocalDegree σ g x) (hg : g =ᶠ[𝓝 x] g') :
    HasLocalDegree σ g' x := by
  obtain ⟨A, hA, hAg⟩ := h
  exact ⟨A, hA, hAg.congr (hg.mono fun y hy => congrArg A.symm hy)⟩

/-- The inverse of a linear isomorphism has a determinant of the same sign. -/
theorem sign_mul_det_symm_pos {A : (Fin j → ℝ) ≃L[ℝ] (Fin j → ℝ)}
    (hA : 0 < sign σ * (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det) :
    0 < sign σ * (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det := by
  have h1 : (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det *
      (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
      show ((A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) : (Fin j → ℝ) →ₗ[ℝ] _) ∘ₗ
        ((A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) : (Fin j → ℝ) →ₗ[ℝ] _) = LinearMap.id from
        LinearMap.ext fun v => A.apply_symm_apply v, LinearMap.det_id]
  nlinarith [sign_mul_self σ, mul_self_nonneg (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det]

/-- A local inverse has the same local degree. -/
theorem HasLocalDegree.of_leftInverse {k : (Fin j → ℝ) → Fin j → ℝ} (h : HasLocalDegree σ g x)
    (hk : k (g x) = x) (hkc : ∀ᶠ z in 𝓝 (g x), ContinuousAt k z)
    (hgk : ∀ᶠ z in 𝓝 (g x), g (k z) = z) : HasLocalDegree σ k (g x) := by
  obtain ⟨A, hA, hAg⟩ := h
  have ht : Tendsto A (𝓝 (A.symm (g x))) (𝓝 (g x)) := by
    simpa using A.continuous.tendsto (A.symm (g x))
  have h1 : IsOrientationPreservingAt (k ∘ A) ((A.symm ∘ g) x) :=
    hAg.of_leftInverse (by simpa using hk)
      ((ht.eventually hkc).mono fun z hz => hz.comp A.continuous.continuousAt)
      ((ht.eventually hgk).mono fun z hz => by
        simp only [Function.comp_apply, hz, A.symm_apply_apply])
  have h2 := h1.conj A
  rw [Function.comp_apply, A.apply_symm_apply] at h2
  exact ⟨A.symm, sign_mul_det_symm_pos hA, h2.congr (Eventually.of_forall fun z => by simp)⟩

variable {U : Set (Fin j → ℝ)}

/-- The local degree of an injective map is constant near a point. -/
theorem HasLocalDegree.eventually (hU : IsOpen U) (hc : ContinuousOn g U) (hi : InjOn g U)
    (hx : x ∈ U) (h : HasLocalDegree σ g x) : ∀ᶠ y in 𝓝 x, HasLocalDegree σ g y := by
  obtain ⟨A, hA, hAg⟩ := h
  exact (LocalDegree.eventually_isOrientationPreservingAt' hU
    (A.symm.continuous.comp_continuousOn hc) (A.symm.injective.comp_injOn hi) hx hAg).mono
      fun y hy => ⟨A, hA, hy⟩

/-- The local degree is unique. -/
theorem HasLocalDegree.unique (h : HasLocalDegree σ g x) (h' : HasLocalDegree τ g x) : σ = τ := by
  obtain ⟨A, hA, -, ε, hε, φ, ψ, hφ, hψ, hom⟩ := h
  obtain ⟨B, hB, -, ε', hε', φ', ψ', hφ', hψ', hom'⟩ := h'
  obtain ⟨φ, ψ, hφ, hψ, hom⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ hψ hom (min_le_left ε ε')
  obtain ⟨φ', ψ', hφ', hψ', hom'⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ' hψ' hom' (min_le_right ε ε')
  by_contra hne
  have hs : sign σ * sign τ < 0 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
      simp [sign] at hne ⊢
  let L : (Fin j → ℝ) ≃L[ℝ] (Fin j → ℝ) := A.trans B.symm
  have hL : (L : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det < 0 := by
    have h1 : (L : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det =
        (B.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det * (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det :=
      LinearMap.det_comp _ _
    rw [h1]
    nlinarith [mul_pos hA (sign_mul_det_symm_pos hB), sign_mul_self σ, sign_mul_self τ]
  let Λ : C({z : Fin j → ℝ // z ≠ 0}, {z : Fin j → ℝ // z ≠ 0}) :=
    ⟨fun z => ⟨L z, fun h0 => z.2 (L.map_eq_zero_iff.1 h0)⟩, by fun_prop⟩
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg L.hasFDerivAt (x := x) hL
    ⟨L.continuous.continuousAt, _, lt_min hε hε', Λ.comp ψ, ψ', fun y => ?_, hψ', ?_⟩
  · exact (congrArg L (hψ y)).trans (map_sub L _ _)
  · have h1 : Λ.comp φ = φ' := ContinuousMap.ext fun y => Subtype.ext <|
      (congrArg L (hφ y)).trans <| by simp [L, hφ', map_sub]
    exact ((ContinuousMap.Homotopic.refl Λ).comp hom.symm).trans (h1 ▸ hom')

/-- The local degree is constant along a path of injective maps. -/
theorem HasLocalDegree.of_family {K : ℝ → (Fin j → ℝ) → Fin j → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn (fun q : ℝ × (Fin j → ℝ) => K q.1 q.2) (I ×ˢ ball x r))
    (hi : ∀ t ∈ I, InjOn (K t) (ball x r)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (h : HasLocalDegree σ (K s) x) : HasLocalDegree σ (K t) x := by
  obtain ⟨A, hA, hAg⟩ := h
  have hx : x ∈ ball x r := mem_ball_self hr
  let γ : ℝ → ℝ := fun u => (1 - u) * t + u * s
  have hγ : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ I := fun u hu =>
    hI ht hs (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hG : ContinuousOn (fun q : ℝ × (Fin j → ℝ) => A.symm (K (γ q.1) q.2))
      (Icc (0 : ℝ) 1 ×ˢ ball x r) :=
    A.symm.continuous.comp_continuousOn (hc.comp (f := fun q : ℝ × (Fin j → ℝ) => (γ q.1, q.2))
      (by fun_prop) fun q hq => ⟨hγ _ hq.1, hq.2⟩)
  refine ⟨A, hA, SpineCalculus.isOrientationPreservingAt_of_family ?_ hAg hr
    (fun u w => A.symm (K (γ u) w) - A.symm (K (γ u) x)) ?_ (fun w _ => by simp [γ])
    (fun w _ => by simp [γ]) fun u hu w hw h0 => ?_⟩
  · exact A.symm.continuous.continuousAt.comp ((hc.comp
      (f := fun w : Fin j → ℝ => (t, w)) (by fun_prop) fun w hw => ⟨ht, hw⟩).continuousAt
        (ball_mem_nhds x hr))
  · exact hG.sub (hG.comp (f := fun q : ℝ × (Fin j → ℝ) => (q.1, x)) (by fun_prop)
      fun q hq => ⟨hq.1, hx⟩)
  · exact hw.2 (hi _ (hγ u hu) hw.1 hx (A.symm.injective (sub_eq_zero.1 h0)))

/-- An injective continuous map of an open set is a homeomorphism onto an open set. -/
theorem exists_openPartialHomeomorph (hU : IsOpen U) (hc : ContinuousOn g U) (hi : InjOn g U) :
    ∃ L : OpenPartialHomeomorph (Fin j → ℝ) (Fin j → ℝ), L.source = U ∧ ⇑L = g :=
  ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv g U) hc (fun W hW => by
    obtain ⟨W, hW', rfl⟩ := isOpen_induced_iff.1 hW
    refine Eq.subst (motive := IsOpen) (image_domRestrict g U W).symm ?_
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hW'.inter hU)
      (hc.mono inter_subset_right) (hi.mono inter_subset_right)) hU, rfl, rfl⟩

/-- The lift of a homeomorphism of local degree `τ` is a change of coordinates. -/
theorem signedLift_mem_degreeGroupoid_of_hasLocalDegree
    {K : OpenPartialHomeomorph (Fin j → ℝ) (Fin j → ℝ)}
    (hK : ∀ v ∈ K.source, HasLocalDegree τ K v) :
    signedLift τ K ∈ degreeGroupoid (univ : Set (Fin j → ℝ)) := by
  have hs : ∀ q : SignedModel (univ : Set (Fin j → ℝ)), (1 : ℤˣ) * (q.1 * (τ * q.1)) = τ :=
    fun q => by rw [one_mul, mul_left_comm, Int.units_mul_self, mul_one]
  refine ⟨fun p hp => ⟨by simp [KeepsInterior], fun _ => ⟨K,
    isExtendedBy_of_lift (fun _ => signedLift_fst) fun _ => signedLift_snd, ?_⟩⟩,
    fun p hp => ⟨by simp [KeepsInterior], fun _ => ⟨K.symm,
    isExtendedBy_of_lift (fun _ => signedLift_symm_fst) fun _ => signedLift_symm_snd, ?_⟩⟩⟩
  · rw [signedLift_fst, hs]
    exact hK _ (mem_signedLift_source.1 hp)
  · rw [signedLift_symm_fst, hs]
    have hp' := mem_signedLift_target.1 hp
    have h1 := (hK _ (K.map_target hp')).of_leftInverse (k := K.symm) (by rw [K.right_inv hp'])
    rw [K.right_inv hp'] at h1
    refine h1 ?_ ?_
    · filter_upwards [K.open_target.mem_nhds hp'] with z hz
      exact K.symm.continuousAt hz
    · filter_upwards [K.open_target.mem_nhds hp'] with z hz
      exact K.right_inv hz

end SignedModel

namespace MaximalAtlas

variable {j : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {a : MaximalAtlas (degreeGroupoid (fullSpace j)) X}
  {b : MaximalAtlas (degreeGroupoid (fullSpace j)) Y} {f : X → Y} {x : X}

/-- The map `f` read in two signed charts, on the sheet of sign `σ`. -/
def readIn (c : OpenPartialHomeomorph X (SignedModel (fullSpace j)))
    (c' : OpenPartialHomeomorph Y (SignedModel (fullSpace j))) (σ : ℤˣ) (f : X → Y)
    (w : Fin j → ℝ) : Fin j → ℝ :=
  (c' (f (c.symm (σ, ⟨w, trivial⟩)))).2

/-- An isomorphism near `x` has there the local degree that is the product of the signs of the two
charts in which it is read. -/
theorem IsIsoAt.hasLocalDegree (h : a.IsIsoAt b f x)
    {c : OpenPartialHomeomorph X (SignedModel (fullSpace j))} (hc : c ∈ a.charts)
    (hx : x ∈ c.source) {c' : OpenPartialHomeomorph Y (SignedModel (fullSpace j))}
    (hc' : c' ∈ b.charts) (hx' : f x ∈ c'.source) :
    HasLocalDegree ((c x).1 * (c' (f x)).1) (readIn c c' (c x).1 f) (c x).2 := by
  let ι : (Fin j → ℝ) → SignedModel (fullSpace j) := fun w => ((c x).1, ⟨w, trivial⟩)
  have hι : Continuous ι := continuous_const.prodMk (continuous_id.subtype_mk _)
  have hιx : ι (c x).2 = c x := rfl
  obtain ⟨e, he, e', he', hxe, hm, heq⟩ := h
  have hex : e' (f x) = e x := heq hxe
  have h1 := (a.compatible c hc e he).1 (c x) ⟨c.map_source hx, by
    show c.symm (c x) ∈ e.source
    rwa [c.left_inv hx]⟩
  have hce : (c.symm ≫ₕ e) (c x) = e x := congrArg e (c.left_inv hx)
  have h2 := (b.compatible e' he' c' hc').1 (e x) ⟨hex ▸ e'.map_source (hm hxe), by
    show e'.symm (e x) ∈ c'.source
    rwa [← hex, e'.left_inv (hm hxe)]⟩
  obtain ⟨g, hg, hd⟩ := (h1.comp (f' := e'.symm ≫ₕ c') (hce ▸ h2)).2 (by simp [fullSpace])
  have hcx : ((e'.symm ≫ₕ c') ∘ (c.symm ≫ₕ e)) (c x) = c' (f x) := by
    show c' (e'.symm (e (c.symm (c x)))) = _
    rw [c.left_inv hx, ← hex, e'.left_inv (hm hxe)]
  rw [hcx, one_mul, one_mul] at hd
  refine hd.congr ?_
  filter_upwards [hι.continuousAt.eventually (hιx ▸ hg),
    hι.continuousAt.preimage_mem_nhds (c.symm.continuousAt (c.map_source hx)
      |>.preimage_mem_nhds (e.open_source.mem_nhds (by rwa [c.left_inv hx])))] with w hw hw'
  have h3 : e'.symm (e (c.symm (ι w))) = f (c.symm (ι w)) := by
    rw [← show e' (f (c.symm (ι w))) = e (c.symm (ι w)) from heq hw', e'.left_inv (hm hw')]
  refine hw.2.symm.trans ?_
  show ((c' (e'.symm (e (c.symm (ι w))))).2 : Fin j → ℝ) = _
  rw [h3]
  rfl

/-- A map that is continuous and injective near `x` is an isomorphism there exactly when its local
degree is the product of the signs of the two charts in which it is read. -/
theorem isIsoAt_iff_hasLocalDegree {c : OpenPartialHomeomorph X (SignedModel (fullSpace j))}
    (hc : c ∈ a.charts) (hx : x ∈ c.source)
    {c' : OpenPartialHomeomorph Y (SignedModel (fullSpace j))} (hc' : c' ∈ b.charts)
    (hx' : f x ∈ c'.source) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContinuousOn f U)
    (hi : InjOn f U) : a.IsIsoAt b f x ↔
      HasLocalDegree ((c x).1 * (c' (f x)).1) (readIn c c' (c x).1 f) (c x).2 := by
  refine ⟨fun h => h.hasLocalDegree hc hx hc' hx', fun h => ?_⟩
  let ι : (Fin j → ℝ) → SignedModel (fullSpace j) := fun w => ((c x).1, ⟨w, trivial⟩)
  have hι : Continuous ι := continuous_const.prodMk (continuous_id.subtype_mk _)
  let τ := (c' (f x)).1
  let K := readIn c c' (c x).1 f
  have hsh : ∀ s : ℤˣ, IsOpen {q : SignedModel (fullSpace j) | q.1 = s} := fun s =>
    (isOpen_discrete {s}).preimage continuous_fst
  let V : Set X := U ∩ f ⁻¹' (c'.source ∩ c' ⁻¹' {q | q.1 = τ})
  have hV : IsOpen V := hf.isOpen_inter_preimage hU (c'.isOpen_inter_preimage (hsh τ))
  let O : Set (Fin j → ℝ) := ι ⁻¹' (c.target ∩ c.symm ⁻¹' V)
  have hO : IsOpen O := (c.isOpen_inter_preimage_symm hV).preimage hι
  have hxO : ((c x).2 : Fin j → ℝ) ∈ O := ⟨c.map_source hx, by
    show c.symm (c x) ∈ V
    rw [c.left_inv hx]
    exact ⟨hxU, hx', rfl⟩⟩
  have hKc : ContinuousOn K O :=
    (continuous_subtype_val.comp continuous_snd).comp_continuousOn
      (c'.continuousOn.comp (hf.comp (c.continuousOn_symm.comp hι.continuousOn fun w hw => hw.1)
        fun w hw => hw.2.1) fun w hw => hw.2.2.1)
  have hKi : InjOn K O := fun v hv w hw hvw => by
    have h1 : c' (f (c.symm (ι v))) = c' (f (c.symm (ι w))) :=
      Prod.ext (hv.2.2.2.trans hw.2.2.2.symm) (Subtype.ext hvw)
    have h2 := c.symm.injOn hv.1 hw.1 (hi hv.2.1 hw.2.1 (c'.injOn hv.2.2.1 hw.2.2.1 h1))
    exact congrArg (fun q : SignedModel (fullSpace j) => (q.2 : Fin j → ℝ)) h2
  obtain ⟨O', hO', hO'o, hxO'⟩ := _root_.eventually_nhds_iff.1 (h.eventually hO hKc hKi hxO)
  obtain ⟨L, hLs, hL⟩ := exists_openPartialHomeomorph (hO.inter hO'o) (hKc.mono inter_subset_left)
    (hKi.mono inter_subset_left)
  have hmem : signedLift ((c x).1 * τ) L ∈ degreeGroupoid (fullSpace j) :=
    signedLift_mem_degreeGroupoid_of_hasLocalDegree fun v hv => by
      rw [hLs] at hv
      rw [hL]
      exact hO' v hv.2
  have hQ : IsOpen (c.source ∩ c ⁻¹' {q | q.1 = (c x).1}) := c.isOpen_inter_preimage (hsh _)
  refine ⟨_, a.restr_mem (a.trans_mem hc hmem) hQ, c', hc', ?_⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hQ]
  have key : ∀ y ∈ (c ≫ₕ signedLift ((c x).1 * τ) L).source ∩
      (c.source ∩ c ⁻¹' {q | q.1 = (c x).1}), ι (c y).2 = c y ∧ ((c y).2 : Fin j → ℝ) ∈ O := by
    rintro y ⟨hy, hy', hy1⟩
    have h1 : ((c y).2 : Fin j → ℝ) ∈ L.source := mem_signedLift_source.1 hy.2
    rw [hLs] at h1
    exact ⟨Prod.ext hy1.symm rfl, h1.1⟩
  refine ⟨⟨⟨hx, mem_signedLift_source.2 (hLs ▸ ⟨hxO, hxO'⟩)⟩, hx, rfl⟩, fun y hy => ?_,
    fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := key y hy
    have h3 := h2.2.2.1
    rwa [h1, c.left_inv hy.2.1] at h3
  · obtain ⟨h1, h2⟩ := key y hy
    have h3 := h2.2.2.2
    rw [h1, c.left_inv hy.2.1] at h3
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (c' (f y)).1 = (c x).1 * τ * (c y).1
      rw [show (c y).1 = (c x).1 from hy.2.2, mul_right_comm, Int.units_mul_self, one_mul]
      exact h3
    · show ((c' (f y)).2 : Fin j → ℝ) = L (c y).2
      rw [hL]
      show _ = ((c' (f (c.symm (ι (c y).2)))).2 : Fin j → ℝ)
      rw [h1, c.left_inv hy.2.1]

/-- **Isotopies preserve the orientation**: the maps of an isotopy of an oriented manifold are
isomorphisms near all points. -/
theorem isIsoAt_isotopy (a : MaximalAtlas (degreeGroupoid (fullSpace j)) X)
    {T : unitInterval → X → X} (hT : Continuous fun p : unitInterval × X => T p.1 p.2)
    (hi : ∀ s, Function.Injective (T s)) (h0 : ∀ x, T 0 x = x) (s : unitInterval) (x : X) :
    a.IsIsoAt a (T s) x := by
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  let R : ℝ → X → X := fun t => T (P t)
  have hR : Continuous fun p : ℝ × X => R p.1 p.2 :=
    hT.comp ((hP.comp continuous_fst).prodMk continuous_snd)
  have hRt : ∀ t, Continuous (R t) := fun t => hR.comp (Continuous.prodMk_right t)
  obtain ⟨c, hc, hx⟩ := a.exists_mem_source x
  let ι : (Fin j → ℝ) → SignedModel (fullSpace j) := fun w => ((c x).1, ⟨w, trivial⟩)
  have hι : Continuous ι := continuous_const.prodMk (continuous_id.subtype_mk _)
  have hιx : ι (c x).2 = c x := rfl
  -- nearby times are read in the same charts
  have key : ∀ t₀ : ℝ, ∃ r > 0, ∀ t ∈ ball t₀ r, ∀ t' ∈ ball t₀ r,
      a.IsIsoAt a (R t) x → a.IsIsoAt a (R t') x := by
    intro t₀
    obtain ⟨c', hc', hx'⟩ := a.exists_mem_source (R t₀ x)
    have hsh : IsOpen {q : SignedModel (fullSpace j) | q.1 = (c' (R t₀ x)).1} :=
      (isOpen_discrete {(c' (R t₀ x)).1}).preimage continuous_fst
    let F : ℝ × (Fin j → ℝ) → X := fun p => R p.1 (c.symm (ι p.2))
    have hF : ContinuousOn F (univ ×ˢ (ι ⁻¹' c.target)) :=
      hR.comp_continuousOn (continuousOn_fst.prodMk (c.continuousOn_symm.comp
        (hι.comp continuous_snd).continuousOn fun p hp => hp.2))
    have hD := hF.isOpen_inter_preimage (isOpen_univ.prod (c.open_target.preimage hι))
      (c'.isOpen_inter_preimage hsh)
    have hFx : ∀ t, F (t, (c x).2) = R t x := fun t => congrArg (R t) (c.left_inv hx)
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD (t₀, (c x).2)
      ⟨⟨trivial, c.map_source hx⟩, by rw [mem_preimage, hFx]; exact ⟨hx', rfl⟩⟩
    rw [← ball_prod_same] at hrD
    have hp : ((c x).2 : Fin j → ℝ) ∈ ball ((c x).2 : Fin j → ℝ) r := mem_ball_self hr
    have hiff : ∀ t ∈ ball t₀ r, a.IsIsoAt a (R t) x ↔
        HasLocalDegree ((c x).1 * (c' (R t₀ x)).1) (readIn c c' (c x).1 (R t)) (c x).2 := by
      intro t ht
      have h1 := (hrD (mk_mem_prod ht hp)).2
      rw [mem_preimage, hFx] at h1
      rw [isIsoAt_iff_hasLocalDegree hc hx hc' h1.1 isOpen_univ trivial (hRt t).continuousOn
        (hi _).injOn, show (c' (R t x)).1 = _ from h1.2]
    refine ⟨r, hr, fun t ht t' ht' h => (hiff t' ht').2 (HasLocalDegree.of_family
      (K := fun t => readIn c c' (c x).1 (R t)) (convex_ball t₀ r) hr ?_
      (fun u hu v hv w hw he => ?_) ht ht' ((hiff t ht).1 h))⟩
    · exact (continuous_subtype_val.comp continuous_snd).comp_continuousOn (c'.continuousOn.comp
        (hF.mono fun q hq => (hrD hq).1) fun q hq => (hrD hq).2.1)
    · have h1 := hrD (mk_mem_prod hu hv)
      have h2 := hrD (mk_mem_prod hu hw)
      have h3 : c' (F (u, v)) = c' (F (u, w)) :=
        Prod.ext (h1.2.2.trans h2.2.2.symm) (Subtype.ext he)
      have h4 := c.symm.injOn h1.1.2 h2.1.2 (hi _ (c'.injOn h1.2.1 h2.2.1 h3))
      exact congrArg (fun q : SignedModel (fullSpace j) => (q.2 : Fin j → ℝ)) h4
  have hconst : ∀ t : ℝ, a.IsIsoAt a (R t) x := fun t =>
    (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun t => a.IsIsoAt a (R t) x)
      ((IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => by
        obtain ⟨r, hr, h⟩ := key t₀
        filter_upwards [ball_mem_nhds t₀ hr] with t ht
        exact propext ⟨h t ht t₀ (mem_ball_self hr), h t₀ (mem_ball_self hr) t ht⟩) 0 t).mp
      ((isIsoAt_id a x).congr (Eventually.of_forall fun y => by simp [R, P, h0]))
  simpa [R, P] using hconst s

end MaximalAtlas
