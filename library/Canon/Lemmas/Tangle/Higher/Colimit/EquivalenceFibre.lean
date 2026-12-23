import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Tangle.Higher.VerticalFibre

/-!
# The fibres of a family of embedded bordisms

A submanifold of a product that projects submersively to a hyperplane of the second factor has
submanifolds as its slices, whose tangent spaces are the vectors of its tangent spaces that the
projection kills.  So the fibres of a simplex of embedded bordisms are submanifolds and their
tangent spaces are the vertical tangent planes.

## Main results

* `HigherTangle.Bridge.exists_isLocalEquation_slice`: the local equations of slices.
* `HigherTangle.Bridge.exists_isLocalEquation_fibre`,
  `HigherTangle.Bridge.tangentSpace_fibre_bord`: the fibres of families of bordisms.
-/

open Filter Topology Function
open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord

section Slice

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The local equations of a slice.** -/
theorem exists_isLocalEquation_slice {S : Set (V × W)} {x : V × W} (hx : x ∈ S) {c : ℕ}
    {F : V × W → Fin c → ℝ} (hF : IsLocalEquation S x F) (W₀ : Submodule ℝ W) {e₀ : W}
    (he₀ : e₀ ∉ W₀) (hW : ∀ w : W, ∃ μ : ℝ, w + μ • e₀ ∈ W₀)
    (hS : ∀ y ∈ S, y.2 - x.2 ∈ W₀) (hT : ∀ e, fderiv ℝ F x e = 0 → e.2 ∈ W₀)
    (hsub : ∀ w ∈ W₀, ∃ e, fderiv ℝ F x e = 0 ∧ e.2 = w) :
    ∃ (c' : ℕ) (F' : V → Fin c' → ℝ), IsLocalEquation {v | (v, x.2) ∈ S} x.1 F' ∧
      ∀ v, fderiv ℝ F' x.1 v = 0 ↔ fderiv ℝ F x (v, 0) = 0 := by
  obtain ⟨hFs, hFsur, U, hU, hxU, hSU⟩ := hF
  have hx0 : F x = 0 := ((Set.ext_iff.1 hSU x).1 ⟨hx, hxU⟩).1
  set L := fderiv ℝ F x with hL
  have huniq : ∀ μ : ℝ, μ • e₀ ∈ W₀ → μ = 0 := fun μ hμ => by
    by_contra h
    exact he₀ (by simpa [h] using W₀.smul_mem μ⁻¹ hμ)
  -- a right inverse of the derivative with values in `V × ℝ e₀`
  let j : V × ℝ →ₗ[ℝ] V × W := LinearMap.prodMap LinearMap.id (LinearMap.toSpanSingleton ℝ W e₀)
  have hjsur : LinearMap.range ((L : V × W →ₗ[ℝ] Fin c → ℝ) ∘ₗ j) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨e, rfl⟩ := hFsur y
    obtain ⟨μ, hμ⟩ := hW e.2
    obtain ⟨t, ht, ht2⟩ := hsub _ hμ
    refine ⟨(e.1 - t.1, -μ), ?_⟩
    change L (e.1 - t.1, (-μ) • e₀) = _
    have : ((e.1 - t.1, (-μ) • e₀) : V × W) = e - t := by
      refine Prod.ext rfl ?_
      rw [Prod.snd_sub, ht2, neg_smul]
      abel_nf
    rw [this, map_sub, ht, sub_zero]
  obtain ⟨r₀, hr₀⟩ := ((L : V × W →ₗ[ℝ] Fin c → ℝ) ∘ₗ j).exists_rightInverse_of_surjective hjsur
  let r : (Fin c → ℝ) →L[ℝ] V × W := LinearMap.toContinuousLinearMap (j ∘ₗ r₀)
  have hr : ∀ y, L (r y) = y := fun y => LinearMap.congr_fun hr₀ y
  have hr2 : ∀ y, (r y).2 = (r₀ y).2 • e₀ := fun _ => rfl
  -- the straightening map
  let q : V × W → V × W := fun e => e + r (F e - L (e - x))
  have hq : ContDiff ℝ ∞ q := contDiff_id.add
    (r.contDiff.comp (hFs.sub (L.contDiff.comp (contDiff_id.sub contDiff_const))))
  have hqx : q x = x := by simp [q, hx0]
  have hLq : ∀ e, L (q e - x) = F e := fun e => by
    have h1 : q e - x = (e - x) + r (F e - L (e - x)) := by
      simp only [q]
      abel
    rw [h1, map_add, hr]
    abel
  have hdq : ∀ v, fderiv ℝ q x v = v := fun v => by
    have h1 : HasFDerivAt q (ContinuousLinearMap.id ℝ (V × W) +
        r.comp (L - L.comp (ContinuousLinearMap.id ℝ (V × W)))) x :=
      (hasFDerivAt_id x).add (r.hasFDerivAt.comp x
        (((hFs.differentiable (by simp)) x).hasFDerivAt.sub
          (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))))
    rw [h1.fderiv]
    simp
  obtain ⟨τ, hτ, hτq, hqτ⟩ := exists_smooth_localInverse hq hdq
  rw [hqx] at hqτ
  have hτx : τ x = x := by simpa [hqx] using hτq.self_of_nhds
  have hdτ : ∀ v, fderiv ℝ τ x v = v := fun v => by
    have h1 := ((hτ.differentiable (by simp)) (q x)).hasFDerivAt.comp x
      ((hq.differentiable (by simp)) x).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hτq)
    have h3 := DFunLike.congr_fun h2 v
    rwa [ContinuousLinearMap.comp_apply, hdq, hqx] at h3
  -- the parametrisation of the slice
  let K : Submodule ℝ V := LinearMap.ker ((L : V × W →ₗ[ℝ] Fin c → ℝ) ∘ₗ LinearMap.inl ℝ V W)
  let ι : K →L[ℝ] V × W := (ContinuousLinearMap.inl ℝ V W).comp K.subtypeL
  have hι : ∀ t : K, L (ι t) = 0 := fun t => t.2
  let Φ : K → V := fun t => (τ (x + ι t)).1
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.comp (hτ.comp (contDiff_const.add ι.contDiff))
  have hΦ0 : Φ 0 = x.1 := by simp [Φ, hτx]
  have hdΦ : ∀ t, fderiv ℝ Φ 0 t = (t : V) := fun t => by
    have h1 : HasFDerivAt (fun t : K => x + ι t) ι 0 := ι.hasFDerivAt.const_add x
    have h2 : HasFDerivAt τ (fderiv ℝ τ x) (x + ι 0) := by
      simpa using ((hτ.differentiable (by simp)) x).hasFDerivAt
    have h3 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ V W).comp ((fderiv ℝ τ x).comp ι)) 0 :=
      (ContinuousLinearMap.fst ℝ V W).hasFDerivAt.comp (0 : K) (h2.comp (0 : K) h1)
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdτ]
    rfl
  have hinj : Injective (fderiv ℝ Φ 0) := fun a b hab => Subtype.ext (by simpa [hdΦ] using hab)
  have hG : IsLocalEquation (Set.univ : Set K) (0 : K) (fun _ => (0 : Fin 0 → ℝ)) :=
    ⟨contDiff_const, fun y => ⟨0, Subsingleton.elim _ _⟩, Set.univ, isOpen_univ, trivial, by simp⟩
  have hline : Tendsto (fun t : K => x + ι t) (𝓝 0) (𝓝 x) :=
    ((continuous_const.add ι.continuous).tendsto' _ _ (by simp))
  have hτU : ∀ᶠ z in 𝓝 x, τ z ∈ U :=
    hτ.continuous.continuousAt.preimage_mem_nhds (by rw [hτx]; exact hU.mem_nhds hxU)
  have h1 : ∀ᶠ t in 𝓝 (0 : K), t ∈ (Set.univ : Set K) → Φ t ∈ {v | (v, x.2) ∈ S} := by
    filter_upwards [hline.eventually (hτU.and hqτ)] with t ⟨htU, htq⟩ _
    have hF0 : F (τ (x + ι t)) = 0 := by
      rw [← hLq, htq, add_sub_cancel_left, hι]
    have hmem : τ (x + ι t) ∈ S := ((Set.ext_iff.1 hSU _).2 ⟨hF0, htU⟩).1
    set e := τ (x + ι t)
    have h4 : e.2 - x.2 = (-(r₀ (F e - L (e - x))).2) • e₀ := by
      have := congrArg Prod.snd htq
      simp only [q, Prod.snd_add, hr2] at this
      rw [show (ι t).2 = 0 from rfl, add_zero] at this
      rw [neg_smul, ← this]
      abel
    have h5 := huniq _ (h4 ▸ hS e hmem)
    rw [h5, zero_smul, sub_eq_zero] at h4
    change (e.1, x.2) ∈ S
    rw [← h4]
    exact hmem
  have h2 : ∀ Z ∈ 𝓝 (0 : K), ∀ᶠ v in 𝓝 (Φ 0), v ∈ {v | (v, x.2) ∈ S} →
      v ∈ Φ '' (Set.univ ∩ Z) := by
    intro Z hZ
    rw [hΦ0]
    obtain ⟨Z', hZ', hZ'Z⟩ : ∃ Z' ∈ 𝓝 (0 : V), ∀ t : K, (t : V) ∈ Z' → t ∈ Z := by
      rw [nhds_subtype_eq_comap] at hZ
      obtain ⟨Z', hZ', h⟩ := Filter.mem_comap.1 hZ
      exact ⟨Z', hZ', fun t ht => h ht⟩
    have hev : ∀ᶠ v in 𝓝 x.1, ((v, x.2) : V × W) ∈ U ∧ τ (q (v, x.2)) = (v, x.2) ∧
        (q (v, x.2) - x).1 ∈ Z' := by
      have hpair : Tendsto (fun v : V => ((v, x.2) : V × W)) (𝓝 x.1) (𝓝 x) :=
        (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
      have h3 : ∀ᶠ e in 𝓝 x, (q e - x).1 ∈ Z' :=
        ((continuous_fst.comp (hq.continuous.sub continuous_const)).tendsto' x 0
          (by simp [hqx])).eventually hZ'
      exact hpair.eventually ((hU.eventually_mem hxU).and (hτq.and h3))
    filter_upwards [hev] with v ⟨hvU, hvτ, hvZ⟩ hvS
    have hF0 : F (v, x.2) = 0 := ((Set.ext_iff.1 hSU _).1 ⟨hvS, hvU⟩).1
    set t' := q (v, x.2) - x with ht'
    have hLt : L t' = 0 := (hLq _).trans hF0
    have ht2 : t'.2 = (r₀ (F (v, x.2) - L ((v, x.2) - x))).2 • e₀ := by
      rw [ht', show q (v, x.2) - x = ((v, x.2) - x) + r (F (v, x.2) - L ((v, x.2) - x)) by
        simp only [q]; abel, Prod.snd_add, hr2]
      simp
    have h6 := huniq _ (ht2 ▸ hT _ hLt)
    have h7 : t'.2 = 0 := by rw [ht2, h6, zero_smul]
    have hKt : t'.1 ∈ K := by
      change L (t'.1, 0) = 0
      rw [← h7]
      exact hLt
    refine ⟨⟨t'.1, hKt⟩, ⟨trivial, hZ'Z _ hvZ⟩, ?_⟩
    have h8 : x + ι ⟨t'.1, hKt⟩ = q (v, x.2) := by
      have : ι ⟨t'.1, hKt⟩ = t' := Prod.ext rfl h7.symm
      rw [this, ht', add_sub_cancel]
    change (τ (x + ι ⟨t'.1, hKt⟩)).1 = v
    rw [h8, hvτ]
  obtain ⟨c', F', -, hF', hker⟩ := hG.exists_image hΦ hinj h1 h2
  rw [hΦ0] at hF' hker
  refine ⟨c', F', hF', fun v => (hker v).trans ⟨?_, fun hv => ⟨⟨v, hv⟩, by simp, hdΦ _⟩⟩⟩
  rintro ⟨t, -, rfl⟩
  rw [hdΦ]
  exact t.2

end Slice

variable {n d l : ℕ} {K : Fin d → ℕ} (B : PBordSimplex 0 n d K l)

/-- A fibre of a family of embedded bordisms has a local equation at each point, whose derivative
kills exactly the vertical tangent vectors. -/
theorem exists_isLocalEquation_fibre {x : Total 0 d l} (hx : x ∈ B.M) :
    ∃ (c : ℕ) (F : EuclideanSpace ℝ (Fin 0 ⊕ Fin d) → Fin c → ℝ),
      IsLocalEquation (fibre B.M x.2.2) (euclid 0 d (x.1, x.2.1)) F ∧
        ∀ w, fderiv ℝ F (euclid 0 d (x.1, x.2.1)) w = 0 ↔ w ∈ verticalPlane B.M x := by
  obtain ⟨-, c, F, -, hF, -, hFT⟩ := B.submersion x hx
  let ψ : EuclideanSpace ℝ (Fin 0 ⊕ Fin d) × (Fin (l + 1) → ℝ) →L[ℝ] Ambient 0 d l :=
    ((ContinuousLinearMap.fst ℝ (Fin 0 → ℝ) (Fin d → ℝ)).comp
        (((euclid 0 d).symm : _ →L[ℝ] _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      (((ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin d → ℝ)).comp
        (((euclid 0 d).symm : _ →L[ℝ] _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
          (ContinuousLinearMap.snd ℝ _ _))
  let ψ' : Ambient 0 d l → EuclideanSpace ℝ (Fin 0 ⊕ Fin d) × (Fin (l + 1) → ℝ) :=
    fun e => (euclid 0 d (e.1, e.2.1), e.2.2)
  have hψ : ∀ e, ψ (ψ' e) = e := fun e => by simp [ψ, ψ']
  let z := ψ' x.toAmbient
  have hz : ψ z = x.toAmbient := hψ _
  have hS : z ∈ ψ ⁻¹' (Total.toAmbient '' B.M) := by
    rw [Set.mem_preimage, hz]
    exact ⟨x, hx, rfl⟩
  have hF' : IsLocalEquation (ψ ⁻¹' (Total.toAmbient '' B.M)) z (F ∘ ψ) := by
    refine IsLocalEquation.comp_contDiff ψ.contDiff (hz.symm ▸ hF) fun y => ?_
    obtain ⟨e, he⟩ := hF.2.1 y
    exact ⟨ψ' e, by rw [ψ.fderiv]; exact (congrArg _ (hψ e)).trans he⟩
  have hd : ∀ e, fderiv ℝ (F ∘ ψ) z e = fderiv ℝ F x.toAmbient (ψ e) := fun e => by
    rw [fderiv_comp z (hF.1.differentiable (by simp) _) ψ.differentiableAt, ψ.fderiv,
      ContinuousLinearMap.comp_apply, hz]
  have he₀ : (Pi.single 0 1 : Fin (l + 1) → ℝ) ∉ simplexDirection l := by
    simp [mem_simplexDirection]
  have hxM : x.toAmbient ∈ Total.toAmbient '' B.M := ⟨x, hx, rfl⟩
  obtain ⟨c', F', hF'', hker⟩ := exists_isLocalEquation_slice hS hF' (simplexDirection l) he₀
    (fun w => ⟨-∑ i, w i, by simp [mem_simplexDirection, Finset.sum_add_distrib,
      ← Finset.mul_sum]⟩)
    (fun y hy => by
      obtain ⟨p, -, hp⟩ := hy
      have h2 : p.2.2.1 = y.2 := congrArg (fun e => e.2.2) hp
      rw [mem_simplexDirection, ← h2]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, ExtSimplex.sum_eq_one]
      change (1 : ℝ) - ∑ i, x.2.2.1 i = 0
      rw [ExtSimplex.sum_eq_one]
      exact sub_self 1)
    (fun e he => by
      rw [hd] at he
      obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve hxM he
      have hconst : (fun t => Ambient.simplexSum 0 d l (γ t)) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => fun _ => 1 := by
        filter_upwards [hM] with t ht
        obtain ⟨y, -, hy⟩ := ht
        have : γ t ∈ Set.range (Total.toAmbient : Total 0 d l → Ambient 0 d l) := ⟨y, hy⟩
        rwa [Total.range_toAmbient] at this
      exact (Ambient.simplexSum_eq_zero_iff (ψ e)).1
        (((Ambient.simplexSum 0 d l).hasFDerivAt.comp_hasDerivAt 0 hγ).unique
          ((hasDerivAt_const (0 : ℝ) (fun _ : Fin 1 => (1 : ℝ))).congr_of_eventuallyEq hconst)))
    fun w hw => by
      obtain ⟨e, he, hew⟩ := hFT w hw
      exact ⟨ψ' e, by rw [hd, hψ, he], hew⟩
  refine ⟨c', F', ?_, fun w => ?_⟩
  · convert! hF'' using 1
    ext v
    change (fun i => v (Sum.inl i), fun i => v (Sum.inr i), x.2.2) ∈ B.M ↔
      ψ (v, x.2.2.1) ∈ Total.toAmbient '' B.M
    have he : ψ (v, x.2.2.1) =
        Total.toAmbient (fun i => v (Sum.inl i), fun i => v (Sum.inr i), x.2.2) := rfl
    rw [he]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, hye⟩ => Total.toAmbient_injective hye ▸ hy⟩
  · rw [mem_verticalPlane_iff, verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF hxM]
    refine (hker w).trans ?_
    rw [hd]
    exact Iff.rfl

/-- The fibres of a family of embedded bordisms are submanifolds of its dimension. -/
theorem exists_isLocalEquation_fibre_codim {x : Total 0 d l} (hx : x ∈ B.M) {e : ℕ}
    (he : d = e + n) : ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin d) → Fin (0 + e) → ℝ,
      IsLocalEquation (fibre B.M x.2.2) (euclid 0 d (x.1, x.2.1)) F := by
  obtain ⟨c, F, hF, hker⟩ := exists_isLocalEquation_fibre B hx
  have h := hF.finrank_ker_add
  have hk : LinearMap.ker (fderiv ℝ F (euclid 0 d (x.1, x.2.1)) :
      EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →ₗ[ℝ] Fin c → ℝ) = verticalPlane B.M x := by
    ext w
    exact hker w
  rw [hk, B.finrank_verticalPlane hx] at h
  simp at h
  obtain rfl : c = 0 + e := by omega
  exact ⟨F, hF⟩

/-- The tangent space of a fibre of a family of embedded bordisms is the vertical plane. -/
theorem tangentSpace_fibre_bord {x : Total 0 d l} (hx : x ∈ B.M) :
    tangentSpace (fibre B.M x.2.2) (euclid 0 d (x.1, x.2.1)) = verticalPlane B.M x := by
  obtain ⟨c, F, hF, hker⟩ := exists_isLocalEquation_fibre B hx
  rw [tangentSpace_eq_ker hF (euclid_mem_fibre hx)]
  ext w
  exact hker w

end HigherTangle.Bridge
