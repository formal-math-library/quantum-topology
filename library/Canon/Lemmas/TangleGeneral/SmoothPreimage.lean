import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Tangle.Higher.VerticalFibre

/-!
# Preimages of families under transverse maps of the ambient spaces

The preimage of a family over the extended simplex under a smooth map of the ambient spaces
that keeps the simplex coordinates and is transverse to the family is again a submanifold,
submersive wherever the map lifts the directions.  In each fibre it is the preimage under the
fibre map, so the Gauss plane is the image of the old one under the adjoint of the derivative.

## Main results

* `TangleGeneral.isSubmersiveOnAt_preimage`: submersivity of a transverse preimage.
* `TangleGeneral.image_toAmbient_preimage`: preimages of families as subsets of the ambient
  spaces.
* `TangleGeneral.exists_isLocalEquationAt_preimage`, `TangleGeneral.gaussPlane_preimage`:
  equations and Gauss planes of transverse preimages in Euclidean spaces.
* `TangleGeneral.exists_mem_verticalPlane_last`, `TangleGeneral.range_sup_tangentSpace_fibre`:
  a fibre without critical points of the last time is transverse to the maps that reach every
  vector without last time.
-/

open ContinuousLinearMap HigherBord HigherTangle
open scoped ContDiff Manifold

namespace TangleGeneral

section Linear

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G']
  {d d' : ℕ} {M : Set E} {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}

/-- Where a linear map is submersive on a set, every vector of the target is the value at a
tangent vector. -/
theorem exists_mem_tangentSpace_apply_eq {x : E} (h : IsSubmersiveOnAt d M p T x) {w : G}
    (hw : w ∈ T) : ∃ v ∈ tangentSpace M x, p v = w := by
  obtain ⟨hx, c, F, -, hF, -, hT⟩ := h
  obtain ⟨v, hv, hpv⟩ := hT w hw
  exact ⟨v, by rw [tangentSpace_eq_ker hF hx]; simpa using hv, hpv⟩

/-- A linear map is transverse to a set at a point where `p` is submersive, when it reaches all
the vectors killed by `p` and its range meets every translate of the preimage of the target. -/
theorem range_sup_tangentSpace_eq_top {x : E} (h : IsSubmersiveOnAt d M p T x)
    {L : E' →ₗ[ℝ] E} (hker : ∀ v, p v = 0 → v ∈ LinearMap.range L)
    (hmeet : ∀ v, ∃ u, p (v - L u) ∈ T) : LinearMap.range L ⊔ tangentSpace M x = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨u, hu⟩ := hmeet v
  obtain ⟨τ, hτ, hpτ⟩ := exists_mem_tangentSpace_apply_eq h hu
  obtain ⟨u', hu'⟩ := hker (v - L u - τ) (by rw [map_sub p (v - L u) τ, hpτ, sub_self])
  exact Submodule.mem_sup.2 ⟨L (u + u'), ⟨_, rfl⟩, τ, hτ, by rw [map_add, hu']; abel⟩

/-- **Submersivity of a transverse preimage.**  If a smooth map `g` is transverse to a set at the
image of `x`, and the vectors over suitable directions of `T` lift along the derivative of `g` to
vectors with given values of `p'` in `T'`, then `p'` is submersive on the preimage at `x`. -/
theorem isSubmersiveOnAt_preimage {g : E' → E} (hg : ContDiff ℝ ∞ g) {x : E'}
    (hd : d' + Module.finrank ℝ E = d + Module.finrank ℝ E')
    (h : IsSubmersiveOnAt d M p T (g x))
    (htr : LinearMap.range (fderiv ℝ g x : E' →ₗ[ℝ] E) ⊔ tangentSpace M (g x) = ⊤)
    {p' : E' →ₗ[ℝ] G'} {T' : Submodule ℝ G'}
    (hmaps : ∀ v, p (fderiv ℝ g x v) ∈ T → p' v ∈ T')
    (hlift : ∀ w' ∈ T', ∃ w ∈ T, ∀ τ, p τ = w → ∃ v, fderiv ℝ g x v = τ ∧ p' v = w') :
    IsSubmersiveOnAt d' (g ⁻¹' M) p' T' x := by
  obtain ⟨hx, c, F, hc, hF, hFT, hT⟩ := h
  have hsurj : ∀ y : Fin c → ℝ, ∃ v, fderiv ℝ F (g x) (fderiv ℝ g x v) = y := by
    intro y
    obtain ⟨z, rfl⟩ := hF.2.1 y
    obtain ⟨_, ⟨v, rfl⟩, τ, hτ, rfl⟩ := Submodule.mem_sup.1 (htr ▸ Submodule.mem_top (x := z))
    rw [tangentSpace_eq_ker hF hx] at hτ
    have hτ' : fderiv ℝ F (g x) τ = 0 := by simpa using hτ
    exact ⟨v, by rw [map_add, hτ', add_zero]; rfl⟩
  have hfd : fderiv ℝ (F ∘ g) x = (fderiv ℝ F (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp x (hF.1.differentiable (by simp) _) (hg.differentiable (by simp) _)
  refine ⟨hx, c, F ∘ g, by omega, hF.comp_contDiff hg hsurj,
    fun v hv => hmaps v (hFT _ (by rwa [hfd] at hv)), fun w' hw' => ?_⟩
  obtain ⟨w, hw, hlift'⟩ := hlift w' hw'
  obtain ⟨τ, hτ, hpτ⟩ := hT w hw
  obtain ⟨v, rfl, hv⟩ := hlift' τ hpτ
  exact ⟨v, by rw [hfd]; exact hτ, hv⟩

end Linear

/-- The preimage of a family under a map that keeps the parameters, as a subset of the ambient
space, is the preimage of the family there. -/
theorem image_toAmbient_preimage {r r' d d' l : ℕ} {f : Total r' d' l → Total r d l}
    {g : Ambient r' d' l → Ambient r d l} (hfg : ∀ x, (f x).toAmbient = g x.toAmbient)
    (hs : ∀ z, (g z).2.2 = z.2.2) (M : Set (Total r d l)) :
    Total.toAmbient '' (f ⁻¹' M) = g ⁻¹' (Total.toAmbient '' M) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f x, hx, hfg x⟩
  · rintro ⟨y, hy, hyz⟩
    have h2 : y.2.2.1 = z.2.2 := (congrArg (fun q => q.2.2) hyz).trans (hs z)
    have hz : Total.toAmbient ((z.1, z.2.1, y.2.2) : Total r' d' l) = z :=
      Prod.ext rfl (Prod.ext rfl h2)
    have hf : f (z.1, z.2.1, y.2.2) = y :=
      Total.toAmbient_injective (by rw [hfg, hz, hyz])
    exact ⟨_, show f (z.1, z.2.1, y.2.2) ∈ M by rw [hf]; exact hy, hz⟩

section Euclidean

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The orthogonal complement of a preimage of a subspace is the image of its orthogonal
complement under the adjoint. -/
theorem orthogonal_comap (L : V' →L[ℝ] V) (S : Submodule ℝ V) :
    (S.comap (L : V' →ₗ[ℝ] V))ᗮ = Sᗮ.map (adjoint L : V →ₗ[ℝ] V') := by
  have h : (Sᗮ.map (adjoint L : V →ₗ[ℝ] V'))ᗮ = S.comap (L : V' →ₗ[ℝ] V) := by
    ext w
    rw [Submodule.mem_comap, Submodule.mem_orthogonal]
    constructor
    · intro hw
      rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
      exact fun u hu => (adjoint_inner_left L w u).symm.trans (hw _ ⟨u, hu, rfl⟩)
    · rintro hw _ ⟨u, hu, rfl⟩
      exact (adjoint_inner_left L w u).trans (Submodule.inner_left_of_mem_orthogonal hw hu)
  rw [← h, Submodule.orthogonal_orthogonal]

variable {c : ℕ} {M : Set V} {g : V' → V} {x : V'}

omit [FiniteDimensional ℝ V'] in
/-- A transverse preimage of a submanifold of codimension `c` has local equations with values
in `ℝ^c`. -/
theorem exists_isLocalEquationAt_preimage (hg : ContDiff ℝ ∞ g) (hx : g x ∈ M)
    (hM : ∃ F : V → Fin c → ℝ, IsLocalEquationAt 𝓘(ℝ, V) M (g x) F)
    (htr : LinearMap.range (fderiv ℝ g x : V' →ₗ[ℝ] V) ⊔ tangentSpace M (g x) = ⊤) :
    ∃ F : V' → Fin c → ℝ, IsLocalEquationAt 𝓘(ℝ, V') (g ⁻¹' M) x F := by
  obtain ⟨F, hF⟩ := hM
  rw [isLocalEquationAt_self_iff] at hF
  refine ⟨F ∘ g, isLocalEquationAt_self_iff.2 (hF.comp_contDiff hg fun y => ?_)⟩
  obtain ⟨z, rfl⟩ := hF.2.1 y
  obtain ⟨_, ⟨v, rfl⟩, τ, hτ, rfl⟩ := Submodule.mem_sup.1 (htr ▸ Submodule.mem_top (x := z))
  rw [tangentSpace_eq_ker hF hx] at hτ
  have hτ' : fderiv ℝ F (g x) τ = 0 := by simpa using hτ
  exact ⟨v, by rw [map_add, hτ', add_zero]; rfl⟩

/-- **The Gauss plane of a transverse preimage** is the image of the old one under the adjoint
of the derivative. -/
theorem gaussPlane_preimage (hg : ContDiff ℝ ∞ g) (hx : g x ∈ M)
    (hM : ∃ F : V → Fin c → ℝ, IsLocalEquationAt 𝓘(ℝ, V) M (g x) F)
    (htr : LinearMap.range (fderiv ℝ g x : V' →ₗ[ℝ] V) ⊔ tangentSpace M (g x) = ⊤) :
    (StableFraming.self V').gaussPlane (g ⁻¹' M) x =
      ((StableFraming.self V).gaussPlane M (g x)).map
        (adjoint (fderiv ℝ g x) : V →ₗ[ℝ] V') := by
  obtain ⟨F, hF⟩ := hM
  rw [StableFraming.gaussPlane_self, StableFraming.gaussPlane_self,
    tangentSpace_preimage_of_transverse hg hx (isLocalEquationAt_self_iff.1 hF) htr,
    orthogonal_comap]

end Euclidean

section Vertical

variable {r d l : ℕ}

/-- Where the projection to a time and the parameters is submersive, some vertical tangent vector
has that time equal to one and the later times zero. -/
theorem exists_mem_verticalPlane_last {M : Set (Total r (d + 1) l)} {x : Total r (d + 1) l}
    {n : ℕ} (h : IsSubmersiveOnAt n (Total.toAmbient '' M) (cutProj r (d + 1) l (Fin.last d))
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    ∃ v ∈ verticalPlane M x, v (Sum.inr (Fin.last d)) = 1 := by
  obtain ⟨v, hv, hpv⟩ := exists_mem_tangentSpace_apply_eq h
    (w := (fun _ => (1 : ℝ), 0)) ⟨trivial, Submodule.zero_mem _⟩
  have h2 : v.2.2 = 0 := congrArg Prod.snd hpv
  have h1 : v.2.1 (Fin.last d) = 1 := congrFun (congrArg Prod.fst hpv) ⟨Fin.last d, le_rfl⟩
  refine ⟨euclid r (d + 1) (v.1, v.2.1), ⟨_, ?_, rfl⟩, h1⟩
  rw [SetLike.mem_coe, verticalSpace, Submodule.mem_comap]
  convert hv using 1
  exact Prod.ext rfl (Prod.ext rfl h2.symm)

/-- **Transversality in the fibres.** A map of fibres that reaches all vectors without last time
is transverse to a fibre of a family of tangles at a point without critical point of that time. -/
theorem range_sup_tangentSpace_fibre {e n : ℕ} {k : Fin (e + n + 1) → ℕ}
    (σ : TangSimplex r e (n + 1) k l) {x : Total r (e + n + 1) l} (hx : x ∈ σ.M) {d' : ℕ}
    (h : IsSubmersiveOnAt d' (Total.toAmbient '' σ.M)
      (cutProj r (e + n + 1) l (Fin.last (e + n)))
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    {L : W →ₗ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1))}
    (hL : ∀ v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1)),
      v (Sum.inr (Fin.last (e + n))) = 0 → v ∈ LinearMap.range L) :
    LinearMap.range L ⊔
      tangentSpace (fibre σ.M x.2.2) (euclid r (e + n + 1) (x.1, x.2.1)) = ⊤ := by
  obtain ⟨u, hu, hu1⟩ : ∃ u ∈ verticalPlane σ.M x, u (Sum.inr (Fin.last (e + n))) = (1 : ℝ) :=
    exists_mem_verticalPlane_last h
  have hT : tangentSpace (fibre σ.M x.2.2) (euclid r (e + n + 1) (x.1, x.2.1)) =
      verticalPlane σ.M x := σ.tangentSpace_fibre_eq hx
  refine eq_top_iff.2 fun v _ => Submodule.mem_sup.2
    ⟨v - v (Sum.inr (Fin.last (e + n))) • u, hL _ (by simp [hu1]),
      v (Sum.inr (Fin.last (e + n))) • u, hT ▸ Submodule.smul_mem _ _ hu, by abel⟩

end Vertical

end TangleGeneral
