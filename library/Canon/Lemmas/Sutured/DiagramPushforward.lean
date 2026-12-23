/-
Balanced diagrams carried along diffeomorphisms that fix the boundary.
-/
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Sutured.DiagramMove

/-!
# Pushed balanced diagrams

An orientation-preserving diffeomorphism of `M` that fixes the boundary pointwise carries a
balanced diagram of `(M, γ)` to one: the surface and the circles are the same, seen through the
composed inclusion, the field is the image field and the height the composed height.  When the
diffeomorphism is the end of an isotopy that fixes the boundary pointwise, the two diagrams are
diffeomorphic.

## Main definitions

* `Sutured.BalancedDiagram.pushforward`: the carried diagram.

## Main results

* `Sutured.BalancedDiagram.isAdmissible_pushforward_iff`
* `Sutured.BalancedDiagram.areDiffeomorphic_pushforward`,
  `Sutured.BalancedDiagram.exists_areDiffeomorphic_of_isotopy`
* `Sutured.BalancedDiagram.AreDiffeomorphic.trans`
-/

open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
is an open condition on the parameter `t`. -/
private theorem preservesAt_eventually_param [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (h : o.PreservesAt o' (f t₀) x₀) : ∀ᶠ t in 𝓝 t₀, o.PreservesAt o' (f t) x₀ := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 : ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E') (o.toFun x₀)
      (o'.toFun (f t₀ x₀)) (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
    (by rw [_root_.Orientation.map_refl]; rfl) hB'o ht3 hDx

/-- The opposite orientation. -/
private noncomputable def negOrientation (o' : Orientation I' M') : Orientation I' M' where
  toFun x := -o'.toFun x
  locally_const x := (o'.locally_const x).mono fun _ ⟨B, hB, h⟩ =>
    ⟨B, hB, Eq.trans (_root_.Orientation.map_neg B _) (congrArg Neg.neg h)⟩

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have key : ∀ u v : _root_.Orientation ℝ E' (Fin (Module.finrank ℝ E')), u = v ∨ u = -v :=
    fun u v => _root_.Orientation.eq_or_eq_neg u v (Fintype.card_fin _)
  refine ((isPreconnected_univ (α := ℝ)).induction₂
    (fun a b => o.PreservesAt o' (f a) x₀ ↔ o.PreservesAt o' (f b) x₀)
    (fun s _ => ?_) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (Set.mem_univ t₀) (Set.mem_univ t)).1 h₀
  rw [nhdsWithin_univ]
  by_cases hs : o.PreservesAt o' (f s) x₀
  · exact (preservesAt_eventually_param (hf s) hs).mono fun r hr => iff_of_true hs hr
  · obtain ⟨A, hA⟩ : ∃ A : TangentSpace I x₀ ≃ₗ[ℝ] TangentSpace I' (f s x₀),
        ∀ v, A v = mfderiv I I' (f s) x₀ v :=
      ⟨LinearEquiv.ofBijective (mfderiv I I' (f s) x₀).toLinearMap (hbij s), fun _ => rfl⟩
    have hneg : o.PreservesAt (negOrientation o') (f s) x₀ := by
      refine ⟨A, hA, ?_⟩
      exact (key _ (o'.toFun (f s x₀))).resolve_left fun h => hs ⟨A, hA, h⟩
    refine (preservesAt_eventually_param (hf s) hneg).mono fun r hr =>
      iff_of_false hs fun hr' => ?_
    obtain ⟨A₁, hA₁, h1⟩ := hr'
    obtain ⟨A₂, hA₂, h2⟩ := hr
    obtain rfl : A₁ = A₂ := LinearEquiv.ext fun v => (hA₁ v).trans (hA₂ v).symm
    exact Module.Ray.ne_neg_self (o'.toFun (f r x₀)) (h1.symm.trans h2)

end Manifold

open Set Filter Function Manifold

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A diffeomorphism as an injective function. -/
theorem injective_diffeo_coe : Injective (φ : M → M) := φ.injective

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A diffeomorphism as a surjective function. -/
theorem surjective_diffeo_coe : Surjective (φ : M → M) := φ.surjective

section Fields

variable {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The image field at the image of a point. -/
theorem pushField_diffeo_apply (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (q : M) :
    pushField (𝓡∂ 3) (𝓡∂ 3) φ w (φ q) = mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q (w q) :=
  pushField_apply (injective_diffeo_coe φ) w q

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The image field vanishes at the images of the zeros only. -/
theorem pushField_diffeo_eq_zero_iff (q : M) :
    pushField (𝓡∂ 3) (𝓡∂ 3) φ w (φ q) = 0 ↔ w q = 0 := by
  rw [pushField_diffeo_apply]
  exact (φ.mfderivToContinuousLinearEquiv (by simp) q).map_eq_zero_iff

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The differential of the inverse undoes that of the diffeomorphism. -/
theorem mfderiv_symm_mfderiv_apply (q : M) (v : TangentSpace (𝓡∂ 3) q) :
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ.symm (φ q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q v) :
      EuclideanSpace ℝ (Fin 3)) = v := by
  have h := mfderiv_comp_apply (f := φ) (g := φ.symm) q (φ.symm.mdifferentiable (by simp) _)
    (φ.mdifferentiable (by simp) q) v
  rw [show (φ.symm ∘ φ : M → M) = id from funext φ.symm_apply_apply, mfderiv_id] at h
  exact h.symm

/-- The image field is smooth. -/
theorem contMDiff_pushField_diffeo
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, pushField (𝓡∂ 3) (𝓡∂ 3) φ w q⟩ : TangentBundle (𝓡∂ 3) M) := by
  have h := contMDiffOn_pushField (injective_diffeo_coe φ) φ.isLocalDiffeomorph isOpen_univ hw.contMDiffOn
  rw [image_univ, (surjective_diffeo_coe φ).range_eq] at h
  exact contMDiffOn_univ.1 h

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Trajectories are carried to trajectories. -/
theorem isMIntegralCurveOn_pushField {c : ℝ → M} {s : Set ℝ} (h : IsMIntegralCurveOn c w s) :
    IsMIntegralCurveOn (φ ∘ c) (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) s := fun t ht => by
  have := ((φ.mdifferentiable (by simp) (c t)).hasMFDerivAt).comp_hasMFDerivWithinAt t (h t ht)
  refine this.congr_mfderiv ?_
  ext
  rw [Function.comp_apply, pushField_diffeo_apply]
  exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ (c t)) (one_smul ℝ (w (c t))) |>.trans
    (one_smul ℝ _).symm

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The image field of the image field under the inverse is the field. -/
theorem pushField_symm_pushField :
    pushField (𝓡∂ 3) (𝓡∂ 3) φ.symm (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) = w := by
  funext q
  have h := pushField_diffeo_apply φ.symm (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) (φ q)
  rw [pushField_diffeo_apply φ w q, mfderiv_symm_mfderiv_apply] at h
  rwa [φ.symm_apply_apply] at h

variable (hfix : ∀ q ∈ (𝓡∂ 3).boundary M, φ q = q)

include hfix in
omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The inverse fixes the boundary. -/
theorem symm_apply_of_mem_boundary {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) : φ.symm q = q := by
  conv_lhs => rw [← hfix q hq]
  exact φ.symm_apply_apply q

include hfix in
omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Interior points stay interior. -/
theorem apply_mem_interior {p : M} (hp : p ∈ (𝓡∂ 3).interior M) : φ p ∈ (𝓡∂ 3).interior M := by
  by_contra h
  have hb : φ p ∈ (𝓡∂ 3).boundary M :=
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).2 h
  exact h (by rw [(injective_diffeo_coe φ) (hfix _ hb)]; exact hp)

include hfix in
omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The image field at a boundary point is the image of the field there. -/
theorem pushField_eq_of_mem_boundary {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) :
    (pushField (𝓡∂ 3) (𝓡∂ 3) φ w q : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q (w q) := by
  have h := pushField_diffeo_apply φ w q
  rwa [hfix q hq] at h

include hfix in
/-- Standard zeros are carried to standard zeros. -/
theorem hasStandardZero_pushField_diffeo {p : M} {k : ℕ} (h : HasStandardZero w p k) :
    HasStandardZero (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) (φ p) k := by
  obtain ⟨hp, e, he, hpe, hw⟩ := h
  refine ⟨apply_mem_interior φ hfix hp, chartMap φ.toHomeomorph e,
    chartMap_mem_maximalAtlas (I := 𝓡∂ 3) φ le_rfl he, ?_, fun q' hq' => ?_⟩
  · rw [chartMap_source]
    exact mem_image_of_mem _ hpe
  rw [chartMap_source] at hq'
  obtain ⟨q, hq, rfl⟩ := hq'
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) q :=
    ((((𝓡∂ 3).contMDiff).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).contMDiffAt
      (e.open_source.mem_nhds hq)).mdifferentiableAt (n := ∞) (by simp)
  show (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((fun r => (e r).1) ∘ φ.symm) (φ q)
      (pushField (𝓡∂ 3) (𝓡∂ 3) φ w (φ q)) : EuclideanSpace ℝ (Fin 3)) =
    WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) *
      ((e (φ.symm (φ q))).1 i - (e (φ.symm (φ p))).1 i)
  rw [mfderiv_comp_apply (φ q) ((φ.symm_apply_apply q).symm ▸ hd)
    (φ.symm.mdifferentiable (by simp) _), pushField_diffeo_apply, mfderiv_symm_mfderiv_apply,
    φ.symm_apply_apply, φ.symm_apply_apply]
  exact hw q hq

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The rate of the composed height along the image field is that of the height. -/
theorem mfderiv_comp_symm_pushField {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (f ∘ φ.symm) (φ p) (pushField (𝓡∂ 3) (𝓡∂ 3) φ w (φ p)) : ℝ) =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p (w p) := by
  rw [mfderiv_comp_apply (φ p) (hf.mdifferentiable (by simp) _)
    (φ.symm.mdifferentiable (by simp) _), pushField_diffeo_apply, mfderiv_symm_mfderiv_apply]
  rw [φ.symm_apply_apply]

end Fields

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  (hfix : ∀ q ∈ (𝓡∂ 3).boundary M, φ q = q)

include hfix in
/-- A gradient-like pair is carried to one. -/
theorem IsGradientLike.pushforward {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
    {a b : Fin d → M} (h : IsGradientLike γ w f a b) :
    IsGradientLike γ (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) (f ∘ φ.symm) (φ ∘ a) (φ ∘ b) := by
  obtain ⟨hw, hf, ⟨ha, hb, hab⟩, hz, hlow, hup, ⟨hrange, hminus, hplus, hsut⟩, hinc, hbd⟩ := h
  have hbR : ∀ q ∈ γ.rMinus ∪ γ.rPlus, q ∈ (𝓡∂ 3).boundary M := fun q hq => by
    rw [γ.boundary_eq]
    exact Or.inl (Or.inl hq.symm)
  refine ⟨contMDiff_pushField_diffeo φ hw, hf.comp φ.symm.contMDiff,
    ⟨(injective_diffeo_coe φ).comp ha, (injective_diffeo_coe φ).comp hb, ?_⟩, fun q' => ?_, fun i => ⟨?_, ?_⟩,
    fun j => ⟨?_, ?_⟩, ⟨fun q => hrange _, fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩,
    fun q' hq' hne => ?_, fun q' => ?_⟩
  · rw [range_comp, range_comp]
    exact disjoint_image_of_injective (injective_diffeo_coe φ) hab
  · obtain ⟨q, rfl⟩ := (surjective_diffeo_coe φ) q'
    rw [pushField_diffeo_eq_zero_iff, hz, range_comp, range_comp, ← image_union,
      (injective_diffeo_coe φ).mem_set_image]
  · exact hasStandardZero_pushField_diffeo φ hfix (hlow i).1
  · simpa using (hlow i).2
  · exact hasStandardZero_pushField_diffeo φ hfix (hup j).1
  · simpa using (hup j).2
  · rw [comp_apply, symm_apply_of_mem_boundary φ hfix (hbR q (Or.inl hq))]
    exact hminus q hq
  · rw [comp_apply, symm_apply_of_mem_boundary φ hfix (hbR q (Or.inr hq))]
    exact hplus q hq
  · show f (φ.symm (γ.collar i (z, 0))) = 0
    rw [symm_apply_of_mem_boundary φ hfix (γ.collar_subset i (mem_range_self (z, 0)))]
    exact hsut i z
  · obtain ⟨p, rfl⟩ := (surjective_diffeo_coe φ) q'
    have hp : p ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} := fun hA => by
      obtain ⟨i, z, hA⟩ := hA
      have hb : p ∈ (𝓡∂ 3).boundary M := γ.collar_subset i
        (hA.elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩)
      exact hq' ⟨i, z, by rwa [hfix p hb]⟩
    rw [mfderiv_comp_symm_pushField φ hf]
    exact hinc p hp fun h0 => hne ((pushField_diffeo_eq_zero_iff φ p).2 h0)
  · by_cases hb : q' ∈ (𝓡∂ 3).boundary M
    · have hq : φ q' = q' := hfix q' hb
      have hdm : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) φ q' := φ.mdifferentiable (by simp) q'
      have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q') :=
        (φ.mfderivToContinuousLinearEquiv (by simp) q').bijective
      have hv : pushField (𝓡∂ 3) (𝓡∂ 3) φ w q' = mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q' (w q') :=
        pushField_eq_of_mem_boundary φ hfix (w := w) hb
      have hout : ∀ u : TangentSpace (𝓡∂ 3) q', IsOutwardPointing (𝓡∂ 3) q' u →
          IsOutwardPointing (𝓡∂ 3) q' (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q' u) := fun u hu => by
        have h := IsOutwardPointing.map_mfderiv hdm hbij (hq.symm ▸ hb) hu
        rwa [hq] at h
      refine ⟨fun h1 => hv ▸ hout _ ((hbd q').1 h1), fun h1 => ?_, fun i z t ht hc => ?_⟩
      · have h2 := hout _ ((hbd q').2.1 h1)
        rw [(mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q').map_neg] at h2
        exact hv ▸ h2
      · obtain ⟨k, hk, hwk⟩ := (hbd q').2.2 i z t ht hc
        refine ⟨k, hk, ?_⟩
        set c : ℝ → M := fun s => γ.collar i (z, s)
        have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t :=
          (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
            (by simp) t)
        have hfc : (φ : M → M) ∘ c = c :=
          funext fun s => hfix _ (γ.collar_subset i (mem_range_self (z, s)))
        have h := mfderiv_comp_apply (f := c) (g := φ) t (hc ▸ hdm) hcd (1 : ℝ)
        rw [hfc] at h
        have hwk' : (w q' : EuclideanSpace ℝ (Fin 3)) =
            k • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := hwk
        show (pushField (𝓡∂ 3) (𝓡∂ 3) φ w q' : EuclideanSpace ℝ (Fin 3)) =
          k • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
        subst hc
        rw [hv]
        exact (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ (c t)) hwk').trans
          ((map_smul _ _ _).trans (congrArg (k • ·) h.symm))
    · exact ⟨fun h => absurd (hbR _ (Or.inr h.1)) hb, fun h => absurd (hbR _ (Or.inl h.1)) hb,
        fun i z t _ hc => absurd (hc ▸ γ.collar_subset i (mem_range_self (z, t))) hb⟩

omit [CompactSpace M] [T2Space M] in
/-- Positive frames are carried to positive frames. -/
theorem IsPositiveFrame.map_diffeo (ho : o.Preserves o φ) {p : M}
    {v : Fin 3 → TangentSpace (𝓡∂ 3) p} (h : IsPositiveFrame o p v) :
    IsPositiveFrame o (φ p) fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p (v i) := by
  obtain ⟨A, hA, hor⟩ := ho p
  obtain ⟨b, hb, hbo⟩ := h
  refine ⟨b.map A, fun i => by rw [Module.Basis.map_apply, hb, hA], ?_⟩
  refine (Module.Basis.orientation_map b A).trans ?_
  rw [hbo]
  exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ (TangentSpace (𝓡∂ 3) (φ p))) _).symm.trans hor

namespace BalancedDiagram

omit φ in
/-- Diffeomorphy of diagrams composes. -/
theorem AreDiffeomorphic.trans {D D' D'' : BalancedDiagram γ} (h : D.AreDiffeomorphic D')
    (h' : D'.AreDiffeomorphic D'') : D.AreDiffeomorphic D'' := by
  obtain ⟨H, hsm, h0, hγ, hS, hn, σ, τ, hc⟩ := h
  obtain ⟨K, ksm, k0, kγ, kS, kn, σ', τ', kc⟩ := h'
  refine ⟨fun t => (H t).trans (K t), ksm.comp (contMDiff_fst.prodMk hsm),
    fun q => by simp [h0, k0], fun t => ⟨?_, ?_, fun i => ?_⟩, ?_, kn.trans hn,
    σ.trans ((finCongr hn.symm).trans (σ'.trans (finCongr hn))),
    τ.trans ((finCongr hn.symm).trans (τ'.trans (finCongr hn))), fun i => ⟨?_, ?_⟩⟩
  · rw [Diffeomorph.coe_trans, image_comp, (hγ t).1, (kγ t).1]
  · rw [Diffeomorph.coe_trans, image_comp, (hγ t).2.1, (kγ t).2.1]
  · rw [Diffeomorph.coe_trans, image_comp, (hγ t).2.2 i, (kγ t).2.2 i]
  · rw [Diffeomorph.coe_trans, image_comp, hS, kS]
  · rw [Diffeomorph.coe_trans, image_comp, (hc i).1, (kc _).1]
    simp
  · rw [Diffeomorph.coe_trans, image_comp, (hc i).2, (kc _).2]
    simp

variable (D : BalancedDiagram γ) (ho : o.Preserves o φ)

/-- The diagram carried along a diffeomorphism that preserves the orientation and fixes the
boundary pointwise. -/
def pushforward : BalancedDiagram γ where
  size := D.size
  Surface := D.Surface
  inclusion := φ ∘ D.inclusion
  lower := D.lower
  upper := D.upper
  field := pushField (𝓡∂ 3) (𝓡∂ 3) φ D.field
  height := D.height ∘ φ.symm
  lowerZero := φ ∘ D.lowerZero
  upperZero := φ ∘ D.upperZero
  tori_eq_empty := D.tori_eq_empty
  isGradientLike := D.isGradientLike.pushforward φ hfix
  isEmbedding := φ.toHomeomorph.isEmbedding.comp D.isEmbedding
  contMDiff := φ.contMDiff.comp D.contMDiff
  injective_mfderiv z := by
    rw [mfderiv_comp z (φ.mdifferentiable (by simp) _) (D.contMDiff.mdifferentiable (by simp) _)]
    exact (φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (D.injective_mfderiv z)
  range_inclusion := by
    rw [range_comp, D.range_inclusion]
    ext x
    obtain ⟨q, rfl⟩ := (surjective_diffeo_coe φ) x
    rw [(injective_diffeo_coe φ).mem_set_image]
    simp only [mem_ofPred_eq, comp_apply, φ.symm_apply_apply]
    refine and_congr_left fun _ => ⟨apply_mem_interior φ hfix, fun h => ?_⟩
    by_contra hq
    have hb : q ∈ (𝓡∂ 3).boundary M :=
      ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).2 hq
    rw [hfix q hb] at h
    exact hq h
  positive z := by
    have h := (D.positive z).map_diffeo φ ho
    refine (congrArg (IsPositiveFrame o (φ (D.inclusion z))) (funext fun i => ?_)).mp h
    rw [mfderiv_comp z (φ.mdifferentiable (by simp) _) (D.contMDiff.mdifferentiable (by simp) _)]
    fin_cases i
    · exact (pushField_diffeo_apply φ D.field _).symm
    · rfl
    · rfl
  lower_isSmoothEmbedding := D.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := D.upper_isSmoothEmbedding
  range_lower i := by
    rw [image_comp, D.range_lower, range_comp]
    ext x
    obtain ⟨q, rfl⟩ := (surjective_diffeo_coe φ) x
    rw [(injective_diffeo_coe φ).mem_set_image]
    simp only [mem_ofPred_eq, (injective_diffeo_coe φ).mem_set_image]
    refine and_congr_right fun _ => ⟨fun ⟨c, hc, h0, hlim⟩ => ⟨φ ∘ c,
      isMIntegralCurveOn_pushField φ hc, congrArg φ h0,
      (φ.continuous.tendsto _).comp hlim⟩, fun ⟨c, hc, h0, hlim⟩ => ⟨φ.symm ∘ c, ?_, ?_, ?_⟩⟩
    · have h := isMIntegralCurveOn_pushField φ.symm hc
      rwa [pushField_symm_pushField] at h
    · rw [comp_apply, h0, φ.symm_apply_apply]
    · simpa using (φ.symm.continuous.tendsto _).comp hlim
  range_upper j := by
    rw [image_comp, D.range_upper, range_comp]
    ext x
    obtain ⟨q, rfl⟩ := (surjective_diffeo_coe φ) x
    rw [(injective_diffeo_coe φ).mem_set_image]
    simp only [mem_ofPred_eq, (injective_diffeo_coe φ).mem_set_image]
    refine and_congr_right fun _ => ⟨fun ⟨c, hc, h0, hlim⟩ => ⟨φ ∘ c,
      isMIntegralCurveOn_pushField φ hc, congrArg φ h0,
      (φ.continuous.tendsto _).comp hlim⟩, fun ⟨c, hc, h0, hlim⟩ => ⟨φ.symm ∘ c, ?_, ?_, ?_⟩⟩
    · have h := isMIntegralCurveOn_pushField φ.symm hc
      rwa [pushField_symm_pushField] at h
    · rw [comp_apply, h0, φ.symm_apply_apply]
    · simpa using (φ.symm.continuous.tendsto _).comp hlim
  transverse := D.transverse
  lower_reaches p hp := by
    obtain ⟨x, hx, hb⟩ := D.lower_reaches p hp
    refine ⟨x, ?_, hb⟩
    rw [image_comp, ← hfix x hb]
    exact image_closure_subset_closure_image φ.continuous ⟨x, hx, rfl⟩
  upper_reaches p hp := by
    obtain ⟨x, hx, hb⟩ := D.upper_reaches p hp
    refine ⟨x, ?_, hb⟩
    rw [image_comp, ← hfix x hb]
    exact image_closure_subset_closure_image φ.continuous ⟨x, hx, rfl⟩

/-- The regions that reach the boundary are the same. -/
theorem outerRegions_pushforward :
    (D.pushforward φ hfix ho).outerRegions = D.outerRegions := by
  refine Set.ext fun (p : D.Surface) => and_congr_right fun _ => ?_
  change (closure ((φ ∘ D.inclusion) '' connectedComponentIn
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty ↔ _
  rw [image_comp, show ∀ s : Set M, closure (φ '' s) = φ '' closure s from
    fun s => (φ.toHomeomorph.image_closure s).symm]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hb⟩
    exact ⟨x, hx, by rwa [← (injective_diffeo_coe φ) (hfix _ hb)]⟩
  · rintro ⟨x, hx, hb⟩
    exact ⟨x, ⟨x, hx, hfix x hb⟩, hb⟩

/-- The carried diagram is admissible when the diagram is. -/
theorem isAdmissible_pushforward_iff :
    (D.pushforward φ hfix ho).IsAdmissible ↔ D.IsAdmissible := by
  unfold IsAdmissible
  rw [outerRegions_pushforward]
  rfl

omit φ [CompactSpace M] [T2Space M] in
/-- The end of an isotopy of the identity preserves the orientation. -/
theorem preserves_of_isotopy (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => H a.1 a.2)
    (h0 : ∀ q, H 0 q = q) : o.Preserves o (H 1) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hrefl : H 0 = Diffeomorph.refl (𝓡∂ 3) M ∞ := Diffeomorph.ext h0
  intro p
  refine Manifold.Orientation.PreservesAt.of_family (f := fun s => H s) (t₀ := 0)
    (fun s => (hH.of_le (by simp)).contMDiffAt)
    (fun s => ((H s).mfderivToContinuousLinearEquiv (by simp) p).bijective) ?_ 1
  rw [hrefl]
  exact Manifold.Orientation.preserves_diffeomorph_refl _ p

/-- An isotopy that fixes the boundary pointwise carries a diagram to a diffeomorphic one. -/
theorem areDiffeomorphic_pushforward (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => H a.1 a.2)
    (h0 : ∀ q, H 0 q = q) (hbd : ∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q) :
    D.AreDiffeomorphic (D.pushforward (H 1) (hbd 1) (preserves_of_isotopy H hH h0)) := by
  have hsub : ∀ (τ : ℝ) (s : Set M), s ⊆ (𝓡∂ 3).boundary M → H τ '' s = s := fun τ s hs => by
    rw [image_congr fun x hx => hbd τ x (hs hx), image_id']
  have hP : γ.rPlus ⊆ (𝓡∂ 3).boundary M := by
    rw [γ.boundary_eq]; exact fun q hq => Or.inl (Or.inl (Or.inl hq))
  have hN : γ.rMinus ⊆ (𝓡∂ 3).boundary M := by
    rw [γ.boundary_eq]; exact fun q hq => Or.inl (Or.inl (Or.inr hq))
  refine ⟨H, hH, h0, fun τ => ⟨hsub τ _ hP, hsub τ _ hN, fun i => hsub τ _ ?_⟩,
    (range_comp (H 1) D.inclusion).symm, rfl, Equiv.refl _, Equiv.refl _,
    fun i => ⟨(range_comp (H 1) (D.lowerInM i)).symm, (range_comp (H 1) (D.upperInM i)).symm⟩⟩
  rintro _ ⟨z, rfl⟩
  exact γ.collar_subset i (mem_range_self (z, 0))

/-- An isotopy that fixes the boundary pointwise gives a diffeomorphic diagram with the moved
surface and the composed height, admissible if the diagram is. -/
theorem exists_areDiffeomorphic_of_isotopy (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => H a.1 a.2)
    (h0 : ∀ q, H 0 q = q) (hbd : ∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q) :
    ∃ D' : BalancedDiagram γ, D.AreDiffeomorphic D' ∧
      range D'.inclusion = H 1 '' range D.inclusion ∧ D'.height = D.height ∘ (H 1).symm ∧
      (D.IsAdmissible → D'.IsAdmissible) :=
  ⟨_, D.areDiffeomorphic_pushforward H hH h0 hbd, range_comp (H 1) D.inclusion, rfl,
    (isAdmissible_pushforward_iff (H 1) (hbd 1) D (preserves_of_isotopy H hH h0)).2⟩

end BalancedDiagram

end Sutured
