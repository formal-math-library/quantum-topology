/-
The orientation of a regular level set of a real function on an oriented manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.EventualPullback
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Analysis.Convex.PathConnected

/-!
# Coorientations

Let `ι : E → V` be an injective linear map onto the kernel of a functional `φ` on `V`.  An
orientation of `V` gives one of `E`: followed by the orientation of the line of any `N` with
`φ N > 0` it is the orientation of `V`.  In the same way a manifold mapped by an immersion into a
regular level set of a function `F` on an oriented manifold of one dimension more is oriented by
`F`.

## Main definitions and results

* `Manifold.normalExtension ι N`: the map `(v, s) ↦ ι v + s • N`.
* `Manifold.existsUnique_coorientation`: the orientation of `E`.
* `Manifold.Orientation.eventually_carriesOrientation_normalExtension`: it varies continuously.
* `Manifold.Orientation.exists_coorientation`: the orientation of the manifold.
-/

open scoped Manifold ContDiff Topology
open Module Function Set


noncomputable section

namespace Manifold

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- If a map carries `w` to `w'` it carries `-w` to `-w'`. -/
theorem CarriesOrientation.neg {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L : E →L[ℝ] E'}
    (h : CarriesOrientation w w' L) : CarriesOrientation (-w) (-w') L := by
  obtain ⟨A, hA, hAw⟩ := h
  exact ⟨A, hA, by rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg, hAw]⟩

/-- A product orientation determines its first factor. -/
theorem eq_of_orientation_prod_eq [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {R R' : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {v : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    (h : _root_.Orientation.prod R v = _root_.Orientation.prod R' v) : R = R' := by
  refine (_root_.Orientation.eq_or_eq_neg R R' (Fintype.card_fin _)).resolve_right fun e => ?_
  subst e
  rw [_root_.Orientation.prod_neg_left] at h
  exact Module.Ray.ne_neg_self _ h.symm

/-- A continuous family of linear isomorphisms over a preconnected set carries orientations in
the same way at all parameters. -/
theorem CarriesOrientation.of_isPreconnected [FiniteDimensional ℝ E]
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {L : X → E →L[ℝ] E'} (hL : ContinuousOn L s)
    (hbij : ∀ x ∈ s, Bijective (L x)) {x₀ : X} (hx₀ : x₀ ∈ s)
    (h₀ : CarriesOrientation w w' (L x₀)) {x : X} (hx : x ∈ s) :
    CarriesOrientation w w' (L x) := by
  by_contra hcon
  obtain ⟨T, -, hT1, hT2⟩ := (hs.image L hL) {T | CarriesOrientation w w' T}
    {T | CarriesOrientation w (-w') T}
    (isOpen_iff_eventually.2 fun _ h => h.eventually)
    (isOpen_iff_eventually.2 fun _ h => h.eventually)
    (by rintro _ ⟨y, hy, rfl⟩; exact carriesOrientation_or_neg w w' (hbij y hy))
    ⟨_, mem_image_of_mem L hx₀, h₀⟩
    ⟨_, mem_image_of_mem L hx, (carriesOrientation_or_neg w w' (hbij x hx)).resolve_left hcon⟩
  exact hT1.not_neg hT2

/-- A product of two maps carries a product orientation to the product of the images. -/
theorem CarriesOrientation.prodMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))}
    {v : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    {v' : _root_.Orientation ℝ F' (Fin (finrank ℝ F'))} {L : E →L[ℝ] E'} {T : F →L[ℝ] F'}
    (hL : CarriesOrientation w w' L) (hT : CarriesOrientation v v' T) :
    CarriesOrientation (E := E × F) (E' := E' × F') (_root_.Orientation.prod w v)
      (_root_.Orientation.prod w' v')
      (L.prodMap T) := by
  obtain ⟨A, hA, hAo⟩ := hL
  obtain ⟨B, hB, hBo⟩ := hT
  refine ⟨A.prodCongr B, fun x => Prod.ext (hA x.1) (hB x.2), ?_⟩
  refine (_root_.Orientation.congr_prodCongr_prod (R := ℝ) A B w v).trans ?_
  exact congrArg₂ (_root_.Orientation.prod (R := ℝ) (E := E') (F := F')) hAo hBo

/-- The map `(v, s) ↦ ι v + s • N`. -/
def normalExtension (ι : E →L[ℝ] E') (N : E') : E × ℝ →L[ℝ] E' :=
  ι.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight N

@[simp]
theorem normalExtension_apply (ι : E →L[ℝ] E') (N : E') (v : E × ℝ) :
    normalExtension ι N v = ι v.1 + v.2 • N :=
  rfl

/-- The extension depends continuously on the map and the vector. -/
theorem continuous_normalExtension :
    Continuous fun p : (E →L[ℝ] E') × E' => normalExtension p.1 p.2 :=
  (continuous_fst.clm_comp continuous_const).add
    ((ContinuousLinearMap.smulRightL ℝ (E × ℝ) E'
      (ContinuousLinearMap.snd ℝ E ℝ)).continuous.comp continuous_snd)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {ι : E →L[ℝ] E'} {φ : E' →L[ℝ] ℝ}

/-- If `ι` is injective into the kernel of `φ` and `φ N ≠ 0`, the extension is bijective. -/
theorem bijective_normalExtension (hι : Injective ι) (hφ : ∀ v, φ (ι v) = 0)
    (hdim : finrank ℝ E + 1 = finrank ℝ E') {N : E'} (hN : φ N ≠ 0) :
    Bijective (normalExtension ι N) := by
  have hinj : Injective (normalExtension ι N) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [normalExtension_apply] at hv
      have h2 : v.2 = 0 := by simpa [hφ, hN] using congrArg φ hv
      rw [h2, zero_smul, add_zero] at hv
      exact Prod.ext (hι (hv.trans ι.map_zero.symm)) h2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (normalExtension ι N : E × ℝ →ₗ[ℝ] E')) (by simpa using hdim)).1 hinj⟩

/-- **The coorientation**: exactly one orientation of `E`, followed by the oriented line of a
vector on which `φ` is positive, gives the orientation of `V`. -/
theorem existsUnique_coorientation (hι : Injective ι) (hφ : ∀ v, φ (ι v) = 0) (hφ0 : φ ≠ 0)
    (hdim : finrank ℝ E + 1 = finrank ℝ E') (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) :
    ∃! R : _root_.Orientation ℝ E (Fin (finrank ℝ E)), ∀ N, 0 < φ N →
      CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) w (normalExtension ι N) := by
  obtain ⟨N₀, hN₀⟩ : ∃ N, 0 < φ N := by
    obtain ⟨N, hN⟩ := ContinuousLinearMap.exists_ne_zero hφ0
    rcases hN.lt_or_gt with h | h
    · exact ⟨-N, by simpa using h⟩
    · exact ⟨N, h⟩
  let L : E' → E × ℝ →L[ℝ] E' := fun N => normalExtension ι N
  have hL : Continuous L :=
    continuous_normalExtension.comp ((continuous_const (y := ι)).prodMk continuous_id)
  have hs : IsPreconnected {N : E' | 0 < φ N} :=
    (convex_halfSpace_gt φ.toLinearMap.isLinear (0 : ℝ)).isPreconnected
  have hb : ∀ N ∈ {N : E' | 0 < φ N}, Bijective (L N) := fun N hN =>
    bijective_normalExtension hι hφ hdim (ne_of_gt hN)
  have hall : ∀ (W : _root_.Orientation ℝ (E × ℝ) (Fin (finrank ℝ (E × ℝ)))),
      CarriesOrientation W w (L N₀) → ∀ N, 0 < φ N → CarriesOrientation W w (L N) :=
    fun W h N hN => CarriesOrientation.of_isPreconnected hs hL.continuousOn hb hN₀ h hN
  let R₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  have hor := carriesOrientation_or_neg (_root_.Orientation.prod R₀ w₁) w
    (bijective_normalExtension hι hφ hdim hN₀.ne')
  obtain ⟨R, hR⟩ : ∃ R,
      CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) w (normalExtension ι N₀) := by
    rcases hor with h | h
    · exact ⟨R₀, h⟩
    · refine ⟨-R₀, ?_⟩
      have h' := h.neg
      rw [_root_.Orientation.neg_neg_eq, ← _root_.Orientation.prod_neg_left] at h'
      exact h'
  exact ⟨R, hall (_root_.Orientation.prod R w₁) hR, fun R' hR' =>
    eq_of_orientation_prod_eq ((hR' N₀ hN₀).eq_left hR)⟩

omit [FiniteDimensional ℝ E'] in
/-- The reflection of the line reverses a product orientation. -/
theorem map_reflect_prod (R : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    _root_.Orientation.map (Fin (finrank ℝ (E × ℝ)))
      ((LinearEquiv.refl ℝ E).prodCongr (LinearEquiv.neg ℝ)) (_root_.Orientation.prod R w₁) =
      -_root_.Orientation.prod R w₁ := by
  rw [_root_.Orientation.map_prodCongr_prod, _root_.Orientation.map_refl,
    (_root_.Orientation.map_eq_neg_iff_det_neg w₁ _ (Fintype.card_fin _)).2
      (by simp [LinearMap.det_ring]), _root_.Orientation.prod_neg_right]
  rfl

omit [FiniteDimensional ℝ E'] in
/-- The opposite transverse vector gives the opposite orientation. -/
theorem CarriesOrientation.normalExtension_neg {R : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))}
    {w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {N : E'}
    (h : CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) w
      (normalExtension ι N)) :
    CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) (-w)
      (normalExtension ι (-N)) := by
  refine CarriesOrientation.of_conj (E := E × ℝ)
    ((LinearEquiv.refl ℝ E).prodCongr (LinearEquiv.neg ℝ)) (LinearEquiv.refl ℝ E')
    (map_reflect_prod R w₁) (by rw [_root_.Orientation.map_refl]; rfl) h.neg fun v => ?_
  change ι v.1 + (-v.2) • N = ι v.1 + v.2 • -N
  rw [neg_smul, smul_neg]

/-- A triangular map with positive last entry carries a product orientation as its first
component does. -/
theorem CarriesOrientation.triangular_pos {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {A : E →L[ℝ] E'}
    (h : CarriesOrientation w w' A) (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (μ : E →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    CarriesOrientation (E := E × ℝ) (E' := E' × ℝ) (_root_.Orientation.prod w w₁)
      (_root_.Orientation.prod w' w₁)
      ((A.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
        (μ.comp (ContinuousLinearMap.fst ℝ E ℝ) + c • ContinuousLinearMap.snd ℝ E ℝ)) := by
  obtain ⟨A', hA', -⟩ := _root_.id h
  have hA : Bijective A := by
    rw [show ⇑A = ⇑A' from funext fun v => (hA' v).symm]
    exact A'.bijective
  let T : ℝ × ℝ → E × ℝ →L[ℝ] E' × ℝ := fun p => (A.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
    (p.1 • μ.comp (ContinuousLinearMap.fst ℝ E ℝ) + p.2 • ContinuousLinearMap.snd ℝ E ℝ)
  have hbij : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), Bijective (T p) := fun p hp => by
    refine ⟨fun v v' hv => ?_, fun u => ?_⟩
    · have h1 : v.1 = v'.1 := hA.1 (congrArg Prod.fst hv)
      have h2 := congrArg Prod.snd hv
      change p.1 * μ v.1 + p.2 * v.2 = p.1 * μ v'.1 + p.2 * v'.2 at h2
      rw [h1, add_right_inj, mul_right_inj' (mem_Ioi.1 hp.2).ne'] at h2
      exact Prod.ext h1 h2
    · obtain ⟨v, hv⟩ := hA.2 u.1
      refine ⟨(v, (u.2 - p.1 * μ v) / p.2), Prod.ext hv ?_⟩
      change p.1 * μ v + p.2 * ((u.2 - p.1 * μ v) / p.2) = u.2
      rw [mul_div_cancel₀ _ (mem_Ioi.1 hp.2).ne', add_sub_cancel]
  have hT0 : T (0, 1) = A.prodMap (ContinuousLinearMap.id ℝ ℝ) := by
    ext v <;> simp [T]
  have hTc : ContinuousOn T ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ((ContinuousLinearMap.prodL ℝ).continuous.comp (continuous_const.prodMk
      ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const)))).continuousOn
  have := CarriesOrientation.of_isPreconnected (w := _root_.Orientation.prod w w₁)
    (w' := _root_.Orientation.prod w' w₁)
    (isPreconnected_univ.prod isPreconnected_Ioi) hTc hbij (x₀ := ((0 : ℝ), (1 : ℝ)))
    (mk_mem_prod (mem_univ _) (mem_Ioi.2 one_pos)) (hT0 ▸ h.prodMap (.id w₁))
    (x := ((1 : ℝ), c)) (mk_mem_prod (mem_univ _) hc)
  simpa [T] using this

/-- A triangular map with negative last entry carries a product orientation opposite to the way
its first component does. -/
theorem CarriesOrientation.triangular_neg {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {A : E →L[ℝ] E'}
    (h : CarriesOrientation w w' A) (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (μ : E →L[ℝ] ℝ) {c : ℝ} (hc : c < 0) :
    CarriesOrientation (E := E × ℝ) (E' := E' × ℝ) (_root_.Orientation.prod w w₁)
      (-_root_.Orientation.prod w' w₁)
      ((A.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
        (μ.comp (ContinuousLinearMap.fst ℝ E ℝ) + c • ContinuousLinearMap.snd ℝ E ℝ)) := by
  obtain ⟨B, hB, hBo⟩ := h.triangular_pos w₁ (-μ) (neg_pos.2 hc)
  refine ⟨B.trans ((LinearEquiv.refl ℝ E').prodCongr (LinearEquiv.neg ℝ)), fun v => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hB]
    refine Prod.ext rfl ?_
    change -(-μ v.1 + -c * v.2) = μ v.1 + c * v.2
    ring
  · rw [Orientation.map_trans_apply, Orientation.reindex_map_apply, hBo, map_reflect_prod]

end Linear

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]

omit [FiniteDimensional ℝ E] [IsManifold I 1 Y] [FiniteDimensional ℝ V] [IsManifold J 1 P] in
/-- The differential of a function that is constant along a map near a point vanishes on the image
of the differential of the map there. -/
theorem mvfderiv_mfderiv_eq_zero_of_eventually {ι : Y → P} {F : P → ℝ} {y : Y}
    (hι : MDifferentiableAt I J ι y) (hF : MDifferentiableAt J 𝓘(ℝ, ℝ) F (ι y)) {c : ℝ}
    (hc : ∀ᶠ z in 𝓝 y, F (ι z) = c) (v : TangentSpace I y) :
    mvfderiv J F (ι y) (mfderiv I J ι y v) = 0 := by
  have h2 := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L v) (mvfderiv_comp y hF hι)
  have h3 : mfderiv I 𝓘(ℝ, ℝ) (F ∘ ι) y = 0 :=
    ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) c y).congr_of_eventuallyEq hc).mfderiv
  simpa [mvfderiv, h3] using h2.symm

omit [FiniteDimensional ℝ E] [IsManifold I 1 Y] [FiniteDimensional ℝ V] [IsManifold J 1 P] in
/-- The differential of a function vanishes on the image of the differential of a map into its
zero set. -/
theorem mvfderiv_mfderiv_eq_zero {ι : Y → P} {F : P → ℝ} (hι : ContMDiff I J 1 ι)
    (hF : ContMDiff J 𝓘(ℝ, ℝ) 1 F) (hFι : ∀ y, F (ι y) = 0) (y : Y) (v : TangentSpace I y) :
    mvfderiv J F (ι y) (mfderiv I J ι y v) = 0 :=
  mvfderiv_mfderiv_eq_zero_of_eventually ((hι y).mdifferentiableAt one_ne_zero)
    ((hF (ι y)).mdifferentiableAt one_ne_zero) (.of_forall hFι) v

omit [FiniteDimensional ℝ V] in
/-- **A transverse vector orients nearby.**  Let the map `ι` of class `C¹` and a vector `N₀` carry
the orientation `R₀` at `y₀` to the orientation of the target.  Then near `y₀` the orientation that
is `R₀` in the chart at `y₀` is carried to that of the target with the vector that is `N₀` in the
chart at `ι y₀`. -/
theorem Orientation.eventually_carriesOrientation_normalExtension (o : Orientation J P) {ι : Y → P}
    {y₀ : Y} (hι : ContMDiffAt I J 1 ι y₀) (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    {R₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {N₀ : V}
    (h₀ : CarriesOrientation (E := E × ℝ) (E' := V) (_root_.Orientation.prod R₀ w₁)
      (o.toFun (ι y₀)) (normalExtension (E := E) (E' := V) (mfderiv I J ι y₀) N₀)) :
    ∀ᶠ y in 𝓝 y₀, ∃ B : E ≃ₗ[ℝ] E, (∀ v, B v = tangentCoordChange I y y₀ y v) ∧
      ∀ R : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
        _root_.Orientation.map (Fin (finrank ℝ E)) B R = R₀ →
        CarriesOrientation (E := E × ℝ) (E' := V) (_root_.Orientation.prod R w₁) (o.toFun (ι y))
          (normalExtension (E := E) (E' := V) (mfderiv I J ι y)
            (tangentCoordChange J (ι y₀) (ι y) (ι y) N₀)) := by
  let D : Y → E →L[ℝ] V := inTangentCoordinates I J id ι (fun y => mfderiv I J ι y) y₀
  have hD : ContinuousAt D y₀ := (hι.mfderiv_const (m := 0) le_rfl).continuousAt
  have hy₀ : y₀ ∈ (chartAt H y₀).source := mem_chart_source H y₀
  have hx₀ : ι y₀ ∈ (chartAt G (ι y₀)).source := mem_chart_source G (ι y₀)
  have hD₀ : D y₀ = (mfderiv I J ι y₀ : E →L[ℝ] V) := by
    refine (inTangentCoordinates_eq (I := I) (I' := J) id ι (fun y => mfderiv I J ι y)
      hy₀ hx₀).trans ?_
    ext v
    exact (tangentCoordChange_self (I := J) (mem_extChartAt_source _)).trans
      (congrArg (mfderiv I J ι y₀)
        (tangentCoordChange_self (I := I) (mem_extChartAt_source y₀)))
  have h3 : ∀ᶠ y in 𝓝 y₀, CarriesOrientation (E := E × ℝ) (E' := V)
      (_root_.Orientation.prod R₀ w₁) (o.toFun (ι y₀)) (normalExtension (D y) N₀) := by
    refine (continuous_normalExtension.continuousAt.comp
      (hD.prodMk (continuousAt_const (y := N₀)))).eventually (CarriesOrientation.eventually ?_)
    show CarriesOrientation (E := E × ℝ) (E' := V) _ _ (normalExtension (D y₀) N₀)
    exact hD₀.symm ▸ h₀
  filter_upwards [h3, (chartAt H y₀).open_source.mem_nhds hy₀,
    hι.continuousAt.eventually ((chartAt G (ι y₀)).open_source.mem_nhds hx₀),
    hι.continuousAt.eventually (o.locally_const (ι y₀))] with y hy3 hys hxs hyo
  obtain ⟨B', hB', hB'o⟩ := hyo
  let B : E ≃ₗ[ℝ] E := tangentCoordChangeEquiv (I := I) hys
  refine ⟨B, fun v => rfl, fun R hR => ?_⟩
  have hyy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hys' : y ∈ (extChartAt I y₀).source := by rwa [extChartAt_source]
  have hxs' : ι y ∈ (extChartAt J (ι y₀)).source := by rwa [extChartAt_source]
  have hDy : ∀ v : E, D y (B v) = tangentCoordChange J (ι y) (ι y₀) (ι y)
      (mfderiv I J ι y v) := fun v => by
    have key := inTangentCoordinates_eq (I := I) (I' := J) id ι (fun y => mfderiv I J ι y)
      (x₀ := y₀) (x := y) hys hxs
    refine (congrArg (fun L : E →L[ℝ] V => L (B v)) key).trans ?_
    refine congrArg (fun u => tangentCoordChange J (ι y) (ι y₀) (ι y) (mfderiv I J ι y u)) ?_
    exact (tangentCoordChange_comp (I := I) ⟨⟨hyy, hys'⟩, hyy⟩).trans (tangentCoordChange_self hyy)
  have hN : tangentCoordChange J (ι y) (ι y₀) (ι y)
      (tangentCoordChange J (ι y₀) (ι y) (ι y) N₀) = N₀ :=
    (tangentCoordChange_comp (I := J) ⟨⟨hxs', mem_extChartAt_source _⟩, hxs'⟩).trans
      (tangentCoordChange_self hxs')
  refine CarriesOrientation.of_conj (E := E × ℝ) (E' := V) (B.prodCongr (LinearEquiv.refl ℝ ℝ))
    B' ?_ hB'o hy3 fun v => ?_
  · rw [_root_.Orientation.map_prodCongr_prod, hR, _root_.Orientation.map_refl]
    rfl
  · refine Eq.trans ?_ (hB' _).symm
    show D y (B v.1) + v.2 • N₀ = tangentCoordChange J (ι y) (ι y₀) (ι y)
      ((show V from mfderiv I J ι y v.1) + v.2 • tangentCoordChange J (ι y₀) (ι y) (ι y) N₀)
    rw [hDy]
    refine Eq.symm ((map_add (tangentCoordChange J (ι y) (ι y₀) (ι y)) _ _).trans ?_)
    rw [map_smul, hN]

omit [FiniteDimensional ℝ V] in
/-- If the differential of a function of class `C¹` is positive on a vector at `x₀`, it is positive
on the vectors at nearby points that are the same in the chart at `x₀`. -/
theorem eventually_mvfderiv_tangentCoordChange_pos {F : P → ℝ} {x₀ : P}
    (hF : ContMDiffAt J 𝓘(ℝ, ℝ) 1 F x₀) {N₀ : V} (h₀ : 0 < (mvfderiv J F x₀ : V →L[ℝ] ℝ) N₀) :
    ∀ᶠ x in 𝓝 x₀, 0 < (mvfderiv J F x : V →L[ℝ] ℝ) (tangentCoordChange J x₀ x x N₀) := by
  refine ((continuousAt_mvfderiv_comp_tangentCoordChange hF).clm_apply
    (continuousAt_const (y := N₀))).eventually (lt_mem_nhds ?_)
  show 0 < (mvfderiv J F x₀ : V →L[ℝ] ℝ) (tangentCoordChange J x₀ x₀ x₀ N₀)
  rwa [tangentCoordChange_self (I := J) (mem_extChartAt_source _)]

/-- **The orientation of a regular level set.**  A manifold immersed into the zero set of a
function `F` on an oriented manifold of one dimension more, at whose points `dF ≠ 0`, has an
orientation which, followed by a vector on which `dF` is positive, is that of the manifold. -/
theorem Orientation.exists_coorientation (o : Orientation J P) {ι : Y → P} {F : P → ℝ}
    (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (hι : ContMDiff I J 1 ι) (hF : ContMDiff J 𝓘(ℝ, ℝ) 1 F) (hFι : ∀ y, F (ι y) = 0)
    (hinj : ∀ y, Injective (mfderiv I J ι y)) (hreg : ∀ y, mvfderiv J F (ι y) ≠ 0)
    (hdim : finrank ℝ E + 1 = finrank ℝ V) :
    ∃ R : Orientation I Y, ∀ (y : Y) (N : V), 0 < (mvfderiv J F (ι y) : V →L[ℝ] ℝ) N →
      CarriesOrientation (E := E × ℝ) (E' := V) (_root_.Orientation.prod (R := ℝ)
        (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from R.toFun y) w₁)
        (o.toFun (ι y)) (normalExtension (E := E) (E' := V) (mfderiv I J ι y) N) := by
  have hex : ∀ y, ∃! R : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      ∀ N : V, 0 < (mvfderiv J F (ι y) : V →L[ℝ] ℝ) N →
        CarriesOrientation (E := E × ℝ) (E' := V) (_root_.Orientation.prod R w₁) (o.toFun (ι y))
          (normalExtension (E := E) (E' := V) (mfderiv I J ι y) N) := fun y =>
    existsUnique_coorientation (E := E) (E' := V) (ι := (mfderiv I J ι y : E →L[ℝ] V))
      (φ := (mvfderiv J F (ι y) : V →L[ℝ] ℝ)) (hinj y)
      (mvfderiv_mfderiv_eq_zero hι hF hFι y) (hreg y) hdim w₁ (o.toFun (ι y))
  choose R hR hRu using hex
  refine ⟨{ toFun := R, locally_const := fun y₀ => ?_ }, hR⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N : V, 0 < (mvfderiv J F (ι y₀) : V →L[ℝ] ℝ) N := by
    let φ : V →L[ℝ] ℝ := mvfderiv J F (ι y₀)
    obtain ⟨N, hN⟩ := ContinuousLinearMap.exists_ne_zero (show φ ≠ 0 from hreg y₀)
    rcases hN.lt_or_gt with h | h
    · exact ⟨-N, lt_of_lt_of_eq (neg_pos.2 h) (φ.map_neg N).symm⟩
    · exact ⟨N, h⟩
  filter_upwards [o.eventually_carriesOrientation_normalExtension (hι y₀) w₁ (hR y₀ N₀ hN₀),
    hι.continuous.continuousAt.eventually
      (eventually_mvfderiv_tangentCoordChange_pos (hF (ι y₀)) hN₀)] with y ⟨B, hB, hBR⟩ hy
  refine ⟨B, hB, ?_⟩
  have hR' : _root_.Orientation.map (Fin (finrank ℝ E)) B
      (_root_.Orientation.map (Fin (finrank ℝ E)) B.symm (R y₀)) = R y₀ := by
    simp only [← _root_.Orientation.map_symm, Equiv.apply_symm_apply]
  rw [eq_of_orientation_prod_eq ((hR y _ hy).eq_left (hBR _ hR'))]
  exact hR'

end Manifolds

end Manifold
