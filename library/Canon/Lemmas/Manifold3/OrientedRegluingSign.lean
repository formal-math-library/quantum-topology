import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalSign
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Manifold3.OrientedRegluing

/-!
# Orientations of reglued manifolds

The local sign of a continuous injective map is carried by maps whose differential preserves
orientation, and a homeomorphism which preserves orientation on a dense set preserves it
everywhere.  Two regluings of the same pieces by the same map are matched by a homeomorphism
which carries pieces to pieces, and this homeomorphism preserves orientation.

## Main results

* `Manifold3.hasLocalSign_comp_of_preservesAt`: the sign of a composite;
* `Manifold3.homeomorphPreserves_of_dense`: preserving on a dense set is preserving;
* `Manifold3.IsOrientedRegluing.exists_homeomorphPreserves`: one regluing up to oriented
  homeomorphism.
-/

open Set Topology Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {oX : Manifold.Orientation (𝓡 3) X} {oY : Manifold.Orientation (𝓡 3) Y}

/-- A map preserving orientation at `f y` does not change the local sign of `f` at `y`. -/
theorem hasLocalSign_comp_of_preservesAt {f : EuclideanSpace ℝ (Fin 3) → X} {g : X → Y}
    {y : EuclideanSpace ℝ (Fin 3)} {s : ℤ} (h : oX.HasLocalSign f y s)
    (hf : ContinuousAt f y) (hg : oX.PreservesAt oY g (f y))
    (hgd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (f y)) : oY.HasLocalSign (g ∘ f) y s := by
  obtain ⟨A, hA, hop⟩ := h
  obtain ⟨D, hD, hDo⟩ := hg
  let D₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := D
  have hDo' : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) D₀
      (oX.toFun (f y)) = oY.toFun (g (f y)) :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hDo
  refine ⟨A.trans D₀, ?_, ?_⟩
  · rcases hA with ⟨hs, e⟩ | ⟨hs, e⟩
    · refine Or.inl ⟨hs, ?_⟩
      exact (Manifold.Orientation.map_trans_apply A D₀ _).trans
        ((congrArg (_root_.Orientation.map _ D₀) e).trans hDo')
    · refine Or.inr ⟨hs, ?_⟩
      exact (Manifold.Orientation.map_trans_apply A D₀ _).trans
        ((congrArg (_root_.Orientation.map _ D₀) e).trans
          ((_root_.Orientation.map_neg D₀ _).trans (congrArg Neg.neg hDo')))
  · set φ := extChartAt (𝓡 3) (f y) with hφ
    set ψ := extChartAt (𝓡 3) (g (f y)) with hψ
    set p : EuclideanSpace ℝ (Fin 3) := A.symm (φ (f y)) with hp
    let Dl : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) g (f y)
    let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
      (A.trans D₀).symm.toContinuousLinearEquiv (ψ (g (φ.symm (A.toContinuousLinearEquiv z))))
    have hAp : A.toContinuousLinearEquiv p = φ (f y) := A.apply_symm_apply _
    have hW : HasFDerivAt (fun z => ψ (g (φ.symm z))) Dl (φ (f y)) := by
      have := (hgd.mdifferentiableAt (by simp)).hasMFDerivAt.2
      simp only [writtenInExtChartAt, Function.comp_def] at this
      exact this.hasFDerivAt (by simp)
    have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p := by
      refine ((((A.trans D₀).symm.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt).comp p
          (HasFDerivAt.comp (g := fun z => ψ (g (φ.symm z))) p (hAp.symm ▸ hW)
            (A.toContinuousLinearEquiv :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      show (A.trans D₀).symm (Dl (A v)) = v
      have : Dl (A v) = D₀ (A v) := (hD (A v)).symm
      rw [this]
      exact (A.trans D₀).symm_apply_apply v
    have hsm : ∀ᶠ u in 𝓝 (f y), ContinuousAt g u :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hgd.of_le (by simp))).mono
        fun u hu => hu.continuousAt
    have hψs : ∀ᶠ u in 𝓝 (f y), g u ∈ ψ.source :=
      hgd.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (g (f y)))
    have hlim : Tendsto (fun z => φ.symm (A.toContinuousLinearEquiv z)) (𝓝 p) (𝓝 (f y)) := by
      have h1 : ContinuousAt φ.symm (A.toContinuousLinearEquiv p) := by
        rw [hAp]
        exact continuousAt_extChartAt_symm (f y)
      have := h1.comp A.toContinuousLinearEquiv.continuous.continuousAt
      rw [ContinuousAt, Function.comp_apply, hAp, extChartAt_to_inv (f y)] at this
      exact this
    have hTc : ∀ᶠ z in 𝓝 p, ContinuousAt T z := by
      have ht : φ.target ∈ 𝓝 (A.toContinuousLinearEquiv p) :=
        hAp.symm ▸ (isOpen_extChartAt_target (f y)).mem_nhds (mem_extChartAt_target _)
      filter_upwards [hlim.eventually (hsm.and hψs),
        A.toContinuousLinearEquiv.continuous.continuousAt.preimage_mem_nhds ht] with z hz hzt
      have h1 : ContinuousAt (fun z => φ.symm (A.toContinuousLinearEquiv z)) z :=
        ((continuousOn_extChartAt_symm (f y)).continuousAt
          ((isOpen_extChartAt_target (f y)).mem_nhds hzt)).comp
          A.toContinuousLinearEquiv.continuous.continuousAt
      have h2 : ContinuousAt (fun z => g (φ.symm (A.toContinuousLinearEquiv z))) z :=
        ContinuousAt.comp (g := g) hz.1 h1
      exact (A.trans D₀).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
        (ContinuousAt.comp (g := ψ) ((continuousOn_extChartAt _).continuousAt
          ((isOpen_extChartAt_source _).mem_nhds hz.2)) h2)
    have h6 : IsOrientationPreservingAt T p := isOrientationPreservingAt_of_hasFDerivAt_id hT hTc
    refine (IsOrientationPreservingAt.comp (g := fun z => A.symm (φ (f z))) h6 hop).congr ?_
    filter_upwards [hf.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) (f y))] with z hz
    show (A.trans D₀).symm (ψ (g (φ.symm (A (A.symm (φ (f z))))))) = _
    rw [A.apply_symm_apply, φ.left_inv hz]
    rfl

omit [IsManifold (𝓡 3) ∞ X] in
/-- The preimage of a dense set under an injective continuous map of an open set of space into a
3-manifold is dense in that open set. -/
theorem exists_mem_preimage_of_dense {U : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → X} (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U) {W : Set X} (hW : Dense W)
    {p : EuclideanSpace ℝ (Fin 3) → Prop} (hp : ∀ᶠ z in 𝓝 y, p z) :
    ∃ z ∈ U, f z ∈ W ∧ p z := by
  obtain ⟨V, hVp, hVo, hyV⟩ := eventually_nhds_iff.1 hp
  set φ := extChartAt (𝓡 3) (f y) with hφ
  let V₀ := U ∩ f ⁻¹' φ.source ∩ V
  have hV₀ : IsOpen V₀ :=
    (hc.isOpen_inter_preimage hU (isOpen_extChartAt_source (f y))).inter hVo
  have hGc : ContinuousOn (φ ∘ f) V₀ := (continuousOn_extChartAt (f y)).comp
    (hc.mono fun z hz => hz.1.1) fun z hz => hz.1.2
  have hGi : InjOn (φ ∘ f) V₀ := fun a ha b hb e =>
    hi ha.1.1 hb.1.1 (φ.injOn ha.1.2 hb.1.2 e)
  have ho : IsOpen ((φ ∘ f) '' V₀) := Brouwer.isOpen_image_of_injOn hV₀ hGc hGi
  have hO : IsOpen (φ.source ∩ φ ⁻¹' ((φ ∘ f) '' V₀)) :=
    (continuousOn_extChartAt (f y)).isOpen_inter_preimage (isOpen_extChartAt_source (f y)) ho
  obtain ⟨w, hw, ⟨hws, z, hz, hzw⟩⟩ := hW.exists_mem_open hO
    ⟨f y, mem_extChartAt_source _, y, ⟨⟨hy, mem_extChartAt_source _⟩, hyV⟩, rfl⟩
  exact ⟨z, hz.1.1, (φ.injOn hz.1.2 hws hzw).symm ▸ hw, hVp z hz.2⟩

/-- A homeomorphism of oriented 3-manifolds which is differentiable and preserves orientation on
a dense set preserves orientation. -/
theorem homeomorphPreserves_of_dense {Φ : X ≃ₜ Y} {W : Set X} (hW : Dense W)
    (hd : ∀ x ∈ W, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ x ∧ oX.PreservesAt oY Φ x) :
    oX.HomeomorphPreserves oY Φ := by
  refine FiniteTypeFoundations.homeomorphPreserves_of_hasLocalSign fun U f hU hc hi y hy hs => ?_
  have hc' : ContinuousOn (Φ ∘ f) U := Φ.continuous.comp_continuousOn hc
  have hi' : InjOn (Φ ∘ f) U := fun a ha b hb e => hi ha hb (Φ.injective e)
  obtain ⟨s, hs'⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) oY hU hc' hi' hy
  obtain ⟨z, hz, hzW, h1, h2⟩ := exists_mem_preimage_of_dense hU hc hi hy hW
    ((hs.eventually hU hc hi hy).and (hs'.eventually hU hc' hi' hy))
  obtain rfl := h2.unique hU hc' hi' hz (hasLocalSign_comp_of_preservesAt h1
    (hc.continuousAt (hU.mem_nhds hz)) (hd _ hzW).2 (hd _ hzW).1)
  exact hs'

variable {H₁ H₂ : Set X}

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}

/-- **One oriented regluing.** Two oriented manifolds obtained by the same regluing are related
by an orientation-preserving homeomorphism. -/
theorem IsOrientedRegluing.exists_homeomorphPreserves (h : IsOrientedRegluing oX H₁ H₂ ψ oY)
    (h' : IsOrientedRegluing oX H₁ H₂ ψ oZ) :
    ∃ Φ : Y ≃ₜ Z, oY.HomeomorphPreserves oZ Φ := by
  classical
  obtain ⟨hs, hψ, j₁, j₂, e₁, e₂, hu, hi, hg, hr, hl⟩ := h
  obtain ⟨-, -, k₁, k₂, f₁, f₂, hu', hi', hg', hr', hl'⟩ := h'
  let q : ↥H₁ ⊕ ↥H₂ → Y := Sum.elim (H₁.domRestrict j₁) (H₂.domRestrict j₂)
  let q' : ↥H₁ ⊕ ↥H₂ → Z := Sum.elim (H₁.domRestrict k₁) (H₂.domRestrict k₂)
  have surj : ∀ {W : Type} (a b : X → W), a '' H₁ ∪ b '' H₂ = univ →
      Function.Surjective (Sum.elim (H₁.domRestrict a) (H₂.domRestrict b)) := fun a b hab w => by
    rcases (hab ▸ mem_univ w : w ∈ a '' H₁ ∪ b '' H₂) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    exacts [⟨Sum.inl ⟨x, hx⟩, rfl⟩, ⟨Sum.inr ⟨x, hx⟩, rfl⟩]
  have same : ∀ {W W' : Type} (a b : X → W) (a' b' : X → W'),
      Function.Injective (H₁.domRestrict a) → Function.Injective (H₂.domRestrict b) →
      a '' H₁ ∩ b '' H₂ = a '' (H₁ ∩ H₂) → (∀ x : ↥(H₁ ∩ H₂), a x = b (ψ x)) →
      (∀ x : ↥(H₁ ∩ H₂), a' x = b' (ψ x)) →
      ∀ u v, Sum.elim (H₁.domRestrict a) (H₂.domRestrict b) u =
          Sum.elim (H₁.domRestrict a) (H₂.domRestrict b) v →
        Sum.elim (H₁.domRestrict a') (H₂.domRestrict b') u =
          Sum.elim (H₁.domRestrict a') (H₂.domRestrict b') v := by
    intro W W' a b a' b' ha hb hab hab₁ hab₂
    have key : ∀ (x : ↥H₁) (y : ↥H₂), a x = b y → a' x = b' y := fun x y e => by
      obtain ⟨z, hz, hzx⟩ := hab.subset ⟨mem_image_of_mem a x.2, y, y.2, e.symm⟩
      obtain rfl : (⟨z, hz.1⟩ : ↥H₁) = x := ha hzx
      obtain rfl : (⟨ψ ⟨z, hz⟩, (ψ ⟨z, hz⟩).2.2⟩ : ↥H₂) = y :=
        hb ((hab₁ ⟨z, hz⟩).symm.trans e)
      exact hab₂ ⟨z, hz⟩
    rintro (x | x) (y | y) e
    · rw [show x = y from ha e]
    · exact key x y e
    · exact (key y x e.symm).symm
    · rw [show x = y from hb e]
  have hqs := surj j₁ j₂ hu
  have hqs' := surj k₁ k₂ hu'
  have hcl : ∀ {W : Type} [TopologicalSpace W] (a b : X → W),
      IsClosedEmbedding (H₁.domRestrict a) → IsClosedEmbedding (H₂.domRestrict b) →
      Function.Surjective (Sum.elim (H₁.domRestrict a) (H₂.domRestrict b)) →
      IsQuotientMap (Sum.elim (H₁.domRestrict a) (H₂.domRestrict b)) := fun a b ha hb hab =>
    (ha.isClosedMap.sumElim hb.isClosedMap).isQuotientMap (ha.continuous.sumElim hb.continuous)
      hab
  let F : Y → Z := fun w => q' (hqs w).choose
  let G : Z → Y := fun w => q (hqs' w).choose
  have hF : ∀ u, F (q u) = q' u := fun u =>
    same j₁ j₂ k₁ k₂ e₁.injective e₂.injective hi hg hg' _ _ (hqs (q u)).choose_spec
  have hG : ∀ u, G (q' u) = q u := fun u =>
    same k₁ k₂ j₁ j₂ f₁.injective f₂.injective hi' hg' hg _ _ (hqs' (q' u)).choose_spec
  have hFc : Continuous F := (hcl j₁ j₂ e₁ e₂ hqs).continuous_iff.2 (by
    rw [show F ∘ q = q' from funext hF]
    exact f₁.continuous.sumElim f₂.continuous)
  have hGc : Continuous G := (hcl k₁ k₂ f₁ f₂ hqs').continuous_iff.2 (by
    rw [show G ∘ q' = q from funext hG]
    exact e₁.continuous.sumElim e₂.continuous)
  let Φ : Y ≃ₜ Z :=
    { toFun := F
      invFun := G
      left_inv := fun w => by obtain ⟨u, rfl⟩ := hqs w; rw [hF, hG]
      right_inv := fun w => by obtain ⟨u, rfl⟩ := hqs' w; rw [hG, hF]
      continuous_toFun := hFc
      continuous_invFun := hGc }
  -- the interiors of the pieces fill a dense set
  have hdense : Dense (j₁ '' interior H₁ ∪ j₂ '' interior H₂) := by
    have hsub : ∀ w ∈ j₁ '' (H₁ ∩ H₂), w ∈ closure (j₁ '' interior H₁) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc, hcx⟩ := hs.2.2.2.2
      have hcont : Continuous fun t : ℝ => c (⟨x, hx⟩, t) :=
        hc.continuous.comp (continuous_const.prodMk continuous_id)
      have hmem : x ∈ closure (interior H₁) := by
        have h0 : Tendsto (fun t : ℝ => c (⟨x, hx⟩, t)) (𝓝[<] 0) (𝓝 x) := by
          have := hcont.tendsto 0
          rw [(hcx ⟨x, hx⟩).1] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto h0 (eventually_nhdsWithin_of_forall fun t (ht : t < 0) => ?_)
        refine mem_interior.2 ⟨H₂ᶜ, fun u hu' => ?_, hs.2.1.isOpen_compl,
          fun hh => absurd (((hcx ⟨x, hx⟩).2 t).2.1 hh) (not_le.2 ht)⟩
        exact (hs.2.2.1 ▸ mem_univ u : u ∈ H₁ ∪ H₂).resolve_right hu'
      exact ((continuousOn_iff_continuous_domRestrict.2 e₁.continuous) x hx.1).mono interior_subset
        |>.mem_closure_image hmem
    intro w
    rcases (hu ▸ mem_univ w : w ∈ j₁ '' H₁ ∪ j₂ '' H₂) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · by_cases hx2 : x ∈ H₂
      · exact closure_mono subset_union_left (hsub _ ⟨x, ⟨hx, hx2⟩, rfl⟩)
      · refine subset_closure (Or.inl ⟨x, mem_interior.2 ⟨H₂ᶜ, fun u hu' => ?_,
          hs.2.1.isOpen_compl, hx2⟩, rfl⟩)
        exact (hs.2.2.1 ▸ mem_univ u : u ∈ H₁ ∪ H₂).resolve_right hu'
    · by_cases hx1 : x ∈ H₁
      · have hmem : j₂ x ∈ j₁ '' (H₁ ∩ H₂) := by
          obtain ⟨z, hz⟩ := hψ.bijective.2 ⟨x, hx1, hx⟩
          exact ⟨z, z.2, (hg z).trans (congrArg j₂ (congrArg Subtype.val hz))⟩
        exact closure_mono subset_union_left (hsub _ hmem)
      · refine subset_closure (Or.inr ⟨x, mem_interior.2 ⟨H₁ᶜ, fun u hu' => ?_,
          hs.1.isOpen_compl, hx1⟩, rfl⟩)
        exact (hs.2.2.1 ▸ mem_univ u : u ∈ H₁ ∪ H₂).resolve_left hu'
  refine ⟨Φ, homeomorphPreserves_of_dense hdense ?_⟩
  have step : ∀ (S : Set X) (j : X → Y) (k : X → Z),
      (∀ x ∈ interior S, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x ∧ oX.PreservesAt oY j x) →
      (∀ x ∈ interior S, ContMDiffAt (𝓡 3) (𝓡 3) ∞ k x ∧ oX.PreservesAt oZ k x) →
      (∀ x ∈ S, Φ (j x) = k x) → ∀ x ∈ interior S,
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ (j x) ∧ oY.PreservesAt oZ Φ (j x) := by
    intro S j k hj hk hjk x hx
    have hn : ∀ᶠ u in 𝓝 x, u ∈ interior S := isOpen_interior.mem_nhds hx
    have lj : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j x := (hj x hx).2.isLocalDiffeomorphAt
      (BoundarylessManifold.isInteriorPoint' x) (hn.mono fun u hu => (hj u hu).1)
    have lk : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k x := (hk x hx).2.isLocalDiffeomorphAt
      (BoundarylessManifold.isInteriorPoint' x) (hn.mono fun u hu => (hk u hu).1)
    have he : ∀ᶠ u in 𝓝 x, Φ (j u) = k u := hn.mono fun u hu => hjk u (interior_subset hu)
    have lΦ := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq lj lk he
    refine ⟨lΦ.contMDiffAt, (hj x hx).2.of_comp_right ?_
      (lΦ.contMDiffAt.mdifferentiableAt (by simp)) ((hj x hx).1.mdifferentiableAt (by simp))⟩
    exact (hk x hx).2.congr_of_eventuallyEq (he.mono fun u hu => hu.symm)
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact step H₁ j₁ k₁ hl hl' (fun u hu => hF (Sum.inl ⟨u, hu⟩)) x hx
  · exact step H₂ j₂ k₂ hr hr' (fun u hu => hF (Sum.inr ⟨u, hu⟩)) x hx

end Manifold3

end
