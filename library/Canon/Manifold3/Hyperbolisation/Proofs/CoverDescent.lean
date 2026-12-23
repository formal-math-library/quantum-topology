/-
A hyperbolic structure on a finite regular cover gives a discrete faithful representation.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Hyperbolic.Orientation.LocalLift
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopManifold.Boundary
import Canon.Hyperbolic.FiniteVolume
import Canon.Manifold.Orientation
import Canon.Manifold3.Hyperbolisation.Proofs.DescentOrientation

/-!
# Descent from a finite regular cover

Let a compact orientable 3-manifold have a finite regular cover with a complete hyperbolic
structure of finite volume on its interior.  The universal covering of the interior of the base is
then hyperbolic space; its deck transformations preserve orientation, and conjugate the group of
the cover as Mostow–Prasad rigidity makes isometries do.  So the fundamental group of the base
has a discrete faithful representation by Möbius transformations.

## Main results

* `Manifold3.exists_representation_of_finite_cover`
-/

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold3

/-- In a manifold the complement of the boundary is the interior. -/
theorem compl_boundary_eq_interior {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] :
    (TopManifold.boundary 3 M)ᶜ = (𝓡∂ 3).interior M := by
  rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]

/-- The inclusion of the interior induces a bijection of fundamental groups. -/
theorem bijective_map_interior {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (y : ↥(TopManifold.boundary 3 M)ᶜ) :
    Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(TopManifold.boundary 3 M)ᶜ, M)) y) := by
  obtain ⟨e, he, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 3) (F := M)
  let h := (Homeomorph.setCongr (compl_boundary_eq_interior (M := M))).toHomotopyEquiv.trans e
  have hh : h.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext fun z => he _
  have hb := (FundamentalGroup.mulEquivOfHomotopyEquiv h y).bijective
  have hmap : Bijective (FundamentalGroup.map h.toFun y) := hb
  rw [hh] at hmap
  exact hmap

/-- **Descent from a finite regular cover.**  If the interior of a finite regular cover of a
compact orientable 3-manifold with torsion-free group carries a complete hyperbolic structure of
finite volume, the group of the manifold has a discrete faithful representation by Möbius
transformations. -/
theorem exists_representation_of_finite_cover {M M' : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
    [ConnectedSpace M'] (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (p : C(M', M))
    (hp : IsCoveringMap p) (hsurj : Surjective p) (x' : M')
    (N : Subgroup (FundamentalGroup M (p x'))) [N.Normal] [N.FiniteIndex]
    (hN : (FundamentalGroup.map p x').range = N)
    (htf : ∀ (g : FundamentalGroup M (p x')) (k : ℕ), 0 < k → g ^ k = 1 → g = 1)
    (hS : Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M')ᶜ) :
    ∃ ρ : FundamentalGroup M (p x') →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      Injective ρ ∧ ρ.range ≤ Hyperbolic.orientationPreserving ∧
      (∀ (c : Hyperbolic.UpperHalfSpace) (r : ℝ),
        {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace |
          g ∈ ρ.range ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite) ∧
      ∀ g ∈ ρ.range, ∀ q : Hyperbolic.UpperHalfSpace, g q = q → g = 1 := by
  set A := TopManifold.boundary 3 M with hA
  set A' := TopManifold.boundary 3 M' with hA'
  obtain ⟨S, hSo, -, -, hvol⟩ := hS
  have hpre : p ⁻¹' A = A' :=
    Set.ext fun y => TopManifold.mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph y
  -- the interiors
  let e' : ↥A'ᶜ ≃ₜ ↥(p ⁻¹' Aᶜ) := Homeomorph.setCongr (by rw [preimage_compl, hpre])
  let pW : C(↥A'ᶜ, ↥Aᶜ) :=
    ⟨fun y => Set.restrictPreimage Aᶜ p (e' y),
      (p.continuous.restrictPreimage).comp e'.continuous⟩
  have hpW : IsCoveringMap pW := (hp.restrictPreimage Aᶜ).comp_homeomorph e'
  have hproj := S.proj_isQuotientCoveringMap
  set q : Hyperbolic.UpperHalfSpace → ↥Aᶜ := fun z => pW (S.proj z) with hq
  have hqs : Surjective q := fun w => by
    obtain ⟨y, hy⟩ := hsurj w.1
    have hy' : y ∈ A'ᶜ := by
      rw [← hpre, mem_compl_iff, mem_preimage, hy]
      exact w.2
    obtain ⟨z, hz⟩ := hproj.surjective ⟨y, hy'⟩
    exact ⟨z, Subtype.ext (by rw [hq]; show p (S.proj z).1 = _; rw [hz, hy])⟩
  have hqh : IsLocalHomeomorph q := hpW.isLocalHomeomorph.comp hproj.isCoveringMap.isLocalHomeomorph
  have hsep : IsSeparatedMap q := T2Space.isSeparatedMap q
  -- the interior of the base
  let W : Opens M := ⟨Aᶜ, by
    rw [hA, TopManifold.boundary_eq_modelBoundary]
    exact (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥Aᶜ :=
    (inferInstance : ChartedSpace (EuclideanHalfSpace 3) W)
  have : IsManifold (𝓡∂ 3) ∞ ↥Aᶜ := (inferInstance : IsManifold (𝓡∂ 3) ∞ W)
  have : SecondCountableTopology ↥Aᶜ := inferInstance
  have hW : TopManifold.IsTopologicalManifold 3 ↥Aᶜ :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have : BoundarylessManifold (𝓡∂ 3) ↥Aᶜ := ⟨fun z =>
    (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val (u := W) (x := z)).2
      ((compl_boundary_eq_interior (M := M)).le z.2)⟩
  have hint : TopManifold.manifoldInterior 3 ↥Aᶜ = univ := by
    refine eq_univ_of_forall fun z => ?_
    intro _ hz
    have hz' : z ∈ (TopManifold.boundary 3 ↥Aᶜ)ᶜ := by
      rw [compl_boundary_eq_interior (M := ↥Aᶜ)]
      exact BoundarylessManifold.isInteriorPoint
    exact hz' hz
  obtain ⟨o₀⟩ := hor
  obtain ⟨o⟩ : Nonempty (TopManifold.Orientation 3 ↥Aᶜ) := by
    have h := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡∂ 3) (M := ↥Aᶜ)).1
      ⟨o₀.restrictOpens W⟩
    rwa [finrank_euclideanSpace_fin] at h
  -- the universal covering
  let x₀ : Hyperbolic.UpperHalfSpace := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  set y : ↥A'ᶜ := S.proj x₀ with hy
  set w : ↥Aᶜ := pW y with hw
  have : ConnectedSpace ↥Aᶜ := hqs.connectedSpace hqh.continuous
  have := hW.locallyPathConnectedSpace
  have := hW.pathConnectedSpace
  obtain ⟨E, _, _, u, hu, e₀, he₀⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (x₀ := w)
      (MulEquiv.inv' (FundamentalGroup ↥Aᶜ w)).toMonoidHom hW.semilocallySimplyConnected
  have : SimplyConnectedSpace E := hu.simplyConnectedSpace_of_bijective e₀ (by
    rw [he₀]; exact (MulEquiv.inv' _).bijective)
  have := hu.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  have hmon : ∀ γ : FundamentalGroup ↥Aᶜ w,
      γ⁻¹ • e₀.1 = hu.isCoveringMap.monodromy γ e₀ := fun γ =>
    (hu.fundamentalGroupToMulOpposite_apply_eq_Iff (e := e₀) (γ := γ)
      (g := MulOpposite.op γ⁻¹)).1 (by rw [he₀]; rfl)
  obtain ⟨ũ, ⟨hũ0, hũ⟩, -⟩ := hpW.existsUnique_continuousMap_lifts ⟨u, hu.continuous⟩ e₀.1 y
    e₀.2.symm
  have : LocallyPathConnectedSpace Hyperbolic.UpperHalfSpace :=
    hqh.locallyPathConnectedSpace
  obtain ⟨φ, ⟨hφ0, hφ⟩, -⟩ := hproj.isCoveringMap.existsUnique_continuousMap_lifts ũ e₀.1 x₀
    hũ0.symm
  obtain ⟨ψ, ⟨hψ0, hψ⟩, -⟩ := hu.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨q, hqh.continuous⟩ x₀ e₀.1 e₀.2
  have hqφ : ∀ z, q (φ z) = u z := fun z => by
    show pW (S.proj (φ z)) = u z
    rw [show S.proj (φ z) = ũ z from congrFun hφ z]
    exact congrFun hũ z
  have huψ : ∀ z, u (ψ z) = q z := congrFun hψ
  have hψφ : ∀ z, ψ (φ z) = z := congrFun
    (hu.isCoveringMap.eq_of_comp_eq (ψ.continuous.comp φ.continuous) continuous_id
      (funext fun z => (huψ (φ z)).trans (hqφ z)) e₀.1 (by simp [hφ0, hψ0]))
  have hqeq : ∀ {g₁ g₂ : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace},
      Continuous g₁ → Continuous g₂ → (∀ z, q (g₁ z) = q (g₂ z)) → ∀ a, g₁ a = g₂ a → g₁ = g₂ :=
    fun h₁ h₂ he a ha => hsep.eq_of_comp_eq hqh.isLocallyInjective h₁ h₂ (funext he) a ha
  have hφψ : ∀ z, φ (ψ z) = z := congrFun
    (hqeq (φ.continuous.comp ψ.continuous) continuous_id
      (fun z => (hqφ (ψ z)).trans (huψ z)) x₀ (by simp [hφ0, hψ0]))
  let G := FundamentalGroup ↥Aᶜ w
  have : ContinuousConstSMul G E := hu.toContinuousConstSMul
  let F : G → Hyperbolic.UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace := fun g =>
    { toFun := fun z => φ (g • ψ z)
      invFun := fun z => φ (g⁻¹ • ψ z)
      left_inv := fun z => by simp only [hψφ, inv_smul_smul, hφψ]
      right_inv := fun z => by simp only [hψφ, smul_inv_smul, hφψ]
      continuous_toFun := φ.continuous.comp (ψ.continuous.const_smul g)
      continuous_invFun := φ.continuous.comp (ψ.continuous.const_smul g⁻¹) }
  have hqF : ∀ g z, q (F g z) = q z := fun g z => by
    show q (φ (g • ψ z)) = q z
    rw [hqφ, hu.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩, huψ]
  have hFmul : ∀ g h z, F (g * h) z = F g (F h z) := fun g h z => by
    show φ ((g * h) • ψ z) = φ (g • ψ (φ (h • ψ z)))
    rw [hψφ, mul_smul]
  have hFinj : ∀ g g', F g x₀ = F g' x₀ → g = g' := fun g g' h => by
    have h' : g • e₀.1 = g' • e₀.1 := by
      have := congrArg ψ h
      change ψ (φ (g • ψ x₀)) = ψ (φ (g' • ψ x₀)) at this
      rwa [hψφ, hψφ, hψ0] at this
    exact hu.isCancelSMul.right_cancel _ _ _ h'
  -- the subgroup of the cover
  have hprojF : ∀ g, S.proj (F g x₀) = y → ∀ z, S.proj (F g z) = S.proj z := fun g hg =>
    congrFun (hpW.eq_of_comp_eq (hproj.continuous.comp (F g).continuous) hproj.continuous
      (funext fun z => hqF g z) x₀ hg)
  let H : Subgroup G :=
    { carrier := {g | ∀ z, S.proj (F g z) = S.proj z}
      one_mem' := fun z => by
        show S.proj (φ ((1 : G) • ψ z)) = _
        rw [one_smul, hφψ]
      mul_mem' := fun {a b} ha hb z => by rw [hFmul, ha, hb]
      inv_mem' := fun {a} ha z => by
        rw [← ha (F a⁻¹ z), ← hFmul, mul_inv_cancel]
        show S.proj (φ ((1 : G) • ψ z)) = _
        rw [one_smul, hφψ] }
  have hΓ : ∀ g ∈ H, ∃ γ : S.Γ, ∀ z, γ.1 z = F g z := fun g hg => by
    obtain ⟨γ, hγ⟩ := hproj.apply_eq_iff_mem_orbit.1 (hg x₀)
    refine ⟨γ, congrFun (hproj.isCoveringMap.eq_of_comp_eq γ.1.continuous (F g).continuous
      (funext fun z => ?_) x₀ hγ)⟩
    exact (hproj.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩).trans (hg z).symm
  choose θ hθ using fun g : H => hΓ g.1 g.2
  let e : H ≃* S.Γ := MulEquiv.ofBijective
    (MonoidHom.mk' θ fun a b => Subtype.ext (IsometryEquiv.ext fun z => by
      show (θ (a * b)).1 z = (θ a).1 ((θ b).1 z)
      rw [hθ, hθ, hθ]
      exact hFmul _ _ _))
    ⟨fun a b h => Subtype.ext (hFinj _ _ (by
      have h' : θ a = θ b := h
      rw [← hθ a, ← hθ b, h'])), fun γ => by
      have hq' : u (ψ (γ.1 x₀)) = u e₀.1 := by
        rw [huψ, e₀.2]
        exact congrArg pW (hproj.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩)
      obtain ⟨g, hg⟩ := hu.apply_eq_iff_mem_orbit.1 hq'
      change g • e₀.1 = ψ (γ.1 x₀) at hg
      have hx : F g x₀ = γ.1 x₀ := by
        show φ (g • ψ x₀) = _
        rw [hψ0, hg, hφψ]
      have hFγ : (F g : Hyperbolic.UpperHalfSpace → _) = γ.1 :=
        hqeq (F g).continuous γ.1.continuous (fun z => by
          rw [hqF]
          exact congrArg pW (hproj.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩).symm) x₀ hx
      have hgH : g ∈ H := fun z => by
        rw [hFγ]
        exact hproj.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩
      exact ⟨⟨g, hgH⟩, Subtype.ext (IsometryEquiv.ext fun z =>
        (hθ _ z).trans (congrFun hFγ z))⟩⟩
  -- it is the image of the group of the cover
  let j : G →* FundamentalGroup M w.1 :=
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Aᶜ, M)) w
  let j' : FundamentalGroup ↥A'ᶜ y →* FundamentalGroup M' y.1 :=
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A'ᶜ, M')) y
  have hH : H = ((FundamentalGroup.map p y.1).range).comap j := by
    have hH' : ∀ g : G, g ∈ H ↔ g ∈ (FundamentalGroup.map pW y).range := fun g => by
      have hm : ∀ g : G, g ∈ (FundamentalGroup.map pW y).range ↔
          hpW.monodromy g ⟨y, rfl⟩ = ⟨y, rfl⟩ := fun g => by
        rw [← hpW.mem_range_mapOfEq_iff ⟨y, rfl⟩ g]
        refine Iff.of_eq (congrArg (g ∈ ·) (congrArg MonoidHom.range (MonoidHom.ext fun d => ?_)))
        simp [FundamentalGroup.mapOfEq]
        rfl
      rw [← inv_mem_iff (H := (FundamentalGroup.map pW y).range), hm]
      have h1 : ∀ z, S.proj (φ z) = ũ z := congrFun hφ
      have h2 : ũ (hu.isCoveringMap.monodromy (g⁻¹ : G) e₀).1 =
          (hpW.monodromy (g⁻¹ : G) ⟨ũ e₀.1, (congrFun hũ e₀.1).trans e₀.2⟩).1 :=
        IsCoveringMap.map_monodromy hu.isCoveringMap hpW ũ.continuous (congrFun hũ) (g⁻¹ : G) e₀
      have h3 : S.proj (F g x₀) = (hpW.monodromy (g⁻¹ : G) ⟨y, rfl⟩).1 := by
        show S.proj (φ (g • ψ x₀)) = _
        rw [hψ0, h1, ← inv_inv g, hmon, inv_inv, h2]
        congr 3
      rw [Subtype.ext_iff, ← h3]
      exact ⟨fun h => h x₀, hprojF g⟩
    ext g
    rw [hH']
    show _ ↔ j g ∈ (FundamentalGroup.map p y.1).range
    constructor
    · rintro ⟨d, rfl⟩
      refine ⟨j' d, ?_⟩
      induction d using Path.Homotopic.Quotient.ind with | mk l => rfl
    · rintro ⟨d, hd⟩
      obtain ⟨d', rfl⟩ := (bijective_map_interior y).2 d
      refine ⟨d', (bijective_map_interior w).1 (Eq.trans ?_ hd)⟩
      induction d' using Path.Homotopic.Quotient.ind with | mk l => rfl
  have hM' : TopManifold.IsTopologicalManifold 3 M' := by
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      inferInstanceAs (SecondCountableTopology { x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0 })
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M'
    exact TopManifold.IsTopologicalManifold.of_chartedSpace
  have := hM'.pathConnectedSpace
  let r : Path x' y.1 := PathConnectedSpace.somePath _ _
  let Φ : FundamentalGroup M (p x') ≃* FundamentalGroup M w.1 :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath (r.map p.continuous)
  have hrange : (FundamentalGroup.map p y.1).range = N.map Φ.toMonoidHom := by
    rw [← hN]
    ext g
    constructor
    · rintro ⟨d, rfl⟩
      obtain ⟨d, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath r).surjective d
      exact ⟨_, ⟨d, rfl⟩, (FundamentalGroup.map_fundamentalGroupMulEquivOfPath p r d).symm⟩
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨_, FundamentalGroup.map_fundamentalGroupMulEquivOfPath p r d⟩
  let Ψ : FundamentalGroup M (p x') ≃* G :=
    Φ.trans (MulEquiv.ofBijective j (bijective_map_interior w)).symm
  have hHN : H = N.map Ψ.toMonoidHom := by
    rw [hH, hrange]
    ext g
    simp only [Subgroup.mem_comap, Subgroup.mem_map_equiv, Ψ, MulEquiv.symm_trans_apply,
      MulEquiv.symm_symm]
    rfl
  have : H.Normal := hHN ▸ Subgroup.Normal.map inferInstance _ Ψ.surjective
  have : H.FiniteIndex :=
    ⟨by
      rw [hHN]
      exact (Subgroup.index_map_equiv N Ψ).trans_ne Subgroup.FiniteIndex.index_ne_zero⟩
  have htfG : ∀ g : G, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 := fun g k hk h => by
    have := htf (Ψ.symm g) k hk (by rw [← map_pow, h, map_one])
    exact Ψ.symm.injective (this.trans (map_one _).symm)
  obtain ⟨ρ, hρ, hρH, S', hS', -⟩ :=
    Hyperbolic.exists_completeStructure_extension S hvol.ne htfG H e
  have hmoeb := Hyperbolic.range_le_moebius_range_of_preservesOrientation S hSo hvol H e ρ hρH F
    (fun g h z => by
      have h1 : ∀ a : H, ∀ z, (e a).1 z = F a.1 z := fun a z => hθ a z
      rw [h1, h1, ← hFmul, ← hFmul, MulAut.conjNormal_apply, inv_mul_cancel_right])
    (fun g => Hyperbolic.preservesStandardOrientation_of_comp_eq hW o hint hqh (F g) (hqF g))
  refine ⟨ρ.comp Ψ.toMonoidHom, hρ.comp Ψ.injective, ?_, ?_, ?_⟩ <;>
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 Ψ.surjective, ← MonoidHom.range_eq_map]
  · exact hmoeb
  · exact fun c r => hS' ▸ S'.properlyDiscontinuous c r
  · exact fun g hg z => S'.free g (hS'.symm ▸ hg) z

end Manifold3

end
