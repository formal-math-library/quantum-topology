/-
Existence and uniqueness of the kappa classes of a surface with one boundary circle.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.Torus
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.ModEquiv
import Canon.Lemmas.StableMappingClass.FibreIntegral.FundamentalClass
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.StableMappingClass.Kappa.Integral
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.EulerModel
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.TwistModel
import Canon.Lemmas.StableMappingClass.Kappa.SplitKappa
import Canon.StableMappingClass.Kappa

/-!
# The kappa classes in the model

A marking of a surface of genus at least two with one boundary circle turns the universal bundle
of capped surfaces, whatever the gluing, the point and the capping, into one bundle of the model
with one Euler class.  So the kappa classes are those of that bundle, and each exists exactly
once, as the Euler class of the model has the value `±(2 - 2g)` on a cycle of the fibre.

## Main results

* `StableMappingClass.exists_markedModel`: the marking, with the twist.
* `StableMappingClass.isKappaClass_iff_model`: the classes are those of the model.
* `StableMappingClass.existsUnique_isKappaClass`: existence and uniqueness.
-/

open Set Function groupCohomology CategoryTheory
open scoped Manifold ContDiff
open FundamentalGroup (circleLoop circleClass fromPath)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (pointedAct pointedGroup pointMap wordTwist)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {g i : ℕ}

omit [T2Space S] [CompactSpace S] in
variable (o) in
/-- A surface with one boundary circle has a marking in which the mapping classes are the
stabiliser of the surface word and a left boundary twist is the twist about it up to its sign. -/
theorem exists_markedModel (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) :
    ∃ (c : C(Circle, S)) (hx : c 1 ∈ (𝓡∂ 2).boundary S)
      (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
      (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g) (t : Surface.Mod o (∅ : Set S))
      (ε : ℤˣ),
      Injective c ∧ range c = (𝓡∂ 2).boundary S ∧
        μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g ∧
        (∀ φ, (E φ : MulAut _) = markedAction hx μ φ) ∧
        IsLeftBoundaryTwist o t ∧
        markedAction hx μ t = MulAut.conj (surfaceRelator g ^ (ε : ℤ)) := by
  obtain ⟨c, hci, hcr⟩ := Assembly.exists_boundaryCircle_of_isOfType o hS
  have hx : c 1 ∈ (𝓡∂ 2).boundary S := hcr.subset (mem_range_self 1)
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci fun z => hcr.subset (mem_range_self z)
  obtain ⟨E, hE⟩ := exists_modEquiv (o := o) hS hg hx μ c rfl hci hcr (ε := 1)
    (by simpa [circleClass] using hμ)
  obtain ⟨t, ht⟩ := exists_isLeftBoundaryTwist_of_isOfType o hS
  obtain ⟨ε, hε⟩ := exists_markedAction_leftTwist hS hci hcr hx μ hμ ht
  exact ⟨c, hx, μ, E, t, ε, hci, hcr, hμ, hE, ht, hε⟩

/-- Over a surjection with kernel a surface group, a class integrating with value `2 - 2g` starts
at a fundamental class of the fibre. -/
theorem IsKappaIntegral.exists_isFibreIntegral {G B : Type} [Group G] [Group B] {p : B →* G}
    {ev : groupCohomology (Rep.trivial ℚ B ℚ) 2}
    {κ : groupCohomology (Rep.trivial ℚ G ℚ) (2 * i)} (h : IsKappaIntegral p ev g i κ)
    (hp : Surjective p) (hg : 2 ≤ g) (e : Surface.surfaceGroup g ≃* p.ker) :
    ∃ T : ∀ n, (Fin n → G) → FibreChain ℚ G B (n + 2),
      IsFibreValue p ev (T 0 ![]) (2 - 2 * (g : ℚ)) ∧ IsFibreIntegral p T (cupPow ev i) κ := by
  obtain ⟨T, hv, hint⟩ := h
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ (by omega : 1 ≤ g) e
  have hr : (2 - 2 * (g : ℚ)) ≠ 0 := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    intro h
    linarith
  exact ⟨T, hv, fun _ hz => exists_fibreBoundary_eq_sub_smul hp e₂ hr hv hz,
    fun _ _ hd => eq_zero_of_fibreBoundary_eq_smul hr hv hd, hint⟩

/-- **The kappa classes are those of the bundle of the model.** -/
theorem isKappaClass_iff_model (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hx : c 1 ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx μ φ) (hT : Closing.TwistKernel g)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) {ε : ℤˣ}
    (hεt : markedAction hx μ t = MulAut.conj (surfaceRelator g ^ (ε : ℤ)))
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ)
    (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)) :
    IsKappaClass o g i κ ↔
      IsKappaIntegral
        (B := Kappa.SurfaceBundle ((pointedAct g).rangeRestrict.comp E.toMonoidHom))
        SemidirectProduct.rightHom
        (((ε : ℤ) : ℚ) • groupCohomology.map (pointMap hT _) (𝟙 (Rep.trivial ℚ _ ℚ)) 2 ψ)
        g i κ := by
  constructor
  · rintro ⟨S', i₁, i₂, i₃, Sg, x, cap, -, -, -, -, e, hge, hxe, hcap, ev, hev, r, ⟨-, rfl⟩, T, hv,
      -, -, hint⟩
    have := Sg.isOfType.t2Space
    obtain ⟨Φ, hΦ, -, hpull⟩ := exists_eulerModel hS Sg.isOfType hg hge hxe hcap hci hcr hx μ hμ E
      hE hT ht hεt hψ
    rw [← hpull ev hev]
    refine IsKappaIntegral.push (ψ := Φ.symm.toMonoidHom)
      (MonoidHom.ext fun y => ?_) (p' := bundleProj o Sg.orientation x cap) ?_
    · obtain ⟨z, rfl⟩ := Φ.surjective y
      exact ((congrArg SemidirectProduct.rightHom (Φ.symm_apply_apply z)).trans
        (DFunLike.congr_fun hΦ z).symm)
    · rw [map_hom_comp, show Φ.toMonoidHom.comp Φ.symm.toMonoidHom = MonoidHom.id _ from
        MonoidHom.ext Φ.apply_symm_apply, groupCohomology.map_id]
      exact ⟨T, hv, hint⟩
  · intro hκ
    let Sg : Surface.ClosedOriented (Canon.HandlebodyProfile.Surface g) g :=
      ⟨QuantumRep.closedModelOrientation g, isOfType_closedModel g⟩
    have := Sg.isOfType.t2Space
    have := Sg.isOfType.compactSpace
    have : Nonempty S := ⟨c 1⟩
    obtain ⟨e, he⟩ := exists_isGluingOn_disc (o := o) Sg.orientation hS Sg.isOfType
    obtain ⟨x, hxe⟩ : ∃ x, x ∉ range e := by
      by_contra h
      push Not at h
      obtain ⟨y, hy⟩ := he.isOfType.connectedSpace.toNonempty
      simp [eq_univ_of_forall h] at hy
    obtain ⟨cap, hcap, -⟩ := he.existsUnique_isPointedExtensionHom
      (disjoint_range_boundary_of_boundaryless _) hxe
    obtain ⟨Φ, hΦ, ⟨ev, hev⟩, hpull⟩ := exists_eulerModel hS Sg.isOfType hg he hxe hcap hci hcr hx
      μ hμ E hE hT ht hεt hψ
    refine ⟨_, _, _, _, Sg, x, cap, e, he, hxe, hcap, e, he, hxe, hcap, ev, hev, _, ⟨hg, rfl⟩, ?_⟩
    rw [← hpull ev hev] at hκ
    have hproj : ∀ y, bundleProj o Sg.orientation x cap (Φ y) = y.right :=
      fun y => DFunLike.congr_fun hΦ y
    refine (hκ.push hΦ).exists_isFibreIntegral (fun a => ⟨Φ ⟨1, a⟩, hproj _⟩) hg
      ((((MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
        (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)).trans
          (Φ.subgroupMap _)).trans (MulEquiv.subgroupCongr ?_))
    rw [← hΦ, ← MonoidHom.comap_ker]
    exact Subgroup.map_comap_eq_self_of_surjective Φ.surjective _

/-- **Each kappa class exists exactly once** on a surface of genus at least two with one boundary
circle. -/
theorem existsUnique_isKappaClass (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) (i : ℕ) :
    ∃! κ, IsKappaClass o g i κ := by
  obtain ⟨c, hx, μ, E, t, ε, hci, hcr, hμ, hE, ht, hεt⟩ := exists_markedModel o hS hg
  have hT := twistKernel_of_mulEquiv hS hg hcr hx μ hμ E hE
  obtain ⟨ψ, hψ⟩ := exists_isExtensionClass (k := ℚ) (pointedAct g).rangeRestrict_surjective
    Kappa.wordTwist_mem_center (Kappa.not_isOfFinOrder_wordTwist hg) (Kappa.ker_pointedAct hT)
  obtain ⟨B, hB⟩ := Kappa.exists_splitChains E.toMonoidHom
  obtain ⟨_, T, ⟨hz, f, hf, hfz⟩, -⟩ := (Kappa.exists_splitKappa E.toMonoidHom hT hψ hB).1 0
  have hr : (2 - 2 * (g : ℚ)) ≠ 0 := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    intro h
    linarith
  refine (existsUnique_congr fun κ => ?_).2 (existsUnique_isKappaIntegral
    (p := (SemidirectProduct.rightHom : Kappa.SurfaceBundle _ →* _))
    SemidirectProduct.rightHom_surjective (g := g) (by omega)
    ((MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
      (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom))
    (ev := ((ε : ℤ) : ℚ) • groupCohomology.map
      (pointMap hT ((pointedAct g).rangeRestrict.comp E.toMonoidHom))
      (𝟙 (Rep.trivial ℚ _ ℚ)) 2 ψ)
    ⟨_, ((ε : ℤ) : ℚ) * (2 - 2 * (g : ℚ)), mul_ne_zero (by simp) hr, hz, ((ε : ℤ) : ℚ) • f,
      by rw [map_smul, hf]; rfl, ?_⟩ i)
  · exact isKappaClass_iff_model hS hg hci hcr hx μ hμ E hE hT ht hεt hψ κ
  · rw [map_smul, ← hfz]
    simp only [chainEval, Finsupp.lsum_apply, Finsupp.sum, Pi.smul_apply, smul_eq_mul,
      LinearMap.toSpanSingleton_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

end StableMappingClass
