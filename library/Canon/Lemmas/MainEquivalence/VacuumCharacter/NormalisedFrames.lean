import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.Lemmas.MainEquivalence.Chart.FramesThroughPoints
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.MainEquivalence.Torsors.PointParameter
import Canon.Lemmas.MainEquivalence.Torsors.RootValues
import Canon.Lemmas.MainEquivalence.VacuumCharacter.ScaledCharts
import Canon.Lemmas.MainEquivalence.VacuumCharacter.SimplePoles
import Canon.Lemmas.MainEquivalence.VacuumUnique.SimpleForms

/-!
# Normalised frames of the torus bundle of the vacuum

The torus bundle `ρ(ω)` has a frame on two charts, of which only the second contains a given point,
such that the character of the stack of bundles with this torus bundle takes the simple pole at the
point to one, for each simple root.  On bundles glued by root elements the character is linear.

## Main definitions and results

* `LanglandsStatement.exists_torusFrame_isChartCoordinate`: frames with a coordinate at a point.
* `LanglandsStatement.TorusFrame.scale`: frames with a section multiplied by a constant point.
* `LanglandsStatement.exists_normalisedFrame`: the normalised frames.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ClassicalLanglands ClassicalLanglands.CurveBridge CurveField HopfAlgebra HopfAlgebra.BorelTorus
open SatakeTheory.MainEquivalence BunUnipotent BunUnipotent.Cospan TensorProduct TopologicalSpace
open Multiplicative (ofAdd)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}

/-- **Frames with a coordinate at a point** off the first chart. -/
theorem exists_torusFrame_isChartCoordinate (ht : IsUniformizerAt x t) {P : BorelTorus k H Λ}
    (F : SchemeTorsor P.torusGroup X) :
    ∃ (w : TorusFrame F) (τ : w.curve.Aˣ), IsChartCoordinate w.cover t τ := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h, hne, c, hc₀, hc₁, ⟨q⟩⟩ := exists_pointTwoCharts ht F
  have : Nonempty U₀ := hne.map fun y ↦ ⟨y.1, y.2.1⟩
  have : Nonempty U₁ := hne.map fun y ↦ ⟨y.1, y.2.2⟩
  obtain ⟨w, hw₀, hw₁⟩ := exists_torusFrame_le F h₀ h₁ (c.sect₀_proj.trans hc₀)
    (c.sect₁_proj.trans hc₁) le_rfl hcov
  have := w.cover.nonempty_inf
  have hx₀ : ratPointImage x ∉ U₀ := fun hx ↦ by
    obtain ⟨p, hp⟩ := h₀.range_fromSpec.ge hx
    exact q.ne_point p ((congrArg (fun f ↦ f.left p) hc₀).trans hp)
  have hx₁ : ratPointImage x ∈ U₁ := (Opens.mem_sup.1 (hcov.ge (Opens.mem_top _))).resolve_left hx₀
  let τ : w.curve.Aˣ := ((c.isUnit_parameter q).map
    (chartAlgRes X.hom (inf_le_inf hw₀ hw₁)).hom).unit
  have hτ : FunctionField.ofOverlap w.cover (1 ⊗ₜ (τ : w.curve.A)) =
      (X.left.germToFunctionField U₁ q.parameter : FunctionField X) := by
    refine (congrArg (X.left.germToFunctionField (w.cover.U₀ ⊓ w.cover.U₁))
      (one_smul k (τ : w.curve.A))).trans ?_
    refine (X.left.presheaf.germ_res_apply (homOfLE (inf_le_inf hw₀ hw₁)) _ _ _).trans ?_
    exact X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ _
  refine ⟨w, τ, fun hx ↦ hx₀ (hw₀ hx), ?_, fun {y} hy hy' ↦ ?_⟩
  · have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
    have h₂ : X.left.presheaf.germ U₁ _ hx₁ ≫ CommRingCat.ofHom ht.expansion =
        CommRingCat.ofHom q.expansion.toRingHom := by
      refine Spec.map_injective ((cancel_mono h₁.fromSpec).1 ?_)
      refine Eq.trans ?_ (congrArg (fun f ↦ f.left) (q.discMap_eq.trans (congrArg (_ ≫ ·) hc₁)))
      exact (congrArg (· ≫ h₁.fromSpec) (Spec.map_comp _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (h₁.fromSpecStalk_eq_fromSpecStalk hx₁)))
    refine hτ.trans ((FunctionField.expansion ht).toRingHom.injective ?_)
    refine (SatakeTheory.CoarseFunctor.laurentExpansion_germToFunctionField ht hx₁ _).trans
      (.trans (congrArg _ ?_) (ht.laurentExpansion_algebraMap t).symm)
    exact (congrArg (fun f ↦ f q.parameter) h₂).trans
      (q.expansion_parameter.trans ht.expansion_self.symm)
  · obtain ⟨z, rfl⟩ := FunctionField.exists_place_eq y
    have hz : ratPointImage z ∈ U₁ := hw₁ ((Opens.mem_sup.1
      (w.cover.sup_eq_top.ge (Opens.mem_top _))).resolve_left (mt (coord_mem_ring_iff _ z).1.2 hy))
    have hb : ratPointImage z ∈ X.left.basicOpen q.parameter := by
      obtain ⟨p, hp⟩ := h₁.range_fromSpec.ge hz
      by_contra hb
      have hp' : q.parameter ∈ p.asIdeal := by
        by_contra hn
        exact hb (hp ▸ (h₁.fromSpec_preimage_basicOpen q.parameter).ge hn)
      refine hy' (congrArg (toPlace X.hom) (Subtype.ext (hp.symm.trans ?_)))
      exact (congrArg (fun f ↦ f.left p) hc₁).symm.trans ((q.eq_point_iff p).2 hp')
    exact (congrArg (ord (FunctionField.place z)) hτ).trans ((mem_basicOpen_iff_ord X.hom
      q.parameter ⟨_, isClosed_singleton_ratPointImage z⟩ hz).1 hb).2

variable {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}

namespace TorusFrame

/-- **The frame with the second section multiplied** by a constant point of the torus. -/
abbrev scale {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)
    (s : Multiplicative Λ →* k) : TorusFrame F where
  cover := w.cover
  sect₀ := w.sect₀
  sect₁ := (w.twoCharts.scale s).sect₁
  point := (w.twoCharts.scale s).point
  sect₀_proj := w.sect₀_proj
  sect₁_proj := (w.twoCharts.scale s).sect₁_proj
  transition := (w.twoCharts.scale s).transition

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H) {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  (hD : D.torus = P.toBorelTorus.torus)

include hG hD in
/-- Bundles glued by root elements over the scaled frame are glued by them over the frame. -/
theorem IsGluedBy.of_scale {w : TorusFrame F} {s : Multiplicative Λ →* k}
    {a : BunUnipotentPoint P.toBorelTorus X F} {n : ℕ} {i : Fin n → ι}
    (hi : ∀ t, D.P.root (i t) ∈ P.positiveRoots) {f : Fin n → w.curve.A}
    {x : Fin n → a.borel.algebra} (h : (w.scale s).IsGluedBy a ((w.scale s).gluing D i f x)) :
    w.IsGluedBy a (w.gluing D i f x) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.toBorelTorus.exists_torusRetraction hinj hA
  obtain ⟨g, hg, hg'⟩ := exists_radicalPoint_gluing (w := w) hG hD hi f x
  obtain ⟨g₁, h₁, h₁'⟩ := exists_radicalPoint_gluing (w := w.scale s) hG hD hi f x
  obtain rfl : g₁ = g := subgroupPoints_injective P.radical (h₁.trans hg.symm)
  obtain ⟨e₀, e₁, ht⟩ := h.exists_isTransition hinj hr h₁'
  exact isGluedBy_of_isTransition hg' (w.twoCharts.isTransition_of_scale s
    (torusInclusion_borelProjection hr) ht)

end TorusFrame

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {ι Y : Type u}
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}

/-- **Normalised frames of the torus bundle `ρ(ω)`** at a point: the character of the bundles with
this torus bundle is linear on bundles glued by root elements, and the linear form of each simple
root has the value one at the simple pole. -/
theorem exists_normalisedFrame (ht : IsUniformizerAt x t) {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hF : IsRhoTorsor P.toBorelTorus θ F)
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F χ) (hG : IsReductive k H) (hD : D.torus = P.torus)
    (hb : P.HasBasedRootDatum D.P b) :
    ∃ (w : TorusFrame F) (τ : w.curve.Aˣ) (l : ι → Module.Dual k w.curve.A),
      IsChartCoordinate w.cover t τ ∧
      (∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j)) ∧ (∀ j, l j ≠ 0 ↔ j ∈ b.support) ∧
      (∀ i : b.support, l i (w.point (ofAdd (D.P.root i)) * (τ⁻¹ : w.curve.Aˣ)) = 1) ∧
      ∀ (a : BunUnipotentPoint P.toBorelTorus X F) {n : ℕ} (i : Fin n → ι) (f : Fin n → w.curve.A)
        (x : Fin n → a.borel.algebra), (∀ t, D.P.root (i t) ∈ P.positiveRoots) →
          w.IsGluedBy a (w.gluing D i f x) → lineValue χ a = ∑ t, l (i t) (f t) • x t := by
  obtain ⟨w, τ, hτ⟩ := exists_torusFrame_isChartCoordinate ht F
  obtain ⟨l, hl, hl₀, hl'⟩ := w.exists_lineValue_eq hχ hG hD
  have hs (j) : l j ≠ 0 ↔ j ∈ b.support := by
    rw [hl₀, ← hb.image_support]
    exact ⟨fun ⟨j', h, h'⟩ ↦ D.P.root.injective h' ▸ h, Set.mem_image_of_mem _⟩
  obtain ⟨q, hq⟩ := hτ.exists_pointParameter ht
  have hp (i : b.support) : l i (w.point (ofAdd (D.P.root i)) * (τ⁻¹ : w.curve.Aˣ)) ≠ 0 := by
    intro h
    have hi : D.P.root i ∈ P.simpleRoots := hb.image_support ▸ Set.mem_image_of_mem _ i.2
    obtain ⟨m, hm⟩ := hχ.exists_ker_eq_coboundaries hG w hi
    have hli := (hs i).2 i.2
    obtain ⟨c, rfl⟩ := Module.Dual.exists_eq_smul_of_ker_le (hm.trans_le (hl i)) le_rfl hli
      fun h₀ ↦ hli (LinearMap.ker_eq_top.1 (top_le_iff.1 ((LinearMap.ker_eq_top.2 h₀).ge.trans
        (hm.trans_le (hl i)))))
    obtain ⟨_, ⟨o₀, rfl⟩, _, ⟨o₁, rfl⟩, ho⟩ := Submodule.mem_sup.1 (hm.le
      (show ((c : k) • l i) _ = 0 from (congrArg ((c : k) • ·) h).trans (smul_zero _)))
    have := w.cover.nonempty_inf
    have hu : (w.twoCharts.isUnit_parameter q).unit = τ := Units.ext hq
    refine not_exists_simplePole w.cover.isAffineOpen₀ w.cover.isAffineOpen₁ w.cover.sup_eq_top
      (w.cover.basicOpen_t ▸ w.cover.isAffineOpen₀.basicOpen w.cover.t) (c := w.twoCharts) rfl rfl q
      ((hF (D.P.root i)).some ≪≫ eqToIso (congrArg (integralPower θ)
        (finsum_positiveCoroots_eq_two P hG hi)) ≪≫ (nonempty_integralPower_two_iso θ).some ≪≫
          hθω.some) o₀ (-o₁) ?_
    refine (congrArg (fun u : w.curve.Aˣ ↦ w.point _ * (u⁻¹ : w.curve.Aˣ)) hu).trans
      (ho.symm.trans ?_)
    exact (sub_neg_eq_add _ _).symm.trans (congrArg (w.curve.i₀ o₀ - ·)
      ((mul_neg _ _).symm.trans (congrArg (_ * ·) (map_neg w.curve.i₁ o₁).symm)))
  obtain ⟨z, hz⟩ := b.exists_hom_units_root fun i ↦ (Units.mk0 _ (hp i))⁻¹
  have e (α : Λ) (a : w.curve.A) : (w.scale ((Units.coeHom k).comp z)).point (ofAdd α) * a =
      (z (ofAdd α) : k) • (w.point (ofAdd α) * a) := by
    rw [Algebra.smul_def, mul_left_comm, ← mul_assoc]
    rfl
  refine ⟨w.scale ((Units.coeHom k).comp z), τ, l, hτ, fun j ↦ (sup_le_sup_left ?_ _).trans (hl j),
    hs, fun i ↦ ?_, fun a n i f x hi ha ↦ hl' a i f x hi (ha.of_scale hG hD hi)⟩
  · rintro _ ⟨a : w.curve.A₁, rfl⟩
    exact ⟨(z (ofAdd (D.P.root j)) : k) • a, (map_smul _ _ _).trans (e _ _).symm⟩
  · refine (congrArg (l i) (e _ _)).trans ?_
    rw [map_smul, hz]
    exact inv_mul_cancel₀ (hp i)

end LanglandsStatement
