/-
Families of torsors over a disc that agree over the punctured disc and have a common frame.
-/
import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection
import Canon.Lemmas.MainEquivalence.Separated.LatticeFunctions
import Canon.Lemmas.MainEquivalence.Separated.SeriesExpansion

/-!
# Families with a common frame

Two families of torsors over a disc that agree over the punctured disc are isomorphic if they have
at the generic point of the curve frames over the series that agree.

## Main results

* `MainEquivalence.exists_hom_of_frames`: the isomorphism.
-/

noncomputable section

universe u

open HopfAlgebra
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve)
open LaurentSeries (ofPowerSeriesAlgHom)
open SatakeTheory.PointFibre (centre)
open scoped PowerSeries LaurentSeries TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {L R R₁ R' : Type u} [Field L]
  [Algebra k L] [CommRing R] [Algebra k R] [CommRing R₁] [Algebra k R₁] [CommRing R'] [Algebra k R']
  (e : R ≃ₐ[k] k⟦X⟧) (e₁ : R₁ ≃ₐ[k] k⟦X⟧) (e' : R' ≃ₐ[k] k⸨X⸩) {μ : R →ₐ[k] R'} {ν : R₁ →ₐ[k] R'}
  (hμ : ∀ r, e' (μ r) = algebraMap k⟦X⟧ k⸨X⸩ (e r))
  (hν : ∀ r, e' (ν r) = algebraMap k⟦X⟧ k⸨X⸩ (e₁ r))

section Chart

variable {A : Type u} [CommRing A] [Algebra k A] {β : A →ₐ[k] L} (hβ : Function.Injective β)
  {S : Type u} [CommRing S] [Algebra k S] {φ : S →ₐ[k] R' ⊗[k] A}
  {T : AffineTorsor k H (R ⊗[k] A)} {T' : AffineTorsor k H S} {U : AffineTorsor k H (R' ⊗[k] A)}
  (m : AffineTorsor.Hom (Algebra.TensorProduct.map μ (AlgHom.id k A)) T U)
  (n : AffineTorsor.Hom φ T' U) {x : T.A →ₐ[k] L⟦X⟧} {y : T'.A →ₐ[k] L⟦X⟧} {z : U.A →ₐ[k] L⸨X⸩}
  (hx : ∀ s, x (algebraMap _ T.A s) = seriesHom β (e : R →ₐ[k] k⟦X⟧) s)
  (hzx : z.comp m.toAlgHom = (ofPowerSeriesAlgHom k L).comp x)
  (hzy : z.comp n.toAlgHom = (ofPowerSeriesAlgHom k L).comp y)

include hμ hβ hx hzx hzy in
/-- Over a chart, the functions of the second family are functions of the first one. -/
theorem exists_apply_eq_of_frames (b : T'.A) : ∃ a, m.toAlgHom a = n.toAlgHom b := by
  refine exists_apply_eq_of_comp_eq m (isUnit_map_variable e e' hμ) (exists_variable_mul_eq e e' hμ)
    HahnSeries.ofPowerSeries_injective hzx (q := centre L) ?_ (fun s hs => ?_) n hzy b
  · have h : (e : R →ₐ[k] k⟦X⟧) (e.symm PowerSeries.X) = PowerSeries.X := e.apply_symm_apply _
    rw [hx, seriesHom_tmul, map_mul, h, PowerSeries.map_X]
    exact mul_eq_zero_of_left PowerSeries.constantCoeff_X _
  · rw [hx] at hs
    exact dvd_of_centre_seriesHom_eq_zero hβ e hs

end Chart

/-- A map of torsors whose values are values of an injective one factors through it. -/
theorem exists_torsorHom_comp_eq {S S₁ S' : Type u} [CommRing S] [Algebra k S] [CommRing S₁]
    [Algebra k S₁] [CommRing S'] [Algebra k S'] {φ : S →ₐ[k] S'} {φ₁ : S₁ →ₐ[k] S'} {χ : S₁ →ₐ[k] S}
    (hχ : ∀ s, φ₁ s = φ (χ s)) {T : AffineTorsor k H S} {T' : AffineTorsor k H S₁}
    {U : AffineTorsor k H S'} (m : AffineTorsor.Hom φ T U) (hm : Function.Injective m.toAlgHom)
    (n : AffineTorsor.Hom φ₁ T' U) (h : ∀ b, ∃ a, m.toAlgHom a = n.toAlgHom b) :
    ∃ f : AffineTorsor.Hom χ T' T, ∀ b, m.toAlgHom (f.toAlgHom b) = n.toAlgHom b := by
  let f : T'.A →ₐ[k] T.A := (AlgEquiv.ofInjective m.toAlgHom hm).symm.toAlgHom.comp
    (n.toAlgHom.codRestrict m.toAlgHom.range h)
  have hf : ∀ b, m.toAlgHom (f b) = n.toAlgHom b := fun b => congrArg Subtype.val
    ((AlgEquiv.ofInjective m.toAlgHom hm).apply_symm_apply (n.toAlgHom.codRestrict _ h b))
  exact ⟨m.ofComp hm hχ n f hf, hf⟩

variable {C : TwoChartCurve k} {χ : R₁ →ₐ[k] R} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R₁} {U : TwoChartTorsor H C R'} {m : TwoChartTorsor.Hom μ T U}
  {n : TwoChartTorsor.Hom ν T' U}

/-- A map of families whose values are values of an injective one factors through it. -/
theorem exists_familyHom_comp_eq (hμ : Function.Injective μ) (hχ : ∀ r, ν r = μ (χ r))
    (h₀ : ∀ b, ∃ a, m.map₀ a = n.map₀ b) (h₁ : ∀ b, ∃ a, m.map₁ a = n.map₁ b)
    (h : ∀ b, ∃ a, m.map a = n.map b) :
    ∃ f : TwoChartTorsor.Hom χ T' T, (∀ b, m.map₀ (f.map₀ b) = n.map₀ b) ∧
      (∀ b, m.map₁ (f.map₁ b) = n.map₁ b) ∧ ∀ b, m.map (f.map b) = n.map b := by
  have hχ' : ∀ {A : Type u} [CommRing A] [Algebra k A] (s : R₁ ⊗[k] A),
      Algebra.TensorProduct.map ν (AlgHom.id k A) s = Algebra.TensorProduct.map μ (AlgHom.id k A)
        (Algebra.TensorProduct.map χ (AlgHom.id k A) s) := fun s => by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      show μ.comp χ = ν from AlgHom.ext fun r => (hχ r).symm]
  have hinj : ∀ (A : Type u) [CommRing A] [Algebra k A],
      Function.Injective (Algebra.TensorProduct.map μ (AlgHom.id k A)) := fun A _ _ =>
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) μ.toLinearMap hμ
  have hm := m.homOverlap.injective (hinj _)
  obtain ⟨f₀, hf₀⟩ := exists_torsorHom_comp_eq hχ' m.hom₀ (m.hom₀.injective (hinj _)) n.hom₀ h₀
  obtain ⟨f₁, hf₁⟩ := exists_torsorHom_comp_eq hχ' m.hom₁ (m.hom₁.injective (hinj _)) n.hom₁ h₁
  obtain ⟨f, hf⟩ := exists_torsorHom_comp_eq hχ' m.homOverlap hm n.homOverlap h
  refine ⟨⟨f₀.toAlgHom, f₁.toAlgHom, f.toAlgHom, f₀.map_algebraMap, f₁.map_algebraMap,
    f.map_algebraMap, f₀.isEquivariant, f₁.isEquivariant, f.isEquivariant, AlgHom.ext fun b => ?_,
    AlgHom.ext fun b => ?_⟩, hf₀, hf₁, hf⟩
  · exact hm ((hf _).trans ((DFunLike.congr_fun n.comm₀ b).trans
      ((congrArg U.ι₀.toAlgHom (hf₀ b).symm).trans (DFunLike.congr_fun m.comm₀ _).symm)))
  · exact hm ((hf _).trans ((DFunLike.congr_fun n.comm₁ b).trans
      ((congrArg U.ι₁.toAlgHom (hf₁ b).symm).trans (DFunLike.congr_fun m.comm₁ _).symm)))

/-- A map of families that becomes horizontal after an injective horizontal map is horizontal. -/
theorem isHorizontal_of_comp_eq {E : C.CoordinateFields} (hμ : Function.Injective μ)
    {K : FamilyConnection E T} {K' : FamilyConnection E T'} {K'' : FamilyConnection E U}
    (hm : m.IsHorizontal K K'') (hn : n.IsHorizontal K' K'') {f : TwoChartTorsor.Hom χ T' T}
    (h₀ : ∀ b, m.map₀ (f.map₀ b) = n.map₀ b) (h₁ : ∀ b, m.map₁ (f.map₁ b) = n.map₁ b) :
    f.IsHorizontal K' K := by
  have hinj : ∀ (A : Type u) [CommRing A] [Algebra k A],
      Function.Injective (Algebra.TensorProduct.map μ (AlgHom.id k A)) := fun A _ _ =>
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) μ.toLinearMap hμ
  refine ⟨fun a => m.hom₀.injective (hinj _) ?_, fun a => m.hom₁.injective (hinj _) ?_⟩
  · have e₁ := hm.isRestriction₀ (f.map₀ a)
    have e₂ := hn.isRestriction₀ a
    rw [map_one, one_mul] at e₁ e₂ ⊢
    exact e₁.symm.trans ((congrArg K''.conn₀ (h₀ a)).trans (e₂.trans (h₀ _).symm))
  · have e₁ := hm.isRestriction₁ (f.map₁ a)
    have e₂ := hn.isRestriction₁ a
    rw [map_one, one_mul] at e₁ e₂ ⊢
    exact e₁.symm.trans ((congrArg K''.conn₁ (h₁ a)).trans (e₂.trans (h₁ _).symm))

section Frames

variable {β : C.A →ₐ[k] L} (hβ : Function.Injective β) {x : T.P₁.A →ₐ[k] L⟦X⟧}
  {y : T'.P₁.A →ₐ[k] L⟦X⟧} {z : U.P₁.A →ₐ[k] L⸨X⸩}

/-- A frame over the second chart is one over the overlap. -/
private theorem exists_overlap_frame {e : R →ₐ[k] k⟦X⟧}
    (hx : ∀ s, x (algebraMap _ T.P₁.A s) = seriesHom (β.comp C.i₁) e s) :
    ∃ x' : T.P.A →ₐ[k] L⟦X⟧, x'.comp T.ι₁.toAlgHom = x ∧
      ∀ s, x' (algebraMap _ T.P.A s) = seriesHom β e s := by
  obtain ⟨x', ⟨h, h'⟩, -⟩ := T.ι₁.existsUnique_algHom x (seriesHom β e) fun s => by
    rw [hx]
    exact (seriesHom_comp β e (fun _ _ => rfl) s).symm
  exact ⟨x', h, DFunLike.congr_fun h'⟩

/-- Frames over the overlap correspond if their restrictions to the second chart do. -/
private theorem comp_map_eq {e : R →ₐ[k] k⟦X⟧} {e' : R' →ₐ[k] k⸨X⸩}
    (hμ : ∀ r, e' (μ r) = algebraMap k⟦X⟧ k⸨X⸩ (e r)) (m : TwoChartTorsor.Hom μ T U)
    {x : T.P.A →ₐ[k] L⟦X⟧} {z : U.P.A →ₐ[k] L⸨X⸩}
    (hx : ∀ s, x (algebraMap _ T.P.A s) = seriesHom β e s)
    (hz : ∀ s, z (algebraMap _ U.P.A s) = loopHom β e' s)
    (h : (z.comp U.ι₁.toAlgHom).comp m.map₁ =
      (ofPowerSeriesAlgHom k L).comp (x.comp T.ι₁.toAlgHom)) :
    z.comp m.map = (ofPowerSeriesAlgHom k L).comp x := by
  refine T.ι₁.algHom_ext (fun a => ?_) fun b => ?_
  · refine (congrArg z (DFunLike.congr_fun m.comm₁ a)).trans (DFunLike.congr_fun h a)
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, m.map_algebraMap, hz, hx, loopHom_map β hμ]

include hβ hμ hν in
/-- **Two families over a disc that agree over the punctured disc** are isomorphic if they have a
common frame. -/
theorem exists_hom_of_frames (hχ : ∀ r, ν r = μ (χ r))
    (hx : ∀ s, x (algebraMap _ T.P₁.A s) = seriesHom (β.comp C.i₁) (e : R →ₐ[k] k⟦X⟧) s)
    (hy : ∀ s, y (algebraMap _ T'.P₁.A s) = seriesHom (β.comp C.i₁) (e₁ : R₁ →ₐ[k] k⟦X⟧) s)
    (hz : ∀ s, z (algebraMap _ U.P₁.A s) = loopHom (β.comp C.i₁) (e' : R' →ₐ[k] k⸨X⸩) s)
    (hzx : z.comp m.map₁ = (ofPowerSeriesAlgHom k L).comp x)
    (hzy : z.comp n.map₁ = (ofPowerSeriesAlgHom k L).comp y) :
    ∃ f : TwoChartTorsor.Hom χ T' T, (∀ b, m.map₀ (f.map₀ b) = n.map₀ b) ∧
      (∀ b, m.map₁ (f.map₁ b) = n.map₁ b) ∧ ∀ b, m.map (f.map b) = n.map b := by
  obtain ⟨x', rfl, hx'⟩ := exists_overlap_frame hx
  obtain ⟨y', rfl, hy'⟩ := exists_overlap_frame hy
  obtain ⟨z', ⟨rfl, hz'⟩, -⟩ := U.ι₁.existsUnique_algHom z (loopHom β (e' : R' →ₐ[k] k⸨X⸩))
    fun s => by
      rw [hz]
      exact (loopHom_comp β _ (fun _ _ => rfl) s).symm
  have hm := comp_map_eq hμ m hx' (DFunLike.congr_fun hz') hzx
  have hn := comp_map_eq hν n hy' (DFunLike.congr_fun hz') hzy
  refine exists_familyHom_comp_eq (fun a b h => ?_) hχ (fun b => ?_) (fun b => ?_) fun b => ?_
  · refine e.injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_)
    exact (hμ a).symm.trans ((congrArg e' h).trans (hμ b))
  · refine exists_apply_eq_of_frames e e' hμ (hβ.comp C.injective₀) (β := β.comp C.i₀) m.hom₀ n.hom₀
      (x := x'.comp T.ι₀.toAlgHom) (y := y'.comp T'.ι₀.toAlgHom) (z := z'.comp U.ι₀.toAlgHom)
      (fun s => ?_) ?_ ?_ b
    · rw [AlgHom.comp_apply, T.ι₀.map_algebraMap, hx']
      exact seriesHom_comp β _ (fun _ _ => rfl) s
    · exact (congrArg z'.comp m.comm₀.symm).trans (congrArg (AlgHom.comp · T.ι₀.toAlgHom) hm)
    · exact (congrArg z'.comp n.comm₀.symm).trans (congrArg (AlgHom.comp · T'.ι₀.toAlgHom) hn)
  · exact exists_apply_eq_of_frames e e' hμ (hβ.comp C.injective₁) (β := β.comp C.i₁) m.hom₁ n.hom₁
      hx hzx hzy b
  · exact exists_apply_eq_of_frames e e' hμ hβ m.homOverlap n.homOverlap hx' hm hn b

end Frames

end MainEquivalence

end
