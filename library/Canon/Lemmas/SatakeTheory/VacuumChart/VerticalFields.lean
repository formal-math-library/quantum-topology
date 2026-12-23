import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsBaseChange
import Canon.Lemmas.SatakeTheory.VacuumChart.SmoothLocus

/-!
# Vertical fields of a submersive family

A section of the adjoint bundle at a point of the parameters of a submersive family gives a
derivation of the parameters that vanishes at the point and along which the family does not move.

## Main results

* `SatakeTheory.CoarseFunctor.IsSubmersive.exists_vertical`
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {n : ℕ}

/-- The contragredient of the adjoint matrix. -/
theorem isComatrix_antipode_adjoint [Algebra.FiniteType k H]
    {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) :
    FDComod.IsComatrix (k := k) fun i j ↦ antipode k (d j i) := by
  let M := adjointComodule k H
  let e : Module.Basis (Fin n) k M := b
  have h (i j) : FDComod.coeff M e i j = d i j := by
    have h : M.coact (e j) = ∑ i, e i ⊗ₜ d i j := hd j
    rw [FDComod.coeff, h, map_sum]
    simp only [FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h' : FDComod.coeff M e = d := funext₂ h
  exact h' ▸ (FDComod.isComatrix_coeff M e).transpose_antipode

/-- Rows lift along surjective changes of the base. -/
theorem surjective_mapRows {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    {ψ : B →ₐ[k] B'} (hψ : Function.Surjective ψ) {T : AffineTorsor k H B}
    {T' : AffineTorsor k H B'} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (f : AffineTorsor.Hom ψ T T') : Function.Surjective (f.mapRows (c := c)) := by
  let : Algebra B B' := ψ.toRingHom.toAlgebra
  let : Algebra B T' := ((algebraMap B' T').comp (algebraMap B B')).toAlgebra
  have : IsScalarTower B B' T' := .of_algebraMap_eq fun _ ↦ rfl
  let g : T.rows c →ₗ[B] T'.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun b v ↦ (f.mapRows_smul b v).trans (algebraMap_smul B' b _) }
  intro v'
  obtain ⟨t, rfl⟩ := (f.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦ rfl).2 v'
  induction t with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [map_add, map_add, hv, hw]⟩
  | tmul s v =>
    obtain ⟨b, rfl⟩ := hψ s
    exact ⟨b • v, by rw [f.mapRows_smul]; rfl⟩

variable [Algebra.FiniteType k H] {C : TwoChartCurve k}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- Adjoint rows on the charts extend as vertical chart lifts. -/
theorem extendChartLifts_adjointDerivation (T : TwoChartTorsor H C R)
    (w₀ : T.P₀.rows fun i j ↦ antipode k (d j i)) (w₁ : T.P₁.rows fun i j ↦ antipode k (d j i)) :
    ExtendChartLifts T 0 (adjointDerivation T.P hd (T.ι₀.mapRows w₀)).1
      (adjointDerivation T.P hd (T.ι₁.mapRows w₁)).1 := by
  refine ⟨?_, ?_, ⟨_, ?_, fun a ↦ (apply_adjointDerivation hd T.ι₀ w₀ a).symm⟩,
    ⟨_, ?_, fun a ↦ (apply_adjointDerivation hd T.ι₁ w₁ a).symm⟩⟩
  all_goals
    rw [Derivation.coe_zero_linearMap, LinearMap.rTensor_zero]
    exact isTorsorDerivation_adjointDerivation hd (fun _ ↦ rfl) _

omit [Algebra.FiniteType k H] in
/-- Differences of chart lifts. -/
theorem ExtendChartLifts.sub {T : TwoChartTorsor H C R} {D D' : Derivation k R R}
    {e₀ e₁ e₀' e₁' : Module.End k T.P} (h : ExtendChartLifts T D e₀ e₁)
    (h' : ExtendChartLifts T D' e₀' e₁') :
    ExtendChartLifts T (D - D') (e₀ - e₀') (e₁ - e₁') := by
  have hneg (e : Module.End k T.P) : paramHom T.P (-1) • e = -e := LinearMap.ext fun a ↦ by
    show paramHom T.P (-1) * e a = -e a
    rw [map_neg, map_one, neg_one_mul]
  simpa only [hneg, neg_smul, one_smul, ← sub_eq_add_neg] using h.add (h'.smul (-1))

/-- An adjoint row over the overlap that is zero at a point of the parameters comes from a
derivation that is zero there. -/
private theorem IsSubmersive.exists_sub_eq_of_mapRows_eq_zero {T : TwoChartTorsor H C R}
    (hT : IsSubmersive T) {z : R →ₐ[k] R'} (hz : Function.Surjective z) {T' : TwoChartTorsor H C R'}
    (h : TwoChartTorsor.Hom z T T') {v : T.P.rows fun i j ↦ antipode k (d j i)}
    (hv : h.homOverlap.mapRows v = 0) : ∃ D e₀ e₁, ExtendChartLifts T D e₀ e₁ ∧
      (∀ r, z (D r) = 0) ∧ (∀ a, h.map (e₀ a) = 0) ∧ e₀ - e₁ = (adjointDerivation T.P hd v).1 := by
  refine AddSubmonoid.closure_induction (fun x hx ↦ ?_) ?_ (fun x y _ _ hx hy ↦ ?_)
    (mem_closure_of_mapRows_eq_zero (isComatrix_antipode_adjoint hd) h.homOverlap hz
      (TwoChartTorsor.Hom.id T).homOverlap hv)
  · obtain ⟨i, v, hi, rfl⟩ := hx
    obtain ⟨D, e₀, e₁, he, hev⟩ := hT _ (adjointDerivation T.P hd v).2
    refine ⟨_, _, _, he.smul i, fun r ↦ ?_, fun a ↦ ?_, LinearMap.ext fun a ↦ ?_⟩
    · show z (i * D r) = 0
      rw [map_mul, hi, zero_mul]
    · show h.map (paramHom T.P i * e₀ a) = 0
      rw [map_mul, show h.map (paramHom T.P i) = _ from h.homOverlap.apply_paramHom i, hi,
        map_zero, zero_mul]
    · rw [adjointDerivation_smul_apply]
      exact (mul_sub _ _ _).symm.trans (congrArg _ (LinearMap.congr_fun hev a))
  · exact ⟨0, 0, 0, .zero T, by simp, by simp, by simp⟩
  · obtain ⟨D, e₀, e₁, he, hD, he₀, hev⟩ := hx
    obtain ⟨D', e₀', e₁', he', hD', he₀', hev'⟩ := hy
    exact ⟨_, _, _, he.add he', fun r ↦ by simp [hD, hD'], fun a ↦ by simp [he₀, he₀'],
      by rw [add_sub_add_comm, hev, hev', map_add]; rfl⟩

/-- Derivations whose chart lifts agree at a point of the parameters extend to the family, up to one
that is zero at the point. -/
private theorem IsSubmersive.exists_extension_of_map_eq {T : TwoChartTorsor H C R}
    (hT : IsSubmersive T) {z : R →ₐ[k] R'} (hz : Function.Surjective z) {T' : TwoChartTorsor H C R'}
    (h : TwoChartTorsor.Hom z T T') {D : Derivation k R R} {e₀ e₁ : Module.End k T.P}
    (he : ExtendChartLifts T D e₀ e₁) (h₀ : ∀ a, h.map (e₀ a) = h.map (e₁ a)) :
    ∃ D' e, ExtendChartLifts T D' e e ∧ (∀ r, z (D' r) = z (D r)) ∧
      ∀ a, h.map (e a) = h.map (e₀ a) := by
  obtain ⟨n, b, d, hd, -⟩ := exists_adjointMatrix k H
  obtain ⟨v, hv⟩ := (adjointDerivation T.P hd).surjective ⟨_, he.sub_mem⟩
  have hv₀ : h.homOverlap.mapRows v = 0 := by
    refine (adjointDerivation T'.P hd).injective (Subtype.ext (LinearMap.ext fun x ↦ ?_))
    obtain ⟨a, rfl⟩ := h.homOverlap.surjective
      (TensorProduct.map_surjective hz Function.surjective_id) x
    rw [← apply_adjointDerivation, hv, map_zero]
    exact (map_sub h.map _ _).trans (sub_eq_zero.2 (h₀ a))
  obtain ⟨D', f₀, f₁, hf, hD, hf₀, hfv⟩ := hT.exists_sub_eq_of_mapRows_eq_zero hd hz h hv₀
  have h' := he.sub hf
  rw [← neg_sub f₁, ← sub_eq_sub_iff_sub_eq_sub.1 (hfv.trans (congrArg Subtype.val hv)),
    neg_sub] at h'
  exact ⟨_, _, h', fun r ↦ by simp [hD], fun a ↦ by simp [hf₀]⟩

/-- **Derivations whose Kodaira–Spencer class is zero at a point** of the parameters of a submersive
family extend to the family, up to one that is zero at the point. -/
theorem IsSubmersive.exists_extension {T : TwoChartTorsor H C R} (hT : IsSubmersive T)
    {z : R →ₐ[k] R'} (hz : Function.Surjective z) {T' : TwoChartTorsor H C R'}
    (h : TwoChartTorsor.Hom z T T') {D : Derivation k R R} {e₀ e₁ : Module.End k T.P}
    (he : ExtendChartLifts T D e₀ e₁)
    {g : (T'.P₀.rows fun i j ↦ antipode k (d j i)) × T'.P₁.rows fun i j ↦ antipode k (d j i)}
    (hg : ∀ a, h.map (e₀ a - e₁ a) = (adjointDerivation T'.P hd (T'.cech _ 0 g)).1 (h.map a)) :
    ∃ D' e, ExtendChartLifts T D' e e ∧ (∀ r, z (D' r) = z (D r)) ∧ ∀ a, h.map (e a) =
      h.map (e₀ a) - (adjointDerivation T'.P hd (T'.ι₀.mapRows g.1)).1 (h.map a) := by
  have hc := isComatrix_antipode_adjoint hd
  obtain ⟨w₀, hw₀⟩ := surjective_mapRows (TensorProduct.map_surjective hz Function.surjective_id)
    hc h.hom₀ g.1
  obtain ⟨w₁, hw₁⟩ := surjective_mapRows (TensorProduct.map_surjective hz Function.surjective_id)
    hc h.hom₁ g.2
  have h₀ : h.homOverlap.mapRows (T.ι₀.mapRows w₀) = T'.ι₀.mapRows g.1 := by
    rw [← hw₀]
    exact Subtype.ext (funext fun i ↦ DFunLike.congr_fun h.comm₀ _)
  have h₁ : h.homOverlap.mapRows (T.ι₁.mapRows w₁) = T'.ι₁.mapRows g.2 := by
    rw [← hw₁]
    exact Subtype.ext (funext fun i ↦ DFunLike.congr_fun h.comm₁ _)
  have ha₀ (a) : h.map ((adjointDerivation T.P hd (T.ι₀.mapRows w₀)).1 a) =
      (adjointDerivation T'.P hd (T'.ι₀.mapRows g.1)).1 (h.map a) :=
    h₀ ▸ apply_adjointDerivation hd h.homOverlap _ a
  have ha₁ (a) : h.map ((adjointDerivation T.P hd (T.ι₁.mapRows w₁)).1 a) =
      (adjointDerivation T'.P hd (T'.ι₁.mapRows g.2)).1 (h.map a) :=
    h₁ ▸ apply_adjointDerivation hd h.homOverlap _ a
  obtain ⟨D', e, he', hD, he₀⟩ := hT.exists_extension_of_map_eq hz h
    (he.sub (extendChartLifts_adjointDerivation hd T w₀ w₁)) fun a ↦ by
      have hg' := hg a
      rw [show T'.cech (fun i j ↦ antipode k (d j i)) 0 g = T'.ι₀.mapRows g.1 - T'.ι₁.mapRows g.2 by
        simp [TwoChartTorsor.cech], map_sub (adjointDerivation T'.P hd), map_sub h.map] at hg'
      refine (map_sub h.map _ _).trans (Eq.trans ?_ (map_sub h.map _ _).symm)
      rw [ha₀, ha₁, sub_eq_sub_iff_sub_eq_sub, hg']
      rfl
  refine ⟨D', e, he', fun r ↦ by simp [hD], fun a ↦ (he₀ a).trans ?_⟩
  rw [← ha₀]
  exact map_sub h.map _ _

/-- **Vertical fields**: for a section of the adjoint bundle at a point of the parameters there is a
derivation of the parameters that is zero at the point and extends to the family, as the derivation
of the section at the point. -/
theorem IsSubmersive.exists_vertical {T : TwoChartTorsor H C R} (hT : IsSubmersive T)
    {z : R →ₐ[k] R'} (hz : Function.Surjective z) {T' : TwoChartTorsor H C R'}
    (h : TwoChartTorsor.Hom z T T')
    {g : (T'.P₀.rows fun i j ↦ antipode k (d j i)) × T'.P₁.rows fun i j ↦ antipode k (d j i)}
    (hg : T'.cech _ 0 g = 0) :
    ∃ D e, ExtendChartLifts T D e e ∧ (∀ r, z (D r) = 0) ∧
      ∀ a, h.map (e a) = (adjointDerivation T'.P hd (T'.ι₀.mapRows g.1)).1 (h.map a) := by
  obtain ⟨D, e, he, hD, hg'⟩ := hT.exists_extension hd hz h (.zero T) (g := -g) fun a ↦ by
    simp [hg]
  exact ⟨D, e, he, fun r ↦ by simp [hD], fun a ↦ by simp [hg']⟩

end SatakeTheory.CoarseFunctor
