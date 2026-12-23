import Canon.Lemmas.SatakeTheory.VacuumChart.OriginRows

/-!
# Vertical fields at the origin of a family

At the origin of a family the Kodaira–Spencer class of every derivation of the parameters is that of
its value there, a sum of the coordinate fields.  A section of the adjoint bundle at the origin of a
submersive family gives a vertical field that vanishes there. Its linear part is the action of the
section on the Kodaira–Spencer classes of the coordinate fields.

## Main results

* `SatakeTheory.CoarseFunctor.ExtendChartLifts.exists_cech`: derivations that are zero.
* `SatakeTheory.CoarseFunctor.ExtendChartLifts.exists_sum_add_cech`: all derivations.
* `SatakeTheory.CoarseFunctor.AreOriginRows.exists_vertical`: vertical fields.
-/

noncomputable section

open TensorProduct DerivedGeometry
open HopfAlgebra (PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} [CommRing R] [Algebra k R] {r n : ℕ} {T : TwoChartTorsor H C R}

namespace ExtendChartLifts

variable {D D' : Derivation k R R} {e₀ e₁ e₀' e₁' : Module.End k T.P}

/-- Commutators of chart lifts. -/
theorem lie (h : ExtendChartLifts T D e₀ e₁) (h' : ExtendChartLifts T D' e₀' e₁') :
    ExtendChartLifts T ⁅D, D'⁆ (e₀ ∘ₗ e₀' - e₀' ∘ₗ e₀) (e₁ ∘ₗ e₁' - e₁' ∘ₗ e₁) := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  obtain ⟨d₀', hd₀', hr₀'⟩ := h'.exists₀
  obtain ⟨d₁', hd₁', hr₁'⟩ := h'.exists₁
  have hc (A : Type u) [CommRing A] [Algebra k A] :
      ((⁅D, D'⁆ : Derivation k R R) : R →ₗ[k] R).rTensor A =
        (D : R →ₗ[k] R).rTensor A ∘ₗ (D' : R →ₗ[k] R).rTensor A -
          (D' : R →ₗ[k] R).rTensor A ∘ₗ (D : R →ₗ[k] R).rTensor A := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_sub]
    rfl
  refine ⟨?_, ?_, ⟨d₀ ∘ₗ d₀' - d₀' ∘ₗ d₀, ?_, fun a ↦ by simp [hr₀, hr₀']⟩,
    ⟨d₁ ∘ₗ d₁' - d₁' ∘ₗ d₁, ?_, fun a ↦ by simp [hr₁, hr₁']⟩⟩
  · rw [hc]; exact h.isDerivation₀.lie (fun _ ↦ rfl) h'.isDerivation₀
  · rw [hc]; exact h.isDerivation₁.lie (fun _ ↦ rfl) h'.isDerivation₁
  · rw [hc]; exact hd₀.lie (fun _ ↦ rfl) hd₀'
  · rw [hc]; exact hd₁.lie (fun _ ↦ rfl) hd₁'

/-- Sums of chart lifts. -/
theorem sum {ι : Type*} (s : Finset ι) {D : ι → Derivation k R R} {e₀ e₁ : ι → Module.End k T.P}
    (h : ∀ i, ExtendChartLifts T (D i) (e₀ i) (e₁ i)) :
    ExtendChartLifts T (∑ i ∈ s, D i) (∑ i ∈ s, e₀ i) (∑ i ∈ s, e₁ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero T
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

variable [Algebra.FiniteType k H] {b : Module.Basis (Fin r) k (PointDerivation k H)}
  {d : Fin r → Fin r → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The difference of chart lifts of zero is, along every map of families, a difference of adjoint
rows on the charts. -/
theorem exists_cech (h : ExtendChartLifts T 0 e₀ e₁) {R' : Type u} [CommRing R'] [Algebra k R']
    {φ : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'} (p : TwoChartTorsor.Hom φ T T') :
    ∃ y, ∀ a, p.map (e₀ a - e₁ a) = (adjointDerivation T'.P hd (T'.cech _ 0 y)).1 (p.map a) := by
  obtain ⟨d₀, hd₀, hr₀⟩ := h.exists₀
  obtain ⟨d₁, hd₁, hr₁⟩ := h.exists₁
  rw [Derivation.coe_zero_linearMap, LinearMap.rTensor_zero] at hd₀ hd₁
  obtain ⟨w₀, hw₀⟩ := (adjointDerivation T.P₀ hd).surjective
    ⟨d₀, hd₀.leibniz, hd₀.isEquivariant, hd₀.apply_algebraMap⟩
  obtain ⟨w₁, hw₁⟩ := (adjointDerivation T.P₁ hd).surjective
    ⟨d₁, hd₁.leibniz, hd₁.isEquivariant, hd₁.apply_algebraMap⟩
  have h' := extendChartLifts_adjointDerivation hd T w₀ w₁
  have he₀ : e₀ = (adjointDerivation T.P hd (T.ι₀.mapRows w₀)).1 :=
    h.isDerivation₀.ext_of_apply T.ι₀ h'.isDerivation₀ fun a ↦ by
      rw [hr₀, ← apply_adjointDerivation, hw₀]
  have he₁ : e₁ = (adjointDerivation T.P hd (T.ι₁.mapRows w₁)).1 :=
    h.isDerivation₁.ext_of_apply T.ι₁ h'.isDerivation₁ fun a ↦ by
      rw [hr₁, ← apply_adjointDerivation, hw₁]
  refine ⟨p.mapPair (w₀, w₁), fun a ↦ ?_⟩
  have h₁ : T.cech (fun i j ↦ antipode k (d j i)) 0 (w₀, w₁) =
      T.ι₀.mapRows w₀ - T.ι₁.mapRows w₁ := by
    simp [TwoChartTorsor.cech]
  rw [p.cech_mapPair, h₁, he₀, he₁]
  refine Eq.trans ?_ (apply_adjointDerivation hd p.homOverlap _ a)
  rw [map_sub (adjointDerivation T.P hd)]
  rfl

variable {hd} {c : CoordinateSystem k R (Fin n)} {T₀ : TwoChartTorsor H C k}
  {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

/-- **The Kodaira–Spencer class at a point** of a derivation of the parameters is that of its value
there. -/
theorem exists_sum_add_cech {z : R →ₐ[k] k} (p : TwoChartTorsor.Hom z T T₀)
    (hp : ∀ i, ∃ e₀ e₁, ExtendChartLifts T (c.deriv i) e₀ e₁ ∧
      ∀ a, p.map (e₀ a - e₁ a) = (adjointDerivation T₀.P hd (κ i)).1 (p.map a))
    (h : ExtendChartLifts T D e₀ e₁) : ∃ y, ∀ a, p.map (e₀ a - e₁ a) =
      (adjointDerivation T₀.P hd (∑ l, z (D (c.coord l)) • κ l + T₀.cech _ 0 y)).1 (p.map a) := by
  choose f₀ f₁ hf hκ using hp
  have h₁ := h.add (sum Finset.univ fun l ↦ (hf l).smul (-(D (c.coord l))))
  have h₂ : D + ∑ l, -(D (c.coord l)) • c.deriv l = 0 := by
    simp only [neg_smul, Finset.sum_neg_distrib]
    exact add_neg_eq_zero.2 (c.derivation_eq_sum D)
  rw [h₂] at h₁
  obtain ⟨y, hy⟩ := h₁.exists_cech hd p
  refine ⟨y, fun a ↦ ?_⟩
  have hs (x : R) (b : T.P) : p.map (paramHom T.P x * b) = z x • p.map b := by
    rw [map_mul, show p.map (paramHom T.P x) = _ from p.homOverlap.apply_paramHom x]
    exact (congrArg (· * _) (paramHom_algebraMap T₀.P (z x))).trans (Algebra.smul_def _ _).symm
  have h₃ : p.map ((∑ l, paramHom T.P (-D (c.coord l)) • f₀ l) a -
      (∑ l, paramHom T.P (-D (c.coord l)) • f₁ l) a) =
        -(adjointDerivation T₀.P hd (∑ l, z (D (c.coord l)) • κ l)).1 (p.map a) := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib, map_sum, map_sum,
      Submodule.coe_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine (congrArg p.map (mul_sub _ _ _).symm).trans ((hs _ _).trans ?_)
    rw [hκ, map_neg, neg_smul, map_smul]
    rfl
  have h₄ := hy a
  rw [LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm, map_add, h₃] at h₄
  rw [eq_add_of_add_neg_eq h₄, add_comm, map_add (adjointDerivation T₀.P hd)]
  rfl

end ExtendChartLifts

variable [Algebra.FiniteType k H] {b : Module.Basis (Fin r) k (PointDerivation k H)}
  {d : Fin r → Fin r → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {c : CoordinateSystem k R (Fin n)} {T₀ : TwoChartTorsor H C k}
  {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

/-- **Vertical fields at the origin** of a submersive family: a section `g` of the adjoint bundle
there extends to a vertical field that vanishes at the origin, and its linear part is the action of
`g` on the classes of the coordinate fields, with the opposite sign. -/
theorem AreOriginRows.exists_vertical (h : AreOriginRows hd c T κ) (hT : IsSubmersive T)
    {g : (T₀.P₀.rows fun i j ↦ antipode k (d j i)) × T₀.P₁.rows fun i j ↦ antipode k (d j i)}
    (hg : T₀.cech _ 0 g = 0) :
    ∃ (z : R →ₐ[k] k) (D : Derivation k R R) (e : Module.End k T.P), ExtendChartLifts T D e e ∧
      (∀ i, z (c.coord i) = 0) ∧ (∀ x, z (D x) = 0) ∧
        ∀ j, (adjointDerivation T₀.P hd (T₀.ι₀.mapRows g.1)).2.mapRows (κ j) +
          ∑ l, z (c.deriv j (D (c.coord l))) • κ l ∈ LinearMap.range (T₀.cech _ 0) := by
  obtain ⟨z, p, hz, hp⟩ := h
  have hz' : Function.Surjective z := fun x ↦ ⟨algebraMap k R x, z.commutes x⟩
  obtain ⟨D, e, he, hD, hg'⟩ := hT.exists_vertical hd hz' p hg
  refine ⟨z, D, e, he, hz, hD, fun j ↦ ?_⟩
  obtain ⟨e₀, e₁, hj, hκ⟩ := hp j
  obtain ⟨y, hy⟩ := (he.lie hj).exists_sum_add_cech p hp
  have hs (l) : z (⁅D, c.deriv j⁆ (c.coord l)) = -z (c.deriv j (D (c.coord l))) := by
    rw [Derivation.commutator_apply, map_sub, hD, zero_sub]
  have key : (adjointDerivation T₀.P hd (T₀.ι₀.mapRows g.1)).2.mapRows (κ j) =
      ∑ l, z (⁅D, c.deriv j⁆ (c.coord l)) • κ l + T₀.cech _ 0 y := by
    refine (adjointDerivation T₀.P hd).injective (Subtype.ext (LinearMap.ext fun x ↦ ?_))
    obtain ⟨a, rfl⟩ := p.homOverlap.surjective
      (TensorProduct.map_surjective hz' Function.surjective_id) x
    refine Eq.trans ?_ (hy a)
    rw [adjointDerivation_mapRows hd (adjointDerivation T₀.P hd (T₀.ι₀.mapRows g.1)).2 (κ j),
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    refine Eq.trans (congrArg₂ (fun u v ↦ (adjointDerivation T₀.P hd (T₀.ι₀.mapRows g.1)).1 u -
      (adjointDerivation T₀.P hd (κ j)).1 v) (hκ a).symm (hg' a).symm) ?_
    rw [← hg', ← hκ, ← map_sub]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel_nf
  refine ⟨y, ?_⟩
  rw [key, add_right_comm, ← Finset.sum_add_distrib]
  simp only [hs, ← add_smul, neg_add_cancel]
  simp

end SatakeTheory.CoarseFunctor

end
