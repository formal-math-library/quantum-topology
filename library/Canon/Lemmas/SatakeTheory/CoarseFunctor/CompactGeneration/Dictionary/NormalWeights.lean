/-
The roots of an infinitesimal automorphism on a versal family.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Lifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Dictionary.Conormal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Dictionary.Versal

/-!
# Infinitesimal automorphisms and the parameters of a versal family

Let a family of torsors on a curve be versal at a rational point of its smooth parameters, and let
`s` be an infinitesimal automorphism of the torsor `F` at this point. Then `s` lifts to the Atiyah
algebra of the family. The roots of the lift on the elements that vanish at the point are those of
`s` on the infinitesimal automorphisms of `F`, and its roots on the conormal vectors that the
Atiyah algebra kills are the negatives of those of `s` on the first-order deformations of `F`.

The second part is the equivariance of the Kodaira–Spencer map: the lifts of a vector field to the
two charts differ on the overlap by a vertical derivation, and if this is a difference of vertical
derivations on the charts then the vector field agrees at the point with one that lifts.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsAdjointCoboundary`, `SatakeTheory.CoarseFunctor.IsKodairaSpencer`
* `SatakeTheory.CoarseFunctor.IsVersal.exists_lift`
-/

noncomputable section

open TensorProduct RightComodule
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor.Point

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {U : TwoChartTorsor H C R} {F : TwoChartTorsor H C k}
  {z : R →ₐ[k] k}

/-- A vertical derivation over the overlap is a coboundary if it is the difference of extensions of
vertical derivations over the charts. -/
def IsAdjointCoboundary (T : TwoChartTorsor H C R) (η : Module.End k T.P) : Prop :=
  ∃ (δ₀ : Module.End k T.P₀) (δ₁ : Module.End k T.P₁) (ε₀ ε₁ : Module.End k T.P),
    IsTorsorDerivation (TwoChartTorsor.Hom.id T).hom₀ 0 δ₀ ∧
    IsTorsorDerivation (TwoChartTorsor.Hom.id T).hom₁ 0 δ₁ ∧
    IsTorsorDerivation (TwoChartTorsor.Hom.id T).homOverlap 0 ε₀ ∧
    (∀ a, ε₀ (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (δ₀ a)) ∧
    (∀ a, ε₁ (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (δ₁ a)) ∧ η = ε₀ - ε₁

/-- The commutator with an element of the Atiyah algebra over the overlap. -/
def Atiyah.commutator {T : TwoChartTorsor H C R} (x : Atiyah T) :
    Module.End k T.P →+ Module.End k T.P :=
  AddMonoidHom.mulLeft (x.map : Module.End k T.P) - AddMonoidHom.mulRight (x.map : Module.End k T.P)

/-- Lifts of a derivation of the parameters to the two charts of a family differ over the overlap,
at a point, by the vertical derivation `η`. -/
def IsKodairaSpencer (h : TwoChartTorsor.Hom z U F) (D : Derivation k R R)
    (η : Module.End k F.P) : Prop :=
  ∃ (d₀ : Module.End k U.P₀) (d₁ : Module.End k U.P₁) (e₀ e₁ : Module.End k U.P),
    IsTorsorDerivation (TwoChartTorsor.Hom.id U).hom₀ ((D : R →ₗ[k] R).rTensor C.A₀) d₀ ∧
    IsTorsorDerivation (TwoChartTorsor.Hom.id U).hom₁ ((D : R →ₗ[k] R).rTensor C.A₁) d₁ ∧
    IsTorsorDerivation (TwoChartTorsor.Hom.id U).homOverlap ((D : R →ₗ[k] R).rTensor C.A) e₀ ∧
    IsTorsorDerivation (TwoChartTorsor.Hom.id U).homOverlap ((D : R →ₗ[k] R).rTensor C.A) e₁ ∧
    (∀ a, e₀ (U.ι₀.toAlgHom a) = U.ι₀.toAlgHom (d₀ a)) ∧
    (∀ a, e₁ (U.ι₁.toAlgHom a) = U.ι₁.toAlgHom (d₁ a)) ∧
    IsTorsorDerivation (TwoChartTorsor.Hom.id F).homOverlap 0 η ∧
    ∀ a, η (h.map a) = h.map (e₀ a - e₁ a)

/-- Every derivation of the parameters has a Kodaira–Spencer class. -/
theorem exists_isKodairaSpencer [Algebra.Smooth k H]
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (h : TwoChartTorsor.Hom z U F)
    (D : Derivation k R R) : ∃ η, IsKodairaSpencer h D η := by
  obtain ⟨d₀, h₀⟩ := IsTorsorDerivation.exists_lift (i := (TwoChartTorsor.Hom.id U).hom₀) hμ
    (fun _ ↦ rfl) (paramDerivation D C.A₀)
  obtain ⟨d₁, h₁⟩ := IsTorsorDerivation.exists_lift (i := (TwoChartTorsor.Hom.id U).hom₁) hμ
    (fun _ ↦ rfl) (paramDerivation D C.A₁)
  obtain ⟨e₀, he₀, hr₀⟩ := h₀.exists_extend (i' := (TwoChartTorsor.Hom.id U).homOverlap)
    (fun _ ↦ rfl) (fun _ ↦ rfl) U.ι₀ (d' := paramDerivation D C.A) (paramDerivation_map D C.i₀)
  obtain ⟨e₁, he₁, hr₁⟩ := h₁.exists_extend (i' := (TwoChartTorsor.Hom.id U).homOverlap)
    (fun _ ↦ rfl) (fun _ ↦ rfl) U.ι₁ (d' := paramDerivation D C.A) (paramDerivation_map D C.i₁)
  have he := he₀.sub he₁
  rw [sub_self] at he
  obtain ⟨η, hη, hr⟩ := IsTorsorDerivation.exists_extend (d := 0)
    (i' := (TwoChartTorsor.Hom.id F).homOverlap)
    (fun _ ↦ rfl) (fun _ ↦ rfl) h.homOverlap (d' := 0) (by simp) he
  exact ⟨η, d₀, d₁, e₀, e₁, h₀, h₁, he₀, he₁, hr₀, hr₁, hη, hr⟩

namespace IsKodairaSpencer

variable {h : TwoChartTorsor.Hom z U F}

/-- Kodaira–Spencer classes are additive. -/
theorem sub_zsmul {D D' : Derivation k R R} {η η' : Module.End k F.P}
    (hD : IsKodairaSpencer h D η) (hD' : IsKodairaSpencer h D' η') (n : ℤ) :
    IsKodairaSpencer h (D - n • D') (η - n • η') := by
  obtain ⟨d₀, d₁, e₀, e₁, h₀, h₁, he₀, he₁, hr₀, hr₁, hη, hr⟩ := hD
  obtain ⟨d₀', d₁', e₀', e₁', h₀', h₁', he₀', he₁', hr₀', hr₁', hη', hr'⟩ := hD'
  have hc (A : Type u) [CommRing A] [Algebra k A] :
      ((D - n • D' : Derivation k R R) : R →ₗ[k] R).rTensor A =
        (D : R →ₗ[k] R).rTensor A - n • (D' : R →ₗ[k] R).rTensor A := by
    show LinearMap.rTensorHom A ((D : R →ₗ[k] R) - n • (D' : R →ₗ[k] R)) = _
    rw [map_sub, map_zsmul]
    rfl
  refine ⟨d₀ - n • d₀', d₁ - n • d₁', e₀ - n • e₀', e₁ - n • e₁', ?_, ?_, ?_, ?_, fun a ↦ ?_,
    fun a ↦ ?_, ?_, fun a ↦ ?_⟩
  · rw [hc]; exact h₀.sub_zsmul h₀' n
  · rw [hc]; exact h₁.sub_zsmul h₁' n
  · rw [hc]; exact he₀.sub_zsmul he₀' n
  · rw [hc]; exact he₁.sub_zsmul he₁' n
  · simp [hr₀, hr₀']
  · simp [hr₁, hr₁']
  · simpa using hη.sub_zsmul hη' n
  · simp [hr, hr', smul_sub]; abel

/-- The Kodaira–Spencer map carries the bracket with a lift of an infinitesimal automorphism to the
bracket with the automorphism. -/
theorem lie {D : Derivation k R R} {η : Module.End k F.P} (hD : IsKodairaSpencer h D η)
    {x : Atiyah U} {s : Atiyah F}
    (hx : FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h s) :
    IsKodairaSpencer h ⁅x.toDerivation, D⁆ ⁅s.map, η⁆ := by
  obtain ⟨d₀, d₁, e₀, e₁, h₀, h₁, he₀, he₁, hr₀, hr₁, hη, hr⟩ := hD
  have hc (A : Type u) [CommRing A] [Algebra k A] :
      ((⁅x.toDerivation, D⁆ : Derivation k R R) : R →ₗ[k] R).rTensor A =
        x.base.rTensor A ∘ₗ (D : R →ₗ[k] R).rTensor A -
          (D : R →ₗ[k] R).rTensor A ∘ₗ x.base.rTensor A := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_sub]
    rfl
  have hxm : ∀ a, h.map (x.map a) = s.map (h.map a) :=
    fun a ↦ LinearMap.congr_fun (congrArg FamilyDerivation.map hx) a
  refine ⟨⁅x.map₀, d₀⁆, ⁅x.map₁, d₁⁆, ⁅x.map, e₀⁆, ⁅x.map, e₁⁆, ?_, ?_, ?_, ?_, fun a ↦ ?_,
    fun a ↦ ?_, ?_, fun a ↦ ?_⟩
  · rw [hc]; exact x.isDerivation₀.lie (fun _ ↦ rfl) h₀
  · rw [hc]; exact x.isDerivation₁.lie (fun _ ↦ rfl) h₁
  · rw [hc]; exact x.isDerivation.lie (fun _ ↦ rfl) he₀
  · rw [hc]; exact x.isDerivation.lie (fun _ ↦ rfl) he₁
  · simp [LieRing.of_associative_ring_bracket, hr₀, x.map_ι₀]
  · simp [LieRing.of_associative_ring_bracket, hr₁, x.map_ι₁]
  · have := s.isDerivation.lie (fun _ ↦ rfl) hη
    rwa [LinearMap.comp_zero, LinearMap.zero_comp, sub_zero] at this
  · show s.map (η (h.map a)) - η (s.map (h.map a)) =
      h.map (x.map (e₀ a) - e₀ (x.map a) - (x.map (e₁ a) - e₁ (x.map a)))
    rw [hr, ← hxm a, hr, ← hxm]
    simp only [map_sub]
    abel

/-- A derivation of the parameters whose Kodaira–Spencer class vanishes at a point is there the
value of a derivation along the map of families to the point. -/
theorem exists_familyDerivation {D : Derivation k R R} {η : Module.End k F.P}
    (hD : IsKodairaSpencer h D η) (hη : IsAdjointCoboundary F η) :
    ∃ y : FamilyDerivation h, ∀ r, y.base r = z (D r) := by
  obtain ⟨d₀, d₁, e₀, e₁, h₀, h₁, he₀, he₁, hr₀, hr₁, hη', hr⟩ := hD
  obtain ⟨δ₀, δ₁, ε₀, ε₁, hδ₀, hδ₁, hε, hs₀, hs₁, rfl⟩ := hη
  refine ⟨{
    base := z.toLinearMap ∘ₗ (D : R →ₗ[k] R)
    map₀ := h.map₀.toLinearMap ∘ₗ d₀ - δ₀ ∘ₗ h.map₀.toLinearMap
    map₁ := h.map₁.toLinearMap ∘ₗ d₁ - δ₁ ∘ₗ h.map₁.toLinearMap
    map := h.map.toLinearMap ∘ₗ e₀ - ε₀ ∘ₗ h.map.toLinearMap
    leibniz := fun a b ↦ by simp
    isDerivation₀ := ?_
    isDerivation₁ := ?_
    isDerivation := ?_
    map_ι₀ := fun a ↦ ?_
    map_ι₁ := fun a ↦ ?_ }, fun r ↦ rfl⟩
  · have := (h₀.postcomp (g' := h.hom₀) (e := h.hom₀) fun _ ↦ rfl).sub
      (hδ₀.precomp (g := h.hom₀) (e := h.hom₀) fun _ ↦ rfl)
    rw [LinearMap.zero_comp, sub_zero] at this
    rwa [LinearMap.rTensor_comp]
  · have := (h₁.postcomp (g' := h.hom₁) (e := h.hom₁) fun _ ↦ rfl).sub
      (hδ₁.precomp (g := h.hom₁) (e := h.hom₁) fun _ ↦ rfl)
    rw [LinearMap.zero_comp, sub_zero] at this
    rwa [LinearMap.rTensor_comp]
  · have := (he₀.postcomp (g' := h.homOverlap) (e := h.homOverlap) fun _ ↦ rfl).sub
      (hε.precomp (g := h.homOverlap) (e := h.homOverlap) fun _ ↦ rfl)
    rw [LinearMap.zero_comp, sub_zero] at this
    rwa [LinearMap.rTensor_comp]
  · have hc (a) : h.map (U.ι₀.toAlgHom a) = F.ι₀.toAlgHom (h.map₀ a) := DFunLike.congr_fun h.comm₀ a
    show h.map (e₀ (U.ι₀.toAlgHom a)) - ε₀ (h.map (U.ι₀.toAlgHom a)) =
      F.ι₀.toAlgHom (h.map₀ (d₀ a) - δ₀ (h.map₀ a))
    rw [hr₀, hc, hc, hs₀, map_sub]
  · have hc (a) : h.map (U.ι₁.toAlgHom a) = F.ι₁.toAlgHom (h.map₁ a) := DFunLike.congr_fun h.comm₁ a
    show h.map (e₀ (U.ι₁.toAlgHom a)) - ε₀ (h.map (U.ι₁.toAlgHom a)) =
      F.ι₁.toAlgHom (h.map₁ (d₁ a) - δ₁ (h.map₁ a))
    have hr := hr (U.ι₁.toAlgHom a)
    rw [LinearMap.sub_apply, map_sub, sub_eq_sub_iff_add_eq_add] at hr
    rw [map_sub, ← hs₁, ← hc, ← hc, ← hr₁, sub_eq_sub_iff_add_eq_add, ← hr, add_comm]

/-- The roots of an infinitesimal automorphism on Kodaira–Spencer classes are those of a lift on
derivations. -/
theorem applyRoots {D : Derivation k R R} {η : Module.End k F.P} (hD : IsKodairaSpencer h D η)
    {x : Atiyah U} {s : Atiyah F}
    (hx : FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h s) (l : List ℤ) :
    IsKodairaSpencer h (Point.applyRoots (lieHom (Derivation k R R) x.toDerivation) l D)
      (Point.applyRoots s.commutator l η) := by
  induction l generalizing D η with
  | nil => exact hD
  | cons a l ih => exact ih ((hD.lie hx).sub_zsmul hD a)

end IsKodairaSpencer

/-- Brackets with related elements, with roots subtracted. -/
theorem ofSource_applyRoots {h : TwoChartTorsor.Hom z U F} {x y : Atiyah U} {s t : Atiyah F}
    (hx : FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h s)
    (hy : FamilyDerivation.ofSource h y = FamilyDerivation.ofTarget h t) (l : List ℤ) :
    FamilyDerivation.ofSource h (applyRoots (lieHom (Atiyah U) x) l y) =
      FamilyDerivation.ofTarget h (applyRoots (lieHom (Atiyah F) s) l t) := by
  induction l generalizing y t with
  | nil => exact hy
  | cons a l ih =>
    refine ih ?_
    rw [map_sub, map_sub, map_zsmul, map_zsmul, hy, lieHom_apply, lieHom_apply,
      FamilyDerivation.ofSource_lie h hx hy]

/-- **The roots of an infinitesimal automorphism on a versal family.** An infinitesimal automorphism
`s` of the torsor at a point lifts to an element `x` of the Atiyah algebra that vanishes there. The
roots of `s` on the infinitesimal automorphisms are roots of `x` on the elements vanishing at the
point, and the negatives of its roots on the vertical derivations over the overlap modulo
coboundaries are roots of `x` on the conormal vectors that the Atiyah algebra kills. -/
theorem IsVersal.exists_lift [Algebra.FormallySmooth k R] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {h : TwoChartTorsor.Hom z U F} (hv : IsVersal h) (s : Atiyah F)
    {l₁ l₂ : List ℤ} (h₁ : ∀ t : Atiyah F, applyRoots (lieHom (Atiyah F) s) l₁ t = 0)
    (h₂ : ∀ η : Module.End k F.P, IsTorsorDerivation (TwoChartTorsor.Hom.id F).homOverlap 0 η →
      IsAdjointCoboundary F (applyRoots s.commutator l₂ η)) :
    ∃ x : Atiyah U, FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h s ∧
      (∀ r : R, ⁅x, r⁆ ∈ RingHom.ker z) ∧
      (∀ y : Atiyah U, (∀ r : R, ⁅y, r⁆ ∈ RingHom.ker z) →
        applyRoots (lieHom (Atiyah U) x) l₁ y ∈ RingHom.ker z • (⊤ : Submodule R (Atiyah U))) ∧
      ∀ r ∈ RingHom.ker z, (∀ y : Atiyah U, ⁅y, r⁆ ∈ RingHom.ker z) →
        applyRoots (lieHom R x) (l₂.map Neg.neg) r ∈ RingHom.ker z ^ 2 := by
  obtain ⟨x, hx⟩ := hv.surjective (FamilyDerivation.ofTarget h s)
  have hxz (r : R) : z (x.base r) = 0 := by
    have hr := LinearMap.congr_fun (congrArg FamilyDerivation.base hx) r
    refine Eq.trans hr ?_
    show s.base (z r) = 0
    have h1 : s.base 1 = 0 := by simpa using s.leibniz 1 1
    rw [← mul_one (z r), ← smul_eq_mul, map_smul, h1, smul_zero]
  refine ⟨x, hx, hxz, fun y hy ↦ ?_, fun r hr hry ↦ ?_⟩
  · obtain ⟨t, ht⟩ := exists_ofSource_eq_ofTarget h hy
    refine hv.mem_of_eq_zero _ ?_
    rw [ofSource_applyRoots hx ht, h₁, map_zero]
  · have hlie : lieHom R x = lieHom R x.toDerivation := rfl
    rw [hlie]
    refine mem_ker_sq_of_forall_derivation z ?_ fun D ↦ ?_
    · refine (map_applyRoots (f := (z : R →+ k)) (T' := 0) hxz _ r).trans ?_
      rw [show (z : R →+ k) r = 0 from hr]
      exact (map_applyRoots (f := (0 : k →+ k)) (T := 0) (fun _ ↦ rfl) _ 0).symm
    · obtain ⟨η, hη⟩ := exists_isKodairaSpencer hμ h D
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hη', -⟩ := id hη
      obtain ⟨y', hy'⟩ := (hη.applyRoots hx l₂).exists_familyDerivation (h₂ η hη')
      obtain ⟨y, rfl⟩ := hv.surjective y'
      rw [apply_applyRoots_neg z hxz, ← hy']
      exact mul_eq_zero_of_right _ (hry y)

end SatakeTheory.CoarseFunctor
