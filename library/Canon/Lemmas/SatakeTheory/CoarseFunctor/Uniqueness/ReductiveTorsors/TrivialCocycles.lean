import Canon.Lemmas.LanglandsTheory.LoopPosition.GroupExtension
import Canon.Lemmas.FurtherProofs.CurveTorsor.Torsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CentralQuotient
import Canon.Lemmas.ShortProofs.GoodLocus.HopfFiniteType

/-!
# Steinberg's theorem for reductive groups over the function field of a curve

Let `G` be a connected reductive group over an algebraically closed field `k` of characteristic
zero, `K` an algebraically closed field over `k` and `F` the function field of a curve over `K`. The
image of a cocycle of the Galois group of `F` in the quotient of `G` by the central torus is
trivial, because the quotient is semisimple. So the cocycle is equivalent to one with values in the
central torus, and these are trivial as well.

## Main definitions

* `SatakeTheory.CoarseFunctor.mapPoint`: a homomorphism of groups on points.
* `SatakeTheory.CoarseFunctor.towerPoint`: points over a field between.

## Main results

* `SatakeTheory.CoarseFunctor.exists_eq_mul_inv_of_quotient`: extensions by a torus.
* `SatakeTheory.CoarseFunctor.exists_mul_comp_eq`: reductive groups.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Coalgebra CurveTorsor
open scoped Topology

universe u

namespace SatakeTheory.CoarseFunctor

section Restriction

variable {k Ω A H : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommRing A] [HopfAlgebra k A]
  [CommRing H] [HopfAlgebra k H]

/-- A homomorphism of groups on the points over an extension of the field. -/
def mapPoint (f : A →ₐc[k] H) :
    WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) →* WithConv (Ω ⊗[k] A →ₐ[Ω] Ω) where
  toFun z := toConv (z.ofConv.comp
    (Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) f : Ω ⊗[k] A →ₐ[Ω] Ω ⊗[k] H))
  map_one' := ofConv_injective (AlgHom.ext fun a => by
    simp only [AlgHom.convOne_apply, AlgHom.comp_apply]
    exact congrArg _ (CoalgHomClass.counit_comp_apply
      (Bialgebra.TensorProduct.map (BialgHom.id Ω Ω) f) a))
  map_mul' s t := ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib s t _)

/-- The values of the image of a point. -/
@[simp]
theorem mapPoint_apply (f : A →ₐc[k] H) (z : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) (a : A) :
    (mapPoint f z).ofConv (1 ⊗ₜ a) = z.ofConv (1 ⊗ₜ f a) := by
  simp [mapPoint]

/-- The image of a point commutes with automorphisms of the field. -/
theorem mapPoint_twistPoint (f : A →ₐc[k] H) (σ : Ω ≃ₐ[k] Ω) (z : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) :
    mapPoint f (twistPoint σ z) = twistPoint σ (mapPoint f z) :=
  point_ext fun a => by simp

end Restriction

/-- **Cocycles with values in an extension of a semisimple group by a torus** are trivial over the
function field of a curve. -/
theorem exists_eq_mul_inv_of_quotient {k Ω A H : Type u} {K X : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field K] [Algebra k K] [CurveField.IsCurveField k K] [Field Ω] [Algebra K Ω]
    [Algebra k Ω] [IsScalarTower k K Ω] [IsAlgClosure K Ω] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
    [LieAlgebra.IsKilling k (PointDerivation k A)] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {f : A →ₐc[k] H}
    (hf : Function.Surjective (mapPoint (Ω := Ω) f)) {φ : Ω ⊗[k] H →ₐc[Ω] AddMonoidAlgebra Ω X}
    (hφ : Function.Surjective φ) (hfφ : ∀ z, z ∈ Set.range (torusPointHom φ) ↔ mapPoint f z = 1)
    {c : (Ω ≃ₐ[K] Ω) → WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)}
    (hc : ∀ σ τ, c (σ * τ) = c σ * twistPoint (σ.restrictScalars k) (c τ))
    (h1 : ∀ᶠ σ in 𝓝 1, c σ = 1) :
    ∃ g, ∀ σ, c σ = g * (twistPoint (σ.restrictScalars k) g)⁻¹ := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : IsGalois K Ω := ⟨⟩
  let T (σ : Ω ≃ₐ[K] Ω) : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) →* WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) :=
    twistHom (σ.restrictScalars k)
  have hT (σ τ z) : T σ (T τ z) = T (σ * τ) z := twistPoint_twistPoint _ _ z
  have hfT (σ z) : mapPoint f (T σ z) = twistPoint (σ.restrictScalars k) (mapPoint f z) :=
    mapPoint_twistPoint f _ z
  -- the cocycle is trivial in the semisimple quotient
  obtain ⟨g₀, hg₀⟩ := exists_eq_mul_inv_twistPoint (k := k) (K := K) (H := A)
    (c := fun σ => mapPoint f (c σ))
    (fun σ τ => by rw [hc, map_mul, mapPoint_twistPoint]) (h1.mono fun σ h => by rw [h, map_one])
  obtain ⟨g, rfl⟩ := hf g₀
  -- so it is equivalent to one with values in the torus
  obtain ⟨z, hz⟩ := exists_eq_mul_inv_of_torus (K := K) (k := k) hφ
    (fun σ t => (hfφ _).2 (by
      rw [mapPoint_twistPoint, (hfφ _).1 ⟨t, rfl⟩]
      exact map_one (twistHom (σ.restrictScalars k))))
    (c := fun σ => g⁻¹ * c σ * T σ g)
    (fun σ => (hfφ _).2 (by
      rw [map_mul, map_mul, map_inv, hfT, hg₀]
      group))
    (fun σ τ => by
      change _ = _ * T σ _
      rw [map_mul, map_mul, map_inv, hT, hc]
      change g⁻¹ * (c σ * T σ (c τ)) * _ = _
      group)
    ((h1.and (eventually_twistPoint_eq g)).mono fun σ h => by
      change g⁻¹ * c σ * twistPoint _ g = 1
      rw [h.1, h.2, mul_one, inv_mul_cancel])
  refine ⟨g * z, fun σ => ?_⟩
  have h : g⁻¹ * c σ * T σ g = z * (T σ z)⁻¹ := hz σ
  change c σ = g * z * (T σ (g * z))⁻¹
  rw [map_mul, mul_inv_rev, ← mul_assoc, mul_assoc g, ← h]
  group

section Tower

variable {k K Ω A H : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]

variable (K) in
/-- The points of a group as points of the group over a field between. -/
def towerPoint : WithConv (H →ₐ[k] Ω) ≃* WithConv (Ω ⊗[K] (K ⊗[k] H) →ₐ[Ω] Ω) :=
  MulEquiv.trans (MulEquiv.symm
    { toFun z := toConv (extensionHom H K Ω z.ofConv)
      invFun g := toConv ((extensionHom H K Ω).symm g.ofConv)
      left_inv z := ofConv_injective ((extensionHom H K Ω).symm_apply_apply _)
      right_inv g := ofConv_injective ((extensionHom H K Ω).apply_symm_apply _)
      map_mul' f g := ofConv_injective (AlgHom.ext fun x => by
        change (f * g).ofConv (1 ⊗ₜ[k] x) = _
        rw [AlgHom.convMul_apply, AlgHom.convMul_apply, TensorProduct.comul_tmul,
          ← (ℛ k x).eq]
        simp [extensionHom, TensorProduct.tmul_sum, map_sum]) })
    extendPoint

/-- The values of the point over the field between. -/
@[simp]
theorem towerPoint_apply (g : WithConv (H →ₐ[k] Ω)) (a : H) :
    (towerPoint K g).ofConv (1 ⊗ₜ (1 ⊗ₜ a)) = g.ofConv a := by
  simp [towerPoint, extensionHom]

/-- A point over the field between is determined by its values on the functions of the group. -/
theorem towerPoint_ext {z w : WithConv (Ω ⊗[K] (K ⊗[k] H) →ₐ[Ω] Ω)}
    (h : ∀ a : H, z.ofConv (1 ⊗ₜ (1 ⊗ₜ a)) = w.ofConv (1 ⊗ₜ (1 ⊗ₜ a))) : z = w := by
  obtain ⟨g, rfl⟩ := (towerPoint K).surjective z
  obtain ⟨g', rfl⟩ := (towerPoint K).surjective w
  exact congrArg _ (ofConv_injective (AlgHom.ext fun a => by simpa using h a))

/-- The image of a point in another group. -/
theorem mapPoint_towerPoint (f : A →ₐc[k] H) (g : WithConv (H →ₐ[k] Ω)) :
    mapPoint (Bialgebra.TensorProduct.map (BialgHom.id K K) f) (towerPoint K g) =
      towerPoint K (toConv (g.ofConv.comp (f : A →ₐ[k] H))) :=
  towerPoint_ext fun a => by simp

end Tower

variable {k K Ω H : Type u} {F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field K]
  [Algebra k K] [IsAlgClosed K] [Field F] [Algebra K F] [CurveField.IsCurveField K F] [Field Ω]
  [Algebra F Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K F Ω] [IsScalarTower k K Ω]
  [IsAlgClosure F Ω] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The extension of a closed torus is closed. -/
theorem surjective_extensionTorus {X : Type*} [AddCommGroup X] {τ : H →ₐc[k] AddMonoidAlgebra k X}
    (hτ : Function.Surjective τ) : Function.Surjective (extensionTorus Ω τ) := fun x => by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | single x r =>
    obtain ⟨h, hh⟩ := hτ (AddMonoidAlgebra.single x 1)
    refine ⟨r ⊗ₜ h, ?_⟩
    rw [extensionTorus_tmul, hh, coefficientsHom_single]
    simp

omit [IsAlgClosed K] in
/-- The points of the central torus are those that are trivial on the invariant functions. -/
theorem mem_range_torusPointHom_iff (hH : IsReductive k H) {g : WithConv (H →ₐ[k] Ω)} :
    towerPoint K g ∈ Set.range (torusPointHom (extensionTorus Ω (extensionTorus K
        (toralTorusMap (isToral_center hH))))) ↔
      ∀ h ∈ centralInvariants hH, g.ofConv h = algebraMap k Ω (counit h) := by
  let X := toralCharacters (isToral_center hH)
  let τ := toralTorusMap (isToral_center hH)
  let C : AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra Ω X :=
    ((coefficientsHom Ω X).restrictScalars k).comp (coefficientsHom K X)
  have hτ (s : WithConv (AddMonoidAlgebra Ω X →ₐ[Ω] Ω)) (h : H) :
      (torusPointHom (extensionTorus Ω (extensionTorus K τ)) s).ofConv (1 ⊗ₜ (1 ⊗ₜ h)) =
        s.ofConv (C (τ h)) := by
    change s.ofConv (extensionTorus Ω (extensionTorus K τ) (1 ⊗ₜ (1 ⊗ₜ h))) = _
    rw [extensionTorus_tmul, one_smul, extensionTorus_tmul, one_smul]
    rfl
  constructor
  · rintro ⟨s, hs⟩ h hh
    rw [← towerPoint_apply (K := K), ← hs]
    refine (hτ s h).trans ?_
    have h1 := (mem_invariants_subgroupCoaction (isToral_center hH)).1 hh
    rw [show τ h = _ from toralTorusMap_of_mem (isToral_center hH) 0 h1]
    exact ((s.ofConv.restrictScalars k).comp C).commutes _
  · intro h
    obtain ⟨t, ht⟩ := exists_mul_eq_of_comp_val_eq hH (p := 1) (q := g)
      (AlgHom.ext fun a => ((h a a.2).trans (AlgHom.convOne_apply _).symm).symm)
    rw [one_mul] at ht
    refine ⟨toConv (AddMonoidAlgebra.lift Ω Ω _ ((t : _ →* Ω).comp (AddMonoidAlgebra.of k _))),
      towerPoint_ext fun a => (hτ _ a).trans ?_⟩
    have h2 : ((AddMonoidAlgebra.lift Ω Ω _ ((t : _ →* Ω).comp
        (AddMonoidAlgebra.of k _))).restrictScalars k).comp C = t :=
      algHom_ext_single fun x => by simp [C, coefficientsHom_single]
    refine (AlgHom.congr_fun h2 (τ a)).trans ?_
    rw [towerPoint_apply, ← ht]
    rfl

variable (K) in
include K in
/-- **Steinberg's theorem** for connected reductive groups over the function field of a curve:
the cocycles of the Galois group are trivial. -/
theorem exists_mul_comp_eq (hH : IsReductive k H) {c : (Ω ≃ₐ[F] Ω) → WithConv (H →ₐ[k] Ω)}
    (S : (Ω ≃ₐ[F] Ω) → (Ω →ₐ[k] Ω)) (hS : ∀ σ a, S σ a = σ a)
    (hc : ∀ σ τ, c (σ * τ) = c σ * toConv ((S σ).comp (c τ).ofConv)) (h1 : ∀ᶠ σ in 𝓝 1, c σ = 1) :
    ∃ g, ∀ σ, c σ * toConv ((S σ).comp g.ofConv) = g := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  obtain ⟨A, _, _, f, hf, hA⟩ := exists_quotient hH
  have := isKilling_quotient hH hf hA
  have : IsDomain H := isDomain_of_connectedSpace k H
  have : IsDomain A := hf.isDomain f
  have : Algebra.FiniteType k A :=
    ShortProofs.GoodLocus.finiteType_of_injective (f : A →ₐ[k] H) hf
  have : ConnectedSpace (PrimeSpectrum A) := inferInstance
  have := connectedSpace_tensorProduct k A K
  have := isKilling (k := k) (H := A) K
  have hfin : Module.Finite ℤ (toralCharacters (isToral_center hH)) := by
    have := fg_toralCharacters (isToral_center hH)
    infer_instance
  have htf : Module.IsTorsionFree ℤ (toralCharacters (isToral_center hH)) :=
    have := Module.IsTorsionFree.trans_faithfulSMul ℤ k
      (Module.Dual k (LieAlgebra.center k (PointDerivation k H)).toSubmodule)
    Subtype.val_injective.moduleIsTorsionFree (toralCharacters (isToral_center hH)).subtype
      fun _ _ => rfl
  have hT (σ) (g : WithConv (H →ₐ[k] Ω)) : twistPoint (σ.restrictScalars K) (towerPoint K g) =
      towerPoint K (toConv ((S σ).comp g.ofConv)) := towerPoint_ext fun a => by simp [hS]
  obtain ⟨g, hg⟩ := exists_eq_mul_inv_of_quotient (k := K) (K := F)
    (f := Bialgebra.TensorProduct.map (BialgHom.id K K) f)
    (φ := extensionTorus Ω (extensionTorus K (toralTorusMap (isToral_center hH))))
    (fun g₀ => by
      obtain ⟨p, rfl⟩ := (towerPoint K).surjective g₀
      let F : A →ₐ[k] centralInvariants hH :=
        (f : A →ₐ[k] H).codRestrict _ fun a => (hA _).2 ⟨a, rfl⟩
      let e : A ≃ₐ[k] centralInvariants hH := AlgEquiv.ofBijective F
        ⟨fun a b h => hf (congrArg Subtype.val h), fun h => ((hA h).1 h.2).imp fun _ => Subtype.ext⟩
      obtain ⟨q, hq⟩ := exists_comp_val_eq hH (p.ofConv.comp e.symm)
      refine ⟨towerPoint K (toConv q), (mapPoint_towerPoint f _).trans (congrArg _ ?_)⟩
      refine ofConv_injective (AlgHom.ext fun a => (AlgHom.congr_fun hq (e a)).trans ?_)
      exact congrArg p.ofConv (e.symm_apply_apply a))
    (surjective_extensionTorus (surjective_extensionTorus (toralTorusMap_surjective _)))
    (fun z => by
      obtain ⟨g, rfl⟩ := (towerPoint K).surjective z
      refine (mem_range_torusPointHom_iff hH).trans ?_
      rw [mapPoint_towerPoint]
      have hone {p : WithConv (A →ₐ[k] Ω)} : towerPoint K p = 1 ↔ p = 1 :=
        ⟨fun h => (towerPoint K).injective (h.trans (map_one (towerPoint K)).symm),
          fun h => h ▸ map_one (towerPoint K)⟩
      refine Iff.trans ?_ hone.symm
      refine ⟨fun h => ofConv_injective (AlgHom.ext fun a => ?_), fun h b hb => ?_⟩
      · exact (h _ ((hA _).2 ⟨a, rfl⟩)).trans ((congrArg _
          (CoalgHomClass.counit_comp_apply f a)).trans (AlgHom.convOne_apply a).symm)
      · obtain ⟨a, rfl⟩ := (hA b).1 hb
        exact (AlgHom.congr_fun (congrArg ofConv h) a).trans ((AlgHom.convOne_apply a).trans
          (congrArg _ (CoalgHomClass.counit_comp_apply f a).symm)))
    (c := fun σ => towerPoint K (c σ)) (fun σ τ => by rw [hc, map_mul, hT])
    (h1.mono fun σ h => by rw [h, map_one])
  obtain ⟨g, rfl⟩ := (towerPoint K).surjective g
  refine ⟨g, fun σ => (towerPoint K).injective ?_⟩
  rw [map_mul, hg, ← hT]
  exact inv_mul_cancel_right (G := WithConv (Ω ⊗[K] (K ⊗[k] H) →ₐ[Ω] Ω)) _ _

end SatakeTheory.CoarseFunctor
