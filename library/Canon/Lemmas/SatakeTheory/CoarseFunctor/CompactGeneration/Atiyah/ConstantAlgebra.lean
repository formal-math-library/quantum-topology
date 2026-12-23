/-
Lie algebras of derivations that are bases of the derivations along all maps.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Dictionary.Versal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.SmoothPullback
import Mathlib.Algebra.Lie.Prod
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Constant Lie algebras of derivations

A Lie algebra over `k` that acts on a family by derivations is constant if its extension of scalars
to the target of every map of families out of the family is the module of derivations along the map.
Constant Lie algebras lift along etale changes of the parameters.  On a family whose derivations are
the pairs of derivations along two maps to it they add up.

* `SatakeTheory.CoarseFunctor.IsConstantAlgebra`: the notion.
* `SatakeTheory.CoarseFunctor.IsConstantAlgebra.exists_lift`: etale changes of the parameters.
* `SatakeTheory.CoarseFunctor.exists_prod_lift`,
  `SatakeTheory.CoarseFunctor.exists_isBaseChange_derivation`: sums.
-/

noncomputable section

open TrivSqZeroExt
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R''] {f : R →ₐ[k] R'} {f' : R' →ₐ[k] R''} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''} {h : TwoChartTorsor.Hom f T T'}

/-- The uniqueness of lifts for formally unramified maps of algebras over a common base. -/
theorem eq_of_formallyUnramified (hf : f.toRingHom.FormallyUnramified) {S S₀ : Type u} [CommRing S]
    [Algebra k S] [CommRing S₀] [Algebra k S₀] {p : S →ₐ[k] S₀} (hn : IsNilpotent (RingHom.ker p))
    {g g' : R' →ₐ[k] S} (h : g.comp f = g'.comp f) (hp : p.comp g = p.comp g') : g = g' := by
  let := f.toRingHom.toAlgebra
  let := (g.comp f).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified R R' := hf
  let l : R' →ₐ[R] S := { g with commutes' := fun _ ↦ rfl }
  let l' : R' →ₐ[R] S := { g' with commutes' := fun r ↦ (DFunLike.congr_fun h r).symm }
  have e : l = l' := Algebra.FormallyUnramified.lift_unique_of_ringHom p.toRingHom hn l l'
    (RingHom.ext fun r ↦ DFunLike.congr_fun hp r)
  exact AlgHom.ext fun r ↦ DFunLike.congr_fun e r

namespace FamilyDerivation

/-- Derivations extend in exactly one way along etale changes of the parameters. -/
theorem bijective_precomp (hf : f.toRingHom.FormallyEtale) (h : TwoChartTorsor.Hom f T T')
    (h' : TwoChartTorsor.Hom f' T' T'') :
    Function.Bijective fun y : FamilyDerivation h' ↦ y.precomp h := by
  algebraize [f.toRingHom]
  refine ⟨fun y z hyz ↦ eq_of_precomp_eq ?_ hyz, fun x ↦ x.exists_precomp_eq
    (inferInstanceAs (Algebra.FormallySmooth R R'))⟩
  have e : dualHom f' y.base y.leibniz = dualHom f' z.base z.leibniz :=
    eq_of_formallyUnramified (f := f) (inferInstanceAs (Algebra.FormallyUnramified R R'))
      (p := fstHom k R'' R'') ⟨2, kerIdeal_sq R'' R''⟩
      (AlgHom.ext fun a ↦ TrivSqZeroExt.ext (by simp [dualHom_apply])
        (by simpa [dualHom_apply] using
          show y.base (f a) = z.base (f a) from LinearMap.congr_fun (congrArg base hyz) a))
      (AlgHom.ext fun a ↦ by simp [dualHom_apply])
  exact LinearMap.ext fun a ↦ by simpa [dualHom_apply] using congrArg snd (DFunLike.congr_fun e a)

/-- A derivation of the source of a map of families followed by the map, over `k`. -/
def ofSourceScalars (h : TwoChartTorsor.Hom f T T') : Atiyah T →ₗ[k] FamilyDerivation h where
  toFun := ofSource h
  map_add' := map_add (ofSource h)
  map_smul' c x := by
    rw [← algebraMap_smul R c x, LinearMap.map_smulₛₗ]
    exact (congrArg (· • _) (f.commutes c)).trans (algebraMap_smul R' c _)

end FamilyDerivation

open FamilyDerivation

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- **A constant Lie algebra of derivations**: over the parameters of the target of each map of
families out of the family it is a basis of the derivations along the map. -/
def IsConstantAlgebra (θ : 𝔤 →ₗ⁅k⁆ Atiyah T) : Prop :=
  ∀ {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S} {T' : TwoChartTorsor H C S}
    (h : TwoChartTorsor.Hom f T T'), IsBaseChange S (ofSourceScalars h ∘ₗ (θ : 𝔤 →ₗ[k] Atiyah T))

/-- A linear lift of a Lie algebra of derivations along a map is one of Lie algebras if derivations
of the target are determined on the source. -/
theorem lie_of_ofTarget_eq (h : TwoChartTorsor.Hom f T T')
    (hinj : Function.Injective (ofTarget h)) {θ : 𝔤 →ₗ⁅k⁆ Atiyah T} {θ' : 𝔤 →ₗ[k] Atiyah T'}
    (hθ : ∀ x, ofTarget h (θ' x) = ofSource h (θ x)) (x y : 𝔤) : θ' ⁅x, y⁆ = ⁅θ' x, θ' y⁆ :=
  hinj ((hθ _).trans (θ.map_lie x y ▸ ofSource_lie h (hθ x).symm (hθ y).symm))

/-- **Constant Lie algebras lift along etale changes of the parameters.** -/
theorem IsConstantAlgebra.exists_lift {θ : 𝔤 →ₗ⁅k⁆ Atiyah T} (hθ : IsConstantAlgebra θ)
    (hf : f.toRingHom.FormallyEtale) (h : TwoChartTorsor.Hom f T T') :
    ∃ θ' : 𝔤 →ₗ⁅k⁆ Atiyah T', (∀ x, ofTarget h (θ' x) = ofSource h (θ x)) ∧
      IsConstantAlgebra θ' := by
  let e : Atiyah T' ≃ₗ[R'] FamilyDerivation h :=
    .ofBijective (ofTarget h) (bijective_precomp hf h (TwoChartTorsor.Hom.id T'))
  let θ' : 𝔤 →ₗ[k] Atiyah T' :=
    (e.symm.restrictScalars k).toLinearMap ∘ₗ ofSourceScalars h ∘ₗ (θ : 𝔤 →ₗ[k] Atiyah T)
  have hθ' : ∀ x, ofTarget h (θ' x) = ofSource h (θ x) := fun x ↦ e.apply_symm_apply _
  refine ⟨{ θ' with map_lie' := fun {x y} ↦ lie_of_ofTarget_eq h e.injective hθ' x y }, hθ', ?_⟩
  intro S _ _ f' T'' h'
  let e' : FamilyDerivation h' ≃ₗ[S] FamilyDerivation (h'.comp h) :=
    .ofBijective ⟨⟨fun y ↦ y.precomp h, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ (bijective_precomp hf h h')
  have h₁ := (hθ (h'.comp h)).comp (IsBaseChange.ofEquiv e'.symm)
  refine (congrArg (IsBaseChange S) (LinearMap.ext fun x ↦ e'.injective ?_)).mp h₁
  refine (e'.apply_symm_apply _).trans ?_
  exact congrArg (postcomp h') (hθ' x).symm

section Pairs

variable {R₁ R₂ S : Type u} [CommRing R₁] [Algebra k R₁] [CommRing R₂] [Algebra k R₂] [CommRing S]
  [Algebra k S] {f₁ : R₁ →ₐ[k] S} {f₂ : R₂ →ₐ[k] S} {T₁ : TwoChartTorsor H C R₁}
  {T₂ : TwoChartTorsor H C R₂} {T : TwoChartTorsor H C S} {i : TwoChartTorsor.Hom f₁ T₁ T}
  {j : TwoChartTorsor.Hom f₂ T₂ T} {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra k 𝔥]

/-- **The sum of constant Lie algebras** on a family whose derivations are the pairs of derivations
along two maps to it. -/
theorem exists_prod_lift
    (hij : Function.Bijective fun x : Atiyah T ↦ (ofTarget i x, ofTarget j x))
    {θ : 𝔤 →ₗ⁅k⁆ Atiyah T₁} (hθ : IsConstantAlgebra θ) {η : 𝔥 →ₗ⁅k⁆ Atiyah T₂}
    (hη : IsConstantAlgebra η) : ∃ φ : 𝔤 × 𝔥 →ₗ⁅k⁆ Atiyah T,
      (∀ x, ofTarget i (φ x) = ofSource i (θ x.1)) ∧
      (∀ x, ofTarget j (φ x) = ofSource j (η x.2)) ∧
      IsBaseChange S (φ : 𝔤 × 𝔥 →ₗ[k] Atiyah T) := by
  let e : Atiyah T ≃ₗ[S] FamilyDerivation i × FamilyDerivation j :=
    .ofBijective ((ofTarget i).prod (ofTarget j)) hij
  let φ : 𝔤 × 𝔥 →ₗ[k] Atiyah T := (e.symm.restrictScalars k).toLinearMap ∘ₗ
    (ofSourceScalars i ∘ₗ (θ : 𝔤 →ₗ[k] Atiyah T₁)).prodMap
      (ofSourceScalars j ∘ₗ (η : 𝔥 →ₗ[k] Atiyah T₂))
  have hφ : ∀ x, (ofTarget i (φ x), ofTarget j (φ x)) = (ofSource i (θ x.1), ofSource j (η x.2)) :=
    fun x ↦ e.apply_symm_apply _
  have h₁ : ∀ x, ofTarget i (φ x) = ofSource i (θ x.1) := fun x ↦ congrArg Prod.fst (hφ x)
  have h₂ : ∀ x, ofTarget j (φ x) = ofSource j (η x.2) := fun x ↦ congrArg Prod.snd (hφ x)
  refine ⟨{ φ with map_lie' := fun {x y} ↦ hij.1 (Prod.ext ?_ ?_) }, h₁, h₂, ?_⟩
  · exact (h₁ _).trans (θ.map_lie x.1 y.1 ▸ ofSource_lie i (h₁ x).symm (h₁ y).symm)
  · exact (h₂ _).trans (η.map_lie x.2 y.2 ▸ ofSource_lie j (h₂ x).symm (h₂ y).symm)
  · exact ((hθ i).prodMap _ _ (hη j)).comp (IsBaseChange.ofEquiv e.symm)

/-- **The derivations of the parameters over those of one factor**: a constant Lie algebra of the
other factor is a basis of them. -/
theorem exists_isBaseChange_derivation [Algebra R₁ S] [IsScalarTower k R₁ S]
    (hf₁ : ∀ r, algebraMap R₁ S r = f₁ r)
    (hij : Function.Bijective fun x : Atiyah T ↦ (ofTarget i x, ofTarget j x))
    {η : 𝔥 →ₗ⁅k⁆ Atiyah T₂} (hη : IsConstantAlgebra η) {ψ : 𝔥 → Atiyah T}
    (hi : ∀ y, ofTarget i (ψ y) = 0) (hj : ∀ y, ofTarget j (ψ y) = ofSource j (η y)) :
    ∃ D : 𝔥 →ₗ[k] Derivation R₁ S S, (∀ y s, D y s = (ψ y).base s) ∧ IsBaseChange S D := by
  let e : LinearMap.ker (ofTarget i) ≃ₗ[S] FamilyDerivation j :=
    .ofBijective (ofTarget j ∘ₗ (LinearMap.ker (ofTarget i)).subtype)
      ⟨fun x y h ↦ Subtype.ext (hij.1 (Prod.ext (x.2.trans y.2.symm) h)), fun z ↦ by
        obtain ⟨x, hx⟩ := hij.2 (0, z)
        exact ⟨⟨x, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩⟩
  let e' := e.symm.trans (kerOfTarget hf₁ i)
  refine ⟨(e'.restrictScalars k).toLinearMap ∘ₗ ofSourceScalars j ∘ₗ (η : 𝔥 →ₗ[k] Atiyah T₂),
    fun y s ↦ ?_, (hη j).comp (IsBaseChange.ofEquiv e')⟩
  have h : e.symm (ofSource j (η y)) = ⟨ψ y, hi y⟩ := e.symm_apply_eq.2 (hj y).symm
  exact congrArg (fun x ↦ x.1.base s) h

end Pairs

end SatakeTheory.CoarseFunctor
