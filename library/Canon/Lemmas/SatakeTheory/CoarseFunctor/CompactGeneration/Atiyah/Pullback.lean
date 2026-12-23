/-
Derivations of base changes of families of torsors.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Naturality
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Derivations of base changes of families

Let `h : T → T'` be a map of families, so that `T'` is a base change of `T`.  A derivation along a
map out of `T'` is the same as a derivation of the parameters with a derivation along the composite
with `h` over it.  If the parameters of `T'` are formally smooth over those of `T`, every derivation
along the composite extends.

* `SatakeTheory.CoarseFunctor.FamilyDerivation.existsUnique_precomp`: the cartesian square.
* `SatakeTheory.CoarseFunctor.FamilyDerivation.exists_precomp_eq`: extension of derivations.
-/

noncomputable section

open TrivSqZeroExt
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R''] {f : R →ₐ[k] R'} {f' : R' →ₐ[k] R''} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''} {h : TwoChartTorsor.Hom f T T'}
  {h' : TwoChartTorsor.Hom f' T' T''} {E : TwoChartTorsor H C (TrivSqZeroExt R'' R'')}
  {s : TwoChartTorsor.Hom (inlAlgHom k R'' R'') T'' E}

/-- The map `f + ε D` to the dual numbers for a derivation `D` along `f`. -/
def dualHom (f : R →ₐ[k] R') (D : R →ₗ[k] R') (hD : ∀ a b, D (a * b) = f a * D b + f b * D a) :
    R →ₐ[k] TrivSqZeroExt R' R' :=
  .ofLinearMap
    ((inlAlgHom k R' R').toLinearMap ∘ₗ f.toLinearMap + (inrHom R' R').restrictScalars k ∘ₗ D)
    (by ext <;> simp [show D 1 = 0 by simpa using hD 1 1]) fun a b ↦ by
      ext <;> simp [TrivSqZeroExt.snd_mul, hD, mul_comm]

theorem dualHom_apply (D : R →ₗ[k] R') (hD : ∀ a b, D (a * b) = f a * D b + f b * D a) (a : R) :
    dualHom f D hD a = inl (f a) + inr (D a) :=
  rfl

/-- The lifting property of formally smooth maps for algebras over a common base. -/
theorem exists_comp_eq_of_formallySmooth (hf : f.toRingHom.FormallySmooth) {S S₀ : Type u}
    [CommRing S] [Algebra k S] [CommRing S₀] [Algebra k S₀] {p : S →ₐ[k] S₀}
    (hp : Function.Surjective p) (hn : IsNilpotent (RingHom.ker p)) (g : R →ₐ[k] S)
    (q : R' →ₐ[k] S₀) (h : p.comp g = q.comp f) :
    ∃ g' : R' →ₐ[k] S, g'.comp f = g ∧ p.comp g' = q := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let := (q.comp f).toRingHom.toAlgebra
  have : Algebra.FormallySmooth R R' := hf
  let p' : S →ₐ[R] S₀ := { p with commutes' := DFunLike.congr_fun h }
  let q' : R' →ₐ[R] S₀ := { q with commutes' := fun r ↦ rfl }
  let l := Algebra.FormallySmooth.liftOfSurjective q' p' hp hn
  have hl : ∀ r, l (f r) = g r := l.commutes
  refine ⟨{ l with commutes' := fun t ↦ ?_ }, AlgHom.ext hl, AlgHom.ext
    (Algebra.FormallySmooth.liftOfSurjective_apply q' p' hp hn)⟩
  exact (congrArg l (f.commutes t).symm).trans ((hl _).trans (g.commutes t))

/-- The map `h + ε x` reduces to `h`. -/
theorem IsExpansion.maps_comp {h : TwoChartTorsor.Hom f' T' T''} {x : FamilyDerivation h}
    {g : R' →ₐ[k] TrivSqZeroExt R'' R''} {F : TwoChartTorsor.Hom g T' E} (hx : IsExpansion s x F)
    {r : TwoChartTorsor.Hom (fstHom k R'' R'') E T''}
    (hrs : (r.comp s).maps = (TwoChartTorsor.Hom.id T'').maps) : (r.comp F).maps = h.maps := by
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hrs ⊢
  have h₀ : r.map₀ (paramHom E.P₀ (inr 1)) = 0 := (r.hom₀.apply_paramHom _).trans (by simp)
  have h₁ : r.map₁ (paramHom E.P₁ (inr 1)) = 0 := (r.hom₁.apply_paramHom _).trans (by simp)
  have h₂ : r.map (paramHom E.P (inr 1)) = 0 := (r.homOverlap.apply_paramHom _).trans (by simp)
  refine ⟨AlgHom.ext fun a ↦ ?_, AlgHom.ext fun a ↦ ?_, AlgHom.ext fun a ↦ ?_⟩
  · refine (congrArg r.map₀ (hx.map₀_eq a)).trans ?_
    rw [map_add, map_mul, h₀, zero_mul, add_zero]
    exact DFunLike.congr_fun hrs.1 _
  · refine (congrArg r.map₁ (hx.map₁_eq a)).trans ?_
    rw [map_add, map_mul, h₁, zero_mul, add_zero]
    exact DFunLike.congr_fun hrs.2.1 _
  · refine (congrArg r.map (hx.map_eq a)).trans ?_
    rw [map_add, map_mul, h₂, zero_mul, add_zero]
    exact DFunLike.congr_fun hrs.2.2 _

/-- The map `h + ε x` composed with a map of families. -/
theorem IsExpansion.precomp {x : FamilyDerivation h'} {g : R' →ₐ[k] TrivSqZeroExt R'' R''}
    {F : TwoChartTorsor.Hom g T' E} (hx : IsExpansion s x F) (h : TwoChartTorsor.Hom f T T') :
    IsExpansion s (x.precomp h) (F.comp h) :=
  ⟨fun _ ↦ hx.apply_eq _, fun _ ↦ hx.map₀_eq _, fun _ ↦ hx.map₁_eq _, fun _ ↦ hx.map_eq _⟩

namespace FamilyDerivation

/-- A derivation along a composite extends over a map of the parameters to the dual numbers. -/
theorem exists_precomp_eq_of_algHom (x : FamilyDerivation (h'.comp h))
    (g : R' →ₐ[k] TrivSqZeroExt R'' R'') (hg : ∀ a, (g a).fst = f' a)
    (hx : ∀ r, (g (f r)).snd = x.base r) :
    ∃ y : FamilyDerivation h', (∀ a, y.base a = (g a).snd) ∧ y.precomp h = x := by
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily T''
  obtain ⟨g₀, F₀, h₀⟩ := x.exists_isExpansion s
  have e : g₀ = g.comp f := AlgHom.ext fun a ↦ (h₀.apply_eq a).trans
    (TrivSqZeroExt.ext (by simp [hg]) (by simp [hx]))
  obtain ⟨F, hF⟩ := h.exists_factor e F₀
  have hg' : (fstHom k R'' R'').comp g = f' := AlgHom.ext hg
  obtain ⟨y, hy⟩ := exists_isExpansion_of_hom hrs F hg' (h.maps_eq_of_comp hg'.symm
    ((TwoChartTorsor.Hom.maps_comp_congr hF rfl).trans (h₀.maps_comp hrs)))
  exact ⟨y, fun a ↦ by simp [hy.apply_eq], (hy.precomp h).eq_of_maps_eq h₀ e.symm hF⟩

/-- A derivation along a map out of a base change is determined by its values on the parameters and
its composite with the base change. -/
theorem eq_of_precomp_eq {y z : FamilyDerivation h'} (hb : y.base = z.base)
    (hp : y.precomp h = z.precomp h) : y = z := by
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily T''
  obtain ⟨g, F, hy⟩ := y.exists_isExpansion s
  obtain ⟨g', F', hz⟩ := z.exists_isExpansion s
  have e : g = g' := AlgHom.ext fun a ↦ (hy.apply_eq a).trans (hb ▸ (hz.apply_eq a).symm)
  exact hy.eq_of_maps_eq hz e (h.maps_eq_of_comp e.symm
    ((hy.precomp h).maps_eq (hp ▸ hz.precomp h)))

/-- **Derivations along a map out of a base change** are the derivations of the parameters with a
derivation along the composite over them. -/
theorem existsUnique_precomp (D : R' →ₗ[k] R'') (hD : ∀ a b, D (a * b) = f' a * D b + f' b * D a)
    (x : FamilyDerivation (h'.comp h)) (hx : ∀ r, D (f r) = x.base r) :
    ∃! y : FamilyDerivation h', y.base = D ∧ y.precomp h = x := by
  obtain ⟨y, hy, hyx⟩ := x.exists_precomp_eq_of_algHom (dualHom f' D hD)
    (fun a ↦ by simp [dualHom_apply]) fun r ↦ by simp [dualHom_apply, hx]
  have hy' : y.base = D := LinearMap.ext fun a ↦ by simp [hy, dualHom_apply]
  exact ⟨y, ⟨hy', hyx⟩, fun z ⟨hz, hzx⟩ ↦ eq_of_precomp_eq (hz.trans hy'.symm) (hzx.trans hyx.symm)⟩

/-- **Derivations extend along smooth changes of the parameters.** -/
theorem exists_precomp_eq (hf : f.toRingHom.FormallySmooth) (x : FamilyDerivation (h'.comp h)) :
    ∃ y : FamilyDerivation h', y.precomp h = x := by
  obtain ⟨g, hg, hg'⟩ := exists_comp_eq_of_formallySmooth hf (p := fstHom k R'' R'')
    (fun x ↦ ⟨inl x, rfl⟩) ⟨2, kerIdeal_sq R'' R''⟩ (dualHom (f'.comp f) x.base x.leibniz) f'
    (AlgHom.ext fun a ↦ by simp [dualHom_apply])
  obtain ⟨y, -, hy⟩ := x.exists_precomp_eq_of_algHom g (DFunLike.congr_fun hg') fun r ↦ by
    simp [show g (f r) = _ from DFunLike.congr_fun hg r, dualHom_apply]
  exact ⟨y, hy⟩

end FamilyDerivation

end SatakeTheory.CoarseFunctor
