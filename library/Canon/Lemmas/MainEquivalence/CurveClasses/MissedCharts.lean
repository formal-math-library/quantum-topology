import Canon.Lemmas.MainEquivalence.CurveBundle.BundleParts
import Canon.Lemmas.MainEquivalence.CurveClasses.IsogenyDegrees
import Canon.Lemmas.MainEquivalence.CurveClasses.LoopCharts
import Canon.Lemmas.MainEquivalence.CurveClasses.MovedDegrees
import Canon.Lemmas.MainEquivalence.Isogeny.BundleMaps
import Canon.Lemmas.MainEquivalence.Isogeny.SmoothBundle
import Canon.Lemmas.MainEquivalence.Regular.NilpotentDifferential
import Canon.Lemmas.MainEquivalence.Torsors.CovectorForms

/-!
# Bundles near one that is not induced along an isogeny

Whether a bundle on a curve is induced along an isogeny of reductive groups depends on its degree
alone.  So a bundle that is not induced has a smooth chart of the stack of bundles without any
induced bundle.

## Main results

* `LanglandsSpectral.TorsorMapAlong.ofMapOver`: inverse images of induced torsors are induced.
* `SatakeTheory.MainEquivalence.exists_chart_of_forall_isEmpty`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicSet ClassicalLanglands HopfAlgebra
  LanglandsStatement Opposite
open LanglandsSpectral (TorsorMapAlong)
open Multiplicative (ofAdd)

namespace LanglandsSpectral.TorsorMapAlong

open CartesianMonoidalCategory SchemeTorsor

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'} {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}

/-- **The inverse image of an induced torsor** is induced from the inverse image. -/
def ofMapOver (w : TorsorMapAlong π P' P) (m : MapOver f Q P) :
    TorsorMapAlong π (P'.pullback f) Q where
  hom := m.isPullback.lift (P'.pullbackFst f ≫ w.hom) (P'.pullback f).proj
    (by rw [Category.assoc, w.hom_proj, P'.pullbackFst_proj])
  hom_proj := IsPullback.lift_snd _ _ _ _
  act_hom := by
    apply m.isPullback.hom_ext
    · simp only [Category.assoc, IsPullback.lift_fst, m.act_hom, comp_lift_assoc,
        lift_fst_assoc, lift_snd, P'.act_pullbackFst_assoc, w.act_hom]
      simp
    · simp only [Category.assoc, IsPullback.lift_snd, Q.act_proj, (P'.pullback f).act_proj,
        lift_fst_assoc]

end LanglandsSpectral.TorsorMapAlong

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence (IsIsogeny exists_smooth_chart toBunImage bunMapAlong)
open SatakeTheory.Tori (bunHopfMap)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}

/-- **Near a bundle that is not induced along an isogeny** there are no induced bundles. -/
theorem exists_chart_of_forall_isEmpty (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f)
    {T : SchemeTorsor (hopfGroup k H₂) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (hT : ∀ T₁ : SchemeTorsor (hopfGroup k H₁) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
      IsEmpty (TorsorMapAlong φ T₁ T)) :
    ∃ (c : BunPoint X (hopfGroup k H₂)) (_ : Algebra.Smooth k c.algebra),
      (bunStack X (hopfGroup k H₂)).HasInfinitesimalLifting c ∧ Nonempty (c ⟶ ⟨.of k k, T⟩) ∧
      ∀ T' : SchemeTorsor (hopfGroup k H₂) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
        (c ⟶ ⟨.of k k, T'⟩) →
        ∀ T₁ : SchemeTorsor (hopfGroup k H₁) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
          IsEmpty (TorsorMapAlong φ T₁ T') := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H₁›
  obtain ⟨J, _, D, b, hD⟩ := exists_isCellDatumOf h₂ P₂.toBorelTorus
  have := hD.isReduced
  obtain ⟨κ, -, hκ, hκ'⟩ := exists_loopDegree X hD
  obtain ⟨d, hd⟩ := exists_isDegree T b h₂
  have : Infinite (Place k (FunctionField X)) := CurveField.infinite_place
  obtain ⟨x, t, -, ht⟩ := exists_place_eq_isUniformizerAt
    (Classical.arbitrary (Place k (FunctionField X)))
  obtain ⟨r⟩ := nonempty_discFrame (T := T) ht
  let g := D.tpow (ofAdd d)
  obtain ⟨F⟩ := Glueing.nonempty ((OffPoint.ofFrame (C := pointCover ht) ⟨.of k k, T⟩ r.hom
    r.hom_proj).move (loopSection k H₂ (.of k k) g))
  obtain ⟨d', hd'⟩ := exists_isDegree F.torsor b h₂
  have hN {e : Λ₂ →+ ℤ} (he : κ g = ofAdd ↑e) :
      d - e ∈ AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom) := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
    exact ofAdd.injective ((hκ d).symm.trans he)
  obtain ⟨T₀, ⟨w⟩⟩ := (hd'.exists_torsorMapAlong_iff h₁ h₂ h hD).2
    (exists_comp_eq_of_mem_closure h₁ h₂ h hD (sub_sub_cancel d d' ▸ hN (hκ' F hd hd')))
  obtain ⟨a, _, ha, ⟨m⟩⟩ := exists_smooth_chart h₁ ⟨.of k k, T₀⟩ Function.bijective_id
  let a' : BunPoint X (hopfGroup k H₂) := (bunHopfMap X φ).obj a
  have : Algebra.Smooth k a'.algebra := ‹Algebra.Smooth k a.algebra›
  obtain ⟨c, hc, hc', hcT, hcF⟩ := exists_chart_of_loop r g F (a := a')
    (hasInfinitesimalLifting_isogeny h₁ h₂ h ha) (bunMapAlong (toBunImage φ a) w m)
  refine ⟨c, hc, hc', hcT, fun T' q T₁ ↦ ⟨fun w₁ ↦ ?_⟩⟩
  obtain ⟨r', F', ⟨n⟩⟩ := hcF T' q
  obtain ⟨e, he⟩ := exists_isDegree T' b h₂
  obtain ⟨e', he'⟩ := exists_isDegree F'.torsor b h₂
  obtain ⟨l, rfl⟩ := (he.exists_torsorMapAlong_iff h₁ h₂ h hD).1 ⟨T₁, ⟨w₁⟩⟩
  obtain ⟨l', rfl⟩ := (he'.exists_torsorMapAlong_iff h₁ h₂ h hD).1
    ⟨_, ⟨(toBunImage φ a).ofMapOver n.torsor⟩⟩
  obtain ⟨l₀, hl₀⟩ := exists_comp_eq_of_mem_closure h₁ h₂ h hD (hN (hκ' F' he he'))
  obtain ⟨T₂, ⟨w₂⟩⟩ := (hd.exists_torsorMapAlong_iff h₁ h₂ h hD).2
    ⟨l₀ + (l - l'), by rw [AddMonoidHom.add_comp, AddMonoidHom.sub_comp, hl₀, sub_add_cancel]⟩
  exact (hT T₂).false w₂

end SatakeTheory.MainEquivalence

end
