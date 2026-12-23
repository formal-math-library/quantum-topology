import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Connected.ClassConnection
import Canon.Lemmas.MainEquivalence.CurveClasses.EqualDegrees
import Canon.Lemmas.MainEquivalence.CurveClasses.InducedDegrees
import Canon.Lemmas.MainEquivalence.Groups.DerivedLevi
import Canon.Lemmas.MainEquivalence.Groups.SemisimpleCoroots
import Canon.Lemmas.MainEquivalence.Isogeny.InducedClasses
import Canon.Lemmas.MainEquivalence.Separated.ProperAttractor
import Canon.Lemmas.SatakeTheory.Parabolic.IsParabolic
import Canon.MainEquivalence.CurveGenus
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Reducible local systems in a class

Let a degree of a bundle on a curve of positive genus come from a maximal Levi subgroup of a
semisimple group. Then the derived group of the Levi subgroup has a local system of this degree, and
the induced local system is reducible and lies in the class of the bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_not_isIrreducible`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra Opposite
open LanglandsSpectral LanglandsStatement PositiveGradedBialgebra SatakeTheory.Parabolic
open AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A bundle whose degree comes from a maximal Levi subgroup has a reducible local system in its
class. -/
theorem exists_not_isIrreducible [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hX : 1 ≤ curveGenus X) (hH : IsReductive k H) {P : Pinning k H Λ} {ι : Type u} [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} (hD : D.torus = P.torus)
    (hb : P.HasBasedRootDatum D.P b) (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {d c : Λ →+ ℤ} (hd : IsDegree b T d)
    {α : Λ} (hα : α ∈ P.simpleRoots) (hc : P.IsCoroot α c) {n z : ℤ} (hn : n ≠ 0)
    (hz : n • (d - z • c) ∈
      AddSubgroup.closure {c | ∃ β ∈ P.simpleRoots, β ≠ α ∧ P.IsCoroot β c}) :
    ∃ B : LocalSystemPoint X (hopfGroup k H),
      Function.Bijective (algebraMap k B.toBunPoint.algebra) ∧ ¬ B.IsIrreducible ∧
        BunPoint.SameClass (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H)) B.toBunPoint := by
  obtain ⟨l, hl⟩ := exists_face b {i | D.P.root i ≠ α}
  have hroot {β : Λ} (hβ : β ∈ P.simpleRoots) : l β = 0 ↔ β ≠ α := by
    obtain ⟨i, hi, rfl⟩ := hb.image_support.ge hβ
    exact (hl i hi).2
  have hl' : P.IsDominant l := by
    intro β hβ
    obtain ⟨i, hi, rfl⟩ := hpos.le hβ
    rw [← hev]
    exact RootPairing.Base.root'_nonneg_of_isPos b
      (fun j hj => (hev _ _).ge.trans' (hl j hj).1) hi
  obtain ⟨H', _, _, Λ', _, _, _, P', φ, f, hH', _, _, hφ, he⟩ := exists_derived_levi hH P hl'
  have : Algebra.Smooth k H' := hH'.1
  obtain ⟨e, he⟩ := he (d - z • c) n hn <| by
    refine AddSubgroup.closure_mono ?_ hz
    rintro c ⟨β, hβ, hβα, hc⟩
    exact ⟨β, hβ, (hroot hβ).2 hβα, hc⟩
  let π : H →ₐc[k] H' :=
    φ.comp (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l))
  obtain ⟨T', T₁, ⟨w⟩, hd'⟩ := exists_torsorMapAlong_isDegree X b π P'.torus (f := f)
    (fun a => hD ▸ hφ a) e
  obtain ⟨B', hB', h'⟩ := exists_localSystem_sameClass hH' hX T'
  have : Algebra.FiniteType k (H ⧸ attractorIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨Q, c₁, w₁, -⟩ := exists_inducedBundle
    (φ.comp (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction P.torus) l)))
    B'.toBunPoint.torsor B'.connection
  obtain ⟨Q₂, c₂, w₂, hw₂⟩ := exists_inducedBundle
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction P.torus) l)) Q c₁
  let v : TorsorMapAlong π B'.toBunPoint.torsor Q₂ :=
    { hom := w₁.hom ≫ w₂.hom
      hom_proj := by rw [Category.assoc, w₂.hom_proj, w₁.hom_proj]
      act_hom := by
        rw [← Category.assoc, w₁.act_hom, Category.assoc, w₂.act_hom]
        simp only [CartesianMonoidalCategory.comp_lift_assoc,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
          Category.assoc, ← algHomEquivSpec_comp]
        rfl }
  let B : LocalSystemPoint X (hopfGroup k H) := ⟨⟨B'.toBunPoint.algebra, Q₂⟩, c₂⟩
  have hcor {β : Λ} {c : Λ →+ ℤ} (hβ : β ∈ P.simpleRoots) (hc : P.IsCoroot β c) :
      c ∈ Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom := by
    obtain ⟨i, hi, rfl⟩ := hb.image_support.ge hβ
    exact ⟨i, (hb.isCoroot i).unique P.toBorelTorus hc⟩
  have hQ : (AddSubgroup.closure
      (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)).FiniteIndex := by
    have := finiteIndex_closure_isCoroot hH P.toBorelTorus
    refine AddSubgroup.finiteIndex_of_le (H := AddSubgroup.closure
      {c | ∃ β ∈ P.simpleRoots, P.IsCoroot β c}) (AddSubgroup.closure_mono ?_)
    rintro c ⟨β, hβ, hc⟩
    exact hcor hβ hc
  refine ⟨B, hB', fun h => ?_, (hd.joined hd' hQ ?_).sameClass.trans
    (sameClass_of_torsorMapAlong ⟨RingHom.injective _, fun x => ⟨x, rfl⟩⟩ hB' w v h')⟩
  · have h₁ := h B (MulEquiv.isField (Field.toIsField k)
      (RingEquiv.ofBijective _ hB').symm.toMulEquiv) (𝟙 B) _ _ _ _
        (isParabolic_attractor hH P.toBorelTorus l) Q c₁ w₂ hw₂
    have h₂ : attractorIdeal (innerAction P.torus) l = ⊥ :=
      eq_bot_iff.2 fun a ha => h₁ ((Ideal.Quotient.eq_zero_iff_mem.2 ha).trans (map_zero _).symm)
    refine (hroot hα).1 ?_ rfl
    rw [_root_.MainEquivalence.eq_zero_of_attractorIdeal_eq_bot hH P.toBorelTorus h₂]
    rfl
  · rw [he, sub_sub_cancel]
    exact zsmul_mem (AddSubgroup.subset_closure (hcor hα hc)) z

end SatakeTheory.MainEquivalence

end
