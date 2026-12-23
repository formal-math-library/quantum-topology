import Canon.Lemmas.MainEquivalence.DeepBundles.LeviTypeOpen
import Canon.Lemmas.MainEquivalence.Slice.LeviFamilies
import Canon.MainEquivalence.DegreeParts

/-!
# Bundles over the ground field and families of torsors over it

A point of the stack of bundles over an algebra that is the ground field has a member over the
ground field itself. Its degrees and its reductions are those of this member.

## Main definitions and results

* `LanglandsSpectral.FamilyAlong.toHom`: reductions along the identity are maps of families.
* `HopfAlgebra.CellDatum.HasDegreesLE.of_hom`: the degrees of a member.
* `MainEquivalence.nonempty_leviBundle_hom`: bundles that come from a Levi subgroup.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra
open ClassicalLanglands ClassicalLanglands.BunG LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open SatakeTheory.Parabolic

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : H →ₐc[k] H}
  (hρ : ∀ x, ρ x = x) {B : Type u} [CommRing B] [Algebra k B]

include hρ in
/-- Maps of torsors along the identity are equivariant. -/
theorem HomAlong.isEquivariant {T U : AffineTorsor k H B} (r : HomAlong ρ (AlgHom.id k B) T U) :
    T.coaction.IsEquivariant U.coaction r.toAlgHom.toLinearMap :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, r.coact_apply]
    induction T.coaction.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x h => simp [hρ]

/-- A reduction of families along the identity is a map of families. -/
def FamilyAlong.toHom {C : TwoChartCurve k} {T U : TwoChartTorsor H C B} (r : FamilyAlong ρ T U) :
    TwoChartTorsor.Hom (AlgHom.id k B) T U where
  map₀ := r.hom₀.toAlgHom
  map₁ := r.hom₁.toAlgHom
  map := r.hom.toAlgHom
  map_algebraMap₀ b := by simp [r.hom₀.map_algebraMap]
  map_algebraMap₁ b := by simp [r.hom₁.map_algebraMap]
  map_algebraMap b := by simp [r.hom.map_algebraMap]
  isEquivariant₀ := r.hom₀.isEquivariant hρ
  isEquivariant₁ := r.hom₁.isEquivariant hρ
  isEquivariant := r.hom.isEquivariant hρ
  comm₀ := r.comm₀
  comm₁ := r.comm₁

end LanglandsSpectral

/-- Members of a family of bundles have the degrees of the family. -/
theorem HopfAlgebra.CellDatum.HasDegreesLE.of_hom {k H Λ : Type u} {ι Y : Type*} [Field k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
    {b : D.P.Base} {n : b.support → ℕ} {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {r : ℕ}
    {κ : Fin r → H} (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a)) {δ g : ℕ}
    {θ : b.support → ℤ} {d : Fin r → ℤ} {C : TwoChartCurve k} {R R' : Type u} [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] {T : TwoChartTorsor H C R}
    (hT : D.HasDegreesLE V κ δ g θ d T) {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'}
    (h : TwoChartTorsor.Hom f T T') : D.HasDegreesLE V κ δ g θ d T' where
  weight_le i := (hT.weight_le i).of_hom (V i).isComatrix _ h
  character_le a := (hT.character_le a).of_hom (hκ a) _ h
  le_character a := (hT.le_character a).of_hom (hκ a).transpose_antipode _ h

namespace MainEquivalence

/-- An algebra that is the ground field has a map to it. -/
theorem exists_algHom_bijective {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (h : Function.Bijective (algebraMap k A)) : ∃ f : A →ₐ[k] k, Function.Bijective f :=
  ⟨(AlgEquiv.ofBijective (Algebra.ofId k A) h).symm, AlgEquiv.bijective _⟩

/-- Maps of bundles over isomorphisms of the algebras have inverses. -/
theorem nonempty_hom_of_bijective {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] {x y : BunPoint X G} (m : x ⟶ y) (hm : Function.Bijective m.map.hom) :
    Nonempty (y ⟶ x) := by
  have : IsIso ((BunPoint.toAlgebra X G).map m) :=
    (ConcreteCategory.isIso_iff_bijective m.map).2 hm
  have := BunPoint.isStronglyCocartesian m
  have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X G)
    ((BunPoint.toAlgebra X G).map m) m
  exact ⟨inv m⟩

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ]
  {t : PositiveGradedBialgebra.CharacterAction k H Λ} {l : Λ →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- A bundle with a reduction to the Levi subgroup is induced from it. -/
theorem nonempty_leviBundle_hom {x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (Z : Restriction C x) {b : BunPoint X (leviGroup t l)}
    (hb : Function.Bijective (algebraMap k b.algebra)) (A : Restriction C b)
    {f : x.algebra →ₐ[k] k} (hf : Function.Bijective f)
    {T : TwoChartTorsor H C.toTwoChartCurve k} (h : TwoChartTorsor.Hom f Z.family T)
    {g : b.algebra →ₐ[k] k} {W : TwoChartTorsor (H ⧸ fixedIdeal t l) C.toTwoChartCurve k}
    (h' : TwoChartTorsor.Hom g A.family W)
    (w : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal t l)) T W) :
    Nonempty (leviBundle b ⟶ x) := by
  obtain ⟨W', ⟨e⟩⟩ := exists_hom_leviBundle hb h' w
  obtain ⟨m, -⟩ := Z.exists_hom_eq W' (f := CommAlgCat.ofHom ((Algebra.ofId k _).comp f)) (e.comp h)
  exact nonempty_hom_of_bijective (⟨_, m⟩ : x ⟶ leviBundle b) (hb.comp hf)

end MainEquivalence

end
