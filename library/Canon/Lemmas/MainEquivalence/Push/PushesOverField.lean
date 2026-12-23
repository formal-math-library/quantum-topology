import Canon.Lemmas.MainEquivalence.CasselmanShalika.UniversalPushes
import Canon.Lemmas.MainEquivalence.Hecke.FieldFrames
import Canon.Lemmas.MainEquivalence.Punctured.FreeVariables
import Canon.Lemmas.MainEquivalence.Push.NormalisedPoints
import Canon.Lemmas.MainEquivalence.Zeros.ZerosApart

/-!
# Bundles with a given push over the ground field

Over an algebraically closed field the zeros of a section of a line are points of the curve, and
bundles have frames on the discs at these points. So the bundles for the Borel subgroup with a given
push have a universal one, and it is an affine space. Its dimension is the number of the zeros times
the value of the cocharacter on the sum of the positive roots.

## Main results

* `SatakeTheory.MainEquivalence.hasOrder_of_surjective`: orders of sections.
* `MainEquivalence.exists_universal_push_of_surjective`: **the universal bundle and its dimension.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData (functionsFunctor testHom_id)
open BunUnipotent (IsFreeExtension)
open MainEquivalence SatakeTheory.MainEquivalence

namespace HopfAlgebra.CellDatum

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Type*} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  {b : D.P.Base} {P : BorelTorus k H Λ}

/-- The dimension of the orbit of `t ^ μ` under the arcs of the unipotent group. -/
theorem card_orbitIndex_root (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) :
    (Nat.card (D.OrbitIndex b (fun i => D.P.root' i μ) (0 : Λ →+ ℤ)) : ℤ) = μ P.twoRho := by
  classical
  have := Fintype.ofFinite ι
  have h (i : ι) : D.P.root' i μ = μ (D.P.root i) := hev _ _
  rw [BorelTorus.twoRho_eq hpos, μ.map_finsum_mem _ (Set.toFinite _), Nat.card_sigma, Nat.cast_sum,
    finsum_mem_eq_toFinset_sum, Finset.sum_subtype _ fun _ => Set.mem_toFinset]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.card_fin, map_zero, add_zero]
  exact (congrArg (fun n : ℤ => (n.toNat : ℤ)) (h i)).trans
    (Int.toNat_of_nonneg (hμ _ (hpos ▸ ⟨i, i.2, rfl⟩)))

end HopfAlgebra.CellDatum

namespace BunUnipotent

/-- Polynomial algebras in finitely many variables are free extensions. -/
theorem isFreeExtension_of_finite {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} {σ : Type u}
    [Finite σ] (e : CommAlgCat.of k (MvPolynomial σ A) ≅ B) :
    IsFreeExtension (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial σ A)) ≫ e.hom)
      fun i : Fin (Nat.card σ) => e.hom (MvPolynomial.X ((Finite.equivFin σ).symm i)) := by
  let f := CommAlgCat.isoMk
    ((MvPolynomial.renameEquiv A (Finite.equivFin σ).symm).restrictScalars k)
  have h := (isFreeExtension_mvPolynomial A (Nat.card σ)).of_iso (.refl _) (f ≪≫ e)
    (j' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial σ A)) ≫ e.hom) <| by
      rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ e.hom) (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))
      exact (MvPolynomial.rename_C _ a).symm
  refine funext (fun i => congrArg e.hom (MvPolynomial.rename_X _ _)) ▸ h

end BunUnipotent

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Over the ground field a section has the order of its zeros at framed points. -/
theorem hasOrder_of_surjective {P : BunPoint X (hopfGroup k H)} [Nontrivial P.algebra]
    (hP : Function.Surjective (algebraMap k P.algebra)) {I : Type u} [Fintype I]
    {F : I → FramedPoint P} (hF : AreApart fun i => (F i).point)
    {L : SchemeTorsor (lineUnits k) (X ⊗ testScheme P.algebra)} {s : SectionOfLine L} {n : I → ℕ}
    (h : s.HasZeros fun i : Σ i, Fin (n i) => (F i.1).point) (i : I) :
    (F i).HasOrder (AlgHom.id k P.algebra) s (n i) := by
  have hid (i : I) : movedPoint (F i).point (AlgHom.id k P.algebra) = (F i).point :=
    (congrArg (· ≫ (F i).point) (testHom_id _)).trans (Category.id_comp _)
  obtain ⟨l, hl⟩ := exists_frame_of_isAlgClosed (H := AddMonoidAlgebra k ℤ)
    (RingEquiv.ofBijective _ ⟨(algebraMap k P.algebra).injective, hP⟩).symm L
    (movedPoint (F i).point (AlgHom.id k P.algebra))
  refine hasOrder_of_hasZeros F hF (by simpa only [hid] using h) i
    (l := seriesOn (F i).isAffineOpen (F i).isCoordinate ((F i).isDiscIn (AlgHom.id k _)) ≫ l) ?_
  rw [Category.assoc, hl]

end SatakeTheory.MainEquivalence

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hρ : ∀ f, P.productHom (ρ f) = f ⊗ₜ[k] 1)
  {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
  (hc : c.IsCompatible c' (groupMap ρ)) {ν : Λ →+ ℤ} (hcν : c.cocharacter = groupMap
    ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
  (hν : ∀ α ∈ P.positiveRoots, 0 < ν α) {V V₀ : BunPoint X P.torusGroup} {t : TypePush c' V V₀}
  [IsIso t.base]

include hH hρ hc' hc hcν hν

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The universal push over the ground field** is an affine space. -/
theorem exists_universal_push_of_surjective {E : BundlesOfType X (groupMap ρ) V₀}
    [Nontrivial E.right.algebra] (hE : Function.Surjective (algebraMap k E.right.algebra)) {m : ℕ}
    {x : Fin m → (testScheme E.right.algebra ⟶ X)} (hx : (t.sec.pullback
      (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros x) :
    ∃ (z : (t.pushes c E).Elements) (N : ℕ) (v : Fin N → z.1.right.algebra),
      IsFreeExtension z.2.base v ∧ (N : ℤ) = m * ν P.twoRho ∧
        ∀ z' : (t.pushes c E).Elements, Algebra.FiniteType k z'.1.right.algebra →
          _root_.IsReduced z'.1.right.algebra → Nonempty (Unique (z ⟶ z')) := by
  classical
  have := hH.1
  obtain ⟨ι, _, D, b, R, htor, hroot, -, _, hev, hlpos, -, -, -, hpos⟩ := P.exists_cellDatum hH
  choose F hF using fun j : Set.range x => exists_framedPoint_of_isAlgClosed
    (RingEquiv.ofBijective _ ⟨(algebraMap k E.right.algebra).injective, hE⟩).symm j.1
  have hK : IsField E.right.algebra := (RingEquiv.ofBijective _
    ⟨(algebraMap k E.right.algebra).injective, hE⟩).symm.toMulEquiv.isField (Field.toIsField k)
  have hA : AreApart fun j => (F j).point := fun i j h =>
    SatakeTheory.liesOffGraphs_of_ne hK (by simpa only [hF] using Subtype.val_injective.ne h)
  let q (i : Fin m) : Set.range x := ⟨x i, i, rfl⟩
  have hz := hx.fibres (q := q) (y := fun j => (F j).point) fun i => (hF (q i)).symm
  have hs := hasOrder_of_surjective hE hA hz
  obtain ⟨z, e, a, he, hu, -⟩ := exists_universal_pushes hev htor hc' hc hcν F hA hz hs R hroot
    hlpos hpos hH hρ
    (fun j hj => (hν _ (hpos ▸ ⟨j, b.isPos_of_mem_support hj, rfl⟩)).trans_eq (hev _ _).symm)
    fun ⟨_, i, hi⟩ => Finite.card_pos_iff.2 ⟨i, Subtype.ext hi⟩
  have hm : ∑ j, Nat.card {i // q i = j} = m := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv q), Nat.card_fin]
  refine ⟨z, _, _, he ▸ BunUnipotent.isFreeExtension_of_finite e, ?_, hu⟩
  refine Eq.trans ?_ (congrArg (fun a : ℕ => (a : ℤ) * ν P.twoRho) hm)
  rw [Nat.card_sigma, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => (CellDatum.card_orbitIndex_root hev hpos fun α hα =>
    (nsmul_nonneg (hν α hα).le _ : 0 ≤ (_ • ν) α)).trans (nsmul_eq_mul _ _)

end MainEquivalence

end
