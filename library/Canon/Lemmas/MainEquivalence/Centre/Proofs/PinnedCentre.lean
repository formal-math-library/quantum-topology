import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Centre.Proofs.FiniteCentre
import Canon.Lemmas.MainEquivalence.Groups.RootIndex
import Canon.MainEquivalence.PinnedCentre

/-!
# The centre of a pinned group is central

A point of the torus on which all roots are trivial commutes with the coordinates of the big cell,
so it is central. This covers the centre of a pinned group. The centre of a simply connected group
is finite, since its characters are the finite group of the weights modulo the roots.

## Main results

* `SatakeTheory.MainEquivalence.isCentralPoint_tor`: the points of the torus on which the roots are
  trivial.
* `SatakeTheory.MainEquivalence.isCentralPoint_centreHom`: the centre is central.
* `SatakeTheory.MainEquivalence.finite_centre`: the centre of a simply connected group is finite.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra WithConv Multiplicative
open scoped TensorProduct MonObj

namespace SatakeTheory.MainEquivalence

section Cell

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {J X : Type u} {Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The points of the torus on which all roots are trivial are central. -/
theorem isCentralPoint_tor (D : CellDatum k H J X Y) {s : Multiplicative X →* R}
    (hs : ∀ i, s (ofAdd (D.P.root i)) = 1) : IsCentralPoint (toConv (D.tor s).toAlgHom) := by
  refine (isCentralPoint_iff_map_comulSkew _).2 fun a => ?_
  obtain ⟨hm, -⟩ := D.cell
  set m := bigCellMap (D.torus : H →ₐ[k] AddMonoidAlgebra k X) D.root D.lneg D.lpos
  let C := MvPolynomial J (AddMonoidAlgebra k X)
  let l : R →ₐ[k] R ⊗[k] C := Algebra.TensorProduct.includeLeft
  let r : C →ₐ[k] R ⊗[k] C := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k R) m) :=
    Module.Flat.lTensor_preserves_injective_linearMap m.toLinearMap hm
  refine hinj ?_
  have h := convMul_includeRight_apply l (toConv (D.tor s).toAlgHom) (toConv (r.comp m)) a
  let t : Multiplicative X →* C := (MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp
      (AddMonoidAlgebra.of k X)
  have hc : Points.ofAlgHom k H m = D.cellPt t MvPolynomial.X := by
    refine Points.toAlgHom_injective ?_
    rw [Points.toAlgHom_ofAlgHom]
    rfl
  have e : pointsMap k H l (D.tor s) * pointsMap k H r (Points.ofAlgHom k H m) =
      pointsMap k H r (Points.ofAlgHom k H m) * pointsMap k H l (D.tor s) := by
    rw [hc, D.map_cellPt, D.map_tor]
    refine mul_inv_eq_iff_eq_mul.1 ((D.tor_cellPt _ _ _).trans ?_)
    congr 1
    funext i
    have : ((l : R →* R ⊗[k] C).comp s) (ofAdd (D.P.root i)) = 1 :=
      (congrArg l (hs i)).trans (map_one l)
    rw [this, one_mul]
  have e' := congrArg (fun g : Points k H (R ⊗[k] C) => g.toAlgHom a) e
  have hl : Algebra.TensorProduct.lift l (r.comp m) (fun _ _ => .all ..) =
      Algebra.TensorProduct.map (AlgHom.id k R) m := by
    ext <;> simp [l, r]
  rw [map_zero, ← hl]
  exact h.symm.trans (sub_eq_zero.2 e')

end Cell

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The centre of a pinned group is central.** -/
theorem isCentralPoint_centreHom (hG : HopfAlgebra.IsReductive k H) (P : Pinning k H Λ) :
    SchemeTorsor.IsCentralPoint (G := hopfGroup k H)
      (S := hopfGroup k (AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots)))
      (algHomEquivSpec (P.centreHom : H →ₐ[k] _)) := by
  refine isCentralPoint_algHomEquivSpec ?_
  obtain ⟨J, _, D, b, F, hD, -, -, -, -, -, -, -, hb, hpos⟩ := P.toBorelTorus.exists_cellDatum hG
  let s : Multiplicative Λ →* AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots) :=
    (AddMonoidAlgebra.of k _).comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' _))
  have hs (i) : s (ofAdd (D.P.root i)) = 1 := by
    have h : D.P.root i ∈ Submodule.span ℤ (D.P.root '' b.support) :=
      b.span_int_root_support.ge (Submodule.subset_span ⟨i, rfl⟩)
    rw [hb.image_support, ← Submodule.mem_toAddSubgroup,
      Submodule.span_int_eq_addSubgroupClosure] at h
    exact (congrArg (fun q => AddMonoidAlgebra.of k _ (ofAdd q))
      ((QuotientAddGroup.eq_zero_iff (D.P.root i)).2 h)).trans (map_one _)
  have hl : (AddMonoidAlgebra.mapDomainBialgHom k
      (QuotientAddGroup.mk' (AddSubgroup.closure P.simpleRoots)) : _ →ₐ[k] _) =
      AddMonoidAlgebra.lift k _ Λ s := by
    ext x
    simp [s]
  have e : (P.centreHom : H →ₐ[k] _) = (D.tor s).toAlgHom := by
    rw [CellDatum.tor, torusPoint, Points.toAlgHom_ofAlgHom, hD, ← hl]
    rfl
  exact e ▸ isCentralPoint_tor D hs

/-- **The centre of a simply connected group is finite.** -/
theorem finite_centre (hG : HopfAlgebra.IsReductive k H) {P : Pinning k H Λ}
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) :
    Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      hopfGroup k (AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots))) := by
  have := MainEquivalence.finite_quotient_simpleRoots hG P hP
  obtain ⟨s, hs⟩ := exists_comp_toUnit k
  refine .of_injective (fun z => (algHomEquivSpec (T := k)).symm (toUnit _ ≫ z)) fun z z' h => ?_
  exact (hs z).symm.trans ((s ≫= algHomEquivSpec.symm.injective h).trans (hs z'))

end SatakeTheory.MainEquivalence
