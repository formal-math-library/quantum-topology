import Canon.Lemmas.MainEquivalence.CurveClasses.DegreeClasses
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreesAlong
import Canon.Lemmas.MainEquivalence.Groups.Adjoint
import Canon.Lemmas.MainEquivalence.Groups.RootIndex
import Canon.Lemmas.MainEquivalence.TypeA.FaithfulClasses
import Canon.Lemmas.MainEquivalence.TypeA.IrreducibleClasses
import Canon.MainEquivalence.LocalSystemType

/-!
# Types and classes of local systems

Let a group be simply connected. A local system for the dual group has a type, a character of the
torus of the group. Modulo roots it determines the class of the bundle. If all local systems of the
class are irreducible and the group is of type `A`, then the type is faithful on the centre.

## Main results

* `SatakeTheory.MainEquivalence.exists_hasType`: each local system has a type.
* `SatakeTheory.MainEquivalence.HasType.mk_eq`: it is unique modulo roots.
* `SatakeTheory.MainEquivalence.HasType.sameClass`: the type determines the class.
* `SatakeTheory.MainEquivalence.HasType.injective`: types of classes without reducible members.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra Opposite
open LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {J : Type u} {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base}
  (hC : IsCellDatumOf Pd.toBorelTorus C b)

include hC

/-- The coroots of the dual group are the roots of the group. -/
theorem IsCellDatumOf.eval_mem_closure_iff (hGd : IsReductive k Hd) (hdual : P.IsDual Pd) {x : Λ} :
    (Module.Dual.eval ℤ Λ x).toAddMonoidHom ∈
        AddSubgroup.closure (Set.range fun i ↦ (C.P.coroot' i).toAddMonoidHom) ↔
      x ∈ AddSubgroup.closure P.simpleRoots := by
  have := hGd.1
  obtain ⟨ι, _, R, b', hR, hb, hbd⟩ := hdual
  let e : Λ →+ Module.Dual ℤ Λ →+ ℤ :=
    AddMonoidHom.mk' (fun v ↦ (Module.Dual.eval ℤ Λ v).toAddMonoidHom) fun _ _ ↦ by ext; simp
  have he : Function.Injective e := fun v w h ↦
    (Module.bijective_dual_eval ℤ Λ).1 (LinearMap.ext fun l ↦ DFunLike.congr_fun h l)
  have h (i : ι) : Pd.IsCoroot (R.coroot i) (e (R.root i)) := by
    have h : (R.flip.toLinearMap.flip (R.flip.coroot i)).toAddMonoidHom = e (R.root i) :=
      AddMonoidHom.ext fun l ↦ hR _ l
    exact h ▸ hbd.isCoroot i
  have hset : (Set.range fun i ↦ (C.P.coroot' i).toAddMonoidHom) = e '' Set.range R.root := by
    ext c
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ : C.P.root j ∈ Set.range R.flip.root := by
        rw [hbd.range_root, ← hC.hasBasedRootDatum.range_root]
        exact ⟨j, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, (h i).unique Pd.toBorelTorus
        ((show R.coroot i = C.P.root j from hi) ▸ hC.hasBasedRootDatum.isCoroot j)⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, hj⟩ : R.flip.root i ∈ Set.range C.P.root := by
        rw [hC.hasBasedRootDatum.range_root, ← hbd.range_root]
        exact ⟨i, rfl⟩
      exact ⟨j, (hC.hasBasedRootDatum.isCoroot j).unique Pd.toBorelTorus
        ((show C.P.root j = R.coroot i from hj) ▸ h i)⟩
  have hspan : AddSubgroup.closure P.simpleRoots = AddSubgroup.closure (Set.range R.root) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, ← Submodule.span_int_eq_addSubgroupClosure,
      ← b'.span_int_root_support, hb.image_support]
  change e x ∈ _ ↔ _
  rw [hset, hspan, ← AddMonoidHom.map_closure, AddSubgroup.mem_map_iff_mem he]

variable [Algebra.FiniteType k H] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

/-- **Local systems of equal type** are of one class. -/
theorem HasType.sameClass (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra)) {x y : Λ} (hx : HasType b A x)
    (hy : HasType b B y) (h : (x : Λ ⧸ AddSubgroup.closure P.simpleRoots) = y) :
    A.toBunPoint.SameClass B.toBunPoint := by
  obtain ⟨T, m, hT⟩ := hx
  obtain ⟨T', m', hT'⟩ := hy
  have hk : Function.Bijective (algebraMap k (CommAlgCat.of k k)) :=
    ⟨RingHom.injective _, fun x ↦ ⟨x, rfl⟩⟩
  have hN : (AddSubgroup.closure
      (Set.range fun i ↦ (C.P.coroot' i).toAddMonoidHom)).FiniteIndex := by
    have := hGd.1
    have := _root_.MainEquivalence.isKilling_of_closure_positiveCoroots hGd hdual hP
    have := finiteIndex_closure_isCoroot hGd Pd.toBorelTorus
    refine AddSubgroup.finiteIndex_of_le (H := AddSubgroup.closure
      {c | ∃ β ∈ Pd.simpleRoots, Pd.IsCoroot β c}) (AddSubgroup.closure_mono ?_)
    rintro c ⟨β, hβ, hc⟩
    obtain ⟨i, -, rfl⟩ := hC.hasBasedRootDatum.image_support.ge hβ
    exact ⟨i, (hC.hasBasedRootDatum.isCoroot i).unique Pd.toBorelTorus hc⟩
  have hd := (hC.eval_mem_closure_iff hGd hdual).2 (QuotientAddGroup.eq_iff_sub_mem.1 h)
  rw [map_sub] at hd
  exact ((BunPoint.joined_of_hom hA hk m).sameClass.trans (hT.joined hT' hN hd).sameClass).trans
    (BunPoint.joined_of_hom hB hk m').sameClass.symm

variable [Finite J]

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum Hd)] in
/-- **The type of a local system is unique** modulo roots. -/
theorem HasType.mk_eq (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) {x y : Λ} (hx : HasType b A x)
    (hy : HasType b A y) : (x : Λ ⧸ AddSubgroup.closure P.simpleRoots) = y := by
  have := hC.isReduced
  obtain ⟨T, m, hT⟩ := hx
  obtain ⟨T', m', hT'⟩ := hy
  have hm : m.map = m'.map := CommAlgCat.hom_ext (AlgHom.ext fun a ↦ by
    obtain ⟨r, rfl⟩ := hA.2 a
    exact (m.map.hom.commutes r).trans (m'.map.hom.commutes r).symm)
  have hd := (hT'.of_mapOver (m.torsor.lift m'.torsor (𝟙 _) (by rw [hm, Category.id_comp]))).sub_mem
    (hC.torus_eq ▸ Pd.torus_surjective) hT
  refine (QuotientAddGroup.eq_iff_sub_mem.2 ((hC.eval_mem_closure_iff hGd hdual).1 ?_)).symm
  rw [map_sub]
  exact hd

omit [Algebra.FiniteType k H] in
/-- **Each local system has a type.** -/
theorem exists_hasType (hGd : IsReductive k Hd)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) : ∃ x, HasType b A x := by
  have := hC.isReduced
  let i : A.toBunPoint.algebra ⟶ .of k k :=
    CommAlgCat.ofHom (AlgEquiv.ofBijective (Algebra.ofId k A.toBunPoint.algebra) hA).symm.toAlgHom
  let T := A.toBunPoint.torsor.pullback (X ◁ (algSpec (.of k)).map i.op)
  obtain ⟨d, hd⟩ := exists_isDegree T b hGd
  obtain ⟨x, hx⟩ := (Module.bijective_dual_eval ℤ Λ).2 d.toIntLinearMap
  refine ⟨x, T, ⟨i, .ofPullback _ _⟩, ?_⟩
  rw [hx]
  exact hd

/-- **The type of a class without reducible local systems is faithful** on the centre of a simply
connected group of type `A`. -/
theorem HasType.injective [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    (hGd : IsReductive k Hd) (hdual : P.IsDual Pd) {m : ℕ} {ν : Fin (m + 1) → Λ}
    (hν : _root_.MainEquivalence.IsTypeA P ν) (hP : AddSubgroup.closure P.positiveCoroots = ⊤)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hA' : ∀ B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      Function.Bijective (algebraMap k B.toBunPoint.algebra) →
        A.toBunPoint.SameClass B.toBunPoint → B.IsIrreducible) {x : Λ} (hx : HasType b A x) :
    Function.Injective (pointCharacter (k := k) (x : Λ ⧸ AddSubgroup.closure P.simpleRoots)) := by
  have := hC.isReduced
  have := _root_.MainEquivalence.finite_quotient_simpleRoots hG P hP
  have := _root_.MainEquivalence.isKilling_of_closure_positiveCoroots hGd hdual hP
  obtain ⟨T, i, hT⟩ := hx
  refine (injective_pointCharacter_or_exists_simpleRoot hdual hν
    (n := Nat.card (Λ ⧸ AddSubgroup.closure P.simpleRoots))
    (Int.natCast_ne_zero.2 Nat.card_pos.ne') ?_).resolve_right ?_
  · rw [← QuotientAddGroup.eq_zero_iff, natCast_zsmul, QuotientAddGroup.mk_nsmul,
      card_nsmul_eq_zero']
  rintro ⟨α, hα, c, hc, z, hz⟩
  have hX : 1 ≤ curveGenus X := by
    by_contra hX
    have := subsingleton_pointDerivation_of_isIrreducible hGd (by omega) hA (hA' A hA (.refl _))
    exact (Pd.rootVector_ne_zero_iff α).2 hα (Subsingleton.elim _ _)
  obtain ⟨B, hB, hB', h⟩ := exists_not_isIrreducible hX hGd hC.torus_eq hC.hasBasedRootDatum
    hC.toLinearMap_apply hC.positiveRoots_eq hT hα hc (Int.natCast_ne_zero.2 Nat.card_pos.ne') hz
  exact hB' (hA' B hB ((BunPoint.joined_of_hom hA
    ⟨RingHom.injective _, fun x ↦ ⟨x, rfl⟩⟩ i).sameClass.trans h))

end SatakeTheory.MainEquivalence

end
