import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Values
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreePairs
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.SmoothDescent.NerveModules
import Canon.MainEquivalence.AffineQuotient
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The classes of a representation at a trivial torsor

The resolved module of a representation `V` of any dimension at the trivial torsor over an algebra
`S` has homology in degree zero alone, and this is `S ⊗ V`.

## Main definition

* `MainEquivalence.comodulePair`: the resolved algebra and module.

## Main results

* `MainEquivalence.exists_comoduleClass`: its homology in degree zero.
* `MainEquivalence.homologyVanishes_comodulePair`: the other degrees.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.Prestack
open SatakeTheory (eq_zero_of_mem_zeroGrading)
open scoped TensorProduct

namespace MainEquivalence

section Extension

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {V : Comod.{u, u, u} k H}
  {S : CommAlgCat.{u} k}

theorem mem_deg_extension_iff {n : ℤ} {x : (Σ n, (inDegreeZero V).IndexIn n) →₀ S} :
    x ∈ ((inDegreeZero V).extension S).deg n ↔ ∀ i, x i ∈ CommDGAlgCat.degreeZeroDeg k S n := by
  refine forall_congr' fun i => ?_
  have hi : i.1 = 0 := by
    by_contra h
    exact (inDegreeZero V).adaptedBasis.ne_zero i
      (eq_zero_of_mem_zeroGrading h ((inDegreeZero V).adaptedBasis_mem i))
  have h : n - ((inDegreeZero V).model.baseChange (ComoduleComplex.unitMap S)).degree i = n :=
    (congrArg (n - ·) hi).trans (sub_zero n)
  rw [h]
  exact Iff.rfl

/-- The extension of scalars has degree zero. -/
theorem mem_deg_extension_zero (x : (Σ n, (inDegreeZero V).IndexIn n) →₀ S) :
    x ∈ ((inDegreeZero V).extension S).deg 0 :=
  mem_deg_extension_iff.2 fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _

/-- Its other degrees vanish. -/
theorem eq_zero_of_mem_deg_extension {n : ℤ} (hn : n ≠ 0)
    {x : (Σ n, (inDegreeZero V).IndexIn n) →₀ S} (hx : x ∈ ((inDegreeZero V).extension S).deg n) :
    x = 0 :=
  Finsupp.ext fun i =>
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn (mem_deg_extension_iff.1 hx i)

/-- Its differential vanishes. -/
theorem extensionD_eq_zero (x : (Σ n, (inDegreeZero V).IndexIn n) →₀ S) :
    (inDegreeZero V).extensionD S x = 0 :=
  eq_zero_of_mem_deg_extension (by decide)
    (((inDegreeZero V).extension S).d_mem (mem_deg_extension_zero x))

/-- Its boundaries vanish. -/
theorem eq_zero_of_mem_boundaries_extension {n : ℤ} {x : (Σ n, (inDegreeZero V).IndexIn n) →₀ S}
    (hx : x ∈ ((inDegreeZero V).extension S).boundaries n) : x = 0 := by
  obtain ⟨y, -, rfl⟩ := AddSubgroup.mem_map.1 hx
  exact extensionD_eq_zero y

variable (V S) in
/-- The extension of scalars is the tensor product. -/
def extensionEquiv : S ⊗[k] V.carrier ≃ₗ[S] ((Σ n, (inDegreeZero V).IndexIn n) →₀ S) :=
  (Algebra.TensorProduct.basis S (inDegreeZero V).adaptedBasis).repr

theorem extensionEquiv_tmul (r : S) (x : V.carrier) :
    extensionEquiv V S (r ⊗ₜ x) = r • (inDegreeZero V).toExtension S x :=
  Algebra.TensorProduct.basis_repr_tmul _ r x

end Extension

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (V : Comod.{u, u, u} k H) (a : TrivialTorsors k H)

/-- The resolved algebra and module of a representation at a trivial torsor. -/
abbrev comodulePair : SemifreePair k :=
  ⟨valueAlgebra a, valueModule a (inDegreeZero V)⟩

/-- **The classes of a representation at a trivial torsor** are its extension of scalars. -/
theorem exists_comoduleClass :
    ∃ v : (a.base ⊗[k] V.carrier) ≃+ (comodulePair V a).module.toDGModule.homology 0,
      (∀ (r : a.base) t, v (r • t) =
        (show (comodulePair V a).alg.1.zeroHomology from (resolvedRing k a.base).hom.hom r) • v t) ∧
      ∀ (w : (comodulePair V a).module.toDGModule.cycles 0) t,
        v t = QuotientAddGroup.mk w ↔
          (valueProj a (inDegreeZero V)).toLinearMap w.1 = extensionEquiv V a.base t := by
  let F : (comodulePair V a).module.toDGModule.homology 0 →+
      ((Σ n, (inDegreeZero V).IndexIn n) →₀ a.base) :=
    QuotientAddGroup.lift _ ((valueProj a (inDegreeZero V)).toLinearMap.toAddMonoidHom.comp
      ((valueModule a (inDegreeZero V)).toDGModule.cycles 0).subtype) fun x hx => by
        obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
        have h := (valueProj a (inDegreeZero V)).map_d y
        rw [e] at h
        exact h.trans (extensionD_eq_zero _)
  have hF : Function.Bijective F := by
    have h := quasiIsomorphisms_valueProj a (inDegreeZero V) 0
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun x => ?_⟩
    · obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective c
      refine (QuotientAddGroup.eq_zero_iff _).2 (h.2 w.1 w.2 ?_)
      exact (congrArg (· ∈ ((inDegreeZero V).extension a.base).boundaries 0) hc).mpr (zero_mem _)
    · obtain ⟨w, hw, hwx⟩ := h.1 x ⟨mem_deg_extension_zero x, extensionD_eq_zero x⟩
      exact ⟨QuotientAddGroup.mk ⟨w, hw⟩, sub_eq_zero.1 (eq_zero_of_mem_boundaries_extension hwx)⟩
  let v : (a.base ⊗[k] V.carrier) ≃+ (comodulePair V a).module.toDGModule.homology 0 :=
    (extensionEquiv V a.base).toAddEquiv.trans (AddEquiv.ofBijective F hF).symm
  have hv : ∀ t, F (v t) = extensionEquiv V a.base t := fun t =>
    (AddEquiv.ofBijective F hF).apply_symm_apply _
  refine ⟨v, fun r t => hF.1 ((hv _).trans ?_), fun w t => ⟨fun h => ?_, fun h => hF.1 ?_⟩⟩
  · have hs : ∀ (s : (comodulePair V a).alg.1.zeroHomology) c,
        F (s • c) = (resolvedRing k a.base).inv.hom s • F c := fun s c => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact (valueProj a (inDegreeZero V)).toLinearMap.map_smul s.1 w.1
    rw [hs, hv, map_smul]
    exact congrArg (· • extensionEquiv V a.base t)
      (ConcreteCategory.congr_hom (resolvedRing k a.base).hom_inv_id r).symm
  · exact (congrArg F h).symm.trans (hv t)
  · exact (hv t).trans h.symm

/-- **The other homology of a representation at a trivial torsor vanishes.** -/
theorem homologyVanishes_comodulePair {q : ℤ} (hq : q ≠ 0) :
    (comodulePair V a).module.toDGModule.HomologyVanishes q := by
  refine fun w hw => (quasiIsomorphisms_valueProj a (inDegreeZero V) q).2 w hw ?_
  have h₀ : (valueProj a (inDegreeZero V)).toLinearMap w = 0 :=
    eq_zero_of_mem_deg_extension hq ((valueProj a (inDegreeZero V)).map_mem hw.1)
  exact (congrArg (· ∈ ((inDegreeZero V).extension a.base).boundaries q) h₀).mpr (zero_mem _)

end MainEquivalence

end
