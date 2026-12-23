import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Values
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreePairs
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero

/-!
# The classes of a representation at a trivial torsor

The resolved module of a representation at a trivial torsor has homology in degree zero only, where
it is the extension of scalars of the representation.  Cycles with the classes of a basis freely
generate it.

## Main definitions and results

* `SatakeTheory.RepValue.valuePair`: the resolved algebra and module, with `valueScalars` and
  `valueClass` identifying their homology in degree zero.
* `SatakeTheory.RepValue.isFreelyGenerated_value`: free generators.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ComoduleTuple LanglandsStatement

namespace SatakeTheory.RepValue

section Extension

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  (V : FDComod.{u, u} k H) (R : CommAlgCat.{u} k)

/-- The basis of a representation has degree zero. -/
theorem fst_eq_zero (i : Σ n, (degreeZero V).IndexIn n) : i.1 = 0 := by
  by_contra h
  exact (degreeZero V).adaptedBasis.ne_zero i
    (eq_zero_of_mem_zeroGrading h ((degreeZero V).adaptedBasis_mem i))

/-- The extension of scalars of a representation. -/
abbrev repExtension : DGModule (CommDGAlgCat.ofAlgebra k R).obj :=
  (degreeZero V).extension R

variable {V R}

theorem mem_deg_repExtension_iff {n : ℤ} {x : (Σ n, (degreeZero V).IndexIn n) →₀ R} :
    x ∈ (repExtension V R).deg n ↔ ∀ i, x i ∈ CommDGAlgCat.degreeZeroDeg k R n := by
  refine forall_congr' fun i => ?_
  have h : n - ((degreeZero V).model.baseChange (ComoduleComplex.unitMap R)).degree i = n :=
    (congrArg (n - ·) (fst_eq_zero V i)).trans (sub_zero n)
  rw [h]
  exact Iff.rfl

/-- The extension of a representation has degree zero. -/
theorem mem_deg_repExtension_zero (x : (Σ n, (degreeZero V).IndexIn n) →₀ R) :
    x ∈ (repExtension V R).deg 0 :=
  mem_deg_repExtension_iff.2 fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _

/-- Its other degrees vanish. -/
theorem eq_zero_of_mem_deg_repExtension {n : ℤ} (hn : n ≠ 0)
    {x : (Σ n, (degreeZero V).IndexIn n) →₀ R} (hx : x ∈ (repExtension V R).deg n) : x = 0 :=
  Finsupp.ext fun i =>
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn (mem_deg_repExtension_iff.1 hx i)

/-- Its differential vanishes. -/
theorem extensionD_eq_zero (x : (Σ n, (degreeZero V).IndexIn n) →₀ R) :
    (degreeZero V).extensionD R x = 0 :=
  eq_zero_of_mem_deg_repExtension (by decide)
    ((repExtension V R).d_mem (mem_deg_repExtension_zero x))

/-- Its boundaries vanish. -/
theorem eq_zero_of_mem_boundaries_repExtension {n : ℤ}
    {x : (Σ n, (degreeZero V).IndexIn n) →₀ R} (hx : x ∈ (repExtension V R).boundaries n) :
    x = 0 := by
  obtain ⟨y, -, rfl⟩ := AddSubgroup.mem_map.1 hx
  exact extensionD_eq_zero y

variable (V R) in
/-- The basis of a representation, numbered. -/
theorem exists_basis_toExtension :
    ∃ (e : (Σ n, (degreeZero V).IndexIn n) ≃ Fin (Module.finrank k V.carrier))
      (b : Module.Basis (Fin (Module.finrank k V.carrier)) k V.carrier),
      ∀ i, (degreeZero V).toExtension R (b i) = Finsupp.single (e.symm i) (1 : R) := by
  let β : Module.Basis (Σ n, (degreeZero V).IndexIn n) k V.carrier := (degreeZero V).adaptedBasis
  have := FiniteDimensional.fintypeBasisIndex β
  let e : (Σ n, (degreeZero V).IndexIn n) ≃ Fin (Module.finrank k V.carrier) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis β).symm
  refine ⟨e, β.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact ComoduleComplex.toExtension_adaptedBasis (S := R) (e.symm i)

end Extension

section Value

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (V : FDComod.{u, u} k H) (a : TrivialTorsors k H)

/-- The resolved algebra and module of a representation at a trivial torsor. -/
abbrev valuePair : SemifreePair k :=
  ⟨valueAlgebra a, valueModule a (degreeZero V)⟩

/-- The scalars at a trivial torsor are its algebra. -/
def valueScalars : (valuePair V a).alg.1.zeroHomology ≃ₐ[k] a.base :=
  (AlgEquiv.ofBijective (CommDGAlgCat.zeroHomologyMap
    (resolutionProj (CommDGAlgCat.ofAlgebra k a.base)))
      (bijective_zeroHomologyMap_resolutionProj a.base)).trans
    (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k a.base)

/-- The classes at a trivial torsor are the extension of the representation. -/
def valueClass : (valuePair V a).module.toDGModule.homology 0 →+
    ((Σ n, (degreeZero V).IndexIn n) →₀ a.base) :=
  QuotientAddGroup.lift _ ((valueProj a (degreeZero V)).toLinearMap.toAddMonoidHom.comp
    ((valueModule a (degreeZero V)).toDGModule.cycles 0).subtype) fun x hx => by
      obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
      have h := (valueProj a (degreeZero V)).map_d y
      rw [e] at h
      exact h.trans (extensionD_eq_zero _)

theorem valueClass_mk (w : (valueModule a (degreeZero V)).toDGModule.cycles 0) :
    valueClass V a (QuotientAddGroup.mk w) = (valueProj a (degreeZero V)).toLinearMap w.1 :=
  rfl

theorem bijective_valueClass : Function.Bijective (valueClass V a) := by
  have h := quasiIsomorphisms_valueProj a (degreeZero V) 0
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine (QuotientAddGroup.eq_zero_iff _).2 (h.2 w.1 w.2 ?_)
    exact (congrArg (· ∈ (repExtension V a.base).boundaries 0) hc).mpr (zero_mem _)
  · obtain ⟨w, hw, hwx⟩ := h.1 x ⟨mem_deg_repExtension_zero x, extensionD_eq_zero x⟩
    exact ⟨QuotientAddGroup.mk ⟨w, hw⟩, sub_eq_zero.1 (eq_zero_of_mem_boundaries_repExtension hwx)⟩

theorem valueClass_smul (r : (valuePair V a).alg.1.zeroHomology)
    (c : (valuePair V a).module.toDGModule.homology 0) :
    valueClass V a (r • c) = valueScalars V a r • valueClass V a c := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact (valueProj a (degreeZero V)).toLinearMap.map_smul s.1 w.1

/-- Cycles with the values of a basis freely generate the module. -/
theorem isFreelyGenerated_value {m : ℕ} {e : (Σ n, (degreeZero V).IndexIn n) ≃ Fin m}
    {w : Fin m → (valuePair V a).module.toDGModule.cycles 0}
    (hw : ∀ i, valueClass V a (QuotientAddGroup.mk (w i)) = Finsupp.single (e.symm i) 1) :
    IsFreelyGenerated (R := (valuePair V a).alg.1) (valuePair V a).module.toDGModule w := by
  let p : (valuePair V a).alg.1.obj.carrier →ₐ[k] a.base :=
    (resolutionProj (CommDGAlgCat.ofAlgebra k a.base)).hom.toAlgHom
  let φ : (valueModule a (degreeZero V)).toDGModule.carrier →+
      ((Σ n, (degreeZero V).IndexIn n) →₀ a.base) :=
    (valueProj a (degreeZero V)).toLinearMap.toAddMonoidHom
  have hφ : ∀ (r : (valuePair V a).alg.1.obj.carrier) x, φ (r • x) = p r • φ x := fun r x =>
    (valueProj a (degreeZero V)).toLinearMap.map_smul r x
  have hsum : ∀ (r : Fin m → (valuePair V a).alg.1.obj.carrier) j,
      φ (∑ i, r i • (w i).1) j = p (r (e j)) := fun r j => by
    have h : ∀ i, φ (r i • (w i).1) = Finsupp.single (e.symm i) (p (r i)) := fun i =>
      (hφ _ _).trans ((congrArg (p (r i) • ·) (hw i)).trans
        ((Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one _))))
    rw [map_sum, Finset.sum_congr rfl fun i _ => h i, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (e j) (fun i _ hi => Finsupp.single_eq_of_ne fun h => hi ?_)
        fun h => absurd (Finset.mem_univ _) h, Equiv.symm_apply_apply, Finsupp.single_eq_same]
    exact (e.eq_symm_apply.1 h).symm
  have hneg : ∀ r ∈ (valuePair V a).alg.1.obj.deg 0, (valuePair V a).alg.1.obj.d r = 0 :=
    fun r hr => (Submodule.mem_bot k).1
      (IsSemifree.deg_eq_bot (valuePair V a).alg.2 (0 - 1) (by decide) ▸
        (valuePair V a).alg.1.obj.d_mem hr)
  intro n
  have hq := quasiIsomorphisms_valueProj a (degreeZero V) n
  refine ⟨fun z hz => ?_, fun r hr hb i => ?_⟩
  · have hr : ∀ i, ∃ r, (r ∈ (valuePair V a).alg.1.obj.deg n ∧ (valuePair V a).alg.1.obj.d r = 0) ∧
        p r = φ z (e.symm i) := fun i => by
      rcases eq_or_ne n 0 with rfl | hn
      · obtain ⟨r, hr, h⟩ := exists_resolutionProj_eq a.base 0 (φ z (e.symm i))
          (CommDGAlgCat.mem_degreeZeroDeg_zero _)
        exact ⟨r, ⟨hr, hneg r hr⟩, h⟩
      · refine ⟨0, ⟨zero_mem _, map_zero _⟩, (map_zero p).trans ?_⟩
        exact (DFunLike.congr_fun (eq_zero_of_mem_deg_repExtension hn
          ((valueProj a (degreeZero V)).map_mem hz.1)) _).symm
    choose r hr hrz using hr
    have hx : ∑ i, r i • (w i).1 - z ∈ (valueModule a (degreeZero V)).toDGModule.cycles n :=
      sub_mem (sum_mem fun i _ => (DGModule.cyclesMul (valueModule a (degreeZero V)).toDGModule
        (w i) (add_zero n) ⟨r i, hr i⟩).2) hz
    refine ⟨r, hr, hq.2 _ hx ?_⟩
    have h₀ : φ (∑ i, r i • (w i).1 - z) = 0 := (map_sub φ _ _).trans (sub_eq_zero.2
      (Finsupp.ext fun j => (hsum r j).trans ((hrz _).trans
        (congrArg (fun j => φ z j) (e.symm_apply_apply j)))))
    exact (congrArg (· ∈ (repExtension V a.base).boundaries n) h₀).mpr (zero_mem _)
  · have h₀ : φ (∑ i, r i • (w i).1) = 0 := by
      obtain ⟨y, -, hy⟩ := AddSubgroup.mem_map.1 hb
      exact (congrArg φ hy.symm).trans
        (((valueProj a (degreeZero V)).map_d y).trans (extensionD_eq_zero _))
    obtain ⟨b, hb, -, h⟩ := exists_resolutionProj_primitive a.base (n + 1) (r i)
      ((add_sub_cancel_right n 1).symm ▸ (hr i).1)
      ((congrArg (fun i => p (r i)) (e.apply_symm_apply i)).symm.trans
        ((hsum r (e.symm i)).symm.trans (DFunLike.congr_fun h₀ _))) (hr i).2
    exact ⟨b, hb, h⟩

end Value

end SatakeTheory.RepValue
