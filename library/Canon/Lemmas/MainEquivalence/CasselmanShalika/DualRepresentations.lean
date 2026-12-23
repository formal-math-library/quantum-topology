import Canon.Lemmas.Comodule.Covectors
import Canon.Lemmas.LanglandsStatement.Satake.LongestArc
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightObjects
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightTensor

/-!
# Highest weights of dual representations

The weights of a dual representation are the negatives of the weights, and the weights of a
representation of a reductive group are stable under simple reflections. So the highest weight of
the dual of an irreducible representation is minus the highest weight up to the Weyl group.

## Main results

* `FDComod.weightSpace_neg_ne_bot`: weights of duals.
* `HopfAlgebra.Pinning.weightSpace_reflection_ne_bot`: reflections of weights.
* `HopfAlgebra.Pinning.IsDual.weightSpace_ne_bot_iff`: the Weyl group acts on the weights of
  representations of the dual group.
* `HopfAlgebra.Pinning.IsDual.exists_loopPoint_neg_eq`: the highest weights of dual irreducible
  representations of the dual group.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory RootPairing Set AlgebraicGeometry

namespace FDComod

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {X : Type u}
  [AddCommGroup X] (φ : A →ₐc[k] AddMonoidAlgebra k X)

/-- The weights of a dual are the negatives of weights. -/
theorem weightSpace_neg_ne_bot {V V' : FDComod.{u, u} k A} [ExactPairing V V'] {χ : X}
    (h : weightSpace φ V χ ≠ ⊥) : weightSpace φ V' (-χ) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨y, hy⟩ : ∃ y, evalForm V V' y v ≠ 0 := by
    by_contra! h0
    exact hv0 ((isPerfPair_evalForm V V').bijective_right.1
      ((LinearMap.ext h0).trans (map_zero _).symm))
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight φ V' y
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply] at hy
  obtain ⟨ψ, hψ, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have h1 := SatakeCategory.map_mem_weightSpace φ (ε_ V V')
    (SatakeCategory.tmul_mem_weightSpace φ (hf ψ) hv)
  have h2 : ψ + χ = 0 := by
    by_contra hne
    exact h0 (Submodule.disjoint_def.1 ((iSupIndep_weightSpace φ
      (unitObj k A)).pairwiseDisjoint hne) _ h1 (SatakeCategory.mem_weightSpace_unitObj_zero φ _))
  rw [← eq_neg_of_add_eq_zero_left h2]
  exact (Submodule.ne_bot_iff _).2 ⟨f ψ, hf ψ, Finsupp.mem_support_iff.1 hψ⟩

end FDComod

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [CommRing A]
  [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] {Y : Type u} [AddCommGroup Y]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] {Z : Type u} [AddCommGroup Z] {ι : Type v}

/-- **The weights of a representation** are stable under simple reflections. -/
theorem Pinning.weightSpace_reflection_ne_bot {P : Pinning k A Y} (hA : IsReductive k A)
    {R : RootDatum ι Y Z} {b : R.Base} (hR : P.HasBasedRootDatum R b) {V : FDComod.{u, u} k A}
    {χ : Y} (h : FDComod.weightSpace P.torus V χ ≠ ⊥) {i : ι} (hi : i ∈ b.support) :
    FDComod.weightSpace P.torus V (R.reflection i χ) ≠ ⊥ := by
  have := hA.1
  have : Algebra.FiniteType k A := inferInstance
  obtain ⟨-, ι₀, _, R₀, _, ⟨F⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hA hR
  have := Fintype.ofFinite ι₀
  obtain ⟨b₀, T, hb₀, -, hT⟩ := F.exists_triangularFrame_borelLie
  obtain ⟨j, hj, hroot⟩ : R.root i ∈ R₀.root '' b₀.support := by
    rw [hb₀.image_support, ← hR.image_support]
    exact mem_image_of_mem _ hi
  have hco := DFunLike.congr_fun ((hR.isCoroot i).unique _ (hroot ▸ hb₀.isCoroot j)) χ
  have key := (T.weightRep V).wt_reflection_ne_bot ⟨j, hj⟩
    ((T.weightRep V).exists_e_pow_eq_zero ⟨j, hj⟩)
    ((T.weightRep V).opposite.exists_e_pow_eq_zero ⟨j, hj⟩) h
  have e : R.reflection i χ = R₀.reflection j χ := by
    rw [reflection_apply, reflection_apply, hroot]
    exact congrArg (fun n : ℤ => χ - n • R.root i) hco
  rw [e]
  exact key

section Dual

variable {H X : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X} {Pd : Pinning k A (Module.Dual ℤ X)}
  (hH : IsReductive k H)

section RootDatum

variable {R : RootDatum ι X (X →+ ℤ)} {b : R.Base} (hev : ∀ x l, R.toLinearMap x l = l x)
  (hR : P.HasBasedRootDatum R b)

include hH hev hR

/-- Root data with evaluation pairings have the same coroots. -/
theorem Pinning.toAddMonoidHom_coroot_eq {ι' : Type*} {R' : RootDatum ι' X (Module.Dual ℤ X)}
    {b' : R'.Base} (hev' : ∀ x l, R'.toLinearMap x l = l x) (hR' : P.HasBasedRootDatum R' b')
    {r : ι'} {i : ι} (h : R'.root r = R.root i) :
    (R'.coroot r).toAddMonoidHom = R.coroot i := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  ext x
  exact (hev' x _).symm.trans ((DFunLike.congr_fun ((hR'.isCoroot r).unique _
    (h ▸ hR.isCoroot i)) x).trans (hev x _))

variable (hd : P.IsDual Pd) (hA : IsReductive k A)

include hd hA

/-- **The weights of a representation of the dual group** are stable under the Weyl group. -/
theorem Pinning.IsDual.weightSpace_ne_bot_iff {f : (X →+ ℤ) ≃ₗ[ℤ] (X →+ ℤ)}
    (hf : f ∈ b.coweightWeyl) {V : FDComod.{u, u} k A} (l : X →+ ℤ) :
    FDComod.weightSpace Pd.torus V (f l).toIntLinearMap ≠ ⊥ ↔
      FDComod.weightSpace Pd.torus V l.toIntLinearMap ≠ ⊥ := by
  obtain ⟨ι', _, R', b', hev', hR', hRd⟩ := hd
  induction hf using Subgroup.closure_induction generalizing l with
  | mem f hf =>
    obtain ⟨i, hi, rfl⟩ := hf
    have h (l : X →+ ℤ) (hl : FDComod.weightSpace Pd.torus V l.toIntLinearMap ≠ ⊥) :
        FDComod.weightSpace Pd.torus V (R.coreflection i l).toIntLinearMap ≠ ⊥ := by
      obtain ⟨r, hr, h⟩ := (hR'.image_support.trans hR.image_support.symm).ge
        (mem_image_of_mem _ hi)
      have := Pd.weightSpace_reflection_ne_bot hA hRd hl (i := r) hr
      have e : (R.coreflection i l).toIntLinearMap = R'.flip.reflection r l.toIntLinearMap := by
        ext x
        have e₁ : R.root' i l = l (R'.root r) := (hev _ l).trans (congrArg l h.symm)
        have e₂ : R'.flip.coroot' r l.toIntLinearMap = l (R'.root r) := hev' _ l.toIntLinearMap
        rw [coreflection_apply, reflection_apply, e₁, e₂,
          ← toAddMonoidHom_coroot_eq hH hev hR hev' hR' h]
        rfl
      rwa [e]
    refine ⟨fun hl => ?_, h l⟩
    have := h _ hl
    rwa [R.coreflection_same] at this
  | one => exact Iff.rfl
  | mul f g _ _ hf hg => exact (hf _).trans (hg l)
  | inv f _ hf => rw [← hf, show f (f⁻¹ l) = l from f.apply_symm_apply l]

/-- The weights of an irreducible representation of the dual group lie below the highest one. -/
theorem Pinning.IsDual.sub_mem_corootCone {V : FDComod.{u, u} k A} [Simple V]
    {l m : Module.Dual ℤ X} (hl : Pd.IsHighestWeight V l)
    (hm : FDComod.weightSpace Pd.torus V m ≠ ⊥) :
    l.toAddMonoidHom - m.toAddMonoidHom ∈ b.corootCone := by
  have := hA.1
  have : Algebra.FiniteType k A := inferInstance
  obtain ⟨ι', _, R', b', hev', hR', hRd⟩ := hd
  have key : ∀ x ∈ AddSubmonoid.closure (R'.flip.root '' b'.flip.support),
      x.toAddMonoidHom ∈ b.corootCone := fun x hx => by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      obtain ⟨i, hi, h⟩ := (hR'.image_support.trans hR.image_support.symm).le
        (mem_image_of_mem _ hr)
      exact (toAddMonoidHom_coroot_eq hH hev hR hev' hR' h.symm).symm ▸
        b.coroot_mem_corootCone hi
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
  exact key _ ((SatakeCategory.weightSpace_of_isHighestWeight hA hRd hl).2.1 _ hm)

end RootDatum

/-- **Dual irreducible representations** of the dual group have highest weights `l`, `l'` with
`t ^ (-l)` in the double coset of `t ^ l'`. -/
theorem Pinning.IsDual.exists_loopPoint_neg_eq [ConnectedSpace (PrimeSpectrum H)]
    (hd : P.IsDual Pd) (hH : IsReductive k H) (hA : IsReductive k A) {V V' : FDComod.{u, u} k A}
    [Simple V] [Simple V'] [ExactPairing V V'] {l l' : Module.Dual ℤ X}
    (hl : Pd.IsHighestWeight V l) (hl' : Pd.IsHighestWeight V' l') :
    ∃ a : ArcGroup k H k, P.toBorelTorus.loopPoint (-l.toAddMonoidHom) =
      ArcGroup.toLoopGroup k H k a * P.toBorelTorus.loopPoint l'.toAddMonoidHom *
        (ArcGroup.toLoopGroup k H k a)⁻¹ := by
  have := hH.1
  have := hA.1
  have : Algebra.FiniteType k H := inferInstance
  have : Algebra.FiniteType k A := inferInstance
  obtain ⟨_, _, _, _, -, -, hRd⟩ := id hd
  obtain ⟨ι', _, D, b', -, htor, -, -, _, hev', -, -, -, hbrd, -⟩ :=
    P.toBorelTorus.exists_cellDatum hH
  obtain ⟨w, hw', hneg, -⟩ := b'.exists_longest
  have : ExactPairing V' V := BraidedCategory.exactPairing_swap V V'
  have h₁ := (SatakeCategory.weightSpace_of_isHighestWeight hA hRd hl).1
  have h₁' := (SatakeCategory.weightSpace_of_isHighestWeight hA hRd hl').1
  set m := l.toAddMonoidHom
  set m' := l'.toAddMonoidHom
  have h₂' : FDComod.weightSpace Pd.torus V (-m').toIntLinearMap ≠ ⊥ :=
    FDComod.weightSpace_neg_ne_bot Pd.torus h₁'
  have h₂ : FDComod.weightSpace Pd.torus V (w⁻¹ (-m')).toIntLinearMap ≠ ⊥ :=
    (hd.weightSpace_ne_bot_iff hH hev' hbrd hA (inv_mem hw') _).2 h₂'
  have h₃' : FDComod.weightSpace Pd.torus V (w m).toIntLinearMap ≠ ⊥ :=
    (hd.weightSpace_ne_bot_iff hH hev' hbrd hA hw' _).2 h₁
  have h₃ : FDComod.weightSpace Pd.torus V' (-(w m).toIntLinearMap) ≠ ⊥ :=
    FDComod.weightSpace_neg_ne_bot Pd.torus h₃'
  have hu : m - w⁻¹ (-m') ∈ b'.corootCone :=
    hd.sub_mem_corootCone hH hev' hbrd hA (m := (w⁻¹ (-m')).toIntLinearMap) hl h₂
  have hv : m' - -w m ∈ b'.corootCone :=
    hd.sub_mem_corootCone hH hev' hbrd hA (m := -(w m).toIntLinearMap) hl' h₃
  rw [map_neg, sub_neg_eq_add] at hu
  have hv' : w (m + w⁻¹ m') ∈ b'.corootCone := by
    rwa [map_add, show w (w⁻¹ m') = m' from w.apply_symm_apply m', add_comm, ← sub_neg_eq_add]
  have h := b'.eq_zero_of_mem_corootCone hu ((hneg _).1 hv')
  obtain ⟨a, ha⟩ := BorelTorus.exists_arc_conj_loopPoint hev' htor (inv_mem hw')
  exact ⟨a, (congrArg _ (neg_eq_of_add_eq_zero_right h)).trans (ha m')⟩

end Dual

end HopfAlgebra

end
