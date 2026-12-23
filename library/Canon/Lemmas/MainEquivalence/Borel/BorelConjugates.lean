import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.MainEquivalence.Borel.ParabolicLine
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Conjugates of Borel subgroups

Isomorphisms of groups carry Borel subgroups to Borel subgroups, and all Borel subgroups of a
connected reductive group are conjugate.

## Main results

* `HopfAlgebra.minimal_comap`: isomorphisms keep Borel subgroups.
* `HopfAlgebra.IsReductive.exists_pointConjugation_mem_borel`: Borel subgroups are conjugate.
-/

noncomputable section

universe u

namespace HopfAlgebra

open IsOppositeBorelPair

section Isomorphism

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] (e : A ≃ₐc[k] B) {J : Ideal B}

/-- Isomorphisms keep smooth connected subgroups. -/
theorem isSmoothConnected_comap (hJ : IsSmoothConnected k J) :
    IsSmoothConnected k (J.comap (e.toAlgEquiv : A →ₐ[k] B)) := by
  let f : (A ⧸ J.comap (e.toAlgEquiv : A →ₐ[k] B)) ≃ₐ[k] B ⧸ J :=
    Ideal.quotientEquivAlg _ J e.toAlgEquiv
      (Ideal.map_comap_of_surjective _ e.toAlgEquiv.surjective J).symm
  have := hJ.2.1
  have := hJ.2.2
  let t := PrimeSpectrum.homeomorphOfRingEquiv f.symm.toRingEquiv
  exact ⟨LanglandsSatake.isHopfIdeal_comap e hJ.1, .of_equiv f.symm,
    t.surjective.connectedSpace t.continuous⟩

/-- Isomorphisms keep subgroups with solvable points. -/
theorem isSolvable_pointsOn_comap (hJ : Group.IsSolvable (pointsOn k J)) :
    Group.IsSolvable (pointsOn k (J.comap (e.toAlgEquiv : A →ₐ[k] B))) := by
  let f : Points k A k →* Points k B k := Points.comap (e.symm : B →ₐc[k] A)
  have hf : Function.Injective f := fun x y h => Units.ext (WithConv.ext (AlgHom.ext fun a => by
    have := DFunLike.congr_fun (congrArg (fun z : Points k B k => z.val.ofConv) h) (e a)
    change x.val.ofConv (e.toAlgEquiv.symm (e.toAlgEquiv a)) =
      y.val.ofConv (e.toAlgEquiv.symm (e.toAlgEquiv a)) at this
    rwa [AlgEquiv.symm_apply_apply] at this))
  have h : pointsOn k (J.comap (e.toAlgEquiv : A →ₐ[k] B)) ≤ (pointsOn k J).comap f :=
    (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure fun b hb => hg _ <| by
      show e.toAlgEquiv (e.toAlgEquiv.symm b) ∈ J
      rwa [AlgEquiv.apply_symm_apply]
  have : Group.IsSolvable ((pointsOn k J).comap f) :=
    Group.isSolvable_of_isSolvable_injective (f := f.subgroupComap (pointsOn k J)) fun x y h =>
      Subtype.ext (hf (congrArg Subtype.val h))
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)

/-- **Isomorphisms keep Borel subgroups.** -/
theorem minimal_comap (hJ : Minimal (fun I : Ideal B => IsSmoothConnected k I ∧
    Group.IsSolvable (pointsOn k I)) J) :
    Minimal (fun I : Ideal A => IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I))
      (J.comap (e.toAlgEquiv : A →ₐ[k] B)) := by
  refine ⟨⟨isSmoothConnected_comap e hJ.prop.1, isSolvable_pointsOn_comap e hJ.prop.2⟩,
    fun I hI h a ha => ?_⟩
  have h' : I.comap (e.symm.toAlgEquiv : B →ₐ[k] A) ≤ J := fun b hb => by
    have : e.toAlgEquiv (e.toAlgEquiv.symm b) ∈ J := h hb
    rwa [AlgEquiv.apply_symm_apply] at this
  have : e.toAlgEquiv.symm (e.toAlgEquiv a) ∈ I := hJ.le_of_le
    ⟨isSmoothConnected_comap e.symm hI.1, isSolvable_pointsOn_comap e.symm hI.2⟩ h' ha
  rwa [AlgEquiv.symm_apply_apply] at this

end Isomorphism

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **Borel subgroups are conjugate.** -/
theorem IsReductive.exists_pointConjugation_mem_borel (hH : IsReductive k H) (P : BorelTorus k H X)
    {J : Ideal H} (hJ : Minimal (fun I : Ideal H => IsSmoothConnected k I ∧
      Group.IsSolvable (pointsOn k I)) J) :
    ∃ g : H →ₐ[k] k, ∀ a ∈ J, pointConjugation g a ∈ P.borel := by
  have : Algebra.Smooth k H := smooth_of_charZero
  have := isDomain_of_connectedSpace k H
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  have := hJ.prop.1.1
  obtain ⟨g, hg⟩ := P.exists_adjoint_mem_idealLie F hJ
  let e := pointConjugationEquiv (pointInv g)
  have hJ' := isSmoothConnected_comap e hJ.prop.1
  have := hJ'.1
  have hle : J.comap (e.toAlgEquiv : H →ₐ[k] H) ≤ P.borel :=
    (le_generatedIdeal_idealLie (k := k) _).trans
      (RootDecomposition.generatedIdeal_le_of_idealLie_le P.isBorel.prop.1 fun ξ hξ =>
        (mem_idealLie _).2 fun a ha => by
          have h := (mem_idealLie _).1 (hg ξ (P.mem_borelLie.2 hξ)) _ ha
          rw [PointDerivation.adjoint_apply] at h
          exact (congrArg _ (pointConjugation_pointInv g a)).symm.trans h)
  exact ⟨g, fun a ha => hle ((congrArg (· ∈ J) ((pointConjugationEquiv g).symm_apply_apply a)).mpr
    ha)⟩

end HopfAlgebra

end
