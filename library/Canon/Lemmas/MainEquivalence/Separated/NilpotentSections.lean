import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport
import Canon.Lemmas.LanglandsSpectral.LS.NilpotentReduction
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Nilpotent horizontal sections of an irreducible local system

A nilpotent horizontal section of the coadjoint bundle of a local system has a reduction to a
parabolic subgroup on which it kills the Lie algebra of the parabolic.  If the local system is
irreducible, the parabolic is the whole group, so the section is zero.

## Main results

* `LanglandsSpectral.TorsorMapAlong.isIso_hom`: maps of torsors along an isomorphism of groups.
* `MainEquivalence.eq_zero_of_isNilpotentSection`: nilpotent horizontal sections are zero.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  AlgebraicGeometry.SchemeTorsor LanglandsSpectral ClassicalLanglands

namespace LanglandsSpectral.TorsorMapAlong

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {Y : Over (Spec (CommRingCat.of k))} {π : H →ₐc[k] H'}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

/-- **Along an isomorphism of groups a map of torsors is an isomorphism.** -/
theorem isIso_hom (w : TorsorMapAlong π P' P) (hπ : Function.Bijective π) : IsIso w.hom := by
  let e : H ≃ₐ[k] H' := AlgEquiv.ofBijective (π : H →ₐ[k] H') hπ
  have hf : IsIso (algHomEquivSpec (π : H →ₐ[k] H')) := by
    refine ⟨algHomEquivSpec (e.symm : H' →ₐ[k] H), ?_, ?_⟩
    · rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
      exact congrArg _ (AlgHom.ext fun a => e.apply_symm_apply a)
    · rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
      exact congrArg _ (AlgHom.ext fun a => e.symm_apply_apply a)
  have hbot : IsPullback (P'.act ≫ w.hom) (fst P'.tot _) P.proj P'.proj := by
    have h₁ : IsPullback (P'.tot ◁ algHomEquivSpec (π : H →ₐ[k] H')) (fst P'.tot _)
      (fst P'.tot _) (𝟙 P'.tot) := IsPullback.of_horiz_isIso ⟨by simp⟩
    have h₂ := (h₁.paste_horiz (isPullback_map_fst w.hom _)).paste_horiz P.isPullback
    rw [Category.id_comp, w.hom_proj] at h₂
    refine (congrArg (IsPullback · (fst P'.tot _) P.proj P'.proj) ?_).mpr h₂
    rw [w.act_hom, comp_lift]
    simp
  have htop : IsPullback P'.act (𝟙 (P'.tot ⊗ _)) w.hom (P'.act ≫ w.hom) :=
    IsPullback.of_bot (by rw [Category.id_comp, w.hom_proj]; exact P'.isPullback)
      (Category.id_comp _).symm hbot
  have hcover : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme) (P'.act ≫ w.hom).left :=
    ⟨⟨MorphismProperty.of_isPullback (hbot.map (Over.forget _)).flip P'.surjective,
      MorphismProperty.of_isPullback (hbot.map (Over.forget _)).flip P'.flat⟩,
      MorphismProperty.of_isPullback (hbot.map (Over.forget _)).flip
        P'.locallyOfFinitePresentation⟩
  have : IsIso ((Over.forget _).map w.hom) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      (htop.map (Over.forget _)).flip hcover
      (inferInstanceAs (IsIso ((Over.forget _).map (𝟙 (P'.tot ⊗ _)))))
  exact isIso_of_reflects_iso w.hom (Over.forget _)

end LanglandsSpectral.TorsorMapAlong

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Nilpotent horizontal sections of an irreducible local system are zero.** -/
theorem eq_zero_of_isNilpotentSection (hH : IsReductive k H)
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) (h : A.IsIrreducible)
    (s : A.horizontalSections (coadjointComodule k H)) (hs : A.IsNilpotentSection s) : s = 0 := by
  let e := RingEquiv.ofBijective (algebraMap k A.toBunPoint.algebra) hA
  have hf : IsField A.toBunPoint.algebra := e.symm.toMulEquiv.isField (Field.toIsField k)
  let _ := hf.toField
  have : IsAlgClosed A.toBunPoint.algebra := IsAlgClosed.of_ringEquiv k _ e
  obtain ⟨H', _, _, π, hπ, Q, C, j, hj, hact, hC, hzero⟩ := exists_parabolic_reduction A hf
    (fun p _ hp => IsAlgClosed.exists_root p (Polynomial.degree_pos_of_irreducible hp).ne') s hs hH
  have hi : Function.Injective π := h A hf (𝟙 A) H' _ _ π hπ Q C ⟨j, hj, hact⟩
    (TorsorMapAlong.isCompatible_of_affinePointAlong _ fun _ _ _ a p hp => hC a p hp)
  have : IsIso j := TorsorMapAlong.isIso_hom ⟨j, hj, hact⟩ ⟨hi, hπ.1⟩
  have : IsIso j.left := inferInstanceAs (IsIso ((Over.forget _).map j))
  let b := BialgEquiv.ofBijective π ⟨hi, hπ.1⟩
  refine Subtype.ext (Subtype.ext (eq_zero_of_forall_coadjointValue fun ξ => ?_))
  have hξ : PointDerivation.map π (PointDerivation.map (b.symm : H' →ₐc[k] H) ξ) = ξ :=
    PointDerivation.ext fun a => congrArg (PointDerivation.toForm k H ξ) (b.symm_apply_apply a)
  have h0 := hzero (PointDerivation.map (b.symm : H' →ₐc[k] H) ξ)
  rw [hξ] at h0
  refine (ConcreteCategory.bijective_of_isIso (j.left.app ⊤)).1 (Eq.trans ?_ (map_zero _).symm)
  exact (congrArg (fun f : Γ(A.toBunPoint.torsor.tot.left, ⊤) ⟶ Γ(Q.tot.left, ⊤) =>
    f.hom (coadjointValue (horizontalVector A s) ξ))
      (Scheme.Hom.appLE_eq_app (U := ⊤) j.left).symm).trans h0

end MainEquivalence

end
