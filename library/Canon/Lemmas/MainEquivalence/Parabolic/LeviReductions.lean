import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusion
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedSources

/-!
# Reductions of modifications to a Levi subgroup

Let a torsor have a reduction to a Levi subgroup, and let a modification of it have a reduction to
the parabolic subgroup that agrees with this one off the points.  If the reduction, as a
modification, comes from the Levi subgroup, then so does the source of the modification.

## Main result

* `MainEquivalence.reducesAlong_of_isPush`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsSpectral ClassicalLanglands LanglandsStatement
  LanglandsTheory.BunPicard SatakeTheory.Parabolic PositiveGradedBialgebra

namespace MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] {l : Λ →+ ℤ}
  {T : CharacterAction k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : Type u} [CommRing A] [Algebra k A]

/-- **Modifications with a reduction that comes from the Levi subgroup** have a source that
comes from the Levi subgroup. -/
theorem reducesAlong_of_isPush {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
    {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {Q : SchemeTorsor (leviGroup T l) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {u : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l)) Q P}
    {N : Modification A x P} {V : SchemeTorsor (parabolicGroup T l)
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {o : MapOver (graphsComplementι (paramTuple x N.map))
      ((inducedAlong (leviToParabolic T l) Q).pullback (offToBase x N.map)) V}
    (j : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)) V N.source)
    (h : ∀ {U : Over (Spec (CommRingCat.of k))}
      {p : U ⟶ ((inducedAlong (leviToParabolic T l) Q).pullback (offToBase x N.map)).tot}
      {q : U ⟶ (Q.pullback (offToBase x N.map)).tot},
      p ≫ SchemeTorsor.pullbackFst _ _ = q ≫ Q.pullbackFst _ ≫ toInducedAlong _ Q →
        p ≫ (SchemeTorsor.pullback _ _).proj = q ≫ (Q.pullback _).proj →
          p ≫ o.hom ≫ j.hom = q ≫ (u.pullback (offToBase x N.map)).hom ≫ N.off.hom)
    {m : Modification A x Q} (hm : Modification.IsPush (AlgHom.id k A) ⟨N.map, V, o⟩
      (inducedModification (leviToParabolic T l) m)) : ReducesAlong u N := by
  obtain ⟨g, S, off⟩ := m
  obtain ⟨hg, n, hn⟩ := hm
  obtain rfl : N.map = g := (AlgHom.id_comp N.map).symm.trans hg
  obtain ⟨n, hn⟩ : ∃ n : MapOver (X ◁ algHomEquivSpec (AlgHom.id k A))
      (inducedAlong (leviToParabolic T l) S) V,
        (inducedOff (leviToParabolic T l) off).hom ≫ n.hom = o.hom :=
    ⟨n, hn.trans ((congrArg (· ≫ o.hom) (Modification.offMap_id hg)).trans (Category.id_comp _))⟩
  have hn₁ : n.hom ≫ V.proj = (inducedAlong (leviToParabolic T l) S).proj := by
    rw [n.isPullback.w, Modification.whiskerLeft_algHomEquivSpec_id, Category.comp_id]
  obtain ⟨q, hq, hq'⟩ := ((inducedAlong (leviToParabolic T l) Q).isPullback_pullbackFst
    (offToBase x N.map)).exists_lift (Q.pullbackFst _ ≫ toInducedAlong _ Q) (Q.pullback _).proj (by
      rw [Category.assoc, toInducedAlong_proj, (Q.isPullback_pullbackFst _).w])
  have h₁ : q ≫ (inducedOff (leviToParabolic T l) off).hom = 𝟙 _ ≫ off.hom ≫ toInducedAlong _ S :=
    comp_inducedOff _ off (hq.trans (Category.id_comp _).symm) (hq'.trans (Category.id_comp _).symm)
  have h₂ := h (hq.trans (Category.id_comp _).symm) (hq'.trans (Category.id_comp _).symm)
  rw [Category.id_comp] at h₁ h₂
  let w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l)) S N.source :=
    ⟨toInducedAlong _ S ≫ n.hom ≫ j.hom, by
      rw [Category.assoc, Category.assoc, j.hom_proj, hn₁, toInducedAlong_proj], by
      have hφ : leviToParabolic T l ≫ algHomEquivSpec _ = algHomEquivSpec _ :=
        leviToParabolic_parabolicInclusion T l
      rw [reassoc_of% act_toInducedAlong (leviToParabolic T l) S, reassoc_of% n.act_hom, j.act_hom,
        comp_lift_assoc, comp_lift_assoc]
      simp only [lift_fst_assoc, lift_snd, lift_snd_assoc, Category.assoc, hφ]⟩
  refine ⟨S, off, w, ?_⟩
  change off.hom ≫ toInducedAlong _ S ≫ n.hom ≫ j.hom = _
  rw [← h₂, ← hn, Category.assoc, reassoc_of% h₁]

end MainEquivalence

end
