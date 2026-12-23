import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.MainEquivalence.Parabolic.EqualReductions
import Canon.Lemmas.MainEquivalence.Parabolic.InducedTwice
import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusion
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree

/-!
# Degrees of reductions that agree off finitely many points

Let a torsor on a family of curves have a reduction to a closed subgroup `P` and one to a smaller
group `M`, and let both agree off finitely many points.  Then the reduction to `P` is induced from
that to `M`.  For a parabolic subgroup `P` with the Levi subgroup `M` both have the same degrees.

## Main results

* `MainEquivalence.nonempty_mapOver_inducedAlong`: the reduction to `P` is induced from `M`.
* `MainEquivalence.hasFibreDegree_of_comp_eq`: the degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
  LanglandsSpectral LanglandsStatement PositiveGradedBialgebra SatakeTheory.Parabolic SatakeTheory.Tori

namespace MainEquivalence

/-- Equivariant maps from an induced torsor are determined on the torsor. -/
theorem eq_of_toInducedAlong_comp {B : Scheme.{u}} {M P G : Over B} [GrpObj M] [GrpObj P] [GrpObj G]
    {i : M ⟶ P} {p : P ⟶ G} [IsMonHom i] [IsMonHom p] [IsAffineHom P.hom] [Flat P.hom]
    [LocallyOfFinitePresentation P.hom] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {Y Y' : Over B} {S : SchemeTorsor M Y'}
    {E : SchemeTorsor G Y} {f : Y' ⟶ Y} {a b : (inducedAlong i S).tot ⟶ E.tot}
    (ha : a ≫ E.proj = (inducedAlong i S).proj ≫ f)
    (ha' : (inducedAlong i S).act ≫ a = lift (fst _ _ ≫ a) (snd _ _ ≫ p) ≫ E.act)
    (hb : b ≫ E.proj = (inducedAlong i S).proj ≫ f)
    (hb' : (inducedAlong i S).act ≫ b = lift (fst _ _ ≫ b) (snd _ _ ≫ p) ≫ E.act)
    (h : toInducedAlong i S ≫ a = toInducedAlong i S ≫ b) : a = b := by
  obtain ⟨θ, ⟨h₁, h₂⟩, -⟩ := existsUnique_induced_desc p (toInducedAlong p (inducedAlong i S))
    (toInducedAlong_proj _ _) (act_toInducedAlong _ _) a ha ha'
  obtain ⟨θ', ⟨h₁', h₂'⟩, -⟩ := existsUnique_induced_desc p (toInducedAlong p (inducedAlong i S))
    (toInducedAlong_proj _ _) (act_toInducedAlong _ _) b hb hb'
  have : θ = θ' := (existsUnique_induced_desc (i ≫ p)
    (toInducedAlong i S ≫ toInducedAlong p (inducedAlong i S)) (by simp)
    (act_toInducedAlong_toInducedAlong i p S) (toInducedAlong i S ≫ a)
    (by rw [Category.assoc, ha, toInducedAlong_proj_assoc]) (by
      rw [reassoc_of% act_toInducedAlong, ha', comp_lift_assoc]; simp)).unique
    ⟨by rw [Category.assoc, h₁], h₂⟩ ⟨by rw [Category.assoc, h₁', h], h₂'⟩
  rw [← h₁, this, h₁']

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {J : Type u} [Fintype J] {A : Type u} [CommRing A] [Algebra k A]
  {y : J → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}

/-- **Reductions that agree off finitely many points.**  A reduction to a closed subgroup that
agrees off finitely many points with one to a smaller group is induced from it. -/
theorem nonempty_mapOver_inducedAlong {L : Type u} [CommRing L] [HopfAlgebra k L]
    [Algebra.FiniteType k L] {r : H →ₐc[k] L} (hr : Function.Surjective r)
    {M : Over (Spec (CommRingCat.of k))} [GrpObj M] {i : M ⟶ hopfGroup k L} [IsMonHom i]
    {Q : SchemeTorsor M (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {P : SchemeTorsor (hopfGroup k L) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {S : SchemeTorsor M (graphsComplement y)} (j : TorsorMapAlong r P E) {u : Q.tot ⟶ E.tot}
    (hu : u ≫ E.proj = Q.proj)
    (hu' : Q.act ≫ u = lift (fst _ _ ≫ u) (snd _ _ ≫ i ≫ algHomEquivSpec (r : H →ₐ[k] L)) ≫ E.act)
    (s : MapOver (graphsComplementι y) S Q)
    (s' : MapOver (graphsComplementι y) (inducedAlong i S) P)
    (h : toInducedAlong i S ≫ s'.hom ≫ j.hom = s.hom ≫ u) :
    Nonempty (MapOver (X ◁ algHomEquivSpec (AlgHom.id k A)) P (inducedAlong i Q)) := by
  -- the torsor that `Q` induces, as a reduction
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc (i ≫ algHomEquivSpec (r : H →ₐ[k] L))
    (toInducedAlong i Q ≫ toInducedAlong (algHomEquivSpec (r : H →ₐ[k] L)) (inducedAlong i Q))
    (by simp) (act_toInducedAlong_toInducedAlong i _ Q) (q := 𝟙 _) (F := E) u
    (by rw [hu, Category.comp_id]) hu'
  let j' : TorsorMapAlong r (inducedAlong i Q) E := ⟨toInducedAlong _ _ ≫ θ, by
    rw [Category.assoc, h₂, Category.comp_id, toInducedAlong_proj], by
    rw [reassoc_of% act_toInducedAlong, h₃, comp_lift_assoc]; simp⟩
  have hj' : toInducedAlong i Q ≫ j'.hom = u := (Category.assoc _ _ _).symm.trans h₁
  -- the points as a tuple over the parameters
  obtain ⟨y, rfl⟩ : ∃ y', paramTuple y' (AlgHom.id k A) = y :=
    ⟨y, funext fun _ => by rw [paramTuple, algHomEquivSpec_id, Category.id_comp]⟩
  -- both reductions as modifications of the restriction of `P`
  let o := (MapOver.ofPullback P (offToBase y (AlgHom.id k A))).compOver (.idMap P rfl)
    (f' := graphsComplementι (paramTuple y (.id k A))) (by
      rw [Category.comp_id, offToBase, Modification.whiskerLeft_algHomEquivSpec_id,
        Category.comp_id])
  let σ := o.lift s' (𝟙 _) (Category.id_comp _)
  have hσ : σ.hom ≫ o.hom = s'.hom := MapOver.lift_hom_fst _ _ _ _
  let o' := σ.inverse.compOver (inducedMapOver i s)
    (f' := graphsComplementι (paramTuple y (.id k A))) (by simp)
  have := σ.isIso_hom
  have hσ' : σ.hom ≫ o'.hom = (inducedMapOver i s).hom := by
    have h : σ.inverse.hom = inv σ.hom := IsIso.eq_inv_of_hom_inv_id
      ((cancel_mono σ.hom).1 (by rw [Category.assoc, σ.inverse_hom_comp]; simp))
    change σ.hom ≫ σ.inverse.hom ≫ _ = _
    rw [h, IsIso.hom_inv_id_assoc]
  obtain ⟨-, n, -⟩ := isPush_of_comp_eq (o := o') (o' := o) hr j' j ((cancel_epi σ.hom).1 (by
    rw [reassoc_of% hσ, reassoc_of% hσ']
    refine eq_of_toInducedAlong_comp (p := algHomEquivSpec (r : H →ₐ[k] L))
      (f := graphsComplementι _) ?_ ?_ ?_ ?_ ?_
    · rw [Category.assoc, j'.hom_proj, (inducedMapOver i s).isPullback.w]
    · rw [reassoc_of% (inducedMapOver i s).act_hom, j'.act_hom, comp_lift_assoc]
      simp
    · rw [Category.assoc, j.hom_proj, s'.isPullback.w]
    · rw [reassoc_of% s'.act_hom, j.act_hom, comp_lift_assoc]
      simp
    · rw [toInducedAlong_inducedMapOver_assoc, hj', h]))
  exact ⟨n⟩

/-- **Reductions to a Levi subgroup and to the parabolic subgroup** that agree off finitely many
points have the same degrees. -/
theorem hasFibreDegree_of_comp_eq {Λ : Type u} [AddCommGroup Λ] {l : Λ →+ ℤ}
    {T : CharacterAction k H Λ} {S : SchemeTorsor (leviGroup T l) (graphsComplement y)}
    {Q : SchemeTorsor (leviGroup T l) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {P : SchemeTorsor (parabolicGroup T l) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    (u : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l)) Q E)
    (j : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)) P E)
    (s : MapOver (graphsComplementι y) S Q)
    (s' : MapOver (graphsComplementι y) (inducedAlong (leviToParabolic T l) S) P)
    (h : toInducedAlong _ S ≫ s'.hom ≫ j.hom = s.hom ≫ u.hom)
    {W : FDComod.{u, u} k (H ⧸ fixedIdeal T l)} {q : ℤ}
    (hq : HasFibreDegree (Q.associatedBundle W) q) :
    HasFibreDegree ((inducedAlong (parabolicToLevi T l) P).associatedBundle W) q := by
  obtain ⟨n⟩ := nonempty_mapOver_inducedAlong (i := leviToParabolic T l)
    Ideal.Quotient.mk_surjective j u.hom_proj (u.act_hom.trans (congrArg
      (fun f => lift (_ ≫ u.hom) (_ ≫ f) ≫ E.act) (leviToParabolic_parabolicInclusion T l).symm))
    s s' h
  exact hasFibreDegree_of_mapOver ((inducedMapOver (parabolicToLevi T l) n).compOver
    (MapOver.ofIso (inducedTwiceIso (leviToParabolic_parabolicToLevi T l) Q).symm)
      (Category.comp_id _)) hq

end MainEquivalence

end
