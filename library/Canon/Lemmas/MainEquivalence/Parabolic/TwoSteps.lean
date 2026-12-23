import Canon.Lemmas.MainEquivalence.Parabolic.AgreeingReductions
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalDegrees
import Canon.Lemmas.MainEquivalence.Parabolic.LeviReductions
import Canon.Lemmas.MainEquivalence.Parabolic.ParabolicSteps
import Canon.Lemmas.MainEquivalence.Parabolic.SourceFamilies
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Two modifications that raise the degree as much as possible

Let `M` be a Levi subgroup of a reductive group `G`, and let the last bundle of a chain of two
modifications of bundles for `G` come from a bundle for `M`, and the first one, too, so that both
agree off finitely many points. The poles of the modifications in a representation of `G` whose
highest part is a line bound the growth of the degree of this line. If the degree grows by this
bound, then the middle bundle comes from `M`, too.

## Main result

* `MainEquivalence.reducesAlong_of_degree_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard SatakeTheory.Tori
  SatakeTheory.Parabolic PositiveGradedBialgebra
open AlgebraicGeometry.SchemeTorsor
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

/-- The projection of a point of the target of a modification that is read in the source. -/
theorem comp_proj_of_comp_off {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {I J : Type u} [Fintype I] [Fintype J] {H L : Type u} [CommRing H] [HopfAlgebra k H]
    [CommRing L] [HopfAlgebra k L] {r : H →ₐc[k] L} {R A : Type u} [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {M : Modification A x P}
    {Q : SchemeTorsor (hopfGroup k L) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    (u : TorsorMapAlong r Q M.source) {y : J → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
    {S : SchemeTorsor (hopfGroup k L) (graphsComplement y)} (s : MapOver (graphsComplementι y) S Q)
    {p : S.tot ⟶ (P.pullback (offToBase x M.map)).tot} (h : p ≫ M.off.hom = s.hom ≫ u.hom) :
    p ≫ (P.pullback _).proj ≫ graphsComplementι _ = S.proj ≫ graphsComplementι y := by
  rw [← M.off.isPullback.w, reassoc_of% h, u.hom_proj, s.isPullback.w]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod.{u, u} k H}
  {χ : Λ} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H Λ)
  (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
  {W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction B.torus) l)} (hW₁ : Module.finrank k W = 1)
  (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
  -- the last bundle `P`, with a reduction `Q`, and the middle one `N.source`
  {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (leviGroup (innerAction B.torus) l) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (u : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction B.torus) l)) Q P) {N : Modification K x P}
  -- the first bundle `N'.source` as a modification of the middle one, with a reduction `Q'`
  {I' R' : Type u} [Fintype I'] [CommRing R'] [Algebra k R']
  {x' : I' → ((Spec (.of R')).asOver (Spec (.of k)) ⟶ X)}
  {P' : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {N' : Modification K x' P'} (θ : MapOver (X ◁ algHomEquivSpec N'.map) N.source P')
  {Q' : SchemeTorsor (leviGroup (innerAction B.torus) l) (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
  (u' : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction B.torus) l)) Q' N'.source)
  -- both reductions agree off finitely many points
  {J : Type u} [Fintype J] {y : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}
  {S : SchemeTorsor (leviGroup (innerAction B.torus) l) (graphsComplement y)}
  (s : MapOver (graphsComplementι y ≫ X ◁ algHomEquivSpec N.map) S Q)
  (s' : MapOver (graphsComplementι y) S Q')
  {p : S.tot ⟶ (P.pullback (offToBase x N.map)).tot} (hp : p ≫ P.pullbackFst _ = s.hom ≫ u.hom)
  (hp₁ : p ≫ (P.pullback _).proj ≫ graphsComplementι _ = S.proj ≫ graphsComplementι y)
  {p' : S.tot ⟶ (P'.pullback (offToBase x' N'.map)).tot}
  (hp' : p' ≫ P'.pullbackFst _ = p ≫ N.off.hom ≫ θ.hom)
  (hs' : p' ≫ N'.off.hom = s'.hom ≫ u'.hom)

include hH hl hχ hv hξv hξ hlt hW₁ hW hp hp₁ hp' hs' in
/-- **Two steps that raise the degree as much as possible.** The middle bundle of a chain of two
steps between bundles of a Levi subgroup comes from the Levi subgroup. -/
theorem reducesAlong_of_degree_eq {n : ℕ} (e : Module.Basis (Fin n) k V) {a : I → ℤ} {a' : I' → ℤ}
    (h : HasPolesLE a (FDComod.coeff V e) N.off) (h' : HasPolesLE a' (FDComod.coeff V e) N'.off)
    {q q' : ℤ} (hQ : HasFibreDegree (Q.associatedBundle W) q)
    (hQ' : HasFibreDegree (Q'.associatedBundle W) q') (hq : q' = q + ∑ i, a i + ∑ i, a' i) :
    ReducesAlong u N := by
  let T := innerAction B.torus
  let π := leviToParabolic T l
  obtain ⟨j, hj⟩ := exists_along_attractor u
  -- the reduction of the middle bundle to the parabolic subgroup
  obtain ⟨κ, hκ⟩ := exists_graphsComplement_hom S (t := p ≫ (P.pullback _).proj)
    ((Category.assoc _ _ _).trans hp₁)
  obtain ⟨E, o, j₁, σ, hE, hE', h₁⟩ := exists_parabolic_step hH B hl j N (inducedMapOver π s)
    (t := toInducedAlong π S) (q := p) (by rw [hp, toInducedAlong_inducedMapOver_assoc, hj])
    (by rw [hp₁, toInducedAlong_proj_assoc]) hκ
  -- that of the first bundle
  obtain ⟨κ', hκ'⟩ := exists_graphsComplement_hom S (t := p' ≫ (P'.pullback _).proj)
    ((Category.assoc _ _ _).trans (comp_proj_of_comp_off u' s' hs'))
  obtain ⟨E₂, o₂, j₂, σ₂, hE₂, h₂⟩ := exists_parabolic_fibreStep hH B hl j₁ θ σ
    (t := toInducedAlong π S) (q := p') (by rw [hp', reassoc_of% h₁])
    (by rw [comp_proj_of_comp_off u' s' hs', toInducedAlong_proj_assoc]) hκ'
  -- the degrees
  obtain ⟨d, hd⟩ := exists_hasFibreDegree_of_isDomain (StatementNotions.isInvertible_of_rank_one
    (hW₁ ▸ (inducedAlong (parabolicToLevi T l)
      E).isTorsorAction.isLocallyFreeOfRank_associatedBundle W))
  have h₃ := HasPolesLE.parabolic_degree_le B hv hξv hξ hlt hW₁ hW e
    (hE₂ (FDComod.isComatrix_coeff V e) h') hd
    (hasFibreDegree_of_comp_eq u' j₂ s' σ₂ (h₂.symm.trans hs') hQ')
  have h₄ := HasPolesLE.degree_le_and_exists_isPush hH B hl hχ hv hξv hξ hlt hW₁ hW e
    (m := ⟨N.map, E, o⟩) (hE (FDComod.isComatrix_coeff V e) h) hQ hd
  obtain ⟨m, -, hm⟩ := h₄.2 (by linarith [h₄.1])
  refine reducesAlong_of_isPush j₁ (fun {U p₀ q₀} h h' ↦ ?_) hm
  refine ((Category.assoc _ _ _).symm.trans (hE' (p := p₀)
    (q := q₀ ≫ (u.pullback (offToBase x N.map)).hom) ?_ ?_)).symm
  · have h₅ : (u.pullback (offToBase x N.map)).hom ≫ P.pullbackFst _ = Q.pullbackFst _ ≫ u.hom :=
      (u.pullback_hom_pullbackFst _).symm
    rw [Category.assoc, h₅, ← hj, reassoc_of% h]
  · rw [Category.assoc, (u.pullback _).hom_proj, h']

end MainEquivalence
