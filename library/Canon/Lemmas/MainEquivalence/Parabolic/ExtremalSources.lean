import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalDegrees
import Canon.Lemmas.MainEquivalence.Parabolic.InducedTwice
import Canon.Lemmas.MainEquivalence.Parabolic.IsomorphicTorsors
import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusion
import Canon.Lemmas.MainEquivalence.Parabolic.SourceFamilies
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree
import Canon.Lemmas.MainEquivalence.Reducible.CharacterDegree
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Modifications with sources of extremal degree

Let `M` be a Levi subgroup of a reductive group `G`, `Q` a bundle under `M`, and `V` a
representation of `G` whose highest part is a line. A family of modifications of the bundle under
`G` of `Q` has poles on `V`, which bound the degrees of this line for its sources. If the sources
reach the bound, then the modifications come from modifications of `Q`, after an extension of the
domain.

## Main result

* `MainEquivalence.exists_isPush_leviInclusion`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
  ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement
  PositiveGradedBialgebra SatakeTheory.Parabolic SatakeTheory.Tori
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

/-- The degree of a line on a family of bundles is its degree on each member. -/
theorem eq_of_hasFibreDegree_of_hom {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
    {X : Over (Spec (CommRingCat.of k))} {E E' : BunPoint X (hopfGroup k L)}
    [Nontrivial E'.algebra] (v : E ⟶ E') {W : FDComod.{u, u} k L} (hW : Module.finrank k W = 1)
    {q q' : ℤ} (h : HasFibreDegree (E.torsor.associatedBundle W) q)
    (h' : HasFibreDegree (E'.torsor.associatedBundle W) q') : q' = q :=
  HasFibreDegree.eq (StatementNotions.isInvertible_of_rank_one
    (hW ▸ E'.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W))
    (Classical.arbitrary (PrimeSpectrum E'.algebra)) h' (hasFibreDegree_of_mapOver v.torsor h)

/-- The torus acts on the coefficient of a weight vector by the weight. -/
theorem map_coeffMap_eq {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
    {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {V : FDComod k H} {χ : Λ} {v : V}
    (hv : v ∈ FDComod.weightSpace φ V χ) {ξ : V →ₗ[k] k} (hξ : ξ v = 1) :
    φ (FDComod.coeffMap V ξ v) = AddMonoidAlgebra.single χ 1 := by
  have h (t : V ⊗[k] H) : TensorProduct.lid k _ (ξ.rTensor (AddMonoidAlgebra k Λ)
      (φ.toCoalgHom.toLinearMap.lTensor V t)) = φ (TensorProduct.lid k H (ξ.rTensor H t)) := by
    induction t with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul w a => exact (map_smul φ (ξ w) a).symm
  refine (h _).symm.trans ?_
  rw [FDComod.mem_weightSpace.1 hv]
  simp [hξ]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {l : Λ →+ ℤ} {V : FDComod.{u, u} k H}
  {χ : Λ} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H Λ)
  (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]
  {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
  {x : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (leviGroup (innerAction B.torus) l) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}

include hH hl hχ hv hξv hξ hlt

/-- **Modifications with sources of extremal degree** come from the Levi subgroup. -/
theorem exists_isPush_leviInclusion {n : ℕ} (e : Module.Basis (Fin n) k V)
    {P : BorelTorus k (H ⧸ fixedIdeal (innerAction B.torus) l) Λ}
    (hφ : ∀ a, P.torus (Ideal.Quotient.mk _ a) = B.torus a)
    (g : Modification A x (inducedAlong (leviInclusion (innerAction B.torus) l) Q)) {a : I → ℤ}
    (ha : HasPolesLE a (FDComod.coeff V e) g.off)
    (hdeg : ∀ m : Modification k x (inducedAlong (leviToParabolic (innerAction B.torus) l) Q),
      (∀ {n : ℕ} {c : Fin n → Fin n → H} (_ : FDComod.IsComatrix (k := k) c) {a : I → ℤ},
        HasPolesLE a c g.off → HasPolesLE a c
          (inducedModification (parabolicInclusion (innerAction B.torus) l) m).off) →
      Nonempty ((⟨.of k A, g.source⟩ : BunPoint X (hopfGroup k H)) ⟶
        ⟨.of k k, inducedAlong (parabolicInclusion (innerAction B.torus) l) m.source⟩) →
      ∃ μ μ' : Λ →+ ℤ, μ' χ = μ χ + ∑ i, a i ∧
        HasBorelDegree P ⟨.of k k, Q.pullback (X ◁ algHomEquivSpec m.map)⟩ μ ∧ HasBorelDegree P
          ⟨.of k k, inducedAlong (parabolicToLevi (innerAction B.torus) l) m.source⟩ μ') :
    ∃ (A' : Type u) (_ : CommRing A') (_ : IsDomain A') (_ : Algebra k A')
      (_ : Algebra.FiniteType k A') (f : A →ₐ[k] A') (_ : Function.Injective f)
      (m : Modification A' x Q),
      g.IsPush f (inducedModification (leviInclusion (innerAction B.torus) l) m) ∧
        ∀ {W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction B.torus) l)}
          (_ : Module.finrank k W = 1)
          (_ : ∀ w : W, W.coact w = w ⊗ₜ[k] Ideal.Quotient.mk _ (FDComod.coeffMap V ξ v)) {q : ℤ},
          HasFibreDegree (Q.associatedBundle W) q →
            HasFibreDegree (m.source.associatedBundle W) (q + ∑ i, a i) := by
  let T := innerAction B.torus
  obtain ⟨_, _, _, _, R, -, -, -, _, -⟩ := B.exists_cellDatum hH
  have hL : IsReductive k (H ⧸ fixedIdeal T l) := isReductive_fixed R l
  -- the modifications come from the parabolic subgroup
  obtain ⟨θ, hθ⟩ := exists_iso_isPush (x := x) (leviToParabolic_parabolicInclusion T l) Q
  obtain ⟨A', _, _, _, _, f, hf, m, hm⟩ :=
    exists_isPush_inducedModification hH hl (g.ofIso θ.symm)
  -- the degrees of one of them
  obtain ⟨p⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := A')
  have h₀ : (g.ofIso θ.symm).IsPush (p.comp f) (inducedModification _ (m.push p)) :=
    hm.comp (isPush_inducedModification _ (m.isPush_push p))
  obtain ⟨μ, μ', hμ, h₁, h₂⟩ := hdeg (m.push p)
    (fun {_ _} hc {_} ha ↦ (HasPolesLE.ofIso hc ha θ.symm).of_isPush hc h₀)
    (h₀.elim fun _ ⟨n, _⟩ ↦ ⟨{ map := CommAlgCat.ofHom (p.comp f), torsor := n }⟩)
  -- the line of the highest weight
  let c : GroupLike k (H ⧸ fixedIdeal T l) :=
    ⟨_, isGroupLikeElem_highestCoefficient (φ := B.torus) hv hξv hξ hlt⟩
  have hc : P.torus c = AddMonoidAlgebra.single χ 1 :=
    (hφ _).trans (map_coeffMap_eq (hv ▸ Submodule.mem_span_singleton_self v) hξv)
  have e₁ {W : FDComod.{u, u} k (H ⧸ fixedIdeal T l)} (hW₁ : Module.finrank k W = 1)
      (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] (c : H ⧸ fixedIdeal T l)) {q : ℤ}
      (hq : HasFibreDegree (Q.associatedBundle W) q) : μ χ = q := eq_of_hasFibreDegree_of_hom
    (E := (⟨.of k A, Q⟩ : BunPoint X (hopfGroup k (H ⧸ fixedIdeal T l))))
    (E' := ⟨.of k k, Q.pullback (X ◁ algHomEquivSpec (m.push p).map)⟩)
    { map := CommAlgCat.ofHom (m.push p).map, torsor := .ofPullback Q _ } hW₁ hq
    (h₁.hasFibreDegree hL hW₁ hW hc)
  have e₂ {W : FDComod.{u, u} k (H ⧸ fixedIdeal T l)} (hW₁ : Module.finrank k W = 1)
      (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] (c : H ⧸ fixedIdeal T l)) {q : ℤ}
      (hq : HasFibreDegree ((inducedAlong (parabolicToLevi T l) m.source).associatedBundle W) q) :
      μ' χ = q := eq_of_hasFibreDegree_of_hom
    (E := (⟨.of k A', inducedAlong (parabolicToLevi T l) m.source⟩ :
      BunPoint X (hopfGroup k (H ⧸ fixedIdeal T l))))
    (E' := ⟨.of k k, inducedAlong (parabolicToLevi T l) (m.push p).source⟩)
    { map := CommAlgCat.ofHom p, torsor := inducedMapOver _ (.ofPullback m.source _) } hW₁ hq
    (h₂.hasFibreDegree hL hW₁ hW hc)
  have hdeg (W : FDComod.{u, u} k (H ⧸ fixedIdeal T l)) (hW₁ : Module.finrank k W = 1) {R : Type u}
      [CommRing R] [IsDomain R] [Algebra k R]
      (E : SchemeTorsor (leviGroup T l) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))) :
      ∃ q, HasFibreDegree (E.associatedBundle W) q :=
    exists_hasFibreDegree_of_isDomain (StatementNotions.isInvertible_of_rank_one
      (hW₁ ▸ E.isTorsorAction.isLocallyFreeOfRank_associatedBundle W))
  let W : FDComod.{u, u} k (H ⧸ fixedIdeal T l) :=
    (FDComod.character k (1 : ℤ)).restrict (groupLikeHom c).toCoalgHom
  have hW₁ : Module.finrank k W = 1 := Module.finrank_self k
  have hW (w : W) : W.coact w = w ⊗ₜ[k] (c : H ⧸ fixedIdeal T l) :=
    congrArg (w ⊗ₜ[k] ·) ((groupLikeHom_single c 1).trans (congrArg _ (zpow_one c)))
  obtain ⟨q, hq⟩ := hdeg W hW₁ Q
  obtain ⟨q', hq'⟩ := hdeg W hW₁ (inducedAlong (parabolicToLevi T l) m.source)
  obtain ⟨m', -, hm'⟩ := (degree_le_and_exists_isPush hH B hl hχ hv hξv hξ hlt hW₁ hW e
    ((HasPolesLE.ofIso (FDComod.isComatrix_coeff V e) ha θ.symm).of_isPush
      (FDComod.isComatrix_coeff V e) hm) hq hq').2 (by rw [← e₁ hW₁ hW hq, ← e₂ hW₁ hW hq', hμ])
  refine ⟨A', _, ‹_›, _, ‹_›, f, hf, m', hθ hm hm', fun {W} hW₁ hW {q} hq ↦ ?_⟩
  obtain ⟨q', hq'⟩ := hdeg W hW₁ m'.source
  obtain ⟨-, n, -⟩ := hm'.symm
  have := e₂ hW₁ hW (hasFibreDegree_of_mapOver ((inducedMapOver (parabolicToLevi T l) n).compOver
    (.ofIso (inducedTwiceIso (leviToParabolic_parabolicToLevi T l) m'.source).symm)
      (Category.comp_id _)) hq')
  rwa [← e₁ hW₁ hW hq, ← hμ, this]

end MainEquivalence
