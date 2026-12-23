import Canon.Lemmas.MainEquivalence.Iwasawa.Decomposition
import Canon.Lemmas.MainEquivalence.Iwasawa.DiscSections
import Canon.Lemmas.MainEquivalence.Iwasawa.SectionReductions

/-!
# Reductions to a parabolic subgroup extend over discs

Let `P` be a parabolic subgroup of a connected reductive group `G` and `E` a torsor under `G` on the
disc of a tuple of points of a curve over a domain.  A reduction of `E` to `P` on the punctured
disc, whose torsor is the restriction of one on the disc, extends to the disc over a larger domain.

## Main results

* `MainEquivalence.exists_homAlong_disc`: the reduction on the disc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Y : Type u}
  [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] {l : Y →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]

/-- **Reductions to a parabolic subgroup extend over discs**, after an extension of the domain. -/
theorem exists_homAlong_disc (hH : IsReductive k H) (B : BorelTorus k H Y) (hl : B.IsDominant l)
    {D : Type u} [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    {x : I → ((Spec (.of D)).asOver (Spec (.of k)) ⟶ X)} {E : AffineTorsor k H (discRing x)}
    {F : AffineTorsor k (H ⧸ attractorIdeal (innerAction B.torus) l) (discRing x)}
    {U : AffineTorsor k (H ⧸ attractorIdeal (innerAction B.torus) l) (puncturedRing x)}
    (i : AffineTorsor.Hom (IsScalarTower.toAlgHom k _ _) F U)
    (ω : HomAlong (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction B.torus) l))
      (IsScalarTower.toAlgHom k _ _) E U) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
      (f : D →ₐ[k] A), Function.Injective f ∧
      ∀ {w : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
        (hw : ∀ j, w j = algHomEquivSpec f ≫ x j)
        {U' : AffineTorsor k (H ⧸ attractorIdeal (innerAction B.torus) l) (puncturedRing w)}
        (c : AffineTorsor.Hom (puncturedHom hw) U U'),
        ∃ (Q : AffineTorsor k (H ⧸ attractorIdeal (innerAction B.torus) l) (discRing w))
          (p : HomAlong (Bialgebra.Quotient.mkBialgHom _) (discHom hw) E Q)
          (q : AffineTorsor.Hom (IsScalarTower.toAlgHom k _ _) Q U'),
          q.toAlgHom.comp p.toAlgHom = c.toAlgHom.comp ω.toAlgHom := by
  obtain ⟨D₁, _, _, _, _, f₁, hf₁, h₁⟩ := exists_sections_of_isDomain E F
  have hx : ∀ j, paramTuple x f₁ j = algHomEquivSpec f₁ ≫ x j := fun _ => rfl
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h₁ hx
  let j₁ := IsScalarTower.toAlgHom k (discRing (paramTuple x f₁)) (puncturedRing (paramTuple x f₁))
  obtain ⟨u, ⟨-, hu⟩, -⟩ := i.existsUnique_algHom (j₁.comp t) (puncturedHom hx) fun b =>
    (congrArg j₁ (ht b)).trans (puncturedHom_algebraMap hx b).symm
  obtain ⟨γ, hγ, -⟩ := E.existsUnique_act_eq (j₁.comp s) (u.comp ω.toAlgHom) fun b => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ω.map_algebraMap, hs]
    exact (puncturedHom_algebraMap hx b).symm.trans (DFunLike.congr_fun hu _).symm
  obtain ⟨A, _, _, _, _, f, hf, h⟩ := exists_arc_mul_attractor_of_isDomain hH B hl γ
  refine ⟨A, _, inferInstance, _, inferInstance, f.comp f₁, hf.comp hf₁, fun {w} hw {U'} c => ?_⟩
  have hw' (j) : w j = algHomEquivSpec f ≫ paramTuple x f₁ j := by
    rw [hw, algHomEquivSpec_comp, Category.assoc]
  obtain ⟨a, q, hq, haq⟩ := h hw'
  obtain ⟨q, rfl⟩ := exists_subgroupPoints_eq _ hq
  obtain ⟨v, ⟨hv, hvb⟩, -⟩ := c.existsUnique_algHom ((puncturedHom hw').comp u) (AlgHom.id k _)
    fun b => (congrArg (puncturedHom hw') (DFunLike.congr_fun hu b)).trans
      (DFunLike.congr_fun (puncturedHom_comp hx hw' hw rfl) b)
  refine HomAlong.exists_comp_eq_of_section (ψ := discHom hw)
    (j := IsScalarTower.toAlgHom k (discRing w) (puncturedRing w))
    (ω.homComp c (χ := (puncturedHom hw).comp (IsScalarTower.toAlgHom k _ _)) fun _ => rfl)
    (puncturedHom_algebraMap hw) (E.act ((discHom hw').comp s) a) (fun b => ?_) (U'.act v q⁻¹)
    (fun b => (U'.act_algebraMap v _ b).trans (DFunLike.congr_fun hvb b)) ?_
  · rw [E.act_algebraMap, AlgHom.comp_apply, hs]
    exact DFunLike.congr_fun (discHom_comp hx hw' hw rfl) b
  · rw [HomAlong.act_comp]
    change E.act (v.comp (c.toAlgHom.comp ω.toAlgHom)) _ = _
    rw [← AlgHom.comp_assoc, hv, AlgHom.comp_assoc, ← hγ, E.comp_act, ← E.act_mul, ← haq,
      E.comp_act, map_inv]
    exact congrArg₂ E.act (AlgHom.ext fun e => puncturedHom_algebraMap hw' (s e))
      (mul_inv_cancel_right _ (subgroupPoints _ q))

end MainEquivalence
