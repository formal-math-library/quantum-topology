import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ConstantValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.CrossSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.ChainExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RatioUnits

/-!
# Units between two identifications of the ratios of a line

Two identifications of the ratios of a determinant line along Hecke modifications differ by a unit
for every run of every chain.  Where one colour acts, the chains over a valuation ring show that the
values of this unit lie in the ring, so they are constants.  Hence the units have square roots over
reduced algebras that are natural in the chain.

## Main results

* `SatakeTheory.CoarseFunctor.hasConstantValues_of_ratio_eq_smul`
* `SatakeTheory.CoarseFunctor.exists_ratioRoots`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ') {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {B : ColourChain.{u, u + 1} X (hopfGroup k H)}

include hH hχ hχ' in
/-- **The unit between two identifications has constant values** at the runs of chains with at most
one colour. -/
theorem hasConstantValues_of_ratio_eq_smul (f : CrossChain A B) (D : RootSet B.chain.operation)
    (hA : A.operation.src.points.index.card ≤ 1) {u : (B.chain.algebra)ˣ}
    (hu : ∀ z : f.LineRatio L D.before D.after rfl rfl, χ' f D z = u • χ f D z) :
    HasConstantValues k (u : B.chain.algebra) := by
  intro K _ _ _ φ
  suffices h : ∃ c, algebraMap k K c = φ u from h.imp fun _ => Eq.symm
  refine exists_algebraMap_eq_of_mem_valuationSubring fun V hV => ?_
  let _ : Algebra k V := ((algebraMap k K).codRestrict V.toSubring hV).toAlgebra
  have : IsScalarTower k V K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨B', f', h, D', hh, hD, hf, hm⟩ := exists_precomp_eq_postcomp f
    (CommAlgCat.ofHom φ : B.chain.algebra ⟶ CommAlgCat.of k K) D
  obtain ⟨i, hi⟩ := f.operation.inputsBelow_nonempty (B.node D.before).isHecke
  have : Subsingleton (Fin A.operation.src.points.index.card) := Fin.subsingleton_iff_le_one.2 hA
  let l : ULift.{u} {j // ModuleOperation.Reaches A.operation i j} → Fin A.operation.tgt.size :=
    fun j => j.down
  have hl : IsStep l := ⟨i, Set.eq_singleton_iff_unique_mem.2
    ⟨f.operation.inputsBelow_subset hi, fun _ _ => Subsingleton.elim _ _⟩, fun j =>
      ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, fun ⟨j', e⟩ => e ▸ j'.down.2⟩⟩
  let _ : Fintype (ULift.{u} {j // ModuleOperation.Reaches A.operation i j}) := .ofFinite _
  let b : (curveFibre X (hopfGroup k H) A.operation).obj :=
    ⟨GlobalChain.push A (𝟙 A.operation) (f.map ≫ CommAlgCat.ofHom φ), rfl⟩
  obtain ⟨a, g, hg⟩ := exists_chain_over_valuationRing V hH hl
    (fun _ _ e => ULift.ext _ _ (Subtype.ext e)) b rfl
  obtain ⟨B₁, f₁, h₁, hh₁, hz⟩ := exists_postcomp_eq_precomp g.1 f'
  obtain ⟨u₁, hu₁, -⟩ := existsUnique_ratio_eq_smul hH hχ hχ' f₁ (RootSet.comap _ D')
  have e₁ := ratio_eq_smul_of_square hH hχ hχ' hh₁ (RootSet.isComap_comap _ D') hu₁
  have e₂ := ratio_eq_smul_of_square hH hχ hχ' hh hD hu
  let w₁ : (B'.chain.algebra)ˣ :=
    Units.map (ChainPoint.Hom.map (ColourChain.Hom.chain h₁)).hom.toRingHom.toMonoidHom u₁
  let w₂ : (B'.chain.algebra)ˣ :=
    Units.map (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom.toRingHom.toMonoidHom u
  have e : w₂ = w₁ := (existsUnique_ratio_eq_smul hH hχ hχ' f' D').unique e₂ e₁
  obtain ⟨y, hy⟩ := hz u₁
  obtain ⟨v, hv⟩ := hg y
  have e₃ : φ u = (GlobalChain.Hom.map g.1).hom y := hf ((DFunLike.congr_fun
    (congrArg CommAlgCat.Hom.hom hm) (u : B.chain.algebra)).symm.trans
      ((congrArg Units.val e).trans hy))
  exact (e₃.trans hv) ▸ v.2

include hH hχ hχ' in
/-- The units between two identifications have natural square roots over reduced algebras at the
runs of chains with at most one colour. -/
theorem exists_ratioRoots :
    ∃ w : ∀ (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
      (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (_ : CrossChain A B)
      (_ : RootSet B.chain.operation), (B.chain.algebra)ˣ,
    (∀ (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
      (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (f : CrossChain A B)
      (D : RootSet B.chain.operation), A.operation.src.points.index.card ≤ 1 →
      IsReduced B.chain.algebra → ∀ a : f.LineRatio L D.before D.after rfl rfl,
        χ' f D a = (w A B f D * w A B f D) • χ f D a) ∧
    ∀ {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {f : CrossChain A B} {f' : CrossChain A' B'}
      {a : A ⟶ A'} {h : B ⟶ B'} (_ : f.postcomp h = f'.precomp a) {D : RootSet B.chain.operation}
      {D' : RootSet B'.chain.operation}
      (_ : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D'),
      A.operation.src.points.index.card ≤ 1 → A'.operation.src.points.index.card ≤ 1 →
      IsReduced B.chain.algebra → IsReduced B'.chain.algebra →
        (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (w A B f D : B.chain.algebra) =
          w A' B' f' D' := by
  classical
  obtain ⟨r, hr⟩ := exists_naturalRoot k
  choose v hv using fun (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
    (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (f : CrossChain A B)
      (D : RootSet B.chain.operation) => existsUnique_ratio_eq_smul hH hχ hχ' f D
  have hc (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
      (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (f : CrossChain A B)
      (D : RootSet B.chain.operation) (hA : A.operation.src.points.index.card ≤ 1) :
      HasConstantValues k (v A B f D : B.chain.algebra) :=
    hasConstantValues_of_ratio_eq_smul hH hχ hχ' f D hA (hv A B f D).1
  have hw (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
      (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (f : CrossChain A B)
      (D : RootSet B.chain.operation) : ∃ w : (B.chain.algebra)ˣ,
        A.operation.src.points.index.card ≤ 1 → IsReduced B.chain.algebra →
          (w : B.chain.algebra) = r B.chain.algebra (v A B f D) := by
    by_cases h : A.operation.src.points.index.card ≤ 1 ∧ IsReduced B.chain.algebra
    · have := h.2
      have h₁ := (hr B.chain.algebra _ (hc A B f D h.1)).1
      exact ⟨(isUnit_of_mul_isUnit_left (h₁ ▸ (v A B f D).isUnit)).unit, fun _ _ => rfl⟩
    · exact ⟨1, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose w hw using hw
  refine ⟨w, fun A B f D hA _ a => ?_, fun {A A' B B' f f' a h} e {D D'} hD hA hA' _ _ => ?_⟩
  · have h₁ : v A B f D = w A B f D * w A B f D := Units.ext (by
      rw [Units.val_mul, hw A B f D hA ‹_›, (hr _ _ (hc A B f D hA)).1])
    exact h₁ ▸ (hv A B f D).1 a
  · rw [hw A B f D hA ‹_›, hw A' B' f' D' hA' ‹_›]
    refine ((hr _ _ (hc A B f D hA)).2 _ _).trans (congrArg (r B'.chain.algebra) ?_)
    let v' : (B'.chain.algebra)ˣ := Units.map
      (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom.toRingHom.toMonoidHom (v A B f D)
    exact congrArg Units.val ((hv A' B' f' D').2 v'
      (ratio_eq_smul_of_square hH hχ hχ' e hD (hv A B f D).1))

end SatakeTheory.CoarseFunctor

end
