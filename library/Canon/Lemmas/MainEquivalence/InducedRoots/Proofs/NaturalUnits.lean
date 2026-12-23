import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.MainEquivalence.InducedRoots.DominatedValuations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ConstantValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.ChainExtension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts

/-!
# Natural units on chains at one point

Consider a property of chains on discs that is kept under maps and that every chain has after smooth
maps.  A chain on the curve over the fractions of a valuation ring by which one colour acts comes
from a chain over the ring.  So units on the restrictions to discs with the property that are
natural in the chain have constant values, and over reduced algebras they have natural square roots.

## Main results

* `SatakeTheory.MainEquivalence.hasConstantValues_of_natural`
* `SatakeTheory.MainEquivalence.exists_natural_root`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
  SatakeTheory.ModuleFibre
open InfinityCat (Operation)
open LanglandsStatement.FactorisationOperation (colour)
open SatakeTheory.OneLabel (HoldsSmoothLocally chainsOver)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  (hP : ∀ {b : ChainPoint.{u, u + 1} X (hopfGroup k H)}, P b →
    (colour b.operation).isHecke = true ∧
      HoldsSmoothLocally (X := chainsOver k H X b.operation) fun b' => P b'.1)
  (hP' : ∀ {b b' : ChainPoint.{u, u + 1} X (hopfGroup k H)}, (b ⟶ b') →
    b'.operation = b.operation → P b → P b')
  {v : ∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)}, CrossChain A B →
      A.operation.src.points.index.card ≤ 1 → P B.chain → (B.chain.algebra)ˣ}
  (hv : ∀ {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {f : CrossChain A B} {f' : CrossChain A' B'}
    {a : A ⟶ A'} {h : B ⟶ B'}, f.postcomp h = f'.precomp a → ∀ hA hA' hB hB',
      (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (v f hA hB : B.chain.algebra) =
        v f' hA' hB')

include hH hP hP' hv in
/-- **Natural units have constant values** at chains with at most one label. -/
theorem hasConstantValues_of_natural {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (f : CrossChain A B)
    (hA : A.operation.src.points.index.card ≤ 1) (hB : P B.chain) :
    HasConstantValues k (v f hA hB : B.chain.algebra) := by
  intro K _ _ _ φ
  suffices h : ∃ c, algebraMap k K c = φ (v f hA hB) from h.imp fun _ => Eq.symm
  refine exists_algebraMap_eq_of_mem_valuationSubring fun V hV => ?_
  let _ : Algebra k V := ((algebraMap k K).codRestrict V.toSubring hV).toAlgebra
  have : IsScalarTower k V K := .of_algebraMap_eq fun _ => rfl
  -- the chain over the field comes from one over the ring
  obtain ⟨i, hi⟩ := f.operation.inputsBelow_nonempty (B.node (topNode (hP hB).1)).isHecke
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
  have hg' (z : a.1.algebra) : (GlobalChain.Hom.map g.1).hom z ∈ V :=
    (hg z).elim fun y e => e ▸ y.2
  let θ : a.1.algebra ⟶ CommAlgCat.of k V := CommAlgCat.ofHom
    { (GlobalChain.Hom.map g.1).hom.toRingHom.codRestrict V.toSubring hg' with
      commutes' := fun c => Subtype.ext ((GlobalChain.Hom.map g.1).hom.commutes c) }
  let ι : CommAlgCat.of k V ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k V K)
  let a' : GlobalChain.{u, u + 1} X (hopfGroup k H) := GlobalChain.push a.1 (𝟙 _) θ
  let ω : a.1.operation ⟶ b.1.operation := GlobalChain.Hom.operation g.1
  obtain ⟨g', ⟨hg'o, hg'm, -⟩, -⟩ := GlobalChain.existsUnique_factor
    (GlobalChain.toPush a.1 (𝟙 _) θ) g.1 ω ι (Category.id_comp ω) rfl
  have ha' : a'.operation.src.points.index.card ≤ 1 :=
    (congrArg (fun t : ModuleOperation => t.src.points.index.card) a.2).trans_le hA
  -- smooth locally its restriction to discs has the property
  let o : CrossMap a'.operation B.operation := f.operation.precomp ω
  let f₁ := CrossChain.toRestrict a' o (𝟙 _)
  let B₁ := CrossChain.restrictChain a' o (𝟙 _)
  obtain ⟨y, m, hy, hm, q, hq⟩ := (hP hB).2 ⟨B₁.chain, B.operation_eq.symm⟩
    (IsLocalRing.closedPoint V)
  let B₂ : ColourChain.{u, u + 1} X (hopfGroup k H) :=
    ⟨B.operation, y.1, (show y.1.operation = B.chain.operation from y.2).trans B.operation_eq⟩
  let h₁ : B₁ ⟶ B₂ := ⟨𝟙 _, m.1, by
    rw [show ChainPoint.Hom.operation m.1 = _ from chainFibre_hom_operation m]
    refine (eqToHom_trans_assoc _ _ _).trans ((eqToHom_trans _ _).trans ?_)
    exact (ColourOperation.toFactorisation.map_id B.operation).symm⟩
  let f₂ := f₁.postcomp h₁
  -- both chains have the same image over a field with a larger valuation ring
  obtain ⟨K', _, j, ψ, V', hψ, hψV, hV'⟩ := V.exists_comap_le_of_flat
    (g := (ChainPoint.Hom.map m.1).hom.toRingHom) hm.flat q hq
  let _ : Algebra k K' := (j.comp (algebraMap k K)).toAlgebra
  let j' : CommAlgCat.of k K ⟶ CommAlgCat.of k K' :=
    CommAlgCat.ofHom { j with commutes' := fun _ => rfl }
  let ψ' : B₂.chain.algebra ⟶ CommAlgCat.of k K' := CommAlgCat.ofHom
    { ψ with
      commutes' := fun c => (congrArg ψ ((ChainPoint.Hom.map m.1).hom.commutes c).symm).trans
        (hψ (algebraMap k V c)) }
  let A' : GlobalChain.{u, u + 1} X (hopfGroup k H) := GlobalChain.push b.1 (𝟙 A.operation) j'
  let a₁ : b.1 ⟶ A' := GlobalChain.toPush b.1 (𝟙 A.operation) j'
  let a₀ : A ⟶ b.1 := GlobalChain.toPush A (𝟙 A.operation) (f.map ≫ CommAlgCat.ofHom φ)
  let a₂ : a' ⟶ b.1 := g'
  let f' := CrossChain.toRestrict A' f.operation (𝟙 _)
  obtain ⟨h, ⟨ho, hh, hc⟩, -⟩ := CrossChain.existsUnique_factor
    (C := CrossChain.restrictChain A' f.operation (𝟙 _)) (𝟙 B.operation) f
    (f'.precomp (a₀ ≫ a₁)) (CommAlgCat.ofHom φ ≫ j')
    ((Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) f.operation).trans
      ((congrArg f.operation.precomp (Category.comp_id (𝟙 A.operation))).trans
        (Category.id_comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) f.operation)).symm)
    ((Category.assoc _ _ _).symm.trans (Category.comp_id _).symm)
  obtain ⟨h₂, ⟨ho₂, hh₂, hc₂⟩, -⟩ := CrossChain.existsUnique_factor
    (B := B₂) (C := CrossChain.restrictChain A' f.operation (𝟙 _)) (𝟙 B.operation) f₂
    (f'.precomp (a₂ ≫ a₁)) ψ'
    ((Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _).trans
      ((Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) o).trans
        (congrArg f.operation.precomp ((Category.comp_id _).trans hg'o)).symm))
    (CommAlgCat.hom_ext (AlgHom.ext fun x => (hψ x).trans (congrArg j
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hg'm) x).symm)))
  have hB' := hP' (ColourChain.Hom.chain h) B.operation_eq.symm hB
  have e := (hv hc hA hA hB hB').trans (hv hc₂ ha' hA hy hB').symm
  refine hV' ?_
  have e₂ : j (φ (v f hA hB)) = ψ (v f₂ ha' hy) :=
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hh) (v f hA hB : B.chain.algebra)).symm.trans
      (e.trans (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hh₂)
        (v f₂ ha' hy : B₂.chain.algebra)))
  exact (congrArg (· ∈ V') e₂).mpr (hψV _)

include hH hP hP' hv in
/-- **Natural units have natural square roots** over reduced algebras. -/
theorem exists_natural_root :
    ∃ w : ∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H)}, CrossChain A B →
        A.operation.src.points.index.card ≤ 1 → P B.chain →
          IsReduced B.chain.algebra → (B.chain.algebra)ˣ,
    (∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (f : CrossChain A B) hA hB hR,
        w f hA hB hR * w f hA hB hR = v f hA hB) ∧
    ∀ {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {f : CrossChain A B} {f' : CrossChain A' B'}
      {a : A ⟶ A'} {h : B ⟶ B'}, f.postcomp h = f'.precomp a → ∀ hA hA' hB hB' hR hR',
        (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (w f hA hB hR : B.chain.algebra) =
          w f' hA' hB' hR' := by
  obtain ⟨r, hr⟩ := exists_naturalRoot k
  have key {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (f : CrossChain A B) hA hB
      (hR : IsReduced B.chain.algebra) :=
    hr B.chain.algebra _ (hasConstantValues_of_natural hH hP hP' hv f hA hB)
  refine ⟨fun f hA hB hR => (isUnit_of_mul_isUnit_left
    ((key f hA hB hR).1 ▸ (v f hA hB).isUnit)).unit, fun f hA hB hR => Units.ext (key f hA hB hR).1,
      fun e hA hA' hB hB' hR hR' => ?_⟩
  exact ((key _ hA hB hR).2 _ _).trans (congrArg (r _) (hv e hA hA' hB hB'))

end SatakeTheory.MainEquivalence

end
