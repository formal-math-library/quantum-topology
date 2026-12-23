import Canon.Lemmas.MainEquivalence.Hecke.RelativeClasses
import Canon.Lemmas.MainEquivalence.Push.BundlesWithPush
import Canon.Lemmas.MainEquivalence.Push.NormalisedFrames
import Canon.Lemmas.MainEquivalence.Push.OffTypes
import Canon.Lemmas.SatakeTheory.PointWindow.LevelClass

/-!
# A bundle with a push as a modification of its base changes

Let `E` be a bundle over `A` with a given push over `A₀`. Its base change along an endomorphism of
`A` over `A₀` has the same push. So `E` is a modification of the base change at the zeros of the
section. If the loops of `E` at these points become trivial after the base change, then they are
the loops of this modification.

## Main results

* `MainEquivalence.TypePush.exists_hom_of_map`: base changes of bundles of a type.
* `MainEquivalence.TypePush.exists_modification_baseChange`: the modification.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.OpenWindow HopfAlgebra.BorelTorus
open AlgebraicGeometry.SchemeTorsor (MapOver)
open KaehlerDifferential
open LaurentSeries (mapCoeffAlgHom)

namespace MainEquivalence.TypePush

section

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}

/-- Bundles of a type have base changes along maps of the algebra. -/
theorem exists_hom_of_map (E : BundlesOfType X π V) {A : CommAlgCat.{u} k}
    (f : E.right.algebra ⟶ A) : ∃ (S : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A)))
      (v : V ⟶ (inducedFunctor X π).obj ⟨A, S⟩) (m : E ⟶ StructuredArrow.mk v), m.right.map = f :=
  let q : E.right ⟶ ⟨A, E.right.torsor.pullback (X ◁ (algSpec (.of k)).map f.op)⟩ :=
    ⟨f, .ofPullback _ _⟩
  ⟨_, E.hom ≫ (inducedFunctor X π).map q, StructuredArrow.homMk q rfl, rfl⟩

variable [IsSeparated X.hom]

/-- The base change of a bundle with a push is the inverse image of the modification. -/
theorem exists_isOffMap_of_baseChange {E E' : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
    {p : t.Push c E E₀} {p' : t.Push c E' E₀} {m : E ⟶ E'} (hm : p.baseChange m = p') {I : Type u}
    [Fintype I] {y : I → (testScheme E₀.right.algebra ⟶ X)}
    {a : MapOver (graphsComplementι (paramTuple y p.base.hom))
      (E₀.right.torsor.pullback (offToBase y p.base.hom)) E.right.torsor}
    (ha : p.map.IsOffMap _ a) {g : E.right.algebra →ₐ[k] E'.right.algebra}
    (e : m.right.map.hom = g) (hg : g.comp p.base.hom = p'.base.hom) :
    ∃ a' : MapOver (graphsComplementι (paramTuple y p'.base.hom))
        (E₀.right.torsor.pullback (offToBase y p'.base.hom)) E'.right.torsor,
      p'.map.IsOffMap _ a' ∧
        a'.hom ≫ m.right.torsor.hom = (offMap y E₀.right.torsor hg).hom ≫ a.hom := by
  subst e
  exact ha.exists_of_pairs (e := m.right.torsor) (l := t.lineMap m) (t.lineMap_hom_toFun m)
    (congrArg (fun p => p.map.hom) hm) (complementMap_ι _ hg) (o := offMap y E₀.right.torsor hg)
    (offMap_hom_fst (x := y) (P := E₀.right.torsor) hg)

end

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FinitePresentation k B]
  {π : hopfGroup k B ⟶ P.torusGroup} [IsMonHom π] {c : Contraction (hopfGroup k B)}
  {c' : Contraction P.torusGroup} {V V₀ : BunPoint X P.torusGroup}

/-- **A bundle with a push as a modification of a base change.** -/
theorem exists_modification_baseChange {w : TorusFrame F} {η : b.support → Ω[w.curve.A₁⁄k]}
    {v : constantType F ⟶ V} {t : TypePush c' V V₀} [IsIso t.base] (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' π) {ν : B →ₐc[k] AddMonoidAlgebra k ℤ} (hν : c.cocharacter = groupMap ν)
    {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀} {p : t.Push c E E₀} {I : Type u}
    [Fintype I] {G : I → FramedPoint E₀.right} (hG : AreApart fun i => (G i).point) {n : I → ℕ}
    (hw : ∀ i, t.IsNormalisedAt w η v (G i) (n i))
    (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)).HasZeros
      fun i : Σ i, Fin (n i) => (G i.1).point)
    {a : MapOver (graphsComplementι (paramTuple (fun i => (G i).point) p.base.hom))
      (E₀.right.torsor.pullback (offToBase _ p.base.hom)) E.right.torsor}
    (ha : p.map.IsOffMap _ a) {g : I → LoopGroup k B E.right.algebra}
    (hg : ∀ i, (G i).HasClass (⟨p.base.hom, E.right.torsor, a⟩ :
      Modification _ (fun i => (G i).point) E₀.right.torsor) (loopTorsorClass k B _
        (constantLoop k B _ (AffineGrassmannian.tPow k B ν ^ n i) * g i)))
    {f : E.right.algebra ⟶ E.right.algebra} (hf : p.base ≫ f = p.base)
    (hgf : ∀ i, pointsMap k B (mapCoeffAlgHom f.hom) (g i) = 1) :
    ∃ (E' : BundlesOfType X π V) (m : E ⟶ E') (l : E'.right.algebra ⟶ E.right.algebra)
      (G' : I → FramedPoint E'.right)
      (a' : MapOver (graphsComplementι (paramTuple (fun i => (G' i).point) l.hom))
        (E'.right.torsor.pullback (offToBase _ l.hom)) E.right.torsor),
      m.right.map ≫ l = f ∧ AreApart (fun i => (G' i).point) ∧
      (∀ i, w.IsNormalised η
        ((G' i).seriesFrame ≫ E'.toType ≫ v.torsor.hom ≫ F.pullbackFst _)) ∧
      a'.hom ≫ E.toType = E'.right.torsor.pullbackFst _ ≫ E'.toType ∧
      ∀ i, (G' i).HasClass (⟨l.hom, E.right.torsor, a'⟩ :
        Modification _ (fun i => (G' i).point) E'.right.torsor) (loopTorsorClass k B _ (g i)) := by
  obtain ⟨S, v', m, rfl⟩ := exists_hom_of_map E f
  obtain ⟨p', hp'⟩ : ∃ p', p.baseChange m = p' := ⟨_, rfl⟩
  have hb : p'.base = p.base := hp' ▸ hf
  obtain ⟨a', ha', h'⟩ := exists_isOffMap_of_baseChange hp' ha rfl
    (congrArg (·.hom) (hf.trans hb.symm))
  obtain ⟨φ, hφ, μ, hμ⟩ := p
  obtain ⟨φ', hφ', μ', hμ'⟩ := p'
  obtain rfl : φ' = φ := hb
  let A := E.right.algebra
  let y (i : I) := (G i).point
  let M : Modification A y E₀.right.torsor := ⟨φ'.hom, E.right.torsor, a⟩
  let M' : Modification A y E₀.right.torsor := ⟨φ'.hom, S, a'⟩
  have hM (i : I) : (G i).HasClass M' (loopTorsorClass k B _
      (constantLoop k B _ (AffineGrassmannian.tPow k B ν ^ n i))) := by
    have h := (hg i).map_of_map (M' := M') (congrArg (·.hom) hf) m.right.torsor h'
    rw [OneLabel.map_loopTorsorClass, map_mul, hgf, mul_one] at h
    exact (congrArg (fun g => (G i).HasClass M' (loopTorsorClass k B _ g))
      (map_constantLoop k B m.right.map _)).mp h
  choose τ hτ using fun i => FramedPoint.hasClass_loopTorsorClass_iff_isMoved.1 (hM i)
  obtain ⟨o, ho, q, hq, hq'⟩ := Modification.exists_relative_eq (M := M') a (AlgHom.id_comp _)
  refine ⟨StructuredArrow.mk v', m, 𝟙 A, fun i => (G i).atSource M' (τ i), o, ?_, ?_, ?_, ?_, ?_⟩
  · exact Category.comp_id _
  · exact hG.map φ'
  · exact fun i => (hw i).isNormalised_atSource hc' ha' hν (hτ i)
  · have e : (StructuredArrow.mk v').hom.map = E.hom.map :=
      (cancel_epi t.base).1 (hφ'.symm.trans hφ)
    have h := Push.comp_toType_eq hc' hc ha' ha
      (exists_units_push (F := G) (φ := φ'.hom) hz hφ') (y₁ := q) (y₂ := q) rfl (by rw [e]; rfl)
    exact (congrArg (· ≫ E.toType) hq').trans ((Category.assoc _ _ _).trans (h.symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hq))))
  · intro i
    have h := ((hτ i).hasClass_relative_iff (M' := M) (AlgHom.id_comp _)).2 (hg i)
    rwa [inv_mul_cancel_left, ho] at h

end MainEquivalence.TypePush

end
