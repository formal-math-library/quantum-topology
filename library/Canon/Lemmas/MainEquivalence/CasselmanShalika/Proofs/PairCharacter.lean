import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitModifications
import Canon.Lemmas.MainEquivalence.Chart.FramesThroughPoints
import Canon.Lemmas.MainEquivalence.Chart.Proofs.CharacterDifferentials
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFunction
import Canon.Lemmas.MainEquivalence.Push.NormalisedPoints
import Canon.Lemmas.MainEquivalence.Zeros.SmoothZeros

/-!
# The character of `Bun_N` on the bundles with a given push

Let `E` be a bundle for the Borel subgroup and `s` a section of a line with zeros at points of the
curve apart from each other. The bundles with the push `E` along `s` are modifications of `E` at
these points, and over the affine spaces of the Whittaker orbits there are such bundles with the
universal loops. For suitable frames of `E` at the points, the character of `Bun_N` takes a value on
them that is a constant plus the sum of the residue characters of the orbits.

## Main results

* `LanglandsStatement.exists_torusFrame_preimage_ne_bot`: frames whose second chart meets moving
  points.
* `LanglandsStatement.IsRootCharacter.exists_differentials_map`: the character of a
  modification.
* `LanglandsStatement.IsRootCharacter.exists_framedPoints`: **the character on the bundles with
  a given push.**
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra
open SatakeTheory.MainEquivalence HopfAlgebra.BorelTorus
open AlgebraicGeometry.SchemeTorsor (MapOver)
open TensorProduct KaehlerDifferential
open LaurentSeries (mapCoeffAlgHom)

namespace MainEquivalence

/-- A polynomial ring has a retraction to its coefficients that takes the variables to zero. -/
theorem exists_retraction_mvPolynomial {k : Type u} [CommRing k] {S B : CommAlgCat.{u} k}
    {σ : Type u} (e : CommAlgCat.of k (MvPolynomial σ S) ≅ B) {q : S ⟶ B}
    (hq : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ e.hom = q) :
    ∃ f : B ⟶ B, q ≫ f = q ∧ (∀ i, f.hom (e.hom (MvPolynomial.X i)) = 0) ∧
      ∀ b, ∃ s, f.hom b = e.hom (MvPolynomial.C s) := by
  subst hq
  let ε : CommAlgCat.of k (MvPolynomial σ S) ⟶ S :=
    CommAlgCat.ofHom ((MvPolynomial.aeval (R := S) fun _ => 0).restrictScalars k)
  have h : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S (MvPolynomial σ S)) ≫ ε = 𝟙 S :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => MvPolynomial.aeval_C _ a)
  refine ⟨e.inv ≫ ε ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ e.hom, ?_, fun i => ?_,
    fun b => ⟨ε (e.inv b), rfl⟩⟩
  · rw [Category.assoc, e.hom_inv_id_assoc, reassoc_of% h]
    exact Category.id_comp _
  · have h₁ : ε (e.inv (e.hom (MvPolynomial.X i))) = 0 :=
      (congrArg ε congr($(e.hom_inv_id).hom (MvPolynomial.X i))).trans (MvPolynomial.aeval_X _ i)
    exact (congrArg (fun s => e.hom (MvPolynomial.C s)) h₁).trans (by simp)

section Types

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]

/-- The map to the type after a change of the type. -/
theorem BundlesOfType.toType_map {V V' : BunPoint X M} (v : V ⟶ V') (E : BundlesOfType X π V') :
    BundlesOfType.toType ((StructuredArrow.map v).obj E) = E.toType ≫ v.torsor.hom :=
  (Category.assoc _ _ _).symm

/-- The zeros of the section after a base change of a bundle of type `V₀`. -/
theorem TypePush.hasZeros_of_hom [IsSeparated X.hom] {V V₀ : BunPoint X M} {c : Contraction M}
    {t : TypePush c V V₀} [IsIso t.base] {E E' : BundlesOfType X π V₀} (m : E ⟶ E') {I : Type*}
    [Fintype I] {y : I → (testScheme E.right.algebra ⟶ X)}
    (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros y) :
    (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E'.hom.map).op)).HasZeros
      fun i => testHom m.right.map ≫ y i := by
  have h : (inv t.base ≫ E.hom.map) ≫ m.right.map = inv t.base ≫ E'.hom.map :=
    (Category.assoc _ _ _).trans (congrArg (inv t.base ≫ ·)
      (congrArg (fun n => n.map) (StructuredArrow.w m)))
  exact (hz.pullback (testHom m.right.map)).of_mapOver
    ((whiskerLeft_algSpec_comp X _ _).trans (by rw [h]))
    ((MapOver.ofPullback _ (X ◁ testHom m.right.map)).comp (.ofPullback _ _))
    (.ofPullback _ _) (Category.assoc _ _ _) rfl

end Types

end MainEquivalence

open MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Torus bundles have frames whose second chart meets given moving points. -/
theorem exists_torusFrame_preimage_ne_bot {P : BorelTorus k H Λ} (F : SchemeTorsor P.torusGroup X)
    {R : CommAlgCat.{u} k} [Algebra.FiniteType k R] [Nontrivial R] {J : Type*} [Finite J]
    (y : J → (testScheme R ⟶ X)) : ∃ w : TorusFrame F, ∀ j, (y j).left ⁻¹ᵁ w.cover.U₁ ≠ ⊥ := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let p : (testScheme R).left := (⟨m, hm.isPrime⟩ : PrimeSpectrum R)
  have hp : IsClosed {p} := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨w, hw⟩ := exists_torusFrame_subset F (Set.finite_range fun j => (y j).left p) (by
    rintro _ ⟨j, rfl⟩
    have : LocallyOfFiniteType ((y j).left ≫ X.hom) := by
      rw [Over.w]
      exact inferInstanceAs (LocallyOfFiniteType ((Spec (.of R)).asOver (Spec (.of k))).hom)
    have := locallyOfFiniteType_of_comp (y j).left X.hom
    exact (y j).left.closePoints_subset_preimage_closedPoints hp)
  refine ⟨w, fun j h => ?_⟩
  have : p ∈ (y j).left ⁻¹ᵁ w.cover.U₁ := hw ⟨j, rfl⟩
  rw [h] at this
  exact this

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {ι : Type u}
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base} {P : Pinning k H Λ} (hD : D.torus = P.torus)
  (hb : P.HasBasedRootDatum D.P b) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
  {V V₀ : BunPoint X P.toBorelTorus.torusGroup} (v : constantType F ⟶ V)

namespace IsRootCharacter

variable {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  (hχ : IsRootCharacter P F χ)

include hG hD hb hlpos hθω hF hχ

/-- **The character of a modification** changes by the sum of the residues of its loops. -/
theorem exists_differentials_map [Algebra.FiniteType k H] (w : TorusFrame F) :
    ∃ η : b.support → Ω[w.curve.A₁⁄k], (∀ i, Submodule.span w.curve.A₁ {η i} = ⊤) ∧
      ∀ {J : Type u} [Fintype J] {E E' : BundlesOfType X (groupMap r) V}
        [Algebra.FiniteType k E'.right.algebra] [_root_.IsReduced E'.right.algebra]
        (G : J → SatakeTheory.MainEquivalence.FramedPoint E.right) (_ : AreApart fun j => (G j).point)
        (_ : ∀ j, w.IsNormalised η
          ((G j).seriesFrame ≫ E.toType ≫ v.torsor.hom ≫ F.pullbackFst _))
        (f : E.right.algebra →ₐ[k] E'.right.algebra)
        (a : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) f))
          (E.right.torsor.pullback (offToBase _ f)) E'.right.torsor)
        (_ : a.hom ≫ E'.toType = E.right.torsor.pullbackFst _ ≫ E.toType)
        {x : J → ι → LaurentSeries E'.right.algebra}
        {g : J → LoopGroup k (H ⧸ P.borel) E'.right.algebra}
        (_ : ∀ j, subgroupPoints P.borel (g j) = (D.lpos.map fun i => D.x i (x j i)).prod)
        (_ : ∀ j, (G j).HasClass (⟨f, E'.right.torsor, a⟩ : Modification _ _ E.right.torsor)
          (loopTorsorClass k (H ⧸ P.borel) _ (g j))),
        lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj E')) =
          f (lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj E))) +
            ∑ j, ∑ i : b.support, (x j i).coeff (-1) := by
  obtain ⟨η, hη, key⟩ := hχ.exists_differentials hG hθω hF hD hb hlpos hinj hr w
  refine ⟨η, hη, fun {J _ E E' i₁ i₂} G hG hn f a ha x g hg hM => ?_⟩
  have : Algebra.FiniteType k ((StructuredArrow.map v).obj E').right.algebra := i₁
  have : _root_.IsReduced ((StructuredArrow.map v).obj E').right.algebra := i₂
  have e (E : BundlesOfType X (groupMap r) V) :
      BundlesOfType.toType ((StructuredArrow.map v).obj E) ≫ F.pullbackFst _ =
        E.toType ≫ v.torsor.hom ≫ F.pullbackFst _ :=
    (congrArg (· ≫ F.pullbackFst _) (BundlesOfType.toType_map v E)).trans (Category.assoc _ _ _)
  refine key (E := (StructuredArrow.map v).obj E) (E' := (StructuredArrow.map v).obj E') G hG
    (fun j => ?_) f a ?_ hg hM
  · rw [e]
    exact hn j
  · rw [e, e]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ha)).trans (Category.assoc _ _ _)

/-- **The character on the bundles with a given push**, for suitable framed points, is a constant
plus the sum of the residue characters of the Whittaker orbits. -/
theorem exists_framedPoints [Algebra.Smooth k H] [Finite ι] [D.P.IsReduced]
    (R : RootDecomposition P.toBorelTorus.torus D.P) {c : Contraction P.toBorelTorus.borelGroup}
    {c' : Contraction P.toBorelTorus.torusGroup} (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap r)) {ν : Λ →+ ℤ}
    (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
      P.toBorelTorus.torusRestriction)) (t : TypePush c' V V₀) [IsIso t.base]
    (E : BundlesOfType X (groupMap r) V₀) [Algebra.FiniteType k E.right.algebra]
    [IsDomain E.right.algebra] {J : Type u} [Fintype J] {y : J → (testScheme E.right.algebra ⟶ X)}
    (hy : AreApart y) {n : J → ℕ}
    (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E.hom.map).op)).HasZeros
      fun i : Σ j, Fin (n j) => y i.1) :
    ∃ (E' : BundlesOfType X (groupMap r) V₀) (m : E ⟶ E')
      (G : J → SatakeTheory.MainEquivalence.FramedPoint E'.right),
      Algebra.Smooth k E'.right.algebra ∧ IsDomain E'.right.algebra ∧
      Function.Injective m.right.map.hom ∧ (∀ j, (G j).point = testHom m.right.map ≫ y j) ∧
      (∀ j, (G j).HasOrder (H := H ⧸ P.borel) (AlgHom.id k _) (t.sec.pullback
        (X ◁ (algSpec (.of k)).map (inv t.base ≫ E'.hom.map).op)) (n j)) ∧
      ∀ (z : (t.pushes c E').Elements)
        (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (fun i => D.P.root' i (n j • ν))
          (0 : Λ →+ ℤ)) E'.right.algebra) ≅ z.1.right.algebra)
        (a : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) z.2.base.hom))
          (E'.right.torsor.pullback (offToBase _ z.2.base.hom)) z.1.right.torsor),
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k E'.right.algebra _) ≫ e.hom = z.2.base →
        z.2.map.IsOffMap _ a →
        (∀ j, ((G j).induced P.toBorelTorus.borelInclusion).HasClass
          ((⟨z.2.base.hom, z.1.right.torsor, a⟩ : Modification _ (fun j => (G j).point)
            E'.right.torsor).induced P.toBorelTorus.borelInclusion)
          (loopTorsorClass k H _ (constantLoop k H _ (P.toBorelTorus.loopPoint (n j • ν)) *
            pointsMap k H (mapCoeffAlgHom (e.hom.hom.comp
              ((MvPolynomial.rename (Sigma.mk j)).restrictScalars k)))
                (D.orbitLoop b (fun i => D.P.root' i (n j • ν)) 0 E'.right.algebra)))) →
        ∃ φ : E'.right.algebra,
          lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj z.1)) =
            e.hom (.C φ + ∑ j, MvPolynomial.rename (Sigma.mk j)
              (D.residueCharacter b (fun i => D.P.root' i (n j • ν)) 0 E'.right.algebra)) := by
  refine (exists_torusFrame_preimage_ne_bot F y).elim fun w hw =>
    (hχ.exists_differentials_map hG hD hb hlpos hθω hF hinj hr v w).elim fun η h => h.elim
      fun hη key => (t.exists_isNormalisedAt hG hr v hη hy hw hz).elim fun E' h => h.elim
        fun m h => h.elim fun G h => ?_
  obtain ⟨hS, hS', hm, hG'⟩ := h
  have hG₁ : AreApart fun j => (G j).point := by
    rw [funext fun j => (hG' j).1]
    exact hy.map m.right.map
  have hz' : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E'.hom.map).op)).HasZeros
      fun i : Σ j, Fin (n j) => (G i.1).point := by
    rw [funext fun i : Σ j, Fin (n j) => (hG' i.1).1]
    exact TypePush.hasZeros_of_hom m hz
  refine ⟨E', m, G, hS, hS', hm, fun j => (hG' j).1, fun j => (hG' j).2.hasOrder,
    fun z e a he ha hM => (exists_retraction_mvPolynomial e he).elim fun f hf => ?_⟩
  have hf' (j) (i) : f.hom (e.hom.hom.comp ((MvPolynomial.rename (R := E'.right.algebra)
      (Sigma.mk j)).restrictScalars k) (MvPolynomial.X i)) = 0 :=
    (congrArg (fun x => f.hom (e.hom x)) (MvPolynomial.rename_X _ i)).trans (hf.2.1 ⟨j, i⟩)
  refine (exists_modification_orbitLoop hG R hD hb hlpos hr hc' hc hcν hG₁ (fun j => (hG' j).2) hz'
    @ha hM hf.1 hf').elim fun E₁ h => h.elim fun m₁ h => h.elim fun l h => h.elim fun G₁ h => h.elim
      fun a₁ h => h.elim fun x h => h.elim fun g h => ?_
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  have : Algebra.FiniteType k z.1.right.algebra :=
    .of_surjective e.hom.hom fun b => ⟨e.inv b, congr($(e.inv_hom_id).hom b)⟩
  have : _root_.IsReduced z.1.right.algebra :=
    isReduced_of_injective e.inv.hom fun b c h => by simpa using congrArg e.hom h
  refine (hf.2.2 (lineValue χ ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map v).obj
    z.1)))).elim fun s hs => ⟨s, (key G₁ h₂ h₃ l.hom a₁ h₄ h₅ h₆).trans ?_⟩
  have hL := map_lineValue χ ((constantTypeFunctor hinj hr F).map ((StructuredArrow.map v).map m₁))
  refine (congrArg₂ (· + ·) ?_ ?_).trans (map_add e.hom.hom _ _).symm
  · exact (congrArg l.hom hL.symm).trans (congr($(h₁).hom _).trans hs)
  · exact (Finset.sum_congr rfl fun j _ => h₇ j).trans (map_sum e.hom.hom _ _).symm

end IsRootCharacter

end LanglandsStatement

end
