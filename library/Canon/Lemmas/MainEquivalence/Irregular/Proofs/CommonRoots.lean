import Canon.Lemmas.MainEquivalence.Kernels.LocalRoots
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopValue
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Square roots over one family of changed bundles

Let two bundles with sections on the disc differ by a loop.  If loops with parameters in an affine
space make the same bundles of both, the square roots of a line over these bundles agree smooth
locally on the base.

## Main results

* `ClassicalLanglands.OffPoint.exists_hom_of_move`: the restrictions off the point.
* `SatakeTheory.MainEquivalence.exists_common_root`: the square roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra Opposite
open LaurentSeries (mapCoeffAlgHom)

namespace ClassicalLanglands.OffPoint

open scoped MonObj

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {C : DiscCover X} {P Q : OffPoint G C}

/-- A morphism to a moved point gives one of the moved points. -/
theorem exists_hom_move_mul {s : P.algebra ⟶ Q.algebra} {x y : C.meet.obj (op Q.algebra) ⟶ G}
    {t : P ⟶ Q.move x} (ht : t.map = s) {g : C.meet.obj (op P.algebra) ⟶ G}
    (hy : C.meet.map s.op ≫ g = y) : ∃ r : P.move g ⟶ Q.move (x * y), r.map = s := by
  subst hy ht
  exact ⟨moveHom t rfl ≫ factor (Q.moveMul _ _) (𝟙 _) (𝟙 _) (Category.comp_id _).symm,
    Category.comp_id _⟩

/-- **A loop between two bundles** carries the changes of one to those of the other. -/
theorem exists_hom_of_move {A S B : CommAlgCat.{u} k} {f : P.algebra ⟶ S} {i : Q.algebra ⟶ S}
    {h : C.meet.obj (op S) ⟶ G} {m : (Q.push i).move h ⟶ P.push f} (hm : m.map = 𝟙 S)
    {a : P.algebra ⟶ A} {b : S ⟶ B} {s : A ⟶ B} (hs : a ≫ s = f ≫ b)
    {g : C.meet.obj (op A) ⟶ G} {h' : C.meet.obj (op B) ⟶ G}
    (hh : h' = (C.meet.map b.op ≫ h) * (C.meet.map s.op ≫ g)) :
    ∃ r : (P.push a).move g ⟶ (Q.push (i ≫ b)).move h', r.map = s := by
  obtain ⟨n, hn⟩ : ∃ n : (Q.push i).move h ⟶ (Q.push (i ≫ b)).move (C.meet.map b.op ≫ h),
    n.map = b := ⟨moveHom (factor (toPush Q i) (toPush Q (i ≫ b)) b rfl) rfl, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : P.push a ⟶ (Q.push (i ≫ b)).move (C.meet.map b.op ≫ h), t.map = s :=
    ⟨factor (toPush P a) (toPush P f ≫ factor m n b (hn.trans
      ((Category.id_comp b).symm.trans (congrArg (· ≫ b) hm.symm)))) s hs.symm, rfl⟩
  subst hh
  exact exists_hom_move_mul (P := P.push a) (Q := Q.push (i ≫ b)) ht rfl

end ClassicalLanglands.OffPoint

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

/-- The polynomials over an algebra. -/
abbrev toPolynomial (σ : Type u) (S : CommAlgCat.{u} k) : S ⟶ CommAlgCat.of k (MvPolynomial σ S) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _)

/-- The map of polynomials over a map of algebras. -/
abbrev mapPolynomial (σ : Type u) {S S' : CommAlgCat.{u} k} (f : S ⟶ S') :
    CommAlgCat.of k (MvPolynomial σ S) ⟶ CommAlgCat.of k (MvPolynomial σ S') :=
  CommAlgCat.ofHom (MvPolynomial.mapAlgHom f.hom)

open scoped MonObj in
/-- **Two square roots of a line over one bundle** with parameters in an affine space agree smooth
locally on the base. -/
theorem exists_common_root {P E : OffPoint (hopfGroup k H) (pointCover ht)} {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] {f : P.algebra ⟶ S} {φ : E.algebra ⟶ S} {h : LoopGroup k H S}
    {m : (E.push φ).move (loopSection k H S h) ⟶ P.push f} (hm : m.map = 𝟙 S) {σ : Type u}
    [Finite σ] {g : LoopGroup k H (MvPolynomial σ P.algebra)}
    (c : RegluedRoot L P (toPolynomial σ P.algebra) (loopSection k H _ g))
    {h' : LoopGroup k H (MvPolynomial σ S)}
    (hh : h' = pointsMap k H (mapCoeffAlgHom (toPolynomial σ S).hom) h *
      pointsMap k H (mapCoeffAlgHom (mapPolynomial σ f).hom) g)
    (c' : RegluedRoot L E (φ ≫ toPolynomial σ S) (loopSection k H _ h')) (p : PrimeSpectrum S) :
    ∃ (S' : CommAlgCat.{u} k) (q : S ⟶ S') (w : (squareRootGerbe L).obj)
      (i : CommAlgCat.of k (MvPolynomial σ S') ≅ (squareRootGerbe L).p.obj w) (a : c.point ⟶ w)
      (a' : c'.point ⟶ w), Algebra.Smooth k S' ∧ q.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap q.hom.toRingHom) ∧
          c.hom.map ≫ (squareRootGerbe L).p.map a = mapPolynomial σ (f ≫ q) ≫ i.hom ∧
            c'.hom.map ≫ (squareRootGerbe L).p.map a' = mapPolynomial σ q ≫ i.hom := by
  let Z := bunStack X (hopfGroup k H)
  let s : CommAlgCat.of k (MvPolynomial σ P.algebra) ⟶ CommAlgCat.of k (MvPolynomial σ S) :=
    mapPolynomial σ f
  have hs : toPolynomial σ P.algebra ≫ s = f ≫ toPolynomial σ S :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => MvPolynomial.map_C _ _)
  obtain ⟨r, hr⟩ := OffPoint.exists_hom_of_move hm hs (g := loopSection k H _ g)
    (h' := loopSection k H _ h') (by
      subst hh
      refine (loopSection_mul k H _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
      · exact (puncturedDiscOverMap_loopSection k H (toPolynomial σ S) h).symm
      · exact (puncturedDiscOverMap_loopSection k H s g).symm)
  let r' : c.glueing.toBun ⟶ c'.glueing.toBun := c.glueing.hom c'.glueing r
  have hr' : r'.map = s := hr
  have : IsIso (Z.p.map c.hom) := c.isIso
  let e : CommAlgCat.of k (MvPolynomial σ S) ≅ Z.p.obj c'.point.point :=
    @asIso _ _ _ _ c'.hom.map c'.isIso
  obtain ⟨χ, -, hχ⟩ := Z.exists_factor c.hom (r' ≫ c'.hom)
    (inv (Z.p.map c.hom) ≫ Z.p.map (r' ≫ c'.hom)) (IsIso.hom_inv_id_assoc _ _).symm
  obtain ⟨B, hB, q, R, d, m', n', hq, hp, hm', hn'⟩ := exists_hom_of_mvPolynomial
    (P := c.point) (Q := c'.point) χ e p
  refine ⟨B, CommAlgCat.ofHom q, R, d, m', n', hB, hq, hp, ?_, hn'⟩
  have h₁ : Z.p.map c.hom ≫ Z.p.map χ = s ≫ e.hom :=
    (Z.p.map_comp _ _).symm.trans ((congrArg Z.p.map hχ).trans (congrArg (· ≫ e.hom) hr'))
  have h₂ : mapPolynomial σ (f ≫ CommAlgCat.ofHom q) =
      s ≫ CommAlgCat.ofHom (MvPolynomial.mapAlgHom q) :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => (MvPolynomial.map_map _ _ r).symm)
  have h₃ : Z.p.map m'.point = Z.p.map χ ≫ Z.p.map n'.point :=
    (congrArg Z.p.map hm').trans (Z.p.map_comp _ _)
  refine (congrArg (Z.p.map c.hom ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ Z.p.map n'.point) h₁).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (s ≫ ·) hn').trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ d.hom) h₂.symm))

end SatakeTheory.MainEquivalence

end
