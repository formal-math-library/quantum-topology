import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalCovectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalReductions

/-!
# Covectors that vanish on the deformations of a reduction

A covector at a bundle with a root and a point of the curve may vanish on the deformations of a
reduction of the bundle.  For a bundle under a versal one this is so if the covector has the values
of a covector with this property at the sources of modifications of constant class.

## Main definitions

* `SatakeTheory.HeckeSlices.VanishesOnDeformations`

## Main results

* `SatakeTheory.HeckeSlices.FramedPoint.IsVersal.exists_vanishesOnDeformations`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open SatakeTheory.OneLabel (IsLoopClass)
open LanglandsSpectral (TorsorMapAlong)

attribute [local instance] CategoryTheory.Hom.monoid

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- A covector at a bundle with a root and a point of the curve **vanishes on the deformations of a
reduction** of the bundle, with all deformations of the point. -/
def VanishesOnDeformations {b : (squareRootGerbe L).obj} {y : specOver b.point.algebra ⟶ X}
    (ζ : Covector (tuplePoint b y))
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme b.point.algebra)}
    (z : TorsorMapAlong π Z b.point.torsor) : Prop :=
  ∀ ⦃N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual b.point.algebra))⦄
    (n : MapOver (X ◁ testHom (dualπ b.point.algebra)) b.point.torsor N)
    ⦃W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual b.point.algebra))⦄
    (w : TorsorMapAlong π W N) (v : MapOver (X ◁ testHom (dualπ b.point.algebra)) Z W)
    (_ : z.hom ≫ n.hom = v.hom ≫ w.hom) ⦃R hR sq hsq⦄
    (p : (⟨bunPoint (dual b.point.algebra) N, R, hR, sq, hsq⟩ : SquareRootPoint L) ⟶ b)
    (_ : p.point = bunHom (dualπ b.point.algebra) n)
    ⦃y' : specOver (dual b.point.algebra) ⟶ X⦄
    (hy : algHomEquivSpec (BunPoint.Hom.map p.point).hom ≫ y' = y)
    (D : tangentVectors (BunPoint.Hom.map p.point).hom),
    (∀ a : dual b.point.algebra, D.1 a = TrivSqZeroExt.snd a) → ζ.toFun (tupleHom p hy) D = 0

/-- Maps of torsors over equal maps of algebras. -/
theorem exists_mapOver_hom_eq {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {A B : CommAlgCat.{u} k} {q q' : B ⟶ A} (h : q = q') {P : SchemeTorsor G (X ⊗ testScheme A)}
    {Q : SchemeTorsor G (X ⊗ testScheme B)} (m : MapOver (X ◁ testHom q') P Q) :
    ∃ m' : MapOver (X ◁ algHomEquivSpec q.hom) P Q, m'.hom = m.hom := by
  subst h
  exact ⟨m, rfl⟩

/-- Maps of torsors off the graphs over equal maps of algebras. -/
theorem offMap_hom_congr [IsSeparated X.hom] {I R A B : Type u} [Fintype I] [CommRing R]
    [CommRing A] [CommRing B] [Algebra k R] [Algebra k A] [Algebra k B]
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {f : R →ₐ[k] A}
    {f' : R →ₐ[k] B} {g g' : A →ₐ[k] B} (h : g = g') (hg : g.comp f = f') (hg' : g'.comp f = f') :
    (offMap x P hg).hom = (offMap x P hg').hom := by
  subst h
  rfl

/-- The dual numbers are a thickening. -/
theorem isThickening_dualπ (A : CommAlgCat.{u} k) : IsThickening (dualπ A) :=
  ⟨fun a => ⟨TrivSqZeroExt.inl a, rfl⟩, fun a b (ha : TrivSqZeroExt.fst a = 0)
    (hb : TrivSqZeroExt.fst b = 0) => by ext <;> simp [ha, hb]⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H]
  [Algebra.FinitePresentation k H'] [Algebra.Smooth k H'] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {c : FramedPoint hV hs (squareRootGerbeProj L)}
  {r : MatrixRealisation k H} {N : ℕ}

/-- **Covectors from modifications**: a covector at a bundle under a versal one vanishes on the
deformations of a reduction if it has the values of a covector with this property at the sources of
modifications of constant class. -/
theorem FramedPoint.IsVersal.exists_vanishesOnDeformations (hc : c.IsVersal (2 * N))
    {b : (squareRootGerbe L).obj} (m : c.point ⟶ b)
    {M : Modification b.point.algebra (oneTuple c.position) c.point.point.torsor}
    (hm : (BunPoint.Hom.map m.point).hom = M.map)
    (hM : IsLoopClass r N (modificationClass c.frame M))
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme b.point.algebra)}
    (z : TorsorMapAlong π Z M.source) {ρ : discOver k b.point.algebra ⟶ Z.tot}
    (hρ : ρ ≫ Z.proj = seriesDisc hV hs (le_preimage_paramTuple c.le_preimage M.map))
    (hπ : ∀ g : puncturedDiscOver k b.point.algebra ⟶ hopfGroup k H,
      ∃ (b' : puncturedDiscOver k b.point.algebra ⟶ hopfGroup k H')
        (a : discOver k b.point.algebra ⟶ hopfGroup k H),
        g * (b' ≫ algHomEquivSpec (π : H →ₐ[k] H')) = puncturedDiscInclusion k _ ≫ a)
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint _ M.source)}
    (hη : ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual b.point.algebra))}
      {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual b.point.algebra))}
      (w : TorsorMapAlong π W N) (v : MapOver (X ◁ testHom (dualπ _)) Z W)
      (n : MapOver (X ◁ testHom (dualπ _)) M.source N),
      z.hom ≫ n.hom = v.hom ≫ w.hom → deformationValue η n = 0)
    {q : specOver b.point.algebra ⟶ X}
    (hq : algHomEquivSpec (BunPoint.Hom.map m.point).hom ≫ c.position = q)
    {ζ : Covector (tuplePoint b q)}
    (hζ : ∀ {M' : Modification (dual b.point.algebra) (oneTuple c.position) c.point.point.torsor}
      (_ : modificationClass c.frame M' = (torsorGrassmannian (hopfGroup k H)).map (dualι _)
        (modificationClass c.frame M)) (hp : (dualπ _).hom.comp M'.map = M.map)
      (n : MapOver (X ◁ testHom (dualπ _)) M.source M'.source)
      (_ : M.off.hom ≫ n.hom = (offMap (oneTuple c.position) _ hp).hom ≫ M'.off.hom)
      (D : tangentVectors (BunPoint.Hom.map m.point).hom),
      (∀ a, D.1 a = TrivSqZeroExt.snd (M'.map a)) → ζ.toFun (tupleHom m hq) D =
        deformationValue η n) :
    ∃ (Z' : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme b.point.algebra))
      (z' : TorsorMapAlong π Z' b.point.torsor), VanishesOnDeformations ζ z' := by
  obtain ⟨Z', z', hred⟩ := hc.exists_reduction m hm hM z hρ hπ
  refine ⟨Z', z', fun N' n W' w' v hv R hR sq hsq p hp y hy D hD => ?_⟩
  let A := b.point.algebra
  have hπp : BunPoint.Hom.map p.point = dualπ A := congrArg BunPoint.Hom.map hp
  have hthick : IsThickening (BunPoint.Hom.map p.point) := hπp ▸ isThickening_dualπ A
  have hv' := exists_mapOver_hom_eq hπp v
  obtain ⟨v', hv'⟩ := hv'
  have h₀ : z'.hom ≫ (BunPoint.Hom.torsor p.point).hom = v'.hom ≫ w'.hom := by
    rw [hv', ← hv, hp]
    rfl
  have hyq := hy.trans hq.symm
  have h₁ := hred p hthick ((congrArg (dualι A ≫ ·) hπp).trans dualι_dualπ)
    (top_le_preimage_of_thickening hthick (hyq ▸ top_le_preimage_comp c.le_preimage _)) hyq w' v' h₀
  obtain ⟨f, M', hf, hpM, n', hfp, hfy, hcl, hoff, W₁, w₁, v₁, h₂⟩ := h₁
  have hn := exists_mapOver_hom_eq hπp.symm n'
  obtain ⟨n₁, hn₁⟩ := hn
  have hv₁ := exists_mapOver_hom_eq hπp.symm v₁
  obtain ⟨v₂, hv₂⟩ := hv₁
  have hpM' : (dualπ A).hom.comp M'.map = M.map := hπp ▸ hpM
  let D' : tangentVectors (BunPoint.Hom.map m.point).hom :=
    ⟨_, DerivedGeometry.comp_mem_tangentVectors (BunPoint.Hom.map f.point).hom D.2 fun a =>
      congrArg (fun q : c.point ⟶ b => (BunPoint.Hom.map q.point).hom a) hfp⟩
  have hoff' : M.off.hom ≫ n₁.hom = (offMap (oneTuple c.position) _ hpM').hom ≫ M'.off.hom := by
    rw [hn₁]
    exact hoff.trans (congrArg (· ≫ M'.off.hom) (offMap_hom_congr (congrArg _ hπp) hpM hpM'))
  have h₃ := hζ hcl.symm hpM' n₁ hoff' D' fun a =>
    (hD _).trans (congrArg (fun q => TrivSqZeroExt.snd (q a)) hf)
  have h₅ : z.hom ≫ n₁.hom = v₂.hom ≫ w₁.hom := by
    rw [hn₁, hv₂]
    exact h₂
  have h₄ := hη w₁ v₂ n₁ h₅
  have hf' : algHomEquivSpec (BunPoint.Hom.map f.point).hom ≫ c.position = y :=
    (congrArg (fun q => algHomEquivSpec q ≫ c.position) hf).trans hfy
  have h₆ : tupleHom f hf' ≫ tupleHom p hy = tupleHom m hq := tupleHom_ext hfp
  have h₇ := (ζ.map_comp (tupleHom f hf') (tupleHom p hy) D).symm
  have h₈ := ζ.toFun_congr (D := ⟨_, ClassicalPrestack.comp_mem_tangentVectors (tupleHom f hf')
    (tupleHom p hy) D.2⟩) (D' := D') h₆ rfl
  exact h₇.trans (h₈.trans (h₃.trans h₄))

end SatakeTheory.HeckeSlices

end
