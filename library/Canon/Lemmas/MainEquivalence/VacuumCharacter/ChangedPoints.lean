import Canon.Lemmas.MainEquivalence.VacuumCharacter.PointLoops

/-!
# Points of `Bun_N` changed by loops

A function on the second of two charts off a rational point, with values in the unipotent radical,
changes the transition of a point of `Bun_N` with fixed torus bundle. The group bundle of the new
point is the old one changed by the loop at the rational point.

## Main results

* `BunUnipotent.PunctureAlgebra.exists_glueing`: bundles whose transitions differ by a function.
* `BunUnipotent.exists_glueing_groupPoint`: the group bundle of the new point.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement
open PositiveGradedBialgebra
open scoped MonObj TensorProduct

/-- Sections of a torsor on two pieces pull back along maps of frames. -/
theorem AlgebraicGeometry.SchemeTorsor.TwoPieceFrame.Map.exists_pullback_sections {B : Scheme.{u}}
    {T Q Z Y Y' : Over B} [GrpObj T] [GrpObj Q] {F : SchemeTorsor T Z} {p : Y ⟶ Z} {p' : Y' ⟶ Z}
    {c : F.TwoPieceFrame p} {c' : F.TwoPieceFrame p'} {f : Y' ⟶ Y} (m : c'.Map c f)
    (G : SchemeTorsor Q Y) {v₀ : c.piece₀ ⟶ G.tot} {v₁ : c.piece₁ ⟶ G.tot}
    (h₀ : v₀ ≫ G.proj = c.incl₀) (h₁ : v₁ ≫ G.proj = c.incl₁) {γ : c.overlap ⟶ Q}
    (h : c.res₁ ≫ v₁ = lift (c.res₀ ≫ v₀) γ ≫ G.act) :
    ∃ (w₀ : c'.piece₀ ⟶ (G.pullback f).tot) (w₁ : c'.piece₁ ⟶ (G.pullback f).tot),
      w₀ ≫ (G.pullback f).proj = c'.incl₀ ∧ w₁ ≫ (G.pullback f).proj = c'.incl₁ ∧
      w₁ ≫ G.pullbackFst f = m.map₁ ≫ v₁ ∧
      c'.res₁ ≫ w₁ = lift (c'.res₀ ≫ w₀) (m.mapOverlap ≫ γ) ≫ (G.pullback f).act := by
  have hP := G.isPullback_pullbackFst f
  refine ⟨hP.lift (m.map₀ ≫ v₀) c'.incl₀ (by rw [Category.assoc, h₀, m.map₀_incl]),
    hP.lift (m.map₁ ≫ v₁) c'.incl₁ (by rw [Category.assoc, h₁, m.map₁_incl]), hP.lift_snd _ _ _,
    hP.lift_snd _ _ _, hP.lift_fst _ _ _, hP.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hP.lift_fst, reassoc_of% m.res₁_map, h, Category.assoc, G.act_pullbackFst,
      comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, hP.lift_fst,
      reassoc_of% m.res₀_map]
  · rw [Category.assoc, hP.lift_snd, Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc,
      Category.assoc, hP.lift_snd, c'.isPullback.w]

/-- A bundle glued from a pulled back bundle with a section on the disc, after a loop. -/
theorem ClassicalLanglands.Glueing.exists_push {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
    {C : DiscCover X} {b : BunPoint X (hopfGroup k H)}
    {s : C.disc.obj (op b.algebra) ⟶ b.torsor.tot}
    (hs : s ≫ b.torsor.proj = C.discMap.app (op b.algebra)) {B : CommAlgCat.{u} k}
    (f : b.algebra ⟶ B)
    {s' : C.disc.obj (op B) ⟶ (b.torsor.pullback (X ◁ (algSpec (.of k)).map f.op)).tot}
    (hs' : s' ≫ (b.torsor.pullback _).proj = C.discMap.app (op B))
    (h : s' ≫ b.torsor.pullbackFst _ = C.disc.map f.op ≫ s)
    {g : C.meet.obj (op B) ⟶ hopfGroup k H}
    (D : Glueing ((OffPoint.ofFrame ⟨B, _⟩ s' hs').move g)) :
    ∃ (D' : Glueing (((OffPoint.ofFrame b s hs).push f).move g)) (v : D'.toBun ⟶ D.toBun),
      v.map = 𝟙 B :=
  ⟨Glueing.ofHom ((Glueing.ofFrame b s hs).restrictHom (Glueing.ofFrame ⟨B, _⟩ s' hs')
    (BunPoint.Hom.mk f (.ofPullback _ _)) h) D, 𝟙 D.toBun, rfl⟩

namespace BunUnipotent

open Cospan

section Charts

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor (SplitTorus.scheme k Λ) C} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C}
  {t : C.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {c : TwoCharts Λ C F R₀ R₁ R a₀ a₁}
  {q : PointParameter ht c.chart₀ c.chart₁} {b b' : BunPoint C (hopfGroup k H)}
  {e₀ : (c.frame b.algebra).piece₀ ⟶ b.torsor.tot} {e₁ : (c.frame b.algebra).piece₁ ⟶ b.torsor.tot}
  {e₀' : (c.frame b'.algebra).piece₀ ⟶ b'.torsor.tot}
  {e₁' : (c.frame b'.algebra).piece₁ ⟶ b'.torsor.tot}

variable (q) in
/-- A section of a bundle on the second chart gives one on the disc. -/
theorem PointParameter.disc_comp_proj (h₁ : e₁ ≫ b.torsor.proj = (c.frame b.algebra).incl₁) :
    (q.disc b.algebra ≫ e₁) ≫ b.torsor.proj = (pointCover ht).discMap.app (op b.algebra) := by
  rw [Category.assoc, h₁]
  exact q.disc_chartIncl b.algebra

variable [Algebra.FinitePresentation k H]
  (h₀ : e₀ ≫ b.torsor.proj = (c.frame b.algebra).incl₀)
  (h₁ : e₁ ≫ b.torsor.proj = (c.frame b.algebra).incl₁)
  (h₀' : e₀' ≫ b'.torsor.proj = (c.frame b'.algebra).incl₀)
  (h₁' : e₁' ≫ b'.torsor.proj = (c.frame b'.algebra).incl₁)
  {g : (c.frame b.algebra).overlap ⟶ hopfGroup k H}
  (hg : (c.frame b.algebra).res₁ ≫ e₁ = lift ((c.frame b.algebra).res₀ ≫ e₀) g ≫ b.torsor.act)
  (f : b.algebra ⟶ b'.algebra) (S : PunctureAlgebra c q b'.algebra) {u : Points k H S.algebra}
  (hg' : (c.frame b'.algebra).res₁ ≫ e₁' = lift ((c.frame b'.algebra).res₀ ≫ e₀')
    ((c.frameMap f).mapOverlap ≫ g *
      Generators.specPointsEquiv _ (pointsMap k H S.restrict.hom u)) ≫ b'.torsor.act)

include h₀ h₀' h₁' hg hg' in
/-- **Points of the group off a point change bundles by their loops**: if the transition of a bundle
over two charts differs from that of another one by such a point, then it is the other one changed
by the loop. -/
theorem PunctureAlgebra.exists_glueing :
    ∃ (D : Glueing (((OffPoint.ofFrame b (q.disc b.algebra ≫ e₁) (q.disc_comp_proj h₁)).push f).move
          (loopSection k H _ (pointsMap k H S.laurent.hom u)))) (v : D.toBun ⟶ b'),
      v.map = 𝟙 b'.algebra := by
  let B := b'.algebra
  let φ : C ⊗ affineBase B ⟶ C ⊗ affineBase b.algebra := C ◁ affineMap f
  obtain ⟨w₀, w₁, hw₀, hw₁, hw, hγ⟩ := (c.frameMap f).exists_pullback_sections b.torsor h₀ h₁ hg
  let l : affineBase S.algebra ⟶ hopfGroup k H := Generators.specPointsEquiv _ u
  rw [← Generators.specPointsEquiv_comp S.restrict.hom u] at hg'
  have hs : (q.disc B ≫ w₁) ≫ (b.torsor.pullback φ).proj = (pointCover ht).discMap.app (op B) := by
    rw [Category.assoc, hw₁]
    exact q.disc_chartIncl B
  obtain ⟨o, ho⟩ := S.exists_mapOver_move (E := b.torsor.pullback φ) (E' := b'.torsor) hw₀ hw₁
    h₀' h₁' hγ hg' hs
  have hl : loopSection k H _ (pointsMap k H S.laurent.hom u) = affineMap S.laurent ≫ l :=
    (Generators.specPointsEquiv_comp S.laurent.hom u).symm
  rw [hl]
  refine Glueing.exists_push (q.disc_comp_proj h₁) f hs ?_
    ⟨b'.torsor, o, q.disc B ≫ e₁', q.disc_comp_proj h₁', ho⟩
  refine (Category.assoc _ _ _).trans ((congrArg (q.disc B ≫ ·) hw).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ e₁) (q.disc_chartFunctor f)).trans (Category.assoc _ _ _)

end Charts

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  {c : TwoCharts Λ C F R₀ R₁ R a₀ a₁} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}

section Group

variable {A : BunUnipotentPoint P C F}
  {e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot}
  {e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot}
  {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A.borel.algebra)}

theorem toGroup_proj (A : BunUnipotentPoint P C F) :
    A.toGroup ≫ A.groupPoint.torsor.proj = A.borel.torsor.proj :=
  A.inducesGroup.comp_proj.trans (Category.comp_id _)

/-- The sections of the group bundle of a point differ by its transition. -/
theorem transition_toGroup
    (h : (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
      P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g)) :
    (c.frame A.borel.algebra).res₁ ≫ e₁ ≫ A.toGroup =
      lift ((c.frame A.borel.algebra).res₀ ≫ e₀ ≫ A.toGroup) (Generators.specPointsEquiv _
        (subgroupPoints P.radical g * HopfAlgebra.torusPoint
          (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (chartCharacter c.point A.borel.algebra))) ≫
            A.groupPoint.torsor.act := by
  have e : (c.frame A.borel.algebra).point = charPoint (chartCharacter c.point A.borel.algebra) :=
    affineMap_charPoint _ _
  have e' : ((radicalPoint _ g ≫ P.radicalInclusion) *
      ((c.frame A.borel.algebra).point ≫ P.torusInclusion)) ≫ P.borelInclusion =
        Generators.specPointsEquiv _ (subgroupPoints P.radical g * HopfAlgebra.torusPoint
          (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (chartCharacter c.point A.borel.algebra)) := by
    rw [e, MonObj.mul_comp, Category.assoc, Category.assoc, map_mul]
    exact congrArg₂ (· * ·) (radicalPoint_borelInclusion _) (charPoint_borelInclusion _)
  rw [← e', reassoc_of% h.transition, A.inducesGroup.equivariant, comp_lift_assoc, lift_fst_assoc,
    lift_snd_assoc, Category.assoc]
  rfl

end Group

section Disc

variable [IsSmoothProjectiveCurve C.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C}
  {t : C.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  (q : PointParameter ht c.chart₀ c.chart₁)

/-- The section on the disc of the group bundle of a point. -/
abbrev discFrame (A : BunUnipotentPoint P C F)
    (e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot) :
    (pointCover ht).disc.obj (op A.borel.algebra) ⟶ A.groupPoint.torsor.tot :=
  q.disc A.borel.algebra ≫ e₁ ≫ A.toGroup

theorem discFrame_proj {A : BunUnipotentPoint P C F}
    {e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot}
    (h : e₁ ≫ A.borel.torsor.proj = (c.frame A.borel.algebra).incl₁) :
    discFrame q A e₁ ≫ A.groupPoint.torsor.proj =
      (pointCover ht).discMap.app (op A.borel.algebra) := by
  refine Eq.trans ?_ (q.disc_chartIncl A.borel.algebra)
  rw [discFrame, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (e₁ ≫ ·) (toGroup_proj A)).trans h)

variable [Algebra.FinitePresentation k H] {A A' : BunUnipotentPoint P C F}
  {e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot}
  {e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot}
  {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A.borel.algebra)}
  (h : (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
    P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g))
  {e₀' : (c.frame A'.borel.algebra).piece₀ ⟶ A'.borel.torsor.tot}
  {e₁' : (c.frame A'.borel.algebra).piece₁ ⟶ A'.borel.torsor.tot}
  (f : A.borel.algebra ⟶ A'.borel.algebra)
  (S : PunctureAlgebra c q A'.borel.algebra) {u : Points k H S.algebra}
  {n : Points k (H ⧸ P.radical) ((chartFunctor R).obj A'.borel.algebra)}
  (hn : subgroupPoints P.radical n = pointsMap k H S.restrict.hom u)
  (h' : (c.frame A'.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
    P.radicalInclusion A'.borel.torsor A'.toFixed e₀' e₁' (radicalPoint _
      (pointsMap k _ ((chartFunctor R).map f).hom g *
        (CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter c.point _) n)))

include hn h' in
/-- **The group bundle of a point changed by a loop.** -/
theorem exists_glueing_groupPoint :
    ∃ (D : Glueing (((OffPoint.ofFrame A.groupPoint (discFrame q A e₁)
        (discFrame_proj q h.lift₁_proj)).push f).move
          (loopSection k H _ (pointsMap k H S.laurent.hom u)))) (v : D.toBun ⟶ A'.groupPoint),
      v.map = 𝟙 A'.borel.algebra := by
  let B := A'.borel.algebra
  have e : (c.frameMap f).mapOverlap ≫ Generators.specPointsEquiv _ (subgroupPoints P.radical g *
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
        (chartCharacter c.point A.borel.algebra)) *
          Generators.specPointsEquiv _ (pointsMap k H S.restrict.hom u) =
      Generators.specPointsEquiv _ (subgroupPoints P.radical
        (pointsMap k _ ((chartFunctor R).map f).hom g *
          (CharacterAction.conjugation P.isNormalised_radical).act (chartCharacter c.point B) n) *
            HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
              (chartCharacter c.point B)) := by
    refine (congrArg (· * _) (Generators.specPointsEquiv_comp ((chartFunctor R).map f).hom _)).trans
      ((map_mul (Generators.specPointsEquiv _) _ _).symm.trans (congrArg _ ?_))
    have e₁ : pointsMap k H ((chartFunctor R).map f).hom (HopfAlgebra.torusPoint
        (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (chartCharacter c.point A.borel.algebra)) =
          HopfAlgebra.torusPoint P.torus (chartCharacter c.point B) :=
      (pointsMap_torusPoint _ _ _).trans (congrArg _ (MonoidHom.ext fun z =>
        DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (chartLeft_map f)) (c.point z)))
    rw [← hn, map_mul (pointsMap k H _), e₁, pointsMap_subgroupPoints,
      map_mul (subgroupPoints P.radical), CharacterAction.subgroupPoints_act]
    rw [mul_assoc _ (_ * _ * _), inv_mul_cancel_right, mul_assoc]
  have hp {A : BunUnipotentPoint P C F} {Y} {v : Y ⟶ A.borel.torsor.tot} {j}
      (hv : v ≫ A.borel.torsor.proj = j) : (v ≫ A.toGroup) ≫ A.groupPoint.torsor.proj = j := by
    rw [Category.assoc, toGroup_proj, hv]
  exact S.exists_glueing (b := A.groupPoint) (b' := A'.groupPoint) (hp h.lift₀_proj)
    (hp h.lift₁_proj) (hp h'.lift₀_proj) (hp h'.lift₁_proj) (transition_toGroup h) f
    ((transition_toGroup h').trans (congrArg (fun z => lift _ z ≫ A'.groupPoint.torsor.act) e.symm))

end Disc

end BunUnipotent

end
