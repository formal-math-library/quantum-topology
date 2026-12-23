import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing

/-!
# Maps from glued bundles

A bundle on a product with a curve, with a frame on a disc and a map to it from a given one off the
disc, is the glued one: so a glued bundle maps to it.  Maps of bundles that agree off the disc are
equal.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pullbackOff`: the inverse images off the disc.
* `SatakeTheory.MainEquivalence.exists_hom_of_frame`: the map from a glued bundle.
* `SatakeTheory.MainEquivalence.comp_eq_of_off`: such maps are natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X} {P : OffPoint (hopfGroup k H) C}
  {A A' B : CommAlgCat.{u} k} {f : P.algebra ⟶ B} {φ : P.algebra ⟶ A} {ψ : B ⟶ A}
  {φ' : P.algebra ⟶ A'} {ψ' : B ⟶ A'} {χ : A ⟶ A'}
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
  {E' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A')}

/-- The inclusion of the part off the disc. -/
def offInclusion (C : DiscCover X) (A : CommAlgCat.{u} k) :
    C.off.obj (op A) ⟶ X ⊗ testScheme A :=
  C.offMap.app (op A)

theorem offInclusion_naturality (C : DiscCover X) (χ : A ⟶ A') :
    C.off.map χ.op ≫ offInclusion C A = offInclusion C A' ≫ X ◁ testHom χ :=
  C.offMap.naturality χ.op

/-- The inverse images of a bundle off the disc along two maps of algebras. -/
def pullbackOff (hφ : f ≫ ψ = φ) : MapOver (C.off.map ψ.op)
    (P.torsor.pullback (C.off.map φ.op)) (P.torsor.pullback (C.off.map f.op)) :=
  (MapOver.ofPullback P.torsor (C.off.map f.op)).lift (.ofPullback P.torsor (C.off.map φ.op)) _
    (by rw [← hφ, op_comp, C.off.map_comp])

theorem pullbackOff_fst (hφ : f ≫ ψ = φ) :
    (pullbackOff hφ).hom ≫ P.torsor.pullbackFst (C.off.map f.op) =
      P.torsor.pullbackFst (C.off.map φ.op) :=
  MapOver.lift_hom_fst _ _ _ _

theorem pullbackOff_comp (hφ : f ≫ ψ = φ) (hφ' : f ≫ ψ' = φ') (hχ : ψ ≫ χ = ψ')
    (h : φ ≫ χ = φ') :
    (pullbackOff h).hom ≫ (pullbackOff hφ).hom = (pullbackOff hφ').hom := by
  subst hχ
  refine (P.torsor.isPullback_pullbackFst (C.off.map f.op)).hom_ext ?_ ?_
  · rw [Category.assoc, pullbackOff_fst, pullbackOff_fst, pullbackOff_fst]
  · have h₁ := (pullbackOff h).isPullback.w
    have h₂ := (pullbackOff hφ).isPullback.w
    have h₃ := (pullbackOff hφ').isPullback.w
    rw [Category.assoc, h₂, ← Category.assoc, h₁, h₃, op_comp, C.off.map_comp, Category.assoc]

theorem point_push {p : C.meet.obj (op A) ⟶ (P.torsor.pullback (C.off.map φ.op)).tot}
    (h₁ : p ≫ P.torsor.pullbackFst (C.off.map φ.op) = C.meet.map φ.op ≫ P.point)
    (h₂ : p ≫ (P.torsor.pullback (C.off.map φ.op)).proj = C.toOff.app (op A)) :
    (P.push φ).point = p :=
  (P.torsor.isPullback_pullbackFst (C.off.map φ.op)).hom_ext
    ((IsPullback.lift_fst _ _ _ _).trans h₁.symm) ((IsPullback.lift_snd _ _ _ _).trans h₂.symm)

/-- The maps of torsors of a composite of maps of bundles. -/
theorem comp_torsorHom_eq {b : BunPoint X (hopfGroup k H)} {m : b ⟶ ⟨A, E⟩} {m' : b ⟶ ⟨A', E'⟩}
    {l : (⟨A, E⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨A', E'⟩} (h : m ≫ l = m') {r : E'.tot ⟶ E.tot}
    (hr : l.torsor.hom = r) {i : E.tot ⟶ b.torsor.tot} {i' : E'.tot ⟶ b.torsor.tot}
    (hi : m.torsor.hom = i) (hi' : m'.torsor.hom = i') : r ≫ i = i' := by
  subst h hr hi hi'
  rfl

/-- Maps of bundles that agree off the disc are equal. -/
theorem hom_ext_off {T : SchemeTorsor (hopfGroup k H) (C.off.obj (op A))}
    (m : MapOver (offInclusion C A) T E) {D : BunPoint X (hopfGroup k H)}
    {u u' : D ⟶ (⟨A, E⟩ : BunPoint X (hopfGroup k H))} (h : u.map = u'.map)
    (h' : m.hom ≫ u.torsor.hom = m.hom ≫ u'.torsor.hom) : u = u' := by
  obtain ⟨f, t⟩ := u
  obtain ⟨f', t'⟩ := u'
  obtain rfl : f = f' := h
  exact BunPoint.Hom.ext rfl (congrArg MapOver.hom (LanglandsSpectral.mapOver_eq_of_hasGlueCharts
    (C.hasGlueCharts (op A)) m h'))

variable [Algebra.FiniteType k H]

/-- **The map from a glued bundle** to one with a frame that is the same off the disc. -/
theorem exists_hom_of_frame (hφ : f ≫ ψ = φ)
    (m : MapOver (offInclusion C A) (P.torsor.pullback (C.off.map φ.op)) E)
    {s : C.disc.obj (op A) ⟶ E.tot} (hs : s ≫ E.proj = C.discMap.app (op A))
    {p : C.meet.obj (op A) ⟶ (P.torsor.pullback (C.off.map φ.op)).tot}
    (h₁ : p ≫ P.torsor.pullbackFst (C.off.map φ.op) = C.meet.map φ.op ≫ P.point)
    (h₂ : p ≫ (P.torsor.pullback (C.off.map φ.op)).proj = C.toOff.app (op A))
    {g' : C.meet.obj (op A) ⟶ hopfGroup k H}
    (h : (lift p g' ≫ (P.torsor.pullback (C.off.map φ.op)).act) ≫ m.hom = C.toDisc.app (op A) ≫ s)
    {g : C.meet.obj (op B) ⟶ hopfGroup k H} (hg : C.meet.map ψ.op ≫ g = g')
    (F : Glueing ((P.push f).move g)) :
    ∃ u : F.toBun ⟶ (⟨A, E⟩ : BunPoint X (hopfGroup k H)), u.map = ψ ∧
      m.hom ≫ u.torsor.hom = (pullbackOff hφ).hom ≫ F.off.hom := by
  let D : Glueing ((P.push φ).move g') :=
    { torsor := E
      off := m
      frame := s
      frame_proj := hs
      comm := (congrArg (fun q => (lift q g' ≫ (P.torsor.pullback (C.off.map φ.op)).act) ≫ m.hom)
        (point_push h₁ h₂)).trans h }
  let n : (P.push f).move g ⟶ (P.push φ).move g' :=
    OffPoint.moveHom (OffPoint.factor (P.toPush f) (P.toPush φ) ψ hφ.symm) hg
  exact ⟨F.hom D n, rfl, F.off_hom D n⟩

omit [Algebra.FiniteType k H] in
/-- Maps from glued bundles that are the given ones off the disc are natural. -/
theorem comp_eq_of_off (hφ : f ≫ ψ = φ) (hφ' : f ≫ ψ' = φ')
    {m : MapOver (offInclusion C A) (P.torsor.pullback (C.off.map φ.op)) E}
    (m' : MapOver (offInclusion C A') (P.torsor.pullback (C.off.map φ'.op)) E')
    {g : C.meet.obj (op B) ⟶ hopfGroup k H} {F : Glueing ((P.push f).move g)}
    {u : F.toBun ⟶ (⟨A, E⟩ : BunPoint X (hopfGroup k H))}
    {u' : F.toBun ⟶ (⟨A', E'⟩ : BunPoint X (hopfGroup k H))}
    {l : (⟨A, E⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨A', E'⟩} (hu : u.map = ψ) (hu' : u'.map = ψ')
    (h : m.hom ≫ u.torsor.hom = (pullbackOff hφ).hom ≫ F.off.hom)
    (h' : m'.hom ≫ u'.torsor.hom = (pullbackOff hφ').hom ≫ F.off.hom) (hl : l.map = χ)
    {r : E'.tot ⟶ E.tot} (hr : l.torsor.hom = r) (hχ : ψ ≫ χ = ψ') (hχ' : φ ≫ χ = φ')
    (hm : m'.hom ≫ r = (pullbackOff hχ').hom ≫ m.hom) : u ≫ l = u' := by
  subst hr
  refine hom_ext_off m' ((congrArg₂ (· ≫ ·) hu hl).trans (hχ.trans hu'.symm)) ?_
  rw [h', ← pullbackOff_comp hφ hφ' hχ hχ', Category.assoc, ← h, ← Category.assoc, ← hm,
    Category.assoc]
  rfl

end SatakeTheory.MainEquivalence
