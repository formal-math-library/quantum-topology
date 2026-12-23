import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieEuler
import Canon.Other.Proofs.LinkHomology.BarNatan.DottedFunctoriality.GradedForm

/-!
# Maps of movies between graded brackets

A chain map with entries of one degree is a map of graded brackets, and the part of the right
degree of a homotopy between two such maps is a homotopy of them. So movies of isotopic
cobordisms, whose degrees are the Euler characteristic, have one graded map up to homotopy and
sign.
-/

noncomputable section

namespace Canon

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

namespace VirtualTangleDiagram

variable {k : Type*} [CommRing k] {b : ℕ} (D : VirtualTangleDiagram b) (hD : D.IsPlanar)

/-- The bracket among dotted cobordisms is the graded bracket, shifted or not, without shifts. -/
def forgetShiftIso (d : ℤ) :
    (toDottedComplex k b).obj (D.bracket k hD) ≅
      (GradedDottedCob.forgetComplex k b).obj
        (((GradedDottedCob.shiftFunctor k b d).mapMat_.mapHomologicalComplex _).obj
          (D.gradedBracket k hD)) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro r _ (rfl : r + 1 = _)
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine Mat_.hom_ext _ _ fun B C => ?_
    show ((D.gradedBracket k hD).d r (r + 1) B C).1 =
      (UndottedCob.toDotted k b).map ((D.bracket k hD).d r (r + 1) B C)
    have h : (D.gradedBracket k hD).d r (r + 1) = D.gradedBracketHom k hD r := by
      show CochainComplex.of.d _ _ r (r + 1) = _
      rw [CochainComplex.of.d, dif_pos rfl, eqToHom_refl, Category.comp_id]
    exact (congrArg (fun x : D.gradedBracketObj k hD r ⟶ D.gradedBracketObj k hD (r + 1) =>
      (x B C).1) h).trans
        (congrArg (UndottedCob.toDotted k b).map (D.bracket_d_apply k hD r B C).symm))

end VirtualTangleDiagram

namespace DrawnDiagram

variable {k : Type*} [CommRing k] {X Y : DrawnDiagram} {d : ℤ}

/-- A chain map of brackets among dotted cobordisms, read between the graded brackets without
their shifts. -/
private abbrev readMap (d : ℤ)
    (χ : (toDottedComplex k 0).obj
        ((ofLinkDiagram X.diagram).bracket k X.drawing.isPlanar_ofLinkDiagram) ⟶
      (toDottedComplex k 0).obj
        ((ofLinkDiagram Y.diagram).bracket k Y.drawing.isPlanar_ofLinkDiagram)) :=
  (forgetGradedBracketIso k (ofLinkDiagram X.diagram) X.drawing.isPlanar_ofLinkDiagram).hom ≫
    χ ≫
    ((ofLinkDiagram Y.diagram).forgetShiftIso Y.drawing.isPlanar_ofLinkDiagram (-d)).hom

private theorem readMap_apply
    (χ : (toDottedComplex k 0).obj
        ((ofLinkDiagram X.diagram).bracket k X.drawing.isPlanar_ofLinkDiagram) ⟶
      (toDottedComplex k 0).obj
        ((ofLinkDiagram Y.diagram).bracket k Y.drawing.isPlanar_ofLinkDiagram)) (r : ℤ) :
    (readMap d χ).f r = χ.f r :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- A chain map with entries of degree `d`, the shifts counted, is a map of graded brackets. -/
theorem exists_gradedKhHom_of_isHomogeneousMap
    (φ : (ofLinkDiagram X.diagram).bracket k X.drawing.isPlanar_ofLinkDiagram ⟶
      (ofLinkDiagram Y.diagram).bracket k Y.drawing.isPlanar_ofLinkDiagram)
    (hφ : IsHomogeneousMap
      ((ofLinkDiagram X.diagram).signSum - (ofLinkDiagram Y.diagram).signSum + d) φ) :
    ∃ ψ : X.GradedKhHom k Y d,
      ∀ r B B', ((ψ.f r) B B').1 = (UndottedCob.toDotted k 0).map (φ.f r B B') := by
  have hread : GradedDottedCob.IsShiftHomogeneous (readMap d ((toDottedComplex k 0).map φ)) :=
    fun r B B' => by
      rw [readMap_apply _ r]
      have e : r + ((ofLinkDiagram X.diagram).numPositive : ℤ) -
          (ofLinkDiagram X.diagram).numNegative -
          (r + ((ofLinkDiagram Y.diagram).numPositive : ℤ) -
            (ofLinkDiagram Y.diagram).numNegative + -d) =
          (ofLinkDiagram X.diagram).signSum - (ofLinkDiagram Y.diagram).signSum + d := by
        simp only [VirtualTangleDiagram.signSum]
        ring
      exact (congrArg (fun z => _ ∈ DottedCob.homogeneous k z _ _) e).mpr
        (UndottedCob.toDotted_mem_homogeneous (hφ r B B'))
  exact ⟨GradedDottedCob.liftHom (readMap d ((toDottedComplex k 0).map φ)), fun r B B' =>
      congrFun (congrFun
    ((congrArg (fun x => x.f r) (GradedDottedCob.map_liftHom hread)).trans
      (readMap_apply _ r)) B) B'⟩

/-- Maps of graded brackets that are, without shifts, chain maps homotopic among dotted cobordisms
are homotopic. -/
theorem nonempty_homotopy_gradedKhHom {ψ ψ' : X.GradedKhHom k Y d}
    {χ χ' : (toDottedComplex k 0).obj
        ((ofLinkDiagram X.diagram).bracket k X.drawing.isPlanar_ofLinkDiagram) ⟶
      (toDottedComplex k 0).obj
        ((ofLinkDiagram Y.diagram).bracket k Y.drawing.isPlanar_ofLinkDiagram)}
    (hψ : ∀ r B B', χ.f r B B' = ((ψ.f r) B B').1)
    (hψ' : ∀ r B B', χ'.f r B B' = ((ψ'.f r) B B').1)
    (H : Homotopy χ χ') : Nonempty (Homotopy ψ ψ') := by
  have key : ∀ {ξ : X.GradedKhHom k Y d}
      {χ : (toDottedComplex k 0).obj
          ((ofLinkDiagram X.diagram).bracket k X.drawing.isPlanar_ofLinkDiagram) ⟶
        (toDottedComplex k 0).obj
          ((ofLinkDiagram Y.diagram).bracket k Y.drawing.isPlanar_ofLinkDiagram)},
      (∀ r B B', χ.f r B B' = ((ξ.f r) B B').1) →
        (GradedDottedCob.forgetComplex k 0).map ξ = readMap d χ := fun h =>
    HomologicalComplex.hom_ext _ _ fun r => by
      refine Eq.trans ?_ (readMap_apply _ r).symm
      exact Mat_.hom_ext _ _ fun B B' => (h r B B').symm
  exact ⟨GradedDottedCob.homotopyOfForget ((Homotopy.ofEq (key hψ)).trans
    (((H.compRight _).compLeft _).trans (Homotopy.ofEq (key hψ').symm)))⟩

/-- A class of maps up to homotopy and sign among dotted cobordisms has at most one graded form of
given degree, up to homotopy and sign. -/
theorem nonempty_homotopy_or_neg_of_map_eq {ψ ψ' : X.GradedKhHom k Y d}
    {χ χ' : (toDottedComplex k 0).obj
        ((ofLinkDiagram X.diagram).bracket k X.drawing.isPlanar_ofLinkDiagram) ⟶
      (toDottedComplex k 0).obj
        ((ofLinkDiagram Y.diagram).bracket k Y.drawing.isPlanar_ofLinkDiagram)}
    (hψ : ∀ r B B', χ.f r B B' = ((ψ.f r) B B').1)
    (hψ' : ∀ r B B', χ'.f r B B' = ((ψ'.f r) B B').1)
    (h : ((HomotopyCategory.quotient _ _ ⋙ UpToSign.quotient _).map χ :
        X.dottedBracket k ⟶ Y.dottedBracket k) =
      (HomotopyCategory.quotient _ _ ⋙ UpToSign.quotient _).map χ') :
    Nonempty (Homotopy ψ ψ') ∨ Nonempty (Homotopy ψ (-ψ')) := by
  have hneg : ∀ r B B', (-χ').f r B B' = (((-ψ').f r) B B').1 :=
    fun r B B' => congrArg Neg.neg (hψ' r B B')
  refine ((Quotient.functor_map_eq_iff (signRel _) _ _).1 h).imp
    (fun e => nonempty_homotopy_gradedKhHom hψ hψ' (HomotopyCategory.homotopyOfEq _ _ e))
    fun e => nonempty_homotopy_gradedKhHom hψ hneg (HomotopyCategory.homotopyOfEq _ _ ?_)
  exact e.trans (Functor.map_neg _).symm

end DrawnDiagram

namespace LinkHomology.Movie

variable {k : Type*} [CommRing k] {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- If steps have formal maps with entries of their degree, the shifts counted, so have movies. -/
theorem exists_isFormalMovieMap_isHomogeneousMap
    (hhom : ∀ (D D' : LinkDiagram) (hD : (ofLinkDiagram D).IsPlanar)
      (hD' : (ofLinkDiagram D').IsPlanar) (s : MovieStep D D'),
      ∃ χ, s.IsFormalStepMap k hD hD' χ ∧ IsHomogeneousMap
        ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum + s.degree) χ)
    {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}
    (J : Movie T a V b V') (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar) :
    ∃ φ, J.IsFormalMovieMap k hD hD' φ ∧ IsHomogeneousMap
      ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum + J.degree) φ := by
  induction J with
  | nil =>
    refine ⟨𝟙 _, by simp only [IsFormalMovieMap], ?_⟩
    rw [Movie.degree, sub_self, add_zero]
    exact isHomogeneousMap_id _
  | cons init step _ _ _ ih =>
    have planar : ∀ {A E : LinkDiagram} {L L' : Link} {a b : ℝ} {V : A.Drawing L}
        {W : E.Drawing L'}, Movie T a V b W → (ofLinkDiagram E).IsPlanar :=
      fun {_ _ _ _ _ _ _ W} _ => W.isPlanar_ofLinkDiagram
    obtain ⟨ψ, hψ, hψd⟩ := ih (planar init)
    obtain ⟨χ, hχ, hχd⟩ := hhom _ _ (planar init) hD' step
    refine ⟨ψ ≫ χ, ?_, ?_⟩
    · simp only [IsFormalMovieMap]
      exact ⟨planar init, ψ, χ, hψ, hχ, rfl⟩
    · rw [Movie.degree]
      convert hψd.comp hχd using 1
      ring

end LinkHomology.Movie

namespace DrawnDiagram

variable {k : Type*} [CommRing k] {X Y : DrawnDiagram}

/-- The degree of a movie is the Euler characteristic of its cobordism. -/
theorem degree_eq_eulerCharacteristic {T : LinkCobordism X.link Y.link} (J : X.MovieBetween Y T) :
    J.degree = eulerCharacteristic T.carrier :=
  (⟨T, LinkCobordism.IsIsotopicRelBoundary.refl T, X.diagram, Y.diagram, X.drawing, Y.drawing,
    J⟩ : T.Representation).degree_eq_eulerCharacteristic

/-- Movies of isotopic cobordisms have one degree, the Euler characteristic. -/
theorem degree_eq_of_isIsotopicRelBoundary {T T' : LinkCobordism X.link Y.link}
    (hT : T.IsIsotopicRelBoundary T') (J : X.MovieBetween Y T) (J' : X.MovieBetween Y T') :
    J'.degree = J.degree :=
  ((⟨T', hT, X.diagram, Y.diagram, X.drawing, Y.drawing, J'⟩ :
      T.Representation).degree_eq_eulerCharacteristic).trans
    (degree_eq_eulerCharacteristic J).symm

/-- A movie has a map between graded brackets, of its degree. -/
theorem exists_isGradedMovieMap
    (hhom : ∀ (D D' : LinkDiagram) (hD : (ofLinkDiagram D).IsPlanar)
      (hD' : (ofLinkDiagram D').IsPlanar) (s : MovieStep D D'),
      ∃ χ, s.IsFormalStepMap k hD hD' χ ∧ IsHomogeneousMap
        ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum + s.degree) χ)
    {T : LinkCobordism X.link Y.link} (J : X.MovieBetween Y T) :
    ∃ ψ : X.GradedKhHom k Y J.degree, IsGradedMovieMap k J ψ := by
  obtain ⟨φ, hφ, hd⟩ := Movie.exists_isFormalMovieMap_isHomogeneousMap hhom J
    X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
  obtain ⟨ψ, hψ⟩ := exists_gradedKhHom_of_isHomogeneousMap φ hd
  exact ⟨ψ, rfl, φ, hφ, hψ⟩

/-- A map of a movie between graded brackets is a graded form of a map of the movie among dotted
cobordisms. -/
theorem IsGradedMovieMap.exists_isGradedFormOf {T : LinkCobordism X.link Y.link}
    {J : X.MovieBetween Y T} {d : ℤ} {ψ : X.GradedKhHom k Y d} (h : IsGradedMovieMap k J ψ) :
    ∃ g, IsDottedMovieMap k J g ∧ IsGradedFormOf k ψ g :=
  let ⟨_, φ, hφ, e⟩ := h
  ⟨_, ⟨φ, hφ, rfl⟩, (toDottedComplex k 0).map φ, fun r B B' => (e r B B').symm, rfl⟩

/-- Two graded forms of one class are homotopic up to sign. -/
theorem gradedFormOf_homotopic {d : ℤ} {f : X.dottedBracket k ⟶ Y.dottedBracket k}
    {ψ ψ' : X.GradedKhHom k Y d} (hψ : IsGradedFormOf k ψ f) (hψ' : IsGradedFormOf k ψ' f) :
    Nonempty (Homotopy ψ ψ') ∨ Nonempty (Homotopy ψ (-ψ')) :=
  let ⟨_, e, hf⟩ := hψ
  let ⟨_, e', hf'⟩ := hψ'
  nonempty_homotopy_or_neg_of_map_eq e e' (hf.symm.trans hf')

end DrawnDiagram

end Canon
