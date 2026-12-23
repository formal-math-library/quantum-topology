import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Descent
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChangeRing
import Canon.Other.Proofs.LinkHomology.BarNatan.DottedFunctoriality

/-!
# Maps of movies over any ring and among dotted cobordisms

If any two formal maps of one step are homotopic, then every formal map of a movie is homotopic
to any other one with its coefficients changed. So what holds up to homotopy and sign of the
formal maps of movies over the integers holds over every ring, and with them among dotted
cobordisms.

## Main results

* `Canon.BarNatan.existsUnique_dottedKh_functor`: the functor among dotted cobordisms.
-/

noncomputable section

namespace Canon

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

namespace LinkHomology.Movie

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {L₀ L₁ : Link}
  {T : LinkCobordism L₀ L₁}

/-- If formal maps of a step are homotopic, a formal map of a movie with its coefficients changed
is homotopic to every formal map over the other ring. -/
theorem nonempty_homotopy_changeRingHom
    (hstep : ∀ (D D' : LinkDiagram) (hD : (ofLinkDiagram D).IsPlanar)
      (hD' : (ofLinkDiagram D').IsPlanar) (s : MovieStep D D') (φ φ' : _),
      s.IsFormalStepMap S hD hD' φ → s.IsFormalStepMap S hD hD' φ' → Nonempty (Homotopy φ φ'))
    {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}
    {J : Movie T a V b V'} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'}
    {ψ : (ofLinkDiagram D).bracket S hD ⟶ (ofLinkDiagram D').bracket S hD'}
    (hφ : J.IsFormalMovieMap R hD hD' φ) (hψ : J.IsFormalMovieMap S hD hD' ψ) :
    Nonempty (Homotopy (changeRingHom f φ) ψ) := by
  induction J with
  | nil =>
    simp only [IsFormalMovieMap] at hφ hψ
    rw [hφ, hψ, changeRingHom_id]
    exact ⟨Homotopy.refl _⟩
  | cons init step _ _ _ ih =>
    simp only [IsFormalMovieMap] at hφ hψ
    obtain ⟨hE, φ₁, φ₂, h₁, h₂, rfl⟩ := hφ
    obtain ⟨_, ψ₁, ψ₂, g₁, g₂, rfl⟩ := hψ
    obtain ⟨A⟩ := ih h₁ g₁
    obtain ⟨B⟩ := hstep _ _ hE _ step _ _ (h₂.changeRing f) g₂
    rw [changeRingHom_comp]
    exact ⟨A.comp B⟩

end LinkHomology.Movie

namespace BarNatan

variable {k : Type*} [CommRing k]

/-- Maps equal up to homotopy and sign are homotopic up to sign. -/
theorem homotopic_of_toKobUpToSign_map_eq {K L : CochainComplex (Mat_ (UndottedCob k 0)) ℤ}
    {φ ψ : K ⟶ L} (h : (toKobUpToSign k).map φ = (toKobUpToSign k).map ψ) :
    Nonempty (Homotopy φ ψ) ∨ Nonempty (Homotopy φ (-ψ)) :=
  ((Quotient.functor_map_eq_iff (signRel _) _ _).1 h).imp
    (fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩)
    fun h => ⟨HomotopyCategory.homotopyOfEq _ _ (h.trans (Functor.map_neg _).symm)⟩

/-- Maps equal up to homotopy and sign stay so among dotted cobordisms. -/
theorem toDottedKobUpToSign_map_eq {K L : CochainComplex (Mat_ (UndottedCob k 0)) ℤ}
    {φ ψ : K ⟶ L} (h : (toKobUpToSign k).map φ = (toKobUpToSign k).map ψ) :
    (toDottedKobUpToSign k).map φ = (toDottedKobUpToSign k).map ψ := by
  refine (Quotient.functor_map_eq_iff (signRel _) _ _).2 ?_
  rcases homotopic_of_toKobUpToSign_map_eq h with H | H <;> obtain ⟨H⟩ := H
  · exact .inl (HomotopyCategory.eq_of_homotopy _ _
      ((UndottedCob.toDotted k 0).mapMat_.mapHomotopy H))
  · refine .inr ((HomotopyCategory.eq_of_homotopy _ _
      ((UndottedCob.toDotted k 0).mapMat_.mapHomotopy H)).trans ?_)
    exact (congrArg (HomotopyCategory.quotient _ _).map
      (((UndottedCob.toDotted k 0).mapMat_.mapHomologicalComplex _).map_neg)).trans
      (Functor.map_neg _)

variable (k)
variable
  (hstep : ∀ (D D' : LinkDiagram) (hD : (ofLinkDiagram D).IsPlanar)
    (hD' : (ofLinkDiagram D').IsPlanar) (s : MovieStep D D') (φ φ' : _),
    s.IsFormalStepMap k hD hD' φ → s.IsFormalStepMap k hD hD' φ' → Nonempty (Homotopy φ φ'))
  (hmap : ∀ (X Y : DrawnDiagram) (hX : (ofLinkDiagram X.diagram).IsPlanar)
    (hY : (ofLinkDiagram Y.diagram).IsPlanar) (T : LinkCobordism X.link Y.link)
    (J : Movie T 0 X.drawing 1 Y.drawing), ∃ φ, J.IsFormalMovieMap ℤ hX hY φ)

include hmap in
/-- Every movie has a formal map over every ring. -/
theorem exists_formalMovieMap_of_int (X Y : DrawnDiagram)
    (hX : (ofLinkDiagram X.diagram).IsPlanar) (hY : (ofLinkDiagram Y.diagram).IsPlanar)
    (T : LinkCobordism X.link Y.link) (J : Movie T 0 X.drawing 1 Y.drawing) :
    ∃ φ, J.IsFormalMovieMap k hX hY φ :=
  let ⟨_, hφ⟩ := hmap X Y hX hY T J
  ⟨_, hφ.changeRing (Int.castRingHom k)⟩

variable
  (hiso : ∀ (X Y : DrawnDiagram) (hX : (ofLinkDiagram X.diagram).IsPlanar)
    (hY : (ofLinkDiagram Y.diagram).IsPlanar) (T T' : LinkCobordism X.link Y.link),
    T.IsIsotopicRelBoundary T' →
      ∀ (J : Movie T 0 X.drawing 1 Y.drawing) (J' : Movie T' 0 X.drawing 1 Y.drawing) (φ φ' : _),
        J.IsFormalMovieMap ℤ hX hY φ → J'.IsFormalMovieMap ℤ hX hY φ' →
          (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ')

include hstep hmap hiso in
/-- Movies of isotopic cobordisms have formal maps over every ring that are homotopic up to
sign. -/
theorem formalMovieMap_homotopic_of_int (X Y : DrawnDiagram)
    (hX : (ofLinkDiagram X.diagram).IsPlanar) (hY : (ofLinkDiagram Y.diagram).IsPlanar)
    (T T' : LinkCobordism X.link Y.link) (hT : T.IsIsotopicRelBoundary T')
    (J : Movie T 0 X.drawing 1 Y.drawing) (J' : Movie T' 0 X.drawing 1 Y.drawing) (ψ ψ' : _)
    (hψ : J.IsFormalMovieMap k hX hY ψ) (hψ' : J'.IsFormalMovieMap k hX hY ψ') :
    Nonempty (Homotopy ψ ψ') ∨ Nonempty (Homotopy ψ (-ψ')) := by
  let f := Int.castRingHom k
  obtain ⟨φ, hφ⟩ := hmap X Y hX hY T J
  obtain ⟨φ', hφ'⟩ := hmap X Y hX hY T' J'
  obtain ⟨A⟩ := Movie.nonempty_homotopy_changeRingHom f hstep hφ hψ
  obtain ⟨A'⟩ := Movie.nonempty_homotopy_changeRingHom f hstep hφ' hψ'
  rcases homotopic_of_toKobUpToSign_map_eq (hiso X Y hX hY T T' hT J J' φ φ' hφ hφ') with H | H <;>
    obtain ⟨H⟩ := H
  · exact .inl ⟨A.symm.trans ((changeRingHomotopy f H).trans A')⟩
  · refine .inr ⟨A.symm.trans ((changeRingHomotopy f H).trans ?_)⟩
    refine (Homotopy.ofEq (changeRingHom_neg f φ')).trans ?_
    exact ((Homotopy.ofEq (neg_one_zsmul _).symm).trans (A'.smul (-1 : ℤ))).trans
      (Homotopy.ofEq (neg_one_zsmul _))

include hstep hmap hiso in
/-- Movies of isotopic cobordisms have one map among dotted cobordisms. -/
theorem isDottedMovieMap_unique_of_int (X Y : DrawnDiagram) (T T' : LinkCobordism X.link Y.link)
    (hT : T.IsIsotopicRelBoundary T') (J : X.MovieBetween Y T) (J' : X.MovieBetween Y T')
    {g g' : X.dottedBracket k ⟶ Y.dottedBracket k} (hg : DrawnDiagram.IsDottedMovieMap k J g)
    (hg' : DrawnDiagram.IsDottedMovieMap k J' g') : g = g' := by
  obtain ⟨φ, hφ, rfl⟩ := hg
  obtain ⟨φ', hφ', rfl⟩ := hg'
  exact toDottedKobUpToSign_map_eq (toKobUpToSign_map_eq
    (formalMovieMap_homotopic_of_int k hstep hmap hiso X Y _ _ T T' hT J J' φ φ' hφ hφ'))

include hstep hmap hiso in
/-- Exactly one functor sends the class of a cobordism to the dotted map of each of its movies. -/
theorem existsUnique_dottedKh_functor :
    ∃! G : ∀ X Y : DrawnDiagram, (X ⟶ Y) → (X.dottedBracket k ⟶ Y.dottedBracket k),
      (∀ X, G X X (𝟙 X) = 𝟙 _) ∧
      (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), G X Z (f ≫ g) = G X Y f ≫ G Y Z g) ∧
      ∀ (X Y : DrawnDiagram) (S : CollaredCobordism X.link Y.link) (T : _),
        S.toLinkCobordism.IsIsotopicRelBoundary T →
        ∀ J : X.MovieBetween Y T, DrawnDiagram.IsDottedMovieMap k J (G X Y S.toHom) := by
  have hp : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).IsPlanar :=
    fun X => X.drawing.isPlanar_ofLinkDiagram
  obtain ⟨Kh, ⟨hid, hcomp, hKh⟩, -⟩ := existsUnique_formalKh_functor
    (exists_formalMovieMap_of_int k hmap) fun X Y hX hY T T' hT J J' φ φ' hφ hφ' =>
      toKobUpToSign_map_eq (formalMovieMap_homotopic_of_int k hstep hmap hiso X Y hX hY T T' hT
        J J' φ φ' hφ hφ')
  choose φ hφ using show ∀ X Y (f : X ⟶ Y), ∃ φ, (toKobUpToSign k).map φ = Kh X Y f from
    fun X Y f => by
      obtain ⟨g, hg⟩ := (Quotient.functor (signRel _)).map_surjective (Kh X Y f)
      obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
      exact ⟨φ, hg⟩
  let G : ∀ X Y : DrawnDiagram, (X ⟶ Y) → (X.dottedBracket k ⟶ Y.dottedBracket k) := fun X Y f =>
    (toDottedKobUpToSign k).map (φ X Y f)
  have hG : ∀ X Y f ψ, (toKobUpToSign k).map ψ = Kh X Y f →
      G X Y f = (toDottedKobUpToSign k).map ψ :=
    fun X Y f ψ h => toDottedKobUpToSign_map_eq ((hφ X Y f).trans h.symm)
  refine ⟨G, ⟨fun X => ?_, fun X Y Z f g => ?_, ?_⟩, ?_⟩
  · exact (hG X X _ (𝟙 _) (((toKobUpToSign k).map_id _).trans (hid X).symm)).trans
      ((toDottedKobUpToSign k).map_id _)
  · refine (hG X Z _ (φ X Y f ≫ φ Y Z g) ?_).trans ((toDottedKobUpToSign k).map_comp _ _)
    exact ((toKobUpToSign k).map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (hφ X Y f) (hφ Y Z g)).trans (hcomp X Y Z f g).symm)
  · intro X Y S T hT J
    obtain ⟨ψ, hψ⟩ := exists_formalMovieMap_of_int k hmap X Y (hp X) (hp Y) T J
    exact ⟨ψ, hψ, hG X Y _ ψ (hKh X Y (hp X) (hp Y) S T hT J ψ hψ).symm⟩
  · rintro G' ⟨-, -, hG'⟩
    funext X Y f
    induction f using Quotient.inductionOn with | _ S => ?_
    obtain ⟨T, -, hT, ⟨J⟩⟩ :=
      LinkCobordism.exists_isotopic_collared_movie S.isCollared X.drawing Y.drawing
    have hT' := LinkCobordism.IsIsotopicRelCollars.isIsotopicRelBoundary hT
    obtain ⟨ψ, hψ, e⟩ := hG' X Y S T hT' J
    exact e.trans (hG X Y _ ψ (hKh X Y (hp X) (hp Y) S T hT' J ψ hψ).symm).symm

end BarNatan

end Canon
