import Canon.Bridge.Proofs.BarNatan.IsotopyValue
import Canon.Bridge.Proofs.ClarkMorrisonWalker.LinkCategory
import Canon.Bridge.Proofs.Knot.Movie.CircleData
import Canon.Bridge.Proofs.Knot.Movie.ReidemeisterTracks
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepMovie
import Canon.Lemmas.Links3.Proofs.Movie.JoinedHalves

/-!
# Movies of codes are movies of drawn diagrams

Some proofs present a link cobordism by a movie of diagrams drawn on its slices
(`Canon.LinkCobordism.Representation`). The official movies are chains of codes with steps between
them, and frames place the codes on links (`Knot.Movie.Represents`). Each official movie of a
cobordism gives a representation of it that runs through the drawings of the same frames and has,
between two of them, the event of that step and nothing else but isotopies of the plane; also the
crossings and free circles correspond as the step says. So what is shown for all representations
holds for the official movies. That each representation comes from an official movie with the same
events is not claimed: official pieces are flat, while those of a representation may run through any
links over the disc of their event.

## Main definitions

* `Published3.Links.Movie.Shows`, `Published3.Links.Movie.Follows`: a movie of drawn diagrams shows
  a step, or follows a movie, of codes.

## Main results

* `Published3.Links.Movie.exists_representation`
-/

noncomputable section

open Set
open scoped Manifold

namespace Published3.Links.Movie

open Canon Canon.LinkHomology

section Readings

variable {L₀ L₁ M₀ M₁ L L' : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism M₀ M₁}
  {D D' : LinkDiagram} {a b : ℝ} {ψ : ℝ ≃o ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}

/-- The events of a step of a given kind: none if it is an isotopy of the plane. -/
def eventsOf (k : Knot.MoveKind) : List Knot.MoveKind := if k = .isotopy then [] else [k]

/-- The events of a movie in their order: the kinds of its steps, isotopies of the plane left
out. -/
def events : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'},
    Movie T a V b V' → List Knot.MoveKind
  | _, _, _, _, .nil _ => []
  | _, _, _, _, .cons init step _ _ _ => events init ++ eventsOf step.codeKind

/-- What becomes of the crossings and free circles in a movie: the relations of its steps, one after
the other. -/
def relations : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'},
    Movie T a V b V' → StepRel D D'
  | _, _, _, _, .nil _ => relabelRel (identityRelabelling D)
  | _, _, _, _, .cons init step _ _ _ => (relations init).comp step.stepRel

/-- A change of time keeps the events. -/
theorem events_alongTime : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'}
    (K : Movie T a V b V') (h : AgreesAlong T T' a b ψ),
    events (alongTime T' ψ K h) = events K
  | _, _, _, _, .nil _, _ => by simp only [alongTime, events]
  | _, _, _, _, .cons init _ lt _ _, h => by
    simp only [alongTime, events, events_alongTime init (h.mono le_rfl lt.le)]

/-- A change of time keeps the relations. -/
theorem relations_alongTime : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'}
    (K : Movie T a V b V') (h : AgreesAlong T T' a b ψ),
    relations (alongTime T' ψ K h) = relations K
  | _, _, _, _, .nil _, _ => by simp only [alongTime, relations]
  | _, _, _, _, .cons init _ lt _ _, h => by
    simp only [alongTime, relations, relations_alongTime init (h.mono le_rfl lt.le)]

/-- A change of time moves two movies, one after the other. -/
theorem alongTime_append (K : Movie T a V b V') : ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ}
    {V'' : D''.Drawing L''} (K' : Movie T b V' c V'') (h : AgreesAlong T T' a c ψ),
    alongTime T' ψ (K.append K') h =
      (alongTime T' ψ K (h.mono le_rfl K'.le)).append (alongTime T' ψ K' (h.mono K.le le_rfl))
  | _, _, _, _, .nil _, _ => by simp only [alongTime, Movie.append]
  | _, _, _, _, .cons init _ lt _ _, h => by
    simp only [alongTime, Movie.append, alongTime_append K init (h.mono le_rfl lt.le)]

/-- The events of two movies, one after the other. -/
theorem events_append (K : Movie T a V b V') : ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ}
    {V'' : D''.Drawing L''} (K' : Movie T b V' c V''),
    events (K.append K') = events K ++ events K'
  | _, _, _, _, .nil _ => by simp only [Movie.append, events, List.append_nil]
  | _, _, _, _, .cons init _ _ _ _ => by
    simp only [Movie.append, events, events_append K init, List.append_assoc]

/-- The relations of steps compose associatively. -/
theorem comp_assoc {C₀ C₁ C₂ C₃ : LinkDiagram} (R : StepRel C₀ C₁) (S : StepRel C₁ C₂)
    (U : StepRel C₂ C₃) : (R.comp S).comp U = R.comp (S.comp U) := by
  simp only [StepRel.comp, StepRel.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k l <;> apply propext <;> grind

/-- The relations of an isotopy that keeps all places. -/
theorem comp_identity {C₀ C₁ : LinkDiagram} (R : StepRel C₀ C₁) :
    R.comp (relabelRel (identityRelabelling C₁)) = R := by
  obtain ⟨_, _, _, _⟩ := R
  simp [StepRel.comp, relabelRel, identityRelabelling]

/-- The relations of an isotopy that keeps all places. -/
theorem identity_comp {C₀ C₁ : LinkDiagram} (R : StepRel C₀ C₁) :
    (relabelRel (identityRelabelling C₀)).comp R = R := by
  obtain ⟨_, _, _, _⟩ := R
  simp [StepRel.comp, relabelRel, identityRelabelling]

/-- The relations of two movies, one after the other. -/
theorem relations_append (K : Movie T a V b V') : ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ}
    {V'' : D''.Drawing L''} (K' : Movie T b V' c V''),
    relations (K.append K') = (relations K).comp (relations K')
  | _, _, _, _, .nil _ => by simp only [Movie.append, relations, comp_identity]
  | _, _, _, _, .cons init _ _ _ _ => by
    simp only [Movie.append, relations, relations_append K init, comp_assoc]

end Readings

section Stack

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {S S' : Knot.LinkCobordism L₀ L₁} {S'' : Knot.LinkCobordism L₁ L₂} {D₀ D₁ D₂ : LinkDiagram}
  {V₀ : D₀.Drawing L₀.toPeriodOne} {V₁ : D₁.Drawing L₁.toPeriodOne}
  {V₂ : D₂.Drawing L₂.toPeriodOne}

/-- Movies of the two parts of a stack, up to isotopy, are those of the two halves of a movie of the
stack, with all properties that a change of time keeps. -/
theorem exists_movies_stack
    {P : ∀ ⦃M₀ M₁ : Link⦄ ⦃W : LinkCobordism M₀ M₁⦄ ⦃a b : ℝ⦄, Movie W a V₀ b V₁ → Prop}
    {Q : ∀ ⦃M₀ M₁ : Link⦄ ⦃W : LinkCobordism M₀ M₁⦄ ⦃a b : ℝ⦄, Movie W a V₁ b V₂ → Prop}
    (hP : ∀ {M₀ M₁ N₀ N₁ : Link} {W : LinkCobordism M₀ M₁} {W' : LinkCobordism N₀ N₁} {a b : ℝ}
      {ψ : ℝ ≃o ℝ} (K : Movie W a V₀ b V₁) (h : AgreesAlong W W' a b ψ),
      P K → P (alongTime W' ψ K h))
    (hQ : ∀ {M₀ M₁ N₀ N₁ : Link} {W : LinkCobordism M₀ M₁} {W' : LinkCobordism N₀ N₁} {a b : ℝ}
      {ψ : ℝ ≃o ℝ} (K : Movie W a V₁ b V₂) (h : AgreesAlong W W' a b ψ),
      Q K → Q (alongTime W' ψ K h))
    (h : ∃ (T : LinkCobordism L₀.toPeriodOne L₁.toPeriodOne) (K : Movie T 0 V₀ 1 V₁),
      S.toSlab.IsIsotopicRelBoundary T ∧ P K)
    (h' : ∃ (T : LinkCobordism L₁.toPeriodOne L₂.toPeriodOne) (K : Movie T 0 V₁ 1 V₂),
      S''.toSlab.IsIsotopicRelBoundary T ∧ Q K) :
    ∃ (W : LinkCobordism L₀.toPeriodOne L₂.toPeriodOne) (t : ℝ) (A : Movie W 0 V₀ t V₁)
      (B : Movie W t V₁ 1 V₂), (S.stack S'').toSlab.IsIsotopicRelBoundary W ∧ P A ∧ Q B := by
  obtain ⟨T, K, hT, hK⟩ := h
  obtain ⟨T', K', hT', hK'⟩ := h'
  have hU : (S.stack S'').toSlab.HasHalves S.toSlab S''.toSlab :=
    Knot.LinkCobordism.toSlab_stack_spec S S''
  obtain ⟨W, ψ, ψ', hW, hψ, hψ', h0, h1, h0', h1'⟩ :=
    exists_isotopic_alongHalves hU S.isCollared_toSlab S''.isCollared_toSlab hT hT'
  have key : ∀ a m m' b : ℝ, a = 0 → b = 1 → m' = m → ∀ (A : Movie W a V₀ m V₁)
      (B : Movie W m' V₁ b V₂), P A → Q B → ∃ (t : ℝ) (A : Movie W 0 V₀ t V₁)
        (B : Movie W t V₁ 1 V₂), P A ∧ Q B := by
    rintro a m m' b rfl rfl rfl A B hA hB
    exact ⟨_, A, B, hA, hB⟩
  obtain ⟨t, A, B, hA, hB⟩ := key _ _ _ _ h0 h1' (h0'.trans h1.symm) _ _ (hP K hψ hK)
    (hQ K' hψ' hK')
  exact ⟨W, t, A, B, hW, hA, hB⟩

/-- Up to isotopy the cobordism has a movie between the two drawings with the given events and
relations. -/
def HasMovie (S : Knot.LinkCobordism L₀ L₁) (V₀ : D₀.Drawing L₀.toPeriodOne)
    (V₁ : D₁.Drawing L₁.toPeriodOne) (l : List Knot.MoveKind) (R : StepRel D₀ D₁) : Prop :=
  ∃ (T : LinkCobordism L₀.toPeriodOne L₁.toPeriodOne) (K : Movie T 0 V₀ 1 V₁),
    S.toSlab.IsIsotopicRelBoundary T ∧ events K = l ∧ relations K = R

variable {l l' : List Knot.MoveKind} {R : StepRel D₀ D₁} {R' : StepRel D₁ D₂}

/-- The movies of a cobordism are those of its isotopy class. -/
theorem HasMovie.of_isotopicB (h : HasMovie S V₀ V₁ l R) (hS : S'.IsotopicB S) :
    HasMovie S' V₀ V₁ l R := by
  obtain ⟨T, K, hT, hK⟩ := h
  exact ⟨T, K, (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS).trans hT, hK⟩

/-- A stack has the movies of its parts, one after the other. -/
theorem HasMovie.stack (h : HasMovie S V₀ V₁ l R) (h' : HasMovie S'' V₁ V₂ l' R') :
    HasMovie (S.stack S'') V₀ V₂ (l ++ l') (R.comp R') := by
  obtain ⟨W, t, A, B, hW, ⟨rfl, rfl⟩, rfl, rfl⟩ := exists_movies_stack
    (P := fun _ _ _ _ _ K => events K = l ∧ relations K = R)
    (Q := fun _ _ _ _ _ K => events K = l' ∧ relations K = R')
    (fun K h hK => by rwa [events_alongTime, relations_alongTime])
    (fun K h hK => by rwa [events_alongTime, relations_alongTime]) h h'
  exact ⟨W, A.append B, hW, events_append A B, relations_append A B⟩

/-- A step that is swept out from the beginning to the end is a movie. -/
theorem HasMovie.of_isSweptOut {T : LinkCobordism L₀.toPeriodOne L₁.toPeriodOne}
    (hT : S.toSlab.IsIsotopicRelBoundary T) {step : MovieStep D₀ D₁}
    (h : step.IsSweptOut T 0 1 V₀ V₁) :
    HasMovie S V₀ V₁ (eventsOf step.codeKind) step.stepRel :=
  ⟨T, (Movie.nil V₀).cons step zero_lt_one T.slice_one h, hT, by simp [events],
    by simp only [relations, identity_comp]⟩

/-- Between matched drawings of its link a product cobordism has a movie without events. -/
theorem hasMovie_cylinder {D D' : LinkDiagram} {V : D.Drawing L₀.toPeriodOne}
    {V' : D'.Drawing L₀.toPeriodOne} (M : D.Relabelling D')
    (hM : V.IsMatched V' M.crossing M.circle) :
    HasMovie (Knot.LinkCobordism.cylinder L₀) V V' [] (relabelRel M) := by
  have hP : (Knot.LinkCobordism.cylinder L₀).toSlab.IsIsotopicRelBoundary
      (LinkCobordism.product L₀.toPeriodOne) := Knot.LinkCobordism.toSlab_cylinder L₀ ▸ .refl _
  exact HasMovie.of_isSweptOut hP (step := .relabel M)
    (LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one
      (fun _ hτ => LinkCobordism.isSliceAt_product _ hτ)
      (fun c => by simp only [LinkDiagram.Drawing.crossingPoint, hM.1 c true]) hM.2)

/-- Exchanging the drawings at the ends for matched ones. -/
theorem HasMovie.changeDrawings (h : HasMovie S V₀ V₁ l R) {D₀' D₁' : LinkDiagram}
    {V₀' : D₀'.Drawing L₀.toPeriodOne} {V₁' : D₁'.Drawing L₁.toPeriodOne}
    (M₀ : D₀'.Relabelling D₀) (h₀ : V₀'.IsMatched V₀ M₀.crossing M₀.circle)
    (M₁ : D₁.Relabelling D₁') (h₁ : V₁.IsMatched V₁' M₁.crossing M₁.circle) :
    HasMovie S V₀' V₁' l (((relabelRel M₀).comp R).comp (relabelRel M₁)) := by
  have := (((hasMovie_cylinder M₀ h₀).stack (h.stack (hasMovie_cylinder M₁ h₁))).of_isotopicB
    (Knot.LinkCobordism.isotopic_cylinder_stack _)).of_isotopicB
    (Knot.LinkCobordism.isotopic_stack_cylinder S)
  rwa [List.append_nil, List.nil_append, ← comp_assoc] at this

end Stack

section Frames

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- An isotopy of the plane that keeps all darts and free loops has a movie without events. -/
theorem hasMovie_of_isPlanarIsotopy {F' : Knot.Frame X} {I : Knot.LinkCobordism F.link F'.link}
    (h : Knot.IsPlanarIsotopy F F' I) :
    HasMovie I F.toDrawing F'.toDrawing [] (relabelRel (identityRelabelling _)) := by
  obtain ⟨T, hT, hw⟩ := h.isPlainIsotopy
  exact HasMovie.of_isSweptOut (V₀ := F.toDrawing) (V₁ := F'.toDrawing) hT
    (step := .relabel (identityRelabelling _)) hw

/-- The elementary cobordism of a step has a movie with the event of the step and the relations of a
move that underlies it. -/
theorem exists_hasMovie (h : s.IsRealizedBy F G E) :
    ∃ μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2), μ.UnderliesOffTriangle s ∧
      HasMovie E F.toDrawing G.toDrawing (eventsOf s.kind) μ.stepRel := by
  have hoff : ∀ {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)},
      μ.Underlies s → μ.UnderliesOffTriangle s := fun h =>
    ⟨h.1, fun x y => (h.2.1 x y).1, fun x y hc hy _ => (h.2.1 x y).2 ⟨hc, hy⟩, h.2.2⟩
  unfold Knot.MovieStep.IsRealizedBy at h
  split at h <;> rename_i hk <;> rw [hk]
  · obtain ⟨M, hw, hdart, hloop, hld, hdl⟩ := h.exists_relabelling
    refine ⟨⟨_, _, identityRelabelling _, .relabel M, identityRelabelling _⟩, hoff ?_, ?_⟩
    · simp only [DressedStep.Underlies, DressedStep.stepRel_of_refl]
      refine ⟨hk.symm, fun x y => ?_, fun k l => (hloop k l).trans eq_comm,
        fun k y => iff_of_false (hld _ _) id, fun x l => iff_of_false (hdl _ _) id⟩
      rw [hdart]
      exact ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂⟩
    · rw [DressedStep.stepRel_of_refl]
      exact HasMovie.of_isSweptOut (.refl _) (step := .relabel M) hw
  · obtain ⟨μ, V, V', h₀, h₁, hw, hμ⟩ := h.exists_dressedStep hk
    refine ⟨μ, hμ, ?_⟩
    rw [← hk, ← hμ.1]
    exact (HasMovie.of_isSweptOut (.refl _) hw).changeDrawings μ.pre h₀ μ.post h₁
  · obtain ⟨T, b, L, W, M, hT, hb0, hb1, hL, hw₁, hw₂, hμ⟩ := h.exists_underlies hk
    exact ⟨_, hoff hμ, T, ((Movie.nil _).cons _ hb0 hL hw₁).cons _ hb1 T.slice_one hw₂, hT,
      by simp [events, eventsOf, MovieStep.codeKind], by simp only [relations]; rfl⟩
  · obtain ⟨T, a, L, W, M, hT, ha0, ha1, hL, hw₁, hw₂, hμ⟩ := h.exists_underlies hk
    exact ⟨_, hoff hμ, T, ((Movie.nil _).cons _ ha0 hL hw₁).cons _ ha1 T.slice_one hw₂, hT,
      by simp [events, eventsOf, MovieStep.codeKind], by
        simp only [relations, DressedStep.stepRel, comp_identity, identity_comp]; rfl⟩
  · obtain ⟨T, a, c, C, band, L, L', V, V', pre, post, hT, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃,
      hμ⟩ := h.exists_underlies hk
    exact ⟨_, hoff hμ, T, (((Movie.nil _).cons _ ha hL hw₁).cons _ hac hL' hw₂).cons _ hc
      T.slice_one hw₃, hT, by simp [events, eventsOf, MovieStep.codeKind], by
        simp only [relations, DressedStep.stepRel, identity_comp]; rfl⟩

variable {M₀ M₁ N₀ N₁ : Link} {T : LinkCobordism M₀ M₁} {T' : LinkCobordism N₀ N₁} {a b : ℝ}
  {ψ : ℝ ≃o ℝ}

/-- The movie `K` between the drawings of two frames shows the step `s` between their codes: it has
the event of `s` and besides it isotopies of the plane only, and the crossings and free circles
correspond as in `s`. -/
def Shows (K : Movie T a F.toDrawing b G.toDrawing) (s : Knot.MovieStep X Y) : Prop :=
  events K = eventsOf s.kind ∧ ∃ μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2),
    μ.UnderliesOffTriangle s ∧ relations K = μ.stepRel

/-- A change of time keeps the step that is shown. -/
theorem Shows.alongTime {K : Movie T a F.toDrawing b G.toDrawing} (h : AgreesAlong T T' a b ψ)
    (hK : Shows K s) : Shows (alongTime T' ψ K h) s := by
  rwa [Shows, events_alongTime, relations_alongTime]

/-- A cobordism that shows a step of codes has, up to isotopy, a movie that shows it. -/
theorem exists_shows (h : s.IsShownBy F G E) :
    ∃ (T : LinkCobordism F.link.toPeriodOne G.link.toPeriodOne)
      (K : Movie T 0 F.toDrawing 1 G.toDrawing), E.toSlab.IsIsotopicRelBoundary T ∧ Shows K s := by
  obtain ⟨F', G', I, E', I', hI, hE, hI', hiso⟩ := h
  obtain ⟨μ, hμ, hK⟩ := exists_hasMovie hE
  obtain ⟨T, K, hT, hev, hrel⟩ := (((hasMovie_of_isPlanarIsotopy hI).stack hK).stack
    (hasMovie_of_isPlanarIsotopy hI')).of_isotopicB hiso
  exact ⟨T, K, hT, by simpa using hev, μ, hμ, by rw [hrel, identity_comp, comp_identity]⟩

end Frames

/-- The movie `K` of drawn diagrams follows the movie `m` of codes with the frames `F₀`, `J`, `F₁`:
it runs through the drawings of these frames in their order, and between two of them it shows the
step of `m` there. -/
def Follows : ∀ {X Z : Σ P : Diagram.PD, P.Orientation}, Knot.Movie X Z → ∀ (F₀ : Knot.Frame X),
    List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y) → ∀ (F₁ : Knot.Frame Z)
      {M₀ M₁ : Link} {T : LinkCobordism M₀ M₁} {a b : ℝ},
      Movie T a F₀.toDrawing b F₁.toDrawing → Prop
  | _, _, @Quiver.Path.nil _ Knot.movieQuiver _, F₀, J, F₁, _, _, _, _, _, K =>
    J = [] ∧ F₀ = F₁ ∧ events K = [] ∧ relations K = relabelRel (identityRelabelling _)
  | _, _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ (@Quiver.Path.nil _ Knot.movieQuiver _) s,
      _, J, _, _, _, _, _, _, K =>
    J = [] ∧ Shows K s
  | _, _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _
      (@Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s') s, F₀, J, F₁, _, _, T, a, b, K =>
    ∃ (J' : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y)) (G : Knot.Frame _) (t : ℝ)
      (K₁ : Movie T a F₀.toDrawing t G.toDrawing) (K₂ : Movie T t G.toDrawing b F₁.toDrawing),
      J = J' ++ [⟨_, G⟩] ∧
        Follows (@Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s') F₀ J' G K₁ ∧ Shows K₂ s ∧
        K = K₁.append K₂

/-- A change of time keeps the movie that is followed. -/
theorem Follows.alongTime {X : Σ P : Diagram.PD, P.Orientation} {F₀ : Knot.Frame X} :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation} {m : Knot.Movie X Z}
      {J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y)} {F₁ : Knot.Frame Z}
      {M₀ M₁ N₀ N₁ : Link} {T : LinkCobordism M₀ M₁} {T' : LinkCobordism N₀ N₁} {a b : ℝ}
      {ψ : ℝ ≃o ℝ} {K : Movie T a F₀.toDrawing b F₁.toDrawing} (h : AgreesAlong T T' a b ψ),
      Follows m F₀ J F₁ K → Follows m F₀ J F₁ (alongTime T' ψ K h)
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, _, _, _, _, _, _, _, _, _, _, _, K, h, hK => by
    unfold Follows at hK ⊢
    rwa [events_alongTime, relations_alongTime]
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ (@Quiver.Path.nil _ Knot.movieQuiver _) s,
      _, _, _, _, _, _, _, _, _, _, _, K, h, hK => by
    unfold Follows at hK ⊢
    exact ⟨hK.1, hK.2.alongTime h⟩
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _
      (@Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s') s,
      _, _, _, _, _, _, _, _, _, _, ψ, K, h, hK => by
    unfold Follows at hK ⊢
    obtain ⟨J', G, t, K₁, K₂, hJ, h₁, h₂, rfl⟩ := hK
    exact ⟨J', G, ψ t, _, _, hJ, Follows.alongTime (h.mono le_rfl K₂.le) h₁,
      h₂.alongTime (h.mono K₁.le le_rfl), alongTime_append K₁ K₂ h⟩

/-- Up to isotopy a cobordism that a movie of codes represents has a movie of drawn diagrams that
follows it. -/
theorem exists_follows {X : Σ P : Diagram.PD, P.Orientation} {F₀ : Knot.Frame X} :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation} {m : Knot.Movie X Z}
      {J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y)} {F₁ : Knot.Frame Z}
      {S : Knot.LinkCobordism F₀.link F₁.link}, m.Represents F₀ J F₁ S →
      ∃ (T : LinkCobordism F₀.link.toPeriodOne F₁.link.toPeriodOne)
        (K : Movie T 0 F₀.toDrawing 1 F₁.toDrawing), S.toSlab.IsIsotopicRelBoundary T ∧
          Follows m F₀ J F₁ K
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, J, F₁, S, h => by
    obtain ⟨hJ, rfl, hS⟩ := (Knot.Movie.represents_nil F₀ F₁ J S).1 h
    obtain ⟨T, K, hT, hev, hrel⟩ := (hasMovie_cylinder (V := F₀.toDrawing) (V' := F₀.toDrawing)
      (identityRelabelling _) ⟨fun _ _ => rfl, fun _ => rfl⟩).of_isotopicB hS
    refine ⟨T, K, hT, ?_⟩
    unfold Follows
    exact ⟨hJ, rfl, hev, hrel⟩
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ (@Quiver.Path.nil _ Knot.movieQuiver _) s,
      J, F₁, S, h => by
    obtain ⟨hJ, hs⟩ := (Knot.Movie.represents_single s F₀ J F₁ S).1 h
    obtain ⟨T, K, hT, hK⟩ := exists_shows hs
    refine ⟨T, K, hT, ?_⟩
    unfold Follows
    exact ⟨hJ, hK⟩
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _
      (@Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s') s, J, F₁, S, h => by
    obtain ⟨J', G, S₁, E, hJ, h₁, hE, hS⟩ :=
      (Knot.Movie.represents_snoc_snoc m s' s F₀ J F₁ S).1 h
    obtain ⟨W, t, A, B, hW, hA, hB⟩ := exists_movies_stack
      (P := fun _ _ _ _ _ K => Follows (@Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s') F₀ J' G K)
      (Q := fun _ _ _ _ _ K => Shows K s) (fun _ h hK => hK.alongTime h)
      (fun _ h hK => hK.alongTime h) (exists_follows h₁) (exists_shows hE)
    refine ⟨W, A.append B, (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS).trans hW, ?_⟩
    unfold Follows
    exact ⟨J', G, t, A, B, hJ, hA, hB, rfl⟩

/-- **Movies of codes give representations.**  If a movie of codes with its frames represents a link
cobordism, then the cobordism has a representation whose movie follows it, from the drawing of the
first frame to that of the last. -/
theorem exists_representation {X Z : Σ P : Diagram.PD, P.Orientation} {m : Knot.Movie X Z}
    {F₀ : Knot.Frame X} {J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Knot.Frame Y)}
    {F₁ : Knot.Frame Z} {S : Knot.LinkCobordism F₀.link F₁.link} (h : m.Represents F₀ J F₁ S) :
    ∃ (R : S.toSlab.Representation) (K : Movie R.sweptSurface 0 F₀.toDrawing 1 F₁.toDrawing),
      R = ⟨R.sweptSurface, R.isotopic, _, _, F₀.toDrawing, F₁.toDrawing, K⟩ ∧
        Follows m F₀ J F₁ K := by
  obtain ⟨T, K, hT, hK⟩ := exists_follows h
  exact ⟨⟨T, hT, _, _, F₀.toDrawing, F₁.toDrawing, K⟩, K, rfl, hK⟩

end Published3.Links.Movie
