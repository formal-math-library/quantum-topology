import Canon.Other.Proofs.LinkHomology.Khovanov.Movie
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.LinkHomology.MorseMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Move

/-!
# The chain maps of movies

A movie that lasts begins and ends at slices of its cobordism, and two movies that meet may be run
one after the other. Drawn diagrams are planar, so a chain map of a step is a chain map of the
degree of the step and a chain map of a movie one of the degree of the movie.
-/

namespace Canon

/-- A drawn diagram is planar. -/
theorem LinkDiagram.Drawing.isPlanar {D : LinkDiagram} {L : Link} (V : D.Drawing L) : D.IsPlanar :=
  V.toVisits.isProjectionOf.isPlanar

/-- A sweep begins with the slice, as an oriented link. -/
theorem LinkCobordism.Sweep.isSliceAt_left {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁}
    {a b : ℝ} (γ : T.Sweep a b L L') : T.IsSliceAt a L := by
  obtain ⟨himg, hpos⟩ := γ.isSliceAt a (Set.left_mem_Icc.2 γ.le)
  have hc : ∀ i, (γ.link a).curve (γ.component a i) = L.curve i :=
    fun i => funext (γ.start_eq i)
  refine ⟨himg.trans ?_, fun i s => hc i ▸ hpos (γ.component a i) s⟩
  ext x
  simp only [Link.image, Set.mem_iUnion]
  rw [← (γ.component a).exists_congr_right]
  simp only [hc]

namespace LinkHomology

variable {R : Type*} [CommRing R] {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A chain map of a step between drawn diagrams has the degree of the step. -/
theorem MovieStep.IsStepMap.isKhovanovChainMap {D D' : LinkDiagram} {step : MovieStep D D'}
    {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (h : step.IsStepMap R φ) (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    IsKhovanovChainMap R D D' step.degree φ := by
  cases step with
  | relabel M => exact h ▸ isKhovanovChainMap_relabelChains M hD hD'
  | move m => exact h.1
  | unmove m => exact h.1
  | birth => exact h ▸ isKhovanovChainMap_birthChains
  | death => exact h ▸ isKhovanovChainMap_deathChains
  | saddle _ b => exact h ▸ isKhovanovChainMap_saddleChains b hD hD'

namespace Movie

variable {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}

/-- A movie runs forwards in time. -/
theorem le : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'},
    Movie T a V b V' → a ≤ b
  | _, _, _, _, .nil _ => le_rfl
  | _, _, _, _, .cons init _ lt _ _ => init.le.trans lt.le

/-- A movie whose two times differ ends at a slice of the cobordism. -/
theorem isSliceAt (m : Movie T a V b V') (h : a ≠ b) : T.IsSliceAt b L' := by
  cases m with
  | nil => exact absurd rfl h
  | cons _ _ _ hs _ => exact hs

/-- A step that is swept out begins at a slice. -/
theorem _root_.Canon.LinkHomology.MovieStep.IsSweptOut.isSliceAt_left {step : MovieStep D D'}
    (h : step.IsSweptOut T a b V V') : T.IsSliceAt a L := by
  cases step with
  | relabel M => exact h.choose.isSliceAt_left
  | move m => obtain ⟨_, _, ⟨_, γ, _⟩, _⟩ := h; exact γ.isSliceAt_left
  | unmove m => obtain ⟨_, _, ⟨_, γ, _⟩, _⟩ := h; exact γ.isSliceAt_left
  | birth => exact h.1.1
  | death => exact h.1.1
  | saddle => exact h.1.1

/-- A movie whose two times differ begins at a slice of the cobordism. -/
theorem isSliceAt_left : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'},
    Movie T a V b V' → a ≠ b → T.IsSliceAt a L
  | _, _, _, _, .nil _, h => absurd rfl h
  | _, _, _, _, .cons (.nil _) _ _ _ hs, _ => hs.isSliceAt_left
  | _, _, _, _, .cons (.cons init step lt hc hs) _ _ _ _, _ =>
    isSliceAt_left (.cons init step lt hc hs) (ne_of_lt (init.le.trans_lt lt))

/-- Two movies that meet, one after the other. -/
def append {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'} (m : Movie T a V b V') :
    ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ} {W : D''.Drawing L''},
      Movie T b V' c W → Movie T a V c W
  | _, _, _, _, .nil _ => m
  | _, _, _, _, .cons init step lt hs h => (m.append init).cons step lt hs h

/-- The degrees of two movies add. -/
theorem degree_append (m : Movie T a V b V') :
    ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ} {W : D''.Drawing L''} (m' : Movie T b V' c W),
      (m.append m').degree = m.degree + m'.degree
  | _, _, _, _, .nil _ => by rw [append, degree, add_zero]
  | _, _, _, _, .cons init step lt hs h => by
    rw [append, degree, degree, degree_append m init, add_assoc]

/-- The chain maps of two movies compose. -/
theorem isMovieMap_append_iff (m : Movie T a V b V') :
    ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ} {W : D''.Drawing L''} (m' : Movie T b V' c W)
      (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
        (KhovanovGenerator D''.toUnorientedDiagram → R)),
      (m.append m').IsMovieMap R φ ↔
        ∃ ψ χ, m.IsMovieMap R ψ ∧ m'.IsMovieMap R χ ∧ φ = χ ∘ₗ ψ
  | _, _, _, _, .nil _, φ => by
    simp only [append, IsMovieMap]
    exact ⟨fun h => ⟨φ, _, h, rfl, (LinearMap.id_comp φ).symm⟩,
      fun ⟨ψ, _, hψ, e, h⟩ => by rw [h, e, LinearMap.id_comp]; exact hψ⟩
  | _, _, _, _, .cons init step lt hs h, φ => by
    simp only [append, IsMovieMap]
    constructor
    · rintro ⟨ψ₁, χ, hψ₁, hχ, rfl⟩
      obtain ⟨ψ, ψ', hψ, hψ', rfl⟩ := (isMovieMap_append_iff m init ψ₁).1 hψ₁
      exact ⟨ψ, χ ∘ₗ ψ', hψ, ⟨ψ', χ, hψ', hχ, rfl⟩, (LinearMap.comp_assoc ψ ψ' χ).symm⟩
    · rintro ⟨ψ, _, hψ, ⟨ψ', χ, hψ', hχ, rfl⟩, rfl⟩
      exact ⟨ψ' ∘ₗ ψ, χ, (isMovieMap_append_iff m init _).2 ⟨ψ, ψ', hψ, hψ', rfl⟩, hχ,
        LinearMap.comp_assoc ψ ψ' χ⟩

variable {D'' : LinkDiagram} {L'' : Link} {c : ℝ} {W : D''.Drawing L''} (init : Movie T a V b V')
  (step : MovieStep D' D'') (lt : b < c) (hs : T.IsSliceAt c L'')
  (h : step.IsSweptOut T b c V' W)

theorem degree_cons : (init.cons step lt hs h).degree = init.degree + step.degree := by
  rw [degree]

theorem degree_single (step : MovieStep D D') (lt : a < b) (hs : T.IsSliceAt b L')
    (h : step.IsSweptOut T a b V V') : ((nil V).cons step lt hs h).degree = step.degree := by
  rw [degree, degree, zero_add]

theorem isMovieMap_single_iff (step : MovieStep D D') (lt : a < b) (hs : T.IsSliceAt b L')
    (h : step.IsSweptOut T a b V V')
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)) :
    ((nil V).cons step lt hs h).IsMovieMap R φ ↔ step.IsStepMap R φ := by
  simp only [IsMovieMap, exists_and_left]
  constructor
  · rintro ⟨_, rfl, χ, hχ, rfl⟩
    simpa using hχ
  · exact fun h => ⟨_, rfl, φ, h, by simp⟩

theorem isMovieMap_cons_iff
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D''.toUnorientedDiagram → R)) :
    (init.cons step lt hs h).IsMovieMap R φ ↔
      ∃ ψ χ, init.IsMovieMap R ψ ∧ step.IsStepMap R χ ∧ φ = χ ∘ₗ ψ := by
  rw [IsMovieMap]

/-- A chain map of a movie has the degree of the movie. -/
theorem IsMovieMap.isKhovanovChainMap : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ}
    {V' : D'.Drawing L'} {m : Movie T a V b V'}
    {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)},
    m.IsMovieMap R φ → IsKhovanovChainMap R D D' m.degree φ
  | _, _, _, _, .nil _, _, h => by
    rw [IsMovieMap] at h
    subst h
    rw [degree]
    exact IsKhovanovChainMap.id
  | _, _, _, V', .cons (W := W) init step _ _ _, φ, h => by
    rw [IsMovieMap] at h
    obtain ⟨ψ, χ, hψ, hχ, rfl⟩ := h
    rw [degree]
    exact (hχ.isKhovanovChainMap W.isPlanar V'.isPlanar).comp hψ.isKhovanovChainMap

end Movie

end LinkHomology

end Canon
