import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Theory
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieHalves

/-!
# The maps of movies

A movie all of whose steps have maps has one, of degree `1 - n` times that of the movie, whose
class is a composite of classes of step maps. Moved in time it has the same maps, and movies of
the halves of a cobordism make one with the composite map.

## Main results

* `LinkHomology.KhovanovRozansky.exists_isMovieMap`;
* `LinkHomology.KhovanovRozansky.IsMovieMap.degree_eq`;
* `LinkHomology.KhovanovRozansky.exists_movie_halves`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory LinkCobordism

variable {n : ℕ} {L₀ L₁ L₂ : Link} {T : LinkCobordism L₀ L₁} {D D' : LinkDiagram} {L L' : Link}
  {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}

/-- If every step that the cobordism sweeps out has a map, so has every movie of it. -/
theorem exists_isMovieMap
    (hstep : ∀ ⦃D D' : LinkDiagram⦄ ⦃L L' : Link⦄ ⦃a b : ℝ⦄ (V : D.Drawing L)
      (V' : D'.Drawing L') (step : MovieStep D D'), a < b → Icc a b ⊆ Icc 0 1 →
        T.IsSliceAt a L → T.IsSliceAt b L' → step.IsSweptOut T a b V V' →
          ∃ χ, IsStepMap n step χ)
    (J : Movie T a V b V') (hsub : Icc a b ⊆ Icc 0 1) : ∃ ψ, IsMovieMap n J ψ := by
  induction J with
  | nil V => exact ⟨GradedMap.id n _, by simp only [IsMovieMap]⟩
  | cons init step lt hs hsw ih =>
    obtain ⟨ψ, hψ⟩ := ih fun t ht => hsub ⟨ht.1, ht.2.trans lt.le⟩
    obtain ⟨χ, hχ⟩ := hstep _ _ step lt (fun t ht => hsub ⟨init.le.trans ht.1, ht.2⟩)
      hsw.isSliceAt_left hs hsw
    refine ⟨GradedMap.comp ψ χ, ?_⟩
    simp only [IsMovieMap]
    exact ⟨ψ, χ, hψ, hχ, rfl⟩

/-- A map of a movie has quantum degree `1 - n` times the degree of the movie. -/
theorem IsMovieMap.degree_eq {J : Movie T a V b V'} {φ : GradedMap n D D'}
    (h : IsMovieMap n J φ) : φ.degree = (1 - (n : ℤ)) * J.degree := by
  induction J with
  | nil V =>
    simp only [IsMovieMap] at h
    subst h
    simp [GradedMap.id, Movie.degree]
  | cons init step lt hs hsw ih =>
    simp only [IsMovieMap] at h
    obtain ⟨ψ, χ, hψ, ⟨_, _, _, _, hind⟩, rfl⟩ := h
    show ψ.degree + χ.degree = _
    rw [ih hψ, hind.1, Movie.degree, mul_add]

/-- The class of a map of a movie is a composite of classes of maps of its steps. -/
theorem IsMovieMap.isMovieValue (R : ColumnRule n) {J : Movie T a V b V'} {φ : GradedMap n D D'}
    (h : IsMovieMap n J φ) : R.theory.IsMovieValue T (stepClass n) J φ.upToFactor := by
  induction J with
  | nil V =>
    simp only [IsMovieMap] at h
    simp only [ColumnTheory.IsMovieValue]
    subst h
    exact GradedMap.upToFactor_id _
  | cons init step lt hs hsw ih =>
    simp only [IsMovieMap] at h
    obtain ⟨ψ, χ, hψ, hχ, rfl⟩ := h
    simp only [ColumnTheory.IsMovieValue]
    exact ⟨_, _, ih hψ, ⟨χ, hχ, rfl⟩, GradedMap.upToFactor_comp ψ χ⟩

section

variable {M₀ M₁ : Link} {T' : LinkCobordism M₀ M₁} {α β : ℝ}

/-- Moving a movie in time keeps its maps. -/
theorem isMovieMap_retime_iff : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'}
    (m : Movie T a V b V') (h : AgreesRetimed T T' a b α β) (φ : GradedMap n D D'),
    IsMovieMap n (m.retime T' α β h) φ ↔ IsMovieMap n m φ
  | _, _, _, _, .nil _, _, _ => by simp only [Movie.retime, IsMovieMap]
  | _, _, _, _, .cons init step lt _ _, h, φ => by
    simp only [Movie.retime, IsMovieMap]
    exact exists_congr fun ψ => exists_congr fun χ =>
      and_congr (isMovieMap_retime_iff init (h.mono le_rfl lt.le) ψ) Iff.rfl

end

/-- Two movies that meet have the composites of their maps. -/
theorem IsMovieMap.append {m : Movie T a V b V'} {ψ : GradedMap n D D'}
    (hψ : IsMovieMap n m ψ) : ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ}
    {W : D''.Drawing L''} (m' : Movie T b V' c W) {χ : GradedMap n D' D''},
    IsMovieMap n m' χ → IsMovieMap n (m.append m') (GradedMap.comp ψ χ)
  | _, _, _, _, .nil _, χ, h => by
    simp only [IsMovieMap] at h
    simp only [Movie.append]
    subst h
    rw [GradedMap.comp_id]
    exact hψ
  | _, _, _, _, .cons init step lt hs hsw, χ, h => by
    simp only [IsMovieMap] at h
    simp only [Movie.append, IsMovieMap]
    obtain ⟨ψ', χ', hψ', hχ', rfl⟩ := h
    exact ⟨_, χ', hψ.append init hψ', hχ', (GradedMap.comp_assoc ψ ψ' χ').symm⟩

/-- Movies of the two halves of a cobordism make a movie of it with the composite map. -/
theorem exists_movie_halves {T : LinkCobordism L₀ L₂} {S : LinkCobordism L₀ L₁}
    {S' : LinkCobordism L₁ L₂} (h : T.HasHalves S S') {D₀ D₁ D₂ : LinkDiagram}
    {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁} {V₂ : D₂.Drawing L₂} (J : Movie S 0 V₀ 1 V₁)
    (J' : Movie S' 0 V₁ 1 V₂) {φ : GradedMap n D₀ D₁} {ψ : GradedMap n D₁ D₂}
    (hφ : IsMovieMap n J φ) (hψ : IsMovieMap n J' ψ) :
    ∃ M : Movie T 0 V₀ 1 V₂, IsMovieMap n M (GradedMap.comp φ ψ) := by
  have key : ∀ a m m' b : ℝ, a = 0 → b = 1 → m' = m →
      ∀ (A : Movie T a V₀ m V₁) (B : Movie T m' V₁ b V₂), IsMovieMap n A φ →
        IsMovieMap n B ψ → ∃ M : Movie T 0 V₀ 1 V₂, IsMovieMap n M (GradedMap.comp φ ψ) := by
    rintro a m m' b rfl rfl rfl A B hA hB
    exact ⟨A.append B, hA.append B hB⟩
  exact key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    ((isMovieMap_retime_iff J h.agreesRetimed_lower φ).2 hφ)
    ((isMovieMap_retime_iff J' h.agreesRetimed_upper ψ).2 hψ)

end Canon.LinkHomology.KhovanovRozansky
