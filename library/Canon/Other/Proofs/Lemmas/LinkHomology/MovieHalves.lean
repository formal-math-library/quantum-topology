import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Halves
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieTransport

/-!
# Movies of cobordisms made of two halves

Moving a movie in time keeps its degree and its chain maps. So movies of the two halves of a
cobordism make a movie of it whose degree is the sum and whose chain map is the composite.

## Main results

* `LinkHomology.exists_movie_halves`.
-/

noncomputable section

open Set

namespace Canon

variable {L₀ L₁ L₂ : Link}

namespace LinkCobordism.HasHalves

variable {T : LinkCobordism L₀ L₂} {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}

/-- The lower half is the first cobordism at double speed. -/
theorem agreesRetimed_lower (h : T.HasHalves S S') : AgreesRetimed S T 0 1 (1 / 2) 0 := by
  have hr : ∀ t : ℝ, (1 / 2 : ℝ) * t + 0 = t / 2 := fun t => by ring
  have hm : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      (x, (1 / 2 : ℝ) * t + 0) ∈ T.carrier ↔ (x, t) ∈ S.carrier := fun x t ht => by
    rw [hr, h.1]
    refine ⟨?_, fun hx => .inl ⟨(x, t), hx, rfl⟩⟩
    rintro (⟨⟨y, s⟩, hy, e⟩ | ⟨⟨y, s⟩, hy, e⟩) <;> simp only [Prod.ext_iff] at e <;>
      obtain ⟨rfl, e⟩ := e
    · rwa [show t = s by linarith]
    · have hs := (S'.mem_slab _ hy).1
      dsimp at hs
      obtain rfl : t = 1 := by linarith [ht.2]
      obtain rfl : s = 0 := by linarith
      exact S.slice_one.1.superset (S'.slice_zero.1.subset hy)
  refine ⟨by norm_num, hm, fun t ht L hL => ⟨(Set.ext fun x => hm x t ht).trans hL.1,
    fun i s => ?_⟩⟩
  obtain ⟨w, hw, hpos⟩ := hL.2 i s
  refine ⟨(w.1, w.2 / 2), by simpa using hw, ?_⟩
  rw [hr]
  simpa using h.2.1 _ _ _ hpos

/-- The upper half is the second cobordism at double speed. -/
theorem agreesRetimed_upper (h : T.HasHalves S S') :
    AgreesRetimed S' T 0 1 (1 / 2) (1 / 2) := by
  have hr : ∀ t : ℝ, (1 / 2 : ℝ) * t + 1 / 2 = (1 + t) / 2 := fun t => by ring
  have hm : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      (x, (1 / 2 : ℝ) * t + 1 / 2) ∈ T.carrier ↔ (x, t) ∈ S'.carrier := fun x t ht => by
    rw [hr, h.1]
    refine ⟨?_, fun hx => .inr ⟨(x, t), hx, rfl⟩⟩
    rintro (⟨⟨y, s⟩, hy, e⟩ | ⟨⟨y, s⟩, hy, e⟩) <;> simp only [Prod.ext_iff] at e <;>
      obtain ⟨rfl, e⟩ := e
    · have hs := (S.mem_slab _ hy).2
      dsimp at hs
      obtain rfl : t = 0 := by linarith [ht.1]
      obtain rfl : s = 1 := by linarith
      exact S'.slice_zero.1.superset (S.slice_one.1.subset hy)
    · rwa [show t = s by linarith]
  refine ⟨by norm_num, hm, fun t ht L hL => ⟨(Set.ext fun x => hm x t ht).trans hL.1,
    fun i s => ?_⟩⟩
  obtain ⟨w, hw, hpos⟩ := hL.2 i s
  refine ⟨(w.1, w.2 / 2), by simpa using hw, ?_⟩
  rw [hr]
  simpa using h.2.2 _ _ _ hpos

end LinkCobordism.HasHalves

open LinkCobordism

namespace LinkHomology

section

variable {M₀ M₁ K₀ K₁ : Link} {T : LinkCobordism M₀ M₁} {T' : LinkCobordism K₀ K₁}
  {a α β : ℝ} {D : LinkDiagram} {L : Link} {V : D.Drawing L}

namespace Movie

/-- Moving a movie in time keeps its degree. -/
theorem degree_retime : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'}
    (m : Movie T a V b V') (h : AgreesRetimed T T' a b α β),
    (m.retime T' α β h).degree = m.degree
  | _, _, _, _, .nil _, _ => by simp only [retime, degree]
  | _, _, _, _, .cons init step lt _ _, h => by
    simp only [retime, degree, degree_retime init (h.mono le_rfl lt.le)]

/-- Moving a movie in time keeps its chain maps. -/
theorem isMovieMap_retime_iff {R : Type*} [CommRing R] : ∀ {D' : LinkDiagram} {L' : Link}
    {b : ℝ} {V' : D'.Drawing L'} (m : Movie T a V b V') (h : AgreesRetimed T T' a b α β)
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)),
    (m.retime T' α β h).IsMovieMap R φ ↔ m.IsMovieMap R φ
  | _, _, _, _, .nil _, _, _ => by simp only [retime, IsMovieMap]
  | _, _, _, _, .cons init step lt _ _, h, φ => by
    simp only [retime, IsMovieMap]
    exact exists_congr fun ψ => exists_congr fun χ =>
      and_congr (isMovieMap_retime_iff init (h.mono le_rfl lt.le) ψ) Iff.rfl

end Movie

end

/-- Movies of the two halves of a cobordism make a movie of it, of the sum of their degrees,
whose chain map is the composite. -/
theorem exists_movie_halves {R : Type*} [CommRing R] {T : LinkCobordism L₀ L₂}
    {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂} (h : T.HasHalves S S')
    {D₀ D₁ D₂ : LinkDiagram} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁} {V₂ : D₂.Drawing L₂}
    (J : Movie S 0 V₀ 1 V₁) (J' : Movie S' 0 V₁ 1 V₂) {φ ψ : _} (hφ : J.IsMovieMap R φ)
    (hψ : J'.IsMovieMap R ψ) :
    ∃ M : Movie T 0 V₀ 1 V₂, M.degree = J.degree + J'.degree ∧ M.IsMovieMap R (ψ ∘ₗ φ) := by
  have key : ∀ a m m' b : ℝ, a = 0 → b = 1 → m' = m →
      ∀ (A : Movie T a V₀ m V₁) (B : Movie T m' V₁ b V₂),
        A.degree = J.degree → B.degree = J'.degree → A.IsMovieMap R φ → B.IsMovieMap R ψ →
          ∃ M : Movie T 0 V₀ 1 V₂,
            M.degree = J.degree + J'.degree ∧ M.IsMovieMap R (ψ ∘ₗ φ) := by
    rintro a m m' b rfl rfl rfl A B hdA hdB hA hB
    exact ⟨A.append B, by rw [Movie.degree_append, hdA, hdB],
      (Movie.isMovieMap_append_iff A B _).2 ⟨φ, ψ, hA, hB, rfl⟩⟩
  exact key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    (Movie.degree_retime J h.agreesRetimed_lower)
    (Movie.degree_retime J' h.agreesRetimed_upper)
    ((Movie.isMovieMap_retime_iff J h.agreesRetimed_lower φ).2 hφ)
    ((Movie.isMovieMap_retime_iff J' h.agreesRetimed_upper ψ).2 hψ)

end LinkHomology

end Canon

end
