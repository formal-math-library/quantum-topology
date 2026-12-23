import Canon.Lemmas.Skein.Relative.Directed
import Canon.Skein.SkeinRelated

/-!
# Skein triples without framed points

A skein triple of relative framed links in a region with framed points on its boundary
(`Skein.Directed.IsRelSkeinTriple`) is, when there are no framed points and the region is the whole
manifold, a skein triple of framed links (`Skein.IsSkeinTriple`).  So three isotopy classes of
framed links are skein related (`Skein.LinkClass.IsSkeinRelated`) exactly when they are the classes
of such a relative skein triple.
-/

open Set Skein
open scoped Manifold ContDiff

namespace SharedLemmasB.SkeinTriples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Without framed points the bands of a relative framed link in the whole manifold are the bands
of a framed link, and there are no rectangles. -/
theorem exists_isRelLinkParam_iff {ξ : Fin 0 → ℝ → M} {L : Set M}
    {P : (n : ℕ) → (Fin n → ℝ × ℝ → M) → Prop}
    {Q : (m : ℕ) → (Fin m → ℝ × ℝ → M) → (n : ℕ) → (Fin n → ℝ × ℝ → M) → Prop}
    (hPQ : ∀ n b a, Q 0 a n b ↔ P n b) :
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M),
      IsRelLinkParam I univ ξ b a ∧ L = bandSet b ∪ arcSet a ∧ Q m a n b) ↔
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ L = bandSet b ∧ P n b := by
  have ha : ∀ a : Fin 0 → ℝ × ℝ → M, arcSet a = ∅ := fun a =>
    eq_empty_of_forall_notMem fun x ⟨j, _⟩ => j.elim0
  constructor
  · rintro ⟨n, m, b, a, h, hL, hQ⟩
    obtain rfl : m = 0 := by
      by_contra hm
      obtain ⟨i, -⟩ := h.2.2.2.2.2.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩
      exact i.elim0
    exact ⟨n, b, h.1, by rw [hL, ha, union_empty], (hPQ n b a).1 hQ⟩
  · rintro ⟨n, b, h, hL, hP⟩
    exact ⟨n, 0, b, fun j => j.elim0, ⟨h, fun _ _ _ _ => by simp, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun i => i.elim0⟩, by rw [hL, ha, union_empty], (hPQ n b _).2 hP⟩

/-- The relative framed links of the whole manifold without framed points are the framed links. -/
theorem isRelLink_coe (ξ : Fin 0 → ℝ → M) (L : FramedLink I M) :
    Directed.IsRelLink I univ ξ (L : Set M) := by
  obtain ⟨n, m, b, a, h, hL, -⟩ := (exists_isRelLinkParam_iff (I := I) (ξ := ξ) (L := (L : Set M))
    (P := fun _ _ => True) (Q := fun _ _ _ _ => True) fun _ _ _ => Iff.rfl).2
    (L.exists_bands.imp fun _ ⟨b, h, hL⟩ => ⟨b, h, hL, trivial⟩)
  exact ⟨n, m, b, a, h, hL⟩

/-- Without framed points the skein triples of relative framed links in the whole manifold are the
skein triples of framed links. -/
theorem isRelSkeinTriple_iff (o : Manifold.Orientation I M) (ξ : Fin 0 → ℝ → M)
    (L L₀ Li : FramedLink I M) :
    Directed.IsRelSkeinTriple o univ ξ (L : Set M) L₀ Li ↔ IsSkeinTriple o L L₀ Li := by
  have key : ∀ φ : EuclideanSpace ℝ (Fin 3) → M,
      (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M),
        IsRelLinkParam I univ ξ b a ∧ (L : Set M) = bandSet b ∪ arcSet a ∧
        (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
        (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ↔
      ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
        IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip := fun φ =>
    exists_isRelLinkParam_iff (P := fun _ b => IsCrossStrip b φ overStrip ∧
        IsCrossStrip b φ underStrip)
      (Q := fun _ a _ b => (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
        (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)) fun n b a =>
      and_congr (or_iff_left fun ⟨j, _⟩ => j.elim0) (or_iff_left fun ⟨j, _⟩ => j.elim0)
  constructor
  · rintro ⟨-, -, φ, hφ, -, hb, h⟩
    exact ⟨φ, hφ, (key φ).1 hb, h⟩
  · rintro ⟨φ, hφ, hb, h⟩
    exact ⟨isRelLink_coe ξ L₀, isRelLink_coe ξ Li, φ, hφ, by simp, (key φ).2 hb, h⟩

/-- Three isotopy classes of framed links are skein related exactly when they are the classes of a
skein triple of relative framed links without framed points. -/
theorem isSkeinRelated_iff (o : Manifold.Orientation I M) (ξ : Fin 0 → ℝ → M)
    (c c₀ ci : LinkClass I M) :
    LinkClass.IsSkeinRelated o c c₀ ci ↔ ∃ L L₀ Li : FramedLink I M,
      Quotient.mk (FramedLink.isotopySetoid I M) L = c ∧
      Quotient.mk (FramedLink.isotopySetoid I M) L₀ = c₀ ∧
      Quotient.mk (FramedLink.isotopySetoid I M) Li = ci ∧
      Directed.IsRelSkeinTriple o univ ξ (L : Set M) L₀ Li := by
  simp only [isRelSkeinTriple_iff]
  constructor
  · rintro ⟨L, L₀, Li, φ, h, h₀, hi, hφ⟩
    exact ⟨L, L₀, Li, h, h₀, hi, φ, hφ⟩
  · rintro ⟨L, L₀, Li, h, h₀, hi, φ, hφ⟩
    exact ⟨L, L₀, Li, φ, h, h₀, hi, hφ⟩

end SharedLemmasB.SkeinTriples
