/-
The ends of the spaces of rectangles in the proofs are modelled on the broken rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBreaking
import Canon.Lemmas.Links5.Proofs.RectangleEnds.Configurations
import Canon.Lemmas.Links5.Proofs.RectangleModuli

/-!
# The ends of the spaces of holomorphic rectangles

An end of a space of holomorphic rectangles, modelled on a broken rectangle, is described by the
sequences that converge to the broken rectangle.  The proofs name the classes of the broken
rectangles and describe the ends by neighbourhoods in the metric of an embedding.  When the named
classes are those of all broken rectangles, the two descriptions of all ends are the same.

## Main definitions

* `Links5.SelectsBroken`: a selection names the classes of all broken rectangles of a class.
* `Links5.IsBrokenOf`: the broken rectangles of a class.
* `Links5.HasModelledEnds`: the ends of a space are modelled on the broken rectangles.

## Main results

* `Links5.hasModelledEnds_iff`: the ends.
-/

open Set Filter Metric Topology FloerAnalysis HeegaardFloer
open scoped Real Manifold ContDiff

noncomputable section

namespace Links5

variable {n : ℕ} {D : MultiDiagram n} {i j l o : Fin n} {x : D.Generator i j} {y : D.Generator j l}
  {z : D.Generator l o} {v : D.Generator i o}

/-- The selection `S` names the classes of all broken holomorphic rectangles of the class `k`, for
the paths `J` over discs, the family `Jr` over rectangles and the four families over triangles. -/
structure SelectsBroken (S : D.EndSelection i j l o) (J : Fin n → Fin n → D.PathOn)
    (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    (K₁ K₂ K₃ K₄ : D.FamilyOn) (k : D.RectClass x y z v) : Prop where
  /-- A disc at the first vertex. -/
  first : ∀ x' (φ : D.DiscClass x x') (R : D.RectClass x' y z v), spliceRectangleFirst φ R = k →
    (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∃ c c', u c ≠ u c') →
    (FloerAnalysis.rectangleModuli Jr R).Nonempty → S.disc₁ _ _ φ ∧ S.rect _ _ _ _ R
  /-- A disc at the second vertex. -/
  second : ∀ y' (φ : D.DiscClass y y') (R : D.RectClass x y' z v), spliceRectangleSecond φ R = k →
    (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∃ c c', u c ≠ u c') →
    (FloerAnalysis.rectangleModuli Jr R).Nonempty → S.disc₂ _ _ φ ∧ S.rect _ _ _ _ R
  /-- A disc at the third vertex. -/
  third : ∀ z' (φ : D.DiscClass z z') (R : D.RectClass x y z' v), spliceRectangleThird φ R = k →
    (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∃ c c', u c ≠ u c') →
    (FloerAnalysis.rectangleModuli Jr R).Nonempty → S.disc₃ _ _ φ ∧ S.rect _ _ _ _ R
  /-- A disc at the last vertex. -/
  last : ∀ v' (φ : D.DiscClass v' v) (R : D.RectClass x y z v'), spliceRectangleLast R φ = k →
    (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve o)) v'.1 v.1 φ, ∃ c c', u c ≠ u c') →
    (FloerAnalysis.rectangleModuli Jr R).Nonempty → S.disc₄ _ _ φ ∧ S.rect _ _ _ _ R
  /-- Two triangles in tall rectangles. -/
  upper : ∀ w (ψ : D.TriClass x y w) (ψ' : D.TriClass w z v), spliceFirstPair ψ ψ' = k →
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ ψ).Nonempty →
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ ψ').Nonempty → S.upper₁ _ _ _ ψ ∧ S.upper₂ _ _ _ ψ'
  /-- Two triangles in flat rectangles. -/
  lower : ∀ w (ψ : D.TriClass y z w) (ψ' : D.TriClass x w v), spliceSecondPair ψ ψ' = k →
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ ψ).Nonempty →
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ').Nonempty → S.lower₁ _ _ _ ψ ∧ S.lower₂ _ _ _ ψ'

variable {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
  (he : IsEmbedding e) (J : Fin n → Fin n → D.PathOn)
  (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
  (K : Fin 4 → Fin 4 → Fin 4 → D.FamilyOn)

/-- The broken holomorphic rectangles of the class `k`, each given by the sequences that converge to
it and by its neighbourhoods in the metric of the embedding. -/
inductive IsBrokenOf (k : D.RectClass x y z v) :
    Set (ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) →
      (ℝ → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) → Prop
  /-- A disc at the first vertex. -/
  | first {x'} {φ : D.DiscClass x x'} {R : D.RectClass x' y z v} (h : spliceRectangleFirst φ R = k)
      {u} (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 x'.1 φ) (hne : ∃ c c', u c ≠ u c')
      {q} (hq : q ∈ FloerAnalysis.rectangleModuli Jr R) :
      IsBrokenOf k {p | Published5.BreaksAtVertex u q p 0 1} (letI := he.comapMetricSpace e
        vertexEndSet Prod.snd Prod.fst 0 q.1 q.2 (Duality.halfTurn u))
  /-- A disc at the second vertex. -/
  | second {y'} {φ : D.DiscClass y y'} {R : D.RectClass x y' z v}
      (h : spliceRectangleSecond φ R = k)
      {u} (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) y.1 y'.1 φ) (hne : ∃ c c', u c ≠ u c')
      {q} (hq : q ∈ FloerAnalysis.rectangleModuli Jr R) :
      IsBrokenOf k {p | Published5.BreaksAtVertex u q p 1 2} (letI := he.comapMetricSpace e
        vertexEndSet Prod.snd Prod.fst 1 q.1 q.2 (Duality.halfTurn u))
  /-- A disc at the third vertex. -/
  | third {z'} {φ : D.DiscClass z z'} {R : D.RectClass x y z' v} (h : spliceRectangleThird φ R = k)
      {u} (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) z.1 z'.1 φ) (hne : ∃ c c', u c ≠ u c')
      {q} (hq : q ∈ FloerAnalysis.rectangleModuli Jr R) :
      IsBrokenOf k {p | Published5.BreaksAtVertex u q p 2 3} (letI := he.comapMetricSpace e
        vertexEndSet Prod.snd Prod.fst 2 q.1 q.2 (Duality.halfTurn u))
  /-- A disc at the last vertex. -/
  | last {v'} {φ : D.DiscClass v' v} {R : D.RectClass x y z v'} (h : spliceRectangleLast R φ = k)
      {u} (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) v'.1 v.1 φ) (hne : ∃ c c', u c ≠ u c')
      {q} (hq : q ∈ FloerAnalysis.rectangleModuli Jr R) :
      IsBrokenOf k {p | Published5.BreaksAtVertex u q p 0 3} (letI := he.comapMetricSpace e
        vertexEndSet Prod.snd Prod.fst 3 q.1 q.2 u)
  /-- Two triangles in tall rectangles. -/
  | upper {w} {ψ : D.TriClass x y w} {ψ' : D.TriClass w z v} (h : spliceFirstPair ψ ψ' = k)
      {f} (hf : f ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K 0 1 2) ψ)
      {g} (hg : g ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K 0 2 3) ψ') :
      IsBrokenOf k {p | Published5.BreaksTall f g p} (letI := he.comapMetricSpace e
        neckEndSet Prod.snd Prod.fst f g)
  /-- Two triangles in flat rectangles. -/
  | lower {w} {ψ : D.TriClass y z w} {ψ' : D.TriClass x w v} (h : spliceSecondPair ψ ψ' = k)
      {f} (hf : f ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K 1 2 3) ψ)
      {g} (hg : g ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K 0 1 3) ψ') :
      IsBrokenOf k {p | Published5.BreaksFlat f g p} (letI := he.comapMetricSpace e
        lowerNeckEndSet Prod.snd Prod.fst f (turnedUpperTriangle g))

variable {he J Jr K} {k : D.RectClass x y z v}
  {L : Set (ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  {N : ℝ → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}

/-- The torus of a family of curves is closed. -/
theorem isClosed_torus_curve (m : Fin n) : IsClosed (torus (range ∘ D.curve m)) := by
  have h : {p : Fin D.d → D.Surface | ∀ k, p k ∈ (range ∘ D.curve m) k} =
      univ.pi (range ∘ D.curve m) := by ext p; simp
  have := (isCompact_univ_pi fun k => isCompact_range
    ((D.isCurveFamily_curve m).continuous k)).image SymmetricProductSpace.mk.continuous
  rw [torus, torus.model, h]
  exact this.isClosed

/-- The broken rectangles are limits of Whitney rectangles of their class. -/
theorem IsBrokenOf.isConfiguration (h : IsBrokenOf he J Jr K k L N) :
    letI := he.comapMetricSpace e
    IsConfiguration L N k := by
  let := he.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hcl := isClosed_torus_curve (D := D)
  cases h with
  | first h hu hne hq =>
    obtain ⟨-, hD, rfl, -⟩ := hu
    obtain ⟨hh, hU, -, rfl⟩ := hq
    exact h ▸ isConfiguration_first (hcl i) (hcl j) (hcl l) (hcl o) hNc hNo hNd hh hne hD hU
  | second h hu hne hq =>
    obtain ⟨-, hD, rfl, -⟩ := hu
    obtain ⟨hh, hU, -, rfl⟩ := hq
    exact h ▸ isConfiguration_second (hcl i) (hcl j) (hcl l) (hcl o) hNc hNo hNd hh hne hD hU
  | third h hu hne hq =>
    obtain ⟨-, hD, rfl, -⟩ := hu
    obtain ⟨hh, hU, -, rfl⟩ := hq
    exact h ▸ isConfiguration_third (hcl i) (hcl j) (hcl l) (hcl o) hNc hNo hNd hh hne hD hU
  | last h hu hne hq =>
    obtain ⟨-, hD, rfl, -⟩ := hu
    obtain ⟨hh, hU, -, rfl⟩ := hq
    exact h ▸ isConfiguration_last (hcl i) (hcl j) (hcl l) (hcl o) hNc hNo hNd hh hne hD hU
  | upper h hf hg =>
    obtain ⟨hF, rfl, -⟩ := hf
    obtain ⟨hG, rfl, -⟩ := hg
    exact h ▸ isConfiguration_tall (hcl i) (hcl j) (hcl l) (hcl o) hNc hNo hNd hF hG
  | lower h hf hg =>
    obtain ⟨hF, rfl, -⟩ := hf
    obtain ⟨hG, rfl, -⟩ := hg
    exact h ▸ isConfiguration_flat (hcl i) (hcl j) (hcl l) (hcl o) hNc hNo hNd hF hG

/-- The published broken rectangles with the given vertices, for the four families of curves `i`,
`j`, `l` and `o`. -/
abbrev BrokenRectangle (J : Fin n → Fin n → D.PathOn)
    (Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    (K : Fin 4 → Fin 4 → Fin 4 → D.FamilyOn) (x : D.Generator i j) (y : D.Generator j l)
    (z : D.Generator l o) (v : D.Generator i o) : Type _ :=
  Published5.BrokenRectangle 𝓘(ℝ, Fin D.d → ℂ)
    (fun a b => J (![i, j, l, o] a) (![i, j, l, o] b)) K (fun h w => Jr (h, w))
    (fun m => torus (range ∘ D.curve (![i, j, l, o] m))) x.1 y.1 z.1 v.1

variable (J Jr K) in
/-- The space of holomorphic rectangles in the class `φ` is a manifold of dimension one, every
sequence in it has a subsequence that converges in the space or to a broken rectangle, and every
broken rectangle `b` to which Whitney rectangles in `φ` converge has an end `γ` in the sense of `E`.
-/
structure HasModelledEnds (φ : Published5.RectangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x.1 y.1 z.1 v.1)
    (E : BrokenRectangle J Jr K x y z v → (ℝ → ↥(Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (fun h w => Jr (h, w)) φ)) → Prop) : Prop where
  /-- The space is a manifold of dimension one. -/
  nonempty_chartedSpace : Nonempty (ChartedSpace ℝ
    ↥(Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => Jr (h, w)) φ))
  /-- Every sequence has a subsequence that converges in the space or to a broken rectangle. -/
  exists_subseq :
    ∀ p : ℕ → ↥(Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => Jr (h, w)) φ),
      ∃ s : ℕ → ℕ, StrictMono s ∧ ((∃ q, Tendsto (p ∘ s) atTop (𝓝 q)) ∨
        ∃ b : BrokenRectangle J Jr K x y z v, b.IsLimit fun n => (p (s n)).1)
  /-- Every broken rectangle of the class has an end. -/
  exists_end : ∀ b, (∃ p : ℕ → Published5.WhitneyRectangle _ _ _ _ _ _ _ _,
    (∀ n, Quotient.mk _ (p n) = φ) ∧ b.IsLimit fun n => (p n).1) → ∃ γ, E b γ

/-- The ends in one sense are ends in a weaker sense. -/
theorem HasModelledEnds.mono {φ : Published5.RectangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x.1 y.1 z.1 v.1}
    {E E' : BrokenRectangle J Jr K x y z v → (ℝ → ↥(Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (fun h w => Jr (h, w)) φ)) → Prop} (h : HasModelledEnds J Jr K φ E)
    (hE : ∀ b γ, E b γ → E' b γ) : HasModelledEnds J Jr K φ E' :=
  ⟨h.1, h.2, fun b hb => (h.3 b hb).imp (hE b)⟩

section Published

variable (hmod : ∀ {x y z v : SymmetricProductSpace D.Surface D.d}
  (φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v),
  Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => Jr (h, w)) φ =
    FloerAnalysis.rectangleModuli Jr (rectangleClassEquiv _ _ _ _ x y z v φ))
include hmod

/-- The broken rectangles of a class are published broken rectangles. -/
theorem IsBrokenOf.exists_brokenRectangle (h : IsBrokenOf he J Jr K k L N) :
    ∃ b : BrokenRectangle J Jr K x y z v, {p | b.IsLimit p} = L := by
  have hne : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      (∃ c c', u c ≠ u c') → ∃ c, u c ≠ u 0 := fun {u} ⟨c, c', h⟩ => by
    by_contra! hc
    exact h ((hc c).trans (hc c').symm)
  have hr : ∀ {x y z v : SymmetricProductSpace D.Surface D.d}
      {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v} {q},
      q ∈ FloerAnalysis.rectangleModuli Jr R → q ∈ Published5.holomorphicRectangles
        𝓘(ℝ, Fin D.d → ℂ) (fun h w => Jr (h, w))
        (fun m => torus (range ∘ D.curve (![i, j, l, o] m))) x y z v := fun {x y z v R q} hq =>
    ⟨(rectangleClassEquiv _ _ _ _ x y z v).symm R,
      (hmod _).symm ▸ (Equiv.apply_symm_apply _ R).symm ▸ hq⟩
  cases h with
  | first _ hu hu' hq => exact ⟨.first _ ⟨_, ⟨_, hu⟩, hne hu'⟩ ⟨_, hr hq⟩, rfl⟩
  | second _ hu hu' hq => exact ⟨.second _ ⟨_, ⟨_, hu⟩, hne hu'⟩ ⟨_, hr hq⟩, rfl⟩
  | third _ hu hu' hq => exact ⟨.third _ ⟨_, ⟨_, hu⟩, hne hu'⟩ ⟨_, hr hq⟩, rfl⟩
  | last _ hu hu' hq => exact ⟨.fourth _ ⟨_, ⟨_, hu⟩, hne hu'⟩ ⟨_, hr hq⟩, rfl⟩
  | upper _ hf hg => exact ⟨.tall _ ⟨_, _, hf⟩ ⟨_, _, hg⟩, rfl⟩
  | lower _ hf hg => exact ⟨.flat _ ⟨_, _, hf⟩ ⟨_, _, hg⟩, rfl⟩

/-- A published broken rectangle that is a limit of Whitney rectangles of a class is one of the
broken rectangles of this class. -/
theorem exists_isBrokenOf {φ : Published5.RectangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x.1 y.1 z.1 v.1}
    (b : BrokenRectangle J Jr K x y z v)
    {p : ℕ → Published5.WhitneyRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1}
    (hp : ∀ n, Quotient.mk _ (p n) = φ) (hb : b.IsLimit fun n => (p n).1) :
    ∃ N, IsBrokenOf he J Jr K (rectangleClassEquiv _ _ _ _ _ _ _ _ φ) {p | b.IsLimit p} N := by
  let := he.comapMetricSpace e
  have key : ∀ {k N}, IsBrokenOf he J Jr K k {p | b.IsLimit p} N →
      ∃ N, IsBrokenOf he J Jr K (rectangleClassEquiv _ _ _ _ _ _ _ _ φ) {p | b.IsLimit p} N :=
    fun {k N} h => ⟨N, (h.isConfiguration.class_eq_of_mem hb hp).symm ▸ h⟩
  have hD : ∀ {a b : Fin n} {x w : SymmetricProductSpace D.Surface D.d} {u},
      IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x w u →
        x ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve b) ∧
          w ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve b) := fun ⟨h, h', ha, hb⟩ =>
    ⟨h ⟨-Complex.I, by simp⟩ rfl ▸ ⟨ha _ (by simp) (by simp), hb _ (by simp) (by simp)⟩,
      h' ⟨Complex.I, by simp⟩ rfl ▸ ⟨ha _ (by simp) (by simp), hb _ (by simp) (by simp)⟩⟩
  have hT : ∀ {a b c : Fin n} {x y w : SymmetricProductSpace D.Surface D.d} {u},
      IsWhitneyTriangle (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve c)) x y w u →
          w ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve c) :=
    fun ⟨_, _, h, ha, _, hc⟩ => h ⟨Complex.I, by simp⟩ rfl ▸
      ⟨ha _ (by simp) (by simp), hc _ (by simp) (by simp) (by simp)⟩
  cases b with
  | first w u q =>
    obtain ⟨u, ⟨ψ, hu⟩, c, hc⟩ := u
    obtain ⟨q, R, hq⟩ := q
    exact key (.first (x' := ⟨w, (hD hu.2.1).2⟩) rfl hu ⟨_, _, hc⟩ ((hmod R).subset hq))
  | second w u q =>
    obtain ⟨u, ⟨ψ, hu⟩, c, hc⟩ := u
    obtain ⟨q, R, hq⟩ := q
    exact key (.second (y' := ⟨w, (hD hu.2.1).2⟩) rfl hu ⟨_, _, hc⟩ ((hmod R).subset hq))
  | third w u q =>
    obtain ⟨u, ⟨ψ, hu⟩, c, hc⟩ := u
    obtain ⟨q, R, hq⟩ := q
    exact key (.third (z' := ⟨w, (hD hu.2.1).2⟩) rfl hu ⟨_, _, hc⟩ ((hmod R).subset hq))
  | fourth w u q =>
    obtain ⟨u, ⟨ψ, hu⟩, c, hc⟩ := u
    obtain ⟨q, R, hq⟩ := q
    exact key (.last (v' := ⟨w, (hD hu.2.1).1⟩) rfl hu ⟨_, _, hc⟩ ((hmod R).subset hq))
  | tall w f g =>
    obtain ⟨f, ψ, hf⟩ := f
    obtain ⟨g, ψ', hg⟩ := g
    exact key (.upper (w := ⟨w, hT hf.1⟩) rfl hf hg)
  | flat w f g =>
    obtain ⟨f, ψ, hf⟩ := f
    obtain ⟨g, ψ', hg⟩ := g
    exact key (.lower (w := ⟨w, hT hf.1⟩) rfl hf hg)

end Published

variable [NormedSpace ℝ W]

/-- **The ends in the proofs**, for a selection of the classes of all broken rectangles. -/
theorem hasEndsOver_iff (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {S : D.EndSelection i j l o}
    (hS : SelectsBroken S J Jr (K 0 1 2) (K 0 2 3) (K 1 2 3) (K 0 1 3) k) :
    D.HasEndsOver he S J Jr (K 0 1 2) (K 0 2 3) (K 1 2 3) (K 0 1 3) k ↔
      (∀ a : ↥(FloerAnalysis.rectangleModuli Jr k),
        ∃ Φ : OpenPartialHomeomorph ↥(FloerAnalysis.rectangleModuli Jr k) ℝ, a ∈ Φ.source) ∧
      (∀ L N, IsBrokenOf he J Jr K k L N →
        IsGluedEnd fun ε => {a : FloerAnalysis.rectangleModuli Jr k | a.1 ∈ N ε}) ∧
      ∀ w : ℕ → ↥(FloerAnalysis.rectangleModuli Jr k),
        (∃ p, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (w ∘ s) atTop (𝓝 p)) ∨
        ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ L N, IsBrokenOf he J Jr K k L N ∧
          ∀ ε > 0, ∀ᶠ m in atTop, (w (s m)).1 ∈ N ε := by
  constructor
  · intro H
    refine ⟨H.chart, fun L N h => ?_, fun w => (H.breaking w).imp_right ?_⟩
    · cases h with
      | first h hu hu' hq =>
        obtain ⟨h1, h2⟩ := hS.first _ _ _ h ⟨_, hu, hu'⟩ ⟨_, hq⟩
        exact H.first _ _ _ h1 h2 h _ hu _ hq
      | second h hu hu' hq =>
        obtain ⟨h1, h2⟩ := hS.second _ _ _ h ⟨_, hu, hu'⟩ ⟨_, hq⟩
        exact H.second _ _ _ h1 h2 h _ hu _ hq
      | third h hu hu' hq =>
        obtain ⟨h1, h2⟩ := hS.third _ _ _ h ⟨_, hu, hu'⟩ ⟨_, hq⟩
        exact H.third _ _ _ h1 h2 h _ hu _ hq
      | last h hu hu' hq =>
        obtain ⟨h1, h2⟩ := hS.last _ _ _ h ⟨_, hu, hu'⟩ ⟨_, hq⟩
        exact H.last _ _ _ h1 h2 h _ hu _ hq
      | upper h hf hg =>
        obtain ⟨h1, h2⟩ := hS.upper _ _ _ h ⟨_, hf⟩ ⟨_, hg⟩
        exact H.upper _ _ _ h1 h2 h _ hf _ hg
      | lower h hf hg =>
        obtain ⟨h1, h2⟩ := hS.lower _ _ _ h ⟨_, hf⟩ ⟨_, hg⟩
        exact H.lower _ _ _ h1 h2 h _ hf _ hg
    · rintro ⟨s, hs, ⟨_, _, _, h1, -, h, _, hu, _, hq, hw⟩ | ⟨_, _, _, h1, -, h, _, hu, _, hq, hw⟩ |
        ⟨_, _, _, h1, -, h, _, hu, _, hq, hw⟩ | ⟨_, _, _, h1, -, h, _, hu, _, hq, hw⟩ |
        ⟨_, _, _, -, -, h, _, hf, _, hg, hw⟩ | ⟨_, _, _, -, -, h, _, hf, _, hg, hw⟩⟩
      · exact ⟨s, hs, _, _, .first h hu (D.exists_ne_of_index_one hij (S.index₁ _ _ _ h1) hu) hq,
          hw⟩
      · exact ⟨s, hs, _, _, .second h hu (D.exists_ne_of_index_one hjl (S.index₂ _ _ _ h1) hu) hq,
          hw⟩
      · exact ⟨s, hs, _, _, .third h hu (D.exists_ne_of_index_one hlo (S.index₃ _ _ _ h1) hu) hq,
          hw⟩
      · exact ⟨s, hs, _, _, .last h hu (D.exists_ne_of_index_one hio (S.index₄ _ _ _ h1) hu) hq,
          hw⟩
      · exact ⟨s, hs, _, _, .upper h hf hg, hw⟩
      · exact ⟨s, hs, _, _, .lower h hf hg, hw⟩
  · rintro ⟨hc, he, hb⟩
    refine
      { chart := hc
        first := fun x' φ R h1 _ h u hu q hq => he _ _
          (.first h hu (D.exists_ne_of_index_one hij (S.index₁ _ _ _ h1) hu) hq)
        second := fun x' φ R h1 _ h u hu q hq => he _ _
          (.second h hu (D.exists_ne_of_index_one hjl (S.index₂ _ _ _ h1) hu) hq)
        third := fun x' φ R h1 _ h u hu q hq => he _ _
          (.third h hu (D.exists_ne_of_index_one hlo (S.index₃ _ _ _ h1) hu) hq)
        last := fun x' φ R h1 _ h u hu q hq => he _ _
          (.last h hu (D.exists_ne_of_index_one hio (S.index₄ _ _ _ h1) hu) hq)
        upper := fun w ψ ψ' _ _ h f hf g hg => he _ _ (.upper h hf hg)
        lower := fun w ψ ψ' _ _ h f hf g hg => he _ _ (.lower h hf hg)
        breaking := fun w => (hb w).imp_right ?_ }
    rintro ⟨s, hs, L, N, h, hw⟩
    refine ⟨s, hs, ?_⟩
    cases h with
    | first h hu hu' hq =>
      obtain ⟨h1, h2⟩ := hS.first _ _ _ h ⟨_, hu, hu'⟩ ⟨_, hq⟩
      exact .inl ⟨_, _, _, h1, h2, h, _, hu, _, hq, hw⟩
    | second h hu hu' hq =>
      obtain ⟨h1, h2⟩ := hS.second _ _ _ h ⟨_, hu, hu'⟩ ⟨_, hq⟩
      exact .inr (.inl ⟨_, _, _, h1, h2, h, _, hu, _, hq, hw⟩)
    | third h hu hu' hq =>
      obtain ⟨h1, h2⟩ := hS.third _ _ _ h ⟨_, hu, hu'⟩ ⟨_, hq⟩
      exact .inr (.inr (.inl ⟨_, _, _, h1, h2, h, _, hu, _, hq, hw⟩))
    | last h hu hu' hq =>
      obtain ⟨h1, h2⟩ := hS.last _ _ _ h ⟨_, hu, hu'⟩ ⟨_, hq⟩
      exact .inr (.inr (.inr (.inl ⟨_, _, _, h1, h2, h, _, hu, _, hq, hw⟩)))
    | upper h hf hg =>
      obtain ⟨h1, h2⟩ := hS.upper _ _ _ h ⟨_, hf⟩ ⟨_, hg⟩
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h1, h2, h, _, hf, _, hg, hw⟩))))
    | lower h hf hg =>
      obtain ⟨h1, h2⟩ := hS.lower _ _ _ h ⟨_, hf⟩ ⟨_, hg⟩
      exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, h1, h2, h, _, hf, _, hg, hw⟩))))

variable (Δ : MultiAnalyticData D)

/-- **The ends of a space of rectangles in the proofs are modelled on the broken rectangles**, for a
smooth family of nearly symmetric structures and a selection of the classes of all broken
rectangles. -/
theorem hasModelledEnds_iff (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
      𝓘(ℝ, Fin D.d → ℂ).tangent ∞
      (fun a : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
        (⟨a.2.1, Jr a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
      (rectangleDomain ×ˢ univ))
    (hns : ∀ p ∈ rectangleDomain,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => Jr p)
    {S : D.EndSelection i j l o} (φ : Published5.RectangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x.1 y.1 z.1 v.1)
    (hS : SelectsBroken S J Jr (K 0 1 2) (K 0 2 3) (K 1 2 3) (K 0 1 3)
      (rectangleClassEquiv _ _ _ _ _ _ _ _ φ)) :
    HasModelledEnds J Jr K φ Published5.IsRectangleEnd ↔
      D.HasEndsOver he S J Jr (K 0 1 2) (K 0 2 3) (K 1 2 3) (K 0 1 3)
        (rectangleClassEquiv _ _ _ _ _ _ _ _ φ) := by
  have hmod := fun {x y z v} => rectangleModuli_eq Δ hij hlo hio hsmooth hns
    (x := x) (y := y) (z := z) (v := v)
  have H := hasEndsOver_iff (he := he) hij hjl hlo hio hS
  rw [← hmod] at H
  refine Iff.trans ?_ H.symm
  let := he.comapMetricSpace e
  set A := Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => Jr (h, w)) φ
  have hpos : ∀ a ∈ A, 0 < a.1 := fun a ha => ha.1.1
  constructor
  · rintro ⟨⟨hc⟩, hsub, hend⟩
    have hM : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A ℝ, a ∈ Φ.source := fun a =>
      ⟨chartAt ℝ a, mem_chart_source ℝ a⟩
    refine ⟨hM, fun L N h => ?_, fun w => ?_⟩
    · obtain ⟨b, rfl⟩ := h.exists_brokenRectangle hmod
      exact (h.isConfiguration.isGluedEnd_iff hpos hM).2
        (hend b h.isConfiguration.exists_seq_of_class)
    · obtain ⟨s, hs, ⟨q, hq⟩ | ⟨b, hb⟩⟩ := hsub w
      · exact .inl ⟨q, s, hs, hq⟩
      · obtain ⟨N, h⟩ := exists_isBrokenOf (he := he) hmod b
          (p := fun n => ⟨(w (s n)).1, (w (s n)).2.1⟩) (fun n => (w (s n)).2.2.1) hb
        exact .inr ⟨s, hs, _, N, h,
          (h.isConfiguration.mem_iff _ fun n => hpos _ (w (s n)).2).1 hb⟩
  · rintro ⟨hM, hend, hbr⟩
    refine ⟨?_, fun w => ?_, fun b ⟨p, hp, hb⟩ => ?_⟩
    · choose Φ hΦ using hM
      exact ⟨⟨range Φ, Φ, hΦ, mem_range_self⟩⟩
    · obtain ⟨q, s, hs, hq⟩ | ⟨s, hs, L, N, h, hw⟩ := hbr w
      · exact ⟨s, hs, .inl ⟨q, hq⟩⟩
      · obtain ⟨b, rfl⟩ := h.exists_brokenRectangle hmod
        exact ⟨s, hs, .inr ⟨b, (h.isConfiguration.mem_iff _ fun n => hpos _ (w (s n)).2).2 hw⟩⟩
    · obtain ⟨N, h⟩ := exists_isBrokenOf (he := he) hmod b hp hb
      exact (h.isConfiguration.isGluedEnd_iff hpos hM).1 (hend _ N h)

end Links5

end
