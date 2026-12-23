/-
The compactified space of pairs of points of a three-manifold with a point at infinity.
-/
import Canon.Lemmas.Manifold.CornerGluing
import Canon.Lemmas.Manifold.Propagator.DirectionFormExists

/-!
# The compactified space of pairs of finite points

Let `M` be a three-manifold with a point at infinity, `∞ = e 0` for a parametrisation `e` of its
neighbourhood.  The compactified configuration space `C₂` of pairs of distinct points other than `∞`
is a manifold with corners: `M × M` is blown up at `(∞, ∞)`, and then along `{∞} × M`, `M × {∞}` and
the diagonal, which have become disjoint.  It is glued here from the standard coordinates of these
blow-ups.  A direction is written as a vector with one entry `±1`.

## Main definitions

* `Manifold.PairPiece`: the kinds of coordinates.
* `Manifold.PairSpace he`: the compactified space, with its structure of a manifold with corners.
* `Manifold.PairSpace.blowDown`: the map to the pairs of points.

## Main results

* `Manifold.PairSpace.contMDiff_blowDown`: this map is smooth.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

instance instT2SpaceModelProd {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [T2Space H]
    [T2Space H'] : T2Space (ModelProd H H') := inferInstanceAs (T2Space (H × H'))

instance instT2SpaceEuclideanHalfSpace {n : ℕ} [NeZero n] : T2Space (EuclideanHalfSpace n) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})

/-- The model space of the compactified pairs: the first coordinates of both vectors are not
negative. -/
abbrev PairModel : Type := ModelProd (EuclideanHalfSpace 3) (EuclideanHalfSpace 3)

/-- The model with corners of the compactified pairs. -/
abbrev pairModel : ModelWithCorners ℝ (E₃ × E₃) PairModel := (𝓡∂ 3).prod (𝓡∂ 3)

/-- The vector with `l`-th entry `ε` and the other two entries those of `p` after the first. -/
def normalVector (l : Fin 3) (ε : ℤˣ) (p : E₃) : E₃ :=
  WithLp.toLp 2 (l.insertNth ((ε : ℤ) : ℝ) fun j : Fin 2 => p j.succ)

/-- Polar coordinates: the first coordinate is the scale, the others give the direction. -/
def polarVector (l : Fin 3) (ε : ℤˣ) (p : E₃) : E₃ := p 0 • normalVector l ε p

theorem normalVector_apply_same (l : Fin 3) (ε : ℤˣ) (p : E₃) :
    normalVector l ε p l = (ε : ℤ) := by
  simp [normalVector]

theorem normalVector_apply_succAbove (l : Fin 3) (ε : ℤˣ) (p : E₃) (j : Fin 2) :
    normalVector l ε p (l.succAbove j) = p j.succ := by
  simp [normalVector]

theorem normalVector_ne_zero (l : Fin 3) (ε : ℤˣ) (p : E₃) : normalVector l ε p ≠ 0 := fun h => by
  have h1 := normalVector_apply_same l ε p
  rw [h] at h1
  exact absurd h1.symm (by simp)

theorem contDiff_normalVector (l : Fin 3) (ε : ℤˣ) : ContDiff ℝ ∞ (normalVector l ε) := by
  refine contDiff_euclidean.2 fun j => ?_
  refine Fin.succAboveCases l ?_ (fun j => ?_) j
  · simp only [normalVector_apply_same]
    exact contDiff_const
  · simp only [normalVector_apply_succAbove]
    fun_prop

theorem contDiff_polarVector (l : Fin 3) (ε : ℤˣ) : ContDiff ℝ ∞ (polarVector l ε) :=
  (show ContDiff ℝ ∞ fun p : E₃ => p 0 by fun_prop).smul (contDiff_normalVector l ε)

theorem polarVector_eq_zero_iff {l : Fin 3} {ε : ℤˣ} {p : E₃} :
    polarVector l ε p = 0 ↔ p 0 = 0 := by
  simp [polarVector, normalVector_ne_zero]

/-- Polar coordinates with positive scale are determined by the vector. -/
theorem eq_of_polarVector_eq {l : Fin 3} {ε : ℤˣ} {p p' : E₃} (h0 : p 0 ≠ 0)
    (h : polarVector l ε p = polarVector l ε p') : p = p' := by
  have h1 : p 0 = p' 0 := by
    have := congrArg (fun v : E₃ => v l) h
    simpa [polarVector, normalVector_apply_same] using this
  refine PiLp.ext fun j => Fin.cases h1 (fun j => ?_) j
  have := congrArg (fun v : E₃ => v (l.succAbove j)) h
  simpa [polarVector, normalVector_apply_succAbove, ← h1, h0] using this

/-- What runs together at a face: the two points, the first point and infinity, or the second point
and infinity. -/
inductive PairFace
  /-- The two points. -/
  | diagonal
  /-- The first point and infinity. -/
  | first
  /-- The second point and infinity. -/
  | second

/-- Two points of three-space of which those that run together at the face differ by `u`. -/
def PairFace.place : PairFace → E₃ × E₃ → E₃ × E₃
  | diagonal, (u, v) => (v, v + u)
  | first, (u, v) => (u, v)
  | second, (u, v) => (v, u)

namespace PairFace

theorem contDiff_place (s : PairFace) : ContDiff ℝ ∞ s.place := by
  cases s with
  | diagonal => exact contDiff_snd.prodMk (contDiff_snd.add contDiff_fst)
  | first => exact contDiff_fst.prodMk contDiff_snd
  | second => exact contDiff_snd.prodMk contDiff_fst

theorem place_injective (s : PairFace) : Function.Injective s.place := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  cases s with
  | diagonal =>
    obtain rfl : v = v' := h1
    exact Prod.ext (add_left_cancel h2) rfl
  | first => exact Prod.ext h1 h2
  | second => exact Prod.ext h2 h1

end PairFace

/-- The kinds of coordinates of the compactified pairs of points of `M`.  A number `c` shifts those
first coordinates that may have either sign. -/
inductive PairPiece (M : Type u) : Type u
  /-- Distinct finite points, the first in the chart at `x₀` and the second in that at `y₀`. -/
  | apart (x₀ y₀ : M) (c : ℝ)
  /-- Points near a face of which a finite one is seen in the chart at `x₀`. -/
  | single (s : PairFace) (x₀ : M) (l : Fin 3) (ε : ℤˣ) (c : ℝ)
  /-- Points near infinity, those of a face closer to each other. -/
  | double (s : PairFace) (k : Fin 3) (ε' : ℤˣ) (l : Fin 3) (ε : ℤˣ)

namespace PairPiece

variable {M : Type u}

/-- The vector by which a first coordinate is shifted. -/
def shift (c : ℝ) : E₃ := EuclideanSpace.single 0 c

/-- The two points in the charts. -/
def coords : PairPiece M → E₃ × E₃ → E₃ × E₃
  | apart _ _ c, x => (x.1 - shift c, x.2 - shift c)
  | single s _ l ε c, x => s.place (polarVector l ε x.1, x.2 - shift c)
  | double s k ε' l ε, x => s.place (x.2 0 • polarVector l ε x.1, polarVector k ε' x.2)

theorem contDiff_coords (i : PairPiece M) : ContDiff ℝ ∞ i.coords := by
  cases i with
  | apart => exact (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
  | single s x₀ l ε c =>
    exact s.contDiff_place.comp (((contDiff_polarVector l ε).comp contDiff_fst).prodMk
      (contDiff_snd.sub contDiff_const))
  | double s k ε' l ε =>
    have h : ContDiff ℝ ∞ fun x : E₃ × E₃ => x.2 0 := by fun_prop
    exact s.contDiff_place.comp ((h.smul ((contDiff_polarVector l ε).comp contDiff_fst)).prodMk
      ((contDiff_polarVector k ε').comp contDiff_snd))

/-- The points as an element of the model space of pairs of points. -/
theorem continuous_coords (i : PairPiece M) :
    Continuous fun x : PairModel => i.coords (pairModel x) :=
  i.contDiff_coords.continuous.comp pairModel.continuous

variable [TopologicalSpace M] [ChartedSpace E₃ M]

/-- The charts in which the two points are seen; near infinity this is the chart `ψ`. -/
def charts (ψ : OpenPartialHomeomorph M E₃) :
    PairPiece M → OpenPartialHomeomorph M E₃ × OpenPartialHomeomorph M E₃
  | apart x₀ y₀ _ => (chartAt E₃ x₀, chartAt E₃ y₀)
  | single .diagonal x₀ _ _ _ => (chartAt E₃ x₀, chartAt E₃ x₀)
  | single .first x₀ _ _ _ => (ψ, chartAt E₃ x₀)
  | single .second x₀ _ _ _ => (chartAt E₃ x₀, ψ)
  | double _ _ _ _ _ => (ψ, ψ)

/-- The two points of `M`. -/
def pair (ψ : OpenPartialHomeomorph M E₃) (i : PairPiece M) (x : PairModel) : M × M :=
  ((i.charts ψ).1.symm (i.coords (pairModel x)).1, (i.charts ψ).2.symm (i.coords (pairModel x)).2)

/-- The coordinates that have to be positive, being shifted. -/
def IsPositive : PairPiece M → PairModel → Prop
  | apart _ _ _, x => 0 < x.1.1 0 ∧ 0 < x.2.1 0
  | single _ _ _ _ _, x => 0 < x.2.1 0
  | double _ _ _ _ _, _ => True

/-- The condition that no other points run together than those of the face. -/
def IsAllowed (ψ : OpenPartialHomeomorph M E₃) : PairPiece M → PairModel → Prop
  | i@(apart _ _ _), x => i.pair ψ x ∈ finitePairs ψ.symm
  | i@(single .diagonal _ _ _ _), x => (i.pair ψ x).1 ≠ ψ.symm 0 ∧ (i.pair ψ x).2 ≠ ψ.symm 0
  | i@(single .first _ _ _ _), x => (i.pair ψ x).1 ≠ (i.pair ψ x).2 ∧ (i.pair ψ x).2 ≠ ψ.symm 0
  | i@(single .second _ _ _ _), x => (i.pair ψ x).1 ≠ (i.pair ψ x).2 ∧ (i.pair ψ x).1 ≠ ψ.symm 0
  | double .diagonal k ε' l ε, x => normalVector k ε' x.2.1 + polarVector l ε x.1.1 ≠ 0
  | double _ k ε' l ε, x => normalVector k ε' x.2.1 ≠ polarVector l ε x.1.1

/-- The coordinates of the points of the compactified space seen by a piece. -/
def domain (ψ : OpenPartialHomeomorph M E₃) (i : PairPiece M) : Set PairModel :=
  {x | (i.IsPositive x ∧ (i.coords (pairModel x)).1 ∈ (i.charts ψ).1.target ∧
    (i.coords (pairModel x)).2 ∈ (i.charts ψ).2.target) ∧ i.IsAllowed ψ x}

/-- The coordinates of a piece that stand for pairs of distinct finite points. -/
def core (ψ : OpenPartialHomeomorph M E₃) (i : PairPiece M) : Set PairModel :=
  {x ∈ i.domain ψ | i.pair ψ x ∈ finitePairs ψ.symm}

omit [TopologicalSpace M] [ChartedSpace E₃ M] in
theorem isOpen_isPositive (i : PairPiece M) : IsOpen {x | i.IsPositive x} := by
  have h1 : IsOpen {x : PairModel | 0 < x.1.1 0} := isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_subtype_val.comp continuous_fst))
  have h2 : IsOpen {x : PairModel | 0 < x.2.1 0} := isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_subtype_val.comp continuous_snd))
  cases i with
  | apart => exact h1.inter h2
  | single => exact h2
  | double => exact isOpen_univ

/-- The coordinates for which both points are seen in their charts. -/
def seen (ψ : OpenPartialHomeomorph M E₃) (i : PairPiece M) : Set PairModel :=
  {x | i.IsPositive x ∧ (i.coords (pairModel x)).1 ∈ (i.charts ψ).1.target ∧
    (i.coords (pairModel x)).2 ∈ (i.charts ψ).2.target}

variable {ψ : OpenPartialHomeomorph M E₃}

theorem isOpen_seen (i : PairPiece M) : IsOpen (i.seen ψ) :=
  i.isOpen_isPositive.inter
    (((i.charts ψ).1.open_target.preimage i.continuous_coords.fst).inter
      ((i.charts ψ).2.open_target.preimage i.continuous_coords.snd))

theorem continuousOn_pair (i : PairPiece M) : ContinuousOn (i.pair ψ) (i.seen ψ) :=
  ((i.charts ψ).1.continuousOn_symm.comp i.continuous_coords.fst.continuousOn
    fun _ hx => hx.2.1).prodMk ((i.charts ψ).2.continuousOn_symm.comp
      i.continuous_coords.snd.continuousOn fun _ hx => hx.2.2)

theorem isOpen_domain [T2Space M] (i : PairPiece M) : IsOpen (i.domain ψ) := by
  have key : ∀ {O : Set (M × M)}, IsOpen O → IsOpen (i.seen ψ ∩ i.pair ψ ⁻¹' O) := fun hO =>
    i.continuousOn_pair.isOpen_inter_preimage i.isOpen_seen hO
  have h1 : IsOpen {z : M × M | z.1 ≠ ψ.symm 0} := isOpen_ne_fun continuous_fst continuous_const
  have h2 : IsOpen {z : M × M | z.2 ≠ ψ.symm 0} := isOpen_ne_fun continuous_snd continuous_const
  have h3 : IsOpen {z : M × M | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hn : ∀ k ε', Continuous fun x : PairModel => normalVector k ε' x.2.1 := fun k ε' =>
    (contDiff_normalVector k ε').continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hp : ∀ l ε, Continuous fun x : PairModel => polarVector l ε x.1.1 := fun l ε =>
    (contDiff_polarVector l ε).continuous.comp (continuous_subtype_val.comp continuous_fst)
  cases i with
  | apart => exact key (isOpen_finitePairs _)
  | single s x₀ l ε c =>
    cases s with
    | diagonal => exact key (h1.inter h2)
    | first => exact key (h3.inter h2)
    | second => exact key (h3.inter h1)
  | double s k ε' l ε =>
    refine (isOpen_seen _).inter ?_
    cases s with
    | diagonal => exact isOpen_ne_fun ((hn k ε').add (hp l ε)) continuous_const
    | first => exact isOpen_ne_fun (hn k ε') (hp l ε)
    | second => exact isOpen_ne_fun (hn k ε') (hp l ε)

/-- The scales of a piece. -/
def IsSeparated : PairPiece M → PairModel → Prop
  | apart _ _ _, _ => True
  | single _ _ _ _ _, x => x.1.1 0 ≠ 0
  | double _ _ _ _ _, x => x.1.1 0 ≠ 0 ∧ x.2.1 0 ≠ 0

/-- The points are finite and distinct if and only if the scales are not zero. -/
theorem pair_mem_finitePairs_iff (hψ : (0 : E₃) ∈ ψ.target) {i : PairPiece M} {x : PairModel}
    (hx : x ∈ i.domain ψ) : i.pair ψ x ∈ finitePairs ψ.symm ↔ i.IsSeparated x := by
  obtain ⟨⟨-, h1, h2⟩, h3⟩ := hx
  cases i with
  | apart => exact iff_of_true h3 trivial
  | single s x₀ l ε c =>
    refine Iff.trans ?_ (polarVector_eq_zero_iff (l := l) (ε := ε)).not
    cases s with
    | diagonal =>
      refine ⟨fun h h0 => h.1 ?_, fun h => ⟨fun he => h ?_, h3.1, h3.2⟩⟩
      · exact congrArg (chartAt E₃ x₀).symm (by simp [coords, PairFace.place, h0])
      · simpa [coords, PairFace.place] using (chartAt E₃ x₀).symm.injOn h1 h2 he
    | first =>
      refine ⟨fun h h0 => h.2.1 (congrArg ψ.symm h0), fun h => ⟨h3.1, fun he => h ?_, h3.2⟩⟩
      exact ψ.symm.injOn h1 hψ he
    | second =>
      refine ⟨fun h h0 => h.2.2 (congrArg ψ.symm h0), fun h => ⟨h3.1, h3.2, fun he => h ?_⟩⟩
      exact ψ.symm.injOn h2 hψ he
  | double s k ε' l ε =>
    have e1 : x.1.1 0 ≠ 0 ↔ polarVector l ε x.1.1 ≠ 0 := polarVector_eq_zero_iff.not.symm
    have e2 := normalVector_ne_zero k ε' x.2.1
    have e : (double s k ε' l ε : PairPiece M).pair ψ x ∈ finitePairs ψ.symm ↔
        ((double s k ε' l ε : PairPiece M).coords (pairModel x)).1 ≠
          ((double s k ε' l ε : PairPiece M).coords (pairModel x)).2 ∧
        ((double s k ε' l ε : PairPiece M).coords (pairModel x)).1 ≠ 0 ∧
        ((double s k ε' l ε : PairPiece M).coords (pairModel x)).2 ≠ 0 :=
      and_congr (ψ.symm.injOn.eq_iff h1 h2).not
        (and_congr (ψ.symm.injOn.eq_iff h1 hψ).not (ψ.symm.injOn.eq_iff h2 hψ).not)
    rw [e]
    set q := x.2.1 0 with hq
    set N := normalVector k ε' x.2.1 with hN
    set P := polarVector l ε x.1.1 with hP
    have hne : ∀ {a b : E₃}, q • a ≠ q • b ↔ q ≠ 0 ∧ a ≠ b := fun {a b} => by
      rw [ne_eq, ← sub_eq_zero, ← smul_sub, smul_eq_zero, not_or, sub_eq_zero]
    have hn0 : ∀ {a : E₃}, q • a ≠ 0 ↔ q ≠ 0 ∧ a ≠ 0 := smul_ne_zero_iff
    cases s with
    | diagonal =>
      have h4 : N + P ≠ 0 := h3
      show q • N ≠ q • N + q • P ∧ q • N ≠ 0 ∧ q • N + q • P ≠ 0 ↔ x.1.1 0 ≠ 0 ∧ q ≠ 0
      rw [← smul_add, hne, hn0, hn0, left_ne_add, e1]
      tauto
    | first =>
      have h4 : N ≠ P := h3
      show q • P ≠ q • N ∧ q • P ≠ 0 ∧ q • N ≠ 0 ↔ x.1.1 0 ≠ 0 ∧ q ≠ 0
      rw [hne, hn0, hn0, e1, ne_comm (a := P)]
      tauto
    | second =>
      have h4 : N ≠ P := h3
      show q • N ≠ q • P ∧ q • N ≠ 0 ∧ q • P ≠ 0 ↔ x.1.1 0 ≠ 0 ∧ q ≠ 0
      rw [hne, hn0, hn0, e1]
      tauto

theorem dense_pos : Dense {x : PairModel | 0 < x.1.1 0 ∧ 0 < x.2.1 0} := by
  intro x
  have hf : Continuous fun s : ℝ => ((⟨x.1.1 + |s| • shift 1, by
      simpa [shift] using add_nonneg x.1.2 (abs_nonneg s)⟩, ⟨x.2.1 + |s| • shift 1, by
      simpa [shift] using add_nonneg x.2.2 (abs_nonneg s)⟩) : PairModel) :=
    (Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk (by fun_prop) _)
  have h0 := hf.tendsto 0
  simp only [abs_zero, zero_smul, add_zero] at h0
  refine mem_closure_of_tendsto (h0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact ⟨by simpa [shift] using add_pos_of_nonneg_of_pos x.1.2 (abs_pos.2 hs.ne'),
    by simpa [shift] using add_pos_of_nonneg_of_pos x.2.2 (abs_pos.2 hs.ne')⟩

/-- Pairs of distinct finite points are dense in every piece. -/
theorem subset_closure_core [T2Space M] (hψ : (0 : E₃) ∈ ψ.target) (i : PairPiece M) :
    i.domain ψ ⊆ closure (i.core ψ) := by
  refine (dense_pos.open_subset_closure_inter i.isOpen_domain).trans
    (closure_mono fun x hx => ⟨hx.1, (pair_mem_finitePairs_iff hψ hx.1).2 ?_⟩)
  cases i with
  | apart => trivial
  | single => exact hx.2.1.ne'
  | double => exact ⟨hx.2.1.ne', hx.2.2.ne'⟩

/-- A pair of distinct finite points has one set of coordinates in a piece. -/
theorem injOn_pair (hψ : (0 : E₃) ∈ ψ.target) (i : PairPiece M) :
    InjOn (i.pair ψ) (i.core ψ) := by
  rintro x ⟨hx, hxf⟩ y ⟨hy, -⟩ hxy
  have hs := (pair_mem_finitePairs_iff hψ hx).1 hxf
  have hc : i.coords (pairModel x) = i.coords (pairModel y) :=
    Prod.ext ((i.charts ψ).1.symm.injOn hx.1.2.1 hy.1.2.1 (congrArg Prod.fst hxy))
      ((i.charts ψ).2.symm.injOn hx.1.2.2 hy.1.2.2 (congrArg Prod.snd hxy))
  refine pairModel.injective ?_
  cases i with
  | apart =>
    exact Prod.ext (sub_left_injective (congrArg Prod.fst hc))
      (sub_left_injective (congrArg Prod.snd hc))
  | single s x₀ l ε c =>
    have h := s.place_injective hc
    exact Prod.ext (eq_of_polarVector_eq hs (congrArg Prod.fst h))
      (sub_left_injective (congrArg Prod.snd h))
  | double s k ε' l ε =>
    have h := s.place_injective hc
    have h2 : (pairModel x).2 = (pairModel y).2 := eq_of_polarVector_eq hs.2 (congrArg Prod.snd h)
    refine Prod.ext (eq_of_polarVector_eq (l := l) (ε := ε) hs.1 ?_) h2
    have h1 : (pairModel x).2 0 • polarVector l ε (pairModel x).1 =
      (pairModel y).2 0 • polarVector l ε (pairModel y).1 := congrArg Prod.fst h
    rw [← h2] at h1
    exact smul_right_injective E₃ hs.2 h1

variable [IsManifold (𝓡 3) ∞ M]

/-- The charts of a piece belong to the atlas. -/
theorem charts_mem_maximalAtlas (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (i : PairPiece M) :
    (i.charts ψ).1 ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      (i.charts ψ).2 ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
  cases i with
  | apart => exact ⟨IsManifold.chart_mem_maximalAtlas _, IsManifold.chart_mem_maximalAtlas _⟩
  | single s =>
    cases s with
    | diagonal => exact ⟨IsManifold.chart_mem_maximalAtlas _, IsManifold.chart_mem_maximalAtlas _⟩
    | first => exact ⟨hψ, IsManifold.chart_mem_maximalAtlas _⟩
    | second => exact ⟨IsManifold.chart_mem_maximalAtlas _, hψ⟩
  | double => exact ⟨hψ, hψ⟩

/-- The pair of points depends smoothly on the coordinates. -/
theorem contMDiffOn_pair (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (i : PairPiece M) :
    ContMDiffOn pairModel ((𝓡 3).prod (𝓡 3)) ∞ (i.pair ψ) (i.domain ψ) := by
  have h1 : ContMDiff pairModel 𝓘(ℝ, E₃ × E₃) ∞ fun x => i.coords (pairModel x) :=
    i.contDiff_coords.contMDiff.comp pairModel.contMDiff
  have h2 : ContMDiff pairModel (𝓡 3) ∞ fun x => (i.coords (pairModel x)).1 :=
    contDiff_fst.contMDiff.comp h1
  have h3 : ContMDiff pairModel (𝓡 3) ∞ fun x => (i.coords (pairModel x)).2 :=
    contDiff_snd.contMDiff.comp h1
  obtain ⟨h4, h5⟩ := charts_mem_maximalAtlas hψ i
  exact ((contMDiffOn_symm_of_mem_maximalAtlas h4).comp h2.contMDiffOn fun _ hx =>
    hx.1.2.1).prodMk ((contMDiffOn_symm_of_mem_maximalAtlas h5).comp h3.contMDiffOn fun _ hx =>
      hx.1.2.2)

end PairPiece

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M}

namespace IsEndParametrisation

/-- The parametrisation of a neighbourhood of the point at infinity as a chart. -/
def chart (he : IsEndParametrisation o e) : OpenPartialHomeomorph M E₃ where
  toFun := endCoord e
  invFun := e
  source := e '' Metric.ball 0 1
  target := Metric.ball 0 1
  map_source' := by
    rintro _ ⟨w, hw, rfl⟩
    rwa [he.endCoord_apply hw]
  map_target' _ hw := mem_image_of_mem e hw
  left_inv' := by
    rintro _ ⟨w, hw, rfl⟩
    rw [he.endCoord_apply hw]
  right_inv' _ hw := he.endCoord_apply hw
  open_source := he.isOpen_image Metric.isOpen_ball subset_rfl
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rintro _ ⟨w, hw, rfl⟩
    exact (he.contMDiffAt_endCoord hw).continuousAt.continuousWithinAt
  continuousOn_invFun _ hw := (he.contMDiffAt hw).continuousAt.continuousWithinAt

theorem zero_mem_chart_target (he : IsEndParametrisation o e) : (0 : E₃) ∈ he.chart.target :=
  Metric.mem_ball_self one_pos

/-- This chart belongs to the atlas. -/
theorem chart_mem_maximalAtlas (he : IsEndParametrisation o e) :
    he.chart ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
  refine he.chart.mem_maximalAtlas_of_contMDiffOn ?_ fun w hw =>
    (he.contMDiffAt hw).contMDiffWithinAt
  rintro _ ⟨w, hw, rfl⟩
  exact (he.contMDiffAt_endCoord hw).contMDiffWithinAt

end IsEndParametrisation

variable [T2Space M]

/-- The pieces of the compactified space of pairs, with the pairs of distinct finite points as their
cores. -/
def pairPieces (he : IsEndParametrisation o e) : GluingPieces.{u} PairModel (M × M) where
  Index := PairPiece M
  dom i := ⟨i.domain he.chart, i.isOpen_domain⟩
  core i := i.core he.chart
  subset_closure := PairPiece.subset_closure_core he.zero_mem_chart_target
  param i := i.pair he.chart
  injOn := PairPiece.injOn_pair he.zero_mem_chart_target

/-- The **compactified space of pairs** `C₂` of distinct points of a three-manifold other than a
point at infinity: a manifold with corners.  It is Hausdorff (`Manifold.PairSpace.t2Space`), and
compact if the three-manifold is (`Manifold.PairSpace.compactSpace`). -/
abbrev PairSpace (he : IsEndParametrisation o e) : Type u := (pairPieces he).Space pairModel

namespace PairSpace

variable (he : IsEndParametrisation o e)

/-- The pair of points of `M` below a point of the compactified space. -/
def blowDown : PairSpace he → M × M :=
  (pairPieces he).desc pairModel fun i =>
    (PairPiece.contMDiffOn_pair he.chart_mem_maximalAtlas i).continuousOn

/-- The map to the pairs of points is smooth. -/
theorem contMDiff_blowDown : ContMDiff pairModel ((𝓡 3).prod (𝓡 3)) ∞ (blowDown he) :=
  GluingPieces.contMDiff_desc (PairPiece.contMDiffOn_pair he.chart_mem_maximalAtlas)

end PairSpace

end Manifold
