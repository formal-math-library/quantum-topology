/-
Lifts of lifts: cutting a stated tangle in two steps.
-/
import Canon.Skein.TangleGluing
import Canon.Skein.TangleLift
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.TangleGluingUnique

/-!
# Lifts of lifts of a stated tangle

A surface `S` is cut into pieces, and every piece is cut again into copies of one surface `D`;
taken together the copies of `D` cut `S`.  This file compares the two ways of lifting a stated
tangle `K` of `S` to the copies of `D`: at once, along the composite maps, or in two steps,
first to the pieces and then from each piece to its copies of `D`.  The tangles are cut as they
stand, and all the statements are about sets of points and labels; no isotopy occurs.

The first step is a gluing of two pieces (`Skein.StatedTangle.IsGluing`) or a single map
(`Skein.StatedTangle.IsFaceLift` for a family with one member, which for a self-gluing is
`Skein.StatedTangle.IsSelfGluing`).

## Main results

* `Skein.StatedTangle.mem_ends_iff_of_vertical`: along a vertical segment of boundary points of
  its bands a stated tangle has one label.
* `Skein.StatedTangle.exists_isFaceLift_of_bands`: a family of stated tangles of `D` whose bands
  are the preimages of the bands of a tangle of a piece, with labels that agree at points glued
  in the piece, is a lift of that tangle with suitable states.
* `Skein.StatedTangle.IsFaceLift.eq_of_cover`: a stated tangle is determined by a lift of it
  along maps that cover the surface.
* `Skein.StatedTangle.IsGluing.isFaceLift_of_pieces`,
  `Skein.StatedTangle.IsGluing.exists_pieces_of_isFaceLift`: for a gluing of two pieces, lifts of
  the pieces of `K` form a lift of `K`, and every lift of `K` arises so.
* `Skein.StatedTangle.IsFaceLift.of_piece`, `Skein.StatedTangle.IsFaceLift.exists_piece`: the
  same for a single map.
* `Skein.StatedTangle.isSelfGluing_iff_isFaceLift`: cutting along a self-gluing is lifting along
  one map.
* `Skein.StatedTangle.finite_setOf_isFaceLift`: a stated tangle has finitely many lifts.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ D : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [TopologicalSpace S₂] [ChartedSpace H S₂]
  [TopologicalSpace D] [ChartedSpace H D] {L : Type*}

/-! ### Labels along vertical segments -/

/-- The preimage of a set of the thickened surface under a composite of maps of surfaces. -/
theorem preimage_prodMap_comp {A B C : Type*} (g : B → C) (f : A → B) (s : Set (C × ℝ)) :
    Prod.map f (id : ℝ → ℝ) ⁻¹' (Prod.map g id ⁻¹' s) = Prod.map (g ∘ f) id ⁻¹' s :=
  rfl

/-- Every boundary point of the bands of a stated tangle has a label. -/
theorem StatedTangle.exists_mem_ends {X : Set S} (T : StatedTangle I X L) {p : S × ℝ}
    (hp : p ∈ T.1.1) (hb : p.1 ∈ I.boundary S) : ∃ l, p ∈ T.1.2 l := by
  have h : p ∈ {p | ∃ l, p ∈ T.1.2 l} := by
    rw [T.iUnion_ends_eq_inter_boundary]
    exact ⟨hp, TangleStack.mem_boundary_prod_real_iff.2 hb⟩
  exact h

/-- A boundary point of the bands of a stated tangle has only one label. -/
theorem StatedTangle.eq_of_mem_ends {X : Set S} (T : StatedTangle I X L) {p : S × ℝ} {l l' : L}
    (hl : p ∈ T.1.2 l) (hl' : p ∈ T.1.2 l') : l = l' := by
  have hp := T.ends_subset_inter_boundary l hl
  exact (T.existsUnique_mem_ends hp.1 hp.2).unique hl hl'

/-- **Along a vertical segment of boundary points of its bands a stated tangle has one label.**
If the points `(z, x)`, for `x` in a connected set `J` of heights, all belong to the bands of
the tangle and `z` is a boundary point of the surface, then two of them have the same label. -/
theorem StatedTangle.mem_ends_iff_of_vertical [Finite L] {X : Set S} (T : StatedTangle I X L)
    {z : S} {J : Set ℝ} (hJ : IsPreconnected J) (hsub : ∀ x ∈ J, (z, x) ∈ T.1.1)
    (hz : z ∈ I.boundary S) {x x' : ℝ} (hx : x ∈ J) (hx' : x' ∈ J) (l : L) :
    (z, x) ∈ T.1.2 l ↔ (z, x') ∈ T.1.2 l := by
  have key : ∀ {y y' : ℝ}, y ∈ J → y' ∈ J → (z, y) ∈ T.1.2 l → (z, y') ∈ T.1.2 l := by
    intro y y' hy hy' hl
    have hv : IsClosed (⋃ l' ∈ {l' : L | l' ≠ l}, {x : ℝ | (z, x) ∈ T.1.2 l'}) :=
      (Set.toFinite _).isClosed_biUnion fun l' _ => T.isClosed_setOf_mem_ends l' z
    have hcov : J ⊆ {x : ℝ | (z, x) ∈ T.1.2 l} ∪
        ⋃ l' ∈ {l' : L | l' ≠ l}, {x : ℝ | (z, x) ∈ T.1.2 l'} := by
      intro s hs
      obtain ⟨l', hl'⟩ := T.exists_mem_ends (hsub s hs) hz
      by_cases hll : l' = l
      · exact Or.inl (hll ▸ hl')
      · exact Or.inr (mem_biUnion (show l' ∈ {l' : L | l' ≠ l} from hll) hl')
    have hdis : J ∩ ({x : ℝ | (z, x) ∈ T.1.2 l} ∩
        ⋃ l' ∈ {l' : L | l' ≠ l}, {x : ℝ | (z, x) ∈ T.1.2 l'}) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro s ⟨-, h1, h2⟩
      obtain ⟨l', hl', h3⟩ := mem_iUnion₂.1 h2
      exact hl' (T.eq_of_mem_ends h3 h1)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hJ) _ _
      (T.isClosed_setOf_mem_ends l z) hv hcov hdis with h1 | h1
    · exact h1 hy'
    · exfalso
      obtain ⟨l', hl', h3⟩ := mem_iUnion₂.1 (h1 hy)
      exact hl' (T.eq_of_mem_ends h3 hl)
  exact ⟨key hx hx', key hx' hx⟩

/-! ### A stated tangle and its lifts along maps that cover the surface -/

section Lift

variable {F₁ : Type*} {χ₁ : F₁ → D → S₁} {L₁ L₁' : StatedTangle I (I.boundary S₁) L}
  {T₁ : F₁ → StatedTangle I (I.boundary D) L}

/-- An end of a piece of a lift, over a point that goes to the boundary, lies on an end of the
tangle with the same label. -/
theorem StatedTangle.IsFaceLift.mem_ends_of_mem (h : StatedTangle.IsFaceLift χ₁ L₁ T₁) {f : F₁}
    {d : D} {x : ℝ} {l : L} (hb : χ₁ f d ∈ I.boundary S₁) (hd : (d, x) ∈ (T₁ f).1.2 l) :
    (χ₁ f d, x) ∈ L₁.1.2 l :=
  (h.2.1 f l (d, x) hb).1 hd

/-- Over an end of the tangle the pieces of a lift have ends with the same label. -/
theorem StatedTangle.IsFaceLift.mem_of_mem_ends (h : StatedTangle.IsFaceLift χ₁ L₁ T₁) {f : F₁}
    {d : D} {x : ℝ} {l : L} (hd : (χ₁ f d, x) ∈ L₁.1.2 l) : (d, x) ∈ (T₁ f).1.2 l :=
  (h.2.1 f l (d, x) (L₁.fst_mem_of_mem_ends hd)).2 hd

/-- **A stated tangle is determined by a lift of it** along maps that cover the surface: its
bands are the images of the bands of the pieces, and its ends carry their labels. -/
theorem StatedTangle.IsFaceLift.eq_of_cover (h : StatedTangle.IsFaceLift χ₁ L₁ T₁)
    (h' : StatedTangle.IsFaceLift χ₁ L₁' T₁) (hcov : ∀ x : S₁, ∃ f d, χ₁ f d = x) :
    L₁ = L₁' := by
  have hbands : ∀ {U U' : StatedTangle I (I.boundary S₁) L}, StatedTangle.IsFaceLift χ₁ U T₁ →
      StatedTangle.IsFaceLift χ₁ U' T₁ → U.1.1 ⊆ U'.1.1 := by
    intro U U' hU hU' p hp
    obtain ⟨f, d, hd⟩ := hcov p.1
    have h1 : (d, p.2) ∈ (T₁ f).1.1 := by
      rw [hU.1 f]
      change (χ₁ f d, p.2) ∈ U.1.1
      rwa [hd]
    rw [hU'.1 f] at h1
    have h2 : (χ₁ f d, p.2) ∈ U'.1.1 := h1
    rwa [hd] at h2
  have hends : ∀ {U U' : StatedTangle I (I.boundary S₁) L}, StatedTangle.IsFaceLift χ₁ U T₁ →
      StatedTangle.IsFaceLift χ₁ U' T₁ → ∀ l, U.1.2 l ⊆ U'.1.2 l := by
    intro U U' hU hU' l p hp
    obtain ⟨f, d, hd⟩ := hcov p.1
    have hb : χ₁ f d ∈ I.boundary S₁ := hd ▸ U.fst_mem_of_mem_ends hp
    have h1 : (d, p.2) ∈ (T₁ f).1.2 l := hU.mem_of_mem_ends (by rw [hd]; exact hp)
    have h2 := hU'.mem_ends_of_mem hb h1
    rwa [hd] at h2
  exact Subtype.ext (Prod.ext (Subset.antisymm (hbands h h') (hbands h' h))
    (funext fun l => Subset.antisymm (hends h h' l) (hends h' h l)))

/-- **States read off from the pieces.**  Let the maps `χ₁ f : D → S₁` cover `S₁` and send only
boundary points to boundary points, let `K₁` be a stated tangle of `S₁` and `T₁ f` stated tangles
of `D` whose bands are the preimages of the bands of `K₁`, and such that two ends of the `T₁ f`
at the same height over points with the same image in `S₁` carry the same label.  Then the bands
of `K₁` carry a state for which the family `T₁` is a lift of the tangle. -/
theorem StatedTangle.exists_isFaceLift_of_bands [Finite L]
    (hcov : ∀ x : S₁, ∃ f d, χ₁ f d = x)
    (hbd : ∀ f d, χ₁ f d ∈ I.boundary S₁ → d ∈ I.boundary D)
    (K₁ : StatedTangle I (I.boundary S₁) L)
    (h1 : ∀ f, (T₁ f).1.1 = Prod.map (χ₁ f) id ⁻¹' K₁.1.1)
    (h3 : ∀ f g l, ∀ p q : D × ℝ, χ₁ f p.1 = χ₁ g q.1 → p.2 = q.2 →
      (p ∈ (T₁ f).1.2 l ↔ q ∈ (T₁ g).1.2 l)) :
    ∃ L₁ : StatedTangle I (I.boundary S₁) L,
      L₁.1.1 = K₁.1.1 ∧ StatedTangle.IsFaceLift χ₁ L₁ T₁ := by
  obtain ⟨n, m, c, a, σ₀, h, hB, -⟩ := K₁.2
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the base point of an end, and a point of `D` above it
  have hbase : ∀ e : Fin m × Bool, (a e.1 (endParam e.2, 0)).1 ∈ I.boundary S₁ := fun e =>
    (h.2.1 e.1 _ (endParam_mem e.2) 0 h0).1
  have hend : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      a e.1 (endParam e.2, s) = ((a e.1 (endParam e.2, 0)).1, (a e.1 (endParam e.2, s)).2) :=
    fun e s hs => Prod.ext (h.2.1 e.1 _ (endParam_mem e.2) s hs).2 rfl
  choose fe de hfd using fun e : Fin m × Bool => hcov (a e.1 (endParam e.2, 0)).1
  have hde : ∀ e, de e ∈ I.boundary D := fun e =>
    hbd (fe e) (de e) (by rw [hfd]; exact hbase e)
  -- the heights of an end
  set g : Fin m × Bool → ℝ → ℝ := fun e s => (a e.1 (endParam e.2, s)).2 with hg
  have hmem : ∀ e s, s ∈ Icc (-1 : ℝ) 1 → (de e, g e s) ∈ (T₁ (fe e)).1.1 := by
    intro e s hs
    rw [h1]
    change (χ₁ (fe e) (de e), g e s) ∈ K₁.1.1
    rw [hfd, hg, ← hend e s hs, hB]
    exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)
  have hJ : ∀ e, IsPreconnected (g e '' Icc (-1 : ℝ) 1) := fun e =>
    isPreconnected_Icc.image _ (continuous_snd.comp_continuousOn
      ((h.1.2.1 e.1).continuousOn.comp (by fun_prop) fun s hs => endParam_mem_bandRect e.2 hs))
  choose σ hσ using fun e => (T₁ (fe e)).exists_mem_ends (hmem e 0 h0) (hde e)
  have hσ' : ∀ e s, s ∈ Icc (-1 : ℝ) 1 → (de e, g e s) ∈ (T₁ (fe e)).1.2 (σ e) := by
    intro e s hs
    refine ((T₁ (fe e)).mem_ends_iff_of_vertical (hJ e) ?_ (hde e) ⟨0, h0, rfl⟩ ⟨s, hs, rfl⟩
      (σ e)).1 (hσ e)
    rintro _ ⟨s', hs', rfl⟩
    exact hmem e s' hs'
  -- the tangle with the new state
  set L₁ : StatedTangle I (I.boundary S₁) L :=
    ⟨(K₁.1.1, bandEnds a fun j b => σ (j, b)), n, m, c, a, fun j b => σ (j, b), h, hB, rfl⟩
  have key : ∀ f l (p : D × ℝ), χ₁ f p.1 ∈ I.boundary S₁ → p ∈ (T₁ f).1.2 l →
      (χ₁ f p.1, p.2) ∈ L₁.1.2 l := by
    intro f l p hpb hp
    have hp1 : p ∈ (T₁ f).1.1 := ((T₁ f).ends_subset_inter_boundary l hp).1
    rw [h1] at hp1
    have hp2 : (χ₁ f p.1, p.2) ∈ bandSystemSet c a := hB ▸ hp1
    obtain ⟨j, t, ht, s, hs, hq⟩ := h.exists_end_of_mem_boundary hp2
      (TangleStack.mem_boundary_prod_real_iff.2 hpb)
    obtain ⟨b, rfl⟩ : ∃ b, endParam b = t := by
      rcases ht with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hx : χ₁ (fe (j, b)) (de (j, b)) = χ₁ f p.1 := by
      rw [hfd]
      change (a j (endParam b, 0)).1 = χ₁ f p.1
      rw [← (h.2.1 j _ (endParam_mem b) s hs).2, hq]
    have hh : g (j, b) s = p.2 := congrArg Prod.snd hq
    have h4 : (de (j, b), p.2) ∈ (T₁ (fe (j, b))).1.2 l :=
      (h3 f (fe (j, b)) l p (de (j, b), p.2) hx.symm rfl).1 hp
    have h5 := hσ' (j, b) s hs
    rw [hh] at h5
    have hl : σ (j, b) = l := (T₁ (fe (j, b))).eq_of_mem_ends h5 h4
    change (χ₁ f p.1, p.2) ∈ bandEnds a (fun j b => σ (j, b)) l
    exact mem_bandEnds_iff.2 ⟨(j, b), hl, s, hs, hq⟩
  refine ⟨L₁, rfl, h1, fun f l p hpb => ⟨key f l p hpb, fun hp => ?_⟩, h3⟩
  have hp1 : p ∈ (T₁ f).1.1 := by
    rw [h1]
    exact (L₁.ends_subset_inter_boundary l hp).1
  obtain ⟨l', hl'⟩ := (T₁ f).exists_mem_ends hp1 (hbd f p.1 hpb)
  rwa [L₁.eq_of_mem_ends hp (key f l' p hpb hl')]

end Lift

/-! ### A gluing of two pieces -/

section Gluing

variable {F₁ F₂ F : Type*} {j₁ : S₁ → S} {j₂ : S₂ → S} {χ₁ : F₁ → D → S₁} {χ₂ : F₂ → D → S₂}
  {χ : F → D → S} {φ₁ : F₁ → F} {φ₂ : F₂ → F} {K : StatedTangle I (I.boundary S) L}
  {T₀ : F → StatedTangle I (I.boundary D) L}

omit [ChartedSpace H S] in
/-- Two points of the two pieces of a gluing that are glued to each other are boundary points of
the pieces. -/
theorem IsBoundaryGluing.mem_boundary_of_eq (hG : IsBoundaryGluing I j₁ j₂) {x : S₁} {y : S₂}
    (hxy : j₁ x = j₂ y) : x ∈ I.boundary S₁ ∧ y ∈ I.boundary S₂ := by
  obtain ⟨h₁, h₂, -, x₁, hx₁, x₂, hx₂, e₁, e₂⟩ := hG
  have hm : j₁ x ∈ range j₁ ∩ range j₂ := ⟨⟨x, rfl⟩, y, hxy.symm⟩
  constructor
  · rw [e₁] at hm
    obtain ⟨z, hz, hzx⟩ := hm
    rw [← h₁.injective hzx]
    exact connectedComponentIn_subset _ _ hz
  · rw [e₂, hxy] at hm
    obtain ⟨z, hz, hzy⟩ := hm
    rw [← h₂.injective hzy]
    exact connectedComponentIn_subset _ _ hz

/-- **Lifts of the pieces form a lift.**  Let `K` be glued from the stated tangles `L₁` of `S₁`
and `L₂` of `S₂`, and let the maps `χ f : D → S` be the composites of the gluing maps with maps
`χ₁ f : D → S₁` and `χ₂ f : D → S₂`.  A family of stated tangles of `D` that restricts to a
lift of `L₁` along the `χ₁ f` and to a lift of `L₂` along the `χ₂ f` is a lift of `K` along the
`χ f`. -/
theorem StatedTangle.IsGluing.isFaceLift_of_pieces
    (hφ : ∀ f, (∃ f₁, φ₁ f₁ = f) ∨ ∃ f₂, φ₂ f₂ = f)
    (hχ₁ : ∀ f d, χ (φ₁ f) d = j₁ (χ₁ f d)) (hχ₂ : ∀ f d, χ (φ₂ f) d = j₂ (χ₂ f d))
    {L₁ : StatedTangle I (I.boundary S₁) L} {L₂ : StatedTangle I (I.boundary S₂) L}
    (hK : K.IsGluing j₁ j₂ L₁ L₂) (h₁ : StatedTangle.IsFaceLift χ₁ L₁ (T₀ ∘ φ₁))
    (h₂ : StatedTangle.IsFaceLift χ₂ L₂ (T₀ ∘ φ₂)) : StatedTangle.IsFaceLift χ K T₀ := by
  obtain ⟨hG, hB₁, hB₂, hl₁, hl₂, hl⟩ := hK
  -- the ends of a piece over points that go to the boundary of `S`
  have e₁ : ∀ f l (p : D × ℝ), j₁ (χ₁ f p.1) ∈ I.boundary S →
      (p ∈ (T₀ (φ₁ f)).1.2 l ↔ (j₁ (χ₁ f p.1), p.2) ∈ K.1.2 l) := by
    intro f l p hb
    have hiff := hl₁ l (χ₁ f p.1, p.2) hb
    constructor
    · intro hp
      have hp1 : p ∈ (T₀ (φ₁ f)).1.1 := ((T₀ (φ₁ f)).ends_subset_inter_boundary l hp).1
      have hp2 : (χ₁ f p.1, p.2) ∈ L₁.1.1 := by
        have := h₁.1 f
        rw [Function.comp_apply] at this
        rw [this] at hp1
        exact hp1
      rw [hB₁] at hp2
      obtain ⟨l', hl'⟩ := K.exists_mem_ends hp2 hb
      have h3 : (χ₁ f p.1, p.2) ∈ L₁.1.2 l' := (hl₁ l' (χ₁ f p.1, p.2) hb).2 hl'
      have h4 : p ∈ (T₀ (φ₁ f)).1.2 l' := h₁.mem_of_mem_ends h3
      rwa [(T₀ (φ₁ f)).eq_of_mem_ends hp h4]
    · intro hp
      exact h₁.mem_of_mem_ends (hiff.2 hp)
  have e₂ : ∀ f l (p : D × ℝ), j₂ (χ₂ f p.1) ∈ I.boundary S →
      (p ∈ (T₀ (φ₂ f)).1.2 l ↔ (j₂ (χ₂ f p.1), p.2) ∈ K.1.2 l) := by
    intro f l p hb
    have hiff := hl₂ l (χ₂ f p.1, p.2) hb
    constructor
    · intro hp
      have hp1 : p ∈ (T₀ (φ₂ f)).1.1 := ((T₀ (φ₂ f)).ends_subset_inter_boundary l hp).1
      have hp2 : (χ₂ f p.1, p.2) ∈ L₂.1.1 := by
        have := h₂.1 f
        rw [Function.comp_apply] at this
        rw [this] at hp1
        exact hp1
      rw [hB₂] at hp2
      obtain ⟨l', hl'⟩ := K.exists_mem_ends hp2 hb
      have h3 : (χ₂ f p.1, p.2) ∈ L₂.1.2 l' := (hl₂ l' (χ₂ f p.1, p.2) hb).2 hl'
      have h4 : p ∈ (T₀ (φ₂ f)).1.2 l' := h₂.mem_of_mem_ends h3
      rwa [(T₀ (φ₂ f)).eq_of_mem_ends hp h4]
    · intro hp
      exact h₂.mem_of_mem_ends (hiff.2 hp)
  -- ends of pieces of the two surfaces that are glued to each other
  have e₁₂ : ∀ f g l (p q : D × ℝ), j₁ (χ₁ f p.1) = j₂ (χ₂ g q.1) → p.2 = q.2 →
      (p ∈ (T₀ (φ₁ f)).1.2 l ↔ q ∈ (T₀ (φ₂ g)).1.2 l) := by
    intro f g l p q hpq hh
    obtain ⟨hb₁, hb₂⟩ := hG.mem_boundary_of_eq hpq
    have a₁ := h₁.2.1 f l p hb₁
    have a₂ := h₂.2.1 g l q hb₂
    rw [Function.comp_apply] at a₁ a₂
    rw [a₁, a₂]
    exact hl l (χ₁ f p.1, p.2) (χ₂ g q.1, q.2) hpq hh
  refine ⟨fun f => ?_, fun f l p hb => ?_, fun f g l p q hpq hh => ?_⟩
  · rcases hφ f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
    · have := h₁.1 f₁
      rw [Function.comp_apply] at this
      rw [this, hB₁, preimage_prodMap_comp, show χ (φ₁ f₁) = j₁ ∘ χ₁ f₁ from funext (hχ₁ f₁)]
    · have := h₂.1 f₂
      rw [Function.comp_apply] at this
      rw [this, hB₂, preimage_prodMap_comp, show χ (φ₂ f₂) = j₂ ∘ χ₂ f₂ from funext (hχ₂ f₂)]
  · rcases hφ f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
    · rw [hχ₁] at hb ⊢
      exact e₁ f₁ l p hb
    · rw [hχ₂] at hb ⊢
      exact e₂ f₂ l p hb
  · rcases hφ f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩ <;> rcases hφ g with ⟨g₁, rfl⟩ | ⟨g₂, rfl⟩
    · rw [hχ₁, hχ₁] at hpq
      exact h₁.2.2 f₁ g₁ l p q (hG.1.injective hpq) hh
    · rw [hχ₁, hχ₂] at hpq
      exact e₁₂ f₁ g₂ l p q hpq hh
    · rw [hχ₂, hχ₁] at hpq
      exact (e₁₂ g₁ f₂ l q p hpq.symm hh.symm).symm
    · rw [hχ₂, hχ₂] at hpq
      exact h₂.2.2 f₂ g₂ l p q (hG.2.1.injective hpq) hh

/-- **Every lift comes from lifts of pieces.**  Let `K` be a stated tangle of `S` that can be
cut along a gluing of `S₁` and `S₂`, and let the maps `χ f : D → S` be the composites of the
gluing maps with maps `χ₁ f : D → S₁` and `χ₂ f : D → S₂` that cover `S₁` and `S₂` and send only
boundary points to boundary points.  For every lift `T₀` of `K` along the `χ f`, the pieces of
`K` carry states with which they glue to `K` and have the restrictions of `T₀` as lifts. -/
theorem StatedTangle.IsGluing.exists_pieces_of_isFaceLift [Finite L]
    (hcov₁ : ∀ x : S₁, ∃ f d, χ₁ f d = x)
    (hbd₁ : ∀ f d, χ₁ f d ∈ I.boundary S₁ → d ∈ I.boundary D)
    (hcov₂ : ∀ x : S₂, ∃ f d, χ₂ f d = x)
    (hbd₂ : ∀ f d, χ₂ f d ∈ I.boundary S₂ → d ∈ I.boundary D)
    (hχ₁ : ∀ f d, χ (φ₁ f) d = j₁ (χ₁ f d)) (hχ₂ : ∀ f d, χ (φ₂ f) d = j₂ (χ₂ f d))
    {K₁ : StatedTangle I (I.boundary S₁) L} {K₂ : StatedTangle I (I.boundary S₂) L}
    (hK : K.IsGluing j₁ j₂ K₁ K₂) (hT₀ : StatedTangle.IsFaceLift χ K T₀) :
    ∃ (L₁ : StatedTangle I (I.boundary S₁) L) (L₂ : StatedTangle I (I.boundary S₂) L),
      K.IsGluing j₁ j₂ L₁ L₂ ∧ StatedTangle.IsFaceLift χ₁ L₁ (T₀ ∘ φ₁) ∧
        StatedTangle.IsFaceLift χ₂ L₂ (T₀ ∘ φ₂) := by
  obtain ⟨hG, hB₁, hB₂, hl₁, hl₂, -⟩ := hK
  obtain ⟨hT1, hT2, hT3⟩ := hT₀
  obtain ⟨L₁, hL₁, hL₁'⟩ := StatedTangle.exists_isFaceLift_of_bands (T₁ := T₀ ∘ φ₁) hcov₁ hbd₁ K₁
    (fun f => by
      rw [Function.comp_apply, hT1, hB₁, preimage_prodMap_comp,
        show χ (φ₁ f) = j₁ ∘ χ₁ f from funext (hχ₁ f)])
    (fun f g l p q hpq hh => hT3 (φ₁ f) (φ₁ g) l p q (by rw [hχ₁, hχ₁, hpq]) hh)
  obtain ⟨L₂, hL₂, hL₂'⟩ := StatedTangle.exists_isFaceLift_of_bands (T₁ := T₀ ∘ φ₂) hcov₂ hbd₂ K₂
    (fun f => by
      rw [Function.comp_apply, hT1, hB₂, preimage_prodMap_comp,
        show χ (φ₂ f) = j₂ ∘ χ₂ f from funext (hχ₂ f)])
    (fun f g l p q hpq hh => hT3 (φ₂ f) (φ₂ g) l p q (by rw [hχ₂, hχ₂, hpq]) hh)
  refine ⟨L₁, L₂, ⟨hG, hL₁.trans hB₁, hL₂.trans hB₂, fun l p hb => ?_, fun l p hb => ?_,
    fun l p₁ p₂ hp hh => ?_⟩, hL₁', hL₂'⟩
  · obtain ⟨f, d, hd⟩ := hcov₁ p.1
    have hT := hT2 (φ₁ f) l (d, p.2) (by rw [hχ₁, hd]; exact hb)
    rw [hχ₁, hd] at hT
    constructor
    · intro hp
      exact hT.1 (hL₁'.mem_of_mem_ends (by rw [hd]; exact hp))
    · intro hp
      have hb₁ : p.1 ∈ I.boundary S₁ := K₁.fst_mem_of_mem_ends ((hl₁ l p hb).2 hp)
      have := hL₁'.mem_ends_of_mem (f := f) (d := d) (x := p.2) (l := l) (by rw [hd]; exact hb₁)
        (hT.2 hp)
      rwa [hd] at this
  · obtain ⟨f, d, hd⟩ := hcov₂ p.1
    have hT := hT2 (φ₂ f) l (d, p.2) (by rw [hχ₂, hd]; exact hb)
    rw [hχ₂, hd] at hT
    constructor
    · intro hp
      exact hT.1 (hL₂'.mem_of_mem_ends (by rw [hd]; exact hp))
    · intro hp
      have hb₂ : p.1 ∈ I.boundary S₂ := K₂.fst_mem_of_mem_ends ((hl₂ l p hb).2 hp)
      have := hL₂'.mem_ends_of_mem (f := f) (d := d) (x := p.2) (l := l) (by rw [hd]; exact hb₂)
        (hT.2 hp)
      rwa [hd] at this
  · obtain ⟨f, d, hd⟩ := hcov₁ p₁.1
    obtain ⟨g, e, he⟩ := hcov₂ p₂.1
    obtain ⟨hb₁, hb₂⟩ := hG.mem_boundary_of_eq hp
    have hT := hT3 (φ₁ f) (φ₂ g) l (d, p₁.2) (e, p₂.2) (by rw [hχ₁, hχ₂, hd, he, hp]) hh
    constructor
    · intro h1
      have h2 : (d, p₁.2) ∈ (T₀ (φ₁ f)).1.2 l := hL₁'.mem_of_mem_ends (by rw [hd]; exact h1)
      have := hL₂'.mem_ends_of_mem (f := g) (d := e) (x := p₂.2) (l := l) (by rw [he]; exact hb₂)
        (hT.1 h2)
      rwa [he] at this
    · intro h1
      have h2 : (e, p₂.2) ∈ (T₀ (φ₂ g)).1.2 l := hL₂'.mem_of_mem_ends (by rw [he]; exact h1)
      have := hL₁'.mem_ends_of_mem (f := f) (d := d) (x := p₁.2) (l := l) (by rw [hd]; exact hb₁)
        (hT.2 h2)
      rwa [hd] at this

end Gluing

/-! ### A single map -/

section Single

variable {F₁ F : Type*} {j : S₁ → S} {χ₁ : F₁ → D → S₁} {χ : F → D → S} {φ : F₁ → F}
  {K : StatedTangle I (I.boundary S) L} {T₀ : F → StatedTangle I (I.boundary D) L}

/-- Cutting a stated tangle open along a self-gluing of the surface is lifting it along the
gluing map. -/
theorem StatedTangle.isSelfGluing_iff_isFaceLift {L₁ : StatedTangle I (I.boundary S₁) L} :
    K.IsSelfGluing j L₁ ↔
      IsBoundarySelfGluing I j ∧ StatedTangle.IsFaceLift (fun _ : Unit => j) K fun _ => L₁ :=
  ⟨fun h => ⟨h.1, fun _ => h.2.1, fun _ => h.2.2.1, fun _ _ => h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1 (), h.2.2.1 (), h.2.2.2 () ()⟩⟩

omit [ChartedSpace H S] in
/-- Two different points with the same image under a self-gluing are boundary points. -/
theorem IsBoundarySelfGluing.eq_or_mem_boundary (hG : IsBoundarySelfGluing I j) {x y : S₁}
    (hxy : j x = j y) : x = y ∨ (x ∈ I.boundary S₁ ∧ y ∈ I.boundary S₁) := by
  obtain ⟨-, x₁, -, x₂, -, -, -, h⟩ := hG
  rcases h x y hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨connectedComponentIn_subset _ _ h1, connectedComponentIn_subset _ _ h2⟩
  · exact Or.inr ⟨connectedComponentIn_subset _ _ h1, connectedComponentIn_subset _ _ h2⟩

/-- **A lift of a lift is a lift.**  Let `L₁` be a lift of the stated tangle `K` of `S` along a
map `j : S₁ → S` that identifies only boundary points, and let the maps `χ f : D → S` be the
composites of `j` with maps `χ₁ f : D → S₁`.  A family of stated tangles of `D` that is a lift
of `L₁` along the `χ₁ f` is a lift of `K` along the `χ f`. -/
theorem StatedTangle.IsFaceLift.of_piece (hφ : Function.Surjective φ)
    (hχ : ∀ f d, χ (φ f) d = j (χ₁ f d))
    (hj : ∀ x y, j x = j y → x = y ∨ (x ∈ I.boundary S₁ ∧ y ∈ I.boundary S₁))
    {L₁ : StatedTangle I (I.boundary S₁) L}
    (hK : StatedTangle.IsFaceLift (fun _ : Unit => j) K fun _ => L₁)
    (h₁ : StatedTangle.IsFaceLift χ₁ L₁ (T₀ ∘ φ)) : StatedTangle.IsFaceLift χ K T₀ := by
  have hB : L₁.1.1 = Prod.map j id ⁻¹' K.1.1 := hK.1 ()
  have hl : ∀ l, ∀ p : S₁ × ℝ, j p.1 ∈ I.boundary S → (p ∈ L₁.1.2 l ↔ (j p.1, p.2) ∈ K.1.2 l) :=
    hK.2.1 ()
  have hll : ∀ l, ∀ p q : S₁ × ℝ, j p.1 = j q.1 → p.2 = q.2 → (p ∈ L₁.1.2 l ↔ q ∈ L₁.1.2 l) :=
    hK.2.2 () ()
  refine ⟨fun f => ?_, fun f l p hb => ?_, fun f g l p q hpq hh => ?_⟩
  · obtain ⟨f₁, rfl⟩ := hφ f
    have := h₁.1 f₁
    rw [Function.comp_apply] at this
    rw [this, hB, preimage_prodMap_comp, show χ (φ f₁) = j ∘ χ₁ f₁ from funext (hχ f₁)]
  · obtain ⟨f₁, rfl⟩ := hφ f
    rw [hχ] at hb ⊢
    have hiff := hl l (χ₁ f₁ p.1, p.2) hb
    constructor
    · intro hp
      have hp1 : p ∈ (T₀ (φ f₁)).1.1 := ((T₀ (φ f₁)).ends_subset_inter_boundary l hp).1
      have hp2 : (χ₁ f₁ p.1, p.2) ∈ L₁.1.1 := by
        have := h₁.1 f₁
        rw [Function.comp_apply] at this
        rw [this] at hp1
        exact hp1
      rw [hB] at hp2
      obtain ⟨l', hl'⟩ := K.exists_mem_ends hp2 hb
      have h3 : (χ₁ f₁ p.1, p.2) ∈ L₁.1.2 l' := (hl l' (χ₁ f₁ p.1, p.2) hb).2 hl'
      have h4 : p ∈ (T₀ (φ f₁)).1.2 l' := h₁.mem_of_mem_ends h3
      rwa [(T₀ (φ f₁)).eq_of_mem_ends hp h4]
    · intro hp
      exact h₁.mem_of_mem_ends (hiff.2 hp)
  · obtain ⟨f₁, rfl⟩ := hφ f
    obtain ⟨g₁, rfl⟩ := hφ g
    rw [hχ, hχ] at hpq
    rcases hj _ _ hpq with h | ⟨hb₁, hb₂⟩
    · exact h₁.2.2 f₁ g₁ l p q h hh
    · have a₁ := h₁.2.1 f₁ l p hb₁
      have a₂ := h₁.2.1 g₁ l q hb₂
      rw [Function.comp_apply] at a₁ a₂
      rw [a₁, a₂]
      exact hll l (χ₁ f₁ p.1, p.2) (χ₁ g₁ q.1, q.2) hpq hh

/-- **Every lift comes from a lift of the piece.**  Let the stated tangle `K` of `S` have a lift
along a map `j : S₁ → S` that identifies only boundary points, and let the maps `χ f : D → S` be
the composites of `j` with maps `χ₁ f : D → S₁` that cover `S₁` and send only boundary points to
boundary points.  For every lift `T₀` of `K` along the `χ f`, the bands of the piece carry a
state with which the piece is a lift of `K` and has `T₀` as a lift. -/
theorem StatedTangle.IsFaceLift.exists_piece [Finite L]
    (hcov : ∀ x : S₁, ∃ f d, χ₁ f d = x)
    (hbd : ∀ f d, χ₁ f d ∈ I.boundary S₁ → d ∈ I.boundary D)
    (hχ : ∀ f d, χ (φ f) d = j (χ₁ f d))
    (hj : ∀ x y, j x = j y → x = y ∨ (x ∈ I.boundary S₁ ∧ y ∈ I.boundary S₁))
    {K₁ : StatedTangle I (I.boundary S₁) L}
    (hK : StatedTangle.IsFaceLift (fun _ : Unit => j) K fun _ => K₁)
    (hT₀ : StatedTangle.IsFaceLift χ K T₀) :
    ∃ L₁ : StatedTangle I (I.boundary S₁) L,
      StatedTangle.IsFaceLift (fun _ : Unit => j) K (fun _ => L₁) ∧
        StatedTangle.IsFaceLift χ₁ L₁ (T₀ ∘ φ) := by
  have hB : K₁.1.1 = Prod.map j id ⁻¹' K.1.1 := hK.1 ()
  have hl : ∀ l, ∀ p : S₁ × ℝ, j p.1 ∈ I.boundary S → (p ∈ K₁.1.2 l ↔ (j p.1, p.2) ∈ K.1.2 l) :=
    hK.2.1 ()
  obtain ⟨hT1, hT2, hT3⟩ := hT₀
  obtain ⟨L₁, hL₁, hL₁'⟩ := StatedTangle.exists_isFaceLift_of_bands (T₁ := T₀ ∘ φ) hcov hbd K₁
    (fun f => by
      rw [Function.comp_apply, hT1, hB, preimage_prodMap_comp,
        show χ (φ f) = j ∘ χ₁ f from funext (hχ f)])
    (fun f g l p q hpq hh => hT3 (φ f) (φ g) l p q (by rw [hχ, hχ, hpq]) hh)
  have key₂ : ∀ l, ∀ p : S₁ × ℝ, j p.1 ∈ I.boundary S →
      (p ∈ L₁.1.2 l ↔ (j p.1, p.2) ∈ K.1.2 l) := by
    intro l p hb
    obtain ⟨f, d, hd⟩ := hcov p.1
    have hT := hT2 (φ f) l (d, p.2) (by rw [hχ, hd]; exact hb)
    rw [hχ, hd] at hT
    constructor
    · intro hp
      exact hT.1 (hL₁'.mem_of_mem_ends (by rw [hd]; exact hp))
    · intro hp
      have hb₁ : p.1 ∈ I.boundary S₁ := K₁.fst_mem_of_mem_ends ((hl l p hb).2 hp)
      have := hL₁'.mem_ends_of_mem (f := f) (d := d) (x := p.2) (l := l) (by rw [hd]; exact hb₁)
        (hT.2 hp)
      rwa [hd] at this
  have key₃ : ∀ l, ∀ p q : S₁ × ℝ, j p.1 = j q.1 → p.2 = q.2 →
      (p ∈ L₁.1.2 l ↔ q ∈ L₁.1.2 l) := by
    intro l p q hpq hh
    rcases hj _ _ hpq with h | ⟨hb₁, hb₂⟩
    · rw [show p = q from Prod.ext h hh]
    · obtain ⟨f, d, hd⟩ := hcov p.1
      obtain ⟨g, e, he⟩ := hcov q.1
      have hT := hT3 (φ f) (φ g) l (d, p.2) (e, q.2) (by rw [hχ, hχ, hd, he, hpq]) hh
      constructor
      · intro h1
        have h2 : (d, p.2) ∈ (T₀ (φ f)).1.2 l := hL₁'.mem_of_mem_ends (by rw [hd]; exact h1)
        have := hL₁'.mem_ends_of_mem (f := g) (d := e) (x := q.2) (l := l)
          (by rw [he]; exact hb₂) (hT.1 h2)
        rwa [he] at this
      · intro h1
        have h2 : (e, q.2) ∈ (T₀ (φ g)).1.2 l := hL₁'.mem_of_mem_ends (by rw [he]; exact h1)
        have := hL₁'.mem_ends_of_mem (f := f) (d := d) (x := p.2) (l := l)
          (by rw [hd]; exact hb₁) (hT.2 h2)
        rwa [hd] at this
  exact ⟨L₁, ⟨fun _ => hL₁.trans hB, fun _ => key₂, fun _ _ => key₃⟩, hL₁'⟩

end Single

/-! ### Finiteness -/

/-- **A stated tangle has finitely many lifts.**  If the pieces and the labels are finitely
many, only finitely many families of stated tangles are lifts of a given stated tangle: the
bands of the pieces are determined, and a set of bands carries finitely many states. -/
theorem StatedTangle.finite_setOf_isFaceLift [Finite L] {F : Type*} [Finite F] {X : Set S}
    {X₁ : Set S₁} (j : F → S₁ → S) (T : StatedTangle I X L) :
    {T₁ : F → StatedTangle I X₁ L | StatedTangle.IsFaceLift j T T₁}.Finite := by
  refine (Set.Finite.pi' fun f =>
    StatedTangle.finite_setOf_fst_eq (I := I) (X := X₁) (L := L)
      (Prod.map (j f) id ⁻¹' T.1.1)).subset ?_
  intro T₁ h f
  exact h.1 f

end Skein
