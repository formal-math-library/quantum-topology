/-
Straight fibres in a glued space.
-/
import Canon.Lemmas.NormalSurface.Gluing.EdgeClasses
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation
import Mathlib.Topology.UnitInterval

/-!
# Straight fibres

A family of fibre cells assigns to some closed sets in the tetrahedra the two end points of a
straight segment through each of their points, so that the segments fit together across the
faces.  When no simplex is folded onto itself, the union of the segments in the glued space is a
bundle of intervals: the image of the ends times the unit interval, each interval met twice, from
either end.

## Main definitions and results

* `NormalSurfaces.segPoint`, `NormalSurfaces.SegmentCells`, `NormalSurfaces.FibreFamily`.
* `NormalSurfaces.FibreFamily.flip`: the other end, a fixed-point-free involution of the ends.
* `NormalSurfaces.FibreFamily.fibrePoint_eq_iff`: what is identified.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

/-- The point at the time `s` on the segment from `u` to `v`. -/
def segPoint (u v : stdSimplex ℝ (Fin 4)) (s : unitInterval) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => (1 - (s : ℝ)) * (u : Fin 4 → ℝ) c + (s : ℝ) * (v : Fin 4 → ℝ) c,
    fun c => add_nonneg (mul_nonneg (by linarith [s.2.2]) (u.2.1 c)) (mul_nonneg s.2.1 (v.2.1 c)),
    by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, stdSimplex.sum_eq_one,
      stdSimplex.sum_eq_one]; ring⟩

/-- The coordinates of a point of a segment. -/
@[simp]
theorem segPoint_apply (u v : stdSimplex ℝ (Fin 4)) (s : unitInterval) (c : Fin 4) :
    (segPoint u v s : Fin 4 → ℝ) c =
      (1 - (s : ℝ)) * (u : Fin 4 → ℝ) c + (s : ℝ) * (v : Fin 4 → ℝ) c := rfl

/-- A segment starts at its first end. -/
theorem segPoint_zero (u v : stdSimplex ℝ (Fin 4)) : segPoint u v 0 = u :=
  stdSimplex.ext <| funext fun c => by simp

/-- A segment ends at its second end. -/
theorem segPoint_one (u v : stdSimplex ℝ (Fin 4)) : segPoint u v 1 = v :=
  stdSimplex.ext <| funext fun c => by simp

/-- A segment read backwards. -/
theorem segPoint_symm (u v : stdSimplex ℝ (Fin 4)) (s : unitInterval) :
    segPoint u v (unitInterval.symm s) = segPoint v u s :=
  stdSimplex.ext <| funext fun c => by simp [unitInterval.coe_symm_eq]; ring

/-- Relabelling carries segments to segments. -/
theorem relabelPoint_segPoint (π : Equiv.Perm (Fin 4)) (u v : stdSimplex ℝ (Fin 4))
    (s : unitInterval) :
    relabelPoint π (segPoint u v s) = segPoint (relabelPoint π u) (relabelPoint π v) s :=
  stdSimplex.ext <| funext fun c => by simp

/-- A point of a segment depends continuously on the ends and the parameter. -/
theorem continuous_segPoint :
    Continuous fun p : (stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4)) × unitInterval =>
      segPoint p.1.1 p.1.2 p.2 :=
  (continuous_pi fun c => by
    have h₁ : Continuous fun p : (stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4)) × unitInterval =>
        (p.1.1 : Fin 4 → ℝ) c :=
      (continuous_apply c).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    have h₂ : Continuous fun p : (stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4)) × unitInterval =>
        (p.1.2 : Fin 4 → ℝ) c :=
      (continuous_apply c).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    fun_prop).subtype_mk _

/-- A segment with distinct ends has no double point. -/
theorem segPoint_injective {u v : stdSimplex ℝ (Fin 4)} (h : u ≠ v) :
    Injective (segPoint u v) := by
  intro s s' hs
  obtain ⟨c, hc⟩ := Function.ne_iff.1 fun e => h (Subtype.ext e)
  have := congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) c) hs
  simp only [segPoint_apply] at this
  have h0 : ((v : Fin 4 → ℝ) c - (u : Fin 4 → ℝ) c) * ((s : ℝ) - s') = 0 := by ring_nf; linarith
  exact Subtype.ext (sub_eq_zero.1
    ((mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (Ne.symm hc))))

/-- Gluing across a face is relabelling. -/
theorem glued_iff_relabelPoint {τ : Type} {g : TetrahedralGluing τ}
    {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} :
    g.Glued p q ↔ ∃ a, (p.2 : Fin 4 → ℝ) a = 0 ∧ q.1 = (g.partner (p.1, a)).1 ∧
      q.2 = relabelPoint (g.vertexMap (p.1, a))⁻¹ p.2 := by
  constructor
  · rintro ⟨a, ha, hq, hc⟩
    refine ⟨a, ha, hq.symm, stdSimplex.ext (funext fun c => ?_)⟩
    simpa using hc ((g.vertexMap (p.1, a))⁻¹ c)
  · rintro ⟨a, ha, hq, hc⟩
    exact ⟨a, ha, hq.symm, fun c => by simp [hc]⟩

/-- Without a reversed edge no simplex is folded onto itself. -/
theorem injectiveOnInteriors_of_hasNoReversedEdge {τ : Type} {g : TetrahedralGluing τ}
    (hrev : g.HasNoReversedEdge) : g.InjectiveOnInteriors := by
  refine TetrahedralGluing.eq_of_mk_eq_of_edges fun t x y a b hab hx hy he => ?_
  obtain ⟨i, j, hij, hset⟩ : ∃ i j, i ≠ j ∧ ∀ c, c ≠ i → c ≠ j → c = a ∨ c = b :=
    (by decide : ∀ a b : Fin 4, a ≠ b → ∃ i j, i ≠ j ∧ (i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b) ∧
      ∀ c, c ≠ i → c ≠ j → c = a ∨ c = b) a b hab |>.imp fun i h => h.imp fun j h => ⟨h.1, h.2.2⟩
  have hxe : x ∈ edgeOf i j := fun c hci hcj => (hx c).2 (hset c hci hcj)
  have hye : y ∈ edgeOf i j := fun c hci hcj => (hy c).2 (hset c hci hcj)
  have hpos : ∀ z : stdSimplex ℝ (Fin 4), (∀ c, (z : Fin 4 → ℝ) c = 0 ↔ c = a ∨ c = b) →
      z ∈ edgeOf i j → (z : Fin 4 → ℝ) i ∈ Ioo (0 : ℝ) 1 := by
    intro z hz hze
    have hne : ∀ c, c = i ∨ c = j → (z : Fin 4 → ℝ) c ≠ 0 := by
      intro c hc h0
      have h2 : ∀ a b i j c : Fin 4, a ≠ b → i ≠ j → (∀ d, d ≠ i → d ≠ j → d = a ∨ d = b) →
          (c = i ∨ c = j) → ¬(c = a ∨ c = b) := by decide
      exact h2 a b i j c hab hij hset hc ((hz c).1 h0)
    refine ⟨(z.2.1 i).lt_of_ne (hne i (.inl rfl)).symm, ?_⟩
    have := coord_right_of_mem_edgeOf hij hze
    rcases eq_or_lt_of_le (stdSimplex.le_one z i) with h | h
    · exact absurd (by rw [this, h, sub_self]) (hne j (.inr rfl))
    · exact h
  have hadr : g.pointAddresses ⟨t, x⟩ = g.pointAddresses ⟨t, y⟩ := congrArg g.edgeAddresses he
  let o : OrientedEdge τ := ⟨(t, i, j), hij⟩
  have hmem : (g.edgeClass o, (⟨_, hpos x hx hxe⟩ : Ioo (0 : ℝ) 1)) ∈ g.pointAddresses ⟨t, x⟩ :=
    ⟨o, rfl, rfl, hxe, rfl⟩
  rw [hadr] at hmem
  obtain ⟨⟨⟨t', i', j'⟩, hij'⟩, hcl, rfl, hye', hyi⟩ := hmem
  have hends : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
    have hne : ∀ c, c = i ∨ c = j → c = i' ∨ c = j' := fun c hc => by
      by_contra hn
      push Not at hn
      have h2 : ∀ a b i j c : Fin 4, a ≠ b → i ≠ j → (∀ d, d ≠ i → d ≠ j → d = a ∨ d = b) →
          (c = i ∨ c = j) → ¬(c = a ∨ c = b) := by decide
      exact h2 a b i j c hab hij hset hc ((hy c).1 (hye' c hn.1 hn.2))
    exact (by decide : ∀ i j i' j' : Fin 4, i ≠ j → (∀ c, c = i ∨ c = j → c = i' ∨ c = j') →
      (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) i j i' j' hij hne
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [eq_edgePoint_of_mem hij hxe, eq_edgePoint_of_mem hij hye]
    congr 1
    exact hyi.symm
  · exact absurd (congrArg Subtype.val hcl) (hrev t' _ _ hij.symm).symm.symm

/-- Closed cells in the tetrahedra `τ` with a straight segment through each of their points, the
segments of two cells of one tetrahedron agreeing where they meet. -/
structure SegmentCells (τ ι : Type) where
  /-- The tetrahedron of a cell. -/
  tet : ι → τ
  /-- The cell. -/
  carrier : ι → Set (stdSimplex ℝ (Fin 4))
  /-- The end from which the segment through a point starts. -/
  bottom : ι → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)
  /-- The other end. -/
  top : ι → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)
  isClosed_carrier : ∀ i, IsClosed (carrier i)
  continuousOn_bottom : ∀ i, ContinuousOn (bottom i) (carrier i)
  continuousOn_top : ∀ i, ContinuousOn (top i) (carrier i)
  ne : ∀ i, ∀ y ∈ carrier i, bottom i y ≠ top i y
  mem_segment : ∀ i, ∀ y ∈ carrier i, ∃ s, y = segPoint (bottom i y) (top i y) s
  segPoint_mem : ∀ i, ∀ y ∈ carrier i, ∀ s, segPoint (bottom i y) (top i y) s ∈ carrier i
  bottom_segPoint : ∀ i, ∀ y ∈ carrier i, ∀ s,
    bottom i (segPoint (bottom i y) (top i y) s) = bottom i y
  top_segPoint : ∀ i, ∀ y ∈ carrier i, ∀ s, top i (segPoint (bottom i y) (top i y) s) = top i y
  support : ∀ i, ∀ y ∈ carrier i, ∀ s c,
    (segPoint (bottom i y) (top i y) s : Fin 4 → ℝ) c = 0 ↔ (y : Fin 4 → ℝ) c = 0
  same : ∀ i j, tet i = tet j → ∀ y ∈ carrier i, y ∈ carrier j →
    (bottom j y = bottom i y ∧ top j y = top i y) ∨ (bottom j y = top i y ∧ top j y = bottom i y)

variable {τ : Type} (g : TetrahedralGluing τ) (ι : Type)

/-- Segment cells that fit together across the faces. -/
structure FibreFamily extends SegmentCells τ ι where
  glued : ∀ i, ∀ y ∈ carrier i, ∀ a, (y : Fin 4 → ℝ) a = 0 →
    ∃ j, tet j = (g.partner (tet i, a)).1 ∧
      relabelPoint (g.vertexMap (tet i, a))⁻¹ y ∈ carrier j ∧
        ((bottom j (relabelPoint (g.vertexMap (tet i, a))⁻¹ y) =
            relabelPoint (g.vertexMap (tet i, a))⁻¹ (bottom i y) ∧
          top j (relabelPoint (g.vertexMap (tet i, a))⁻¹ y) =
            relabelPoint (g.vertexMap (tet i, a))⁻¹ (top i y)) ∨
        (bottom j (relabelPoint (g.vertexMap (tet i, a))⁻¹ y) =
            relabelPoint (g.vertexMap (tet i, a))⁻¹ (top i y) ∧
          top j (relabelPoint (g.vertexMap (tet i, a))⁻¹ y) =
            relabelPoint (g.vertexMap (tet i, a))⁻¹ (bottom i y)))

namespace FibreFamily

variable {g ι} (F : FibreFamily g ι)

/-- The point at the time `s` on the fibre through a point of a cell. -/
def fibre (i : ι) (y : stdSimplex ℝ (Fin 4)) (s : unitInterval) : g.space :=
  Quot.mk g.Glued ⟨F.tet i, segPoint (F.bottom i y) (F.top i y) s⟩

/-- All points of one segment have the same fibre. -/
theorem fibre_segPoint {i : ι} {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ F.carrier i)
    (s : unitInterval) :
    F.fibre i (segPoint (F.bottom i y) (F.top i y) s) = F.fibre i y := by
  funext r
  rw [fibre, fibre, F.bottom_segPoint i y hy, F.top_segPoint i y hy]

/-- Two readings of one fibre agree, perhaps after turning it round. -/
def SameFibre (f f' : unitInterval → g.space) : Prop :=
  f' = f ∨ f' = f ∘ unitInterval.symm

/-- Having the same fibre is transitive. -/
theorem SameFibre.trans {f f' f'' : unitInterval → g.space} (h : SameFibre f f')
    (h' : SameFibre f' f'') : SameFibre f f'' := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  exacts [.inl rfl, .inr rfl, .inr rfl, .inl (funext fun s => by simp)]

/-- Pieces of one tetrahedron give a common point the same fibre. -/
theorem sameFibre_of_same {i j : ι} (ht : F.tet i = F.tet j) {y : stdSimplex ℝ (Fin 4)}
    (hi : y ∈ F.carrier i) (hj : y ∈ F.carrier j) : SameFibre (F.fibre i y) (F.fibre j y) := by
  rcases F.same i j ht y hi hj with ⟨hb, he⟩ | ⟨hb, he⟩
  · exact .inl (funext fun s => by rw [fibre, fibre, hb, he, ht])
  · exact .inr (funext fun s => by rw [comp_apply, fibre, fibre, hb, he, segPoint_symm, ht])

/-- A glued point has the same fibre in a piece of the other tetrahedron. -/
theorem exists_sameFibre_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) {i : ι}
    (hi : F.tet i = p.1) (hp : p.2 ∈ F.carrier i) :
    ∃ j, F.tet j = q.1 ∧ q.2 ∈ F.carrier j ∧ SameFibre (F.fibre i p.2) (F.fibre j q.2) := by
  obtain ⟨a, ha, hq, hq'⟩ := glued_iff_relabelPoint.1 h
  rw [← hi] at hq hq'
  obtain ⟨j, hj, hm, hends⟩ := F.glued i p.2 hp a ha
  have hglue : ∀ z : stdSimplex ℝ (Fin 4), (z : Fin 4 → ℝ) a = 0 →
      (Quot.mk g.Glued ⟨F.tet j, relabelPoint (g.vertexMap (F.tet i, a))⁻¹ z⟩ : g.space) =
        Quot.mk g.Glued ⟨F.tet i, z⟩ :=
    fun z hz => (Quot.sound (glued_iff_relabelPoint.2 ⟨a, hz, hj, rfl⟩)).symm
  refine ⟨j, hj.trans hq.symm, hq' ▸ hm, ?_⟩
  rw [hq']
  rcases hends with ⟨hb, he⟩ | ⟨hb, he⟩
  · refine .inl (funext fun s => ?_)
    rw [fibre, fibre, hb, he, ← relabelPoint_segPoint,
      hglue _ ((F.support i p.2 hp s a).2 ha)]
  · refine .inr (funext fun s => ?_)
    rw [comp_apply, fibre, fibre, hb, he, segPoint_symm, ← relabelPoint_segPoint,
      hglue _ (by simpa [segPoint_symm] using (F.support i p.2 hp (unitInterval.symm s) a).2 ha)]

/-- Two readings of one point of the space have the same fibres. -/
theorem exists_sameFibre_of_mk_eq {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued p = Quot.mk g.Glued q) :
    (∀ i, F.tet i = p.1 → p.2 ∈ F.carrier i →
      ∃ j, F.tet j = q.1 ∧ q.2 ∈ F.carrier j ∧ SameFibre (F.fibre i p.2) (F.fibre j q.2)) ∧
    (∀ i, F.tet i = q.1 → q.2 ∈ F.carrier i →
      ∃ j, F.tet j = p.1 ∧ p.2 ∈ F.carrier j ∧ SameFibre (F.fibre i q.2) (F.fibre j p.2)) := by
  induction Quot.eqvGen_exact h with
  | rel p q hpq =>
    exact ⟨fun i => F.exists_sameFibre_of_glued hpq,
      fun i => F.exists_sameFibre_of_glued (g.glued_symm hpq)⟩
  | refl p => exact ⟨fun i hi hp => ⟨i, hi, hp, .inl rfl⟩, fun i hi hp => ⟨i, hi, hp, .inl rfl⟩⟩
  | symm p q h' ih => exact (ih (Quot.eqvGen_sound h')).symm
  | trans p q r h' h'' ih ih' =>
    obtain ⟨f₁, b₁⟩ := ih (Quot.eqvGen_sound h')
    obtain ⟨f₂, b₂⟩ := ih' (Quot.eqvGen_sound h'')
    constructor
    · intro i hi hp
      obtain ⟨j, hj, hq, hs⟩ := f₁ i hi hp
      obtain ⟨k, hk, hr, hs'⟩ := f₂ j hj hq
      exact ⟨k, hk, hr, hs.trans hs'⟩
    · intro i hi hp
      obtain ⟨j, hj, hq, hs⟩ := b₂ i hi hp
      obtain ⟨k, hk, hr, hs'⟩ := b₁ j hj hq
      exact ⟨k, hk, hr, hs.trans hs'⟩

/-- Cell points with one image have the same fibre. -/
theorem sameFibre_of_mk_eq {i j : ι} {y z : stdSimplex ℝ (Fin 4)} (hy : y ∈ F.carrier i)
    (hz : z ∈ F.carrier j)
    (h : (Quot.mk g.Glued ⟨F.tet i, y⟩ : g.space) = Quot.mk g.Glued ⟨F.tet j, z⟩) :
    SameFibre (F.fibre i y) (F.fibre j z) := by
  obtain ⟨k, hk, hzk, hs⟩ := (F.exists_sameFibre_of_mk_eq h).1 i rfl hy
  exact hs.trans (F.sameFibre_of_same hk hzk hz)

/-- A fibre is an embedded interval. -/
theorem fibre_injective (hinj : g.InjectiveOnInteriors) {i : ι} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ F.carrier i) : Injective (F.fibre i y) := fun s s' h =>
  segPoint_injective (F.ne i y hy) <| hinj _ _ _
    (fun c => (F.support i y hy s c).trans (F.support i y hy s' c).symm) h

/-- The union of the fibres. -/
def bundle : Set g.space :=
  {p | ∃ i, ∃ y ∈ F.carrier i, Quot.mk g.Glued ⟨F.tet i, y⟩ = p}

/-- The ends of the fibres. -/
def endSet : Set g.space :=
  {p | ∃ i, ∃ y ∈ F.carrier i, F.fibre i y 0 = p ∨ F.fibre i y 1 = p}

/-- Every end of a fibre starts a fibre. -/
theorem exists_fibre_zero_eq (r : F.endSet) :
    ∃ f : unitInterval → g.space, (∃ i, ∃ y ∈ F.carrier i,
      f = F.fibre i y ∨ f = F.fibre i y ∘ unitInterval.symm) ∧ f 0 = r.1 := by
  obtain ⟨i, y, hy, h | h⟩ := r.2
  · exact ⟨_, ⟨i, y, hy, .inl rfl⟩, h⟩
  · exact ⟨_, ⟨i, y, hy, .inr rfl⟩, by simp [h]⟩

/-- The point at the time `s` on the fibre that starts at the end `r`. -/
def fibrePoint (q : F.endSet × unitInterval) : g.space :=
  (F.exists_fibre_zero_eq q.1).choose q.2

/-- The reading of a fibre from an end of its own is the chosen one. -/
theorem fibrePoint_eq (hinj : g.InjectiveOnInteriors) {i : ι} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ F.carrier i) {f : unitInterval → g.space}
    (hf : f = F.fibre i y ∨ f = F.fibre i y ∘ unitInterval.symm) {r : F.endSet}
    (hr : f 0 = r.1) (s : unitInterval) : F.fibrePoint (r, s) = f s := by
  obtain ⟨⟨j, z, hz, hc⟩, hc0⟩ := (F.exists_fibre_zero_eq r).choose_spec
  show (F.exists_fibre_zero_eq r).choose s = f s
  generalize (F.exists_fibre_zero_eq r).choose = c at hc hc0
  have key : ∀ k : ι, ∀ w : stdSimplex ℝ (Fin 4), ∀ d : unitInterval → g.space,
      (d = F.fibre k w ∨ d = F.fibre k w ∘ unitInterval.symm) →
        ∃ u, d 0 = Quot.mk g.Glued ⟨F.tet k, segPoint (F.bottom k w) (F.top k w) u⟩ := by
    rintro k w d (rfl | rfl) <;> exact ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := key i y f hf
  obtain ⟨u', hu'⟩ := key j z c hc
  have hs := F.sameFibre_of_mk_eq (F.segPoint_mem i y hy u) (F.segPoint_mem j z hz u')
    (hu.symm.trans (hr.trans (hc0.symm.trans hu')))
  rw [F.fibre_segPoint hy, F.fibre_segPoint hz] at hs
  have hcf : SameFibre f c := by
    have hf' : SameFibre f (F.fibre i y) := by
      rcases hf with rfl | rfl
      exacts [.inl rfl, .inr (funext fun s => by simp)]
    exact (hf'.trans hs).trans hc
  rcases hcf with rfl | rfl
  · rfl
  · have h01 : (Quot.mk g.Glued ⟨F.tet i, segPoint (F.bottom i y) (F.top i y) 0⟩ : g.space) =
        Quot.mk g.Glued ⟨F.tet i, segPoint (F.bottom i y) (F.top i y) 1⟩ := by
      rcases hf with rfl | rfl
      · simpa [fibre] using hr.trans hc0.symm
      · simpa [fibre] using (hr.trans hc0.symm).symm
    exact absurd (F.fibre_injective hinj hy h01) zero_ne_one

/-- The ends of the fibres form a closed set. -/
theorem isClosed_endSet [Finite τ] [Finite ι] : IsClosed F.endSet := by
  have := g.t2Space_space
  have h : F.endSet = ⋃ i, ((fun y => F.fibre i y 0) '' F.carrier i ∪
      (fun y => F.fibre i y 1) '' F.carrier i) := by
    ext p
    simp only [endSet, mem_ofPred_eq, mem_iUnion, mem_union, mem_image]
    exact ⟨fun ⟨i, y, hy, h⟩ => ⟨i, h.imp (fun h => ⟨y, hy, h⟩) fun h => ⟨y, hy, h⟩⟩,
      fun ⟨i, h⟩ => h.elim (fun ⟨y, hy, h⟩ => ⟨i, y, hy, .inl h⟩)
        fun ⟨y, hy, h⟩ => ⟨i, y, hy, .inr h⟩⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hc : ∀ s, ContinuousOn (fun y => F.fibre i y s) (F.carrier i) := fun s =>
    (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))
      ).comp_continuousOn <| continuous_segPoint.comp_continuousOn
        ((((F.continuousOn_bottom i).prodMk (F.continuousOn_top i))).prodMk continuousOn_const)
  exact ((((F.isClosed_carrier i).isCompact).image_of_continuousOn (hc 0)).isClosed.union
    (((F.isClosed_carrier i).isCompact).image_of_continuousOn (hc 1)).isClosed)

/-- Moving along the fibres from their ends is continuous. -/
theorem continuous_fibrePoint [Finite τ] [Finite ι] (hinj : g.InjectiveOnInteriors) :
    Continuous F.fibrePoint := by
  have := g.t2Space_space
  have := g.compactSpace_space
  have : CompactSpace F.endSet := isCompact_iff_compactSpace.1 F.isClosed_endSet.isCompact
  have hC : ∀ i, CompactSpace (F.carrier i) := fun i =>
    isCompact_iff_compactSpace.1 (F.isClosed_carrier i).isCompact
  let e : Bool → unitInterval → unitInterval := fun b s => cond b (unitInterval.symm s) s
  let top : (Σ _ : Bool, Σ i, F.carrier i) → F.endSet := fun p =>
    ⟨F.fibre p.2.1 p.2.2.1 (e p.1 0), p.2.1, p.2.2.1, p.2.2.2, by
      cases p.1 <;> simp [e]⟩
  have hfib : Continuous fun q : (Σ _ : Bool, Σ i, F.carrier i) × unitInterval =>
      F.fibre q.1.2.1 q.1.2.2.1 (e q.1.1 q.2) := by
    rw [← (Homeomorph.sigmaProdDistrib).symm.comp_continuous_iff']
    refine continuous_sigma fun b => ?_
    rw [← (Homeomorph.sigmaProdDistrib).symm.comp_continuous_iff']
    refine continuous_sigma fun i => ?_
    show Continuous fun a : F.carrier i × unitInterval =>
      (Quot.mk g.Glued ⟨F.tet i, segPoint (F.bottom i a.1) (F.top i a.1) (e b a.2)⟩ : g.space)
    exact (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))
      ).comp <| continuous_segPoint.comp
        ((((F.continuousOn_bottom i).domRestrict.comp continuous_fst).prodMk
          ((F.continuousOn_top i).domRestrict.comp continuous_fst)).prodMk
            (show Continuous fun q : F.carrier i × unitInterval => e b q.2 by
            cases b <;> simp only [e, cond_true, cond_false] <;> fun_prop))
  have hπ : Topology.IsQuotientMap (fun q : (Σ _ : Bool, Σ i, F.carrier i) × unitInterval =>
      (top q.1, q.2)) := by
    refine IsClosedMap.isQuotientMap (Continuous.isClosedMap ?_) ?_ ?_ <;> first
      | exact ((hfib.comp (continuous_id.prodMk continuous_const)).comp continuous_fst).subtype_mk
          _ |>.prodMk continuous_snd
      | rintro ⟨⟨p, i, y, hy, h | h⟩, s⟩
        · exact ⟨(⟨false, i, y, hy⟩, s), Prod.ext (Subtype.ext h) rfl⟩
        · exact ⟨(⟨true, i, y, hy⟩, s), Prod.ext (Subtype.ext (by simpa [top, e] using h)) rfl⟩
  rw [hπ.continuous_iff]
  convert hfib using 1
  funext q
  refine F.fibrePoint_eq hinj q.1.2.2.2 (f := fun s => F.fibre q.1.2.1 q.1.2.2.1 (e q.1.1 s))
    ?_ rfl q.2
  cases q.1.1
  · exact .inl rfl
  · exact .inr rfl

/-- The other end of the fibre. -/
def flip (r : F.endSet) : g.space := F.fibrePoint (r, 1)

/-- The fibre from an end starts there. -/
theorem fibrePoint_zero (r : F.endSet) : F.fibrePoint (r, 0) = r.1 :=
  (F.exists_fibre_zero_eq r).choose_spec.2

/-- The fibre from an end runs along the fibre of a piece. -/
theorem exists_fibrePoint_eq (hinj : g.InjectiveOnInteriors) (r : F.endSet) :
    ∃ f : unitInterval → g.space, (∃ i, ∃ y ∈ F.carrier i,
      f = F.fibre i y ∨ f = F.fibre i y ∘ unitInterval.symm) ∧ ∀ s, F.fibrePoint (r, s) = f s := by
  obtain ⟨f, ⟨i, y, hy, hf⟩, h0⟩ := F.exists_fibre_zero_eq r
  exact ⟨f, ⟨i, y, hy, hf⟩, F.fibrePoint_eq hinj hy hf h0⟩

/-- The far end of a fibre is an end. -/
theorem flip_mem (hinj : g.InjectiveOnInteriors) (r : F.endSet) : F.flip r ∈ F.endSet := by
  obtain ⟨f, ⟨i, y, hy, hf⟩, h⟩ := F.exists_fibrePoint_eq hinj r
  rw [flip, h]
  rcases hf with rfl | rfl
  exacts [⟨i, y, hy, .inr rfl⟩, ⟨i, y, hy, .inl (by simp)⟩]

/-- The other end, read from there, is the fibre turned round. -/
theorem fibrePoint_flip (hinj : g.InjectiveOnInteriors) (r : F.endSet) (s : unitInterval) :
    F.fibrePoint (⟨F.flip r, F.flip_mem hinj r⟩, s) = F.fibrePoint (r, unitInterval.symm s) := by
  obtain ⟨f, ⟨i, y, hy, hf⟩, h⟩ := F.exists_fibrePoint_eq hinj r
  rw [h]
  refine F.fibrePoint_eq hinj hy (f := f ∘ unitInterval.symm) ?_ (by simp [flip, h]) s
  rcases hf with rfl | rfl
  exacts [.inr rfl, .inl (funext fun s => by simp)]

/-- No fibre returns to the end where it starts. -/
theorem flip_ne (hinj : g.InjectiveOnInteriors) (r : F.endSet) : F.flip r ≠ r.1 := by
  obtain ⟨f, ⟨i, y, hy, hf⟩, h⟩ := F.exists_fibrePoint_eq hinj r
  rw [flip, ← F.fibrePoint_zero r, h, h]
  have := F.fibre_injective hinj hy
  rcases hf with rfl | rfl <;> intro e <;> simpa using this e

/-- The bundle is the union of the fibres. -/
theorem range_fibrePoint (hinj : g.InjectiveOnInteriors) : range F.fibrePoint = F.bundle := by
  ext p
  constructor
  · rintro ⟨⟨r, s⟩, rfl⟩
    obtain ⟨f, ⟨i, y, hy, hf⟩, h⟩ := F.exists_fibrePoint_eq hinj r
    rw [h]
    rcases hf with rfl | rfl
    exacts [⟨i, _, F.segPoint_mem i y hy s, rfl⟩, ⟨i, _, F.segPoint_mem i y hy _, rfl⟩]
  · rintro ⟨i, y, hy, rfl⟩
    obtain ⟨s, hs⟩ := F.mem_segment i y hy
    refine ⟨(⟨F.fibre i y 0, i, y, hy, .inl rfl⟩, s), ?_⟩
    rw [F.fibrePoint_eq hinj hy (.inl rfl) (r := ⟨_, i, y, hy, .inl rfl⟩) rfl, fibre, ← hs]

/-- The only identification is that of a fibre read from its two ends. -/
theorem fibrePoint_eq_iff (hinj : g.InjectiveOnInteriors) {r r' : F.endSet}
    {s s' : unitInterval} :
    F.fibrePoint (r, s) = F.fibrePoint (r', s') ↔
      (r = r' ∧ s = s') ∨ (r'.1 = F.flip r ∧ s' = unitInterval.symm s) := by
  constructor
  · intro h
    obtain ⟨f, ⟨i, y, hy, hf⟩, hr⟩ := F.exists_fibrePoint_eq hinj r
    obtain ⟨f', ⟨j, z, hz, hf'⟩, hr'⟩ := F.exists_fibrePoint_eq hinj r'
    have hfi : Injective f := by
      rcases hf with rfl | rfl
      exacts [F.fibre_injective hinj hy,
        (F.fibre_injective hinj hy).comp unitInterval.symm_bijective.injective]
    rw [hr, hr'] at h
    have key : ∀ k : ι, ∀ w : stdSimplex ℝ (Fin 4), ∀ d : unitInterval → g.space, ∀ u,
        (d = F.fibre k w ∨ d = F.fibre k w ∘ unitInterval.symm) →
          ∃ v, d u = Quot.mk g.Glued ⟨F.tet k, segPoint (F.bottom k w) (F.top k w) v⟩ := by
      rintro k w d u (rfl | rfl) <;> exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := key i y f s hf
    obtain ⟨u', hu'⟩ := key j z f' s' hf'
    have hs := F.sameFibre_of_mk_eq (F.segPoint_mem i y hy u) (F.segPoint_mem j z hz u')
      (hu.symm.trans (h.trans hu'))
    rw [F.fibre_segPoint hy, F.fibre_segPoint hz] at hs
    have hff : SameFibre f f' := by
      have hf1 : SameFibre f (F.fibre i y) := by
        rcases hf with rfl | rfl
        exacts [.inl rfl, .inr (funext fun s => by simp)]
      exact (hf1.trans hs).trans hf'
    rcases hff with rfl | rfl
    · refine .inl ⟨Subtype.ext ?_, hfi h⟩
      rw [← F.fibrePoint_zero r, ← F.fibrePoint_zero r', hr, hr']
    · refine .inr ⟨?_, ?_⟩
      · rw [flip, hr, ← F.fibrePoint_zero r', hr']
        simp
      · have h' := congrArg unitInterval.symm (hfi h)
        simpa using h'.symm
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
    · rfl
    · rw [show r' = ⟨F.flip r, F.flip_mem hinj r⟩ from Subtype.ext h, F.fibrePoint_flip hinj]
      simp

end FibreFamily

end NormalSurfaces
