/-
Sliding along the ends of disjoint strips.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.BandMoves
import Canon.Lemmas.Manifold.HalfLine

/-!
# Sliding along the ends of strips

A change of the parameter of the end `{0} × [0, 1]` of a strip `[0, ∞) × [0, 1]` in a compact space
extends to a homeomorphism of the space which fixes the sides of the strip and the points outside.

## Main definitions and results

* `Manifold.stripSlide`: the map of the strip.
* `Manifold.exists_stripSlide`: the homeomorphism of the space, for finitely many disjoint strips.
-/

open Set Filter Function Topology

noncomputable section

namespace Manifold

/-- The strip `[0, ∞) × [0, 1]`. -/
abbrev HalfStrip : Type := EuclideanHalfSpace 1 × Icc (0 : ℝ) 1

/-- The change `g` of the parameter of the end of the strip, undone up to height `1`. -/
def stripSlide (g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (p : HalfStrip) : HalfStrip :=
  (p.1, ⟨(1 - min (halfLineCoord p.1) 1) * g p.2 + min (halfLineCoord p.1) 1 * p.2,
    (convex_Icc (0 : ℝ) 1) (g p.2).2 p.2.2 (sub_nonneg.2 (min_le_right _ _))
      (le_min (halfLineCoord_nonneg _) zero_le_one) (sub_add_cancel _ _)⟩)

variable {g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

theorem continuous_stripSlide (hg : Continuous g) : Continuous (stripSlide g) := by
  have h : Continuous fun p : HalfStrip => min (halfLineCoord p.1) 1 :=
    (continuous_halfLineCoord.comp continuous_fst).min continuous_const
  refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
  fun_prop

theorem stripSlide_of_one_le {p : HalfStrip} (hp : 1 ≤ halfLineCoord p.1) : stripSlide g p = p :=
  Prod.ext rfl (Subtype.ext (by simp [stripSlide, hp]))

theorem stripSlide_zero (s : Icc (0 : ℝ) 1) :
    stripSlide g (halfLineMk 0, s) = (halfLineMk 0, g s) :=
  Prod.ext rfl (Subtype.ext (by simp [stripSlide]))

theorem stripSlide_of_eq {s : Icc (0 : ℝ) 1} (h : g s = s) (t : EuclideanHalfSpace 1) :
    stripSlide g (t, s) = (t, s) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [stripSlide, h]
  ring

theorem bijective_stripSlide (hg : Continuous g) (hm : StrictMono g) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    Bijective (stripSlide g) := by
  have hmono : ∀ t, StrictMono fun s => (stripSlide g (t, s)).2 := fun t s s' hs => by
    have h2 : (g s : ℝ) < g s' := hm hs
    have h3 : (s : ℝ) < s' := hs
    have h4 : 0 ≤ min (halfLineCoord t) 1 := le_min (halfLineCoord_nonneg _) zero_le_one
    have h5 : min (halfLineCoord t) 1 ≤ 1 := min_le_right _ _
    show (1 - min (halfLineCoord t) 1) * g s + min (halfLineCoord t) 1 * s <
      (1 - min (halfLineCoord t) 1) * g s' + min (halfLineCoord t) 1 * s'
    rcases h4.eq_or_lt with h | h
    · rw [← h]
      linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 h5))
        (mul_lt_mul_of_pos_left h3 h)
  refine ⟨fun ⟨t, s⟩ ⟨t', s'⟩ h => ?_, fun ⟨t, s⟩ => ?_⟩
  · obtain rfl : t = t' := congrArg Prod.fst h
    exact Prod.ext rfl ((hmono t).injective (congrArg Prod.snd h))
  · have hc : Continuous fun s => (stripSlide g (t, s)).2 :=
      continuous_snd.comp ((continuous_stripSlide hg).comp (Continuous.prodMk_right t))
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hc
      ⟨0, (congrArg Prod.snd (stripSlide_of_eq h0 t)).trans_le s.2.1⟩
      ⟨1, le_of_le_of_eq s.2.2 (congrArg Prod.snd (stripSlide_of_eq h1 t)).symm⟩
    exact ⟨(t, u), Prod.ext rfl hu⟩

/-- The strip is compact up to height `1`. -/
theorem isCompact_strip : IsCompact {p : HalfStrip | halfLineCoord p.1 ≤ 1} := by
  have h : IsCompact ((halfLineMk '' Icc 0 1) ×ˢ univ : Set HalfStrip) :=
    (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
  exact h.of_isClosed_subset
    (isClosed_le (continuous_halfLineCoord.comp continuous_fst) continuous_const) fun p hp =>
      ⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩, trivial⟩

variable {ι X : Type*} [Finite ι] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- **Sliding along the ends of strips.** -/
theorem exists_stripSlide {c : ι → HalfStrip → X} (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {g : ι → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hg : ∀ i, Continuous (g i))
    (hm : ∀ i, StrictMono (g i)) (h0 : ∀ i, g i 0 = 0) (h1 : ∀ i, g i 1 = 1) :
    ∃ θ : X ≃ₜ X, (∀ i p, θ (c i p) = c i (stripSlide (g i) p)) ∧
      ∀ x, (∀ i, x ∉ range (c i)) → θ x = x := by
  let j : (Σ _ : ι, HalfStrip) → X := fun q => c q.1 q.2
  have hji : Injective j := by
    rintro ⟨i, p⟩ ⟨i', p'⟩ h
    obtain rfl : i = i' := by
      by_contra hi
      exact disjoint_left.1 (hd hi) ⟨p, rfl⟩ ⟨p', h.symm⟩
    exact congrArg (Sigma.mk i) ((hc i).injective h)
  have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap
    (continuous_sigma fun i => (hc i).continuous) hji (isOpenMap_sigma.2 fun i => (hc i).isOpenMap)
  let k : (Σ _ : ι, HalfStrip) → Σ _ : ι, HalfStrip := fun q => ⟨q.1, stripSlide (g q.1) q.2⟩
  have hk : Continuous k := continuous_sigma fun i =>
    continuous_sigmaMk.comp (continuous_stripSlide (hg i))
  have hkb : Bijective k := by
    refine ⟨?_, fun ⟨i, p⟩ => ?_⟩
    · rintro ⟨i, p⟩ ⟨i', p'⟩ h
      obtain rfl : i = i' := congrArg Sigma.fst h
      exact congrArg (Sigma.mk i) ((bijective_stripSlide (hg i) (hm i) (h0 i) (h1 i)).1
        (eq_of_heq (Sigma.mk.inj h).2))
    · obtain ⟨q, hq⟩ := (bijective_stripSlide (hg i) (hm i) (h0 i) (h1 i)).2 p
      exact ⟨⟨i, q⟩, congrArg (Sigma.mk i) hq⟩
  have hK : IsCompact (⋃ i, Sigma.mk i '' {p : HalfStrip | halfLineCoord p.1 ≤ 1} :
      Set (Σ _ : ι, HalfStrip)) :=
    isCompact_iUnion fun i => isCompact_strip.image continuous_sigmaMk
  have hcont : Continuous (extend j (j ∘ k) id) :=
    (AdditionalLemmas.Lego.continuous_extend hj hK (T := Unit) (k := fun _ => k)
      (hk.comp continuous_snd) fun _ ⟨i, p⟩ hp => congrArg (Sigma.mk i) (stripSlide_of_one_le
        (le_of_not_ge fun h => hp (mem_iUnion.2 ⟨i, p, h, rfl⟩)))).comp (Continuous.prodMk_right ())
  have hout : ∀ x, x ∉ range j → extend j (j ∘ k) id x = x := fun x hx => extend_apply' _ _ _ hx
  have hin : ∀ q, extend j (j ∘ k) id (j q) = j (k q) := fun q => hji.extend_apply _ _ _
  have hbij : Bijective (extend j (j ∘ k) id) := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ range j <;> by_cases hy : y ∈ range j
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨r, rfl⟩ := hy
        rw [hin, hin] at h
        rw [hkb.1 (hji h)]
      · obtain ⟨q, rfl⟩ := hx
        rw [hin, hout y hy] at h
        exact (hy ⟨_, h⟩).elim
      · obtain ⟨r, rfl⟩ := hy
        rw [hin, hout x hx] at h
        exact (hx ⟨_, h.symm⟩).elim
      · rwa [hout x hx, hout y hy] at h
    · by_cases hx : x ∈ range j
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨r, rfl⟩ := hkb.2 q
        exact ⟨j r, hin r⟩
      · exact ⟨x, hout x hx⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), fun i p => hin ⟨i, p⟩,
    fun x hx => hout x fun ⟨q, hq⟩ => hx q.1 ⟨q.2, hq⟩⟩

end Manifold
