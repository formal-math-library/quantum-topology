/-
Near configurations that are no triple points only trivial weights appear.
-/
import Canon.Lemmas.SurfaceKnot.Fibres
import Canon.Lemmas.SurfaceKnot.Isolated
import Canon.Lemmas.SurfaceKnot.BranchPair
import Canon.Lemmas.SurfaceKnot.ColourNear

/-!
# Configurations without weight

In general position, near three points that are no triple point the triple points of nearby
regular times have trivial weight: there are none, or two of their points are neighbours near a
branch point and have one colour.

## Main results

* `SurfaceKnot.Family.IsGenericAt.eventually_tripleWeight_eq_one`: the weight is trivial.
-/

noncomputable section

open Set Filter Topology

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}

/-- At a regular time a point over or under another one is immersed. -/
theorem IsRegularAt.isImmersedAt (h : e.IsRegularAt t) {n : ℕ} {p : Fin n → M}
    (hp : e.IsMultiple t p) {i j : Fin n} (hij : i ≠ j) : e.IsImmersedAt t (p i) := by
  by_contra hi
  exact hp.1.ne hij.symm (h.branch_alone _ _ hi (hp.2 j i))

/-- Over a triple point of a regular time lie only its three points. -/
theorem IsRegularAt.eq_of_shadow_eq_triple (h : e.IsRegularAt t) {p : Fin 3 → M}
    (hp : e.IsMultiple t p) {d : M} (hd : e.shadow t d = e.shadow t (p 0)) : ∃ i, p i = d := by
  by_contra! hne
  refine h.no_quadruple (Fin.snoc p d) ⟨Fin.snoc_injective_iff.2 ⟨hp.1, fun ⟨i, hi⟩ => hne i hi⟩,
    fun i j => ?_⟩
  have hall : ∀ i, e.shadow t ((Fin.snoc p d : Fin 4 → M) i) = e.shadow t (p 0) := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact hd
    · rw [Fin.snoc_castSucc]; exact hp.2 i 0
  rw [hall, hall]

variable [CompactSpace M] [T2Space M] {X : Type*} [Quandle X] [Nonempty X] {G : Type*}
  [CommGroup G]

/-- **Near no triple point the weights are trivial.** -/
theorem IsGenericAt.eventually_tripleWeight_eq_one (hgen : e.IsGenericAt t)
    {θ : X → X → X → G} (hθ : ∀ a b, θ a a b = 1 ∧ θ a b b = 1) {s : Fin 3 → M}
    (hs : s ∉ e.triples t) :
    ∀ᶠ z in 𝓝 (t, s), e.IsRegularAt z.1 → z.2 ∈ e.triples z.1 →
      ∀ {R : ℝ} (K : e.Colouring z.1 R X), (∀ d, e.level z.1 d ≤ R) →
        e.tripleWeight θ K z.2 = 1 := by
  have hsh : ∀ i, Continuous fun z : ℝ × (Fin 3 → M) => e.shadow z.1 (z.2 i) := fun i =>
    e.continuous_shadow.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hlev : ∀ i, Continuous fun z : ℝ × (Fin 3 → M) => e.level z.1 (z.2 i) := fun i =>
    e.continuous_level.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  by_cases hshadow : ∀ i j, e.shadow t (s i) = e.shadow t (s j)
  swap
  · push Not at hshadow
    obtain ⟨i, j, hij⟩ := hshadow
    exact (((hsh i).sub (hsh j)).continuousAt.eventually_ne (sub_ne_zero.2 hij)).mono
      fun z hz _ hm => absurd (hm.1.2 i j) (sub_ne_zero.1 hz)
  by_cases hord : e.level t (s 0) ≤ e.level t (s 1) ∧ e.level t (s 1) ≤ e.level t (s 2)
  swap
  · rw [not_and_or, not_le, not_le] at hord
    rcases hord with h | h
    · exact ((hlev 1).continuousAt.eventually_lt (hlev 0).continuousAt h).mono
        fun z hz _ hm => absurd hm.2.1 hz.not_gt
    · exact ((hlev 2).continuousAt.eventually_lt (hlev 1).continuousAt h).mono
        fun z hz _ hm => absurd hm.2.2 hz.not_gt
  obtain ⟨h01, h12⟩ := hord
  -- two neighbours coincide
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, s k.castSucc = s k.succ := by
    by_contra! hne
    have h01' := h01.lt_of_ne (e.level_ne (hne 0) (hshadow _ _))
    have h12' := h12.lt_of_ne (e.level_ne (hne 1) (hshadow _ _))
    refine hs ⟨⟨fun i j hij => ?_, hshadow⟩, h01', h12'⟩
    have hmono : StrictMono fun i => e.level t (s i) := Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [h01', h12']
    exact hmono.injective (congrArg (e.level t) hij)
  set b := s k.succ with hb
  have hpi : Tendsto (fun z : ℝ × (Fin 3 → M) => (z.1, z.2 k.castSucc)) (𝓝 (t, s)) (𝓝 (t, b)) :=
    (continuous_fst.prodMk ((continuous_apply k.castSucc).comp continuous_snd)).tendsto' _ _
      (by rw [← hk]; rfl)
  have hpj : Tendsto (fun z : ℝ × (Fin 3 → M) => (z.1, z.2 k.succ)) (𝓝 (t, s)) (𝓝 (t, b)) :=
    (continuous_fst.prodMk ((continuous_apply k.succ).comp continuous_snd)).tendsto' _ _ rfl
  by_cases himm : e.IsImmersedAt t b
  · obtain ⟨N, hN, hNinj⟩ := e.eventually_eq_of_shadow_eq himm
    filter_upwards [hpi hN, hpj hN] with z hzi hzj _ hm
    exact absurd (hNinj z.1 _ _ hzi hzj (hm.1.2 _ _)) (hm.1.1.ne (Fin.castSucc_lt_succ).ne)
  by_cases hall : ∀ i, s i = b
  · have h3 := hgen.branch.eventually_not_isMultiple himm
    rw [← funext hall] at h3
    exact h3.mono fun z hz _ hm => absurd hm.1 hz
  obtain ⟨N, hN, hcol⟩ := exists_colour_eq_nhds (e := e) t b
  filter_upwards [hpi hN, hpj hN] with z hzi hzj hreg hm R K hR
  obtain ⟨hmult, hl01, hl12⟩ := hm
  have hmono : StrictMono fun i => e.level z.1 (z.2 i) := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [hl01, hl12]
  have himm' : ∀ i, e.IsImmersedAt z.1 (z.2 i) := fun i =>
    hreg.isImmersedAt hmult (i := i) (j := i + 1) (by fin_cases i <;> decide)
  have himma : ∀ i, ∀ d ∈ e.above z.1 (z.2 i), e.IsImmersedAt z.1 d := fun i d hd => by
    obtain ⟨j, rfl⟩ := hreg.eq_of_shadow_eq_triple hmult (hd.1.trans (hmult.2 i 0))
    exact himm' j
  have hhas : ∀ i, K.HasColour (z.2 i) (K.colour (z.2 i)) := fun i =>
    Colouring.hasColour_colour (J := {z.1}) (fun τ hτ d => by rw [hτ]; exact hR d) rfl (himm' i)
      (hreg.above_finite _) (himma i) K
  have habove : ∀ i j, z.2 j ∈ e.above z.1 (z.2 i) ↔ i < j := fun i j =>
    ⟨fun h => hmono.lt_iff_lt.1 h.2, fun h => ⟨hmult.2 j i, hmono h⟩⟩
  have hins : e.above z.1 (z.2 k.castSucc) = insert (z.2 k.succ) (e.above z.1 (z.2 k.succ)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨j, rfl⟩ := hreg.eq_of_shadow_eq_triple hmult (hd.1.trans (hmult.2 _ 0))
      rcases eq_or_ne j k.succ with rfl | hj
      · exact Or.inl rfl
      · exact Or.inr ((habove _ _).2
          ((Fin.castSucc_lt_iff_succ_le.1 ((habove _ _).1 hd)).lt_of_ne' hj))
    · rintro (rfl | hd)
      · exact (habove _ _).2 Fin.castSucc_lt_succ
      · exact ⟨hd.1.trans (hmult.2 _ _), (hmono Fin.castSucc_lt_succ).trans hd.2⟩
  have heq : K.colour (z.2 k.castSucc) = K.colour (z.2 k.succ) :=
    hcol K hR hzi hzj (hmult.2 _ _) (hmono Fin.castSucc_lt_succ) (hreg.above_finite _) hins
      (hhas _) (hhas _)
  rw [tripleWeight]
  fin_cases k
  · rw [show K.colour (z.2 0) = K.colour (z.2 1) from heq, (hθ _ _).1, one_zpow]
  · rw [show K.colour (z.2 1) = K.colour (z.2 2) from heq, (hθ _ _).2, one_zpow]

end Family

end SurfaceKnot
