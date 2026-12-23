import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Peeling
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.StripCurves

/-!
# Drawing a peeled code in the plane

A sketch of the drawn crossings of a code has a smooth arc from every slot: to its partner if both
are closed, and up to the line of open slots otherwise. The arcs leave the crossings straight, in
the four diagonal directions, and meet nowhere else. Each step of a peeling is one more strip on
top of the sketch, so a peeled code has a sketch without open slots.

## Main results

* `Canon.UnorientedDiagram.IsPeeled.exists_sketch`: a peeled code has a sketch.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.UnorientedDiagram

open CodeRealisation

variable (D : UnorientedDiagram)

/-- A drawing in the plane of the crossings `S`, with the slots `L` open at the top line. -/
structure Sketch (S : Finset (Fin D.numCrossings)) (L : List (Fin D.numCrossings × Fin 4)) where
  /-- The crossings. -/
  point : Fin D.numCrossings → ℝ × ℝ
  /-- The turn of each crossing: slot `s` leaves in the direction `s + rot`. -/
  rot : Fin D.numCrossings → Fin 4
  /-- The height of the top line. -/
  height : ℝ
  /-- The places of the open slots on the top line. -/
  pos : Fin D.numCrossings × Fin 4 → ℝ
  /-- The arcs. -/
  curve : Fin D.numCrossings × Fin 4 → ℝ → ℝ × ℝ
  pairwise : L.Pairwise fun a b => pos a < pos b
  fst_mem : ∀ x ∈ L, x.1 ∈ S
  smooth : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S → ContDiff ℝ ∞ (curve x)
  germ : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S →
    ∀ᶠ t in 𝓝 (0 : ℝ), curve x t = point x.1 + t • cornerVector (x.2 + rot x.1)
  deriv_ne_zero : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S →
    ∀ t ∈ Icc (0 : ℝ) 1, deriv (curve x) t ≠ 0
  below : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S →
    ∀ t ∈ Ico (0 : ℝ) 1, (curve x t).2 < height
  top : ∀ x ∈ L, ∀ᶠ t in 𝓝 (1 : ℝ), curve x t = (pos x, height + (t - 1))
  closed : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S → x ∉ L →
    (D.edge x).1 ∈ S ∧ D.edge x ∉ L ∧ ∀ t, curve (D.edge x) t = curve x (1 - t)
  point_injOn : InjOn point S
  meet : ∀ x y : Fin D.numCrossings × Fin 4, x.1 ∈ S → y.1 ∈ S →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, curve x t = curve y u →
      y = x ∧ u = t ∨ x ∉ L ∧ y = D.edge x ∧ u = 1 - t

variable {D}

namespace Sketch

variable {S : Finset (Fin D.numCrossings)} {L : List (Fin D.numCrossings × Fin 4)}
  (K : D.Sketch S L) {x y z : Fin D.numCrossings × Fin 4}

/-- An arc starts at its crossing. -/
theorem curve_zero (hx : x.1 ∈ S) : K.curve x 0 = K.point x.1 := by
  simpa using (K.germ x hx).self_of_nhds

/-- An open arc ends on the top line at its place. -/
theorem curve_one (hx : x ∈ L) : K.curve x 1 = (K.pos x, K.height) := by
  simpa using (K.top x hx).self_of_nhds

/-- Nothing is above the top line. -/
theorem snd_le (hx : x.1 ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (K.curve x t).2 ≤ K.height := by
  rcases eq_or_lt_of_le ht.2 with rfl | h
  · by_cases hL : x ∈ L
    · rw [K.curve_one hL]
    · obtain ⟨he, -, hc⟩ := K.closed x hx hL
      have := hc 0
      rw [sub_zero] at this
      rw [← this]
      exact (K.below _ he 0 (by simp)).le
  · exact (K.below x hx t ⟨ht.1, h⟩).le

/-- Everything but the upper ends of the open arcs is strictly below the top line. -/
theorem snd_lt (hx : x.1 ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t < 1 ∨ x ∉ L) :
    (K.curve x t).2 < K.height := by
  rcases eq_or_lt_of_le ht.2 with rfl | h'
  · obtain ⟨he, -, hc⟩ := K.closed x hx (h.resolve_left (lt_irrefl _))
    have := K.below (D.edge x) he 0 (by simp)
    rwa [hc, sub_zero] at this
  · exact K.below x hx t ⟨ht.1, h'⟩

/-- Open slots have different places. -/
theorem pos_ne (hx : x ∈ L) (hy : y ∈ L) (h : x ≠ y) :
    K.pos x < K.pos y ∨ K.pos y < K.pos x := by
  have : Std.Symm fun a b : Fin D.numCrossings × Fin 4 => K.pos a < K.pos b ∨ K.pos b < K.pos a :=
    ⟨fun _ _ => Or.symm⟩
  have hp : L.Pairwise fun a b => K.pos a < K.pos b ∨ K.pos b < K.pos a :=
    K.pairwise.imp fun h => Or.inl h
  exact hp.forall hx hy h

/-- The separation of the arcs, the upper ends of open arcs included. -/
theorem meet' (hx : x.1 ∈ S) (hy : y.1 ∈ S) {t u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (htL : t < 1 ∨ x ∈ L) (hu : u ∈ Icc (0 : ℝ) 1) (e : K.curve x t = K.curve y u) :
    y = x ∧ u = t ∨ x ∉ L ∧ y = D.edge x ∧ u = 1 - t := by
  rcases eq_or_lt_of_le ht.2 with rfl | h
  · have hxL : x ∈ L := htL.resolve_left (lt_irrefl _)
    rw [K.curve_one hxL] at e
    have hu1 : u = 1 := by
      by_contra hne
      have := K.below y hy u ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
      rw [← e] at this
      exact lt_irrefl _ this
    subst hu1
    have hyL : y ∈ L := by
      by_contra hyL
      obtain ⟨he, -, hc⟩ := K.closed y hy hyL
      have hlt := K.below _ he 0 (by simp)
      rw [hc, sub_zero, ← e] at hlt
      exact lt_irrefl _ hlt
    rw [K.curve_one hyL, Prod.mk.injEq] at e
    refine Or.inl ⟨?_, rfl⟩
    by_contra hne
    rcases K.pos_ne hyL hxL hne with h | h <;> linarith [e.1]
  · exact K.meet x y hx hy t ⟨ht.1, h⟩ u hu e

/-- An open arc does not meet itself. -/
theorem injOn_curve (hx : x ∈ L) : InjOn (K.curve x) (Icc 0 1) := by
  have hxS := K.fst_mem x hx
  intro s hs t ht e
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rfl
    · rcases K.meet' hxS hxS ⟨ht0, ht.2⟩ (Or.inr hx) hs e.symm with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd hx h
  · rcases K.meet' hxS hxS ⟨hs0, hs.2⟩ (Or.inr hx) ht e with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.symm
    · exact absurd hx h

/-- A piece that starts where an arc ends fits on it smoothly. -/
theorem seam {f g : ℝ → ℝ × ℝ} {a h : ℝ}
    (hf : ∀ᶠ u in 𝓝 (1 : ℝ), f u = (a, h + (u - 1)))
    (hg : ∀ᶠ v in 𝓝 (0 : ℝ), g v = (a, h + v)) : ∀ᶠ u in 𝓝 (1 : ℝ), f u = g (u - 1) := by
  have hc : Tendsto (fun u : ℝ => u - 1) (𝓝 1) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto (1 : ℝ) (f := fun u : ℝ => u - 1)
  filter_upwards [hf, hc.eventually hg] with u h₁ h₂
  rw [h₁, h₂]

variable (p : Fin D.numCrossings × Fin 4 → ℝ)

/-- The arcs carried up to new places one line higher. -/
def raisedCurve (x : Fin D.numCrossings × Fin 4) : ℝ → ℝ × ℝ :=
  if x ∈ L then joined (K.curve x) (slide (K.pos x) (p x) K.height) else K.curve x

/-- An open arc is carried up by a slide. -/
theorem raisedCurve_of_mem (hx : x ∈ L) :
    K.raisedCurve p x = joined (K.curve x) (slide (K.pos x) (p x) K.height) := if_pos hx

/-- A closed arc stays as it is. -/
theorem raisedCurve_of_notMem (hx : x ∉ L) : K.raisedCurve p x = K.curve x := if_neg hx

/-- A slide fits smoothly on its open arc. -/
theorem seam_slide (hx : x ∈ L) :
    ∀ᶠ u in 𝓝 (1 : ℝ), K.curve x u = slide (K.pos x) (p x) K.height (u - 1) :=
  seam (K.top x hx) (slide_eventually_zero _ _ _)

/-- Carried arcs are smooth. -/
theorem smooth_raisedCurve (hx : x.1 ∈ S) : ContDiff ℝ ∞ (K.raisedCurve p x) := by
  by_cases h : x ∈ L
  · rw [K.raisedCurve_of_mem p h]
    exact contDiff_joined (K.smooth x hx) (contDiff_slide _ _ _) (K.seam_slide p h)
  · rw [K.raisedCurve_of_notMem p h]
    exact K.smooth x hx

/-- Carried arcs are immersed. -/
theorem deriv_raisedCurve_ne_zero (hx : x.1 ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (K.raisedCurve p x) t ≠ 0 := by
  by_cases h : x ∈ L
  · rw [K.raisedCurve_of_mem p h]
    exact deriv_joined_ne_zero (K.smooth x hx) (contDiff_slide _ _ _) (K.seam_slide p h)
      (K.deriv_ne_zero x hx) (fun u _ => deriv_slide_ne_zero _ _ _ u) ht
  · rw [K.raisedCurve_of_notMem p h]
    exact K.deriv_ne_zero x hx t ht

/-- A carried arc leaves its crossing straight. -/
theorem raisedCurve_eventually_zero (hx : x.1 ∈ S) :
    ∀ᶠ t in 𝓝 (0 : ℝ), K.raisedCurve p x t = K.point x.1 + t • cornerVector (x.2 + K.rot x.1) := by
  by_cases h : x ∈ L
  · rw [K.raisedCurve_of_mem p h]
    filter_upwards [K.germ x hx, joined_eventually_zero (f := K.curve x)
      (g := slide (K.pos x) (p x) K.height)] with t h₁ h₂
    rw [h₂, h₁]
  · rw [K.raisedCurve_of_notMem p h]
    exact K.germ x hx

/-- A carried open arc ends upright at its new place. -/
theorem raisedCurve_eventually_one (hx : x ∈ L) :
    ∀ᶠ t in 𝓝 (1 : ℝ), K.raisedCurve p x t = (p x, K.height + 1 + (t - 1)) := by
  rw [K.raisedCurve_of_mem p hx]
  filter_upwards [slide_eventually_one (K.pos x) (p x) K.height, joined_eventually_one
    (f := K.curve x) (g := slide (K.pos x) (p x) K.height)] with t h₁ h₂
  rw [h₂, h₁]

/-- A carried arc starts at its crossing. -/
theorem raisedCurve_zero (hx : x.1 ∈ S) : K.raisedCurve p x 0 = K.point x.1 := by
  simpa using (K.raisedCurve_eventually_zero p hx).self_of_nhds

/-- A value of a carried arc is an old one or lies on its slide. -/
theorem raisedCurve_cases {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ u ∈ Icc (0 : ℝ) 1, K.raisedCurve p x t = K.curve x u ∧ (0 < t → 0 < u) ∧
      (u < 1 ∨ x ∈ L ∨ t = 1) ∧ (if x ∈ L then stretch t = u else t = u)) ∨
    (x ∈ L ∧ ∃ v ∈ Ioc (0 : ℝ) 1, K.raisedCurve p x t = slide (K.pos x) (p x) K.height v ∧
      stretch t = v + 1 ∧ (t < 1 → v < 1)) := by
  by_cases h : x ∈ L
  · rw [K.raisedCurve_of_mem p h]
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inl ⟨0, by simp, joined_zero, fun h => h, Or.inl zero_lt_one, by simp [h]⟩
    rcases joined_cases (f := K.curve x) (g := slide (K.pos x) (p x) K.height) ⟨h0, ht.2⟩ with
      ⟨u, hu, e₁, e₂, -⟩ | ⟨v, hv, e₁, e₂, e₃⟩
    · exact Or.inl ⟨u, Ioc_subset_Icc_self hu, e₂, fun _ => hu.1, Or.inr (Or.inl h),
        by simp [h, e₁]⟩
    · exact Or.inr ⟨h, v, hv, e₂, e₁, e₃⟩
  · rw [K.raisedCurve_of_notMem p h]
    refine Or.inl ⟨t, ht, rfl, fun h => h, ?_, by simp [h]⟩
    rcases eq_or_lt_of_le ht.2 with e | e
    exacts [Or.inr (Or.inr e), Or.inl e]

/-- Carried arcs stay below the new top line. -/
theorem below_raisedCurve (hx : x.1 ∈ S) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (K.raisedCurve p x t).2 < K.height + 1 := by
  rcases K.raisedCurve_cases p (Ico_subset_Icc_self ht) with
    ⟨u, hu, e, -⟩ | ⟨-, v, hv, e, -, hv1⟩
  · rw [e]
    linarith [K.snd_le hx hu]
  · rw [e]
    simpa [slide] using hv1 ht.2

/-- Carried arcs meet only as the arcs before them did. -/
theorem meet_raisedCurve (hp : L.Pairwise fun a b => p a < p b) (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (e : K.raisedCurve p x t = K.raisedCurve p y u) :
    y = x ∧ u = t ∨ x ∉ L ∧ y = D.edge x ∧ u = 1 - t := by
  have hst := strictMono_stretch.injective
  rcases K.raisedCurve_cases p (Ioo_subset_Icc_self ht) with
    ⟨t', ht', et, ht0, ht1, ets⟩ | ⟨hxL, v, hv, et, ets, -⟩ <;>
    rcases K.raisedCurve_cases p hu with ⟨u', hu', eu, -, -, eus⟩ | ⟨hyL, w, hw, eu, eus, -⟩ <;>
    rw [et, eu] at e
  · have htL : t' < 1 ∨ x ∈ L := by
      rcases ht1 with h | h | h
      exacts [Or.inl h, Or.inr h, absurd h ht.2.ne]
    rcases K.meet' hx hy ⟨ht0 ht.1, ht'.2⟩ htL hu' e with ⟨rfl, rfl⟩ | ⟨hxL, hye, hue⟩
    · refine Or.inl ⟨rfl, ?_⟩
      split_ifs at ets eus with h
      · exact hst (eus.trans ets.symm)
      · exact eus.trans ets.symm
    · have hyL : y ∉ L := hye ▸ (K.closed x hx hxL).2.1
      simp only [if_neg hxL, if_neg hyL] at ets eus
      exact Or.inr ⟨hxL, hye, by linarith⟩
  · have h := K.snd_le hx ht'
    rw [e] at h
    simp only [slide] at h
    linarith [hw.1]
  · have h := K.snd_le hy hu'
    rw [← e] at h
    simp only [slide] at h
    linarith [hv.1]
  · by_cases hxy : y = x
    · subst hxy
      have : v = w := by simpa [slide] using congrArg Prod.snd e
      exact Or.inl ⟨rfl, hst (by rw [eus, ets, this])⟩
    · exfalso
      have hp' : Std.Symm fun a b : Fin D.numCrossings × Fin 4 =>
          (K.pos a < K.pos b ∧ p a < p b) ∨ (K.pos b < K.pos a ∧ p b < p a) := ⟨fun _ _ => Or.symm⟩
      have hsort : L.Pairwise fun a b =>
          (K.pos a < K.pos b ∧ p a < p b) ∨ (K.pos b < K.pos a ∧ p b < p a) :=
        (List.pairwise_and_iff.2 ⟨K.pairwise, hp⟩).imp fun h => Or.inl h
      rcases hsort.forall hxL hyL (Ne.symm hxy) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact slide_injective h₁ h₂ e
      · exact slide_injective h₁ h₂ e.symm

/-- The sketch with the open slots moved to new places one line higher. -/
def relayout (hp : L.Pairwise fun a b => p a < p b) : D.Sketch S L where
  point := K.point
  rot := K.rot
  height := K.height + 1
  pos := p
  curve := K.raisedCurve p
  pairwise := hp
  fst_mem := K.fst_mem
  smooth _ hx := K.smooth_raisedCurve p hx
  germ _ hx := K.raisedCurve_eventually_zero p hx
  deriv_ne_zero _ hx _ ht := K.deriv_raisedCurve_ne_zero p hx ht
  below _ hx _ ht := K.below_raisedCurve p hx ht
  top _ hx := K.raisedCurve_eventually_one p hx
  closed x hx hxL := by
    obtain ⟨h₁, h₂, h₃⟩ := K.closed x hx hxL
    refine ⟨h₁, h₂, fun t => ?_⟩
    rw [K.raisedCurve_of_notMem p h₂, K.raisedCurve_of_notMem p hxL]
    exact h₃ t
  point_injOn := K.point_injOn
  meet _ _ hx hy _ ht _ hu := K.meet_raisedCurve p hp hx hy ht hu

/-- The crossings are below the top line. -/
theorem point_below {c : Fin D.numCrossings} (hc : c ∈ S) : (K.point c).2 < K.height := by
  have := K.below (c, 0) hc 0 (by simp)
  rwa [K.curve_zero hc] at this

/-- A new crossing drawn in a gap of the top line. -/
theorem exists_born {A B : List (Fin D.numCrossings × Fin 4)} (K : D.Sketch S (A ++ B))
    (hA : ∀ a ∈ A, K.pos a < -3) (hB : ∀ b ∈ B, 3 < K.pos b)
    {c : Fin D.numCrossings} (hc : c ∉ S) (k : Fin 4) :
    Nonempty (D.Sketch (insert c S) (A ++ (D.clockwiseSlots c k ++ B))) := by
  set P : ℝ × ℝ := (0, K.height + 1 / 2) with hP
  let q : Fin D.numCrossings × Fin 4 → ℝ := fun x =>
    if x.1 = c then legSide (x.2 + -k) * legWidth (x.2 + -k) else K.pos x
  let γ : Fin D.numCrossings × Fin 4 → ℝ → ℝ × ℝ := fun x =>
    if x.1 = c then leg P (x.2 + -k) else K.raisedCurve K.pos x
  have hold : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S → x.1 ≠ c := fun x hx e => hc (e ▸ hx)
  have hAB : ∀ z ∈ A ++ B, z.1 ≠ c := fun z hz => hold z (K.fst_mem z hz)
  have hmem : ∀ z : Fin D.numCrossings × Fin 4, z.1 ≠ c →
      (z ∈ A ++ (D.clockwiseSlots c k ++ B) ↔ z ∈ A ++ B) := fun z hz => by
    simp [mem_clockwiseSlots, hz]
  have hins : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ insert c S → x.1 ≠ c → x.1 ∈ S :=
    fun x hx h => (Finset.mem_insert.1 hx).resolve_left h
  have hfour : ∀ i : Fin 4, legSide i * legWidth i ∈ Icc (-3 : ℝ) 3 := fun i => by
    fin_cases i <;> norm_num [legSide, legWidth]
  -- above the old top line the old arcs stand at their places
  have high : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S → ∀ t ∈ Icc (0 : ℝ) 1,
      K.height < (K.raisedCurve K.pos x t).2 →
      (K.raisedCurve K.pos x t).1 < -3 ∨ 3 < (K.raisedCurve K.pos x t).1 := by
    intro x hx t ht h
    rcases K.raisedCurve_cases K.pos ht with ⟨u, hu, e, -⟩ | ⟨hxL, v, -, e, -⟩
    · rw [e] at h
      exact absurd (K.snd_le hx hu) (not_le.2 h)
    · rw [e]
      simp only [slide, sub_self, zero_mul, add_zero]
      rcases List.mem_append.1 hxL with h | h
      exacts [Or.inl (hA x h), Or.inr (hB x h)]
  have hleg : ∀ i : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
      (leg P i t).1 ∈ Icc (-3 : ℝ) 3 ∧ K.height < (leg P i t).2 := by
    intro i t ht
    have hw : legWidth i ≤ 3 := by fin_cases i <;> norm_num [legWidth]
    have h₁ := legOffset_le i ht.2
    have h₀ : 0 ≤ legOffset i t := by
      rcases eq_or_lt_of_le ht.1 with rfl | h
      · simp [legOffset, legRamp_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      · exact (legOffset_pos i h).le
    have h₂ := (legHeight_mem i ht).1
    refine ⟨?_, by simp only [leg, hP]; linarith⟩
    rcases (show legSide i = -1 ∨ legSide i = 1 by fin_cases i <;> simp [legSide]) with h | h <;>
      simp only [leg, hP, h, mem_Icc] <;> constructor <;> linarith
  have sep : ∀ (i : Fin 4) (x : Fin D.numCrossings × Fin 4), x.1 ∈ S → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, leg P i t ≠ K.raisedCurve K.pos x u := by
    intro i x hx t ht u hu e
    obtain ⟨h₁, h₂⟩ := hleg i t ht
    rcases high x hx u hu (e ▸ h₂) with h | h <;> rw [← e] at h
    exacts [absurd h₁.1 (not_le.2 h), absurd h₁.2 (not_le.2 h)]
  refine ⟨⟨fun d => if d = c then P else K.point d, fun d => if d = c then -k else K.rot d,
    K.height + 1, q, γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hq : ∀ z ∈ A ++ B, q z = K.pos z := fun z hz => if_neg (hAB z hz)
    have hqc : ∀ z ∈ D.clockwiseSlots c k, q z ∈ Icc (-3 : ℝ) 3 := fun z hz => by
      simp only [q, if_pos (mem_clockwiseSlots.1 hz)]
      exact hfour _
    have hPA := List.pairwise_append.1 K.pairwise
    refine List.pairwise_append.2 ⟨hPA.1.imp_of_mem fun {a b} ha hb h => ?_,
      List.pairwise_append.2 ⟨?_, hPA.2.1.imp_of_mem fun {a b} ha hb h => ?_, fun a ha b hb => ?_⟩,
      fun a ha b hb => ?_⟩
    · rwa [hq a (List.mem_append_left _ ha), hq b (List.mem_append_left _ hb)]
    · have e : ∀ j : Fin 4, q (c, k + j) = legSide j * legWidth j := fun j => by
        simp [q, add_comm k j, add_assoc]
      have e₀ : q (c, k) = legSide 0 * legWidth 0 := by simpa using e 0
      simp [clockwiseSlots, List.pairwise_cons, e, e₀]
      simp [legSide, legWidth]
      norm_num
    · rwa [hq a (List.mem_append_right _ ha), hq b (List.mem_append_right _ hb)]
    · rw [hq b (List.mem_append_right _ hb)]
      linarith [(hqc a ha).2, hB b hb]
    · rw [hq a (List.mem_append_left _ ha)]
      rcases List.mem_append.1 hb with hb | hb
      · linarith [(hqc b hb).1, hA a ha]
      · rw [hq b (List.mem_append_right _ hb)]
        exact hPA.2.2 a ha b hb
  · intro z hz
    by_cases h : z.1 = c
    · simp [h]
    · exact Finset.mem_insert_of_mem (K.fst_mem z ((hmem z h).1 hz))
  · intro x hx
    by_cases h : x.1 = c
    · simp only [γ, if_pos h]
      exact contDiff_leg _ _
    · simp only [γ, if_neg h]
      exact K.smooth_raisedCurve _ (hins x hx h)
  · intro x hx
    by_cases h : x.1 = c
    · simp only [γ, if_pos h]
      exact leg_eventually_zero _ _
    · simp only [γ, if_neg h]
      exact K.raisedCurve_eventually_zero _ (hins x hx h)
  · intro x hx t ht
    by_cases h : x.1 = c
    · simp only [γ, if_pos h]
      exact deriv_leg_ne_zero _ _ ht.2
    · simp only [γ, if_neg h]
      exact K.deriv_raisedCurve_ne_zero _ (hins x hx h) ht
  · intro x hx t ht
    by_cases h : x.1 = c
    · simp only [γ, if_pos h, leg, hP]
      linarith [(legHeight_mem (x.2 + -k) (Ico_subset_Icc_self ht)).2.2 ht.2]
    · simp only [γ, if_neg h]
      exact K.below_raisedCurve _ (hins x hx h) ht
  · intro x hx
    by_cases h : x.1 = c
    · simp only [γ, q, if_pos h]
      filter_upwards [leg_eventually_one P (x.2 + -k)] with t ht
      rw [ht, hP]
      ext <;> simp
      ring
    · simp only [γ, q, if_neg h]
      exact K.raisedCurve_eventually_one _ ((hmem x h).1 hx)
  · intro x hx hxL
    have h : x.1 ≠ c := fun e => hxL (by simp [mem_clockwiseSlots, e])
    rw [hmem x h] at hxL
    obtain ⟨h₁, h₂, h₃⟩ := K.closed x (hins x hx h) hxL
    refine ⟨Finset.mem_insert_of_mem h₁, fun e => h₂ ((hmem _ (hold _ h₁)).1 e), fun t => ?_⟩
    simp only [γ, if_neg h, if_neg (hold _ h₁), K.raisedCurve_of_notMem _ hxL,
      K.raisedCurve_of_notMem _ h₂]
    exact h₃ t
  · intro d hd d' hd' e
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hd hd'
    have hlow : ∀ d ∈ S, K.point d ≠ P := fun d hd e' => by
      have := K.point_below hd
      rw [e', hP] at this
      linarith
    by_cases h : d = c <;> by_cases h' : d' = c
    · rw [h, h']
    · simp only [if_pos h, if_neg h'] at e
      exact absurd e.symm (hlow d' (hd'.resolve_left h'))
    · simp only [if_pos h', if_neg h] at e
      exact absurd e (hlow d (hd.resolve_left h))
    · simp only [if_neg h, if_neg h'] at e
      exact K.point_injOn (hd.resolve_left h) (hd'.resolve_left h') e
  · intro x y hx hy t ht u hu e
    by_cases h : x.1 = c <;> by_cases h' : y.1 = c
    · simp only [γ, if_pos h, if_pos h'] at e
      by_cases hi : x.2 = y.2
      · obtain rfl : x = y := Prod.ext (h.trans h'.symm) hi
        exact Or.inl ⟨rfl, (leg_injOn P _ (Ioo_subset_Icc_self ht) hu e).symm⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · exfalso
        have h0 := congrArg Prod.fst e
        rcases (show legSide (x.2 + -k) = -1 ∨ legSide (x.2 + -k) = 1 by
          generalize x.2 + -k = i; fin_cases i <;> simp [legSide]) with hs | hs <;>
          simp [leg, legOffset, legRamp_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num), hs] at h0 <;>
          have := legOffset_pos (x.2 + -k) ht.1 <;> unfold legOffset at this <;> linarith
      · exact absurd e (leg_ne_leg (fun e' => hi (add_right_cancel e')) ⟨ht.1, ht.2.le⟩
          ⟨hu0, hu.2⟩)
    · simp only [γ, if_pos h, if_neg h'] at e
      exact absurd e (sep _ y (hins y hy h') t (Ioo_subset_Icc_self ht) u hu)
    · simp only [γ, if_pos h', if_neg h] at e
      exact absurd e.symm (sep _ x (hins x hx h) u hu t (Ioo_subset_Icc_self ht))
    · simp only [γ, if_neg h, if_neg h'] at e
      rw [hmem x h]
      exact K.meet_raisedCurve K.pos K.pairwise (hins x hx h) (hins y hy h') ht hu e

/-- A join is injective when its pieces are and do not meet. -/
theorem injOn_joined {f g : ℝ → ℝ × ℝ} (hf : InjOn f (Icc 0 1)) (hg : InjOn g (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, f u ≠ g v) :
    InjOn (joined f g) (Icc 0 1) := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, (∃ u ∈ Icc (0 : ℝ) 1, stretch t = u ∧ joined f g t = f u) ∨
      ∃ v ∈ Ioc (0 : ℝ) 1, stretch t = v + 1 ∧ joined f g t = g v := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inl ⟨0, by simp, stretch_zero, joined_zero⟩
    rcases joined_cases (f := f) (g := g) ⟨h0, ht.2⟩ with ⟨u, hu, e, e', -⟩ | ⟨v, hv, e, e', -⟩
    exacts [Or.inl ⟨u, Ioc_subset_Icc_self hu, e, e'⟩, Or.inr ⟨v, hv, e, e'⟩]
  intro s hs t ht e
  refine strictMono_stretch.injective ?_
  rcases key s hs with ⟨u, hu, a, a'⟩ | ⟨u, hu, a, a'⟩ <;>
    rcases key t ht with ⟨v, hv, b, b'⟩ | ⟨v, hv, b, b'⟩ <;> rw [a', b'] at e <;> rw [a, b]
  · exact hf hu hv e
  · exact absurd e (h u hu v hv)
  · exact absurd e.symm (h v hv u hu)
  · rw [hg (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hv) e]

/-- A join meets itself only at its ends when its pieces do so. -/
theorem eq_of_joined_eq {f g : ℝ → ℝ × ℝ} (hf : InjOn f (Icc 0 1)) (hg : InjOn g (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, f u = g v → u = 0 ∧ v = 1) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (e : joined f g s = joined f g t) :
    t = s := by
  refine strictMono_stretch.injective ?_
  rcases joined_cases (f := f) (g := g) (Ioo_subset_Ioc_self hs) with
    ⟨u, hu, a, a', -⟩ | ⟨u, hu, a, a', hu1⟩ <;> rw [a'] at e <;> rw [a]
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [joined_zero] at e
      rw [stretch_zero, hf (Ioc_subset_Icc_self hu) (by simp) e]
    rcases joined_cases (f := f) (g := g) ⟨ht0, ht.2⟩ with ⟨v, hv, b, b', -⟩ | ⟨v, hv, b, b', -⟩ <;>
      rw [b'] at e <;> rw [b]
    · exact (hf (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hv) e).symm
    · exact absurd (h u (Ioc_subset_Icc_self hu) v hv e).1 hu.1.ne'
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [joined_zero] at e
      exact absurd (h 0 (by simp) u hu e.symm).2 (hu1 hs.2).ne
    rcases joined_cases (f := f) (g := g) ⟨ht0, ht.2⟩ with ⟨v, hv, b, b', -⟩ | ⟨v, hv, b, b', -⟩ <;>
      rw [b'] at e <;> rw [b]
    · exact absurd (h v (Ioc_subset_Icc_self hv) u hu e.symm).1 hv.1.ne'
    · rw [hg (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hv) e]

/-- Two neighbours on the top line that share an edge closed up by an arch, all other arcs kept
but for a slide of the open ones. -/
theorem exists_cap {A B : List (Fin D.numCrossings × Fin 4)} {x : Fin D.numCrossings × Fin 4}
    (K : D.Sketch S (A ++ x :: D.edge x :: B)) :
    ∃ K' : D.Sketch S (A ++ B), K'.height = K.height + 1 ∧ K'.point = K.point ∧ K'.rot = K.rot ∧
      K'.curve x = joined (joined (K.curve x) (arch (K.pos x) (K.pos (D.edge x)) K.height))
        (fun v => K.curve (D.edge x) (1 - v)) ∧
      ∀ z, z ≠ x → z ≠ D.edge x → K'.curve z = K.raisedCurve K.pos z := by
  let y := D.edge x
  have hy : y = D.edge x := rfl
  let L := A ++ x :: y :: B
  have hLdef : L = A ++ x :: y :: B := rfl
  have hxL : x ∈ L := by simp [hLdef]
  have hyL : y ∈ L := by simp [hLdef]
  have hxS := K.fst_mem x hxL
  have hyS := K.fst_mem y hyL
  have hxy : x ≠ y := (D.edge_ne x).symm
  have hpA := List.pairwise_append.1 K.pairwise
  have hpx := List.pairwise_cons.1 hpA.2.1
  have hpy := List.pairwise_cons.1 hpx.2
  have hab : K.pos x < K.pos y := hpx.1 y List.mem_cons_self
  set a := K.pos x
  set b := K.pos y
  set h := K.height
  have hABL : ∀ z ∈ A ++ B, z ∈ L ∧ (K.pos z < a ∨ b < K.pos z) := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact ⟨by simp [hLdef, hz], Or.inl (hpA.2.2 z hz x List.mem_cons_self)⟩
    · exact ⟨by simp [hLdef, hz], Or.inr (hpy.1 z hz)⟩
  have hAB : ∀ z ∈ A ++ B, z ≠ x ∧ z ≠ y := by
    intro z hz
    rcases (hABL z hz).2 with h | h <;> constructor <;> rintro rfl <;> linarith
  have hL : ∀ z, z ∈ L ↔ z = x ∨ z = y ∨ z ∈ A ++ B := by intro z; simp [hLdef]; tauto
  set f := K.curve x
  set g : ℝ → ℝ × ℝ := fun v => K.curve y (1 - v) with hgdef
  set inner := joined f (arch a b h)
  set arc := joined inner g with harc
  have seam₁ : ∀ᶠ u in 𝓝 (1 : ℝ), f u = arch a b h (u - 1) :=
    seam (K.top x hxL) (arch_eventually_zero _ _ _)
  have hrev : Tendsto (fun v : ℝ => 1 - v) (𝓝 0) (𝓝 1) := by
    simpa using (continuous_const.sub continuous_id).tendsto (0 : ℝ) (f := fun v : ℝ => 1 - v)
  have seam₂ : ∀ᶠ u in 𝓝 (1 : ℝ), inner u = g (u - 1) := by
    have hc : Tendsto (fun u : ℝ => u - 1) (𝓝 1) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto (1 : ℝ) (f := fun u : ℝ => u - 1)
    filter_upwards [arch_eventually_one a b h,
      joined_eventually_one (f := f) (g := arch a b h),
      hc.eventually (hrev.eventually (K.top y hyL))] with u h₁ h₂ h₃
    simp only [hgdef, inner]
    rw [h₃, h₂, h₁]
    simp only [h, b, Prod.mk.injEq, true_and]
    ring
  have hfs := K.smooth x hxS
  have hgs : ContDiff ℝ ∞ g := (K.smooth y hyS).comp (contDiff_const.sub contDiff_id)
  have hinner : ContDiff ℝ ∞ inner := contDiff_joined hfs (contDiff_arch _ _ _) seam₁
  have harcs : ContDiff ℝ ∞ arc := contDiff_joined hinner hgs seam₂
  have hg' : ∀ v ∈ Icc (0 : ℝ) 1, deriv g v ≠ 0 := by
    intro v hv
    rw [hgdef, deriv_comp_const_sub, neg_ne_zero]
    exact K.deriv_ne_zero y hyS _ ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have harc' : ∀ t ∈ Icc (0 : ℝ) 1, deriv arc t ≠ 0 := fun t ht =>
    deriv_joined_ne_zero hinner hgs seam₂ (fun u hu => deriv_joined_ne_zero hfs
      (contDiff_arch _ _ _) seam₁ (K.deriv_ne_zero x hxS)
      (fun v _ => deriv_arch_ne_zero hab.ne h v) hu) hg' ht
  have hg0 : g 0 = (b, h) := by simp [hgdef, K.curve_one hyL, b, h]
  have hfg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, f u ≠ K.curve y v := by
    intro u hu v hv e
    rcases K.meet' hyS hxS hv (Or.inr hyL) hu e.symm with ⟨h', -⟩ | ⟨h', -⟩
    exacts [hxy h', h' hyL]
  have hinj : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, arc s = arc t → t = s := by
    refine fun s hs t ht => eq_of_joined_eq (injOn_joined (K.injOn_curve hxL) (arch_injOn hab.ne h)
      ?_) ?_ ?_ hs ht
    · intro u hu v hv e
      rcases eq_or_lt_of_le hv.2 with rfl | hv1
      · refine hfg u hu 1 ⟨one_pos, le_rfl⟩ ?_
        rw [K.curve_one hyL]
        simpa [(arch_eventually_one a b h).self_of_nhds, h, b] using e
      · have h₁ := (arch_mem_strip hab.le h ⟨hv.1, hv1⟩).2.1
        have h₂ := K.snd_le hxS hu
        rw [← e] at h₁
        exact not_lt.2 h₂ h₁
    · intro s hs t ht e
      have := K.injOn_curve hyL (show 1 - s ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [hs.2], by linarith [hs.1]⟩) ⟨by linarith [ht.2], by linarith [ht.1]⟩ e
      linarith
    · intro u hu v hv e
      simp only [hgdef] at e
      have hv' : 1 - v ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hlow := K.below y hyS _ hv'
      have hyu : ∀ w ∈ Icc (0 : ℝ) 1, f w = K.curve y (1 - v) → w = 0 ∧ v = 1 := by
        intro w hw e'
        rcases eq_or_lt_of_le hv'.1 with h0 | h0
        · refine ⟨?_, by linarith⟩
          by_contra hw0
          rcases K.meet' hxS hyS ⟨lt_of_le_of_ne hw.1 (Ne.symm hw0), hw.2⟩ (Or.inr hxL)
            (Ico_subset_Icc_self hv') e' with ⟨h', -⟩ | ⟨h', -⟩
          exacts [hxy h'.symm, h' hxL]
        · exact absurd e' (hfg w hw _ ⟨h0, hv'.2.le⟩)
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · exact ⟨rfl, (hyu 0 (by simp) (joined_zero.symm.trans e)).2⟩
      rcases joined_cases (f := f) (g := arch a b h) ⟨hu0, hu.2⟩ with
        ⟨w, hw, -, e', -⟩ | ⟨w, hw, -, e', -⟩ <;> rw [e'] at e
      · exact absurd (hyu w (Ioc_subset_Icc_self hw) e).1 hw.1.ne'
      · exfalso
        rw [← e] at hlow
        rcases eq_or_lt_of_le hw.2 with rfl | hw1
        · simp [(arch_eventually_one a b h).self_of_nhds, h] at hlow
        · linarith [(arch_mem_strip hab.le h ⟨hw.1, hw1⟩).2.1]
  have harc0 : arc 0 = f 0 := by simp [harc, inner, joined_zero]
  have harc1 : arc 1 = K.curve y 0 := by simp [harc, joined_one, hgdef]
  -- the values of the new arc
  have harcv : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∃ u ∈ Ioc (0 : ℝ) 1, arc t = f u) ∨ (∃ u ∈ Ioc (0 : ℝ) 1, arc t = K.curve y u) ∨
      ∃ v ∈ Ioo (0 : ℝ) 1, arc t = arch a b h v := by
    intro t ht
    rcases joined_cases (f := inner) (g := g) (Ioo_subset_Ioc_self ht) with
      ⟨u, hu, -, e, -⟩ | ⟨v, hv, -, e, hv1⟩
    · rcases joined_cases (f := f) (g := arch a b h) hu with
        ⟨w, hw, -, e', -⟩ | ⟨w, hw, -, e', -⟩
      · exact Or.inl ⟨w, hw, e.trans e'⟩
      · rcases eq_or_lt_of_le hw.2 with rfl | hw1
        · refine Or.inr (Or.inl ⟨1, ⟨one_pos, le_rfl⟩, e.trans (e'.trans ?_)⟩)
          simp [(arch_eventually_one a b h).self_of_nhds, K.curve_one hyL, b, h]
        · exact Or.inr (Or.inr ⟨w, ⟨hw.1, hw1⟩, e.trans e'⟩)
    · exact Or.inr (Or.inl ⟨1 - v, ⟨by linarith [hv1 ht.2], by linarith [hv.1]⟩, e⟩)
  let γ : Fin D.numCrossings × Fin 4 → ℝ → ℝ × ℝ := fun z =>
    if z = x then arc else if z = y then fun t => arc (1 - t) else K.raisedCurve K.pos z
  have γx : γ x = arc := if_pos rfl
  have γy : γ y = fun t => arc (1 - t) := by simp [γ, hxy.symm]
  have γz : ∀ z, z ≠ x → z ≠ y → γ z = K.raisedCurve K.pos z := fun z h₁ h₂ => by simp [γ, h₁, h₂]
  have hclosed : ∀ z : Fin D.numCrossings × Fin 4, z ≠ x → z ≠ y → z.1 ∈ S → z ∉ A ++ B →
      z ∉ L := by
    intro z h₁ h₂ _ h₃ h₄
    have := (hL z).1 h₄
    tauto
  -- another arc misses the new one
  have miss : ∀ z : Fin D.numCrossings × Fin 4, z.1 ∈ S → z ≠ x → z ≠ y →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, arc t ≠ K.raisedCurve K.pos z u := by
    intro z hz h₁ h₂ u hu t ht e
    rcases harcv t ht with ⟨w, hw, e'⟩ | ⟨w, hw, e'⟩ | ⟨v, hv, e'⟩ <;> rw [e'] at e <;>
      rcases K.raisedCurve_cases K.pos hu with ⟨w', hw', e'', -⟩ | ⟨hzL, w', hw', e'', -⟩ <;>
      rw [e''] at e
    · rcases K.meet' hxS hz hw (Or.inr hxL) hw' e with ⟨h', -⟩ | ⟨h', -⟩
      exacts [h₁ h', h' hxL]
    · have := K.snd_le hxS (Ioc_subset_Icc_self hw)
      rw [show K.curve x w = f w from rfl, e] at this
      simp only [slide] at this
      linarith [hw'.1]
    · rcases K.meet' hyS hz hw (Or.inr hyL) hw' e with ⟨h', -⟩ | ⟨h', -⟩
      exacts [h₂ h', h' hyL]
    · have := K.snd_le hyS (Ioc_subset_Icc_self hw)
      rw [e] at this
      simp only [slide] at this
      linarith [hw'.1]
    · have := (arch_mem_strip hab.le h hv).2.1
      rw [e] at this
      exact not_lt.2 (K.snd_le hz hw') this
    · have := (arch_mem_strip hab.le h hv).1
      rw [e] at this
      simp only [slide, sub_self, zero_mul, add_zero, mem_Icc] at this
      have hzAB : z ∈ A ++ B := by
        have := (hL z).1 hzL
        tauto
      rcases (hABL z hzAB).2 with h' | h' <;> linarith
  -- the ends of the new arc are not interior points of another one
  have missEnd : ∀ z : Fin D.numCrossings × Fin 4, z.1 ∈ S → z ≠ x → z ≠ y →
      ∀ w : Fin D.numCrossings × Fin 4, w ∈ L → ∀ t ∈ Ioo (0 : ℝ) 1,
      K.raisedCurve K.pos z t ≠ K.curve w 0 ∨ w ≠ x ∧ w ≠ y := by
    intro z hz h₁ h₂ w hw t ht
    by_cases hwxy : w ≠ x ∧ w ≠ y
    · exact Or.inr hwxy
    refine Or.inl fun e => ?_
    have hw0 : K.curve w 0 = K.raisedCurve K.pos w 0 := by
      rw [K.curve_zero (K.fst_mem w hw), K.raisedCurve_zero K.pos (K.fst_mem w hw)]
    rw [hw0] at e
    rcases K.meet_raisedCurve K.pos K.pairwise hz (K.fst_mem w hw) ht (by simp) e with
      ⟨h', -⟩ | ⟨hzL, h', -⟩
    · exact hwxy (h' ▸ ⟨h₁, h₂⟩)
    · exact (K.closed z hz hzL).2.1 (h' ▸ hw)
  refine ⟨⟨K.point, K.rot, h + 1, K.pos, γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, K.point_injOn, ?_⟩,
    rfl, rfl, rfl, γx, γz⟩
  · exact List.pairwise_append.2 ⟨hpA.1, hpy.2,
      fun u hu v hv => hpA.2.2 u hu v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))⟩
  · exact fun z hz => K.fst_mem z (hABL z hz).1
  · intro z hz
    by_cases h₁ : z = x
    · rw [h₁, γx]; exact harcs
    by_cases h₂ : z = y
    · rw [h₂, γy]; exact harcs.comp (contDiff_const.sub contDiff_id)
    rw [γz z h₁ h₂]
    exact K.smooth_raisedCurve _ hz
  · intro z hz
    by_cases h₁ : z = x
    · rw [h₁, γx]
      filter_upwards [K.germ x hxS, joined_eventually_zero (f := inner) (g := g),
        joined_eventually_zero (f := f) (g := arch a b h)] with t e₁ e₂ e₃
      exact e₂.trans (e₃.trans e₁)
    by_cases h₂ : z = y
    · rw [h₂, γy]
      filter_upwards [K.germ y hyS,
        hrev.eventually (joined_eventually_one (f := inner) (g := g))] with t e₁ e₂
      rw [show arc (1 - t) = g (1 - t) from e₂, hgdef]
      simpa using e₁
    rw [γz z h₁ h₂]
    exact K.raisedCurve_eventually_zero _ hz
  · intro z hz t ht
    by_cases h₁ : z = x
    · rw [h₁, γx]; exact harc' t ht
    by_cases h₂ : z = y
    · rw [h₂, γy, deriv_comp_const_sub, neg_ne_zero]
      exact harc' _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [γz z h₁ h₂]
    exact K.deriv_raisedCurve_ne_zero _ hz ht
  · intro z hz t ht
    have low : ∀ s ∈ Icc (0 : ℝ) 1, (arc s).2 < h + 1 := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · rw [harc0]; linarith [K.snd_le hxS hs]
      rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · rw [harc1]; linarith [K.snd_le hyS (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)]
      rcases harcv s ⟨hs0, hs1⟩ with ⟨w, hw, e⟩ | ⟨w, hw, e⟩ | ⟨v, hv, e⟩ <;> rw [e]
      · linarith [K.snd_le hxS (Ioc_subset_Icc_self hw)]
      · linarith [K.snd_le hyS (Ioc_subset_Icc_self hw)]
      · exact (arch_mem_strip hab.le h hv).2.2
    by_cases h₁ : z = x
    · rw [h₁, γx]; exact low t (Ico_subset_Icc_self ht)
    by_cases h₂ : z = y
    · rw [h₂, γy]; exact low _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [γz z h₁ h₂]
    exact K.below_raisedCurve _ hz ht
  · intro z hz
    rw [γz z (hAB z hz).1 (hAB z hz).2]
    exact K.raisedCurve_eventually_one _ (hABL z hz).1
  · intro z hz hzL
    by_cases h₁ : z = x
    · subst h₁
      exact ⟨hyS, fun e => (hAB y e).2 rfl, fun t => by rw [← hy, γx, γy]⟩
    by_cases h₂ : z = y
    · subst h₂
      have : D.edge y = x := by rw [hy, D.edge_edge]
      refine ⟨this ▸ hxS, fun e => (hAB _ e).1 this, fun t => ?_⟩
      rw [this, γx, γy]
      simp
    obtain ⟨e₁, e₂, e₃⟩ := K.closed z hz (hclosed z h₁ h₂ hz hzL)
    have hne : D.edge z ≠ x ∧ D.edge z ≠ y :=
      ⟨fun e => e₂ (by rw [e]; exact hxL), fun e => e₂ (by rw [e]; exact hyL)⟩
    refine ⟨e₁, fun e => e₂ (hABL _ e).1, fun t => ?_⟩
    rw [γz z h₁ h₂, γz _ hne.1 hne.2, K.raisedCurve_of_notMem _ (hclosed z h₁ h₂ hz hzL),
      K.raisedCurve_of_notMem _ e₂]
    exact e₃ t
  · intro p q hp hq t ht u hu e
    have hyx : D.edge y = x := by rw [hy, D.edge_edge]
    have hxn : x ∉ A ++ B := fun h => (hAB x h).1 rfl
    have hyn : y ∉ A ++ B := fun h => (hAB y h).2 rfl
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have endcase : ∀ z : Fin D.numCrossings × Fin 4, z.1 ∈ S → z ≠ x → z ≠ y →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, K.raisedCurve K.pos z r ≠ arc s := by
      intro z hz h₁ h₂ s hs r hr e
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · rw [harc0] at e
        rcases missEnd z hz h₁ h₂ x hxL r hr with h' | h'
        exacts [h' e, h'.1 rfl]
      rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · rw [harc1] at e
        rcases missEnd z hz h₁ h₂ y hyL r hr with h' | h'
        exacts [h' e, h'.2 rfl]
      exact miss z hz h₁ h₂ r (Ioo_subset_Icc_self hr) s ⟨hs0, hs1⟩ e.symm
    by_cases p₁ : p = x
    · subst p
      rw [γx] at e
      by_cases q₁ : q = x
      · subst q
        rw [γx] at e
        exact Or.inl ⟨rfl, hinj t ht u hu e⟩
      by_cases q₂ : q = y
      · subst q
        rw [γy] at e
        exact Or.inr ⟨hxn, hy, by linarith [hinj t ht _ hu' e]⟩
      rw [γz q q₁ q₂] at e
      exact absurd e (miss q hq q₁ q₂ u hu t ht)
    by_cases p₂ : p = y
    · subst p
      rw [γy] at e
      by_cases q₁ : q = x
      · subst q
        rw [γx] at e
        exact Or.inr ⟨hyn, hyx.symm, hinj _ ht' u hu e⟩
      by_cases q₂ : q = y
      · subst q
        rw [γy] at e
        exact Or.inl ⟨rfl, by linarith [hinj _ ht' _ hu' e]⟩
      rw [γz q q₁ q₂] at e
      exact absurd e (miss q hq q₁ q₂ u hu _ ht')
    rw [γz p p₁ p₂] at e
    by_cases q₁ : q = x
    · subst q
      rw [γx] at e
      exact absurd e (endcase p hp p₁ p₂ u hu t ht)
    by_cases q₂ : q = y
    · subst q
      rw [γy] at e
      exact absurd e (endcase p hp p₁ p₂ _ hu' t ht)
    rw [γz q q₁ q₂] at e
    rcases K.meet_raisedCurve K.pos K.pairwise hp hq ht hu e with h' | ⟨h₁, h₂, h₃⟩
    · exact Or.inl h'
    · exact Or.inr ⟨fun h' => h₁ (hABL p h').1, h₂, h₃⟩

/-- A sketch without open slots turned half round, with `C` the sum of old and new ordinates. -/
def halfTurn (K : D.Sketch S []) (C H : ℝ)
    (hH : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ S → ∀ t ∈ Icc (0 : ℝ) 1,
      C - H < (K.curve x t).2) : D.Sketch S [] where
  point c := halfTurned C (K.point c)
  rot c := K.rot c + 2
  height := H
  pos := K.pos
  curve x t := halfTurned C (K.curve x t)
  pairwise := List.Pairwise.nil
  fst_mem := by simp
  smooth x hx := contDiff_halfTurned_comp C (K.smooth x hx)
  germ x hx := by
    simpa only [add_assoc] using halfTurned_eventually_zero C (K.germ x hx)
  deriv_ne_zero x hx t ht :=
    deriv_halfTurned_comp_ne_zero C (K.smooth x hx) (K.deriv_ne_zero x hx t ht)
  below x hx t ht := by
    have := hH x hx t (Ico_subset_Icc_self ht)
    simp only [halfTurned]
    linarith
  top := by simp
  closed x hx hxL := by
    obtain ⟨h₁, h₂, h₃⟩ := K.closed x hx hxL
    exact ⟨h₁, h₂, fun t => by simp only [h₃ t]⟩
  point_injOn := fun _ hc _ hd e => K.point_injOn hc hd (halfTurned_injective C e)
  meet x y hx hy t ht u hu e := K.meet x y hx hy t ht u hu (halfTurned_injective C e)

end Sketch

/-- A peeled code has a sketch. -/
theorem IsPeeled.exists_sketch {S : Finset (Fin D.numCrossings)}
    {L : List (Fin D.numCrossings × Fin 4)} (h : D.IsPeeled S L) : Nonempty (D.Sketch S L) := by
  induction h with
  | nil =>
    exact ⟨⟨fun _ => 0, fun _ => 0, 0, fun _ => 0, fun _ _ => 0, List.Pairwise.nil, by simp,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  | born A B c k _ hc ih =>
    obtain ⟨K⟩ := ih
    have hn : (A ++ B).Nodup := K.pairwise.imp fun h e => h.ne (congrArg K.pos e)
    classical
    let p : Fin D.numCrossings × Fin 4 → ℝ := fun z =>
      if z ∈ A then (A.idxOf z : ℝ) - A.length - 4 else (B.idxOf z : ℝ) + 5
    have hA : ∀ a ∈ A, p a < -3 := fun a ha => by
      have : (A.idxOf a : ℝ) < A.length := by exact_mod_cast List.idxOf_lt_length_iff.2 ha
      simp only [p, if_pos ha]
      linarith
    have hB : ∀ b ∈ B, 3 < p b := fun b hb => by
      have hbA : b ∉ A := fun ha => (List.nodup_append.1 hn).2.2 b ha b hb rfl
      simp only [p, if_neg hbA]
      linarith [(Nat.cast_nonneg (B.idxOf b) : (0 : ℝ) ≤ _)]
    have hsort : ∀ l : List (Fin D.numCrossings × Fin 4), l.Nodup →
        l.Pairwise fun a b => (l.idxOf a : ℝ) < l.idxOf b := by
      intro l hl
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [hl.idxOf_getElem, hl.idxOf_getElem]
      exact_mod_cast hij
    have hp : (A ++ B).Pairwise fun a b => p a < p b := by
      obtain ⟨hnA, hnB, hd⟩ := List.nodup_append.1 hn
      refine List.pairwise_append.2 ⟨(hsort A hnA).imp_of_mem fun {a b} ha hb h => ?_,
        (hsort B hnB).imp_of_mem fun {a b} ha hb h => ?_,
        fun a ha b hb => by linarith [hA a ha, hB b hb]⟩
      · simp only [p, if_pos ha, if_pos hb]; linarith
      · simp only [p, if_neg fun h => hd a h a ha rfl, if_neg fun h => hd b h b hb rfl]
        linarith
    exact (K.relayout p hp).exists_born hA hB hc k
  | cap A B x _ ih =>
    obtain ⟨K⟩ := ih
    exact ⟨K.exists_cap.choose⟩

end Canon.UnorientedDiagram
