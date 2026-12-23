/-
General position along a long arc of a simple diagram, by crosscut moves.
-/
import Canon.Lemmas.MarkedSurface.Moves.Main
import Canon.Lemmas.MarkedSurface.Moves.Swap
import Canon.Lemmas.Jordan.Ladder

/-!
# General position along a long arc

Let `γ` be an arc of a simple diagram `K`, away from the marked points, whose end points lie on
no member of a finite family `Xs` of simple diagrams.  Finitely many crosscut moves in discs near
`γ` replace `γ` by a curve that is in general position with every member of `Xs`.  The arc need
not lie in one planar chart, and `K` may run along members of `Xs`.

The tool is the *swap* (`MarkedSurface.exists_isCrosscutMove_isGeneralAt`): a crosscut move
that replaces an arc of `K` inside one planar chart by an arc in general position with the
members of `Xs`, except near its two end points, and that has a point off all members.  The
induction is written for any such move, given as the hypothesis `hswap`.

The arc `γ` is cut into pieces, each inside a planar chart.  At the first cut point a swap on a
short arc around it makes a point `s'` off all members; a second swap replaces the arc from the
first end point to `s'`, which lies in the first chart and has end points off all members, so
that nothing bad is left on it; the rest, from `s'` to the second end point, has one piece fewer.

## Main results

* `MarkedSurface.IsCrosscutMove.mem_iff_of_notMem`: a crosscut move changes nothing off the open
  disc.
* `MarkedSurface.exists_chain_isGeneralAt_of_isArc_of`: general position along an arc by a chain
  of crosscut moves, from the swap.
* `MarkedSurface.exists_chain_isGeneralAt_of_isArc`: general position along an arc by a chain of
  crosscut moves.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Crosscut moves -/

/-- A crosscut move changes nothing outside the open disc. -/
theorem IsCrosscutMove.mem_iff_of_notMem {B C L L' : Set S} (h : IsCrosscutMove M B C L L')
    {x : S} (hx : x ∉ B \ C) : x ∈ L ↔ x ∈ L' := by
  obtain ⟨U, -, hCU, hLU⟩ := h.eqOn
  have hxU : x ∈ U := by
    refine hCU ?_
    by_cases hxB : x ∈ B
    · exact Or.inl (not_not.1 fun hxC => hx ⟨hxB, hxC⟩)
    · exact Or.inr hxB
  have h2 : x ∈ L ∩ U ↔ x ∈ L' ∩ U := by rw [hLU]
  exact ⟨fun hxL => (h2.1 ⟨hxL, hxU⟩).1, fun hxL => (h2.2 ⟨hxL, hxU⟩).1⟩

/-- After a crosscut move the new set meets the disc in an arc between the two points in which
the old set meets the boundary circle. -/
theorem IsCrosscutMove.isArc_inter_of_inter_eq {B C L L' : Set S}
    (h : IsCrosscutMove M B C L L') {c d : S} (hcd : L ∩ C = {c, d}) :
    Jordan.IsArc (L' ∩ B) c d := by
  obtain ⟨a, b, -, hab, -, harc⟩ := h.arcs
  rw [hcd] at hab
  rcases pair_eq_pair_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact harc
  · exact harc.symm

/-! ### Parameters off finitely many sets in general position -/

/-- Near a parameter `τ` of an injective path in `K` that avoids the marked points, the path does
not meet a closed set in general position with `K`, except possibly at `τ` itself. -/
theorem eventually_notMem_of_inGeneralPosition {K X : Set S} (hKX : InGeneralPosition M K X)
    (hX : IsClosed X) {f : ℝ → S} {a b τ : ℝ} (hf : ContinuousOn f (Icc a b))
    (hinj : InjOn f (Icc a b)) (hfK : f '' Icc a b ⊆ K) (hfM : ∀ t ∈ Icc a b, f t ∉ M)
    (hτ : τ ∈ Icc a b) : ∀ᶠ t in 𝓝[Icc a b] τ, t ≠ τ → f t ∉ X := by
  by_cases hτX : f τ ∈ X
  · obtain ⟨e, hpe, -, he₁, he₂⟩ :=
      hKX.1.1 (f τ) ⟨hfK (mem_image_of_mem f hτ), hτX⟩ (hfM τ hτ)
    rw [image_inter_source_eq_iff] at he₁ he₂
    have h1 : ∀ᶠ t in 𝓝[Icc a b] τ, f t ∈ e.source :=
      (hf τ hτ).preimage_mem_nhdsWithin (e.open_source.mem_nhds hpe)
    filter_upwards [h1, self_mem_nhdsWithin] with t hte ht hne htX
    have hτ0 : e (f τ) = 0 := Complex.ext ((he₂ _ hpe).1 hτX) ((he₁ _ hpe).1
      (hfK (mem_image_of_mem f hτ)))
    have ht0 : e (f t) = 0 := Complex.ext ((he₂ _ hte).1 htX) ((he₁ _ hte).1
      (hfK (mem_image_of_mem f ht)))
    exact hne (hinj ht hτ (e.injOn hte hpe (ht0.trans hτ0.symm)))
  · have h1 : ∀ᶠ t in 𝓝[Icc a b] τ, f t ∈ Xᶜ :=
      (hf τ hτ).preimage_mem_nhdsWithin (hX.isOpen_compl.mem_nhds hτX)
    filter_upwards [h1] with t ht _ using ht

/-- Around an inner parameter `τ` of an injective path in `K` that avoids the marked points
there are parameters `u < τ < v`, as close to `τ` as we wish, at which the path lies on no member
of a finite family of closed sets in general position with `K`, and between which it stays in a
given neighbourhood of its point at `τ`. -/
theorem exists_lt_lt_forall_notMem {Ps : Set (Set S)} (hPs : Ps.Finite)
    (hPc : ∀ X ∈ Ps, IsClosed X) {K : Set S} (hP : ∀ X ∈ Ps, InGeneralPosition M K X)
    {f : ℝ → S} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b))
    (hfK : f '' Icc a b ⊆ K) (hfM : ∀ t ∈ Icc a b, f t ∉ M) {lo τ hi : ℝ} (hlo : a ≤ lo)
    (hloτ : lo < τ) (hτhi : τ < hi) (hhi : hi ≤ b) {O : Set S} (hO : IsOpen O)
    (hτO : f τ ∈ O) :
    ∃ u v : ℝ, lo < u ∧ u < τ ∧ τ < v ∧ v < hi ∧ (∀ X ∈ Ps, f u ∉ X) ∧ (∀ X ∈ Ps, f v ∉ X) ∧
      f '' Icc u v ⊆ O := by
  have hτ : τ ∈ Icc a b := ⟨hlo.trans hloτ.le, hτhi.le.trans hhi⟩
  have h1 : ∀ᶠ t in 𝓝[Icc a b] τ, ∀ X ∈ Ps, t ≠ τ → f t ∉ X :=
    (Filter.eventually_all_finite hPs).2 fun X hX =>
      eventually_notMem_of_inGeneralPosition (hP X hX) (hPc X hX) hf hinj hfK hfM hτ
  have h2 : ∀ᶠ t in 𝓝[Icc a b] τ, f t ∈ O :=
    (hf τ hτ).preimage_mem_nhdsWithin (hO.mem_nhds hτO)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
  have hmem : ∀ t : ℝ, lo ≤ t → t ≤ hi → |t - τ| < ε →
      (∀ X ∈ Ps, t ≠ τ → f t ∉ X) ∧ f t ∈ O := fun t h1 h2 h3 =>
    hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hlo.trans h1, h2.trans hhi⟩
  set r : ℝ := min (ε / 2) (min ((τ - lo) / 2) ((hi - τ) / 2)) with hr
  have hr0 : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hr1 : r ≤ ε / 2 := min_le_left _ _
  have hr2 : r ≤ (τ - lo) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ (hi - τ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hin : ∀ t ∈ Icc (τ - r) (τ + r), lo ≤ t ∧ t ≤ hi ∧ |t - τ| < ε := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2], by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]⟩
  have hu : τ - r ∈ Icc (τ - r) (τ + r) := ⟨le_rfl, by linarith⟩
  have hv : τ + r ∈ Icc (τ - r) (τ + r) := ⟨by linarith, le_rfl⟩
  refine ⟨τ - r, τ + r, by linarith, by linarith, by linarith, by linarith, fun X hX => ?_,
    fun X hX => ?_, ?_⟩
  · exact (hmem _ (hin _ hu).1 (hin _ hu).2.1 (hin _ hu).2.2).1 X hX (by linarith)
  · exact (hmem _ (hin _ hv).1 (hin _ hv).2.1 (hin _ hv).2.2).1 X hX (by linarith)
  · rintro _ ⟨t, ht, rfl⟩
    exact (hmem t (hin t ht).1 (hin t ht).2.1 (hin t ht).2.2).2

/-! ### The swap between end points off all members -/

section Swap

variable [T2Space S] {Xs Ps : Set (Set S)} {F : Set S}
  (hswap : ∀ {K : Set S}, IsSimpleDiagram M K → (∀ X ∈ Ps, InGeneralPosition M K X) →
    ∀ {V O γ : Set S}, IsOpen V → Disjoint V M →
    (∃ e : OpenPartialHomeomorph S ℂ, V ⊆ e.source) → ∀ {c d : S}, Jordan.IsArc γ c d →
    γ ⊆ K → γ ⊆ V → (∀ X ∈ Ps, c ∉ X) → (∀ X ∈ Ps, d ∉ X) → IsOpen O → c ∈ O → d ∈ O →
    ∃ B C K', IsCrosscutMove M B C K K' ∧ B ⊆ V ∧ K ∩ B = γ ∧ K ∩ C = {c, d} ∧
      (∀ X ∈ Ps, InGeneralPosition M X C) ∧ (∀ X ∈ Ps, InGeneralPosition M K' X) ∧
      (∀ X ∈ Xs, ∀ x ∈ K' ∩ B, x ∉ O → IsGeneralAt M K' X x) ∧ K' ∩ B ∩ F ⊆ O ∧
      ∃ s ∈ K' ∩ (B \ C), (∀ X ∈ Xs, s ∉ X) ∧ s ∉ F)

include hswap in
/-- A swap of an arc whose end points lie on no member of `Xs` and not in `F`: the new arc is in
general position with every member of `Xs` at each of its points, and misses `F`. -/
theorem exists_isCrosscutMove_forall_isGeneralAt_of (hXs : Xs.Finite)
    (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X) (hPs : Ps ⊆ Xs) (hF : F.Finite) {K : Set S}
    (hK : IsSimpleDiagram M K) (hP : ∀ X ∈ Ps, InGeneralPosition M K X) {V γ : Set S}
    (hV : IsOpen V) (hVM : Disjoint V M) (hchart : ∃ e : OpenPartialHomeomorph S ℂ, V ⊆ e.source)
    {c d : S} (hγ : Jordan.IsArc γ c d) (hγK : γ ⊆ K) (hγV : γ ⊆ V) (hc : ∀ X ∈ Xs, c ∉ X)
    (hcF : c ∉ F) (hd : ∀ X ∈ Xs, d ∉ X) (hdF : d ∉ F) :
    ∃ B C K', IsCrosscutMove M B C K K' ∧ B ⊆ V ∧ K ∩ B = γ ∧ K ∩ C = {c, d} ∧
      (∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ K ∩ C = ∅) ∧
      (∀ X ∈ Ps, InGeneralPosition M K' X) ∧
      (∀ X ∈ Xs, ∀ x ∈ K' ∩ B, IsGeneralAt M K' X x) ∧ Disjoint (K' ∩ B) F := by
  have hOo : IsOpen ((⋃ X ∈ Xs, X) ∪ F)ᶜ :=
    ((hXs.isClosed_biUnion fun X hX => (hXss X hX).1.isCompact.isClosed).union
      hF.isClosed).isOpen_compl
  have hmemO : ∀ x : S, (∀ X ∈ Xs, x ∉ X) → x ∉ F → x ∈ ((⋃ X ∈ Xs, X) ∪ F)ᶜ := by
    rintro x hx hxF (h | h)
    · obtain ⟨X, hX, hxX⟩ := mem_iUnion₂.1 h
      exact hx X hX hxX
    · exact hxF h
  obtain ⟨B, C, K', hmove, hBV, hKB, hKC, hXC, hK'P, hgen, hKF, -⟩ :=
    hswap hK hP hV hVM hchart hγ hγK hγV (fun X hX => hc X (hPs hX))
      (fun X hX => hd X (hPs hX)) hOo (hmemO c hc hcF) (hmemO d hd hdF)
  refine ⟨B, C, K', hmove, hBV, hKB, hKC, fun X hX => ⟨hXC X hX, ?_⟩, hK'P,
    fun X hX x hx => ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    have hy' : y ∈ K ∩ C := ⟨hy.1.2, hy.2⟩
    rw [hKC] at hy'
    rcases hy' with rfl | rfl
    · exact hc X (hPs hX) hy.1.1
    · exact hd X (hPs hX) hy.1.1
  · by_cases hxO : x ∈ ((⋃ X ∈ Xs, X) ∪ F)ᶜ
    · exact isGeneralAt_of_notMem M K' fun hxX => hxO (Or.inl (mem_iUnion₂.2 ⟨X, hX, hxX⟩))
    · exact hgen X hX x hx hxO
  · rw [disjoint_left]
    intro x hx hxF
    exact hKF ⟨hx, hxF⟩ (Or.inr hxF)

include hswap in
/-- General position along an arc that consists of an arc `α` and `N + 1` pieces of a path `f`,
where `α` and the first piece lie in one planar chart and every further piece lies in a planar
chart: induction on `N`. -/
theorem exists_chain_isGeneralAt_of_strictMono (hXs : Xs.Finite)
    (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X) (hPs : Ps ⊆ Xs) (hF : F.Finite) {U W : Set S}
    (hU : IsOpen U) (hUM : Disjoint U M) (hW : IsOpen W) {f : ℝ → S} {b : ℝ}
    (hb : ∀ X ∈ Xs, f b ∉ X) (hbF : f b ∉ F) (N : ℕ) {K : Set S} (hK : IsSimpleDiagram M K)
    (hP : ∀ X ∈ Ps, InGeneralPosition M K X) {α : Set S} {s : S} {a : ℝ} {t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = a) (htN : t (N + 1) = b) (hf : ContinuousOn f (Icc a b))
    (hinj : InjOn f (Icc a b)) (hfK : f '' Icc a b ⊆ K) (hα : Jordan.IsArc α s (f a))
    (hαK : α ⊆ K) (hαf : α ∩ f '' Icc a b = {f a}) (hUW : α ∪ f '' Icc a b ⊆ U ∩ W)
    (hs : ∀ X ∈ Xs, s ∉ X) (hsF : s ∉ F)
    (h0 : ∃ e : OpenPartialHomeomorph S ℂ, α ⊆ e.source ∧ f '' Icc (t 0) (t 1) ⊆ e.source)
    (hpiece : ∀ j ≤ N, ∃ e : OpenPartialHomeomorph S ℂ,
      f '' Icc (t j) (t (j + 1)) ⊆ e.source) :
    ∃ (n : ℕ) (κ : ℕ → Set S) (E : Set S), κ 0 = K ∧ IsClosed E ∧ E ⊆ U ∩ W ∧
      α ∪ f '' Icc a b ⊆ E ∧
      (∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ E ∧
        ∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ κ i ∩ C = ∅) ∧
      (∀ i ≤ n, ∀ X ∈ Ps, InGeneralPosition M (κ i) X) ∧ κ n \ E = K \ E ∧
      (∀ X ∈ Xs, ∀ x ∈ κ n ∩ E, IsGeneralAt M (κ n) X x) ∧ Disjoint (κ n ∩ E) F := by
  induction N generalizing K α s a t with
  | zero =>
    obtain ⟨e, hαe, hfe⟩ := h0
    have hab : a < b := by
      rw [← ht0, ← htN]
      exact ht Nat.zero_lt_one
    have hfe' : f '' Icc a b ⊆ e.source := by
      rw [← ht0, ← htN]
      exact hfe
    obtain ⟨B, C, K', hmove, hBV, hKB, hKC, hXC, hK'P, hgen, hKF⟩ :=
      exists_isCrosscutMove_forall_isGeneralAt_of hswap hXs hXss hPs hF hK hP
        (e.open_source.inter (hU.inter hW))
        (hUM.mono_left (inter_subset_right.trans inter_subset_left)) ⟨e, inter_subset_left⟩
        (hα.union (Jordan.IsArc.of_Icc hab hf hinj) hαf) (union_subset hαK hfK)
        (fun x hx => ⟨hx.elim (fun h => hαe h) fun h => hfe' h, hUW hx⟩) hs hsF hb hbF
    set κ : ℕ → Set S := fun i => if i = 0 then K else K' with hκ
    have hκ0 : κ 0 = K := if_pos rfl
    have hκ1 : κ 1 = K' := if_neg one_ne_zero
    refine ⟨1, κ, B, hκ0, hmove.isDisk.isCompact.isClosed, hBV.trans inter_subset_right, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [← hKB]
      exact inter_subset_right
    · intro i hi
      obtain rfl : i = 0 := by omega
      show ∃ B C, IsCrosscutMove M B C (κ 0) (κ 1) ∧ _
      rw [hκ0, hκ1]
      exact ⟨B, C, hmove, subset_rfl, hXC⟩
    · intro i hi X hX
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      · rw [hκ0]
        exact hP X hX
      · rw [hκ1]
        exact hK'P X hX
    · rw [hκ1]
      ext x
      exact ⟨fun hx => ⟨(hmove.mem_iff_of_notMem fun h => hx.2 h.1).2 hx.1, hx.2⟩,
        fun hx => ⟨(hmove.mem_iff_of_notMem fun h => hx.2 h.1).1 hx.1, hx.2⟩⟩
    · rw [hκ1]
      exact hgen
    · rw [hκ1]
      exact hKF
  | succ N ih =>
    obtain ⟨e₀, hαe, hfe₀⟩ := h0
    obtain ⟨e₁, hfe₁⟩ := hpiece 1 (by omega)
    have h01 : a < t 1 := ht0 ▸ ht Nat.zero_lt_one
    have h12 : t 1 < t 2 := ht (by norm_num)
    have h2b : t 2 ≤ b := by
      rw [← htN]
      exact ht.monotone (by omega)
    rw [ht0] at hfe₀
    have hab : a ≤ b := by linarith
    have hfU : ∀ τ ∈ Icc a b, f τ ∈ U ∩ W := fun τ hτ => hUW (Or.inr (mem_image_of_mem f hτ))
    have hfM : ∀ τ ∈ Icc a b, f τ ∉ M := fun τ hτ hm => disjoint_left.1 hUM (hfU τ hτ).1 hm
    have h1mem : t 1 ∈ Icc a b := ⟨h01.le, h12.le.trans h2b⟩
    -- a short arc around the first cut point, with end points off the members of `Ps`
    obtain ⟨u, v, hau, hu1, h1v, hv2, huP, hvP, huv⟩ :=
      exists_lt_lt_forall_notMem (hXs.subset hPs)
        (fun X hX => (hXss X (hPs hX)).1.isCompact.isClosed) hP hf hinj hfK hfM le_rfl h01 h12
        h2b ((e₀.open_source.inter e₁.open_source).inter (hU.inter hW))
        ⟨⟨hfe₀ (mem_image_of_mem f (right_mem_Icc.2 h01.le)),
          hfe₁ (mem_image_of_mem f (left_mem_Icc.2 h12.le))⟩, hfU _ h1mem⟩
    have huv' : u < v := hu1.trans h1v
    have hvb : v ≤ b := hv2.le.trans h2b
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau.le hvb
    -- the first swap: a point `s'` off all members
    obtain ⟨B, C, K', hmove, hBV, hKB, hKC, hXC, hK'P, -, -, s', hs', hs'X, hs'F⟩ :=
      hswap hK hP ((e₀.open_source.inter e₁.open_source).inter (hU.inter hW))
        (hUM.mono_left (inter_subset_right.trans inter_subset_left))
        ⟨e₀, inter_subset_left.trans inter_subset_left⟩
        (Jordan.IsArc.of_Icc huv' (hf.mono hsub) (hinj.mono hsub)) ((image_mono hsub).trans hfK)
        huv huP hvP isOpen_univ (mem_univ _) (mem_univ _)
    have hK' : IsSimpleDiagram M K' := hmove.isSimpleDiagram hK
    have hfB : ∀ τ ∈ Icc a b, f τ ∈ B → τ ∈ Icc u v := by
      intro τ hτ hτB
      have h1 : f τ ∈ K ∩ B := ⟨hfK (mem_image_of_mem f hτ), hτB⟩
      rw [hKB] at h1
      obtain ⟨τ', hτ', h2⟩ := h1
      rwa [← hinj (hsub hτ') hτ h2]
    have hαB : ∀ x ∈ α, x ∉ B := by
      intro x hx hxB
      have h1 : x ∈ K ∩ B := ⟨hαK hx, hxB⟩
      rw [hKB] at h1
      have h2 : x ∈ α ∩ f '' Icc a b := ⟨hx, image_mono hsub h1⟩
      rw [hαf, mem_singleton_iff] at h2
      have h3 := hfB a (left_mem_Icc.2 hab) (h2 ▸ hxB)
      linarith [h3.1]
    have huC : f u ∈ C := by
      have h1 : f u ∈ K ∩ C := by
        rw [hKC]
        exact Or.inl rfl
      exact h1.2
    have hvC : f v ∈ C := by
      have h1 : f v ∈ K ∩ C := by
        rw [hKC]
        exact Or.inr rfl
      exact h1.2
    -- the new arc in the disc, cut at `s'`
    have hγ' : Jordan.IsArc (K' ∩ B) (f u) (f v) := hmove.isArc_inter_of_inter_eq hKC
    obtain ⟨A₁, A₂, hA₁, hA₂, hA, hA12⟩ :=
      hγ'.exists_split ⟨hs'.1, hs'.2.1⟩ (fun h => hs'.2.2 (h ▸ huC)) fun h => hs'.2.2 (h ▸ hvC)
    have hA₁sub : A₁ ⊆ K' ∩ B := hA ▸ subset_union_left
    have hA₂sub : A₂ ⊆ K' ∩ B := hA ▸ subset_union_right
    have huA₂ : f u ∉ A₂ := by
      intro h
      have h1 : f u ∈ A₁ ∩ A₂ := ⟨hA₁.left_mem, h⟩
      rw [hA12, mem_singleton_iff] at h1
      exact hs'.2.2 (h1 ▸ huC)
    have hvA₁ : f v ∉ A₁ := by
      intro h
      have h1 : f v ∈ A₁ ∩ A₂ := ⟨h, hA₂.right_mem⟩
      rw [hA12, mem_singleton_iff] at h1
      exact hs'.2.2 (h1 ▸ hvC)
    -- the arc of `K'` from `s` to `s'` lies in the first chart
    have hsubu : Icc a u ⊆ Icc a b := Icc_subset_Icc le_rfl (hu1.le.trans h1mem.2)
    have harc₁ : Jordan.IsArc (α ∪ f '' Icc a u) s (f u) := by
      refine hα.union (Jordan.IsArc.of_Icc hau (hf.mono hsubu) (hinj.mono hsubu))
        (subset_antisymm ?_ ?_)
      · rw [← hαf]
        exact inter_subset_inter_right _ (image_mono hsubu)
      · rw [singleton_subset_iff]
        exact ⟨hα.right_mem, mem_image_of_mem f (left_mem_Icc.2 hau.le)⟩
    have harc₂ : Jordan.IsArc (α ∪ f '' Icc a u ∪ A₁) s s' := by
      refine harc₁.union hA₁ (subset_antisymm ?_ ?_)
      · rintro x ⟨hx | ⟨τ, hτ, rfl⟩, hxA⟩
        · exact absurd (hA₁sub hxA).2 (hαB x hx)
        · have h1 := hfB τ (hsubu hτ) (hA₁sub hxA).2
          rw [mem_singleton_iff, le_antisymm hτ.2 h1.1]
      · rw [singleton_subset_iff]
        exact ⟨Or.inr (mem_image_of_mem f (right_mem_Icc.2 hau.le)), hA₁.left_mem⟩
    have hδK' : α ∪ f '' Icc a u ∪ A₁ ⊆ K' := by
      rintro x ((hx | ⟨τ, hτ, rfl⟩) | hx)
      · exact (hmove.mem_iff_of_notMem fun h => hαB x hx h.1).1 (hαK hx)
      · refine (hmove.mem_iff_of_notMem fun h => ?_).1 (hfK (mem_image_of_mem f (hsubu hτ)))
        have h1 := hfB τ (hsubu hτ) h.1
        have hτu : τ = u := le_antisymm hτ.2 h1.1
        exact h.2 (hτu ▸ huC)
      · exact (hA₁sub hx).1
    have hδV : α ∪ f '' Icc a u ∪ A₁ ⊆ e₀.source ∩ (U ∩ W) := by
      rintro x ((hx | hx) | hx)
      · exact ⟨hαe hx, hUW (Or.inl hx)⟩
      · exact ⟨hfe₀ (image_mono (Icc_subset_Icc le_rfl hu1.le) hx),
          hUW (Or.inr (image_mono hsubu hx))⟩
      · exact ⟨(hBV (hA₁sub hx).2).1.1, (hBV (hA₁sub hx).2).2⟩
    -- the second swap: nothing bad is left between `s` and `s'`
    obtain ⟨B', C', K'', hmove', hB'V, hK'B', hK'C', hXC', hK''P, hgen', hF'⟩ :=
      exists_isCrosscutMove_forall_isGeneralAt_of hswap hXs hXss hPs hF hK' hK'P
        (e₀.open_source.inter (hU.inter hW))
        (hUM.mono_left (inter_subset_right.trans inter_subset_left)) ⟨e₀, inter_subset_left⟩
        harc₂ hδK' hδV hs hsF hs'X hs'F
    have hK'' : IsSimpleDiagram M K'' := hmove'.isSimpleDiagram hK'
    have hs'C' : s' ∈ C' := by
      have h1 : s' ∈ K' ∩ C' := by
        rw [hK'C']
        exact Or.inr rfl
      exact h1.2
    -- the rest of the arc, from `s'` to the second end point, lies on the new diagram
    have hsubv : Icc v b ⊆ Icc a b := Icc_subset_Icc (hau.le.trans huv'.le) le_rfl
    have hfvK'' : f '' Icc v b ⊆ K'' := by
      rintro _ ⟨τ, hτ, rfl⟩
      have hτK' : f τ ∈ K' := by
        refine (hmove.mem_iff_of_notMem fun h => ?_).1 (hfK (mem_image_of_mem f (hsubv hτ)))
        have h1 := hfB τ (hsubv hτ) h.1
        have hτv : τ = v := le_antisymm h1.2 hτ.1
        exact h.2 (hτv ▸ hvC)
      refine (hmove'.mem_iff_of_notMem fun h => ?_).1 hτK'
      have h1 : f τ ∈ K' ∩ B' := ⟨hτK', h.1⟩
      rw [hK'B'] at h1
      rcases h1 with (h1 | ⟨τ', hτ', h1⟩) | h1
      · have h2 : f τ ∈ α ∩ f '' Icc a b := ⟨h1, mem_image_of_mem f (hsubv hτ)⟩
        rw [hαf, mem_singleton_iff] at h2
        have h3 := hinj (hsubv hτ) (left_mem_Icc.2 hab) h2
        linarith [hτ.1]
      · have h2 := hinj (hsubu hτ') (hsubv hτ) h1
        linarith [hτ'.2, hτ.1]
      · have h2 := hfB τ (hsubv hτ) (hA₁sub h1).2
        have hτv : τ = v := le_antisymm h2.2 hτ.1
        exact hvA₁ (hτv ▸ h1)
    have hA₂K'' : A₂ ⊆ K'' := by
      intro x hx
      refine (hmove'.mem_iff_of_notMem fun h => ?_).1 (hA₂sub hx).1
      have h1 : x ∈ K' ∩ B' := ⟨(hA₂sub hx).1, h.1⟩
      rw [hK'B'] at h1
      rcases h1 with (h1 | ⟨τ', hτ', rfl⟩) | h1
      · exact hαB x h1 (hA₂sub hx).2
      · have h2 := hfB τ' (hsubu hτ') (hA₂sub hx).2
        have hτu : τ' = u := le_antisymm hτ'.2 h2.1
        exact huA₂ (hτu ▸ hx)
      · have h2 : x ∈ A₁ ∩ A₂ := ⟨h1, hx⟩
        rw [hA12, mem_singleton_iff] at h2
        exact h.2 (h2 ▸ hs'C')
    have hA₂f : A₂ ∩ f '' Icc v b = {f v} := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨hx, τ, hτ, rfl⟩
        have h1 := hfB τ (hsubv hτ) (hA₂sub hx).2
        rw [mem_singleton_iff, le_antisymm h1.2 hτ.1]
      · rw [singleton_subset_iff]
        exact ⟨hA₂.right_mem, mem_image_of_mem f (left_mem_Icc.2 hvb)⟩
    -- the partition of the rest
    set t' : ℕ → ℝ := fun j => if j = 0 then v else t (j + 1) with ht'
    have ht'0 : t' 0 = v := if_pos rfl
    have ht'succ : ∀ j, t' (j + 1) = t (j + 2) := fun j => if_neg (Nat.succ_ne_zero j)
    have ht'mono : StrictMono t' := by
      refine strictMono_nat_of_lt_succ fun j => ?_
      rcases j with _ | j
      · rw [ht'0, ht'succ]
        exact hv2
      · rw [ht'succ, ht'succ]
        exact ht (by omega)
    have hfe₁' : f '' Icc (t' 0) (t' 1) ⊆ e₁.source := by
      rw [ht'0, ht'succ]
      exact (image_mono (Icc_subset_Icc h1v.le le_rfl)).trans hfe₁
    obtain ⟨n, κ, E, hκ0, hE, hEsub, hγE, hchain, hκP, hκE, hgen, hκF⟩ :=
      ih hK'' hK''P ht'mono ht'0 ((ht'succ N).trans htN) (hf.mono hsubv) (hinj.mono hsubv)
        hfvK'' hA₂ hA₂K'' hA₂f
        (union_subset (fun x hx => (hBV (hA₂sub hx).2).2)
          fun x hx => hUW (Or.inr (image_mono hsubv hx)))
        hs'X hs'F ⟨e₁, fun x hx => (hBV (hA₂sub hx).2).1.2, hfe₁'⟩
        (by
          intro j hj
          rcases j with _ | j
          · exact ⟨e₁, hfe₁'⟩
          · rw [ht'succ, ht'succ]
            exact hpiece (j + 2) (by omega))
    -- the points of the last diagram in the first two discs
    have hxE : ∀ x, x ∉ E → (x ∈ κ n ↔ x ∈ K'') := by
      intro x hx
      have h1 : x ∈ κ n \ E ↔ x ∈ K'' \ E := by rw [hκE]
      exact ⟨fun h => (h1.1 ⟨h, hx⟩).1, fun h => (h1.2 ⟨h, hx⟩).1⟩
    have hkey : ∀ x ∈ κ n, x ∈ B ∪ B' → x ∉ E → x ∈ K'' ∩ B' := by
      intro x hx hxB hxE'
      have hxK'' : x ∈ K'' := (hxE x hxE').1 hx
      by_contra hcon
      have hxB' : x ∉ B' := fun h => hcon ⟨hxK'', h⟩
      have hxK' : x ∈ K' := (hmove'.mem_iff_of_notMem fun h => hxB' h.1).2 hxK''
      have h1 : x ∈ A₁ ∪ A₂ := by
        rw [hA]
        exact ⟨hxK', hxB.resolve_right hxB'⟩
      rcases h1 with h1 | h1
      · have h2 : x ∈ K' ∩ B' := by
          rw [hK'B']
          exact Or.inr h1
        exact hxB' h2.2
      · exact hxE' (hγE (Or.inl h1))
    set κ' : ℕ → Set S := fun i => if i = 0 then K else if i = 1 then K' else κ (i - 2) with hκ'
    have hκ'0 : κ' 0 = K := if_pos rfl
    have hκ'1 : κ' 1 = K' := by simp [hκ']
    have hκ'2 : ∀ i, κ' (i + 2) = κ i := fun i => by simp [hκ']
    refine ⟨n + 2, κ', B ∪ B' ∪ E, hκ'0,
      (hmove.isDisk.isCompact.isClosed.union hmove'.isDisk.isCompact.isClosed).union hE,
      union_subset (union_subset (hBV.trans inter_subset_right)
        (hB'V.trans inter_subset_right)) hEsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x (hx | ⟨τ, hτ, rfl⟩)
      · have h1 : x ∈ K' ∩ B' := by
          rw [hK'B']
          exact Or.inl (Or.inl hx)
        exact Or.inl (Or.inr h1.2)
      · rcases le_total τ u with h1 | h1
        · have h2 : f τ ∈ K' ∩ B' := by
            rw [hK'B']
            exact Or.inl (Or.inr (mem_image_of_mem f ⟨hτ.1, h1⟩))
          exact Or.inl (Or.inr h2.2)
        · rcases le_total τ v with h2 | h2
          · have h3 : f τ ∈ K ∩ B := by
              rw [hKB]
              exact mem_image_of_mem f ⟨h1, h2⟩
            exact Or.inl (Or.inl h3.2)
          · exact Or.inr (hγE (Or.inr (mem_image_of_mem f ⟨h2, hτ.2⟩)))
    · intro i hi
      rcases i with _ | _ | i
      · show ∃ B C, IsCrosscutMove M B C (κ' 0) (κ' 1) ∧ _
        rw [hκ'0, hκ'1]
        refine ⟨B, C, hmove, subset_union_left.trans subset_union_left,
          fun X hX => ⟨hXC X hX, eq_empty_of_forall_notMem fun y hy => ?_⟩⟩
        have hy' : y ∈ K ∩ C := ⟨hy.1.2, hy.2⟩
        rw [hKC] at hy'
        rcases hy' with rfl | rfl
        · exact huP X hX hy.1.1
        · exact hvP X hX hy.1.1
      · show ∃ B C, IsCrosscutMove M B C (κ' 1) (κ' (0 + 2)) ∧ _
        rw [hκ'1, hκ'2, hκ0]
        exact ⟨B', C', hmove', subset_union_right.trans subset_union_left, hXC'⟩
      · show ∃ B C, IsCrosscutMove M B C (κ' (i + 2)) (κ' (i + 1 + 2)) ∧ _
        rw [hκ'2, hκ'2]
        obtain ⟨B₁, C₁, h1, h2, h3⟩ := hchain i (by omega)
        exact ⟨B₁, C₁, h1, h2.trans subset_union_right, h3⟩
    · intro i hi X hX
      rcases i with _ | _ | i
      · rw [hκ'0]
        exact hP X hX
      · show InGeneralPosition M (κ' 1) X
        rw [hκ'1]
        exact hK'P X hX
      · show InGeneralPosition M (κ' (i + 2)) X
        rw [hκ'2]
        exact hκP i (by omega) X hX
    · rw [hκ'2]
      ext x
      simp only [mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨hx, ⟨hxB, hxB'⟩, hxE'⟩
        exact ⟨(hmove.mem_iff_of_notMem fun h => hxB h.1).2
          ((hmove'.mem_iff_of_notMem fun h => hxB' h.1).2 ((hxE x hxE').1 hx)),
          ⟨hxB, hxB'⟩, hxE'⟩
      · rintro ⟨hx, ⟨hxB, hxB'⟩, hxE'⟩
        exact ⟨(hxE x hxE').2 ((hmove'.mem_iff_of_notMem fun h => hxB' h.1).1
          ((hmove.mem_iff_of_notMem fun h => hxB h.1).1 hx)), ⟨hxB, hxB'⟩, hxE'⟩
    · rw [hκ'2]
      rintro X hX x ⟨hx, hxE'⟩
      by_cases hxE'' : x ∈ E
      · exact hgen X hX x ⟨hx, hxE''⟩
      · refine (hgen' X hX x (hkey x hx (hxE'.resolve_right hxE'') hxE'')).of_inter_eq_left
          hE.isOpen_compl hxE'' ?_
        ext y
        exact ⟨fun hy => ⟨(hxE y hy.2).2 hy.1, hy.2⟩, fun hy => ⟨(hxE y hy.2).1 hy.1, hy.2⟩⟩
    · rw [hκ'2, disjoint_left]
      rintro x ⟨hx, hxE'⟩ hxF
      by_cases hxE'' : x ∈ E
      · exact disjoint_left.1 hκF ⟨hx, hxE''⟩ hxF
      · exact disjoint_left.1 hF' (hkey x hx (hxE'.resolve_right hxE'') hxE'') hxF

include hswap in
/-- **General position along a long arc**, from the swap.  Let `γ` be an arc of the simple
diagram `K` inside the open set `U` without marked points, not necessarily inside one chart, its
end points off all members of the finite family `Xs` of simple diagrams and off the finite set
`F`, and `W` an open set around `γ`.  Then finitely many crosscut moves in discs inside `U ∩ W`,
with boundary circles in general position with the members of `Ps` and through no common point
with them, lead to a diagram which agrees with `K` outside a closed set `E ⊆ U ∩ W` that contains
the discs and `γ`, and which is in general position with every member of `Xs`, and off `F`, at
every point of `E`.

The hypothesis `hswap` is a statement about crosscut moves which is proved elsewhere: the swap
of an arc inside a planar chart. -/
theorem exists_chain_isGeneralAt_of_isArc_of (hXs : Xs.Finite)
    (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X) (hPs : Ps ⊆ Xs) (hF : F.Finite) {K : Set S}
    (hK : IsSimpleDiagram M K) (hP : ∀ X ∈ Ps, InGeneralPosition M K X) {U W γ : Set S}
    (hU : IsOpen U) (hUM : Disjoint U M) (hW : IsOpen W) {c d : S} (hγ : Jordan.IsArc γ c d)
    (hγK : γ ⊆ K) (hγU : γ ⊆ U) (hγW : γ ⊆ W) (hc : ∀ X ∈ Xs, c ∉ X) (hcF : c ∉ F)
    (hd : ∀ X ∈ Xs, d ∉ X) (hdF : d ∉ F) :
    ∃ (n : ℕ) (κ : ℕ → Set S) (E : Set S), κ 0 = K ∧ IsClosed E ∧ E ⊆ U ∩ W ∧ γ ⊆ E ∧
      (∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ E ∧
        ∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ κ i ∩ C = ∅) ∧
      (∀ i ≤ n, ∀ X ∈ Ps, InGeneralPosition M (κ i) X) ∧ κ n \ E = K \ E ∧
      (∀ X ∈ Xs, ∀ x ∈ κ n ∩ E, IsGeneralAt M (κ n) X x) ∧ Disjoint (κ n ∩ E) F := by
  obtain ⟨f, hf, hinj, rfl, rfl, rfl⟩ := hγ
  -- a Lebesgue number for the planar charts along the arc
  set g : ℝ → S := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict f) with hg
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.1 hf).Icc_extend'
  have hgf : ∀ τ ∈ Icc (0 : ℝ) 1, g τ = f τ := fun τ hτ => IccExtend_of_mem _ _ hτ
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ e : OpenPartialHomeomorph S ℂ, g ⁻¹' e.source := by
    intro τ hτ
    have hτM : f τ ∉ M := fun hm => disjoint_left.1 hUM (hγU (mem_image_of_mem f hτ)) hm
    rcases hK.1.unmarked (f τ) (hγK (mem_image_of_mem f hτ)) hτM with ⟨e, he, -⟩ | ⟨e, he, -⟩
    · exact mem_iUnion.2 ⟨e, by rw [mem_preimage, hgf τ hτ]; exact he⟩
    · exact mem_iUnion.2 ⟨e, by rw [mem_preimage, hgf τ hτ]; exact he⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun e : OpenPartialHomeomorph S ℂ => e.open_source.preimage hgc) hcover
  have hpc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → y < x + δ →
      ∃ e : OpenPartialHomeomorph S ℂ, f '' Icc x y ⊆ e.source := by
    intro x y hx hxy hy hyx
    obtain ⟨e, he⟩ := hleb x ⟨hx, hxy.trans hy⟩
    refine ⟨e, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    have h1 : τ ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2]
    have h2 := he h1
    rwa [mem_preimage, hgf τ ⟨hx.trans hτ.1, hτ.2.trans hy⟩] at h2
  -- the partition with mesh `h`
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  set h : ℝ := 1 / ((n : ℝ) + 2) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : ((n : ℝ) + 2) * h = 1 := by
    rw [hh]
    field_simp
  have hhδ : 2 * h < δ := by
    have h1 : h ≤ 1 / ((n : ℝ) + 1) := by
      rw [hh]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hh2 : 2 * h ≤ 1 := by nlinarith
  set t : ℕ → ℝ := fun j => ((j : ℝ) + 1) * h with ht
  have ht0 : t 0 = h := by simp [ht]
  have ht1 : t 1 = 2 * h := by
    simp only [ht, Nat.cast_one]
    ring
  have htn : t (n + 1) = 1 := by
    simp only [ht, Nat.cast_add, Nat.cast_one]
    linarith
  have htmono : StrictMono t := fun i j hij => by
    have h1 : (i : ℝ) < j := Nat.cast_lt.2 hij
    simp only [ht]
    nlinarith
  have hsub₁ : Icc 0 h ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hsub₂ : Icc h 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hh0.le le_rfl
  have hunion : f '' Icc 0 h ∪ f '' Icc h 1 = f '' Icc 0 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc hh0.le (by linarith)]
  obtain ⟨e₀, he₀⟩ := hpc 0 (2 * h) le_rfl (by linarith) hh2 (by linarith)
  obtain ⟨m, κ, E, h1, h2, h3, h4, h5⟩ :=
    exists_chain_isGeneralAt_of_strictMono hswap hXs hXss hPs hF hU hUM hW hd hdF n hK
      hP htmono ht0 htn (hf.mono hsub₂) (hinj.mono hsub₂) ((image_mono hsub₂).trans hγK)
      (Jordan.IsArc.of_Icc hh0 (hf.mono hsub₁) (hinj.mono hsub₁))
      ((image_mono hsub₁).trans hγK)
      (by rw [← hinj.image_inter hsub₁ hsub₂, Icc_inter_Icc_eq_singleton hh0.le (by linarith),
        image_singleton])
      (by
        rw [hunion]
        exact fun x hx => ⟨hγU hx, hγW hx⟩)
      hc hcF
      ⟨e₀, (image_mono (Icc_subset_Icc le_rfl (by linarith))).trans he₀, by
        rw [ht0, ht1]
        exact (image_mono (Icc_subset_Icc hh0.le le_rfl)).trans he₀⟩
      (by
        intro j hj
        have hj' : (j : ℝ) ≤ n := Nat.cast_le.2 hj
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        refine hpc (t j) (t (j + 1)) ?_ (htmono (Nat.lt_succ_self j)).le ?_ ?_
        · simp only [ht]
          positivity
        · simp only [ht, Nat.cast_add, Nat.cast_one]
          nlinarith
        · simp only [ht, Nat.cast_add, Nat.cast_one]
          linarith)
  exact ⟨m, κ, E, h1, h2, h3, hunion ▸ h4, h5⟩

end Swap

/-- **General position along a long arc.**  Let `γ` be an arc of the simple diagram `K` inside
the open set `U` without marked points, not necessarily inside one chart, its end points off all
members of the finite family `Xs` of simple diagrams and off the finite set `F`, and `W` an open
set around `γ`.  Then finitely many crosscut moves in discs inside `U ∩ W`, with boundary circles
in general position with the members of `Ps` and through no common point with them, lead to a
diagram which agrees with `K` outside a closed set `E ⊆ U ∩ W` that contains the discs and `γ`,
and which is in general position with every member of `Xs`, and off `F`, at every point of
`E`. -/
theorem exists_chain_isGeneralAt_of_isArc [T2Space S] {K : Set S} (hK : IsSimpleDiagram M K)
    {Xs Ps : Set (Set S)} (hXs : Xs.Finite) (hXss : ∀ X ∈ Xs, IsSimpleDiagram M X)
    (hPs : Ps ⊆ Xs) (hP : ∀ X ∈ Ps, InGeneralPosition M K X) {F U W γ : Set S} (hF : F.Finite)
    (hU : IsOpen U) (hUM : Disjoint U M) (hW : IsOpen W) {c d : S} (hγ : Jordan.IsArc γ c d)
    (hγK : γ ⊆ K) (hγU : γ ⊆ U) (hγW : γ ⊆ W) (hc : ∀ X ∈ Xs, c ∉ X) (hcF : c ∉ F)
    (hd : ∀ X ∈ Xs, d ∉ X) (hdF : d ∉ F) :
    ∃ (n : ℕ) (κ : ℕ → Set S) (E : Set S), κ 0 = K ∧ IsClosed E ∧ E ⊆ U ∩ W ∧ γ ⊆ E ∧
      (∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ E ∧
        ∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ κ i ∩ C = ∅) ∧
      (∀ i ≤ n, ∀ X ∈ Ps, InGeneralPosition M (κ i) X) ∧ κ n \ E = K \ E ∧
      (∀ X ∈ Xs, ∀ x ∈ κ n ∩ E, IsGeneralAt M (κ n) X x) ∧ Disjoint (κ n ∩ E) F :=
  exists_chain_isGeneralAt_of_isArc_of
    (fun hK hP _ _ _ hV hVM hchart _ _ hγ hγK hγV hc hd hO hcO hdO =>
      exists_isCrosscutMove_isGeneralAt hK hXs hXss hPs hP hF hV hVM hchart hγ hγK hγV hc hd hO
        hcO hdO)
    hXs hXss hPs hF hK hP hU hUM hW hγ hγK hγU hγW hc hcF hd hdF

end MarkedSurface
