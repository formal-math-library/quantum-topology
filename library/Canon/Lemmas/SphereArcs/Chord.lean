/-
Chords of closed sets of the two-sphere.
-/
import Canon.Lemmas.SphereArcs.Separation

/-!
# Chords across the regions of a closed set of the sphere

An arc of the two-sphere that meets a closed set only in its two ends lies in one region of the
set and cuts it into at most two, each with the whole arc in its closure. The region stays
connected if the ends lie in separated parts of the set, and it splits if a connected part of the
set joins them.

## Main results

* `SphereArcs.exists_chord_sides`: the two sides of a chord.
* `SphereArcs.IsChord.joined_of_separated`: a chord between separated parts separates nothing.
* `SphereArcs.IsChord.sides_ne`: a chord with joined ends separates its two sides.
-/

noncomputable section

open Set Metric Function
open scoped Topology

namespace SphereArcs

attribute [local instance] locallyConnectedSpace_S2 preconnectedSpace_S2

section Components

variable {X : Type*} [TopologicalSpace X]

/-- A component of the complement of a set is not separated from it in a connected space. -/
theorem exists_mem_closure_connectedComponentIn_compl [PreconnectedSpace X]
    [LocallyConnectedSpace X]
    {V : Set X} (hV : V.Nonempty) {x : X} (hx : x ∈ Vᶜ) :
    ∃ z, z ∈ closure (connectedComponentIn Vᶜ x) ∧ z ∈ V ∨
      z ∈ connectedComponentIn Vᶜ x ∧ z ∈ closure V := by
  by_contra hne
  push Not at hne
  set C := connectedComponentIn Vᶜ x
  have hC : C ⊆ (closure V)ᶜ := fun z hz => (hne z).2 hz
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have ho : IsOpen C := by
    have e : connectedComponentIn (closure V)ᶜ x = C :=
      ((connectedComponentIn_mono x (compl_subset_compl.2 subset_closure)).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hC))
    exact e ▸ isClosed_closure.isOpen_compl.connectedComponentIn
  have hc : IsClosed C := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hxC) fun z hz => (hne z).1 hz)
  obtain ⟨v, hv⟩ := hV
  have : v ∈ C := by rw [IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, hxC⟩]; exact mem_univ v
  exact connectedComponentIn_subset _ _ this hv

/-- A connected set with a component of its complement is connected. -/
theorem isPreconnected_union_connectedComponentIn_compl [PreconnectedSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsPreconnected V) (x : X) :
    IsPreconnected (V ∪ connectedComponentIn Vᶜ x) := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [empty_union]
    exact isPreconnected_connectedComponentIn
  by_cases hx : x ∈ Vᶜ
  swap
  · rwa [connectedComponentIn_eq_empty hx, union_empty]
  obtain ⟨z, ⟨hzC, hzV⟩ | ⟨hzC, hzV⟩⟩ := exists_mem_closure_connectedComponentIn_compl hne hx
  · have h : IsPreconnected (insert z (connectedComponentIn Vᶜ x)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hzC subset_closure)
    have := hV.union z hzV (mem_insert z _) h
    rwa [union_insert, insert_eq_of_mem (mem_union_left _ hzV)] at this
  · have h : IsPreconnected (insert z V) :=
      hV.subset_closure (subset_insert _ _) (insert_subset hzV subset_closure)
    have := h.union z (mem_insert z _) hzC isPreconnected_connectedComponentIn
    rwa [insert_union, insert_eq_of_mem (mem_union_right _ hzC)] at this

/-- The complement of a component of the complement of a connected set is connected. -/
theorem isPreconnected_compl_connectedComponentIn_compl [PreconnectedSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsPreconnected V) (hne : V.Nonempty) (x : X) :
    IsPreconnected (connectedComponentIn Vᶜ x)ᶜ := by
  obtain ⟨v, hv⟩ := hne
  refine isPreconnected_of_forall v fun y hy => ⟨V ∪ connectedComponentIn Vᶜ y,
    union_subset (fun z hz hzC => connectedComponentIn_subset _ _ hzC hz) fun z hz hzC =>
      hy ?_, Or.inl hv, ?_, isPreconnected_union_connectedComponentIn_compl hV y⟩
  · rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)
  · by_cases h : y ∈ V
    exacts [Or.inl h, Or.inr (mem_connectedComponentIn h)]

end Components

variable {c : ℝ → S2}

/-- A chord of a closed set: an arc that meets it only in its two ends. -/
structure IsChord (X : Set S2) (c : ℝ → S2) : Prop where
  isClosed : IsClosed X
  continuousOn : ContinuousOn c (Icc 0 1)
  injOn : InjOn c (Icc 0 1)
  left_mem : c 0 ∈ X
  right_mem : c 1 ∈ X
  notMem : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∉ X

variable {X : Set S2}

/-- A chord is closed. -/
theorem IsChord.isClosed_image (h : IsChord X c) : IsClosed (c '' Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn h.continuousOn).isClosed

/-- A closed set with a chord of it is closed. -/
theorem IsChord.isClosed_union (h : IsChord X c) : IsClosed (X ∪ c '' Icc 0 1) :=
  h.isClosed.union h.isClosed_image

/-- The region that holds a chord. -/
def chordRegion (X : Set S2) (c : ℝ → S2) : Set S2 :=
  connectedComponentIn Xᶜ (c (1 / 2))

/-- The inner points of a chord lie in its region. -/
theorem IsChord.apply_mem_chordRegion (h : IsChord X c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    c t ∈ chordRegion X c :=
  (isPreconnected_Ioo.image _ (h.continuousOn.mono Ioo_subset_Icc_self)).subset_connectedComponentIn
    (mem_image_of_mem c (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))
    (fun _ ⟨s, hs, e⟩ => e ▸ h.notMem s hs) (mem_image_of_mem c ht)

/-- Round an inner point of a chord the complement has two halves, each with the nearby points of
the chord in its closure. -/
theorem IsChord.exists_halves (h : IsChord X c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (P Q : Set S2) (δ : ℝ), 0 < δ ∧ IsPreconnected P ∧ IsPreconnected Q ∧ P.Nonempty ∧
      P ⊆ chordRegion X c \ c '' Icc 0 1 ∧ Q ⊆ chordRegion X c \ c '' Icc 0 1 ∧
      (∀ s ∈ Ioo (t - δ) (t + δ), c s ∈ closure P ∧ c s ∈ closure Q) ∧
      P ∪ Q ∪ c '' Icc 0 1 ∈ 𝓝 (c t) := by
  obtain ⟨g, s₀, s₁, -, hgc, hgi, hgo, hg0, hg1, himg⟩ := exists_straighten h.continuousOn h.injOn
  set L := c '' Icc 0 1 with hLdef
  have hL : ∀ z : ℂ, g z ∈ L ↔ ∃ u ∈ Icc s₀ s₁, (u : ℂ) = z := fun z => by
    rw [← himg, image_image]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, hgi e⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, congrArg g e⟩⟩
  have hti := Ioo_subset_Icc_self ht
  obtain ⟨x₀, hx₀mem, hx₀⟩ : ∃ u ∈ Icc s₀ s₁, g (u : ℂ) = c t := by
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ :
        c t ∈ g '' ((fun u : ℝ => (u : ℂ)) '' Icc s₀ s₁) := himg ▸ mem_image_of_mem c hti
    exact ⟨u, hu, e⟩
  have hx₀' : x₀ ∈ Ioo s₀ s₁ := by
    refine ⟨hx₀mem.1.lt_of_ne fun e => ht.1.ne ?_, hx₀mem.2.lt_of_ne fun e => ht.2.ne' ?_⟩
    · exact h.injOn (left_mem_Icc.2 zero_le_one) hti (by rw [← hg0, e, hx₀])
    · exact h.injOn (right_mem_Icc.2 zero_le_one) hti (by rw [← hg1, ← e, hx₀])
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.1 <| Filter.inter_mem
    ((h.isClosed.isOpen_compl.preimage hgc).mem_nhds
      (show g x₀ ∈ Xᶜ by rw [hx₀]; exact h.notMem t ht))
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (show (x₀ : ℂ).re ∈ Ioo s₀ s₁ from hx₀'))
  have hline : ∀ z ∈ ball (x₀ : ℂ) r, g z ∈ L ↔ z.im = 0 := fun z hz => by
    rw [hL]
    exact ⟨fun ⟨u, _, e⟩ => by rw [← e, Complex.ofReal_im],
      fun him => ⟨z.re, Ioo_subset_Icc_self (hrF hz).2, Complex.ext rfl (by simp [him])⟩⟩
  have hhalf : ∀ σ : ℝ, σ ≠ 0 →
      g '' (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < σ * z.im}) ⊆ chordRegion X c \ L := by
    rintro σ hσ _ ⟨z, ⟨hz, hzσ⟩, rfl⟩
    refine ⟨?_, fun hm => by simp [(hline z hz).1 hm] at hzσ⟩
    have hball : g '' ball (x₀ : ℂ) r ⊆ Xᶜ := fun x ⟨w, hw, e⟩ => e ▸ (hrF hw).1
    have := ((convex_ball _ _).isPreconnected.image g hgc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem g (mem_ball_self hr)) hball (mem_image_of_mem g hz)
    rw [hx₀, ← connectedComponentIn_eq (h.apply_mem_chordRegion ht)] at this
    exact this
  have hconv : ∀ σ : ℝ, IsPreconnected (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < σ * z.im}) := fun σ =>
    ((convex_ball _ _).inter (convex_halfSpace_gt (f := fun z : ℂ => σ * z.im)
      ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩ 0)).isPreconnected
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ s ∈ Ioo (t - δ) (t + δ),
      s ∈ Icc (0 : ℝ) 1 ∧ c s ∈ g '' ball (x₀ : ℂ) r := by
    have hN : g '' ball (x₀ : ℂ) r ∈ 𝓝 (c t) :=
      hx₀ ▸ (hgo _ isOpen_ball).mem_nhds (mem_image_of_mem g (mem_ball_self hr))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Icc_mem_nhds ht.1 ht.2)
      ((h.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds hN))
    exact ⟨δ, hδ, fun s hs => hδ' (Real.ball_eq_Ioo t δ ▸ hs)⟩
  refine ⟨g '' (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < (1 : ℝ) * z.im}),
    g '' (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < (-1 : ℝ) * z.im}), δ, hδ,
    (hconv 1).image g hgc.continuousOn, (hconv (-1)).image g hgc.continuousOn,
    ⟨_, mem_image_of_mem g (show (x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I ∈
        ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < (1 : ℝ) * z.im} from
      ⟨by simp [dist_eq_norm, abs_of_pos hr]; linarith, by simp; linarith⟩)⟩,
    hhalf 1 one_ne_zero, hhalf (-1) (by norm_num), fun s hs => ?_, ?_⟩
  · obtain ⟨hs1, z, hz, e⟩ := hδr s hs
    have him : z.im = 0 := (hline z hz).1 (e ▸ mem_image_of_mem c hs1)
    have key : ∀ σ : ℝ, σ ≠ 0 →
        z ∈ closure (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < σ * z.im}) := fun σ hσ => by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨η, hη, hη'⟩ := Metric.isOpen_iff.1 isOpen_ball _ hz
      set m := min (ε / 2) (η / 2)
      have hm : 0 < m := lt_min (by positivity) (by positivity)
      set w : ℂ := z + ((σ / |σ| * m : ℝ) : ℂ) * Complex.I
      have hd : dist w z = m := by
        simp [w, dist_eq_norm, abs_abs, div_self (abs_ne_zero.2 hσ), abs_of_pos hm]
      refine ⟨w, ⟨hη' (mem_ball.2 (by rw [hd]; linarith [min_le_right (ε / 2) (η / 2)])), ?_⟩, ?_⟩
      · simp only [mem_ofPred_eq, w, Complex.add_im, him, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          zero_add, add_zero]
        rw [show σ * (σ / |σ| * m) = σ * σ / |σ| * m by ring]
        have := mul_self_pos.2 hσ
        positivity
      · rw [dist_comm, hd]; linarith [min_le_left (ε / 2) (η / 2)]
    rw [← e]
    exact ⟨image_closure_subset_closure_image hgc (mem_image_of_mem g (key 1 one_ne_zero)),
      image_closure_subset_closure_image hgc (mem_image_of_mem g (key (-1) (by norm_num)))⟩
  · refine Filter.mem_of_superset (hx₀ ▸ (hgo _ isOpen_ball).mem_nhds
      (mem_image_of_mem g (mem_ball_self hr))) ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · exact Or.inl (Or.inr ⟨z, ⟨hz, by simp [hi]⟩, rfl⟩)
    · exact Or.inr ((hline z hz).2 hi)
    · exact Or.inl (Or.inl ⟨z, ⟨hz, by simp [hi]⟩, rfl⟩)

/-- Every piece of the region of a chord off it has the whole chord in its closure. -/
theorem IsChord.apply_mem_closure (h : IsChord X c) {x : S2}
    (hx : x ∈ chordRegion X c \ c '' Icc 0 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    c t ∈ closure (connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ x) := by
  set L := c '' Icc 0 1
  set U := connectedComponentIn (X ∪ L)ᶜ x
  have hx' : x ∈ (X ∪ L)ᶜ := fun h' =>
    h'.elim (fun hX => connectedComponentIn_subset _ _ hx.1 hX) hx.2
  have hUR : U ⊆ chordRegion X c := by
    rw [chordRegion, connectedComponentIn_eq hx.1]
    exact connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left)
  set T := {s | s ∈ Ioo (0 : ℝ) 1 ∧ c s ∈ closure U}
  obtain ⟨s, hs⟩ : T.Nonempty := by
    by_contra hT
    have hsub : chordRegion X c ⊆ U := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        h.isClosed_union.isOpen_compl.connectedComponentIn
        ⟨x, hx.1, mem_connectedComponentIn hx'⟩ fun y ⟨hy, hyR⟩ => ?_
      refine closure_connectedComponentIn_inter_subset h.isClosed_union.isOpen_compl x
        ⟨hy, fun h' => ?_⟩
      rcases h' with h' | ⟨s, hs, rfl⟩
      · exact connectedComponentIn_subset _ _ hyR h'
      · rcases eq_or_lt_of_le hs.1 with rfl | h0
        · exact connectedComponentIn_subset _ _ hyR h.left_mem
        rcases eq_or_lt_of_le hs.2 with rfl | h1
        · exact connectedComponentIn_subset _ _ hyR h.right_mem
        exact hT ⟨s, ⟨h0, h1⟩, hy⟩
    exact connectedComponentIn_subset _ _ (hsub (h.apply_mem_chordRegion
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)))
      (Or.inr ⟨1 / 2, by norm_num, rfl⟩)
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ closure U →
      ∃ δ > 0, ∀ s' ∈ Ioo (s - δ) (s + δ), c s' ∈ closure U := fun s hs hsU => by
    obtain ⟨P, Q, δ, hδ, hP, hQ, -, hPR, hQR, hcl, hN⟩ := h.exists_halves hs
    obtain ⟨y, hyN, hyU⟩ := mem_closure_iff_nhds.1 hsU _ hN
    have hoff : ∀ {S : Set S2}, S ⊆ chordRegion X c \ L → S ⊆ (X ∪ L)ᶜ := fun hS z hz h' =>
      h'.elim (fun hX => connectedComponentIn_subset _ _ (hS hz).1 hX) (hS hz).2
    rcases hyN with (hyP | hyQ) | hyL
    · refine ⟨δ, hδ, fun s' hs' => closure_mono ?_ (hcl s' hs').1⟩
      show P ⊆ connectedComponentIn (X ∪ L)ᶜ x
      rw [connectedComponentIn_eq hyU]
      exact hP.subset_connectedComponentIn hyP (hoff hPR)
    · refine ⟨δ, hδ, fun s' hs' => closure_mono ?_ (hcl s' hs').2⟩
      show Q ⊆ connectedComponentIn (X ∪ L)ᶜ x
      rw [connectedComponentIn_eq hyU]
      exact hQ.subset_connectedComponentIn hyQ (hoff hQR)
    · exact absurd (connectedComponentIn_subset _ _ hyU) fun h' => h' (Or.inr hyL)
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨δ, hδ, hd⟩ := key s hs.1 hs.2
    filter_upwards [Ioo_mem_nhds hs.1.1 hs.1.2,
      Ioo_mem_nhds (sub_lt_self s hδ) (lt_add_of_pos_right s hδ)] with s' h1 h2
    exact ⟨h1, hd s' h2⟩
  have hall : Ioo (0 : ℝ) 1 ⊆ T := isPreconnected_Ioo.subset_of_closure_inter_subset hTo
    ⟨s, hs.1, hs⟩ fun (s : ℝ) ⟨hsT, hs'⟩ => ⟨hs', by
      have hw : ContinuousWithinAt c T s :=
        ((h.continuousOn s (Ioo_subset_Icc_self hs')).mono fun z hz => Ioo_subset_Icc_self hz.1)
      exact closure_minimal (s := c '' T) (fun w ⟨z, hz, e⟩ => e ▸ hz.2) isClosed_closure
        (hw.mem_closure_image hsT)⟩
  exact (hall ht).2

/-- A chord cuts its region into at most two parts: two points of them cover all others. -/
theorem exists_chord_sides (h : IsChord X c) :
    ∃ a ∈ chordRegion X c \ c '' Icc 0 1, ∃ b ∈ chordRegion X c \ c '' Icc 0 1,
      chordRegion X c \ c '' Icc 0 1 =
        connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ a ∪
          connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ b := by
  set L := c '' Icc 0 1
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨P, Q, δ, hδ, hP, hQ, ⟨a, ha⟩, hPR, hQR, hcl, hN⟩ := h.exists_halves hm
  obtain ⟨b, hb⟩ : Q.Nonempty := closure_nonempty_iff.1
    ⟨_, (hcl (1 / 2) ⟨by linarith, by linarith⟩).2⟩
  have hoff : ∀ {S : Set S2}, S ⊆ chordRegion X c \ L → S ⊆ (X ∪ L)ᶜ := fun hS z hz h' =>
    h'.elim (fun hX => connectedComponentIn_subset _ _ (hS hz).1 hX) (hS hz).2
  refine ⟨a, hPR ha, b, hQR hb, Subset.antisymm (fun x hx => ?_) ?_⟩
  · have hx' : x ∈ (X ∪ L)ᶜ := fun h' =>
      h'.elim (fun hX => connectedComponentIn_subset _ _ hx.1 hX) hx.2
    obtain ⟨y, hyN, hyU⟩ := mem_closure_iff_nhds.1 (h.apply_mem_closure hx hm) _ hN
    rcases hyN with (hyP | hyQ) | hyL
    · refine Or.inl ?_
      rw [connectedComponentIn_eq (hP.subset_connectedComponentIn ha (hoff hPR) hyP),
        ← connectedComponentIn_eq hyU]
      exact mem_connectedComponentIn hx'
    · refine Or.inr ?_
      rw [connectedComponentIn_eq (hQ.subset_connectedComponentIn hb (hoff hQR) hyQ),
        ← connectedComponentIn_eq hyU]
      exact mem_connectedComponentIn hx'
    · exact absurd (connectedComponentIn_subset _ _ hyU) fun h' => h' (Or.inr hyL)
  · have key : ∀ z ∈ chordRegion X c \ L,
        connectedComponentIn (X ∪ L)ᶜ z ⊆ chordRegion X c \ L := fun z hz y hy =>
      ⟨by
        rw [chordRegion, connectedComponentIn_eq hz.1]
        exact connectedComponentIn_mono z (compl_subset_compl.2 subset_union_left) hy,
        fun hyL => connectedComponentIn_subset _ _ hy (Or.inr hyL)⟩
    exact union_subset (key a (hPR ha)) (key b (hQR hb))

/-- A chord between two separated parts of a closed set separates nothing. -/
theorem IsChord.joined_of_separated (h : IsChord X c) {U W : Set S2} (hU : IsClosed U)
    (hW : IsClosed W) (hUW : Disjoint U W) (hX : X = U ∪ W) (h0 : c 0 ∈ U) (h1 : c 1 ∈ W)
    {a b : S2} (hab : a ∈ connectedComponentIn Xᶜ b) (ha : a ∉ c '' Icc 0 1)
    (hb : b ∉ c '' Icc 0 1) : a ∈ connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ b := by
  set L := c '' Icc 0 1
  have hend : ∀ {Z : Set S2}, Z ⊆ X → ∀ x ∈ Z ∩ L, x = c 0 ∨ x = c 1 := by
    rintro Z hZ x ⟨hxZ, s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | h0'
    · exact Or.inl rfl
    rcases eq_or_lt_of_le hs.2 with rfl | h1'
    · exact Or.inr rfl
    exact absurd (hZ hxZ) (h.notMem s ⟨h0', h1'⟩)
  have hUX : U ⊆ X := hX ▸ subset_union_left
  have hWX : W ⊆ X := hX ▸ subset_union_right
  have hUL : (U ∩ L).Subsingleton := fun x hx y hy => by
    have key : ∀ z ∈ U ∩ L, z = c 0 := fun z hz => (hend hUX z hz).resolve_right
      fun e => hUW.ne_of_mem hz.1 h1 e
    rw [key x hx, key y hy]
  have hWL : (W ∩ L).Subsingleton := fun x hx y hy => by
    have key : ∀ z ∈ W ∩ L, z = c 1 := fun z hz => (hend hWX z hz).resolve_left
      fun e => hUW.ne_of_mem h0 hz.1 e.symm
    rw [key x hx, key y hy]
  have hL : a ∈ connectedComponentIn Lᶜ b :=
    (isPreconnected_compl_arc h.continuousOn h.injOn).subset_connectedComponentIn hb subset_rfl ha
  have h₁ := mem_connectedComponentIn_compl_union hU h.isClosed_image hUL.isPreconnected
    (connectedComponentIn_mono b (compl_subset_compl.2 hUX) hab) hL
  have h₂ := mem_connectedComponentIn_compl_union hW (hU.union h.isClosed_image)
    (by rw [inter_union_distrib_left, inter_comm W U, disjoint_iff_inter_eq_empty.1 hUW,
          empty_union]
        exact hWL.isPreconnected)
    (connectedComponentIn_mono b (compl_subset_compl.2 hWX) hab) h₁
  rwa [show W ∪ (U ∪ L) = X ∪ L by rw [hX, union_comm U W, union_assoc]] at h₂

/-- A chord whose ends are joined inside the set separates its two sides, already from that part
of the set alone. -/
theorem IsChord.sides_ne (h : IsChord X c) {K : Set S2} (hKc : IsClosed K)
    (hK : IsPreconnected K) (hKX : K ⊆ X) (h0 : c 0 ∈ K) (h1 : c 1 ∈ K) {a b : S2}
    (ha : a ∈ chordRegion X c \ c '' Icc 0 1)
    (hab : chordRegion X c \ c '' Icc 0 1 =
      connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ a ∪
        connectedComponentIn (X ∪ c '' Icc 0 1)ᶜ b) :
    connectedComponentIn (K ∪ c '' Icc 0 1)ᶜ a ≠ connectedComponentIn (K ∪ c '' Icc 0 1)ᶜ b := by
  intro he
  set L := c '' Icc 0 1
  -- the region of the chord off the part that joins its ends
  have h' : IsChord K c := ⟨hKc, h.continuousOn, h.injOn, h0, h1,
    fun t ht hm => h.notMem t ht (hKX hm)⟩
  set R' := chordRegion K c
  have hB : IsPreconnected R'ᶜ :=
    isPreconnected_compl_connectedComponentIn_compl hK ⟨_, h0⟩ _
  have hI : L ∩ R'ᶜ = {c 0} ∪ {c 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, hs, rfl⟩, hsR⟩
      rcases eq_or_lt_of_le hs.1 with rfl | h0'
      · exact Or.inl rfl
      rcases eq_or_lt_of_le hs.2 with rfl | h1'
      · exact Or.inr rfl
      exact absurd (h'.apply_mem_chordRegion ⟨h0', h1'⟩) hsR
    · rintro x (rfl | rfl)
      · exact ⟨⟨0, by simp, rfl⟩, fun hx => connectedComponentIn_subset _ _ hx h'.left_mem⟩
      · exact ⟨⟨1, by simp, rfl⟩, fun hx => connectedComponentIn_subset _ _ hx h'.right_mem⟩
  have e : (L ∪ R'ᶜ)ᶜ = R' \ L := by
    ext x; simp [and_comm]
  have hRo : IsClosed R'ᶜ := hKc.isOpen_compl.connectedComponentIn.isClosed_compl
  have hsub : chordRegion X c ⊆ R' := connectedComponentIn_mono _ (compl_subset_compl.2 hKX)
  refine not_isPreconnected_compl_union_pair (v := a) h.isClosed_image hRo
    (isPreconnected_Icc.image _ h.continuousOn) hB
    (fun e => zero_ne_one (h.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e))
    (by rw [hI, singleton_union]) ?_ ?_
  · rintro (hL' | hR')
    exacts [ha.2 hL', hR' (hsub ha.1)]
  rw [e]
  -- every part of the larger region meets the smaller one
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨P, Q, δ, -, -, -, -, hPR, hQR, -, hN⟩ := h.exists_halves hm
  have hW : R' \ L = connectedComponentIn (K ∪ L)ᶜ a := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ⟨?_, fun hyL => ?_⟩
    · obtain ⟨z, hzN, hzU⟩ := mem_closure_iff_nhds.1 (h'.apply_mem_closure hy hm) _ hN
      have hz : z ∈ chordRegion X c \ L := by
        rcases hzN with (hz | hz) | hz
        exacts [hPR hz, hQR hz, absurd (Or.inr hz) (connectedComponentIn_subset _ _ hzU)]
      have hy' : y ∈ (K ∪ L)ᶜ := fun h'' =>
        h''.elim (fun hX => connectedComponentIn_subset _ _ hy.1 hX) hy.2
      have hza : z ∈ connectedComponentIn (K ∪ L)ᶜ a := by
        rw [hab] at hz
        have hmono : ∀ w, connectedComponentIn (X ∪ L)ᶜ w ⊆ connectedComponentIn (K ∪ L)ᶜ w :=
          fun w => connectedComponentIn_mono w (compl_subset_compl.2
            (union_subset_union_left _ hKX))
        rcases hz with hz | hz
        exacts [hmono a hz, he ▸ hmono b hz]
      rw [connectedComponentIn_eq hza, ← connectedComponentIn_eq hzU]
      exact mem_connectedComponentIn hy'
    · show y ∈ connectedComponentIn Kᶜ (c (1 / 2))
      rw [connectedComponentIn_eq (hsub ha.1)]
      exact connectedComponentIn_mono a (compl_subset_compl.2 subset_union_left) hy
    · exact connectedComponentIn_subset _ _ hy (Or.inr hyL)
  rw [hW]
  exact isPreconnected_connectedComponentIn

end SphereArcs

end
