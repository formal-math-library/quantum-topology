/-
Double covers of a complex and of its subdivisions.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover

/-!
# Double covers of subdivisions

A vertex of a subdivision is sent to a vertex of the face that carries it.  Along this map a
cocycle mod two of the complex pulls back, every cocycle of the subdivision is such a pullback up
to a coboundary, as the cover is trivial over each face, and the cover of the pullback maps
piecewise linearly onto the cover of the cocycle, one to one over the space.

## Main results

* `NormalSurfaces.Haken.exists_pullback_eq`: cocycles of a subdivision are pullbacks.
* `NormalSurfaces.Haken.exists_coverMap`: the covers are piecewise linearly one to one.
-/

open Set Geometry
open Canon Canon.DoubleCover

noncomputable section

namespace NormalSurfaces.Haken

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K K' : SimplicialComplex ℝ E} {t : Finset E} {u : E}

open Classical in
/-- A vertex of the open face that holds a point. -/
def anchor (K : SimplicialComplex ℝ E) (u : E) : E :=
  if h : ∃ v, 0 < bary K v u then h.choose else u

/-- The anchor lies in every face that holds the point. -/
theorem anchor_mem (ht : t ∈ K.faces) (hu : u ∈ convexHull ℝ (t : Set E)) : anchor K u ∈ t := by
  obtain ⟨h0, hoff, h1, -⟩ := bary_spec ht hu
  have h : ∃ v, 0 < bary K v u := by
    by_contra hn
    push Not at hn
    rw [Finset.sum_eq_zero fun v _ => le_antisymm (hn v) (h0 v)] at h1
    exact zero_ne_one h1
  rw [anchor, dif_pos h]
  by_contra hv
  exact (h.choose_spec).ne' (hoff _ hv)

/-- The pullback of an edge function along the anchors. -/
def pullback (K : SimplicialComplex ℝ E) (c : E → E → ZMod 2) (u v : E) : ZMod 2 :=
  c (anchor K u) (anchor K v)

/-- The vertices of a face of a subdivision lie in one face of the complex. -/
theorem exists_carrier (hsub : IsSubdivision K' K) {s : Finset E} (hs : s ∈ K'.faces) :
    ∃ t ∈ K.faces, ∀ u ∈ s, u ∈ convexHull ℝ (t : Set E) :=
  (hsub.exists_face s hs).imp fun _ h => ⟨h.1, fun _ hu => h.2 (Finset.mem_coe.2 hu)⟩

/-- The pullback of a cocycle is a cocycle. -/
theorem isEdgeCocycle_pullback (hsub : IsSubdivision K' K) {c : E → E → ZMod 2}
    (hc : IsEdgeCocycle K c) : IsEdgeCocycle K' (pullback K c) := by
  intro s hs x hx y hy z hz
  obtain ⟨t, ht, hst⟩ := exists_carrier hsub hs
  exact hc t ht _ (anchor_mem ht (hst x hx)) _ (anchor_mem ht (hst y hy)) _
    (anchor_mem ht (hst z hz))

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The deck change keeps the cover. -/
private theorem deck_mem_space {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) {V : Finset E}
    (hV : ∀ s ∈ K.faces, s ⊆ V) {z : E × (V × ZMod 2 → ℝ)} (hz : z ∈ (complex V hc hV).space) :
    deck V z ∈ (complex V hc hV).space := by
  obtain ⟨s, hs, v, hv, i, w, h0, h1, -, rfl⟩ := exists_repr hc hV hz
  rw [map_sum, Finset.sum_congr rfl fun u _ => by
    rw [map_smul, deck_liftVertex, add_right_comm]]
  exact sum_mem_space hc hV hs hv (i + 1) h0 h1

omit [FiniteDimensional ℝ E] in
/-- The cover has a sheet number that the deck change alters by one. -/
private theorem exists_sheetNumber {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) {V : Finset E}
    (hV : ∀ s ∈ K.faces, s ⊆ V) :
    ∃ par : E × (V × ZMod 2 → ℝ) → ZMod 2,
      ∀ z ∈ (complex V hc hV).space, par (deck V z) = par z + 1 := by
  classical
  -- against a chosen point over each point
  let ref : E → E × (V × ZMod 2 → ℝ) := fun x =>
    if h : ∃ z ∈ (complex V hc hV).space, z.1 = x then h.choose else (x, 0)
  refine ⟨fun z => if z = ref z.1 then 0 else 1, fun z hz => ?_⟩
  have h : ∃ y ∈ (complex V hc hV).space, y.1 = z.1 := ⟨z, hz, rfl⟩
  have href : ref z.1 ∈ (complex V hc hV).space ∧ (ref z.1).1 = z.1 := by
    simp only [ref, dif_pos h]
    exact h.choose_spec
  rcases eq_or_eq_deck hc hV hz href.1 href.2.symm with e | e
  · simp [e, deck_ne hc hV hz]
  · simp [e, (deck_ne hc hV hz).symm, CharTwo.add_self_eq_zero]

/-- Two lifts of a connected set differ by one sheet. -/
private theorem sheetNumber_add_eq {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) {V : Finset E}
    (hV : ∀ s ∈ K.faces, s ⊆ V) (hK : K.faces.Finite)
    {par : E × (V × ZMod 2 → ℝ) → ZMod 2}
    (hpar : ∀ z ∈ (complex V hc hV).space, par (deck V z) = par z + 1) {C : Set E}
    (hC : IsPreconnected C) {L L' : E → E × (V × ZMod 2 → ℝ)} (hLc : ContinuousOn L C)
    (hLc' : ContinuousOn L' C) (hLm : MapsTo L C (complex V hc hV).space)
    (hLm' : MapsTo L' C (complex V hc hV).space) (hLf : ∀ x ∈ C, (L x).1 = x)
    (hLf' : ∀ x ∈ C, (L' x).1 = x) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    par (L x) + par (L y) = par (L' x) + par (L' y) := by
  rcases eq_or_eq_deck hc hV (hLm hx) (hLm' hx) (by rw [hLf x hx, hLf' x hx]) with e | e
  · have h := eqOn_of_fst_eq hc hV hK hC hLc hLc' hLm hLm'
      (fun z hz => by rw [hLf z hz, hLf' z hz]) hx e.symm
    rw [h hx, h hy]
  · have h := eqOn_of_fst_eq hc hV hK hC ((deck V).continuous.comp_continuousOn hLc) hLc'
      (fun z hz => deck_mem_space hc hV (hLm hz)) hLm'
      (fun z hz => by rw [Function.comp_apply, fst_deck, hLf z hz, hLf' z hz]) hx e.symm
    rw [← h hx, ← h hy, Function.comp_apply, Function.comp_apply, hpar _ (hLm hx), hpar _ (hLm hy)]
    exact (by decide : ∀ p q : ZMod 2, p + q = p + 1 + (q + 1)) _ _

/-- A face lifts to the cover. -/
private theorem exists_faceLift (hK' : K'.faces.Finite) {c : E → E → ZMod 2}
    (hc : IsEdgeCocycle K' c) {V : Finset E} (hV : ∀ s ∈ K'.faces, s ⊆ V) {t : Finset E}
    (ht : t ∈ K.faces) (hsp : convexHull ℝ (t : Set E) ⊆ K'.space) :
    ∃ L : E → E × (V × ZMod 2 → ℝ), ContinuousOn L (convexHull ℝ (t : Set E)) ∧
      MapsTo L (convexHull ℝ (t : Set E)) (complex V hc hV).space ∧
        ∀ x ∈ convexHull ℝ (t : Set E), (L x).1 = x := by
  classical
  obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces ht
  have hat : a ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ _ ha
  obtain ⟨e, he, hea⟩ := (image_fst hc hV).symm.subset (hsp hat)
  obtain ⟨L, hL, hLm, hLf, -⟩ := exists_lift hc hV hK' (convex_convexHull ℝ _)
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _) hsp hat he hea
  exact ⟨L, hL.1, hLm, hLf⟩

/-- Every cocycle of a subdivision is a pullback up to a coboundary. -/
theorem exists_pullback_eq (hK' : K'.faces.Finite) (hsub : IsSubdivision K' K)
    {c : E → E → ZMod 2} (hc : IsEdgeCocycle K' c) :
    ∃ c₀, IsEdgeCocycle K c₀ ∧ ∃ ψ : E → ZMod 2, ∀ s ∈ K'.faces, ∀ x ∈ s, ∀ y ∈ s,
      c x y = pullback K c₀ x y + ψ x + ψ y := by
  classical
  set V : Finset E := hK'.toFinset.biUnion id
  have hV : ∀ s ∈ K'.faces, s ⊆ V := fun s hs x hx =>
    Finset.mem_biUnion.2 ⟨s, hK'.mem_toFinset.2 hs, hx⟩
  set W := (complex V hc hV).space
  have hspace : ∀ {t}, t ∈ K.faces → convexHull ℝ (t : Set E) ⊆ K'.space := fun {t} ht x hx => by
    rw [hsub.space_eq]
    exact SimplicialComplex.mem_space_iff.2 ⟨t, ht, hx⟩
  -- a lift of each face
  have hlift := fun t (ht : t ∈ K.faces) => exists_faceLift hK' hc hV ht (hspace ht)
  choose! L hLc hLm hLf using hlift
  obtain ⟨par, hpar⟩ := exists_sheetNumber hc hV
  let P : Finset E → E → ZMod 2 := fun t x => par (L t x)
  -- two lifts over the common part differ by one sheet
  have hind : ∀ t ∈ K.faces, ∀ t' ∈ K.faces, ∀ x ∈ convexHull ℝ (t : Set E),
      ∀ y ∈ convexHull ℝ (t : Set E), x ∈ convexHull ℝ (t' : Set E) →
        y ∈ convexHull ℝ (t' : Set E) → P t x + P t y = P t' x + P t' y :=
    fun t ht t' ht' x hx y hy hx' hy' => sheetNumber_add_eq hc hV hK' hpar
      ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).isPreconnected
      ((hLc t ht).mono inter_subset_left) ((hLc t' ht').mono inter_subset_right)
      ((hLm t ht).mono_left inter_subset_left) ((hLm t' ht').mono_left inter_subset_right)
      (fun z hz => hLf t ht z hz.1) (fun z hz => hLf t' ht' z hz.2) ⟨hx, hx'⟩ ⟨hy, hy'⟩
  let δ : E → E → ZMod 2 := fun x y =>
    if h : ∃ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) ∧ y ∈ convexHull ℝ (t : Set E) then
      P h.choose x + P h.choose y else 0
  have hδ : ∀ t ∈ K.faces, ∀ x ∈ convexHull ℝ (t : Set E), ∀ y ∈ convexHull ℝ (t : Set E),
      δ x y = P t x + P t y := by
    intro t ht x hx y hy
    have h : ∃ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) ∧ y ∈ convexHull ℝ (t : Set E) :=
      ⟨t, ht, hx, hy⟩
    simp only [δ, dif_pos h]
    exact hind _ h.choose_spec.1 t ht x h.choose_spec.2.1 y h.choose_spec.2.2 hx hy
  have hsingle : ∀ s ∈ K'.faces, ∀ x ∈ s, ∀ i, liftVertex V x i ∈ W := fun s hs x hx i => by
    have hs' := K'.down_closed hs (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)
    simpa [hc.self_eq_zero hs hx] using sum_mem_space hc hV hs' (Finset.mem_singleton_self x) i
      (w := fun _ => 1) (by simp) (by simp)
  let ρ : E → ZMod 2 := fun x => par (liftVertex V x 0)
  have hρ : ∀ s ∈ K'.faces, ∀ x ∈ s, ∀ i, par (liftVertex V x i) = ρ x + i := by
    intro s hs x hx i
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · rw [add_zero]
    · rw [← zero_add (1 : ZMod 2), ← deck_liftVertex, hpar _ (hsingle s hs x hx 0), zero_add]
  -- on a face of the subdivision the lift follows the cocycle
  have hedge : ∀ s ∈ K'.faces, ∀ x ∈ s, ∀ y ∈ s, c x y = δ x y + ρ x + ρ y := by
    intro s hs x hx y hy
    obtain ⟨t, ht, hst⟩ := exists_carrier hsub hs
    have hst' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
      convexHull_min (fun u hu => hst u hu) (convex_convexHull ℝ _)
    obtain ⟨i, hi⟩ : ∃ i, L t x = liftVertex V x i := by
      rcases eq_or_eq_deck hc hV (hsingle s hs x hx 0) (hLm t ht (hst x hx))
        (hLf t ht x (hst x hx)).symm with e | e
      · exact ⟨0, e⟩
      · exact ⟨_, e.trans (deck_liftVertex ..)⟩
    let G : E → E × (V × ZMod 2 → ℝ) := vertexMap K' fun u => liftVertex V u (i + c x u)
    have hG : ∀ z ∈ convexHull ℝ (s : Set E), G z ∈ W ∧ (G z).1 = z := by
      intro z hz
      obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hz
      rw [show G (∑ u ∈ s, w u • u) = _ from vertexMap_eq hs h0 h1 x i]
      exact ⟨sum_mem_space hc hV hs hx i h0 h1, fst_sum ..⟩
    have heq := eqOn_of_fst_eq hc hV hK' (convex_convexHull ℝ (s : Set E)).isPreconnected
      ((hLc t ht).mono hst')
      ((isPiecewiseAffineOn_vertexMap hK' _).1.mono fun z hz =>
        SimplicialComplex.mem_space_iff.2 ⟨s, hs, hz⟩)
      (fun z hz => hLm t ht (hst' hz)) (fun z hz => (hG z hz).1)
      (fun z hz => by rw [hLf t ht z (hst' hz), (hG z hz).2]) (subset_convexHull ℝ _ hx)
      (show L t x = G x by rw [hi, show G x = _ from vertexMap_vertex hs hx _,
        hc.self_eq_zero hs hx, add_zero])
    have hy' : L t y = liftVertex V y (i + c x y) :=
      (heq (subset_convexHull ℝ _ hy)).trans (vertexMap_vertex hs hy _)
    rw [hδ t ht x (hst x hx) y (hst y hy)]
    simp only [P, hi, hy', hρ s hs x hx, hρ s hs y hy]
    exact (by decide : ∀ i k p q : ZMod 2, k = p + i + (q + (i + k)) + p + q) _ _ _ _
  refine ⟨δ, fun t ht x hx y hy z hz => ?_, fun u => ρ u + δ u (anchor K u),
    fun s hs x hx y hy => ?_⟩
  · have h := fun {a} (ha : a ∈ t) => subset_convexHull ℝ (t : Set E) (Finset.mem_coe.2 ha)
    rw [hδ t ht x (h hx) y (h hy), hδ t ht y (h hy) z (h hz), hδ t ht x (h hx) z (h hz)]
    exact (by decide : ∀ p q r : ZMod 2, p + q + (q + r) = p + r) _ _ _
  · obtain ⟨t, ht, hst⟩ := exists_carrier hsub hs
    have ha : ∀ u ∈ s, anchor K u ∈ convexHull ℝ (t : Set E) := fun u hu =>
      subset_convexHull ℝ _ (anchor_mem ht (hst u hu))
    rw [hedge s hs x hx y hy, pullback, hδ t ht _ (ha x hx) _ (ha y hy),
      hδ t ht x (hst x hx) y (hst y hy)]
    beta_reduce
    rw [hδ t ht x (hst x hx) _ (ha x hx), hδ t ht y (hst y hy) _ (ha y hy)]
    exact (by decide : ∀ p q p' q' r r' : ZMod 2,
      p + q + r + r' = p' + q' + (r + (p + p')) + (r' + (q + q'))) _ _ _ _ _ _

/-- The cover of a pullback maps piecewise linearly and one to one onto the cover of the cocycle,
over the space. -/
theorem exists_coverMap {V V' : Finset E} (hK' : K'.faces.Finite) (hsub : IsSubdivision K' K)
    {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) (hV : ∀ s ∈ K.faces, s ⊆ V)
    (hV' : ∀ s ∈ K'.faces, s ⊆ V') :
    ∃ g : E × (V' × ZMod 2 → ℝ) → E × (V × ZMod 2 → ℝ),
      IsPiecewiseAffineOn g (complex V' (isEdgeCocycle_pullback hsub hc) hV').space ∧
      BijOn g (complex V' (isEdgeCocycle_pullback hsub hc) hV').space (complex V hc hV).space ∧
      ∀ z ∈ (complex V' (isEdgeCocycle_pullback hsub hc) hV').space, (g z).1 = z.1 := by
  classical
  set hc' := isEdgeCocycle_pullback hsub hc
  set W' := (complex V' hc' hV').space
  set W := (complex V hc hV).space
  let sheet : E × (V' × ZMod 2 → ℝ) → ZMod 2 := fun z => if z = liftVertex V' z.1 0 then 0 else 1
  let P : E × (V' × ZMod 2 → ℝ) → E × (V × ZMod 2 → ℝ) := fun z =>
    ∑ w ∈ V, bary K w z.1 • liftVertex V w (sheet z + c (anchor K z.1) w)
  let g := vertexMap (complex V' hc' hV') P
  have hsheet : ∀ u ∈ V', ∀ i, sheet (liftVertex V' u i) = i := by
    intro u hu i
    simp only [sheet, show (liftVertex V' u i).1 = u from rfl]
    split_ifs with h
    · exact (liftVertex_inj hu h).2.symm
    · rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
      · exact absurd rfl h
      · rfl
  -- the map on one face
  have key : ∀ z ∈ W', g z ∈ W ∧ (g z).1 = z.1 ∧ g (deck V' z) = deck V (g z) := by
    intro z hz
    obtain ⟨s, hs, v, hv, i, ω, h0, h1, -, rfl⟩ := exists_repr hc' hV' hz
    obtain ⟨t, ht, hst⟩ := exists_carrier hsub hs
    let Ω : E → ℝ := fun w => ∑ u ∈ s, ω u * bary K w u
    have hΩ : ∀ j : ZMod 2, g (∑ u ∈ s, ω u • liftVertex V' u (j + pullback K c v u)) =
        ∑ w ∈ t, Ω w • liftVertex V w (j + c (anchor K v) w) := by
      intro j
      have hinj : Set.InjOn (fun u => liftVertex V' u (j + pullback K c v u)) s :=
        fun a ha b _ h => (liftVertex_inj (hV' s hs ha) h).1
      have hw0 : ∀ e ∈ liftFace V' (pullback K c) s v j, 0 ≤ ω e.1 := fun e he => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
        exact h0 u hu
      have hw1 : ∑ e ∈ liftFace V' (pullback K c) s v j, ω e.1 = 1 :=
        (Finset.sum_image hinj).trans h1
      have hsum : ∑ u ∈ s, ω u • liftVertex V' u (j + pullback K c v u) =
          ∑ e ∈ liftFace V' (pullback K c) s v j, ω e.1 • e :=
        (Finset.sum_image (f := fun e => ω e.1 • e) hinj).symm
      have hmem : liftFace V' (pullback K c) s v j ∈ (complex V' hc' hV').faces :=
        ⟨s, hs, v, hv, j, rfl⟩
      show vertexMap _ P _ = _
      rw [hsum, vertexMap_eq_sum hmem (Finset.mem_convexHull'.2 ⟨_, hw0, hw1, rfl⟩),
        Finset.sum_congr rfl fun e he => by rw [bary_eq hmem hw0 hw1, if_pos he],
        liftFace, Finset.sum_image hinj]
      simp only [Ω, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [P, show (liftVertex V' u (j + pullback K c v u)).1 = u from rfl,
        hsheet u (hV' s hs hu), Finset.smul_sum, smul_smul]
      refine (Finset.sum_subset (hV t ht) fun w _ hw => ?_).symm.trans
        (Finset.sum_congr rfl fun w hw => ?_)
      · rw [(bary_spec ht (hst u hu)).2.1 w hw, mul_zero, zero_smul]
      · rw [pullback, add_assoc, hc t ht _ (anchor_mem ht (hst v hv)) _
          (anchor_mem ht (hst u hu)) w hw]
    have hΩ0 : ∀ w ∈ t, 0 ≤ Ω w := fun w _ => Finset.sum_nonneg fun u hu =>
      mul_nonneg (h0 u hu) ((bary_spec ht (hst u hu)).1 w)
    have hΩ1 : ∑ w ∈ t, Ω w = 1 := by
      rw [Finset.sum_comm, ← h1]
      exact Finset.sum_congr rfl fun u hu => by
        rw [← Finset.mul_sum, (bary_spec ht (hst u hu)).2.2.1, mul_one]
    have hg := hΩ i
    refine ⟨hg ▸ sum_mem_space hc hV ht (anchor_mem ht (hst v hv)) i hΩ0 hΩ1, ?_, ?_⟩
    · rw [hg, fst_sum, fst_sum]
      simp only [Ω, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u hu => by
        simp only [mul_smul, ← Finset.smul_sum, (bary_spec ht (hst u hu)).2.2.2]
    · have hd := hΩ (i + 1)
      rw [hg, map_sum, map_sum]
      simp only [map_smul, deck_liftVertex, add_right_comm i _ 1]
      exact hd
  refine ⟨g, isPiecewiseAffineOn_vertexMap (finite_faces hc' hV' hK') P,
    ⟨fun z hz => (key z hz).1, fun z hz z' hz' h => ?_, fun y hy => ?_⟩,
    fun z hz => (key z hz).2.1⟩
  · have hfst : z.1 = z'.1 := by rw [← (key z hz).2.1, ← (key z' hz').2.1, h]
    rcases eq_or_eq_deck hc' hV' hz hz' hfst with e | e
    · exact e.symm
    · rw [e, (key z hz).2.2] at h
      exact absurd h.symm (deck_ne hc hV (key z hz).1)
  · have hy1 : y.1 ∈ K'.space := hsub.space_eq.symm ▸ mapsTo_fst hc hV hy
    obtain ⟨z, hz, hzy⟩ := (image_fst hc' hV').symm.subset hy1
    rcases eq_or_eq_deck hc hV (key z hz).1 hy ((key z hz).2.1.trans hzy) with e | e
    · exact ⟨z, hz, e.symm⟩
    · exact ⟨deck V' z, deck_mem_space hc' hV' hz, (key z hz).2.2.trans e.symm⟩

end NormalSurfaces.Haken
