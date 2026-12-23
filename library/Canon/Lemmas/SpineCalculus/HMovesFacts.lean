/-
Elementary properties of isotopies and H-moves.
-/
import Canon.Lemmas.SpineCalculus.HMoves.Positivity

/-!
# Facts on H-moves

Isotopy of H-triangulations is an equivalence which carries the link by an ambient isotopy, and
steps can be read backwards.  A 2–3 H-move adds one tetrahedron and keeps the vertices and the set
of the link, as sets of points.  A bubble H-move adds two tetrahedra.  Every crushing deformation
of a bubble or lune H-move presses the new tetrahedra into the opened faces: up to time `1` it
runs through homeomorphisms, so the fibres of its last stage are connected.

## Main results

* `SpineCalculus.IsIsotopic.refl`, `SpineCalculus.IsIsotopic.symm`,
  `SpineCalculus.IsIsotopic.trans`, `SpineCalculus.IsIsotopic.ambientIsotopic`.
* `SpineCalculus.IsHStep.symm`.
* `SpineCalculus.TwoThreeHMove.card_tet`, `SpineCalculus.TwoThreeHMove.link_eq`.
* `SpineCalculus.BubbleHMove.crush_pillow_mem_face`.
* `SpineCalculus.LuneHMove.crush_pillow_mem_faces`.
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {L L' L'' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'} {H'' : HTriangulation M L''}

/-- The point of a tetrahedron with the coordinates of a given point in another numbering. -/
def permutedPoint {T : GluedTetrahedra M} (hT : T.IsQuasiRegular) (t : T.Tet) {J : Fin 4 → Prop}
    (y : TuraevViro.truncatedTetrahedron J) (φ : Perm (Fin 4)) :
    TuraevViro.truncatedTetrahedron (T.ideal t) :=
  simplexPoint hT t ⟨(y : Fin 4 → ℝ) ∘ φ,
    fun _ => y.2.1.1 _, (Equiv.sum_comp φ (y : Fin 4 → ℝ)).trans y.2.1.2⟩

/-- The coordinates of a renumbered point. -/
@[simp] theorem permutedPoint_apply {T : GluedTetrahedra M} (hT : T.IsQuasiRegular) (t : T.Tet)
    {J : Fin 4 → Prop} (y : TuraevViro.truncatedTetrahedron J) (φ : Perm (Fin 4)) (a : Fin 4) :
    (permutedPoint hT t y φ : Fin 4 → ℝ) a = (y : Fin 4 → ℝ) (φ a) :=
  rfl

namespace IsIsotopic

/-- An H-triangulation is isotopic to itself. -/
protected theorem refl (H : HTriangulation M L) : IsIsotopic H H := by
  refine ⟨fun _ => Homeomorph.refl M, Equiv.refl _, fun _ => 1, by simpa using continuous_snd, rfl,
    fun t p p' hp => ?_, fun t s s' hs => ?_⟩
  · obtain rfl : p' = p := Subtype.ext (funext fun a => by simpa using hp a)
    rfl
  · obtain rfl : s' = s := Subtype.ext (by simpa using hs)
    rfl

/-- Isotopy is symmetric. -/
protected theorem symm (h₁ : IsIsotopic H H') : IsIsotopic H' H := by
  obtain ⟨h, e, π, hc, h0, hmap, hlink⟩ := h₁
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), e.symm,
    fun u => (π (e.symm u))⁻¹, ?_, ?_, fun u p p' hp => ?_, fun u s s' hs => ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((h 1).symm.continuous.comp continuous_snd))
  · ext x
    simp
  · have key : ∀ v t, e t = v → ∀ (q : TuraevViro.truncatedTetrahedron (H'.tri.ideal v))
        (q' : TuraevViro.truncatedTetrahedron (H.tri.ideal t)),
        (∀ c, (q : Fin 4 → ℝ) (π t c) = (q' : Fin 4 → ℝ) c) →
          h 1 (H.tri.tetrahedronMap t q') = H'.tri.tetrahedronMap v q := by
      rintro v t rfl q q' hq
      exact hmap t q' q hq
    have := key u (e.symm u) (e.apply_symm_apply u) p p' fun c => by
      simpa using (hp (π (e.symm u) c)).symm
    simp [← this, h0]
  · have key : ∀ v t, e t = v → ∀ r r' : TetEdge, r.1 = r'.1.image (π t) →
        (H'.tri.edge v r ∈ H'.linkEdges ↔ H.tri.edge t r' ∈ H.linkEdges) := by
      rintro v t rfl r r' hr
      exact hlink t r' r hr
    refine (key u (e.symm u) (e.apply_symm_apply u) s s' ?_).symm
    rw [hs, Finset.image_image]
    simp [Function.comp_def]

/-- Isotopy is transitive. -/
protected theorem trans (h₁ : IsIsotopic H H') (h₂ : IsIsotopic H' H'') : IsIsotopic H H'' := by
  obtain ⟨h, e, π, hc, h0, hmap, hlink⟩ := h₁
  obtain ⟨k, f, ρ, kc, k0, kmap, klink⟩ := h₂
  refine ⟨fun t => (h t).trans (k t), e.trans f, fun t => ρ (e t) * π t,
    kc.comp (continuous_fst.prodMk hc), by ext x; simp [h0, k0], fun t p p'' hp => ?_,
    fun t s s'' hs => ?_⟩
  · let q := permutedPoint H'.quasiRegular (e t) p'' (ρ (e t))
    show k 1 (h 1 _) = _
    rw [hmap t p q fun a => hp a]
    exact kmap (e t) q p'' fun a => rfl
  · let s' : TetEdge := ⟨s.1.image (π t), by
      rw [Finset.card_image_of_injective _ (π t).injective, s.2]⟩
    refine (klink (e t) s' s'' ?_).trans (hlink t s s' rfl)
    rw [hs, Finset.image_image]
    rfl

/-- An isotopy carries the link to the link. -/
theorem ambientIsotopic (h₁ : IsIsotopic H H') : Knot.AmbientIsotopic L L' := by
  obtain ⟨h, e, π, hc, h0, hmap, hlink⟩ := h₁
  refine ⟨h, hc, h0, ?_⟩
  rw [← H.union_edges, ← H'.union_edges]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    simp only [Set.mem_iUnion] at hw ⊢
    obtain ⟨_, he, t, s, p, rfl, hp0, rfl⟩ := hw
    let s' : TetEdge := ⟨s.1.image (π t), by
      rw [Finset.card_image_of_injective _ (π t).injective, s.2]⟩
    let p' := permutedPoint H'.quasiRegular (e t) p (π t).symm
    refine ⟨_, (hlink t s s' rfl).2 he, e t, s', p', rfl, fun a ha => hp0 _ fun h => ha ?_,
      (hmap t p p' fun a => by simp [p']).symm⟩
    exact Finset.mem_image.2 ⟨_, h, Equiv.apply_symm_apply _ _⟩
  · intro hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨_, he, u, s', p', rfl, hp0, rfl⟩ := hz
    obtain ⟨t, rfl⟩ := e.surjective u
    let s : TetEdge := ⟨s'.1.image (π t).symm, by
      rw [Finset.card_image_of_injective _ (π t).symm.injective, s'.2]⟩
    let p := permutedPoint H.quasiRegular t p' (π t)
    refine ⟨H.tri.tetrahedronMap t p, ?_, hmap t p p' fun a => rfl⟩
    simp only [Set.mem_iUnion]
    refine ⟨_, (hlink t s s' ?_).1 he, t, s, p, rfl, fun a ha => hp0 _ fun h => ha ?_, rfl⟩
    · simp [s, Finset.image_image, Function.comp_def]
    · exact Finset.mem_image.2 ⟨_, h, Equiv.symm_apply_apply _ _⟩

end IsIsotopic

/-- A step can be read backwards. -/
protected theorem IsHStep.symm {L₀ : Set M} {X Y : Σ A : Set M, HTriangulation M A}
    (h : IsHStep L₀ X Y) : IsHStep L₀ Y X := by
  obtain ⟨⟨hX, hY⟩, h⟩ := h
  refine ⟨⟨hY, hX⟩, ?_⟩
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h.symm
  all_goals tauto

namespace TwoThreeHMove

variable (m : TwoThreeHMove H H')
include m

/-- A 2–3 H-move adds one tetrahedron. -/
theorem card_tet : Nat.card H'.tri.Tet = Nat.card H.tri.Tet + 1 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (· ∈ Set.range m.oldTet)).symm
  have h' := Nat.card_congr (Equiv.sumCompl (· ∈ Set.range m.newTet)).symm
  rw [Nat.card_sum] at h h'
  have e := Nat.card_congr m.keep
  have a : Nat.card {t // t ∈ Set.range m.oldTet} = 2 :=
    (Nat.card_range_of_injective m.oldTet_injective).trans (Nat.card_fin 2)
  have b : Nat.card {t // t ∈ Set.range m.newTet} = 3 :=
    (Nat.card_range_of_injective m.newTet_injective).trans (Nat.card_fin 3)
  omega

/-- Two corners of a tetrahedron before the move lie on a side which corresponds to one after. -/
theorem exists_sidesCorrespond_of_old (t : H.tri.Tet) (s : Finset (Fin 4)) (hs : s.card ≤ 2) :
    ∃ a x' φ, a ∉ s ∧ φ a = x'.2 ∧
      SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder (t, a) x' φ := by
  classical
  by_cases ht : t ∈ Set.range m.oldTet
  · obtain ⟨j, rfl⟩ := ht
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, missedNew k ∉ s.image (m.oldLabel j) := by
      by_contra! h
      have : (Finset.univ.image missedNew).card ≤ (s.image (m.oldLabel j)).card :=
        Finset.card_le_card (Finset.image_subset_iff.2 fun k _ => h k)
      have := this.trans Finset.card_image_le
      rw [show (Finset.univ.image missedNew).card = 3 from rfl] at this
      omega
    obtain ⟨a, φ, -, ha, hx, -⟩ := exists_outerSide m.toTwoThreeMove j k
    exact ⟨a, (m.newTet k, φ a), φ, fun h => hk (ha ▸ Finset.mem_image_of_mem _ h), rfl, hx⟩
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ s := by
      by_contra! h
      have := Finset.eq_univ_of_forall h
      subst this
      simp at hs
    exact ⟨a, ((m.keep ⟨t, ht⟩).1, a), 1, ha, rfl, Or.inl ⟨ht, rfl, rfl⟩⟩

/-- Two corners of a tetrahedron after the move, not both poles, lie on a side which corresponds
to one before. -/
theorem exists_sidesCorrespond_of_new (t' : H'.tri.Tet) (s : Finset (Fin 4)) (hs : s.card ≤ 2)
    (hax : ∀ k, t' = m.newTet k → ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      IsPole (m.newLabel k a) → IsPole (m.newLabel k b) → False) :
    ∃ x x' φ, x'.1 = t' ∧ x'.2 ∉ s ∧ φ x.2 = x'.2 ∧
      SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder x x' φ := by
  classical
  by_cases ht : t' ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := ht
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, missedOld j ∉ s.image (m.newLabel k) := by
      by_contra! h
      obtain ⟨a, ha, ea⟩ := Finset.mem_image.1 (h 0)
      obtain ⟨b, hb, eb⟩ := Finset.mem_image.1 (h 1)
      refine hax k rfl a ha b hb (fun e => ?_) (ea ▸ Or.inr rfl) (eb ▸ Or.inl rfl)
      rw [e, eb] at ea
      exact absurd ea (by decide)
    obtain ⟨a, φ, -, -, hx, -⟩ := exists_outerSide m.toTwoThreeMove j k
    have hlab : m.newLabel k (φ a) = missedOld j := by
      rcases hx with ⟨h, -⟩ | ⟨j', k', h1, -, h2, h3, -⟩
      · exact absurd ⟨j, rfl⟩ h
      · obtain rfl := m.oldTet_injective h1
        obtain rfl := m.newTet_injective h2
        exact h3
    exact ⟨(m.oldTet j, a), (m.newTet k, φ a), φ, rfl,
      fun h => hj (hlab ▸ Finset.mem_image_of_mem _ h), rfl, hx⟩
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ s := by
      by_contra! h
      have := Finset.eq_univ_of_forall h
      subst this
      simp at hs
    obtain ⟨⟨t, hto⟩, htk⟩ := m.keep.surjective ⟨t', ht⟩
    exact ⟨(t, a), (t', a), 1, rfl, ha, rfl, Or.inl ⟨hto, by rw [htk], rfl⟩⟩

/-- A 2–3 H-move keeps the set of the link. -/
theorem link_eq : L' = L := by
  rw [← H.union_edges, ← H'.union_edges]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · intro hz
    simp only [Set.mem_iUnion] at hz ⊢
    obtain ⟨_, he, t', s', y, rfl, hy0, rfl⟩ := hz
    obtain ⟨x, x', φ, hx1, hc, hφ, hx⟩ := m.exists_sidesCorrespond_of_new t' s'.1 s'.2.le
      fun k hk a ha b hb hab pa pb => by
        subst hk
        refine m.axis_notMem k a b hab pa pb ?_
        convert he using 3
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ha (by simpa using hb)) ?_
        rw [Finset.card_pair hab, s'.2]
    subst hx1
    let s : TetEdge := ⟨s'.1.image φ.symm, by
      rw [Finset.card_image_of_injective _ φ.symm.injective, s'.2]⟩
    let q := permutedPoint H.quasiRegular x.1 y φ
    have hxs : x.2 ∉ s.1 := fun h => by
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
      exact hc (hφ ▸ by rwa [← e, Equiv.apply_symm_apply])
    refine ⟨_, (m.link_iff x x' φ hx s s' hxs ?_).1 he, x.1, s, q, rfl, fun a ha => ?_, ?_⟩
    · simp [s, Finset.image_image, Function.comp_def]
    · exact hy0 _ fun h => ha (Finset.mem_image.2 ⟨_, h, φ.symm_apply_apply a⟩)
    · exact (m.map_outer x x' φ hx q y (hy0 _ (hφ ▸ hc)) fun a => rfl).symm
  · intro hz
    simp only [Set.mem_iUnion] at hz ⊢
    obtain ⟨_, he, t, s, p, rfl, hp0, rfl⟩ := hz
    obtain ⟨a, x', φ, ha, hφ, hx⟩ := m.exists_sidesCorrespond_of_old t s.1 s.2.le
    let s' : TetEdge := ⟨s.1.image φ, by rw [Finset.card_image_of_injective _ φ.injective, s.2]⟩
    let y := permutedPoint H'.quasiRegular x'.1 p φ.symm
    refine ⟨_, (m.link_iff (t, a) x' φ hx s s' ha rfl).2 he, x'.1, s', y, rfl, fun c hc => ?_,
      m.map_outer (t, a) x' φ hx p y (hp0 a ha) fun b => by
        simp [y]⟩
    exact hp0 _ fun h => hc (Finset.mem_image.2 ⟨_, h, φ.apply_symm_apply c⟩)

end TwoThreeHMove

/-- If the stages before the last of a deformation are homeomorphisms, the fibres of the last
stage are connected. -/
theorem isPreconnected_lastFibre [T2Space M] [CompactSpace M] [LocallyConnectedSpace M]
    (F : C(I × M, M)) (hF : ∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x)) (z : M) :
    IsPreconnected {p | F (1, p) = z} := by
  rw [isPreconnected_closed_iff]
  intro A B hA hB hAB hzA hzB
  by_contra hne
  set S := {p | F (1, p) = z}
  have hS : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hd : Disjoint (S ∩ A) (S ∩ B) :=
    Set.disjoint_left.2 fun p hp hp' => hne ⟨p, hp.1, hp.2, hp'.2⟩
  obtain ⟨U, V, hU, hV, hSU, hSV, hUV⟩ := normal_separation (hS.inter hA) (hS.inter hB) hd
  have hK : IsCompact (U ∪ V)ᶜ := (hU.union hV).isClosed_compl.isCompact
  have hzK : z ∉ (fun p => F (1, p)) '' (U ∪ V)ᶜ := fun ⟨p, hp, h⟩ =>
    hp ((hAB h).elim (fun hA => Or.inl (hSU ⟨h, hA⟩)) fun hB => Or.inr (hSV ⟨h, hB⟩))
  obtain ⟨O, O', hO, hO', hzO, hKO, hOO⟩ := normal_separation isClosed_singleton
    (hK.image (by fun_prop)).isClosed (Set.disjoint_singleton_left.2 hzK)
  obtain ⟨W, hWO, hW, hzW, hWc⟩ : ∃ W ⊆ O, IsOpen W ∧ z ∈ W ∧ IsConnected W :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› z O (hO.mem_nhds (hzO rfl))
  obtain ⟨a, ha⟩ := hzA
  obtain ⟨b, hb⟩ := hzB
  have hev : ∀ᶠ r in nhds (1 : I),
      (∀ p ∈ (U ∪ V)ᶜ, F (r, p) ∈ O') ∧ F (r, a) ∈ W ∧ F (r, b) ∈ W := by
    refine (hK.eventually_forall_of_forall_eventually fun p hp => ?_).and
      ((((F.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).eventually_mem
        (hW.mem_nhds (by simpa [show F (1, a) = z from ha.1] using hzW))).and
      (((F.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).eventually_mem
        (hW.mem_nhds (by simpa [show F (1, b) = z from hb.1] using hzW))))
    exact F.continuous.continuousAt.eventually_mem (hO'.mem_nhds (hKO ⟨p, hp, rfl⟩))
  have : (nhdsWithin (1 : I) (Set.Iio 1)).NeBot :=
    nhdsLT_neBot_of_exists_lt (α := I) ⟨0, zero_lt_one⟩
  obtain ⟨r, ⟨hrK, hra, hrb⟩, hr⟩ := Filter.Eventually.exists
    (f := nhdsWithin (1 : I) (Set.Iio 1))
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  let g := (hF r hr).homeomorph
  have hpre : IsPreconnected (g ⁻¹' W) := by
    rw [← g.image_symm]
    exact hWc.isPreconnected.image _ g.symm.continuous.continuousOn
  have hsub : g ⁻¹' W ⊆ U ∪ V := fun p hp => by_contra fun h =>
    Set.disjoint_left.1 hOO (hWO hp) (hrK p h)
  rcases hpre.subset_or_subset hU hV hUV hsub with h | h
  · exact Set.disjoint_left.1 hUV (h hrb) (hSV hb)
  · exact Set.disjoint_left.1 hUV (hSU ha) (h hra)

section Opened

variable {T T' : GluedTetrahedra M} (pillow : Fin 2 → T'.Tet)
  (keep : T.Tet ≃ {u : T'.Tet // u ∉ Set.range pillow}) (O : T.Tet × Fin 4 → Prop)
  (hT : T.IsQuasiRegular) (hT' : T'.IsQuasiRegular)
  (hin : ∀ t a, O (t, a) → (T'.neighbourSide (keep t).1 a).1 ∈ Set.range pillow)
  (hout : ∀ t a, ¬O (t, a) →
    T'.neighbourSide (keep t).1 a = ((keep (T.neighbourSide t a).1).1, (T.neighbourSide t a).2) ∧
      T'.gluingPerm (keep t).1 a = T.gluingPerm t a)

include hin hout in
/-- When tetrahedra are inserted at some sides, a point which a kept tetrahedron and a new one
share lies on one of these sides. -/
theorem exists_openedSide_of_meet (i : Fin 2)
    (x : TuraevViro.truncatedTetrahedron (T'.ideal (pillow i))) (t : T.Tet)
    (y : TuraevViro.truncatedTetrahedron (T'.ideal (keep t).1))
    (h : T'.tetrahedronMap (pillow i) x = T'.tetrahedronMap (keep t).1 y) :
    ∃ s, O s ∧ ∃ q : TuraevViro.truncatedTetrahedron (T.ideal s.1),
      (q : Fin 4 → ℝ) s.2 = 0 ∧
        T.tetrahedronMap s.1 q = T.tetrahedronMap t (permutedPoint hT t y 1) := by
  let P : T'.Tet → (Fin 4 → ℝ) → Prop := fun u w =>
    ∀ t, u = (keep t).1 → ∀ (q : TuraevViro.truncatedTetrahedron (T.ideal t)),
      (q : Fin 4 → ℝ) = w → ∃ s, O s ∧ ∃ q₀ : TuraevViro.truncatedTetrahedron (T.ideal s.1),
        (q₀ : Fin 4 → ℝ) s.2 = 0 ∧ T.tetrahedronMap s.1 q₀ = T.tetrahedronMap t q
  have fwd : ∀ (t : T.Tet) (a : Fin 4) (w : Fin 4 → ℝ), w ∈ stdSimplex ℝ (Fin 4) → w a = 0 →
      (P (keep t).1 w ↔ P (otherSide T' ((keep t).1, a)).1
        (w ∘ (sideGluing T' ((keep t).1, a)).symm)) := by
    intro t a w hw hwa
    rw [← neighbourSide_eq_otherSide, ← gluingPerm_eq_sideGluing]
    by_cases hO : O (t, a)
    · refine iff_of_true (fun t' ht q hq => ?_) fun t' ht q hq => ?_
      · obtain rfl := keep.injective (Subtype.ext ht)
        exact ⟨(t, a), hO, q, by rw [hq, hwa], rfl⟩
      · exact absurd (ht ▸ hin t a hO) (keep t').2
    rw [(hout t a hO).1, (hout t a hO).2, gluingPerm_eq_sideGluing, neighbourSide_eq_otherSide]
    set s : T.Tet × Fin 4 := (t, a)
    let q₀ : TuraevViro.truncatedTetrahedron (T.ideal t) := simplexPoint hT t ⟨w, hw⟩
    let q₁ := permutedPoint hT (otherSide T s).1 q₀ (sideGluing T s).symm
    have e := tetrahedronMap_sideGluing T s q₀ q₁ hwa rfl
    refine ⟨fun hP t' ht q hq => ?_, fun hP t' ht q hq => ?_⟩
    · obtain rfl := keep.injective (Subtype.ext ht.symm)
      obtain rfl : q = q₁ := Subtype.ext hq
      rw [e]
      exact hP t rfl q₀ rfl
    · obtain rfl := keep.injective (Subtype.ext ht.symm)
      obtain rfl : q = q₀ := Subtype.ext hq
      rw [← e]
      exact hP _ rfl q₁ rfl
  let S : (Σ u : T'.Tet, TuraevViro.truncatedTetrahedron (T'.ideal u)) → Prop :=
    fun c => P c.1 c.2
  have hS : ∀ c d, GlueStep T'.side T'.perm T'.ideal c d → (S c ↔ S d) := by
    rintro ⟨u, z⟩ ⟨v, w⟩ ⟨f, hu, hz, hv, hw⟩
    change u = _ at hu
    change v = _ at hv
    subst hu hv
    by_cases h1 : (T'.side (f, false)).1 ∈ Set.range pillow
    · by_cases h2 : (T'.side (f, true)).1 ∈ Set.range pillow
      · exact iff_of_true (fun t ht _ _ => absurd (ht ▸ h1) (keep t).2)
          fun t ht _ _ => absurd (ht ▸ h2) (keep t).2
      · obtain ⟨t, ht⟩ := keep.surjective ⟨_, h2⟩
        have e : ((keep t).1, (T'.side (f, true)).2) = T'.side (f, true) := by
          rw [ht]
        have := fwd t (T'.side (f, true)).2 w ⟨w.2.1.1, w.2.1.2⟩ (by
          rw [hw, Function.comp_apply, ← T'.perm_apex f, Equiv.symm_apply_apply, hz])
        rw [e, otherSide_second, sideGluing_second, Equiv.symm_symm, hw, Function.comp_assoc,
          Equiv.symm_comp_self, Function.comp_id, show (keep t).1 = (T'.side (f, true)).1
            from congrArg Prod.fst e, ← hw] at this
        exact this.symm
    · obtain ⟨t, ht⟩ := keep.surjective ⟨_, h1⟩
      have e : ((keep t).1, (T'.side (f, false)).2) = T'.side (f, false) := by
        rw [ht]
      have := fwd t (T'.side (f, false)).2 z ⟨z.2.1.1, z.2.1.2⟩ hz
      rw [e, otherSide_first, sideGluing_first, show (keep t).1 = (T'.side (f, false)).1
        from congrArg Prod.fst e, ← hw] at this
      exact this
  have hc := QuotInvariant.iff_of_mk_eq hS (a := ⟨pillow i, x⟩) (b := ⟨(keep t).1, y⟩)
    (T'.homeo.injective h)
  exact hc.1 (fun t ht _ _ => absurd ⟨i, ht⟩ (keep t).2) t rfl _ rfl

include hT hT' hin hout in
/-- A deformation which crushes the new triangulation to the old one presses the new tetrahedra
into the sides at which they were inserted. -/
theorem crush_pillow_mem_openedSide [T2Space M] [CompactSpace M] [LocallyConnectedSpace M]
    (F : C(I × M, M)) (hF : ∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x))
    (hend : ∀ (t : T.Tet) (p : TuraevViro.truncatedTetrahedron (T.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (T'.ideal (keep t).1)),
      (p' : Fin 4 → ℝ) = p → F (1, T'.tetrahedronMap (keep t).1 p') = T.tetrahedronMap t p)
    (i : Fin 2) (x : TuraevViro.truncatedTetrahedron (T'.ideal (pillow i))) :
    ∃ s, O s ∧ ∃ q : TuraevViro.truncatedTetrahedron (T.ideal s.1),
      (q : Fin 4 → ℝ) s.2 = 0 ∧
        T.tetrahedronMap s.1 q = F (1, T'.tetrahedronMap (pillow i) x) := by
  classical
  set z := F (1, T'.tetrahedronMap (pillow i) x) with hz
  have hcl : ∀ u, IsClosed (Set.range (T'.tetrahedronMap u)) := fun u => by
    have : CompactSpace (TuraevViro.truncatedTetrahedron (T'.ideal u)) := by
      rw [← isCompact_iff_compactSpace]
      convert isCompact_stdSimplex ℝ (Fin 4) using 1
      exact Set.ext fun w => ⟨fun h => h.1, fun h => ⟨h, fun a ha => (hT'.1 u a ha).elim⟩⟩
    exact (isCompact_range (T'.homeo.continuous.comp (continuous_quot_mk.comp
      continuous_sigmaMk))).isClosed
  let B := ⋃ i, Set.range (T'.tetrahedronMap (pillow i))
  let K := ⋃ t, Set.range (T'.tetrahedronMap (keep t).1)
  have hBK : ∀ w, w ∈ B ∪ K := fun w => by
    obtain ⟨⟨⟨u, v⟩⟩, rfl⟩ := T'.homeo.surjective w
    by_cases hu : u ∈ Set.range pillow
    · obtain ⟨j, rfl⟩ := hu
      exact Or.inl (Set.mem_iUnion.2 ⟨j, v, rfl⟩)
    · obtain ⟨t, ht⟩ := keep.surjective ⟨u, hu⟩
      obtain rfl : (keep t).1 = u := congrArg Subtype.val ht
      exact Or.inr (Set.mem_iUnion.2 ⟨t, v, rfl⟩)
  obtain ⟨⟨⟨t, q⟩⟩, hq⟩ := T.homeo.surjective z
  let y₀ := permutedPoint hT' (keep t).1 q 1
  obtain ⟨w, hwS, hwB, hwK⟩ := isPreconnected_closed_iff.1 (isPreconnected_lastFibre F hF z) B K
    (isClosed_iUnion_of_finite fun j => hcl _) (isClosed_iUnion_of_finite fun u => hcl _)
    (fun w _ => hBK w) ⟨_, hz.symm, Set.mem_iUnion.2 ⟨i, x, rfl⟩⟩
    ⟨_, (hend t q y₀ rfl).trans hq, Set.mem_iUnion.2 ⟨t, y₀, rfl⟩⟩
  obtain ⟨j, x', rfl⟩ := Set.mem_iUnion.1 hwB
  obtain ⟨u, y, hy⟩ := Set.mem_iUnion.1 hwK
  obtain ⟨s, hs, q₀, hq₀, hq₁⟩ :=
    exists_openedSide_of_meet pillow keep O hT hin hout j x' u y hy.symm
  refine ⟨s, hs, q₀, hq₀, hq₁.trans ?_⟩
  rw [← hend u _ y rfl, hy]
  exact hwS

end Opened

/-- A point of a glued side is a point of the side itself. -/
theorem exists_point_of_neighbourSide {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
    (s : T.Tet × Fin 4) (q : TuraevViro.truncatedTetrahedron (T.ideal (T.neighbourSide s.1 s.2).1))
    (hq : (q : Fin 4 → ℝ) (T.neighbourSide s.1 s.2).2 = 0) :
    ∃ q₀ : TuraevViro.truncatedTetrahedron (T.ideal s.1), (q₀ : Fin 4 → ℝ) s.2 = 0 ∧
      T.tetrahedronMap s.1 q₀ = T.tetrahedronMap (T.neighbourSide s.1 s.2).1 q := by
  let q₀ := permutedPoint hT s.1 q (sideGluing T s)
  have h0 : (q₀ : Fin 4 → ℝ) s.2 = 0 := by
    show (q : Fin 4 → ℝ) (sideGluing T s s.2) = 0
    rw [sideGluing_apex]
    exact hq
  exact ⟨q₀, h0, (tetrahedronMap_sideGluing T s q₀ q h0 (funext fun b => by simp [q₀])).symm⟩

namespace BubbleHMove

variable (m : BubbleHMove H H')
include m

/-- A deformation which crushes a bubble H-move presses the new tetrahedra into the opened
face. -/
theorem crush_pillow_mem_face [T2Space M] [CompactSpace M] [LocallyConnectedSpace M]
    (F : C(I × M, M)) (hF : ∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x))
    (hend : ∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (m.keep t).1)),
      (p' : Fin 4 → ℝ) = p →
        F (1, H'.tri.tetrahedronMap (m.keep t).1 p') = H.tri.tetrahedronMap t p)
    (i : Fin 2) (x : TuraevViro.truncatedTetrahedron (H'.tri.ideal (m.pillow i))) :
    ∃ q : TuraevViro.truncatedTetrahedron (H.tri.ideal m.outerSide.1),
      (q : Fin 4 → ℝ) m.outerSide.2 = 0 ∧
        H.tri.tetrahedronMap m.outerSide.1 q = F (1, H'.tri.tetrahedronMap (m.pillow i) x) := by
  obtain ⟨s, hs, q, hq, he⟩ := crush_pillow_mem_openedSide m.pillow m.keep
    (fun s => s = m.outerSide ∨ s = H.tri.neighbourSide m.outerSide.1 m.outerSide.2)
    H.quasiRegular H'.quasiRegular
    (fun t a h => by
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ : t = m.outerSide.1 ∧ a = m.outerSide.2 := by simp [← h]
        exact ⟨0, (congrArg Prod.fst m.glue_first.1).symm⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact ⟨1, (congrArg Prod.fst m.glue_second.1).symm⟩)
    (fun t a h => m.glue_keep t a (fun e => h (Or.inl e)) fun e => h (Or.inr e)) F hF hend i x
  rw [← he]
  rcases hs with rfl | rfl
  · exact ⟨q, hq, rfl⟩
  · exact exists_point_of_neighbourSide H.quasiRegular _ q hq

end BubbleHMove

namespace LuneHMove

variable (m : LuneHMove H H')
include m

/-- A deformation which crushes a lune H-move presses the new tetrahedra into the two opened
faces. -/
theorem crush_pillow_mem_faces [T2Space M] [CompactSpace M] [LocallyConnectedSpace M]
    (F : C(I × M, M)) (hF : ∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x))
    (hend : ∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (m.keep t).1)),
      (p' : Fin 4 → ℝ) = p →
        F (1, H'.tri.tetrahedronMap (m.keep t).1 p') = H.tri.tetrahedronMap t p)
    (i : Fin 2) (x : TuraevViro.truncatedTetrahedron (H'.tri.ideal (m.pillow i))) :
    ∃ (j : Fin 2) (q : TuraevViro.truncatedTetrahedron (H.tri.ideal (m.outerSide j).1)),
      (q : Fin 4 → ℝ) (m.outerSide j).2 = 0 ∧
        H.tri.tetrahedronMap (m.outerSide j).1 q =
          F (1, H'.tri.tetrahedronMap (m.pillow i) x) := by
  obtain ⟨s, ⟨j, hs⟩, q, hq, he⟩ := crush_pillow_mem_openedSide m.pillow m.keep
    (fun s => ∃ j, s = m.outerSide j ∨
      s = H.tri.neighbourSide (m.outerSide j).1 (m.outerSide j).2)
    H.quasiRegular H'.quasiRegular
    (fun t a ⟨j, h⟩ => by
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ : t = (m.outerSide j).1 ∧ a = (m.outerSide j).2 := by simp [← h]
        exact ⟨0, (congrArg Prod.fst (m.glue_first j).1).symm⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact ⟨1, (congrArg Prod.fst (m.glue_second j).1).symm⟩)
    (fun t a h => m.glue_keep t a fun j =>
      ⟨fun e => h ⟨j, Or.inl e⟩, fun e => h ⟨j, Or.inr e⟩⟩) F hF hend i x
  refine ⟨j, ?_⟩
  rw [← he]
  rcases hs with rfl | rfl
  · exact ⟨q, hq, rfl⟩
  · exact exists_point_of_neighbourSide H.quasiRegular _ q hq

end LuneHMove

end SpineCalculus

end
