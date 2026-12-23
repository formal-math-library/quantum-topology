import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.PushAcross
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SegmentReturn

/-!
# The descent in the number of crossings

While the paths of a chord family meet the edges, one of them returns over a segment of a side. An
innermost such return is pushed across the edge, and the hits at its ends disappear while no new one
appears. So edges along chords of a triangulation are isotoped off its edges.

## Main results

* `Canon.IdealTriangulation.exists_isIsotopicToId_forall_edgeHits_eq_empty`
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

private abbrev E := EuclideanSpace ℝ (Fin 2)

variable {S : MarkedSurface} {T : IdealTriangulation S} [TopologicalSpace ModularWord]
  [DiscreteTopology ModularWord] {ι : Type*} {δ : ι → ℝ → S.carrier}
  {f : Fin T.numFaces} {k : Fin 3} {i : ι} {u v A B : ℝ} {z : ℝ → E}

omit [TopologicalSpace ModularWord] [DiscreteTopology ModularWord] in
/-- Next to a position `X` of a side, on the side of it away from the segment, a point missing a
closed set leaves room. -/
private lemma exists_room {K : Set S.carrier} (hK : IsClosed K) {X : ℝ} (hX : |X| < 1)
    (hXK : T.face f (sidePath k ((1 + X) / 2)) ∉ K) :
    ∃ ε > 0, ∀ x, |x - X| < ε → |x| < 1 ∧ T.face f (sidePath k ((1 + x) / 2)) ∉ K := by
  have hc : ContinuousOn (fun x : ℝ => T.face f (sidePath k ((1 + x) / 2))) (Ioo (-1) 1) :=
    (T.face_continuousOn f).comp ((continuous_sidePath k).comp (by fun_prop)).continuousOn
      fun x hx => sidePath_mem_stdTriangle k ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm : Ioo (-1 : ℝ) 1 ∈ 𝓝 X := isOpen_Ioo.mem_nhds (abs_lt.1 hX)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    (((hc.continuousAt hm).eventually (hK.isOpen_compl.mem_nhds hXK)).and hm)
  exact ⟨ε, hε, fun x hx =>
    ⟨abs_lt.2 (h (by rwa [Real.dist_eq])).2, (h (by rwa [Real.dist_eq])).1⟩⟩

/-- A straightened return with nothing inside is pushed across the edge, and hits are lost. -/
lemma IsSegmentReturn.exists_fewer_of_free [Fintype ι]
    (hR : T.IsSegmentReturn (δ i) f k u v z A B) (hδ : T.IsChordFamily δ)
    (hlens : z '' Ioo u v = lensCurve k A B) (hM : T.innerHits δ f k A B = ∅) :
    ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      T.IsChordFamily (fun j => ψ ∘ δ j) ∧
      ∑ j, (T.edgeHits (ψ ∘ δ j)).ncard < ∑ j, (T.edgeHits (δ j)).ncard := by
  classical
  have hγ := hδ.isMarkedPath i
  have hp := hR.isFacePiece
  have hAB := hR.ne hγ
  have hlo : -1 ≤ min A B := le_min hR.left_mem.1 hR.right_mem.1
  have hhi : max A B ≤ 1 := max_le hR.left_mem.2 hR.right_mem.2
  have hu₀ := hR.left_eq_or_mem hγ
  have hv₀ := hR.right_eq_or_mem hγ
  have side : ∀ {e w}, e ∈ T.edgeHits (δ i) → e ∈ Icc u v → w ∈ Icc (-1 : ℝ) 1 →
      z e = sidePath k ((1 + w) / 2) → |w| < 1 ∧ z e ∈ stdTriangleSide k := by
    intro e w heH heI hw hwe
    have hb : (1 + w) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hm := (hγ.notMem_marked e heH.1)
    rw [← hp.face_eq e heI, hwe] at hm
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hb with h | h | h
    · exact (hm (by rw [h]; simpa [sidePath] using T.face_vertex_mem_marked f k)).elim
    · exact (hm (by rw [h]; simpa [sidePath] using T.face_vertex_mem_marked f (k + 1))).elim
    · exact ⟨abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩,
        hwe ▸ sidePath_image k ▸ mem_image_of_mem _ h⟩
  have huI : u ∈ Icc u v := left_mem_Icc.2 hp.lt.le
  have hvI : v ∈ Icc u v := right_mem_Icc.2 hp.lt.le
  -- the other side of the edge
  have hsk : ∀ {p : Fin T.numFaces × Fin 3} {e}, p.1 = f → z e ∈ stdTriangleSide p.2 →
      z e ∈ stdTriangleSide k → p = (f, k) := fun h₁ h₂ h₃ => Prod.ext h₁ (by_contra fun hne =>
    disjoint_left.1 (disjoint_stdTriangleSide hne) h₂ h₃)
  have before : u ∈ T.edgeHits (δ i) → ∃ q : Fin T.numFaces × Fin 3, q ≠ (f, k) ∧
      T.side q.1 q.2 = T.side f k ∧
      ∀ᶠ s in 𝓝[<] u, δ i s ∈ T.face q.1 '' stdTriangleSector q.2 := fun huH => by
    obtain ⟨p, q, hne, hs, -, hl, hr⟩ := (hδ.isTransverse i).2 u huH
    obtain ⟨h₁, h₂⟩ := hp.left_side huH hr
    obtain rfl := hsk h₁ h₂ (side huH huI hR.left_mem hR.left_eq).2
    exact ⟨p, hne, hs, hl⟩
  have after : v ∈ T.edgeHits (δ i) → ∃ q : Fin T.numFaces × Fin 3, q ≠ (f, k) ∧
      T.side q.1 q.2 = T.side f k ∧
      ∀ᶠ s in 𝓝[>] v, δ i s ∈ T.face q.1 '' stdTriangleSector q.2 := fun hvH => by
    obtain ⟨p, q, hne, hs, -, hl, hr⟩ := (hδ.isTransverse i).2 v hvH
    obtain ⟨h₁, h₂⟩ := hp.right_side hvH hl
    obtain rfl := hsk h₁ h₂ (side hvH hvI hR.right_mem hR.right_eq).2
    exact ⟨q, hne.symm, hs.symm, hr⟩
  obtain ⟨q, hne, hq⟩ : ∃ q : Fin T.numFaces × Fin 3, q ≠ (f, k) ∧ T.side q.1 q.2 = T.side f k :=
    hR.hit.elim (fun h => (before h).imp fun _ h => ⟨h.1, h.2.1⟩)
      fun h => (after h).imp fun _ h => ⟨h.1, h.2.1⟩
  set Q := T.face q.1 '' stdTriangleSector q.2
  have hqu : ∀ {q' : Fin T.numFaces × Fin 3}, q' ≠ (f, k) → T.side q'.1 q'.2 = T.side f k →
      q' = q := fun h h' => T.gluing.eq_of_third_dart (p := (f, k)) h' hq h hne
  have hleft : ∀ᶠ s in 𝓝[<] u, 0 < s → δ i s ∈ Q := by
    rcases hu₀ with h | h
    · subst h
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0) h0
      linarith
    · obtain ⟨q', h₁, h₂, h₃⟩ := before h
      obtain rfl := hqu h₁ h₂
      exact h₃.mono fun s hs _ => hs
  have hright : ∀ᶠ s in 𝓝[>] v, s < 1 → δ i s ∈ Q := by
    rcases hv₀ with h | h
    · subst h
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) h1
      linarith
    · obtain ⟨q', h₁, h₂, h₃⟩ := after h
      obtain rfl := hqu h₁ h₂
      exact h₃.mono fun s hs _ => hs
  obtain ⟨a, hau, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hleft
  obtain ⟨b, hvb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hright
  -- the set to be kept
  set K : Set S.carrier :=
    ⋃ j, δ j '' (if j = i then Icc 0 1 \ Ioo a b else Icc 0 1)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => by
    split_ifs
    · exact (((isCompact_Icc).diff isOpen_Ioo).image_of_continuousOn
        ((hδ.isMarkedPath j).continuousOn.mono sdiff_subset)).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (hδ.isMarkedPath j).continuousOn).isClosed
  have hKsub : ∀ x ∈ K, ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, δ j t = x := by
    intro x hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    refine ⟨j, t, ?_, rfl⟩
    split_ifs at ht
    exacts [ht.1, ht]
  have hnotK : ∀ {s}, s ∈ Ioo (0 : ℝ) 1 → s ∈ Ioo a b → δ i s ∉ K := by
    intro s hs hsab hmem
    obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 hmem
    obtain ⟨rfl, rfl⟩ := hδ.eq_of_apply_eq hs (by split_ifs at ht; exacts [ht.1, ht]) e
    rw [if_pos rfl] at ht
    exact ht.2 hsab
  have hend : ∀ {X}, X = min A B ∨ X = max A B → |X| < 1 →
      T.face f (sidePath k ((1 + X) / 2)) ∉ K := by
    intro X hX hX1
    have hX' : X = A ∨ X = B := by
      rcases hX with rfl | rfl
      exacts [(min_choice A B).imp id id, (max_choice A B).imp id id]
    have key : ∀ {e w}, e ∈ Icc u v → z e = sidePath k ((1 + w) / 2) → |w| < 1 →
        T.face f (sidePath k ((1 + w) / 2)) ∉ K := by
      intro e w heI hwe hw
      rw [← hwe, hp.face_eq e heI]
      refine hnotK ?_ ⟨hau.trans_le heI.1, heI.2.trans_lt hvb⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (Icc_subset_Icc hp.nonneg hp.le_one heI)
        with h | h | h
      rotate_left 2
      · exact h
      all_goals
        exfalso
        have hm : δ i e ∈ S.marked := by
          subst h; first | exact hγ.zero_mem | exact hγ.one_mem
        rw [← hp.face_eq e heI, hwe] at hm
        obtain ⟨t, ht, e'⟩ := (T.face_side f k).mapsTo (sidePath_image k ▸ mem_image_of_mem _
          (show (1 + w) / 2 ∈ Ioo (0 : ℝ) 1 from
            ⟨by linarith [(abs_lt.1 hw).1], by linarith [(abs_lt.1 hw).2]⟩))
        exact (T.edge _).notMem_marked t ht (e' ▸ hm)
    rcases hX' with rfl | rfl
    exacts [key huI hR.left_eq hX1, key hvI hR.right_eq hX1]
  obtain ⟨α, hα₁, hα₂, hα₃, hαfree⟩ : ∃ α, -1 ≤ α ∧ α ≤ min A B ∧ (-1 < min A B → α < min A B) ∧
      ∀ x ∈ Ioc α (min A B), |x| < 1 ∧ T.face f (sidePath k ((1 + x) / 2)) ∉ K := by
    rcases hlo.eq_or_lt with h | h
    · exact ⟨-1, le_rfl, h.le, fun h' => absurd h h'.ne, fun x hx =>
        absurd hx.1 (by linarith [hx.2])⟩
    · have hX1 : |min A B| < 1 := abs_lt.2 ⟨h, (min_lt_max.2 hAB).trans_le hhi⟩
      obtain ⟨ε, hε, hroom⟩ := exists_room hK hX1 (hend (.inl rfl) hX1)
      refine ⟨max (-1) (min A B - ε), le_max_left _ _, max_le hlo (by linarith),
        fun h' => max_lt h' (by linarith), fun x hx => hroom x (abs_lt.2 ⟨?_, ?_⟩)⟩
      · linarith [(le_max_right (-1) (min A B - ε)).trans_lt hx.1]
      · linarith [hx.2]
  obtain ⟨β, hβ₁, hβ₂, hβ₃, hβfree⟩ : ∃ β, β ≤ 1 ∧ max A B ≤ β ∧ (max A B < 1 → max A B < β) ∧
      ∀ x ∈ Ico (max A B) β, |x| < 1 ∧ T.face f (sidePath k ((1 + x) / 2)) ∉ K := by
    rcases hhi.eq_or_lt with h | h
    · exact ⟨1, le_rfl, h.le, fun h' => absurd h h'.ne, fun x hx =>
        absurd hx.2 (by linarith [hx.1])⟩
    · have hX1 : |max A B| < 1 := abs_lt.2 ⟨hlo.trans_lt (min_lt_max.2 hAB), h⟩
      obtain ⟨ε, hε, hroom⟩ := exists_room hK hX1 (hend (.inr rfl) hX1)
      refine ⟨min 1 (max A B + ε), min_le_left _ _, le_min hhi (by linarith),
        fun h' => lt_min h' (by linarith), fun x hx => hroom x (abs_lt.2 ⟨?_, ?_⟩)⟩
      · linarith [hx.1]
      · linarith [hx.2.trans_le (min_le_right 1 (max A B + ε))]
  have hzero : ∀ x ∉ Ioo (min A B) (max A B), lensHeight A B x = 0 := fun x hx =>
    lensHeight_eq_zero hx
  have hαβ : α < β := hα₂.trans_lt ((min_lt_max.2 hAB).trans_le hβ₂)
  obtain ⟨ψ, hψ, hψK, hψQ, hψcol⟩ := T.exists_pushAcross hq hne hK hαβ
    (continuous_lensHeight A B) (hzero α fun h' => hα₂.not_gt h'.1)
    (hzero β fun h' => hβ₂.not_gt h'.2)
    (fun x hx => ⟨lensHeight_nonneg A B x, abs_add_lensHeight_lt hR.left_mem hR.right_mem
      (abs_lt.2 ⟨hα₁.trans_lt hx.1, hx.2.trans_le hβ₁⟩)⟩)
    (fun x hx y hy hmem => by
      have hx1 : |x| < 1 := abs_lt.2 ⟨hα₁.trans_lt hx.1, hx.2.trans_le hβ₁⟩
      by_cases hxI : x ∈ Ioo (min A B) (max A B)
      · rcases hy.2.lt_or_eq with hlt | rfl
        · obtain ⟨j, t, ht, e⟩ := hKsub _ hmem
          have ht' : t ∈ Ioo (0 : ℝ) 1 := by
            rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h' | h' | h'
            rotate_left 2
            · exact h'
            all_goals
              exfalso
              have hm : T.face f (diamondPoint k id x y) ∈ S.marked := by
                rw [← e, h']
                first | exact (hδ.isMarkedPath j).zero_mem | exact (hδ.isMarkedPath j).one_mem
              rcases hy.1.eq_or_lt with h0 | h0
              · rw [← h0, diamondPoint_zero k hx1.le] at hm
                obtain ⟨t, ht, e'⟩ := (T.face_side f k).mapsTo
                  (sidePath_image k ▸ mem_image_of_mem _ (hR.half_mem_Ioo hxI))
                exact (T.edge _).notMem_marked t ht (e' ▸ hm)
              · have hl : |x| + y < 1 := by
                  linarith [abs_add_lensHeight_lt hR.left_mem hR.right_mem hx1]
                exact T.notMem_marked f _ ((diamondPoint_mem_sector_iff k (bijOn_id _)
                  (.inl ⟨rfl, rfl⟩) hl.le h0).2 hl).1 hm
          exact hR.lens_free hδ hlens hM ht' hxI ⟨hy.1, hlt⟩ e
        · obtain ⟨s, hs, e⟩ := hlens.superset ⟨x, hxI, rfl⟩
          dsimp only at e
          rw [← e, hp.face_eq s (Ioo_subset_Icc_self hs)] at hmem
          exact hnotK (hp.Ioo_subset hs) ⟨hau.trans hs.1, hs.2.trans hvb⟩ hmem
      · rw [hzero x hxI] at hy
        obtain rfl : y = 0 := le_antisymm hy.2 hy.1
        rw [diamondPoint_zero k hx1.le] at hmem
        rcases not_and_or.1 hxI with h' | h'
        · exact (hαfree x ⟨hx.1, not_lt.1 h'⟩).2 hmem
        · exact (hβfree x ⟨not_lt.1 h', hx.2⟩).2 hmem)
  have hQedge : ∀ {x}, x ∈ Q → ∀ n, x ∉ (T.edge n).inner := by
    rintro _ ⟨w, hw, rfl⟩ n hn
    exact disjoint_left.1 (T.edge_face_disjoint n q.1) hn ⟨w, hw.1, rfl⟩
  -- the points of the column
  have hcol : ∀ s ∈ Icc u v, s ∈ Ioo (0 : ℝ) 1 → ψ (δ i s) ∈ Q := by
    intro s hs hs01
    rw [← hp.face_eq s hs]
    have endcase : ∀ {w}, (w = A ∨ w = B) → s ∈ T.edgeHits (δ i) → w ∈ Icc (-1 : ℝ) 1 →
        z s = sidePath k ((1 + w) / 2) → ψ (T.face f (z s)) ∈ Q := by
      intro w hwAB hsH hw hwe
      obtain ⟨hw1, -⟩ := side hsH hs hw hwe
      obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw1
      have hwm : w = min A B ∨ w = max A B := by
        rcases hwAB with e | e <;> rcases le_total A B with h'' | h'' <;> simp [e, h'']
      have hlt := min_lt_max.2 hAB
      have hle := hzero w fun h' =>
        hwm.elim (fun e => h'.1.ne' e) fun e => h'.2.ne e
      have hwI : w ∈ Ioo α β := by
        rcases hwm with rfl | rfl
        exacts [⟨hα₃ hw₁, hlt.trans_le hβ₂⟩, ⟨hα₂.trans_lt hlt, hβ₃ hw₂⟩]
      have := hψcol w hwI 0 ⟨le_rfl, hle.ge⟩
      rwa [diamondPoint_zero k hw1.le, id, ← hwe] at this
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with h' | h' | h'
    · subst h'
      exact endcase (.inl rfl) (hu₀.resolve_left hs01.1.ne') hR.left_mem hR.left_eq
    · subst h'
      exact endcase (.inr rfl) (hv₀.resolve_left hs01.2.ne) hR.right_mem hR.right_eq
    · obtain ⟨x, hx, hxe⟩ := hlens.subset (mem_image_of_mem z h')
      rw [← hxe]
      exact hψcol x ⟨hα₂.trans_lt hx.1, hx.2.trans_le hβ₂⟩ _
        ⟨lensHeight_nonneg A B x, le_rfl⟩
  -- all other points stay or move inside the other sector
  have hstay : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, ¬(j = i ∧ s ∈ Icc u v) →
      ψ (δ j s) = δ j s ∨ δ j s ∈ Q ∧ ψ (δ j s) ∈ Q := by
    intro j s hs hnot
    by_cases hsQ : δ j s ∈ Q
    · exact .inr ⟨hsQ, hψQ hsQ⟩
    refine .inl (hψK _ (mem_iUnion.2 ⟨j, s, ?_, rfl⟩) hsQ)
    split_ifs with hji
    · subst hji
      refine ⟨Ioo_subset_Icc_self hs, fun hsab => hsQ ?_⟩
      rcases lt_or_ge s u with h' | h'
      · exact ha ⟨hsab.1, h'⟩ hs.1
      · exact hb ⟨not_le.1 fun h'' => hnot ⟨rfl, h', h''⟩, hsab.2⟩ hs.2
    · exact Ioo_subset_Icc_self hs
  have hhits : ∀ j, T.edgeHits (ψ ∘ δ j) =
      {t ∈ T.edgeHits (δ j) | ¬(j = i ∧ t ∈ Icc u v)} := by
    intro j
    ext t
    constructor
    · rintro ⟨ht, n, hn⟩
      by_cases hcase : j = i ∧ t ∈ Icc u v
      · obtain ⟨rfl, htI⟩ := hcase
        exact absurd hn (hQedge (hcol t htI ht) n)
      · rcases hstay j t ht hcase with e | ⟨-, e⟩
        · exact ⟨⟨ht, n, e ▸ hn⟩, hcase⟩
        · exact absurd hn (hQedge e n)
    · rintro ⟨⟨ht, n, hn⟩, hcase⟩
      rcases hstay j t ht hcase with e | ⟨e, -⟩
      · exact ⟨ht, n, show ψ (δ j t) ∈ _ from e.symm ▸ hn⟩
      · exact absurd hn (hQedge e n)
  refine ⟨ψ, hψ, hδ.comp hψ fun j => ⟨?_, fun t ht => ?_⟩, ?_⟩
  · rw [hhits j]
    exact (hδ.isTransverse j).1.subset fun t ht => ht.1
  · rw [hhits j] at ht
    obtain ⟨ht, hcase⟩ := ht
    obtain ⟨p, p', hpp, hs, hm, hl, hr⟩ := (hδ.isTransverse j).2 t ht
    have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 ∧ ¬(j = i ∧ s ∈ Icc u v) := by
      refine Filter.Eventually.and (isOpen_Ioo.mem_nhds ht.1) ?_
      by_cases hji : j = i
      · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds fun h' => hcase ⟨hji, h'⟩] with s hs
        exact fun h' => hs h'.2
      · exact .of_forall fun s h' => hji h'.1
    have germ : ∀ {r : Fin T.numFaces × Fin 3} {l : Filter ℝ}, l ≤ 𝓝 t →
        (∀ᶠ s in l, δ j s ∈ T.face r.1 '' stdTriangleSector r.2) →
        ∀ᶠ s in l, (ψ ∘ δ j) s ∈ T.face r.1 '' stdTriangleSector r.2 := by
      intro r l hle hgerm
      filter_upwards [hgerm, hev.filter_mono hle] with s hs hs'
      rcases hstay j s hs'.1 hs'.2 with e | ⟨e, e'⟩
      · rwa [Function.comp_apply, e]
      · obtain ⟨w, hw, hwe⟩ := hs
        obtain ⟨w', hw', hwe'⟩ := e
        obtain ⟨e₁, e₂⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) hw'.1
          (hwe.trans hwe'.symm)
        obtain rfl : r = q := Prod.ext e₁
          (stdTriangleSector_inj hw (stdTriangleSector_subset_closedSector _ (e₂ ▸ hw')))
        exact e'
    refine ⟨p, p', hpp, hs, ?_, germ nhdsWithin_le_nhds hl, germ nhdsWithin_le_nhds hr⟩
    rcases hstay j t ht.1 hcase with e | ⟨e, -⟩
    · rwa [Function.comp_apply, e]
    · exact absurd hm (hQedge e _)
  · refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [hhits j]
      exact ncard_le_ncard (fun t ht => ht.1) (hδ.isTransverse j).1
    · rw [hhits i]
      refine ncard_lt_ncard ((ssubset_iff_of_subset fun t ht => ht.1).2 ?_) (hδ.isTransverse i).1
      rcases hR.hit with h' | h'
      exacts [⟨u, h', fun h'' => h''.2 ⟨rfl, huI⟩⟩, ⟨v, h', fun h'' => h''.2 ⟨rfl, hvI⟩⟩]

/-- A return over a segment leads to fewer hits. -/
lemma IsSegmentReturn.exists_fewer [Fintype ι] (hR : T.IsSegmentReturn (δ i) f k u v z A B)
    (hδ : T.IsChordFamily δ) :
    ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      T.IsChordFamily (fun j => ψ ∘ δ j) ∧
      ∑ j, (T.edgeHits (ψ ∘ δ j)).ncard < ∑ j, (T.edgeHits (δ j)).ncard := by
  induction hm : (T.innerHits δ f k A B).ncard using Nat.strong_induction_on
    generalizing δ i u v z A B with
  | _ m ih =>
    obtain ⟨ψ, hψ, hδ', hh, hM, z', hR', hlens⟩ := hR.exists_straighten hδ
    obtain ⟨φ, hφ, hfam, hlt⟩ : ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
        T.IsChordFamily (fun j => φ ∘ ψ ∘ δ j) ∧
        ∑ j, (T.edgeHits (φ ∘ ψ ∘ δ j)).ncard < ∑ j, (T.edgeHits (ψ ∘ δ j)).ncard := by
      rcases eq_empty_or_nonempty (T.innerHits (fun j => ψ ∘ δ j) f k A B) with h | ⟨p, hp⟩
      · exact hR'.exists_fewer_of_free (δ := fun j => ψ ∘ δ j) (i := i) hδ' hlens h
      · obtain ⟨j, u', v', w, A', B', hR'', hsub⟩ :=
          hR'.exists_shorter (δ := fun j => ψ ∘ δ j) (i := i) hδ' hlens hp
        refine ih _ ?_ hR'' hδ' rfl
        rw [← hm, ← hM]
        exact ncard_lt_ncard hsub (hδ'.finite_innerHits f k A B)
    refine ⟨ψ.trans φ, hψ.trans hφ, hfam, ?_⟩
    simp only [hh] at hlt
    exact hlt

/-- A chord family is isotoped off all open edges. -/
lemma IsChordFamily.exists_edgeHits_eq_empty [Fintype ι] (hδ : T.IsChordFamily δ) :
    ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      ∀ i, T.edgeHits (ψ ∘ δ i) = ∅ := by
  induction hn : ∑ j, (T.edgeHits (δ j)).ncard using Nat.strong_induction_on generalizing δ with
  | _ n ih =>
    by_cases h : ∀ i, T.edgeHits (δ i) = ∅
    · exact ⟨Homeomorph.refl _, .refl, h⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨G, c, c', hG, he⟩ := hδ.exists_lift i
    obtain ⟨f, k, u, v, z, hp, ⟨a, ha, hu⟩, ⟨b, hb, hv⟩, hor⟩ := exists_isReturn
      (hδ.isMarkedPath i) (hδ.isTransverse i) hG he hi
    have hR : T.IsSegmentReturn (δ i) f k u v z (2 * a - 1) (2 * b - 1) :=
      ⟨hp, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩,
        by rw [← hu]; ring_nf, by rw [← hv]; ring_nf, hor⟩
    obtain ⟨φ, hφ, hδ', hlt⟩ := hR.exists_fewer hδ
    obtain ⟨ψ, hψ, hempty⟩ := ih _ (hn ▸ hlt) hδ' rfl
    exact ⟨φ.trans ψ, hφ.trans hψ, hempty⟩

/-- **Descent**: the interior edges of a triangulation whose lifts join the ends of Farey edges,
once transverse to another triangulation, are isotoped off all open edges of that one. -/
theorem exists_isIsotopicToId_forall_edgeHits_eq_empty (T T' : IdealTriangulation S)
    (hch : ∀ i, (T'.edge i).IsInterior → ∃ G c c',
      T.LiftJoins T.fareyCocycle (T'.edge i) G c c' ∧
        FareyCusp.IsEdge (T.cuspFarey c) (T.cuspFarey c'))
    {φ : S.carrier ≃ₜ S.carrier} (hφ : MarkedSurface.IsIsotopicToId φ)
    (htr : ∀ i, (T'.edge i).IsInterior → T.IsTransverse (φ ∘ T'.edge i)) :
    ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      ∀ i, (T'.edge i).IsInterior → T.edgeHits (ψ ∘ T'.edge i) = ∅ := by
  classical
  have hδ : T.IsChordFamily fun i : {i // (T'.edge i).IsInterior} => φ ∘ T'.edge i.1 :=
    { isMarkedPath := fun i =>
        ((T'.edge i.1).isMarkedPath).comp φ fun _ hp => hφ.apply_marked hp
      isTransverse := fun i => htr i.1 i.2
      disjoint := fun i j hij => by
        simp only [image_comp]
        exact (disjoint_image_iff φ.injective).2
          (T'.edge_disjoint fun h => hij (Subtype.ext h))
      exists_lift := fun i => by
        obtain ⟨G, c, c', h, he⟩ := hch i.1 i.2
        obtain ⟨G', h'⟩ := h.exists_comp_isotopicToId ((T'.edge i.1).isMarkedPath) hφ
        exact ⟨G', c, c', h', he⟩ }
  obtain ⟨ψ, hψ, hempty⟩ := hδ.exists_edgeHits_eq_empty
  exact ⟨φ.trans ψ, hφ.trans hψ, fun i hi => hempty ⟨i, hi⟩⟩

end Canon.IdealTriangulation

end
