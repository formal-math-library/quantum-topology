/-
Drawings that are deformed to each other in the plane are joined by moves.
-/
import Canon.Lemmas.PlaneMaps.Deform.TurnStar
import Canon.Lemmas.PlaneMaps.Webs.HalfPlane
import Canon.Lemmas.PlaneMaps.Webs.Views
import Canon.Lemmas.Skein.Spider.Drawn
import Canon.Lemmas.Skein.Spider.Labels

/-!
# Deformations in the plane

Drawings of coloured graphs that are deformed to each other in the plane are joined by moves: they
are read as planar webs, with names for their colours and vertices.

## Main results

* `CategoryTheory.PivotalCategoryB.exists_webNames`: there are names for finitely many colours and
  vertices.
* `CategoryTheory.PivotalCategoryB.wordPart_eq_of_carriesDrawing`
-/

open CategoryTheory MonoidalCategory StringDiagram Skein Skein.PlanarWebSignature Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB

open GraphMarks GraphParts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {K : Empty → SignedCoupon obj}

/-- There are finitely many strands in a row. -/
theorem finite_rowArrows (a : List (L × Bool)) (f g : ℕ → ℂ) : (rowArrows a f g).Finite := by
  refine ((finite_lt_nat a.length).image fun i => ((a[i]?).map fun e =>
    (e.1, bif e.2 then (f i, g i) else (g i, f i)))).preimage (f := some)
      (Option.some_injective _).injOn |>.subset ?_
  rintro _ ⟨i, e, he, rfl⟩
  exact ⟨i, (List.getElem?_eq_some_iff.1 he).1, by simp [he]⟩

/-- There are finitely many strands in a drawing. -/
theorem finite_drawnArrows {a : Drawings K} : ∀ {b : Drawings K} (D : a ⟶ b),
    (drawnArrows K D).Finite
  | _, .nil => finite_empty
  | _, .cons D _ => ((finite_drawnArrows D).union (finite_rowArrows _ _ _)).union
    (finite_rowArrows _ _ _)

/-- The colours of the ends at the vertices are those of strands. -/
theorem exists_mem_drawnArrows {a : Drawings K} : ∀ {b : Drawings K} (D : a ⟶ b),
    ∀ t ∈ drawnStars K D, ∀ e ∈ t.2.1.1, ∃ s ∈ drawnArrows K D, s.1 = e.1
  | _, .nil, _, ht, _, _ => absurd ht List.not_mem_nil
  | _, .cons D ⟨(P, .inl v, Q), h, h'⟩, t, ht, e, he => by
    obtain ht | ht := List.mem_append.1 ht
    · obtain ⟨s, hs, hse⟩ := exists_mem_drawnArrows D t ht e he
      exact ⟨s, .inl (.inl hs), hse⟩
    · obtain rfl := List.mem_singleton.1 ht
      subst h'
      have he' : e ∈ P ++ (v.1 ++ Q) := by simp [show e ∈ v.1 from he]
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he'
      exact ⟨_, .inr ⟨i, e, hi, rfl⟩, rfl⟩
  | _, .cons D ⟨(_, .inr _, _), _⟩, t, ht, e, he => by
    obtain ⟨s, hs, hse⟩ := exists_mem_drawnArrows D t ht e he
    exact ⟨s, .inl (.inl hs), hse⟩

variable [PivotalCategoryB C]

/-- The ends of a vertex read from another first end. -/
theorem fst_iterate_turnStar (n : ℕ) (v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) :
    ((turnStar K)^[n] v).1 = v.1.rotate n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    obtain ⟨_ | ⟨⟨x, b⟩, l⟩, φ⟩ := v
    · simp [turnStar]
    · simp [turnStar]

/-- Names for finitely many colours and vertices. -/
theorem exists_webNames {P : Set L} (hP : P.Finite)
    (S : List (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a)))) : ∃ N : WebNames K,
      Nonempty N.sig.Vertex ∧ (∀ c ∈ P, ∀ i, (c, i) ∈ range N.letter) ∧
        ∀ v ∈ S, (∀ e ∈ v.1, e.1 ∈ P) → v ∈ range N.star := by
  have := hP.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  let letter : Fin n × Bool → L × Bool := fun c => (e.symm c.1, c.2)
  have hletter : ∀ c ∈ P, ∀ i, (c, i) ∈ range letter := fun c hc i =>
    ⟨(e ⟨c, hc⟩, i), by simp [letter]⟩
  let f : ℕ → Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a)) := fun k =>
    S.getD k ⟨[], 𝟙 _⟩
  have hper : ∀ v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a)),
      Function.IsPeriodicPt (turnStar K) (v.1.length - 1 + 1) v := by
    intro v
    by_cases h : v.1 = []
    · obtain ⟨_, φ⟩ := v
      subst h
      rfl
    · rw [Nat.sub_add_cancel (List.length_pos_iff.2 h)]
      exact iterate_turnStar K v
  let S₀ := ofLabels (fun c : Fin n × Bool => (c.1, !c.2)) (fun c => by simp)
    fun u => {k : ℕ // (f k).1 = u.map letter}
  let N : WebNames K :=
    { sig := S₀
      letter := letter
      letter_injective := fun c d h => _root_.Prod.ext
        (e.symm.injective (Subtype.ext (congrArg _root_.Prod.fst h)))
        (congrArg (fun a : L × Bool => a.2) h)
      letter_dual := fun _ => rfl
      star := fun v => (turnStar K)^[v.2.2] (f v.2.1)
      fst_star := fun v => (fst_iterate_turnStar _ _).trans
        ((congrArg (·.rotate v.2.2) v.2.1.2).trans (List.map_rotate letter v.1 v.2.2).symm)
      star_turn := fun v => by
        have h := (hper (f v.2.1)).iterate_mod_apply (v.2.2 + 1)
        rw [v.2.1.2, List.length_map, Function.iterate_succ_apply'] at h
        refine Eq.trans ?_ h
        exact congrArg (fun w : S₀.Vertex => (turnStar K)^[w.2.2] (f w.2.1))
          (nextEdge_iterate v 1) }
  refine ⟨N, ⟨⟨[], ⟨S.length, by simp [f]⟩, 0⟩⟩, hletter, fun v hv hP => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hu : ∀ a : List (L × Bool), (∀ e ∈ a, e.1 ∈ P) →
      ∃ u : List (Fin n × Bool), a = u.map letter := by
    intro a ha
    induction a with
    | nil => exact ⟨[], rfl⟩
    | cons x a ih =>
      obtain ⟨u, hu⟩ := ih fun e he => ha e (List.mem_cons_of_mem _ he)
      obtain ⟨c, hc⟩ := hletter x.1 (ha x List.mem_cons_self) x.2
      exact ⟨c :: u, by rw [List.map_cons, hu, hc]⟩
  obtain ⟨u, hu⟩ := hu _ hP
  have hfk : f k = S[k] := by simp [f, hk]
  exact ⟨⟨u, ⟨k, by rw [hfk, hu]⟩, 0⟩, hfk⟩

namespace WebNames

/-- A turned name stands for the turned vertex. -/
theorem star_iterate (N : WebNames K) (n : ℕ) (w : N.sig.Vertex) :
    N.star (N.sig.turn^[n] w) = (turnStar K)^[n] (N.star w) :=
  (Function.Semiconj.iterate_right (f := N.star) N.star_turn n) w

variable {N : WebNames K} {d d' : N.sig.Web [] []}

/-- A closed web lies below the top. -/
theorem im_neg_of_mem_drawing {z : ℂ} (hz : z ∈ drawing d.1) : z.im < 0 := by
  refine (im_nonpos_of_mem_drawing hz).lt_of_ne fun h => ?_
  obtain ⟨i, -, -, c, hc, -⟩ := exists_top d hz h
  simp at hc

/-- **A deformation of the plane that carries the marks of the strands, and the vertices with their
legs, joins closed webs by moves.** -/
theorem isotopic_of_marks {Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΨ : (Homeomorph.refl _).IsotopicB Ψ)
    (h : Ψ OnePoint.infty = OnePoint.infty)
    (hA : Mark.map Ψ '' arrowMarks (obj := obj) (N.arrows d.1) = arrowMarks (N.arrows d'.1))
    (hS : ∀ T ∈ labels d.1, ∃ T' ∈ labels d'.1, ∃ k, Ψ T.1 = T'.1 ∧ T'.2 = N.sig.turn^[k] T.2 ∧
      ∀ i < (N.sig.legs T.2).length, Filter.map Ψ (segmentGerm T.1
        (T.1 + legDirection (N.sig.legs T.2).length ((i + k) % (N.sig.legs T.2).length))) =
          segmentGerm T'.1 (T'.1 + legDirection (N.sig.legs T.2).length i))
    (hS' : ∀ T' ∈ labels d'.1, ∃ T ∈ labels d.1, Ψ T.1 = T'.1) : Isotopic d d' := by
  have hseg : ∀ e : N.sig.Web [] [], ∀ z ∈ ⋃ T ∈ strands e.1, segment ℝ T.1 T.2.1,
      z ∈ drawing e.1 := fun e z hz => drawing_eq_union e.1 ▸ .inl hz
  have hlow : ∀ z ∈ drawing d.1, Ψ z ∈ ((↑) : ℂ → OnePoint ℂ) '' {w | w.im < 0} := by
    intro z hz
    obtain hz | hz := drawing_eq_union d.1 ▸ hz
    · have h₁ := image_segments (obj := obj) ((finite_strands d.1).image _)
        ((finite_strands d'.1).image _) (ne_of_mem_arrows d) (ne_of_mem_arrows d') hA
      rw [← arrows, ← arrows, biUnion_arrows, biUnion_arrows] at h₁
      obtain ⟨w, hw, e⟩ := h₁.subset (mem_image_of_mem _ (mem_image_of_mem _ hz))
      exact ⟨w, im_neg_of_mem_drawing (hseg d' w hw), e⟩
    · obtain ⟨v, hv⟩ := (mem_nodes_iff_exists_labels d).1 hz
      obtain ⟨T', hT', k, e, -⟩ := hS _ hv
      exact ⟨T'.1, (im_le_of_mem_labels hT').trans_lt (by norm_num), e.symm⟩
  let U : Set ℂ :=
    {z | z.im < 0} ∩ (fun z : ℂ => Ψ z) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' {w | w.im < 0})
  have hlt : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hU : IsOpen U := hlt.inter ((OnePoint.isOpenEmbedding_coe.isOpenMap _ hlt).preimage
    (Ψ.continuous.comp OnePoint.continuous_coe))
  obtain ⟨A, hA₁, hA₂, hA₃⟩ := exists_compact_between (isCompact_drawing d.1) hU
    fun z hz => ⟨im_neg_of_mem_drawing hz, hlow z hz⟩
  obtain ⟨ψ, hfix, hψ⟩ := Homeomorph.exists_fixing_upper hΨ h hA₁ (fun z hz => (hA₃ hz).1)
    fun z hz => (hA₃ hz).2
  have hg : ∀ u ∈ drawing d.1, ∀ q, Filter.map ψ.onePointCongr (segmentGerm u q) =
      Filter.map Ψ (segmentGerm u q) := fun u hu q => Filter.map_congr (Filter.eventually_map.2
    (nhdsWithin_le_nhds (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 (hA₂ hu)) hψ)))
  have hL : ∀ T ∈ labels d.1, T.1 ∈ drawing d.1 := fun T hT =>
    drawing_eq_union d.1 ▸ .inr ((mem_nodes_iff_exists_labels d).2 ⟨T.2, hT⟩)
  have hψL : ∀ T ∈ labels d.1, ∀ z : ℂ, Ψ T.1 = z → ψ T.1 = z := fun T hT z e =>
    OnePoint.coe_injective ((hψ _ (interior_subset (hA₂ (hL T hT)))).trans e)
  refine CarriesLabels.isotopic (ψ := ψ) (carriesLabels_of_marks (obj := obj) hfix ?_ ?_ ?_)
  · rw [← hA]
    refine image_congr fun m hm => ?_
    obtain ⟨a, ha, u, hu, -, rfl⟩ := hm
    exact congrArg (fun F => Sum.inl (a.1, F))
      (hg u (hseg d u (biUnion_arrows d.1 ▸ mem_biUnion ha hu)) _)
  · intro T hT
    obtain ⟨T', hT', k, e, e', hk⟩ := hS T hT
    have h₁ := hψL T hT _ e
    refine ⟨k, ?_, fun i hi => ?_⟩
    · rw [h₁, ← e']
      exact hT'
    · rw [h₁, ← hk i hi]
      exact hg _ (hL T hT) _
  · intro T' hT'
    obtain ⟨T, hT, e⟩ := hS' T' hT'
    exact ⟨T, hT, hψL T hT _ e⟩

end WebNames

/-- **Drawings that are deformed to each other in the plane are joined by moves.** -/
theorem wordPart_eq_of_carriesDrawing {φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hφ : (Homeomorph.refl _).IsotopicB φ) (hφ₀ : φ OnePoint.infty = OnePoint.infty)
    {D D' : drawingRow K [] ⟶ drawingRow K []} (h : CarriesDrawing K φ D D') :
    wordPart K D = wordPart K D' := by
  obtain ⟨N, ⟨w₀⟩, hc, hs⟩ := exists_webNames (K := K)
    (((finite_drawnArrows D).union (finite_drawnArrows D')).image _root_.Prod.fst)
    ((drawnStars K D).map fun t => t.2.1)
  have hinj : ∀ t ∈ drawnStars K D, ∀ t' ∈ drawnStars K D, t.1 = t'.1 → t = t' :=
    fun t ht t' ht' e => List.inj_on_of_nodup_map (nodup_map_fst_drawnStars D) ht ht' e
  -- names for the vertices of the first drawing
  have hnm : ∀ z : OnePoint ℂ, ∃ w : N.sig.Vertex, ∀ t ∈ drawnStars K D, t.1 = z →
      N.star w = t.2.1 := by
    intro z
    by_cases hz : ∃ t ∈ drawnStars K D, t.1 = z
    · obtain ⟨t, ht, rfl⟩ := hz
      obtain ⟨w, hw⟩ := hs t.2.1 (List.mem_map_of_mem ht) fun e he => by
        obtain ⟨a, ha, hae⟩ := exists_mem_drawnArrows D t ht e he
        exact ⟨a, .inl ha, hae⟩
      exact ⟨w, fun t' ht' e => by rw [hw, hinj t' ht' t ht e]⟩
    · exact ⟨w₀, fun t ht e => absurd ⟨t, ht, e⟩ hz⟩
  choose nm hnm using hnm
  -- and for those of the second
  have hnm' : ∀ z : OnePoint ℂ, ∃ w : N.sig.Vertex, ∀ t' ∈ drawnStars K D', t'.1 = z →
      ∃ t ∈ drawnStars K D, ∃ n, φ t.1 = z ∧ w = N.sig.turn^[n] (nm t.1) ∧
        t'.2.1 = (turnStar K)^[n] t.2.1 ∧ t'.2.2 = (t.2.2.rotate n).map (Filter.map φ) := by
    intro z
    by_cases hz : ∃ t ∈ drawnStars K D', t.1 = z
    · obtain ⟨t', ht', rfl⟩ := hz
      obtain ⟨_, ⟨t, ht, n, rfl⟩, e⟩ :=
        h.2.symm.subset (⟨t', ht', 0, by simp⟩ : t' ∈ vertexStars K D')
      refine ⟨N.sig.turn^[n] (nm t.1), fun t'' ht'' e' => ⟨t, ht, n, ?_, rfl, ?_, ?_⟩⟩
      all_goals
        obtain rfl := List.inj_on_of_nodup_map (nodup_map_fst_drawnStars D') ht'' ht' e'
        rw [← e]
        rfl
    · exact ⟨w₀, fun t ht e => absurd ⟨t, ht, e⟩ hz⟩
  choose nm' hnm' using hnm'
  obtain ⟨Θ, s, d, hΘ, hΘ₀, -, h₁⟩ := WebNames.exists_shows nm D le_rfl
    (fun t ht => hnm t.1 t ht rfl) fun a ha i => hc _ (mem_image_of_mem _ (.inl ha)) i
  obtain ⟨Θ', s', d', hΘ', hΘ₀', -, h₂⟩ := WebNames.exists_shows nm' D' le_rfl
    (fun t' ht' => by
      obtain ⟨t, ht, n, -, hw, hv, -⟩ := hnm' t'.1 t' ht' rfl
      rw [hw, hv, N.star_iterate, hnm _ t ht rfl])
    fun a ha i => hc _ (mem_image_of_mem _ (.inr ha)) i
  obtain rfl := List.map_eq_nil_iff.1 h₁.ends_eq
  obtain rfl := List.map_eq_nil_iff.1 h₂.ends_eq
  have hΨ₀ : (Θ.symm.trans (φ.trans Θ')) OnePoint.infty = OnePoint.infty := by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Θ.symm_apply_eq.2 hΘ₀.symm, hφ₀, hΘ₀']
  have hmarks : Mark.map (Θ.symm.trans (φ.trans Θ')) '' arrowMarks (obj := obj) (N.arrows d) =
      arrowMarks (N.arrows d') := by
    have h₃ : Mark.map φ '' arrowMarks (obj := obj) (drawnArrows K D) =
        arrowMarks (drawnArrows K D') := by
      rw [arrowMarks_drawnArrows, arrowMarks_drawnArrows, ← h.1, image_image, image_image]
      rfl
    rw [image_trans, image_trans, image_symm h₁.strands, h₃, h₂.strands]
  have hstar : ∀ t ∈ drawnStars K D, ∀ t' ∈ drawnStars K D', φ t.1 = t'.1 → ∃ n,
      nm' t'.1 = N.sig.turn^[n] (nm t.1) ∧ t'.2.2 = (t.2.2.rotate n).map (Filter.map φ) := by
    intro t ht t' ht' e
    obtain ⟨t₁, ht₁, n, e₁, hw, -, hg⟩ := hnm' t'.1 t' ht' rfl
    obtain rfl := hinj t₁ ht₁ t ht (φ.injective (e₁.trans e.symm))
    exact ⟨n, hw, hg⟩
  have hiso := WebNames.isotopic_of_marks (obj := obj) (d := ⟨d, h₁.isWeb⟩) (d' := ⟨d', h₂.isWeb⟩)
    (hΘ.refl_symm.trans_homeomorph (hφ.trans_homeomorph hΘ')) hΨ₀ hmarks ?_ ?_
  · have hv := WebNames.value_eq_of_isotopic hiso
    exact ((h₁.value_eq.trans (layersValue_pieceValue K D)).symm.trans (congrArg (· ≫ _) hv)).trans
      (h₂.value_eq.trans (layersValue_pieceValue K D'))
  · intro T hT
    obtain ⟨t, ht, e⟩ := h₁.stars.symm.subset (mem_image_of_mem _ hT)
    obtain ⟨t', ht', n', e'⟩ := h.2.subset (mem_image_of_mem _ ⟨t, ht, 0, rfl⟩)
    obtain ⟨n, hw, hg⟩ := hstar t ht t' ht' (congrArg _root_.Prod.fst e')
    obtain ⟨T', hT', e''⟩ := h₂.stars.subset (mem_image_of_mem _ ht')
    have hT₁ : Θ t.1 = T.1 := congrArg _root_.Prod.fst e
    have hT₂ : nm t.1 = T.2 := congrArg (fun a => a.2.1) e
    have hT₃ : t.2.2.map (Filter.map Θ) = (N.starOf T).2.2 := congrArg (fun a => a.2.2) e
    have hT₁' : T'.1 = Θ' t'.1 := congrArg _root_.Prod.fst e''
    have hT₂' : T'.2 = nm' t'.1 := congrArg (fun a => a.2.1) e''
    have hT₃' : (N.starOf T').2.2 = t'.2.2.map (Filter.map Θ') := congrArg (fun a => a.2.2) e''
    have hT₄ : T'.2 = N.sig.turn^[n] T.2 := by rw [hT₂', hw, hT₂]
    refine ⟨T', hT', n, ?_, hT₄, fun i hi => ?_⟩
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Θ.symm_apply_eq.2 hT₁.symm, hT₁']
      exact congrArg Θ' (congrArg _root_.Prod.fst e')
    · have h₃ : (N.starOf T').2.2 =
          ((N.starOf T).2.2.rotate n).map (Filter.map (Θ.symm.trans (φ.trans Θ'))) := by
        rw [hT₃', hg, ← hT₃, ← List.map_rotate, List.map_map, List.map_map]
        refine List.map_congr_left fun F _ => ?_
        simp only [Function.comp_apply, Filter.map_map]
        congr 1
        ext z
        simp
      have hlen : (N.sig.legs T'.2).length = (N.sig.legs T.2).length := by
        rw [hT₄, legs_turn_iterate, List.length_rotate]
      have h₄ := congrArg (·[i]?) h₃
      simp only [WebNames.starOf, hlen, List.getElem?_map, List.getElem?_range hi] at h₄
      rw [List.getElem?_rotate (by simpa using hi), List.getElem?_map, List.length_map,
        List.length_range, List.getElem?_range (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))] at h₄
      exact (Option.some_injective _ h₄).symm
  · intro T' hT'
    obtain ⟨t', ht', e'⟩ := h₂.stars.symm.subset (mem_image_of_mem _ hT')
    obtain ⟨t, ht, n, e, -⟩ := hnm' t'.1 t' ht' rfl
    obtain ⟨T, hT, e''⟩ := h₁.stars.subset (mem_image_of_mem _ ht)
    refine ⟨T, hT, ?_⟩
    have hT₁ : T.1 = Θ t.1 := congrArg _root_.Prod.fst e''
    have hT₁' : Θ' t'.1 = T'.1 := congrArg _root_.Prod.fst e'
    rw [hT₁, Homeomorph.trans_apply, Homeomorph.trans_apply, Θ.symm_apply_apply, e, hT₁']

end CategoryTheory.PivotalCategoryB
