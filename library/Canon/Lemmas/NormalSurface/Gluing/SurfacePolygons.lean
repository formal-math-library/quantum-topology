/-
A surface made of pieces is made of polygons glued along their sides.
-/
import Canon.Lemmas.NormalSurface.Gluing.PiecePolygon
import Canon.Lemmas.Surface.PolygonSurface.Arcs
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Surfaces made of pieces as polygon surfaces

An open side of a piece is glued to the open side on the other side of its face, so a surface that
meets each tetrahedron in pieces of the ten types is presented by these pieces as polygons.  Its
vertices are its points on the edges: their number is the weight.

* `TetrahedralGluing.exists_presentation_of_pieces`: the presentation.
-/

open Set Metric Equiv

namespace NormalSurface

variable {D : Set (stdSimplex ℝ (Fin 4))} {n : ℕ} [NeZero n] {h : ℂ → stdSimplex ℝ (Fin 4)}
  {face : Fin n → Fin 4}

/-- A corner is the start of a side. -/
theorem IsPolygonPiece.start (hP : IsPolygonPiece D h face) (l : Fin n) (i : Fin 4) :
    (h (Surface.rim n ((l : ℕ) + (0 : ℝ))) : Fin 4 → ℝ) i = 0 ↔
      i = face (l - 1) ∨ i = face l := by
  have hn : n ≠ 0 := NeZero.ne n
  have he : Surface.rim n ((l : ℕ) + (0 : ℝ)) = Surface.rim n (((l - 1 : Fin n) : ℕ) + 1) := by
    have h1 : (((l - 1 : Fin n) : ℕ) + 1) % n = (l : ℕ) := by
      have := congrArg Fin.val (sub_add_cancel l 1)
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at this
      exact this
    have h2 := Surface.rim_mod_add hn (((l - 1 : Fin n) : ℕ) + 1) 0
    rw [h1] at h2
    rw [h2, Nat.cast_add, Nat.cast_one, add_zero]
  rw [he, hP.corner, sub_add_cancel]

/-- A point of a piece on the boundary is on a side. -/
theorem IsPolygonPiece.exists_rim (hP : IsPolygonPiece D h face) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ D) {a : Fin 4} (ha : (y : Fin 4 → ℝ) a = 0) :
    ∃ (l : Fin n) (u : ℝ), u ∈ Ico (0 : ℝ) 1 ∧ h (Surface.rim n ((l : ℕ) + u)) = y := by
  rw [← hP.image_eq] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hz1 : ‖z‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun hlt => ?_)
    exact hP.interior z (mem_ball_zero_iff.2 hlt) a ha
  obtain ⟨T, hT, rfl⟩ := Surface.exists_rim_eq (NeZero.ne n) hz1
  refine ⟨⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2⟩, T - ⌊T⌋₊,
    ⟨by linarith [Nat.floor_le hT.1], by linarith [Nat.lt_floor_add_one T]⟩, ?_⟩
  simp

/-- A point of a piece in one open face is inside a side in that face. -/
theorem IsPolygonPiece.exists_side (hP : IsPolygonPiece D h face) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ D) {a : Fin 4} (ha : ∀ i, (y : Fin 4 → ℝ) i = 0 ↔ i = a) :
    ∃ (l : Fin n) (u : ℝ), face l = a ∧ u ∈ Ioo (0 : ℝ) 1 ∧
      h (Surface.rim n ((l : ℕ) + u)) = y := by
  obtain ⟨l, u, hu, rfl⟩ := hP.exists_rim hy ((ha a).2 rfl)
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · have h1 := (ha _).1 ((hP.start l _).2 (Or.inl rfl))
    have h2 := (ha _).1 ((hP.start l _).2 (Or.inr rfl))
    exact absurd (h1.trans h2.symm) (by simpa using hP.face_ne (l - 1))
  · exact ⟨l, u, (hP.side l u ⟨hu0, hu.2⟩ a).1 ((ha a).2 rfl) ▸ rfl, ⟨hu0, hu.2⟩, rfl⟩

/-- A point of a piece on an edge is a corner. -/
theorem IsPolygonPiece.exists_corner (hP : IsPolygonPiece D h face) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ D) {a b : Fin 4} (hab : a ≠ b) (ha : (y : Fin 4 → ℝ) a = 0)
    (hb : (y : Fin 4 → ℝ) b = 0) :
    ∃ l : Fin n, h (Surface.rim n ((l : ℕ) + (0 : ℝ))) = y := by
  obtain ⟨l, u, hu, rfl⟩ := hP.exists_rim hy ha
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · exact ⟨l, rfl⟩
  · exact absurd (((hP.side l u ⟨hu0, hu.2⟩ a).1 ha).trans
      ((hP.side l u ⟨hu0, hu.2⟩ b).1 hb).symm) hab

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} {g : TetrahedralGluing τ}

/-- What has the image of a point inside a face is that point or its mate. -/
theorem eq_or_eq_of_mk_eq_of_face {t : τ} {x : stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (hx : ∀ c, (x : Fin 4 → ℝ) c = 0 ↔ c = a) {q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued ⟨t, x⟩ = Quot.mk g.Glued q) :
    q = ⟨t, x⟩ ∨ q = ⟨(g.partner (t, a)).1, relabelPoint (g.vertexMap (t, a))⁻¹ x⟩ := by
  set m : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
    ⟨(g.partner (t, a)).1, relabelPoint (g.vertexMap (t, a))⁻¹ x⟩ with hm
  have hm0 : ∀ c, ((m.2 : Fin 4 → ℝ) c) = 0 → c = (g.partner (t, a)).2 := fun c hc => by
    rw [← g.vertexMap_self (t, a)]
    have := (hx _).1 hc
    simpa [Perm.inv_def, Equiv.symm_apply_eq] using this
  refine mem_of_mk_eq (S := {⟨t, x⟩, m}) (fun p hp q hpq => ?_) (Or.inl rfl) h
  rcases hp with rfl | rfl
  · exact Or.inr (eq_of_glued_of_unique (fun c => (hx c).1) hpq)
  · refine Or.inl ((eq_of_glued_of_unique hm0 hpq).trans ?_)
    simp only [hm, Prod.mk.eta, g.partner_partner, g.vertexMap_partner]
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext c
    simp

/-- The mate of a point inside a face. -/
theorem mk_mate (g : TetrahedralGluing τ) {t : τ} {x : stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (hx : (x : Fin 4 → ℝ) a = 0) :
    Quot.mk g.Glued ⟨t, x⟩ =
      Quot.mk g.Glued ⟨(g.partner (t, a)).1, relabelPoint (g.vertexMap (t, a))⁻¹ x⟩ :=
  Quot.sound ⟨a, hx, rfl, fun c => by simp⟩

variable [Finite τ]

/-- **A surface made of pieces is presented by them as polygons.** -/
theorem exists_presentation_of_pieces {ι : Type} [Fintype ι] {S : Set g.space} (tet : ι → τ)
    (kind : ι → Fin 10) (D : ι → Set (stdSimplex ℝ (Fin 4)))
    (hD : ∀ i, IsPieceOfType (kind i) (D i))
    (hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i) (D j))
    (hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔ ∃ i, tet i = t ∧ y ∈ D i) :
    ∃ P : Surface.PolygonPresentation S ι, P.sides = pieceSides ∘ kind ∧
      (P.vertexSet.ncard : ℕ∞) = g.surfaceWeight S ∧
      (∀ i j, P.Adjacent i j ↔ ∃ (a : Fin 4) (w : stdSimplex ℝ (Fin 4)),
        (∀ c, (w : Fin 4 → ℝ) c = 0 ↔ c = a) ∧ w ∈ D i ∧ tet j = (g.partner (tet i, a)).1 ∧
          relabelPoint (g.vertexMap (tet i, a))⁻¹ w ∈ D j) ∧
      ∀ i (y : S), (∃ z ∈ closedBall (0 : ℂ) 1, P.map i z = y) ↔
        (y : g.space) ∈ (fun w => Quot.mk g.Glued ⟨tet i, w⟩) '' D i := by
  classical
  have := g.t2Space_space
  choose h face hP using fun i => exists_piece_polygon (hD i)
  -- the points of the tetrahedra
  let pos : ι → ℂ → Σ _ : τ, stdSimplex ℝ (Fin 4) := fun i z => ⟨tet i, h i z⟩
  have hmemD : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, h i z ∈ D i := fun i z hz =>
    (hP i).image_eq ▸ mem_image_of_mem _ hz
  have hmemS : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, Quot.mk g.Glued (pos i z) ∈ S := fun i z hz =>
    (hpart (tet i) _).2 ⟨i, rfl, hmemD i z hz⟩
  have hlift : ∀ q : Σ _ : τ, stdSimplex ℝ (Fin 4), Quot.mk g.Glued q ∈ S →
      ∃ i, tet i = q.1 ∧ q.2 ∈ D i := fun q hq => (hpart q.1 q.2).1 hq
  have hpos : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
      pos j w = pos i z → j = i ∧ w = z := fun i z hz j w hw e => by
    have e2 : h j w = h i z := congrArg (fun q : Σ _ : τ, stdSimplex ℝ (Fin 4) => q.2) e
    obtain rfl : j = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj j i hne (congrArg Sigma.fst e)) (hmemD j w hw)
        (e2 ▸ hmemD i z hz)
    exact ⟨rfl, (hP j).injOn hw hz e2⟩
  let f : ι → ℂ → S := fun i z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨_, hmemS i z hz⟩ else ⟨_, hmemS i 0 (by simp)⟩
  have hf : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, (f i z : g.space) = Quot.mk g.Glued (pos i z) :=
    fun i z hz => by simp only [f, dif_pos hz]
  -- the open sides
  let sd : (Σ i, Fin (pieceSides (kind i))) → ℝ → ℂ := fun s u =>
    Surface.rim (pieceSides (kind s.1)) ((s.2 : ℕ) + u)
  have hsd : ∀ s u, sd s u ∈ closedBall (0 : ℂ) 1 := fun s u => Surface.rim_mem_closedBall _ _
  let fc : (Σ i, Fin (pieceSides (kind i))) → τ × Fin 4 := fun s => (tet s.1, face s.1 s.2)
  have hzero : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ c,
      (h s.1 (sd s u) : Fin 4 → ℝ) c = 0 ↔ c = (fc s).2 := fun s u hu c =>
    (hP s.1).side s.2 u hu c
  let mate : (Σ i, Fin (pieceSides (kind i))) → ℝ → Σ _ : τ, stdSimplex ℝ (Fin 4) := fun s u =>
    ⟨(g.partner (fc s)).1, relabelPoint (g.vertexMap (fc s))⁻¹ (h s.1 (sd s u))⟩
  have hmate0 : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ c,
      ((mate s u).2 : Fin 4 → ℝ) c = 0 ↔ c = (g.partner (fc s)).2 := fun s u hu c => by
    rw [← g.vertexMap_self (fc s)]
    simp only [mate, relabelPoint_apply, hzero s u hu, Perm.inv_def, Equiv.symm_apply_eq]
  have hmk : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1,
      Quot.mk g.Glued (pos s.1 (sd s u)) = Quot.mk g.Glued (mate s u) := fun s u hu =>
    g.mk_mate ((hzero s u hu _).2 rfl)
  have hfind : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1, ∃ r : Σ i, Fin (pieceSides (kind i)),
      fc r = g.partner (fc s) ∧ ∃ v ∈ Ioo (0 : ℝ) 1, pos r.1 (sd r v) = mate s u := fun s u hu => by
    obtain ⟨j, hj, hjD⟩ := hlift (mate s u) (hmk s u hu ▸ hmemS _ _ (hsd s u))
    obtain ⟨l, v, hl, hv, e⟩ := (hP j).exists_side hjD (hmate0 s u hu)
    exact ⟨⟨j, l⟩, Prod.ext hj hl, v, hv, Sigma.ext hj (heq_of_eq e)⟩
  have huniq : ∀ (r r' : Σ i, Fin (pieceSides (kind i))), ∀ u ∈ Ioo (0 : ℝ) 1,
      ∀ v ∈ Icc (0 : ℝ) 1, pos r'.1 (sd r' v) = pos r.1 (sd r u) → r' = r ∧ v = u := by
    intro r r' u hu v hv e
    obtain ⟨hi, hw⟩ := hpos _ _ (hsd r u) _ _ (hsd r' v) e
    exact Surface.side_eq_of_rim_eq (sides := pieceSides ∘ kind) hu hv hi hw
  choose R hRfc hRv using hfind
  have hposc : ∀ i, ContinuousOn (pos i) (closedBall 0 1) := fun i =>
    continuous_sigmaMk.comp_continuousOn (hP i).continuousOn
  have hRconst : ∀ s, ∀ u hu, ∀ v hv, R s u hu = R s v hv := fun s => by
    let Rs : Ioo (0 : ℝ) 1 → Σ i, Fin (pieceSides (kind i)) := fun u => R s u u.2
    have hcl : ∀ r, IsClosed (Rs ⁻¹' {r}) := fun r => by
      have hC : IsClosed ((fun v => pos r.1 (sd r v)) '' Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image_of_continuousOn ((hposc r.1).comp
          ((Surface.continuous_rim _).comp (by fun_prop)).continuousOn fun v _ => hsd r v)).isClosed
      have hm : Continuous fun u : Ioo (0 : ℝ) 1 => mate s u :=
        continuous_sigmaMk.comp ((continuous_relabelPoint _).comp
          ((hP s.1).continuousOn.comp_continuous ((Surface.continuous_rim _).comp (by fun_prop))
            fun u => hsd s u))
      convert hC.preimage hm using 1
      ext u
      obtain ⟨v, hv, e⟩ := hRv s u u.2
      constructor
      · rintro rfl
        exact ⟨v, Ioo_subset_Icc_self hv, e⟩
      · rintro ⟨v', hv', e'⟩
        exact ((huniq (Rs u) r v hv v' hv' (e'.trans e.symm)).1).symm
    have hloc : IsLocallyConstant Rs := IsLocallyConstant.iff_isOpen_fiber.2 fun r => by
      rw [← isClosed_compl_iff, show (Rs ⁻¹' {r})ᶜ = ⋃ r' ∈ ({r}ᶜ : Set _), Rs ⁻¹' {r'} by
        ext; simp]
      exact (toFinite _).isClosed_biUnion fun r' _ => hcl r'
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    exact fun u hu v hv => hloc.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨v, hv⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let partner := fun s => R s (1 / 2) hhalf
  have hpartner : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1,
      ∃ v ∈ Ioo (0 : ℝ) 1, pos (partner s).1 (sd (partner s) v) = mate s u := fun s u hu => by
    have e : R s u hu = partner s := hRconst s u hu _ hhalf
    exact e ▸ hRv s u hu
  have hfcp : ∀ s, fc (partner s) = g.partner (fc s) := fun s => hRfc s _ _
  have hpp : ∀ s, partner (partner s) = s := fun s => by
    obtain ⟨v, hv, e⟩ := hpartner s _ hhalf
    obtain ⟨w, hw, e'⟩ := hpartner (partner s) v hv
    have hback : mate (partner s) v = pos s.1 (sd s (1 / 2)) := by
      have e2 : h (partner s).1 (sd (partner s) v) = (mate s (1 / 2)).2 :=
        congrArg (fun q : Σ _ : τ, stdSimplex ℝ (Fin 4) => q.2) e
      simp only [mate, pos] at e2 ⊢
      simp only [hfcp, g.partner_partner, g.vertexMap_partner, e2]
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext c
      simp
    exact (huniq s _ _ hhalf w (Ioo_subset_Icc_self hw) (e'.trans hback)).1
  have hne : ∀ s, partner s ≠ s := fun s e => g.partner_ne (fc s)
      ((hfcp s).symm.trans (congrArg fc e))
  obtain ⟨P, hsides, hV, hadj, himg⟩ := Surface.exists_presentation_of_arcs (X := S)
    (pieceSides ∘ kind) (fun i => (by decide : ∀ k, 2 ≤ pieceSides k) _) f
    (fun i => by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (((continuous_quot_mk.comp_continuousOn (hposc i)).domRestrict).subtype_mk
        fun z => hmemS i z z.2).congr fun z => ?_
      exact Subtype.ext (hf i z z.2).symm)
    (fun y => by
      obtain ⟨q, hq⟩ := Quot.exists_rep (y : g.space)
      obtain ⟨i, hi, hiD⟩ := hlift q (hq.symm ▸ y.2)
      rw [← (hP i).image_eq] at hiD
      obtain ⟨z, hz, hzq⟩ := hiD
      refine ⟨i, z, hz, Subtype.ext ?_⟩
      rw [hf i z hz, ← hq]
      exact congrArg _ (Sigma.ext hi (heq_of_eq hzq)))
    (fun i z hz j w hw e => by
      have hz' := ball_subset_closedBall hz
      have e' := congrArg Subtype.val e.symm
      rw [hf i z hz', hf j w hw] at e'
      exact hpos i z hz' j w hw
        (eq_of_mk_eq_of_interior (fun c => (hP i).interior z hz c) e').symm)
    partner hpp hne
    (fun s u hu => by
      obtain ⟨v, hv, e⟩ := hpartner s u hu
      refine ⟨v, hv, Subtype.ext ?_⟩
      rw [hf _ _ (Surface.rim_mem_closedBall _ _), hf _ _ (Surface.rim_mem_closedBall _ _)]
      exact (congrArg (Quot.mk g.Glued) e).trans (hmk s u hu).symm)
    (fun s u hu j w hw e => by
      have e' := congrArg Subtype.val e.symm
      rw [hf _ _ (Surface.rim_mem_closedBall _ _), hf j w hw] at e'
      rcases eq_or_eq_of_mk_eq_of_face (hzero s u hu) e' with e'' | e''
      · exact Or.inl (hpos _ _ (hsd s u) j w hw e'')
      · obtain ⟨v, hv, hmv⟩ := hpartner s u hu
        obtain ⟨rfl, rfl⟩ := hpos _ _ (hsd _ v) j w hw (e''.trans hmv.symm)
        exact Or.inr ⟨rfl, v, hv, rfl⟩)
  refine ⟨P, hsides, ?_, fun i j => (hadj i j).trans ?_, fun i y => (himg i y).trans ?_⟩
  · have hval : Subtype.val '' P.vertexSet =
        S ∩ ⋃ (t : τ) (F : Finset (Fin 4)) (_ : F.card = 2), g.simplexSet t F := by
      rw [hV]
      ext y
      constructor
      · rintro ⟨_, ⟨⟨i, l⟩, rfl⟩, rfl⟩
        change Fin (pieceSides (kind i)) at l
        refine ⟨Subtype.coe_prop _, mem_iUnion.2 ⟨tet i,
          mem_iUnion₂.2 ⟨{face i (l - 1), face i l}ᶜ, ?_, h i _, fun c hc => ?_,
            (hf i _ (Surface.rim_mem_closedBall _ _)).symm⟩⟩⟩
        · rw [Finset.card_compl, Finset.card_pair (by simpa using (hP i).face_ne (l - 1))]
          rfl
        · refine ((hP i).start l c).2 ?_
          exact or_iff_not_imp_left.2 (by simpa using hc)
      · rintro ⟨hyS, hy⟩
        obtain ⟨t, hy⟩ := mem_iUnion.1 hy
        obtain ⟨F, hF, x, hx, rfl⟩ := mem_iUnion₂.1 hy
        obtain ⟨a, b, hab, ha, hb⟩ :=
          (by decide : ∀ F : Finset (Fin 4), F.card = 2 → ∃ a b, a ≠ b ∧ a ∉ F ∧ b ∉ F) F hF
        obtain ⟨i, rfl, hiD⟩ := hlift ⟨t, x⟩ hyS
        obtain ⟨l, hl⟩ := (hP i).exists_corner hiD hab (hx a ha) (hx b hb)
        refine ⟨_, ⟨⟨i, l⟩, rfl⟩, (hf i _ (Surface.rim_mem_closedBall _ _)).trans ?_⟩
        exact congrArg (fun w => Quot.mk g.Glued ⟨tet i, w⟩) hl
    rw [surfaceWeight, ← hval, Subtype.val_injective.injOn.encard_image,
      P.finite_vertexSet.cast_ncard_eq]
  · constructor
    · rintro ⟨s, rfl, rfl⟩
      obtain ⟨v, hv, e⟩ := hpartner s _ hhalf
      refine ⟨(fc s).2, h s.1 (sd s (1 / 2)), hzero s _ hhalf, hmemD _ _ (hsd s _),
        congrArg Sigma.fst e, ?_⟩
      have e2 : h (partner s).1 (sd (partner s) v) = (mate s (1 / 2)).2 :=
        congrArg (fun q : Σ _ : τ, stdSimplex ℝ (Fin 4) => q.2) e
      have hm := hmemD (partner s).1 _ (hsd (partner s) v)
      rw [e2] at hm
      exact hm
    · rintro ⟨a, w, hw, hwD, ht, hmD⟩
      obtain ⟨l, u, rfl, hu, rfl⟩ := (hP i).exists_side hwD hw
      refine ⟨⟨i, l⟩, rfl, ?_⟩
      obtain ⟨v, hv, e⟩ := hpartner ⟨i, l⟩ u hu
      have e1 : tet (partner ⟨i, l⟩).1 = tet j := (congrArg Sigma.fst e).trans ht.symm
      have e2 : h (partner ⟨i, l⟩).1 (sd (partner ⟨i, l⟩) v) = (mate ⟨i, l⟩ u).2 :=
        congrArg (fun q : Σ _ : τ, stdSimplex ℝ (Fin 4) => q.2) e
      by_contra hne
      have hm := hmemD (partner ⟨i, l⟩).1 _ (hsd (partner ⟨i, l⟩) v)
      rw [e2] at hm
      exact Set.disjoint_left.1 (hdisj _ _ hne e1) hm hmD
  · constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨h i z, hmemD i z hz, (hf i z hz).symm⟩
    · rintro ⟨w, hw, hwy⟩
      rw [← (hP i).image_eq] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨z, hz, Subtype.ext ((hf i z hz).trans hwy)⟩

end TetrahedralGluing
