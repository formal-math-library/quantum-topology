/-
The decomposition common to two surfaces that differ by a flip.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Relative
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipErase
import Canon.Lemmas.StringNet.EdgeErasureLift

/-!
# The common decomposition of a flip

Two surfaces that differ by a flip have, with their diagonals erased, one decomposition in common,
whose darts are those of either surface with the same ends.

## Main results

* `triangle_next`: the sides of a triangle after a given one, by their ends.
* `IsFlip.exists_dart_face`: the diagonal with a chosen one of the two triangles on its left.
* `next_eq_of_renamed`: corresponding sides of kept cells have corresponding next sides.
* `IsFlip.next_eq_of_kept`: off the two triangles both surfaces have the same next side.
* `IsFlip.exists_flipErasure`: the common decomposition, with orientations, first sides and
  colours for the two erasures.
-/

universe u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Function StringNet PreAbstractSimplicialComplex TuraevViro

variable {n n' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'}

/-- The sides of a triangle after a given one, by their ends. -/
theorem triangle_next (S : DiscClosure K P v) {t : K.OrdTriangle} {d : K.Dart}
    (h : S.face d = Sum.inl t) {z : Fin n} (hz : z ∈ triangleVertices t) (h₁ : z ≠ d.1.1)
    (h₂ : z ≠ d.1.2) :
    ((S.rot⁻¹ * Dart.flip K) d).1 = (d.1.2, z) ∧
      ((S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) d)).1 = (z, d.1.1) ∧
      (S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) d)) = d := by
  obtain ⟨-, hd₁, hd₂, -, hset⟩ := triangle_cycle S h
  obtain ⟨-, -, hd₃, -, -⟩ := triangle_cycle S (t := t) (d := (S.rot⁻¹ * Dart.flip K) d)
    (((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans h)
  have hz' : z ∈ ({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} : Finset (Fin n)) := by
    rw [hset]; exact hz
  simp only [Finset.mem_insert, Finset.mem_singleton, h₁, h₂, false_or] at hz'
  subst hz'
  refine ⟨Prod.ext hd₁ rfl, hd₂, Subtype.ext (hd₃.trans (Prod.ext ?_ hd₁))⟩
  exact (congrArg Prod.snd hd₂)

/-- The next kept dart around the vertex is the next dart, or the one after an erased one. -/
theorem rot_eq_of_first {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ιD : D' → D} {d : D}
    (hE : M.IsEdgeErasure M' ιD d) {y : D'} {z : D} (hz : z ∈ Set.range ιD)
    (hstep : M.rot (ιD y) = z ∨
      M.rot (ιD y) ∉ Set.range ιD ∧ M.rot (M.rot (ιD y)) = z) :
    ιD (M'.rot y) = z := by
  obtain ⟨m, hm, hlt⟩ := hE.rot_apply y
  have hlt' : ∀ i < m, M.rot^[i + 1] (ιD y) ∉ Set.range ιD := fun i hi => by
    rw [hE.range_eq]; exact fun h' => h' (hlt i hi)
  have hend : M.rot^[m + 1] (ιD y) ∈ Set.range ιD := ⟨_, hm⟩
  rcases hstep with h' | ⟨h', h''⟩
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun hp =>
      hlt' 0 hp (show M.rot (ιD y) ∈ _ by rw [h']; exact hz)
    exact hm.trans h'
  · obtain rfl : m = 1 := by
      rcases m with _ | _ | m
      · exact absurd hend h'
      · rfl
      · exact absurd (show M.rot (M.rot (ιD y)) ∈ _ by rw [h'']; exact hz) (hlt' 1 (by omega))
    exact hm.trans h''

/-- **A renamed side has the renamed next side**, if the triangle on its left is a triangle of
both surfaces with the same sense, and the discs have the same sides. -/
theorem next_eq_of_renamed {φ : Fin n' → Fin n} (hφ : StrictMono φ)
    (hdisc : ∀ j, (walk S'.toMap (S'.base.1 (Sum.inr j))).map (fun x => (φ x.1.1, φ x.1.2)) =
      (walk S.toMap (S.base.1 (Sum.inr j))).map fun x => (x.1.1, x.1.2))
    {y : K.Dart} {y' : K'.Dart} (h₁ : φ y'.1.1 = y.1.1) (h₂ : φ y'.1.2 = y.1.2)
    (hlift : ∀ t : K.OrdTriangle, S.face y = Sum.inl t → ∃ t' : K'.OrdTriangle,
      (φ t'.1.1 = t.1.1 ∧ φ t'.1.2.1 = t.1.2.1 ∧ φ t'.1.2.2 = t.1.2.2) ∧
        (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P' ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) :
    φ ((S'.rot⁻¹ * Dart.flip K') y').1.1 = ((S.rot⁻¹ * Dart.flip K) y).1.1 ∧
      φ ((S'.rot⁻¹ * Dart.flip K') y').1.2 = ((S.rot⁻¹ * Dart.flip K) y).1.2 := by
  classical
  set N := S.rot⁻¹ * Dart.flip K
  set N' := S'.rot⁻¹ * Dart.flip K'
  have hinj : ∀ z : K'.Dart, φ z.1.1 = y.1.1 → φ z.1.2 = y.1.2 → z = y' := fun z e₁ e₂ =>
    Subtype.ext (Prod.ext (hφ.injective (e₁.trans h₁.symm))
      (hφ.injective (e₂.trans h₂.symm)))
  rcases hy : S.face y with t | j
  · obtain ⟨t', ⟨e₀, e₁, e₂⟩, hiff⟩ := hlift t hy
    have hpos : decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P') =
        decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) := decide_eq_decide.2 hiff
    have hside : ∀ β i, φ (t'.side β i).1.1 = (t.side β i).1.1 ∧
        φ (t'.side β i).1.2 = (t.side β i).1.2 := fun β i => by
      cases β <;> fin_cases i <;> exact ⟨by assumption, by assumption⟩
    obtain ⟨i, rfl⟩ := exists_eq_side S hy
    obtain ⟨e₁, e₂⟩ := hside (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i
    have hn : N' (t'.side (decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P')) i) =
        t'.side (decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P')) (i + 1) := S'.next_side t' i
    rw [← hinj _ e₁ e₂, ← hpos, hn, hpos, show N (t.side _ i) = _ from S.next_side t i]
    exact hside _ _
  · set B := S.base.1 (Sum.inr j)
    set B' := S'.base.1 (Sum.inr j)
    have hlist : (List.iterate N' B' (minimalPeriod N' B')).map
          (fun x => (φ x.1.1, φ x.1.2)) =
        (List.iterate N B (minimalPeriod N B)).map (fun x => (x.1.1, x.1.2)) := hdisc j
    have hpos : 0 < minimalPeriod N B :=
      minimalPeriod_pos_of_mem_periodicPts (N.injective.mem_periodicPts B)
    have hlen : minimalPeriod N' B' = minimalPeriod N B := by
      simpa using congrArg List.length hlist
    have hall : ∀ m, φ (N'^[m] B').1.1 = (N^[m] B).1.1 ∧ φ (N'^[m] B').1.2 = (N^[m] B).1.2 := by
      intro m
      rw [← iterate_mod_minimalPeriod_eq (f := N'), ← iterate_mod_minimalPeriod_eq (f := N), hlen]
      have hm := Nat.mod_lt m hpos
      have := List.getElem_of_eq hlist (i := m % minimalPeriod N B)
        (by simp only [List.length_map, List.length_iterate]; exact hlen.symm ▸ hm)
      simpa [Prod.ext_iff] using this
    obtain ⟨m, -, rfl⟩ := ((S.face_eq_iff _ _).1
      ((S.base.2 (Sum.inr j)).trans hy.symm)).exists_pow_eq'
    rw [← Equiv.Perm.iterate_eq_pow] at h₁ h₂ hinj ⊢
    rw [← hinj _ (hall m).1 (hall m).2, ← iterate_succ_apply' (⇑N') m,
      ← iterate_succ_apply' (⇑N) m]
    exact hall (m + 1)

namespace IsFlip

variable {a b c d : Fin n} {φ : Fin n' → Fin n} (h : IsFlip S S' a b c d φ)

include h

/-- The ends of the exchanged diagonal may be named the other way round. -/
theorem swap : IsFlip S S' b a c d φ where
  strictMono := h.strictMono
  surjective := h.surjective
  ne := ⟨h.ne.1.symm, h.ne.2.2.2.1, h.ne.2.2.2.2.1, h.ne.2.1, h.ne.2.2.1, h.ne.2.2.2.2.2⟩
  left_mem := Finset.insert_comm a b {c} ▸ h.left_mem
  right_mem := Finset.insert_comm a b {d} ▸ h.right_mem
  edge_notMem := h.edge_notMem
  faces_iff s := by rw [h.faces_iff, Finset.pair_comm a b, or_comm (a := s.image φ ⊆ {a, c, d})]
  positive_iff t h1 h2 h3 := h.positive_iff t h1 h2 (by rwa [Finset.pair_comm a b])
  disc_sides := h.disc_sides

/-- The diagonal, in one of its two senses, has the triangle of `c` on its left. -/
theorem exists_dart_face : ∃ (e : K.Dart) (t : K.OrdTriangle), S.face e = Sum.inl t ∧
    triangleVertices t = {a, b, c} ∧ (e.1 = (a, b) ∨ e.1 = (b, a)) := by
  obtain ⟨hab, hac, -, hbc, -, -⟩ := h.ne
  obtain ⟨t, ht⟩ := exists_triangleVertices_eq h.left_mem
    (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  let e : K.Dart := ⟨(a, b), hab, mem_faces_of_subset h.left_mem
    (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
  rcases face_eq_or_face_swap_eq S (d := e) (t := t)
    (by rw [ht]; simp [e, Finset.insert_subset_iff]) with h' | h'
  exacts [⟨e, t, h', ht, Or.inl rfl⟩, ⟨e.swap, t, h', ht, Or.inr rfl⟩]

/-- A dart off the old diagonal is a dart of the new surface. -/
theorem exists_kept_dart (y : K.Dart) (hy : ¬{a, b} ⊆ ({y.1.1, y.1.2} : Finset (Fin n))) :
    ∃ y' : K'.Dart, φ y'.1.1 = y.1.1 ∧ φ y'.1.2 = y.1.2 := by
  obtain ⟨p, hp⟩ := h.surjective y.1.1
  obtain ⟨r, hr⟩ := h.surjective y.1.2
  have himg : ({p, r} : Finset (Fin n')).image φ = {y.1.1, y.1.2} := by simp [hp, hr]
  exact ⟨⟨(p, r), fun e => y.2.1 (by rw [← hp, ← hr]; exact congrArg φ e),
    (h.faces_iff _).2 (Or.inl ⟨himg ▸ y.2.2, himg ▸ hy⟩)⟩, hp, hr⟩

/-- Off the two triangles both surfaces have the same next side. -/
theorem next_eq_of_kept {y : K.Dart} {y' : K'.Dart} (h₁ : φ y'.1.1 = y.1.1)
    (h₂ : φ y'.1.2 = y.1.2)
    (hkept : ∀ t, S.face y = Sum.inl t → ¬{a, b} ⊆ triangleVertices t) :
    φ ((S'.rot⁻¹ * Dart.flip K') y').1.1 = ((S.rot⁻¹ * Dart.flip K) y).1.1 ∧
      φ ((S'.rot⁻¹ * Dart.flip K') y').1.2 = ((S.rot⁻¹ * Dart.flip K) y).1.2 := by
  classical
  refine next_eq_of_renamed h.strictMono h.disc_sides h₁ h₂ fun t hy => ?_
  obtain ⟨p, hp⟩ := h.surjective t.1.1
  obtain ⟨q, hq⟩ := h.surjective t.1.2.1
  obtain ⟨r, hr⟩ := h.surjective t.1.2.2
  have himg : ({p, q, r} : Finset (Fin n')).image φ = triangleVertices t := by
    simp [triangleVertices, hp, hq, hr]
  let t' : K'.OrdTriangle := ⟨(p, q, r),
    h.strictMono.lt_iff_lt.1 (by rw [hp, hq]; exact t.2.1),
    h.strictMono.lt_iff_lt.1 (by rw [hq, hr]; exact t.2.2.1),
    (h.faces_iff _).2 (Or.inl ⟨himg ▸ t.2.2.2, himg ▸ hkept t hy⟩)⟩
  have hcomp : φ ∘ ![p, q, r] = ![t.1.1, t.1.2.1, t.1.2.2] := by
    funext i; fin_cases i <;> assumption
  have hu : Finset.univ.image (φ ∘ ![p, q, r]) = triangleVertices t := by
    rw [hcomp]; ext z; simp [triangleVertices, Fin.exists_fin_succ, eq_comm]
  refine ⟨t', ⟨hp, hq, hr⟩, ?_⟩
  rw [h.positive_iff _ (Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i; exacts [t'.2.1, t'.2.2.1]) (hu ▸ t.2.2.2) (hu ▸ hkept t hy), hcomp]

/-- The new triangle `acd` is on that side of the edge `ac` on which `abc` was. -/
theorem exists_face_new {e : K.Dart} (he : ({e.1.1, e.1.2} : Finset (Fin n)) = {a, c})
    {τ : K.OrdTriangle} (hτ : S.face e = Sum.inl τ) (hτv : triangleVertices τ = {a, b, c}) :
    ∃ (e' : K'.Dart) (τ' : K'.OrdTriangle), φ e'.1.1 = e.1.1 ∧ φ e'.1.2 = e.1.2 ∧
      S'.face e' = Sum.inl τ' ∧ (triangleVertices τ').image φ = {a, c, d} := by
  classical
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  obtain ⟨e', h₁, h₂⟩ := h.exists_kept_dart e fun hs => by
    have := (hs.trans he.le) (by simp : b ∈ ({a, b} : Finset (Fin n)))
    simp [hab.symm, hbc] at this
  obtain ⟨u, -, hu⟩ := Finset.subset_image_iff.1
    (fun z _ => Finset.mem_image.2 ((h.surjective z).imp fun _ hz => ⟨Finset.mem_univ _, hz⟩) :
      ({a, c, d} : Finset (Fin n)) ⊆ Finset.univ.image φ)
  obtain ⟨τ', rfl⟩ := exists_triangleVertices_eq (K := K')
    ((h.faces_iff u).2 (Or.inr ⟨Finset.image_nonempty.1 (hu ▸ Finset.insert_nonempty _ _),
      Or.inl hu.le⟩))
    ((Finset.card_image_of_injective u h.strictMono.injective).symm.trans (hu ▸
      Finset.card_eq_three.2 ⟨a, c, d, hac, had, hcd, rfl⟩))
  refine ⟨e', τ', h₁, h₂, ?_, hu⟩
  refine (face_eq_or_face_swap_eq S' (d := e') (t := τ') ?_).resolve_right fun hsw => ?_
  · rw [← Finset.image_subset_image_iff h.strictMono.injective, Finset.image_insert,
      Finset.image_singleton, h₁, h₂, he, hu]
    simp [Finset.insert_subset_iff]
  -- otherwise both surfaces would go on from the other side alike, to `d`
  have hkept : ∀ t, S.face e.swap = Sum.inl t → ¬{a, b} ⊆ triangleVertices t := fun t ht hs => by
    rcases h.eq_or_eq_of_pair_subset hs with hv | hv
    · exact face_ne_face_swap S hτ (ht.trans (congrArg Sum.inl
        (triangleVertices_injective (hv.trans hτv.symm))))
    · have hc : c ∈ triangleVertices t := (pair_subset_of_face S ht)
        ((show ({e.swap.1.1, e.swap.1.2} : Finset (Fin n)) = {a, c} from
          (Finset.pair_comm _ _).trans he).ge (by simp))
      simp [hv, hac.symm, hbc.symm, hcd] at hc
  obtain ⟨pd, hpd, hpdd⟩ := Finset.mem_image.1
    (hu.symm ▸ (by simp : d ∈ ({a, c, d} : Finset (Fin n))))
  have hne : ∀ {x : Fin n}, x ∈ ({a, c} : Finset (Fin n)) → x ≠ d := fun hx e₀ => by
    simp [e₀, had.symm, hcd.symm] at hx
  obtain ⟨k₁, k₂, -⟩ := triangle_next S' hsw hpd
    (fun e₀ => hne (he.le (by simp : e.1.2 ∈ _)) (by rw [← hpdd, e₀]; exact h₂.symm))
    (fun e₀ => hne (he.le (by simp : e.1.1 ∈ _)) (by rw [← hpdd, e₀]; exact h₁.symm))
  obtain ⟨n₁, n₂⟩ := h.next_eq_of_kept (y := e.swap) (y' := e'.swap) h₂ h₁ hkept
  obtain ⟨m₁, m₂⟩ := h.next_eq_of_kept n₁ n₂ fun t ht => hkept t
    (((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).trans ht)
  have hc : c ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := he.ge (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rw [k₂] at m₁ m₂
  rw [k₁] at n₁ n₂
  refine h.edge_notMem ?_
  rcases hc with hc | hc <;> rw [hc, ← hpdd]
  · have := ((S.rot⁻¹ * Dart.flip K) e.swap).2.2
    rw [← n₁, ← n₂] at this
    rw [← h₁]
    exact this
  · have := ((S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) e.swap)).2.2
    rw [← m₁, ← m₂, Finset.pair_comm] at this
    rw [← h₂]
    exact this

open Classical in
/-- **The decomposition common to the two surfaces of a flip.**  With `abc` to the left of the
diagonal `ab`, erasing `ab` from the first surface and `dc` from the second gives one map.  Its
edges are oriented as in both, both quadrilaterals start after their diagonals and every other
2-cell at the same side, discs at their marked points; the colours of the discs pass to it. -/
theorem exists_flipErasure {dT : K.Dart} {tc : K.OrdTriangle} (hdT : dT.1 = (a, b))
    (htc : S.face dT = Sum.inl tc) (hc : triangleVertices tc = {a, b, c}) :
    ∃ (D₀ V₀ E₀ F₀ : Type) (_ : Finite D₀) (M₀ : CombinatorialMapB D₀ V₀ E₀ F₀)
      (o₀ : StringNet.Orientation M₀) (ι₁ : D₀ → K.Dart) (ι₂ : D₀ → K'.Dart) (dT' : K'.Dart)
      (b₁ : {b : K.OrdTriangle ⊕ ι → K.Dart // ∀ f, S.toMap.face (b f) = f})
      (b₂ : {b : K'.OrdTriangle ⊕ ι → K'.Dart // ∀ f, S'.toMap.face (b f) = f})
      (b₀ b₀' : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f})
      (hc₁ : EraseCompatible S.toMap M₀ ι₁ dT S.orientation o₀ b₁.1 b₀.1)
      (hc₂ : EraseCompatible S'.toMap M₀ ι₂ dT' S'.orientation o₀ b₂.1 b₀'.1),
      (((S.rot⁻¹ * Dart.flip K) dT).1 = (b, c) ∧
        ((S.rot⁻¹ * Dart.flip K) (S.toMap.flip dT)).1 = (a, d)) ∧
      ((φ dT'.1.1 = d ∧ φ dT'.1.2 = c) ∧
        (φ ((S'.rot⁻¹ * Dart.flip K') dT').1.1 = c ∧
          φ ((S'.rot⁻¹ * Dart.flip K') dT').1.2 = a) ∧
        φ ((S'.rot⁻¹ * Dart.flip K') (S'.toMap.flip dT')).1.1 = d ∧
          φ ((S'.rot⁻¹ * Dart.flip K') (S'.toMap.flip dT')).1.2 = b) ∧
      (∀ x, φ (ι₂ x).1.1 = (ι₁ x).1.1 ∧ φ (ι₂ x).1.2 = (ι₁ x).1.2) ∧
      (∀ j, S.base.1 (Sum.inr j) = b₁.1 (Sum.inr j)) ∧
      (∀ j, S'.base.1 (Sum.inr j) = b₂.1 (Sum.inr j)) ∧
      (∀ f, f ≠ hc₁.1.faceMap (S.toMap.face dT) → b₀.1 f = b₀'.1 f) ∧
      hc₂.1.faceMap (S'.toMap.face dT') = hc₁.1.faceMap (S.toMap.face dT) ∧
      (∀ j, hc₂.1.faceMap (Sum.inr j) = hc₁.1.faceMap (Sum.inr j)) ∧
      ∀ {α : Type u} (Y : ι → α), ∃ Y₀ : F₀ → Option α,
        (∀ f, Sum.elim (fun _ => none) (fun j => some (Y j)) f = Y₀ (hc₁.1.faceMap f)) ∧
        (∀ f, Sum.elim (fun _ => none) (fun j => some (Y j)) f = Y₀ (hc₂.1.faceMap f)) ∧
        Y₀ (hc₁.1.faceMap (S.toMap.face dT)) = none ∧
        Y₀ (hc₂.1.faceMap (S'.toMap.face dT')) = none := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  set N := S.rot⁻¹ * Dart.flip K with hN
  set N' := S'.rot⁻¹ * Dart.flip K' with hN'
  have hrot : ∀ w, S.rot (N w) = Dart.flip K w := fun w => by
    simp [hN, Equiv.Perm.mul_apply]
  have hrot' : ∀ w, S'.rot (N' w) = Dart.flip K' w := fun w => by
    simp [hN', Equiv.Perm.mul_apply]
  have hflip : ∀ w : K.Dart, (Dart.flip K w).1 = (w.1.2, w.1.1) := fun w => rfl
  have hflip' : ∀ w : K'.Dart, (Dart.flip K' w).1 = (w.1.2, w.1.1) := fun w => rfl
  have he' : ∀ {y z : K'.Dart}, φ y.1.1 = φ z.1.1 → φ y.1.2 = φ z.1.2 → y = z := fun e₁ e₂ =>
    Subtype.ext (Prod.ext (h.strictMono.injective e₁) (h.strictMono.injective e₂))
  -- the triangles of the first surface
  obtain ⟨s₂₁, s₃₁, hs₃⟩ := triangle_next S htc (z := c) (by rw [hc]; simp)
    (by rw [hdT]; exact hac.symm) (by rw [hdT]; exact hbc.symm)
  rw [hdT] at s₂₁ s₃₁
  set s₂ := N dT
  set s₃ := N s₂
  set r₁ := Dart.flip K dT with hr₁
  have r₁₁ : r₁.1 = (b, a) := by rw [hr₁, hflip, hdT]
  obtain ⟨td, htd⟩ := exists_triangleVertices_eq h.right_mem
    (Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩)
  have htd₁ : S.face r₁ = Sum.inl td := by
    refine (face_eq_or_face_swap_eq S (d := dT) (t := td) ?_).resolve_left fun e => ?_
    · rw [htd, hdT]; simp [Finset.insert_subset_iff]
    · have : c ∈ ({a, b, d} : Finset (Fin n)) := by
        rw [← htd, ← Sum.inl.inj (htc.symm.trans e), hc]; simp
      simp [hac.symm, hbc.symm, hcd] at this
  obtain ⟨r₂₁, r₃₁, hr₃⟩ := triangle_next S htd₁ (z := d) (by rw [htd]; simp)
    (by rw [r₁₁]; exact hbd.symm) (by rw [r₁₁]; exact had.symm)
  rw [r₁₁] at r₂₁ r₃₁
  set r₂ := N r₁
  set r₃ := N r₂
  have hfs₂ : S.face s₂ = Sum.inl tc :=
    ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans htc
  have hfs₃ : S.face s₃ = Sum.inl tc :=
    ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hfs₂
  -- the triangles of the second surface
  obtain ⟨u₂, τ, u₂a, u₂b, hτ, hτv⟩ := h.exists_face_new (e := s₃)
    (by rw [s₃₁]; exact Finset.pair_comm c a) hfs₃ hc
  rw [s₃₁] at u₂a u₂b
  obtain ⟨pd, hpd, hpdd⟩ := Finset.mem_image.1
    (hτv.symm ▸ (by simp : d ∈ ({a, c, d} : Finset (Fin n))))
  obtain ⟨u₃₁, u₁₁, hu₁⟩ := triangle_next S' hτ hpd
    (fun e => hcd (by rw [← hpdd, e, u₂a])) (fun e => had (by rw [← hpdd, e, u₂b]))
  set u₃ := N' u₂
  set u₁ := N' u₃
  obtain ⟨w₃, τb, w₃a, w₃b, hτb, hτbv⟩ := h.swap.exists_face_new (e := s₂)
    (by rw [s₂₁]) hfs₂ (hc.trans (Finset.insert_comm a b {c}))
  rw [s₂₁] at w₃a w₃b
  obtain ⟨pd', hpd', hpdd'⟩ := Finset.mem_image.1
    (hτbv.symm ▸ (by simp : d ∈ ({b, c, d} : Finset (Fin n))))
  obtain ⟨w₁₁, w₂₁, hw₂⟩ := triangle_next S' hτb hpd'
    (fun e => hbd (by rw [← hpdd', e, w₃a])) (fun e => hcd (by rw [← hpdd', e, w₃b]))
  set w₁ := N' w₃
  set w₂ := N' w₁
  have hfu₁ : S'.face u₁ = Sum.inl τ :=
    (((S'.face_eq_iff _ _).2 ⟨2, rfl⟩).symm).trans hτ
  have u₁a : φ u₁.1.1 = d := by rw [u₁₁]; exact hpdd
  have u₁b : φ u₁.1.2 = c := by rw [u₁₁]; exact u₂a
  have u₃a : φ u₃.1.1 = a := by rw [u₃₁]; exact u₂b
  have u₃b : φ u₃.1.2 = d := by rw [u₃₁]; exact hpdd
  have w₁a : φ w₁.1.1 = c := by rw [w₁₁]; exact w₃b
  have w₁b : φ w₁.1.2 = d := by rw [w₁₁]; exact hpdd'
  have w₂a : φ w₂.1.1 = d := by rw [w₂₁]; exact hpdd'
  have w₂b : φ w₂.1.2 = b := by rw [w₂₁]; exact w₃a
  have hw₁ : Dart.flip K' u₁ = w₁ := by
    refine he' ?_ ?_ <;> rw [hflip']
    exacts [u₁b.trans w₁a.symm, u₁a.trans w₁b.symm]
  -- the erasure of the first surface
  obtain ⟨D₀, V₀, E₀, F₀, hfin, M₀, ι₁, hE₁⟩ := CombinatorialMapB.exists_isEdgeErasure S.toMap
    (d := dT) (show dT.1.1 ≠ (Dart.flip K dT).1.1 from dT.2.1)
    (show S.face dT ≠ S.face dT.swap from htc ▸ (face_ne_face_swap S htc).symm)
  have hmem₁ : ∀ y, y ∈ Set.range ι₁ ↔ y ≠ dT ∧ y ≠ r₁ := fun y => by
    rw [hE₁.range_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rfl
  have hkept : ∀ y : K.Dart, y ≠ dT → y ≠ r₁ →
      ¬{a, b} ⊆ ({y.1.1, y.1.2} : Finset (Fin n)) := fun y h₁ h₂ hs => by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton] at hs
    rcases hs with ⟨ha | ha, hb | hb⟩
    exacts [hab (ha.trans hb.symm), h₁ (Subtype.ext (hdT ▸ Prod.ext ha.symm hb.symm)),
      h₂ (Subtype.ext (r₁₁ ▸ Prod.ext hb.symm ha.symm)), hab (ha.trans hb.symm)]
  choose ι₂ hι₂ using fun x =>
    h.exists_kept_dart (ι₁ x) (hkept _ ((hmem₁ _).1 ⟨x, rfl⟩).1 ((hmem₁ _).1 ⟨x, rfl⟩).2)
  have hfirst : ∀ x z, z ∈ Set.range ι₁ → (S.rot (ι₁ x) = z ∨
      S.rot (ι₁ x) ∉ Set.range ι₁ ∧ S.rot (S.rot (ι₁ x)) = z) → ι₁ (M₀.rot x) = z :=
    fun _ _ hz hstep => rot_eq_of_first hE₁ hz hstep
  have hu₁w₁ : ∀ y' : K'.Dart, y' = u₁ ∨ y' = w₁ →
      y' ∈ ({u₁, Dart.flip K' u₁} : Set K'.Dart) := fun y' hy' => by
    rw [hw₁]; exact hy'
  -- the erasure of the second surface
  have hE₂ : S'.toMap.IsEdgeErasure M₀ ι₂ u₁ := by
    refine ⟨u₁.2.1, show S'.face u₁ ≠ S'.face u₁.swap by
      rw [hfu₁]; exact (face_ne_face_swap S' hfu₁).symm, fun x x' e => ?_, ?_, fun x => ?_,
      fun x => ?_⟩
    · exact hE₁.injective (Subtype.ext (Prod.ext
        (by rw [← (hι₂ x).1, ← (hι₂ x').1, e]) (by rw [← (hι₂ x).2, ← (hι₂ x').2, e])))
    · show Set.range ι₂ = ({u₁, Dart.flip K' u₁} : Set K'.Dart)ᶜ
      rw [hw₁]
      ext y'
      constructor
      · rintro ⟨x, rfl⟩ hy'
        refine h.edge_notMem ?_
        rcases hy' with e | e <;> have h₁ := hι₂ x <;> rw [e] at h₁
        · rw [Finset.pair_comm, ← u₁a, ← u₁b, h₁.1, h₁.2]; exact (ι₁ x).2.2
        · rw [← w₁a, ← w₁b, h₁.1, h₁.2]; exact (ι₁ x).2.2
      · intro hy'
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy'
        rcases h.isBistellar.mem_or_subset y'.2.2 with ⟨hK, hnab⟩ | ⟨hcd', -⟩
        · rw [Finset.image_insert, Finset.image_singleton] at hK hnab
          let y : K.Dart := ⟨(φ y'.1.1, φ y'.1.2), h.strictMono.injective.ne y'.2.1, hK⟩
          obtain ⟨x, hx⟩ := (hmem₁ y).2
            ⟨fun e => hnab (by rw [show φ y'.1.1 = a from congrArg Prod.fst
              ((congrArg Subtype.val e).trans hdT), show φ y'.1.2 = b from congrArg Prod.snd
              ((congrArg Subtype.val e).trans hdT)]),
            fun e => hnab (by rw [show φ y'.1.1 = b from congrArg Prod.fst
              ((congrArg Subtype.val e).trans r₁₁), show φ y'.1.2 = a from congrArg Prod.snd
              ((congrArg Subtype.val e).trans r₁₁), Finset.pair_comm])⟩
          exact ⟨x, he' ((hι₂ x).1.trans (by rw [hx])) ((hι₂ x).2.trans (by rw [hx]))⟩
        · simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_subset_iff,
            Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hcd'
          rcases hcd' with ⟨e₁ | e₁, e₂ | e₂⟩
          exacts [absurd (e₁.trans e₂.symm) hcd,
            absurd (he' (e₁.symm.trans w₁a.symm) (e₂.symm.trans w₁b.symm)) hy'.2,
            absurd (he' (e₂.symm.trans u₁a.symm) (e₁.symm.trans u₁b.symm)) hy'.1,
            absurd (e₁.trans e₂.symm) hcd]
    · have hf := hE₁.flip_apply x
      refine he' ((hι₂ _).1.trans ?_) ((hι₂ _).2.trans ?_) <;> rw [hf]
      exacts [(hι₂ x).2.symm, (hι₂ x).1.symm]
    · -- the first kept dart around the vertex
      obtain ⟨w, hw⟩ := N.surjective (ι₁ x)
      have hy := (hmem₁ _).1 ⟨x, rfl⟩
      have hι₂x : ∀ {y' : K'.Dart}, φ y'.1.1 = (ι₁ x).1.1 → φ y'.1.2 = (ι₁ x).1.2 →
          ι₂ x = y' := fun e₁ e₂ => he' ((hι₂ x).1.trans e₁.symm) ((hι₂ x).2.trans e₂.symm)
      have hz : ∀ {z : K.Dart} {z' : K'.Dart}, ι₁ (M₀.rot x) = z → φ z'.1.1 = z.1.1 →
          φ z'.1.2 = z.1.2 → ι₂ (M₀.rot x) = z' := fun e e₁ e₂ =>
        he' ((hι₂ _).1.trans (e ▸ e₁.symm)) ((hι₂ _).2.trans (e ▸ e₂.symm))
      by_cases hcase : ∃ t, S.face w = Sum.inl t ∧ {a, b} ⊆ triangleVertices t
      · obtain ⟨t, ht, htab⟩ := hcase
        have hmem : w ∈ walk S.toMap dT ∨ w ∈ walk S.toMap r₁ :=
          (h.eq_or_eq_of_pair_subset htab).imp
            (fun e => (mem_walk_iff _ _ _).2 (ht.trans (Eq.trans
              (congrArg Sum.inl (triangleVertices_injective (e.trans hc.symm))) htc.symm)))
            fun e => (mem_walk_iff _ _ _).2 (ht.trans (Eq.trans
              (congrArg Sum.inl (triangleVertices_injective (e.trans htd.symm))) htd₁.symm))
        rw [(triangle_cycle S htc).1, (triangle_cycle S htd₁).1] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (e | e | e) | (e | e | e) <;> rw [e] at hw
        · -- after `ab`
          have hx : ι₂ x = N' w₂ := hι₂x (by rw [hw₂, ← hw]; exact w₃a.trans (by rw [s₂₁]))
            (by rw [hw₂, ← hw]; exact w₃b.trans (by rw [s₂₁]))
          have hzr : Dart.flip K r₃ ∈ Set.range ι₁ := (hmem₁ _).2
            ⟨fun e => hbd.symm (by simpa [hflip, r₃₁, hdT] using congrArg (·.1.2) e),
              fun e => had.symm (by simpa [hflip, r₃₁, r₁₁] using congrArg (·.1.2) e)⟩
          have h1 := hfirst x _ hzr (Or.inr ⟨by
            rw [← hw, hrot]; exact fun h' => ((hmem₁ _).1 h').2 rfl, by
            rw [← hw, hrot, show Dart.flip K dT = N r₃ from hr₃.symm, hrot]⟩)
          refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
          show ι₂ (M₀.rot x) = S'.rot (ι₂ x)
          rw [hx, hrot']
          exact hz h1 (w₂b.trans (by rw [hflip, r₃₁])) (w₂a.trans (by rw [hflip, r₃₁]))
        · -- after `bc`
          have hx : ι₂ x = N' u₁ := hι₂x (by rw [hu₁, ← hw]; exact u₂a.trans (by rw [s₃₁]))
            (by rw [hu₁, ← hw]; exact u₂b.trans (by rw [s₃₁]))
          have hzr : Dart.flip K s₂ ∈ Set.range ι₁ := (hmem₁ _).2
            ⟨fun e => hac.symm (by simpa [hflip, s₂₁, hdT] using congrArg (·.1.1) e),
              fun e => hbc.symm (by simpa [hflip, s₂₁, r₁₁] using congrArg (·.1.1) e)⟩
          have h1 := hfirst x _ hzr (Or.inl (by rw [← hw, hrot]))
          refine ⟨1, ?_, fun m hm => ?_⟩
          · show ι₂ (M₀.rot x) = S'.rot (S'.rot (ι₂ x))
            rw [hx, hrot', hw₁, hrot']
            exact hz h1 (w₃b.trans (by rw [hflip, s₂₁])) (w₃a.trans (by rw [hflip, s₂₁]))
          · obtain rfl : m = 0 := by omega
            show S'.rot (ι₂ x) ∈ _
            rw [hx, hrot']
            exact Or.inr rfl
        · exact absurd (hw.symm.trans hs₃) hy.1
        · -- after `ba`
          have hx : ι₂ x = N' u₂ := hι₂x (by rw [← hw]; exact u₃a.trans (by rw [r₂₁]))
            (by rw [← hw]; exact u₃b.trans (by rw [r₂₁]))
          have hzr : Dart.flip K s₃ ∈ Set.range ι₁ := (hmem₁ _).2
            ⟨fun e => hbc.symm (by simpa [hflip, s₃₁, hdT] using congrArg (·.1.2) e),
              fun e => hac.symm (by simpa [hflip, s₃₁, r₁₁] using congrArg (·.1.2) e)⟩
          have h1 := hfirst x _ hzr (Or.inr ⟨by
            rw [← hw, hrot]
            exact fun h' => ((hmem₁ _).1 h').1 (Dart.swap_swap dT), by
            rw [← hw, hrot, show Dart.flip K r₁ = N s₃ from (Dart.swap_swap dT).trans hs₃.symm,
              hrot]⟩)
          refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
          show ι₂ (M₀.rot x) = S'.rot (ι₂ x)
          rw [hx, hrot']
          exact hz h1 (u₂b.trans (by rw [hflip, s₃₁])) (u₂a.trans (by rw [hflip, s₃₁]))
        · -- after `ad`
          have hx : ι₂ x = N' w₁ := hι₂x (by rw [← hw]; exact w₂a.trans (by rw [r₃₁]))
            (by rw [← hw]; exact w₂b.trans (by rw [r₃₁]))
          have hzr : Dart.flip K r₂ ∈ Set.range ι₁ := (hmem₁ _).2
            ⟨fun e => had.symm (by simpa [hflip, r₂₁, hdT] using congrArg (·.1.1) e),
              fun e => hbd.symm (by simpa [hflip, r₂₁, r₁₁] using congrArg (·.1.1) e)⟩
          have h1 := hfirst x _ hzr (Or.inl (by rw [← hw, hrot]))
          refine ⟨1, ?_, fun m hm => ?_⟩
          · show ι₂ (M₀.rot x) = S'.rot (S'.rot (ι₂ x))
            rw [hx, hrot', show Dart.flip K' w₁ = N' u₃ from
              (hw₁ ▸ Dart.swap_swap u₁ : Dart.flip K' w₁ = u₁), hrot']
            exact hz h1 (u₃b.trans (by rw [hflip, r₂₁])) (u₃a.trans (by rw [hflip, r₂₁]))
          · obtain rfl : m = 0 := by omega
            show S'.rot (ι₂ x) ∈ _
            rw [hx, hrot']
            exact Or.inl (hw₁ ▸ Dart.swap_swap u₁ : Dart.flip K' w₁ = u₁)
        · exact absurd (hw.symm.trans hr₃) hy.2
      · -- a dart away from the two triangles
        push Not at hcase
        have hw₀ : w ≠ dT := fun e =>
          hcase tc (e ▸ htc) (by rw [hc]; simp [Finset.insert_subset_iff])
        have hw₁' : w ≠ r₁ := fun e =>
          hcase td (e ▸ htd₁) (by rw [htd]; simp [Finset.insert_subset_iff])
        obtain ⟨w', e₁, e₂⟩ := h.exists_kept_dart w (hkept w hw₀ hw₁')
        obtain ⟨n₁, n₂⟩ := h.next_eq_of_kept e₁ e₂ hcase
        have hx : ι₂ x = N' w' := hι₂x (by rw [← hw]; exact n₁) (by rw [← hw]; exact n₂)
        have hzr : Dart.flip K w ∈ Set.range ι₁ := (hmem₁ _).2
          ⟨fun e => hw₁' ((Dart.swap_swap w).symm.trans (congrArg (Dart.flip K) e)),
            fun e => hw₀ ((Dart.flip K).injective e)⟩
        have h1 := hfirst x _ hzr (Or.inl (by rw [← hw, hrot]))
        refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
        show ι₂ (M₀.rot x) = S'.rot (ι₂ x)
        rw [hx, hrot']
        exact hz h1 e₂ e₁
  -- the new face
  obtain ⟨xs, hxs⟩ := (hmem₁ s₂).2
    ⟨fun e => hab (by simpa [s₂₁, hdT] using (congrArg (·.1.1) e).symm),
      fun e => hac (by simpa [s₂₁, r₁₁] using (congrArg (·.1.2) e).symm)⟩
  have hxs' : ι₂ xs = w₃ :=
    he' ((hι₂ xs).1.trans (by rw [hxs, s₂₁, w₃a])) ((hι₂ xs).2.trans (by rw [hxs, s₂₁, w₃b]))
  have hnew : hE₂.faceMap (S'.toMap.face u₁) = hE₁.faceMap (S.toMap.face dT) := by
    have h₁ : hE₁.faceMap (S.toMap.face dT) = M₀.face xs := by
      rw [← hE₁.faceMap_face, hxs]; exact congrArg _ (hfs₂.trans htc.symm).symm
    have h₂ : S'.face (ι₂ xs) = S'.face (Dart.flip K' u₁) := by
      rw [hxs', hw₁]; exact (S'.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩
    rw [h₁, ← hE₂.faceMap_face, show S'.toMap.face (ι₂ xs) = _ from h₂]
    exact (hE₂.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  -- the discs
  have hdisc : ∀ j : ι, ∃ x, ι₁ x = S.base.1 (Sum.inr j) ∧ ι₂ x = S'.base.1 (Sum.inr j) := by
    intro j
    have hf : S.face (S.base.1 (Sum.inr j)) = Sum.inr j := S.base.2 _
    obtain ⟨x, hx⟩ := (hmem₁ (S.base.1 (Sum.inr j))).2
      ⟨fun e => Sum.inr_ne_inl (hf.symm.trans (e ▸ htc)),
        fun e => Sum.inr_ne_inl (hf.symm.trans (e ▸ htd₁))⟩
    have hhead := congrArg List.head? (h.disc_sides j)
    rw [show walk S'.toMap (S'.base.1 (Sum.inr j)) = _ :: _ from
        CombinatorialMapB.iterate_eq_cons_tail _ _ (minimalPeriod_pos_of_mem_periodicPts
          (N'.injective.mem_periodicPts _)),
      show walk S.toMap (S.base.1 (Sum.inr j)) = _ :: _ from
        CombinatorialMapB.iterate_eq_cons_tail _ _ (minimalPeriod_pos_of_mem_periodicPts
          (N.injective.mem_periodicPts _))] at hhead
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj hhead)
    exact ⟨x, hx, he' ((hι₂ x).1.trans (hx ▸ e₁.symm)) ((hι₂ x).2.trans (hx ▸ e₂.symm))⟩
  choose xd hxd₁ hxd₂ using hdisc
  have hface₁ : ∀ j, hE₁.faceMap (Sum.inr j) = M₀.face (xd j) := fun j => by
    rw [← hE₁.faceMap_face, hxd₁]; exact congrArg _ (S.base.2 _).symm
  have hface₂ : ∀ j, hE₂.faceMap (Sum.inr j) = M₀.face (xd j) := fun j => by
    rw [← hE₂.faceMap_face, hxd₂]; exact congrArg _ (S'.base.2 _).symm
  have hinl₁ : ∀ t j, hE₁.faceMap (Sum.inl t) ≠ hE₁.faceMap (Sum.inr j) := fun t j e => by
    rcases (hE₁.faceMap_eq_iff _ _).1 e with e | ⟨-, e | e⟩
    exacts [Sum.inl_ne_inr e, Sum.inr_ne_inl (e.trans htc), Sum.inr_ne_inl (e.trans htd₁)]
  have hinl₂ : ∀ t j, hE₂.faceMap (Sum.inl t) ≠ hE₂.faceMap (Sum.inr j) := fun t j e => by
    rcases (hE₂.faceMap_eq_iff _ _).1 e with e | ⟨-, e | e⟩
    exacts [Sum.inl_ne_inr e, Sum.inr_ne_inl (e.trans hfu₁),
      Sum.inr_ne_inl (e.trans ((congrArg S'.face hw₁).trans
        (((S'.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hτb)))]
  have hinr : ∀ j j', hE₁.faceMap (Sum.inr j) = hE₁.faceMap (Sum.inr j') → j = j' := by
    intro j j' e
    rcases (hE₁.faceMap_eq_iff _ _).1 e with e | ⟨-, e | e⟩
    exacts [Sum.inr.inj e, absurd (e.trans htc) Sum.inr_ne_inl,
      absurd (e.trans htd₁) Sum.inr_ne_inl]
  -- the first sides
  let base : F₀ → D₀ := fun f =>
    if hj : ∃ j, hE₁.faceMap (Sum.inr j) = f then xd hj.choose else surjInv M₀.face_surjective f
  have hbase : ∀ f, M₀.face (base f) = f := fun f => by
    by_cases hj : ∃ j, hE₁.faceMap (Sum.inr j) = f
    · simp only [base, dif_pos hj]
      exact (hface₁ _).symm.trans hj.choose_spec
    · simp only [base, dif_neg hj]
      exact surjInv_eq _ _
  have hbd : ∀ j, base (hE₁.faceMap (Sum.inr j)) = xd j := fun j => by
    have hj : ∃ j', hE₁.faceMap (Sum.inr j') = hE₁.faceMap (Sum.inr j) := ⟨j, rfl⟩
    simp only [base, dif_pos hj]
    exact congrArg xd (hinr _ _ hj.choose_spec)
  have ho : restrictOrientation hE₂ S'.orientation = restrictOrientation hE₁ S.orientation := by
    refine Subtype.ext (funext fun x => decide_eq_decide.2 ?_)
    rw [← (hι₂ x).1, ← (hι₂ x).2]
    exact h.strictMono.lt_iff_lt.symm
  have hcol : ∀ {α : Type u} (Y : ι → α), ∃ Y₀ : F₀ → Option α,
      (∀ f, Sum.elim (fun _ => none) (fun j => some (Y j)) f = Y₀ (hE₁.faceMap f)) ∧
        (∀ f, Sum.elim (fun _ => none) (fun j => some (Y j)) f = Y₀ (hE₂.faceMap f)) ∧
        Y₀ (hE₁.faceMap (S.toMap.face dT)) = none ∧
        Y₀ (hE₂.faceMap (S'.toMap.face u₁)) = none := by
    intro α Y
    refine ⟨fun f => if hj : ∃ j, hE₁.faceMap (Sum.inr j) = f then some (Y hj.choose) else none,
      ?_, ?_, ?_, ?_⟩
    · rintro (t | j) <;> dsimp only
      · rw [dif_neg fun ⟨j, hj⟩ => hinl₁ t j hj.symm]; rfl
      · rw [dif_pos ⟨j, rfl⟩]
        exact congrArg (fun i => some (Y i)) (hinr _ _ (Exists.choose_spec
          (⟨j, rfl⟩ : ∃ j', hE₁.faceMap (Sum.inr j') = hE₁.faceMap (Sum.inr j)))).symm
    · rintro (t | j) <;> dsimp only
      · rw [dif_neg fun ⟨j, hj⟩ =>
          hinl₂ t j (((hface₂ j).trans (hface₁ j).symm).trans hj).symm]
        rfl
      · have he : hE₂.faceMap (Sum.inr j) = hE₁.faceMap (Sum.inr j) :=
          (hface₂ j).trans (hface₁ j).symm
        show some (Y j) = _
        rw [he, dif_pos ⟨j, rfl⟩]
        exact congrArg (fun i => some (Y i)) (hinr _ _ (Exists.choose_spec
          (⟨j, rfl⟩ : ∃ j', hE₁.faceMap (Sum.inr j') = hE₁.faceMap (Sum.inr j)))).symm
    · dsimp only
      rw [show S.toMap.face dT = _ from htc, dif_neg fun ⟨j, hj⟩ => hinl₁ tc j hj.symm]
    · dsimp only
      rw [hnew, show S.toMap.face dT = _ from htc, dif_neg fun ⟨j, hj⟩ => hinl₁ tc j hj.symm]
  refine ⟨D₀, V₀, E₀, F₀, hfin, M₀, restrictOrientation hE₁ S.orientation, ι₁, ι₂, u₁,
    ⟨splitFirstSide hE₁ base, face_splitFirstSide hE₁ hbase⟩,
    ⟨splitFirstSide hE₂ base, face_splitFirstSide hE₂ hbase⟩,
    ⟨mergedFirstSide hE₁ base, face_mergedFirstSide hE₁ hbase⟩,
    ⟨mergedFirstSide hE₂ base, face_mergedFirstSide hE₂ hbase⟩,
    eraseCompatible_split_merged hE₁ hbase S.orientation,
    ho ▸ eraseCompatible_split_merged hE₂ hbase S'.orientation,
    ⟨s₂₁, r₂₁⟩, ⟨⟨u₁a, u₁b⟩, ⟨hu₁.symm ▸ u₂a, hu₁.symm ▸ u₂b⟩, ?_, ?_⟩, hι₂,
    fun j => ?_, fun j => ?_, fun f hf => ?_, hnew, fun j => (hface₂ j).trans (hface₁ j).symm,
    fun {α} Y => ?_⟩
  · show φ (N' (Dart.flip K' u₁)).1.1 = d
    rw [hw₁]; exact w₂a
  · show φ (N' (Dart.flip K' u₁)).1.2 = b
    rw [hw₁]; exact w₂b
  · show _ = splitFirstSide hE₁ base (Sum.inr j)
    have h₁ : (Sum.inr j : K.OrdTriangle ⊕ ι) ≠ S.toMap.face dT := fun e =>
      Sum.inr_ne_inl (e.trans htc)
    have h₂ : (Sum.inr j : K.OrdTriangle ⊕ ι) ≠ S.toMap.face (S.toMap.flip dT) := fun e =>
      Sum.inr_ne_inl (e.trans htd₁)
    rw [splitFirstSide, if_neg h₁, if_neg h₂, hbd, hxd₁]
  · show _ = splitFirstSide hE₂ base (Sum.inr j)
    have h₁ : (Sum.inr j : K'.OrdTriangle ⊕ ι) ≠ S'.toMap.face u₁ := fun e =>
      Sum.inr_ne_inl (e.trans hfu₁)
    have h₂ : (Sum.inr j : K'.OrdTriangle ⊕ ι) ≠ S'.toMap.face (S'.toMap.flip u₁) := fun e =>
      Sum.inr_ne_inl (e.trans ((congrArg S'.face hw₁).trans
        (((S'.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hτb)))
    rw [splitFirstSide, if_neg h₁, if_neg h₂,
      show hE₂.faceMap (Sum.inr j) = hE₁.faceMap (Sum.inr j) from
        (hface₂ j).trans (hface₁ j).symm, hbd, hxd₂]
  · show mergedFirstSide hE₁ base f = mergedFirstSide hE₂ base f
    rw [mergedFirstSide, if_neg hf, mergedFirstSide, if_neg (hnew.symm ▸ hf)]
  · exact hcol Y

end IsFlip

end ShortProofs.TuraevViroExtended
