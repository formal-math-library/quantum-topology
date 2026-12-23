/-
The vertices at the ends of the tube of an almost normal sphere.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellDictionary
import Canon.Lemmas.NormalSurfaces.Tube.ConnectedParts
import Canon.Lemmas.NormalSurfaces.Tube.Sphere

/-!
# A tubed sphere and two vertices

The filled surface of a sphere with a tube consists of two spheres, one through each filling
disc.  When every normal sphere is the link of a vertex both are links, so the filling discs are
triangles.  If both links were at one vertex they would be nested at every corner and their
triangles at the two corners on the edge of the tube would not be next to each other.

## Main results

* `NormalSurfaces.exists_vertex_ne_of_tubed_sphere`: the tube runs along an edge with two
  different vertices.
-/

open Set Metric NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {S : Set g.space} {T : TubeFamily g S}
  (F : FilledSurface T)

/-- Two parts are equal when the sets hold the same pieces. -/
theorem piecePart_congr {τ : Type} {x : τ × Fin 10 → ℕ} {R R' : Set (τ × Fin 10 × ℕ)}
    (h : ∀ p : τ × Fin 10 × ℕ, p.2.2 < x (p.1, p.2.1) → (p ∈ R ↔ p ∈ R')) :
    piecePart x R = piecePart x R' := funext fun r => by
  classical
  simp only [piecePart, Nat.count_eq_card_filter_range]
  exact congrArg Finset.card
    (Finset.filter_congr fun j hj => h (r.1, r.2, j) (Finset.mem_range.1 hj))

/-- A piece of a set gives the part a piece of its type. -/
theorem piecePart_pos {τ : Type} {x : τ × Fin 10 → ℕ} {R : Set (τ × Fin 10 × ℕ)}
    {p : τ × Fin 10 × ℕ} (hp : p ∈ R) (hj : p.2.2 < x (p.1, p.2.1)) :
    0 < piecePart x R (p.1, p.2.1) :=
  (Nat.zero_le _).trans_lt (partPiece_lt hp hj)

/-- When there are triangles only, adjacent pieces have the same number. -/
theorem index_eq_of_reflTransGen {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
    (h : ∀ t k, 0 < x (t, k) → k.val < 4) {p q : τ × Fin 10 × ℕ}
    (hpq : Relation.ReflTransGen (g.PiecesAdjacent x) p q) : p.2.2 = q.2.2 := by
  induction hpq with
  | refl => rfl
  | tail _ hadj ih =>
    rename_i r s
    obtain ⟨a, b, i, -, ⟨hr, har, hri⟩, -, ⟨hs, has, hsi⟩⟩ := hadj
    have key : ∀ (k : Fin 10) (a b : Fin 4), k.val < 4 → arcNumber k a b = 1 → k.val = b.val := by
      decide
    rw [pieceLayer, if_pos (key _ _ _ (h _ _ ((Nat.zero_le _).trans_lt hr)) har)] at hri
    rw [pieceLayer, if_pos (key _ _ _ (h _ _ ((Nat.zero_le _).trans_lt hs)) has)] at hsi
    omega

namespace FilledSurface

/-- **The filled surface consists of two spherical vertex links, one through each filling
disc.** -/
theorem exists_link_parts (hrev : g.HasNoReversedEdge)
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hN : ∀ R : Set g.space, g.IsNormalSurface R →
      Nonempty (R ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v R) :
    ∃ v w : g.space, T.num = g.linkCoordinates v + g.linkCoordinates w ∧
      0 < g.linkCoordinates v (T.tet, F.fst.1) ∧ 0 < g.linkCoordinates w (T.tet, F.snd.1) ∧
      ¬ Relation.ReflTransGen (g.PiecesAdjacent T.num)
        (T.tet, F.fst.1, (F.fst.2 : ℕ)) (T.tet, F.snd.1, (F.snd.2 : ℕ)) ∧
      ∀ p : Fin n × Fin 10 × ℕ, p.2.2 < T.num (p.1, p.2.1) →
        Relation.ReflTransGen (g.PiecesAdjacent T.num) (T.tet, F.fst.1, (F.fst.2 : ℕ)) p ∨
          Relation.ReflTransGen (g.PiecesAdjacent T.num) (T.tet, F.snd.1, (F.snd.2 : ℕ)) p := by
  classical
  obtain ⟨hχ, hclass⟩ := F.sphere_dictionary hrev hS
  set p₀ : Fin n × Fin 10 × ℕ := (T.tet, F.fst.1, (F.fst.2 : ℕ)) with hp₀
  set q₀ : Fin n × Fin 10 × ℕ := (T.tet, F.snd.1, (F.snd.2 : ℕ)) with hq₀
  have hp : p₀.2.2 < T.num (p₀.1, p₀.2.1) := F.fst.2.isLt
  have hq : q₀.2.2 < T.num (q₀.1, q₀.2.1) := F.snd.2.isLt
  have hc := T.isCompatible
  have hoct : ∀ t k, 7 ≤ k.val → T.num (t, k) = 0 := fun t k hk => by
    by_contra h
    exact absurd (T.no_octagon t k h) (by omega)
  have hsymm : ∀ {u v}, Relation.ReflTransGen (g.PiecesAdjacent T.num) u v →
      Relation.ReflTransGen (g.PiecesAdjacent T.num) v u := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h2 ih => exact ih.head (piecesAdjacent_symm g h2)
  have hnot : ¬ Relation.ReflTransGen (g.PiecesAdjacent T.num) p₀ q₀ := fun h => by
    have hall : ∀ p : Fin n × Fin 10 × ℕ, p.2.2 < T.num (p.1, p.2.1) →
        Relation.ReflTransGen (g.PiecesAdjacent T.num) p₀ p := fun p hp' =>
      (hclass p hp').elim id h.trans
    have := HasEulerCharacteristic.le_two g T.arcSum_eq hc
      (fun t k hk => (hoct t k hk).trans_le zero_le_one) hrev
      ⟨⟨(p₀.1, p₀.2.1), (Nat.zero_le _).trans_lt hp⟩,
        fun p q hp' hq' => (hsymm (hall p hp')).trans (hall q hq')⟩ hχ
    omega
  set R := {r | Relation.ReflTransGen (g.PiecesAdjacent T.num) p₀ r}
  set R' := {r | Relation.ReflTransGen (g.PiecesAdjacent T.num) q₀ r}
  have hR : IsPieceSet g T.num R := fun a b e =>
    ⟨fun h => h.tail e, fun h => h.tail (piecesAdjacent_symm g e)⟩
  have hR' : IsPieceSet g T.num R' := fun a b e =>
    ⟨fun h => h.tail e, fun h => h.tail (piecesAdjacent_symm g e)⟩
  have hsum : piecePart T.num R + piecePart T.num R' = T.num := by
    rw [← piecePart_congr (R := Rᶜ) (R' := R') fun r hr =>
      ⟨fun h => (hclass r hr).resolve_left h, fun h h' => hnot (h'.trans (hsymm h))⟩]
    exact piecePart_add_compl
  have hy := arcSum_piecePart_eq hc T.arcSum_eq hR
  have hz := arcSum_piecePart_eq hc T.arcSum_eq hR'
  have hyc := isConnectedCoordinates_piecePart hc T.arcSum_eq hp
  have hzc := isConnectedCoordinates_piecePart hc T.arcSum_eq hq
  obtain ⟨χy, hχy⟩ := g.exists_hasEulerCharacteristic hy
  obtain ⟨χz, hχz⟩ := g.exists_hasEulerCharacteristic hz
  have hadd := HasEulerCharacteristic.add g hrev hy hχy hχz
  rw [hsum] at hadd
  have h4 := hχ.unique g hadd
  have hle : ∀ (U : Set (Fin n × Fin 10 × ℕ)) t k, 7 ≤ k.val → piecePart T.num U (t, k) ≤ 1 :=
    fun U t k hk => (piecePart_le (t, k)).trans ((hoct t k hk).trans_le zero_le_one)
  have h2 := HasEulerCharacteristic.le_two g hy (hc.mono piecePart_le) (hle R) hrev hyc hχy
  have h3 := HasEulerCharacteristic.le_two g hz (hc.mono piecePart_le) (hle R') hrev hzc hχz
  obtain rfl : χy = 2 := by omega
  obtain rfl : χz = 2 := by omega
  have hlink : ∀ c : Fin n × Fin 10 → ℕ, c ≤ T.num →
      (∀ f b, arcSum c f b = arcSum c (g.partner f) (g.vertexMap f b)) →
      g.IsConnectedCoordinates c → g.HasEulerCharacteristic c 2 →
      ∃ v, c = g.linkCoordinates v := by
    intro c hcle hcs hcon hc2
    refine (g.isCellDictionary hrev).exists_eq_linkCoordinates hN
      ((g.solvesAll_matchingEquations_iff c).2 hcs) (hc.mono hcle) ?_ hcon hc2
    refine Finset.sum_eq_zero fun t _ => ?_
    have h : ∀ k : Fin 10, 7 ≤ k.val → c (t, k) = 0 := fun k hk =>
      Nat.le_zero.1 ((hcle (t, k)).trans_eq (hoct t k hk))
    simp [h 7 (by decide), h 8 (by decide), h 9 (by decide)]
  obtain ⟨v, hv⟩ := hlink _ piecePart_le hy hyc hχy
  obtain ⟨w, hw⟩ := hlink _ piecePart_le hz hzc hχz
  refine ⟨v, w, ?_, ?_, ?_, hnot, hclass⟩
  · rw [← hv, ← hw, hsum]
  · rw [← hv]
    exact piecePart_pos (Relation.ReflTransGen.refl : p₀ ∈ R) hp
  · rw [← hw]
    exact piecePart_pos (Relation.ReflTransGen.refl : q₀ ∈ R') hq

/-- A filling disc that is a triangle is at an end of the tube edge. -/
theorem eq_or_eq_of_mem_edge {a : Fin 4} {p : Σ k : Fin 10, Fin (T.num (T.tet, k))}
    (hpa : p.1.val = a.val)
    (hp : (F.piece T.tet p ∩ edgeOf (T.order 0) (T.order 1)).Nonempty) :
    a = T.order 0 ∨ a = T.order 1 := by
  have h01 : T.order 0 ≠ T.order 1 := T.order.injective.ne (by decide)
  obtain ⟨c, hc0, hc1⟩ :=
    (by decide : ∀ b i : Fin 4, ∃ c, c ≠ b ∧ c ≠ i) (T.order 0) (T.order 1)
  have hk : p.1 = a.castLE (by norm_num) := Fin.ext hpa
  have hne : arcNumber (a.castLE (by norm_num) : Fin 10) c (T.order 0) +
      arcNumber (a.castLE (by norm_num) : Fin 10) c (T.order 1) ≠ 0 := fun h => by
    have he := encard_inter_edgeOf (F.isPiece T.tet p) hc0 hc1 h01
    rw [hk, h, Nat.cast_zero, encard_eq_zero] at he
    exact hp.ne_empty he
  exact (by decide : ∀ a c P Q : Fin 4, arcNumber (a.castLE (Nat.le_add_right 4 6) : Fin 10) c P +
    arcNumber (a.castLE (Nat.le_add_right 4 6) : Fin 10) c Q ≠ 0 → a = P ∨ a = Q) a c _ _ hne

/-- No other piece of the filled surface meets the edge of the tube between the filling discs. -/
theorem false_of_between {a b : Fin 4} (hab : a ≠ b) (haP : a = T.order 0 ∨ a = T.order 1)
    (hbP : b = T.order 0 ∨ b = T.order 1)
    (hedge : edgeOf (T.order 0) (T.order 1) = edgeOf a b) {u z e : stdSimplex ℝ (Fin 4)}
    (hu : u ∈ T.disc T.tet T.fstPiece ∩ edgeOf (T.order 0) (T.order 1))
    (hz : z ∈ T.disc T.tet T.sndPiece ∩ edgeOf (T.order 0) (T.order 1))
    {p : Σ k : Fin 10, Fin (T.num (T.tet, k))} (hp1 : p ≠ F.fst) (hp2 : p ≠ F.snd)
    (hep : e ∈ F.piece T.tet p) (he : e ∈ edgeOf a b)
    (h1 : (u : Fin 4 → ℝ) b < (e : Fin 4 → ℝ) b) (h2 : (e : Fin 4 → ℝ) b < (z : Fin 4 → ℝ) b) :
    False := by
  have hsum : ∀ y ∈ edgeOf a b, (y : Fin 4 → ℝ) a + (y : Fin 4 → ℝ) b = 1 := fun y hy => by
    rw [← Finset.sum_pair hab, ← stdSimplex.sum_eq_one y]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hy i
      (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))
  have hS' : e ∈ g.tetrahedronPart T.tet S :=
    F.part_tet.symm ▸ Or.inr (mem_iUnion₂.2 ⟨p, ⟨hp1, hp2⟩, hep⟩)
  have nb := T.not_between hu hz ⟨hS', hedge ▸ he⟩
  rw [min_lt_iff, max_le_iff] at nb
  have su := hsum u (hedge ▸ hu.2)
  have sz := hsum z (hedge ▸ hz.2)
  have se := hsum e he
  rcases haP with ha | ha
  · rw [← ha] at nb
    linarith [(nb (Or.inr (by linarith))).1]
  · have hb : b = T.order 0 := hbP.resolve_right fun h => hab (ha.trans h.symm)
    rw [← hb] at nb
    linarith [(nb (Or.inl h1)).2]

end FilledSurface

/-- At a corner the arc with a given number ends on the edge in the piece with that number. -/
private theorem exists_corner_point (F : FilledSurface T) {c : Fin 4}
    {L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}
    (hL : IsArcLayout c (fun b => arcSum T.num (T.tet, c) b) L)
    (hLp : ∀ p : Σ k : Fin 10, Fin (T.num (T.tet, k)), F.piece T.tet p ∩ faceSet c =
      ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc T.num (T.tet, p.1, (p.2 : ℕ)) c b i), L b i)
    {d d' : Fin 4} (hdd' : d ≠ d') (hcd : c ≠ d) (hcd' : c ≠ d') (i : ℕ)
    (hi : i < T.num (T.tet, d.castLE (by norm_num))) :
    i < arcSum T.num (T.tet, c) d ∧ ∃ p : Σ k : Fin 10, Fin (T.num (T.tet, k)),
      p.1.val = d.val ∧ (p.2 : ℕ) = i ∧ ∃ y ∈ L d i ∩ edgeOf d d', y ∈ F.piece T.tet p := by
  have harc : IsPieceArc T.num (T.tet, d.castLE (by norm_num), i) c d i :=
    ⟨hi, arcNumber_corner hcd, by simp [pieceLayer]⟩
  obtain ⟨y, hy, -⟩ := (hL.isCornerArc d i harc.lt_arcSum).existsUnique_end hcd'.symm hdd'.symm
  refine ⟨harc.lt_arcSum, ⟨d.castLE (by norm_num), ⟨i, hi⟩⟩, rfl, rfl, y, hy,
    ((hLp _).superset ?_).1⟩
  exact mem_iUnion.2 ⟨d, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨harc, hy.1⟩⟩⟩

/-- A link has triangles only. -/
private theorem val_lt_four_of_linkCoordinates {u : g.space} {t : Fin n} {k : Fin 10}
    (h : 0 < g.linkCoordinates u (t, k)) : k.val < 4 := by
  by_contra h4
  simp [linkCoordinates, h4] at h

/-- A triangle of a link is at a corner at the vertex. -/
private theorem vertex_eq_of_linkCoordinates {u : g.space} {t : Fin n} {a : Fin 4}
    (h : 0 < g.linkCoordinates u (t, a.castLE (by norm_num))) : g.vertex t a = u := by
  simp only [linkCoordinates, Fin.val_castLE] at h
  split_ifs at h with h4 hu
  · exact hu
  all_goals omega

/-- **The tube of a sphere runs along an edge with two different vertices, when every normal
sphere is the link of a vertex.** -/
theorem TubeFamily.exists_vertex_ne (T : TubeFamily g S) (hrev : g.HasNoReversedEdge)
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hN : ∀ R : Set g.space, g.IsNormalSurface R →
      Nonempty (R ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v R) :
    g.vertex T.tet (T.order 0) ≠ g.vertex T.tet (T.order 1) := by
  classical
  obtain ⟨F⟩ := T.exists_filledSurface
  obtain ⟨v, w, hx, hva, hwb, hnot, hclass⟩ := F.exists_link_parts hrev hS hN
  have hk4 : ∀ t k, 0 < T.num (t, k) → k.val < 4 := fun t k h => by
    rw [hx, Pi.add_apply] at h
    rcases Nat.eq_zero_or_pos (g.linkCoordinates v (t, k)) with h0 | h0
    · exact val_lt_four_of_linkCoordinates (u := w) (t := t) (by omega)
    · exact val_lt_four_of_linkCoordinates h0
  let a : Fin 4 := ⟨F.fst.1.val, val_lt_four_of_linkCoordinates hva⟩
  let b : Fin 4 := ⟨F.snd.1.val, val_lt_four_of_linkCoordinates hwb⟩
  have hka : (a.castLE (by norm_num) : Fin 10) = F.fst.1 := Fin.ext rfl
  have hkb : (b.castLE (by norm_num) : Fin 10) = F.snd.1 := Fin.ext rfl
  have hab : a ≠ b := fun e => T.kind_ne (by
    rw [← F.fst_kind, ← F.snd_kind, ← hka, ← hkb, e])
  have hdisc : ∀ t p, IsNormalDisc (F.piece t p) := fun t p =>
    isNormalDisc_of_isPieceOfType (T.no_octagon _ _ (Fin.pos p.2).ne') (F.isPiece t p)
  obtain ⟨u, huD, hue⟩ := T.exists_mem_edge (Or.inl rfl : T.fstPiece = T.fstPiece ∨ _)
  obtain ⟨z, hzD, hze⟩ := T.exists_mem_edge (Or.inr rfl : T.sndPiece = T.fstPiece ∨ _)
  have huF : u ∈ F.piece T.tet F.fst :=
    (F.fst_trace.superset ⟨T.disc_fst ▸ huD, edgeOf_subset_simplexBoundary _ _ hue⟩).1
  have hzF : z ∈ F.piece T.tet F.snd :=
    (F.snd_trace.superset ⟨T.disc_snd ▸ hzD, edgeOf_subset_simplexBoundary _ _ hze⟩).1
  have haP := F.eq_or_eq_of_mem_edge (a := a) rfl ⟨u, huF, hue⟩
  have hbP := F.eq_or_eq_of_mem_edge (a := b) rfl ⟨z, hzF, hze⟩
  have hedge : edgeOf (T.order 0) (T.order 1) = edgeOf a b := by
    rcases haP with ha | ha <;> rcases hbP with hb | hb <;>
      first
        | exact absurd (ha.trans hb.symm) hab
        | (rw [ha, hb]; done)
        | (rw [ha, hb]; ext y; exact ⟨fun h i h1 h2 => h i (by tauto) (by tauto),
            fun h i h1 h2 => h i (by tauto) (by tauto)⟩)
  rw [← hka] at hva
  rw [← hkb] at hwb
  intro hvert
  obtain rfl : v = w := by
    have : g.vertex T.tet a = g.vertex T.tet b := by
      rcases haP with ha | ha <;> rcases hbP with hb | hb <;> rw [ha, hb] <;>
        first | exact hvert | exact hvert.symm
    rw [← vertex_eq_of_linkCoordinates hva, ← vertex_eq_of_linkCoordinates hwb, this]
  have htwo : T.num (T.tet, a.castLE (by norm_num)) = 2 ∧
      T.num (T.tet, b.castLE (by norm_num)) = 2 := by
    rw [hx]
    simp [linkCoordinates, vertex_eq_of_linkCoordinates hva, vertex_eq_of_linkCoordinates hwb]
  -- the numbers of the two filling discs differ
  have hij : (F.fst.2 : ℕ) + (F.snd.2 : ℕ) = 1 := by
    have hi := F.fst.2.isLt.trans_eq (hka ▸ htwo.1 : T.num (T.tet, F.fst.1) = 2)
    have hj := F.snd.2.isLt.trans_eq (hkb ▸ htwo.2 : T.num (T.tet, F.snd.1) = 2)
    rcases hclass (T.tet, a.castLE (by norm_num), 1 - (F.fst.2 : ℕ)) (by
      simp only [htwo.1]; omega) with h | h <;>
        have := index_eq_of_reflTransGen hk4 h <;> simp only at this <;> omega
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  obtain ⟨L, hL, -, hLp⟩ := F.layered T.tet c
  have hba : edgeOf a b = edgeOf b a := by
    ext y
    exact ⟨fun h i h1 h2 => h i h2 h1, fun h i h1 h2 => h i h2 h1⟩
  have hA := exists_corner_point F hL hLp hab hca hcb
  have hB := exists_corner_point F hL hLp hab.symm hcb hca
  -- the points of the two filling discs on the edge
  obtain ⟨hLa, p, hp, hpi, u', hu', hu'p⟩ :=
    hA F.fst.2 (F.fst.2.isLt.trans_eq (congrArg (fun k => T.num (T.tet, k)) hka.symm))
  obtain ⟨hLb, q, hq, hqi, z', hz', hz'q⟩ :=
    hB F.snd.2 (F.snd.2.isLt.trans_eq (congrArg (fun k => T.num (T.tet, k)) hkb.symm))
  obtain rfl : p = F.fst := Sigma.ext (Fin.ext hp) ((Fin.heq_ext_iff (by
    rw [show p.1 = F.fst.1 from Fin.ext hp])).2 hpi)
  obtain rfl : q = F.snd := Sigma.ext (Fin.ext hq) ((Fin.heq_ext_iff (by
    rw [show q.1 = F.snd.1 from Fin.ext hq])).2 hqi)
  obtain rfl : u' = u := (hdisc _ _).inter_edgeOf_subsingleton hab ⟨hu'p, hu'.2⟩
    ⟨huF, hedge ▸ hue⟩
  obtain rfl : z' = z := (hdisc _ _).inter_edgeOf_subsingleton hab ⟨hz'q, hba ▸ hz'.2⟩
    ⟨hzF, hedge ▸ hze⟩
  have hsum : ∀ y ∈ edgeOf a b, (y : Fin 4 → ℝ) a + (y : Fin 4 → ℝ) b = 1 := fun y hy => by
    rw [← Finset.sum_pair hab, ← stdSimplex.sum_eq_one y]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hy i
      (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))
  -- no other point of the surface lies between them
  have hbetween := fun (e : stdSimplex ℝ (Fin 4)) p => F.false_of_between (e := e) (p := p) hab haP
    hbP hedge ⟨huD, hue⟩ ⟨hzD, hze⟩
  rcases Nat.eq_zero_or_pos (F.fst.2 : ℕ) with hi | hi
  · obtain ⟨hL1, p, hp, hp1, e, he, hep⟩ := hA 1 (by omega)
    refine hbetween e p (fun h => by subst h; omega) (fun h => hab (Fin.ext ?_)) hep he.2 ?_ ?_
    · subst h
      exact hp.symm
    · exact hL.ordered a b hcb.symm hab.symm (F.fst.2 : ℕ) 1 (by omega) hL1 u' hu' e he
    · exact (hL.isCornerArc a 1 hL1).end_lt_of_ne (hL.isCornerArc b _ hLb)
        (hL.disjoint a 1 hL1 b _ hLb (fun h => hab (congrArg Prod.fst h))) hab.symm he
        ⟨hz'.1, hba ▸ hz'.2⟩
  · obtain ⟨hL1, q, hq, hq1, e, he, heq⟩ := hB 1 (by omega)
    have he' : e ∈ L b 1 ∩ edgeOf a b := ⟨he.1, hba ▸ he.2⟩
    refine hbetween e q (fun h => hab (Fin.ext ?_)) (fun h => by subst h; omega) heq he'.2 ?_ ?_
    · subst h
      exact hq
    · exact (hL.isCornerArc a _ hLa).end_lt_of_ne (hL.isCornerArc b 1 hL1)
        (hL.disjoint a _ hLa b 1 hL1 (fun h => hab (congrArg Prod.fst h))) hab.symm hu' he'
    · have := hL.ordered b a hca.symm hab (F.snd.2 : ℕ) 1 (by omega) hL1 z' hz' e he
      linarith [hsum z' (hba ▸ hz'.2), hsum e he'.2]

/-- **An almost normal sphere with a tube has an edge with two different vertices, when every
normal sphere is the link of a vertex.** -/
theorem exists_vertex_ne_of_tubed_sphere (hrev : g.HasNoReversedEdge) {t₀ : Fin n}
    {A B : Set (stdSimplex ℝ (Fin 4))} (hA : IsTubedPiece A)
    (hpar : ¬ IsParallelTubedPiece A) (hB : IsNormalPieces B)
    (hAB : Disjoint A B) (hpart₀ : g.tetrahedronPart t₀ S = A ∪ B)
    (hrest : ∀ t, t ≠ t₀ → IsNormalPieces (g.tetrahedronPart t S))
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hN : ∀ R : Set g.space, g.IsNormalSurface R →
      Nonempty (R ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v R) :
    ∃ (t : Fin n) (a b : Fin 4), a ≠ b ∧ g.vertex t a ≠ g.vertex t b := by
  obtain ⟨T⟩ := exists_tubeFamily hA hpar hB hAB hpart₀ hrest
  exact ⟨T.tet, T.order 0, T.order 1, T.order.injective.ne (by decide),
    T.exists_vertex_ne hrev hS hN⟩

end NormalSurfaces
