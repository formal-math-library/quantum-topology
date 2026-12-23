/-
The balls over a component that vanishes.
-/
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.NormalSurface.Skeleton.Descent
import Canon.Lemmas.NormalSurfaces.Crushing.Fibres
import Canon.NormalSurfaces.BallJoins.Proofs.GluedFillings
import Canon.NormalSurfaces.Filling.Proofs.SpanRegions
import Canon.NormalSurfaces.Filling.Proofs.StateSides

/-!
# The balls over an interval at an edge

The balls over an interval in the tetrahedra at an edge meet in their regions in the faces at the
edge, each the next one, and all have the segment in common.

## Main results

* `NormalSurfaces.State.IsSpan.eq_or_of_block`: where two of the balls meet.
* `NormalSurfaces.State.IsSpan.exists_only_neighbour`: a ball over an interval has one neighbour.
-/

open Set Topology NormalSurface BallCut TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A set in a face and its copy in the glued face have one image in the glued space. -/
theorem image_mk_permPoint {t : τ} {c : Fin 4} {S : Set (stdSimplex ℝ (Fin 4))}
    (hS : S ⊆ faceSet c) :
    (fun y => Quot.mk g.Glued ⟨(g.partner (t, c)).1, y⟩) ''
        (permPoint (g.vertexMap (t, c)) '' S) =
      (fun y => Quot.mk g.Glued ⟨t, y⟩) '' S := by
  rw [image_image]
  exact image_congr fun y hy =>
    (Quot.sound ((g.glued_iff _ _).2 ⟨c, hS hy, rfl, rfl⟩)).symm

/-- What passes across the faces holds of a whole class of pairs of corners. -/
theorem forall_of_endPair_eq {e : g.EndPair} {S : τ → Fin 4 → Fin 4 → Prop}
    (hS : ∀ t a b c, g.endPair (t, a, b) = e → c ≠ a → c ≠ b → S t a b →
      S (g.partner (t, c)).1 (g.vertexMap (t, c) a) (g.vertexMap (t, c) b))
    {t t' : τ} {a b a' b' : Fin 4} (h₀ : g.endPair (t, a, b) = e) (h : S t a b)
    (h' : g.endPair (t', a', b') = e) : S t' a' b' := by
  set S' : τ × Fin 4 × Fin 4 → Prop := fun x => g.endPair x = e → S x.1 x.2.1 x.2.2
  refine (congrArg (Quot.lift S' fun x y hxy => propext ?_) (h'.trans h₀.symm)).to_iff.2
    (fun _ => h) h'
  obtain ⟨s, u, v⟩ := x
  obtain ⟨c, hcu, hcv, rfl⟩ := hxy
  dsimp only at hcu hcv
  have he := g.endPair_map (t := s) hcu hcv
  constructor
  · exact fun hx hy => hS s u v c (he.symm.trans hy) hcu hcv (hx (he.symm.trans hy))
  · intro hy hx
    have hne : ∀ w, c ≠ w → (g.partner (s, c)).2 ≠ g.vertexMap (s, c) w := fun w hw =>
      g.vertexMap_self (s, c) ▸ (g.vertexMap (s, c)).injective.ne hw
    have := hS _ _ _ (g.partner (s, c)).2 (he.trans hx) (hne u hcu) (hne v hcv)
      (hy (he.trans hx))
    simpa only [Prod.mk.eta, g.partner_partner, g.vertexMap_partner, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply] using this

/-- The images of the segments of one class are one. -/
theorem image_mk_spanArc {e : g.EndPair} {i j : ℕ} {t : τ} {a b : Fin 4}
    (he : g.endPair (t, a, b) = e) {t' : τ} {a' b' : Fin 4}
    (he' : g.endPair (t', a', b') = e) :
    (fun y => Quot.mk g.Glued ⟨t', y⟩) '' spanArc N a' b' i j =
      (fun y => Quot.mk g.Glued ⟨t, y⟩) '' spanArc N a b i j := by
  refine forall_of_endPair_eq (S := fun s u v => (fun y => Quot.mk g.Glued ⟨s, y⟩) ''
    spanArc N u v i j = (fun y => Quot.mk g.Glued ⟨t, y⟩) '' spanArc N a b i j)
    (fun s u v f _ hfu hfv hs => ?_) he rfl he'
  rw [← image_permPoint_spanArc, image_mk_permPoint (spanArc_subset_faceSet hfu hfv), hs]

namespace State.IsSpan

variable {Q : State g N} {P : τ → Set (Point N)} {e : g.EndPair} {i j : ℕ}
  (h : Q.IsSpan P e i j) {t : τ} {a b c : Fin 4}
include h

/-- The other pair of corners of a class in the same component is the same. -/
theorem eq_of_mem_boundaryPart (hrev : g.HasNoReversedEdge) (he : g.endPair (t, a, b) = e)
    {a' b' : Fin 4} (he' : g.endPair (t, a', b') = e) {p p' : Point N}
    (hp : p ∈ Point.edgeSpan N a b i j) (hp' : p' ∈ Point.edgeSpan N a' b' i j)
    {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ Q.dual.boundaryPart t p) (hx' : x ∈ Q.dual.boundaryPart t p') :
    a' = a ∧ b' = b := by
  have hab := h.ne t a b he
  have hc : Q.dual.Conn t p p' := by
    by_contra hne
    exact disjoint_left.1 (disjoint_boundaryPart hne) hx hx'
  have hq := h.conn t a b p p' he hp hc
  rcases Point.eq_or_swap_of_inner (Point.inner_of_mem_edgeSpan hab h.one_le h.le_order hq) hab
    hq.1 hp'.1 with e' | ⟨rfl, rfl⟩
  · exact e'
  · exact absurd (he.trans he'.symm) (hrev t _ _ hab)

/-- Glued faces show the same region of an interval. -/
theorem image_spanRegion (he : g.endPair (t, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b) :
    permPoint (g.vertexMap (t, c)) '' Q.spanRegion t a b i j c =
      Q.spanRegion (g.partner (t, c)).1 (g.vertexMap (t, c) a) (g.vertexMap (t, c) b) i j
        (g.vertexMap (t, c) c) := by
  obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan he
  have hinj := (g.vertexMap (t, c)).injective
  rw [h.spanRegion_eq he hca hcb hp,
    h.spanRegion_eq ((g.endPair_map hca hcb).trans he) (hinj.ne hca) (hinj.ne hcb)
      (Point.map_mem_edgeSpan.2 hp),
    Q.dual.image_permPoint_faceRegion, g.vertexMap_self (t, c)]

/-- What has the image of a place of a segment is a place of a segment of the class. -/
theorem exists_spanArc_of_mk_eq (he : g.endPair (t, a, b) = e) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ spanArc N a b i j) {u : τ} {y : (stdSimplex ℝ (Fin 4))}
    (hxy : (Quot.mk g.Glued ⟨t, x⟩ : g.space) = Quot.mk _ ⟨u, y⟩) :
    ∃ a' b', g.endPair (u, a', b') = e ∧ y ∈ spanArc N a' b' i j := by
  let S : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) := {q | ∃ a' b', g.endPair (q.1, a', b') = e ∧
    q.2 ∈ spanArc N a' b' i j}
  refine mem_of_mk_eq (S := S) (fun p hp q hq => ?_) ⟨a, b, he, hx⟩ hxy
  obtain ⟨a', b', he', hp⟩ := hp
  obtain ⟨f, hf, hq1, hq2⟩ := (g.glued_iff _ _).1 hq
  obtain ⟨hpa, hpb⟩ := pos_of_mem_spanArc (h.ne _ a' b' he') h.one_le h.le_order hp
  have hfa : f ≠ a' := fun e' => hpa.ne' (e' ▸ hf)
  have hfb : f ≠ b' := fun e' => hpb.ne' (e' ▸ hf)
  refine ⟨g.vertexMap (p.1, f) a', g.vertexMap (p.1, f) b', ?_, ?_⟩
  · rw [← hq1]
    exact (g.endPair_map hfa hfb).trans he'
  · rw [hq2, ← image_permPoint_spanArc]
    exact mem_image_of_mem _ hp

variable {F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)}

/-- A ball over an interval meets the boundary in its two regions. -/
theorem mem_spanRegion_of_mem_block (he : g.endPair (t, a, b) = e) {k : (F t).index} {p : Point N}
    (hp : p ∈ Point.edgeSpan N a b i j) (hk : (F t).part k = Q.dual.boundaryPart t p)
    {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ (F t).block k) (hbd : x ∈ simplexBoundary) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ x ∈ Q.spanRegion t a b i j c := by
  obtain ⟨c, d, hca, hcb, hda, hdb, hdc⟩ :=
    (by decide : ∀ a b : Fin 4, ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c) a b
  have := hk ▸ ((F t).block_inter k).subset ⟨hx, hbd⟩
  rcases (h.boundaryPart_eq he hca hcb hda hdb hdc hp).subset this with h' | h'
  exacts [⟨c, hca, hcb, h'⟩, ⟨d, hda, hdb, h'⟩]

/-- A region of an interval lies in the part of the interval. -/
theorem spanRegion_subset_part (he : g.endPair (t, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b)
    {k : (F t).index} {p : Point N} (hp : p ∈ Point.edgeSpan N a b i j)
    (hk : (F t).part k = Q.dual.boundaryPart t p) :
    Q.spanRegion t a b i j c ⊆ (F t).part k := by
  obtain ⟨d, hda, hdb, hdc⟩ :=
    (by decide : ∀ a b c : Fin 4, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c) a b c
  rw [hk, h.boundaryPart_eq he hca hcb hda hdb hdc hp]
  exact subset_union_left

/-- **Where the images of two balls over intervals meet**: the places are equal, or both lie on
the segments, or they are glued across a face at the edge. -/
theorem eq_or_of_block (hrev : g.HasNoReversedEdge) (he : g.endPair (t, a, b) = e) {t' : τ}
    {a' b' : Fin 4} (he' : g.endPair (t', a', b') = e) {k : (F t).index} {k' : (F t').index}
    {p p' : Point N} (hp : p ∈ Point.edgeSpan N a b i j) (hp' : p' ∈ Point.edgeSpan N a' b' i j)
    (hkc : (F t).colour k = false) (hkc' : (F t').colour k' = false)
    (hk : (F t).part k = Q.dual.boundaryPart t p) (hk' : (F t').part k' = Q.dual.boundaryPart t' p')
    {x y : stdSimplex ℝ (Fin 4)} (hx : x ∈ (F t).block k) (hy : y ∈ (F t').block k')
    (hxy : (Quot.mk g.Glued ⟨t, x⟩ : g.space) = Quot.mk _ ⟨t', y⟩) :
    (t' = t ∧ a' = a ∧ b' = b ∧ y = x) ∨ (x ∈ spanArc N a b i j ∧ y ∈ spanArc N a' b' i j) ∨
      ∃ c, c ≠ a ∧ c ≠ b ∧ x ∈ Q.spanRegion t a b i j c ∧ x ∉ spanArc N a b i j ∧
        t' = (g.partner (t, c)).1 ∧ a' = g.vertexMap (t, c) a ∧ b' = g.vertexMap (t, c) b ∧
        y = permPoint (g.vertexMap (t, c)) x := by
  have hsame : ∀ {k'' : (F t).index} {q : Point N}, q ∈ Point.edgeSpan N a' b' i j →
      g.endPair (t, a', b') = e → (F t).colour k'' = false →
      (F t).part k'' = Q.dual.boundaryPart t q → x ∈ (F t).block k'' → a' = a ∧ b' = b := by
    intro k'' q hq heq hc'' hpart hx''
    obtain rfl : k'' = k := by
      by_contra hne
      exact disjoint_left.1 ((F t).disjoint_block_of_colour hne (hc''.trans hkc.symm)) hx'' hx
    obtain ⟨z, hz⟩ := ((F t).isConnected_part k'').nonempty
    exact h.eq_of_mem_boundaryPart hrev he heq hp hq (hk ▸ hz) (hpart ▸ hz)
  by_cases hbd : x ∈ simplexBoundary
  swap
  · obtain ⟨rfl, hyx⟩ := Sigma.mk.inj_iff.1
      (eq_of_mk_eq_of_interior (fun c hc => hbd ⟨c, hc⟩) hxy)
    obtain rfl := eq_of_heq hyx
    exact .inl ⟨rfl, (hsame hp' he' hkc' hk' hy).1, (hsame hp' he' hkc' hk' hy).2, rfl⟩
  obtain ⟨c, hca, hcb, hxc⟩ := h.mem_spanRegion_of_mem_block he hp hk hx hbd
  by_cases hA : x ∈ spanArc N a b i j
  · obtain ⟨a'', b'', he'', hyA⟩ := h.exists_spanArc_of_mk_eq he hA hxy
    obtain ⟨c', hca', hcb'⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a'' b''
    obtain ⟨q, hq, -⟩ := h.exists_mem_edgeSpan he''
    have hyR := h.spanArc_subset he'' hca' hcb' hyA
    have hyk := ((F t').block_inter k').subset
      ⟨hy, ⟨c', h.spanRegion_subset he'' hca' hcb' hyR⟩⟩
    rw [hk'] at hyk
    rw [h.spanRegion_eq he'' hca' hcb' hq] at hyR
    obtain ⟨rfl, rfl⟩ := h.eq_of_mem_boundaryPart hrev he' he'' hp' hq hyk
      (mem_biUnion (show q ∈ {r | Q.dual.Conn t' q r} from Q.dual.conn_refl
        (Q.dual.rel_mem' (rel_self_of_mem_faceRegion hyR)).2.2.1) (mem_iUnion.2 ⟨c', hyR⟩))
    exact .inr (.inl ⟨hA, hyA⟩)
  have hopen : ∀ f, f ≠ c → (x : Fin 4 → ℝ) f ≠ 0 := fun f hf hf0 =>
    hA ((h.spanRegion_inter_faceBoundary he hca hcb).subset
      ⟨hxc, mem_faceBoundary_of_mem hf (h.spanRegion_subset he hca hcb hxc) hf0⟩)
  rcases eq_or_of_mk_eq hopen hxy with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact .inl ⟨rfl, (hsame hp' he' hkc' hk' hy).1, (hsame hp' he' hkc' hk' hy).2, rfl⟩
  refine .inr (.inr ⟨c, hca, hcb, hxc, hA, rfl, ?_⟩)
  set σ := g.vertexMap (t, c)
  have hy' : permPoint σ x ∈ Q.spanRegion (g.partner (t, c)).1 (σ a) (σ b) i j (σ c) :=
    h.image_spanRegion he hca hcb ▸ mem_image_of_mem _ hxc
  have heσ := (g.endPair_map hca hcb).trans he
  have hpσ : p.map σ ∈ Point.edgeSpan N (σ a) (σ b) i j := Point.map_mem_edgeSpan.2 hp
  rw [h.spanRegion_eq heσ (σ.injective.ne hca) (σ.injective.ne hcb) hpσ] at hy'
  have hyk := ((F _).block_inter k').subset ⟨hy, ⟨σ c, faceRegion_subset _ _ _ hy'⟩⟩
  rw [hk'] at hyk
  obtain ⟨h1, h2⟩ := h.eq_of_mem_boundaryPart hrev heσ he' hpσ hp'
    (mem_biUnion (show p.map σ ∈ {r | Q.dual.Conn _ (p.map σ) r} from Q.dual.conn_refl
      (Q.dual.rel_mem' (rel_self_of_mem_faceRegion hy')).2.2.1) (mem_iUnion.2 ⟨σ c, hy'⟩)) hyk
  exact ⟨h1, h2, rfl⟩

/-- Two places of the segment of one interval with one image are equal. -/
theorem eq_of_mem_spanArc (hrev : g.HasNoReversedEdge) (he : g.endPair (t, a, b) = e)
    {x y : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ spanArc N a b i j) (hy : y ∈ spanArc N a b i j)
    (hxy : (Quot.mk g.Glued ⟨t, x⟩ : g.space) = Quot.mk _ ⟨t, y⟩) : x = y := by
  have hab := h.ne t a b he
  obtain ⟨hxa, hxb⟩ := pos_of_mem_spanArc hab h.one_le h.le_order hx
  obtain ⟨hya, hyb⟩ := pos_of_mem_spanArc hab h.one_le h.le_order hy
  refine injectiveOnInteriors_of_hasNoReversedEdge hrev t x y (fun f => ?_) hxy
  rcases eq_or_ne f a with rfl | hfa
  · exact iff_of_false hxa.ne' hya.ne'
  rcases eq_or_ne f b with rfl | hfb
  · exact iff_of_false hxb.ne' hyb.ne'
  exact iff_of_true (hx.1 f hfa hfb) (hy.1 f hfa hfb)

/-- **A ball over an interval has one neighbour**, over a part of the coloured side. -/
theorem exists_only_neighbour (he : g.endPair (t, a, b) = e) {k : (F t).index} {p : Point N}
    (hp : p ∈ Point.edgeSpan N a b i j) (hkc : (F t).colour k = false)
    (hk : (F t).part k = Q.dual.boundaryPart t p) :
    ∃ l, (F t).colour l = true ∧ l ≠ k ∧ ((F t).part k ∩ (F t).part l).Nonempty ∧
      ∀ m, m ≠ k → ((F t).part k ∩ (F t).part m).Nonempty → m = l := by
  obtain ⟨u, hu, htouch, honly⟩ := h.exists_neighbour he
  obtain ⟨l, hlc, hl⟩ := exists_index_boundaryPart (F t) (b := true) hu
  refine ⟨l, hlc, fun e' => by simp [e', hkc] at hlc, ?_, fun m hmk hne => ?_⟩
  · rw [hk, hl]
    exact htouch p hp
  obtain ⟨z, hzk, hzm⟩ := hne
  have hmc : (F t).colour m = true := by
    by_contra e'
    exact disjoint_left.1 ((F t).disjoint_part m k hmk (by simp [hkc] at e' ⊢; exact e')) hzm hzk
  obtain ⟨q, -, hq⟩ := exists_part_eq_boundaryPart (F t) m
  rw [hmc] at hq
  by_contra hml
  refine disjoint_left.1 ((F t).disjoint_part m l hml (hmc.trans hlc.symm)) hzm ?_
  rw [hl]
  have := honly p hp q ⟨z, hk ▸ hzk, hq ▸ hzm⟩
  exact (boundaryPart_congr this).superset (hq ▸ hzm)

/-- The regions of an interval lie in the parts of a choice of balls over the intervals. -/
theorem spanRegion_subset_part_choice
    {k : ∀ x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}, (F x.1.1).index}
    (hk : ∀ x, ∀ p ∈ Point.edgeSpan N x.1.2.1 x.1.2.2 i j,
      (F x.1.1).part (k x) = Q.dual.boundaryPart x.1.1 p)
    (x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}) (f : Fin 4) (hfa : f ≠ x.1.2.1)
    (hfb : f ≠ x.1.2.2) :
    Q.spanRegion x.1.1 x.1.2.1 x.1.2.2 i j f ⊆ (F x.1.1).part (k x) := by
  obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan x.2
  exact h.spanRegion_subset_part x.2 hfa hfb hp (hk x p hp)

/-- Where the images of two chosen balls over intervals meet. -/
theorem eq_or_of_choice (hrev : g.HasNoReversedEdge)
    {k : ∀ x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}, (F x.1.1).index}
    (hkc : ∀ x, (F x.1.1).colour (k x) = false)
    (hk : ∀ x, ∀ p ∈ Point.edgeSpan N x.1.2.1 x.1.2.2 i j,
      (F x.1.1).part (k x) = Q.dual.boundaryPart x.1.1 p)
    (x x' : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}) (y : stdSimplex ℝ (Fin 4))
    (hy : y ∈ (F x.1.1).block (k x)) (y' : stdSimplex ℝ (Fin 4))
    (hy' : y' ∈ (F x'.1.1).block (k x'))
    (hyy' : (Quot.mk g.Glued ⟨x.1.1, y⟩ : g.space) = Quot.mk g.Glued ⟨x'.1.1, y'⟩) :
    (x'.1 = x.1 ∧ y' = y) ∨
      (y ∈ spanArc N x.1.2.1 x.1.2.2 i j ∧ y' ∈ spanArc N x'.1.2.1 x'.1.2.2 i j) ∨
      ∃ f, f ≠ x.1.2.1 ∧ f ≠ x.1.2.2 ∧ y ∈ Q.spanRegion x.1.1 x.1.2.1 x.1.2.2 i j f ∧
        y ∉ spanArc N x.1.2.1 x.1.2.2 i j ∧
        x'.1 = ((g.partner (x.1.1, f)).1, g.vertexMap (x.1.1, f) x.1.2.1,
          g.vertexMap (x.1.1, f) x.1.2.2) ∧
        y' = permPoint (g.vertexMap (x.1.1, f)) y := by
  obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan x.2
  obtain ⟨p', hp', -⟩ := h.exists_mem_edgeSpan x'.2
  rcases h.eq_or_of_block hrev x.2 x'.2 hp hp' (hkc x) (hkc x') (hk x p hp) (hk x' p' hp') hy hy'
    hyy' with ⟨h1, h2, h3, h4⟩ | h' | ⟨f, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact .inl ⟨Prod.ext h1 (Prod.ext h2 h3), h4⟩
  · exact .inr (.inl h')
  · exact .inr (.inr ⟨f, h1, h2, h3, h4, Prod.ext h5 (Prod.ext h6 h7), h8⟩)

/-- A region of an interval meets the cap of its ball in its places on the coloured side, written
as the folding asks. -/
theorem spanRegion_inter_cap {f : Fin 4} (he : g.endPair (t, a, b) = e) {k l : (F t).index}
    (hsub : Q.spanRegion t a b i j f ⊆ (F t).part k) (hkc : (F t).colour k = false) (hlk : l ≠ k)
    (honly : ∀ m, m ≠ k → ((F t).part k ∩ (F t).part m).Nonempty → m = l) :
    Q.spanRegion t a b i j f ∩ ((F t).block k ∩ (F t).block l) =
      (Q.spanRegion t a b i j f ∩ (spanArc N a b i j ∪
        Q.spanRegion t a b i j f ∩ Q.faceSides t true)) \
          (spanArc N a b i j \ (spanArc N a b i j ∩ spanEnds N b i j)) := by
  ext z
  constructor
  · rintro ⟨hz, -, hzl⟩
    have hzY : z ∈ Q.faceSides t true := by
      refine ((F t).iUnion_part true).subset (mem_iUnion.2 ⟨⟨l, ?_⟩,
        ((F t).block_inter l).subset ⟨hzl, (F t).part_subset _ (hsub hz)⟩⟩)
      have := (F t).colour_ne hlk.symm ⟨z, (F t).part_subset_block _ (hsub hz), hzl⟩
      rw [hkc] at this
      simpa using this
    exact ⟨⟨hz, .inr ⟨hz, hzY⟩⟩, fun hz' => hz'.2
      ⟨hz'.1, h.spanArc_inter_faceSides_subset he ⟨hz'.1, hzY⟩⟩⟩
  · rintro ⟨⟨hz, hz'⟩, hn⟩
    have hzY : z ∈ Q.faceSides t true := by
      rcases hz' with hzA | hz'
      · refine h.mem_faceSides_of_mem_spanEnds he hzA ?_
        by_contra hE
        exact hn ⟨hzA, fun h' => hE h'.2⟩
      · exact hz'.2
    obtain ⟨⟨m, hm⟩, hzm⟩ := mem_iUnion.1 (((F t).iUnion_part true).superset hzY)
    obtain rfl := honly m
      (fun e' => Bool.false_ne_true (hkc.symm.trans (e' ▸ hm))) ⟨z, hsub hz, hzm⟩
    exact ⟨hz, (F t).part_subset_block _ (hsub hz), (F t).part_subset_block _ hzm⟩

/-- Unless a face at the edge is glued to the other one with the same ends, the quotient map is
one-to-one on each chosen ball. -/
theorem injOn_block_choice (hrev : g.HasNoReversedEdge)
    {k : ∀ x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}, (F x.1.1).index}
    (hkc : ∀ x, (F x.1.1).colour (k x) = false)
    (hk : ∀ x, ∀ p ∈ Point.edgeSpan N x.1.2.1 x.1.2.2 i j,
      (F x.1.1).part (k x) = Q.dual.boundaryPart x.1.1 p)
    (hne : ∀ s a b f, g.endPair (s, a, b) = e → f ≠ a → f ≠ b → (g.partner (s, f)).1 = s →
      g.vertexMap (s, f) a = a → g.vertexMap (s, f) b = b → False)
    (x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}) :
    InjOn (fun y => (Quot.mk g.Glued ⟨x.1.1, y⟩ : g.space)) ((F x.1.1).block (k x)) := by
  intro y hy y' hy' e'
  rcases h.eq_or_of_choice hrev hkc hk x x y hy y' hy' e' with
    ⟨-, rfl⟩ | ⟨h1, h2⟩ | ⟨f, hfa, hfb, -, -, hx', rfl⟩
  · rfl
  · exact h.eq_of_mem_spanArc hrev x.2 h1 h2 e'
  · simp only [Prod.ext_iff] at hx'
    exact (hne _ _ _ f x.2 hfa hfb hx'.1.symm hx'.2.1.symm hx'.2.2.symm).elim

end State.IsSpan

end NormalSurfaces
