/-
Lifting flows on disc patterns without exactness of the complex.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.GroupPotential
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift

/-!
# Lifts of flows over a labelling with even involutions

A flow of least support on an acyclic pattern has a lift when the closed mod two functions of the
edges all come from labels of the edges in a group whose involutions every homomorphism to the
integers mod two kills, as from the fundamental group of an aspherical manifold.  The difference
of the potential at the two sides of a gap is inverted exactly where a strip exchanges them, so it
chooses sides unless its square is trivial; then it is even, and the region between the sides
chooses them as over an exact complex.

## Main definitions and results

* `NormalSurfaces.Haken.IsDiscLabelling`, `NormalSurfaces.Haken.IsGapPotential`.
* `NormalSurfaces.Haken.exists_flowLift`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace NormalSurfaces.Haken

variable {V G : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} [Group G]
  {a : V → V → G} {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
  {t : Finset V × ℤ → ZMod 2}

/-- Labels of the edges in a group with even involutions from which every closed function of the
edges mod two comes, up to a coboundary. -/
structure IsDiscLabelling (K : TetraComplex V) (a : V → V → G) : Prop where
  /-- The labels multiply inside each tetrahedron. -/
  labelling : IsLabelling K a
  /-- Every homomorphism to the integers mod two kills the elements of order two. -/
  even_involution : ∀ g : G, g * g = 1 → ∀ χ : G →* Multiplicative (ZMod 2), χ g = 1
  /-- A function that is even on every rim comes from the labels. -/
  closed_eq : ∀ n : Finset V → ZMod 2, (∀ F ∈ K.triangles, ∑ e ∈ F.powersetCard 2, n e = 0) →
    ∃ (χ : G →* Multiplicative (ZMod 2)) (f : V → ZMod 2), ∀ s ∈ K.tets, ∀ u ∈ s, ∀ v ∈ s,
      u ≠ v → n {u, v} = Multiplicative.toAdd (χ (a u v)) + f u + f v

/-- A potential of the labels read at the lower ends of the edges of the points. -/
def IsGapPotential (P : K.Pattern) (a : V → V → G) (p : Finset V × ℤ → G) : Prop :=
  ∀ F x, P.IsIncidence F x → ∀ (h : x.1.Nonempty) (h' : (P.partner F x).1.Nonempty),
    p (P.partner F x) = p x * a (x.1.min' h) ((P.partner F x).1.min' h')

/-- An acyclic connected pattern with boundary has a gap potential. -/
theorem exists_isGapPotential (hK : K.IsPseudoManifold) (hP : P.IsAcyclic) (hc : P.IsConnected)
    (hbd : ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F) (ha : IsLabelling K a) :
    ∃ p, IsGapPotential P a p := by
  classical
  obtain ⟨F₀, x₀, hi₀, hb₀⟩ := hbd
  obtain ⟨v₀, hv₀⟩ : x₀.1.Nonempty :=
    Finset.card_pos.1 (by rw [P.card_fst hi₀.2.1]; norm_num)
  let ℓ : Finset V × ℤ → V := fun x => if h : x.1.Nonempty then x.1.min' h else v₀
  have hℓ : ∀ x ∈ P.pts, ℓ x ∈ x.1 := fun x hx => by
    have h : x.1.Nonempty := Finset.card_pos.1 (by rw [P.card_fst hx]; norm_num)
    simp only [ℓ, dif_pos h, Finset.min'_mem]
  obtain ⟨p, hp⟩ := exists_groupPotential hK hP hc ⟨F₀, x₀, hi₀, hb₀⟩ ha hℓ
  exact ⟨p, fun F x hi h h' => by simpa only [ℓ, dif_pos h, dif_pos h'] using hp F x hi⟩

open Classical in
/-- The marked points of one edge in a tetrahedron, counted mod two. -/
theorem cast_card_marked_eq_sum {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions)
    (s e : Finset V) (Q : Finset V × ℤ → Prop) [DecidablePred Q] :
    (({c ∈ ({w ∈ P.ptsIn s | X s w = 1} : Finset _) | c.1 = e ∧ Q c}.card : ℕ) : ZMod 2) =
      ∑ w ∈ P.pts with w.1 = e ∧ Q w, X s w := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Eq.trans (Finset.sum_congr rfl fun w hw => ?_)
    (Finset.sum_subset (f := fun w => X s w) (fun w hw => ?_) fun w hw hn => ?_)
  · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2.symm
  · simp only [ptsIn, Finset.mem_filter] at hw ⊢
    exact ⟨hw.1.1.1, hw.2⟩
  · by_contra hne
    simp only [Finset.mem_filter] at hw
    have hw' : w ∈ P.ptsIn s := by_contra fun h => hne (hX.1 s w (Or.inr h))
    exact hn (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hw', eq_one_of_ne_zero hne⟩, hw.2⟩)

open Classical in
/-- Carried to one corner of a tetrahedron, the colours of its marked points are those of the
functions that give the labels. -/
theorem pointColour_marked_eq (ha : IsLabelling K a) {X : Finset V → Finset V × ℤ → ZMod 2}
    (hX : X ∈ P.regions) {χ : G →* Multiplicative (ZMod 2)} {f : V → ZMod 2}
    (htot : ∀ s ∈ K.tets, ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      P.edgeTotal X s {u, v} = Multiplicative.toAdd (χ (a u v)) + f u + f v)
    {s : Finset V} (hs : s ∈ K.tets) {m : V} (hm₀ : m ∈ s) (hmin : ∀ v ∈ s, m ≤ v)
    (hC : P.IsClosedIn s {w ∈ P.ptsIn s | X s w = 1}) {y : Finset V × ℤ} (hy : y ∈ P.ptsIn s)
    (h : y.1.Nonempty) :
    pointColour s {w ∈ P.ptsIn s | X s w = 1} y =
      f (y.1.min' h) + Multiplicative.toAdd (χ (a (y.1.min' h) m)) +
        (vertexColour s {w ∈ P.ptsIn s | X s w = 1} m + (f m + Multiplicative.toAdd (χ (a m m)))) +
          ∑ w ∈ P.pts with w.1 = y.1 ∧ w.2 < y.2, X s w := by
  let g₀ : V → ZMod 2 := fun v => f v + Multiplicative.toAdd (χ (a v m))
  have hcol : ∀ u v : V, u ∈ s → v ∈ s → u < v →
      vertexColour s {w ∈ P.ptsIn s | X s w = 1} u + g₀ u =
        vertexColour s {w ∈ P.ptsIn s | X s w = 1} v + g₀ v := by
    intro u v hu hv huv
    have hsum := htot s hs u hu v hv huv.ne
    have hcard : (({c ∈ ({w ∈ P.ptsIn s | X s w = 1} : Finset _) | c.1 = ({u, v} : Finset V)}.card :
        ℕ) : ZMod 2) = P.edgeTotal X s {u, v} := by
      have := cast_card_marked_eq_sum hX s {u, v} fun _ => True
      simpa [edgeTotal] using this
    have := hC.vertexColour_add hs hu hv huv
    rw [hcard, hsum] at this
    have hmul : Multiplicative.toAdd (χ (a u v)) + Multiplicative.toAdd (χ (a v m)) =
        Multiplicative.toAdd (χ (a u m)) := by
      rw [← toAdd_mul, ← map_mul, ha s hs u hu v hv m hm₀]
    simp only [g₀, ← hmul, ← this]
    generalize vertexColour s {w ∈ P.ptsIn s | X s w = 1} u = i₁, f u = i₂, f v = i₃,
      Multiplicative.toAdd (χ (a u v)) = i₄, Multiplicative.toAdd (χ (a v m)) = i₅
    revert i₁ i₂ i₃ i₄ i₅
    decide
  obtain ⟨hyp, hys⟩ := Finset.mem_filter.1 hy
  simp only [pointColour, dif_pos h, cast_card_marked_eq_sum hX s y.1 (fun c => c.2 < y.2)]
  congr 1
  rcases (hmin _ (hys (y.1.min'_mem h))).eq_or_lt with e | e
  · rw [← e]; exact (by decide : ∀ a b : ZMod 2, a = b + (a + b)) _ _
  · rw [hcol m _ hm₀ (hys (y.1.min'_mem h)) e]
    exact (by decide : ∀ a b : ZMod 2, a = b + (a + b)) _ _

/-- The colour of a point from a homomorphism and a function of the vertices. -/
def lowColour (χ : G →* Multiplicative (ZMod 2)) (f : V → ZMod 2) (p : Finset V × ℤ → G)
    (x : Finset V × ℤ) : ZMod 2 :=
  if h : x.1.Nonempty then f (x.1.min' h) + Multiplicative.toAdd (χ (p x)) else 0

/-- A region cut down by a colour of its points and a coorientation. -/
def cutRegion (P : K.Pattern) (X : Finset V → Finset V × ℤ → ZMod 2)
    (low t : Finset V × ℤ → ZMod 2) (s : Finset V) (x : Finset V × ℤ) : ZMod 2 :=
  X s x * (low x + ∑ w ∈ P.pts with w.1 = x.1 ∧ w.2 < x.2, X s w + t x)

open Classical in
/-- The cut region is a region. -/
theorem cutRegion_mem_regions (ha : IsLabelling K a) (ht : P.IsCoorientation t)
    {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions) {p : Finset V × ℤ → G}
    (hp : IsGapPotential P a p) {χ : G →* Multiplicative (ZMod 2)} {f : V → ZMod 2}
    (htot : ∀ s ∈ K.tets, ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      P.edgeTotal X s {u, v} = Multiplicative.toAdd (χ (a u v)) + f u + f v) :
    cutRegion P X (lowColour χ f p) t ∈ P.regions := by
  refine ⟨fun s x h => by simp [cutRegion, hX.1 s x h], fun s F x hs hi hFs => ?_⟩
  simp only [cutRegion, hX.2 s F x hs hi hFs]
  by_cases h0 : X s x = 0
  · simp [h0]
  rw [eq_one_of_ne_zero h0, one_mul, one_mul]
  let C := {w ∈ P.ptsIn s | X s w = 1}
  have hC : P.IsClosedIn s C := by
    refine ⟨fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1,
      fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2, fun w hw G hG hGs => ?_⟩
    obtain ⟨hw, hXw⟩ := Finset.mem_filter.1 hw
    have hiw := isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hw).1 hG
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hiw.partner.2.1, hiw.partner.2.2.trans hGs⟩,
      (hX.2 s G w hs hiw hGs).trans hXw⟩
  have hsne : s.Nonempty := Finset.card_pos.1 (by rw [K.card_of_mem s hs]; norm_num)
  have hm₀ : s.min' hsne ∈ s := s.min'_mem hsne
  set m := s.min' hsne
  let g₀ : V → ZMod 2 := fun v => f v + Multiplicative.toAdd (χ (a v m))
  let low₀ : Finset V × ℤ → ZMod 2 := fun y =>
    if h : y.1.Nonempty then g₀ (y.1.min' h) else 0
  have hpc : ∀ y, y ∈ P.ptsIn s → pointColour s C y = low₀ y + (vertexColour s C m + g₀ m) +
      ∑ w ∈ P.pts with w.1 = y.1 ∧ w.2 < y.2, X s w := fun y hy => by
    have hne : y.1.Nonempty :=
      Finset.card_pos.1 (by rw [P.card_fst (Finset.mem_filter.1 hy).1]; norm_num)
    simp only [low₀, dif_pos hne, g₀]
    exact pointColour_marked_eq ha hX htot hs hm₀ (fun v hv => s.min'_le v hv) hC hy hne
  have hxs : x ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩
  have hys : P.partner F x ∈ P.ptsIn s :=
    Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFs⟩
  have hside := hC.side_partner hs hi hFs (Finset.mem_filter.2 ⟨hxs, eq_one_of_ne_zero h0⟩)
  rw [hpc x hxs, hpc _ hys] at hside
  -- the potential carried to the corner is one label at both ends
  obtain ⟨hxm, hym⟩ : x.1 ⊆ s ∧ (P.partner F x).1 ⊆ s :=
    ⟨hi.2.2.trans hFs, hi.partner.2.2.trans hFs⟩
  have hnx : x.1.Nonempty := Finset.card_pos.1 (by rw [P.card_fst hi.2.1]; norm_num)
  have hny : (P.partner F x).1.Nonempty :=
    Finset.card_pos.1 (by rw [P.card_fst hi.partner.2.1]; norm_num)
  have hlow : lowColour χ f p (P.partner F x) + low₀ (P.partner F x) =
      lowColour χ f p x + low₀ x := by
    simp only [lowColour, low₀, dif_pos hnx, dif_pos hny, g₀, hp F x hi hnx hny, map_mul,
      toAdd_mul, ← ha s hs _ (hxm (x.1.min'_mem hnx)) _
        (hym ((P.partner F x).1.min'_mem hny)) m hm₀]
    generalize f ((P.partner F x).1.min' hny) = i₁, f (x.1.min' hnx) = i₂,
      Multiplicative.toAdd (χ (p x)) = i₃,
      Multiplicative.toAdd (χ (a (x.1.min' hnx) ((P.partner F x).1.min' hny))) = i₄,
      Multiplicative.toAdd (χ (a ((P.partner F x).1.min' hny) m)) = i₅
    revert i₁ i₂ i₃ i₄ i₅
    decide
  have htx := ht F x hi
  have solve : ∀ l' k' l k c a a' d d' L L' : ZMod 2, L' + l' = L + l →
      l' + c + k' + d' = l + c + k + d + 1 →
      a + d + (a' + d') = 1 → L' + k' + a' = L + k + a := by decide
  exact solve _ _ _ _ _ _ _ _ _ _ _ hlow hside htx

open Classical in
/-- On every strip the frontier of the cut region takes one side. -/
theorem frontier_cutRegion_strip (hK : K.IsPseudoManifold) (ht : P.IsCoorientation t)
    (hR : P.IsReduced) (hz : P.IsMinimalFlow z) (hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1)
    {X : Finset V → Finset V × ℤ → ZMod 2}
    (hfr : ∀ F x, P.IsIncidence F x → P.frontier X F x = P.sides z F x)
    (hc : ∀ F g, z F g ≠ 0 → ∀ s ∈ K.tetsAt F, X s g.1 + X s g.2 = 1)
    {low : Finset V × ℤ → ZMod 2} (hlow : ∀ F g, z F g ≠ 0 → low g.2 = low g.1)
    {F : Finset V} {g : (Finset V × ℤ) × (Finset V × ℤ)} (hne : z F g ≠ 0) :
    P.frontier (cutRegion P X low t) F g.1 + P.frontier (cutRegion P X low t) F g.2 = 1 := by
  have hzf := hz.1
  obtain ⟨hs, hnb⟩ := isStrip_of_ne_zero hzf hne
  have hi₁ := hs.2.1
  have hi₂ := hs.incidence_snd
  obtain ⟨-, -, he, hlt, hout⟩ := gap_spec hs.1
  obtain ⟨s, u, hsu, hpair⟩ := Finset.card_eq_two.1 (hK.card_tetsAt_eq hi₁.1 hnb)
  have hsF : s ∈ K.tetsAt F := by simp [hpair]
  have huF : u ∈ K.tetsAt F := by simp [hpair]
  have h₁ := hfr F g.1 hi₁
  have h₂ := hfr F g.2 hi₂
  rw [frontier_apply hi₁, hpair, Finset.sum_pair hsu,
    sides_eq_of_side ht hR hz hτ hs.1 hne (Or.inl rfl) F, eq_one_of_ne_zero hne] at h₁
  rw [frontier_apply hi₂, hpair, Finset.sum_pair hsu,
    sides_eq_of_side ht hR hz hτ hs.1 hne (Or.inr rfl) F, eq_one_of_ne_zero hne] at h₂
  rw [frontier_apply hi₁, frontier_apply hi₂, hpair, Finset.sum_pair hsu, Finset.sum_pair hsu]
  simp only [cutRegion]
  have hbelow : ∀ v, ∑ w ∈ P.pts with w.1 = g.2.1 ∧ w.2 < g.2.2, X v w =
      ∑ w ∈ P.pts with w.1 = g.1.1 ∧ w.2 < g.1.2, X v w + X v g.1 := by
    intro v
    have hset : {w ∈ P.pts | w.1 = g.2.1 ∧ w.2 < g.2.2} =
        insert g.1 {w ∈ P.pts | w.1 = g.1.1 ∧ w.2 < g.1.2} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hwe, hl⟩
        rcases eq_or_ne w g.1 with e | e
        · exact Or.inl e
        · refine Or.inr ⟨hw, hwe.trans he.symm, ?_⟩
          rcases hout w hw (hwe.trans he.symm) with h | h
          · exact lt_of_le_of_ne h fun h' => e (Prod.ext (hwe.trans he.symm) h')
          · omega
      · rintro (rfl | ⟨hw, hwe, hl⟩)
        · exact ⟨(gap_spec hs.1).1, he, hlt⟩
        · exact ⟨hw, hwe.trans he, hl.trans hlt⟩
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hkappa : ∑ w ∈ P.pts with w.1 = g.1.1 ∧ w.2 < g.1.2, X s w +
      ∑ w ∈ P.pts with w.1 = g.1.1 ∧ w.2 < g.1.2, X u w = 0 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun w hw => ?_).trans
      (sum_sides_lower (z := z) (F := F) (gap_spec hs.1).1 fun h h0 e => ?_)
    · obtain ⟨hw, hwe, -⟩ := Finset.mem_filter.1 hw
      have hi : P.IsIncidence F w := ⟨hi₁.1, hw, hwe ▸ hi₁.2.2⟩
      rw [← hfr F w hi, frontier_apply hi, hpair, Finset.sum_pair hsu]
    · obtain rfl := eq_of_side ht hR hz hτ h0 hne (Or.inr e) (Or.inl rfl)
      exact (isAdjacent_gap hs.1).ne e.symm
  rw [hlow F g hne, hbelow s, hbelow u]
  exact add_crossed _ _ _ _ _ _ _ _ _ h₁ h₂ (hc F g hne s hsF) hkappa (hτ F g hne)

open Classical in
/-- The cut region has no frontier where a gap with a flow has none. -/
theorem frontier_cutRegion_eq_zero (hK : K.IsPseudoManifold) (ht : P.IsCoorientation t)
    (hR : P.IsReduced) (hz : P.IsMinimalFlow z) (hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1)
    {X : Finset V → Finset V × ℤ → ZMod 2}
    (hfr : ∀ F x, P.IsIncidence F x → P.frontier X F x = P.sides z F x)
    (low : Finset V × ℤ → ZMod 2) {F : Finset V} {g : (Finset V × ℤ) × (Finset V × ℤ)}
    (hg : g ∈ P.gaps) (hex : ∃ G, z G g ≠ 0) (hF : F ∈ K.trianglesAt g.1.1) (h0 : z F g = 0) :
    P.frontier (cutRegion P X low t) F g.2 = 0 := by
  obtain ⟨G, hG⟩ := hex
  obtain ⟨-, hp₂, he, -, -⟩ := gap_spec hg
  have hi : P.IsIncidence F g.2 := isIncidence_of_mem_trianglesAt hp₂ (he ▸ hF)
  have hX0 := hfr F g.2 hi
  rw [frontier_apply hi, sides_eq_of_side ht hR hz hτ hg hG (Or.inr rfl) F, h0] at hX0
  rw [frontier_apply hi]
  by_cases hb : K.IsBoundaryTriangle F
  · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hb.2
    rw [hs, Finset.sum_singleton] at hX0 ⊢
    simp [cutRegion, hX0]
  · obtain ⟨s, u, hsu, hpair⟩ := Finset.card_eq_two.1 (hK.card_tetsAt_eq hi.1 hb)
    rw [hpair, Finset.sum_pair hsu] at hX0 ⊢
    have hXeq : X s g.2 = X u g.2 := CharTwo.add_eq_zero.1 hX0
    simp only [cutRegion, hXeq]
    by_cases hXu : X u g.2 = 0
    · simp [hXu]
    rw [← mul_add]
    refine mul_eq_zero_of_right _ ?_
    have hk : ∑ w ∈ P.pts with w.1 = g.2.1 ∧ w.2 < g.2.2, X s w +
        ∑ w ∈ P.pts with w.1 = g.2.1 ∧ w.2 < g.2.2, X u w = 0 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun w hw => ?_).trans
        (sum_sides_lower (z := z) (F := F) hp₂ fun h hz0 e => ?_)
      · obtain ⟨hw, hwe, -⟩ := Finset.mem_filter.1 hw
        have hi' : P.IsIncidence F w := ⟨hi.1, hw, hwe ▸ hi.2.2⟩
        rw [← hfr F w hi', frontier_apply hi', hpair, Finset.sum_pair hsu]
      · obtain rfl := eq_of_side ht hR hz hτ hz0 hG (Or.inr e) (Or.inr rfl)
        exact hz0 h0
    have solve : ∀ l B B' p : ZMod 2, B + B' = 0 → l + B + p + (l + B' + p) = 0 := by decide
    exact solve _ _ _ _ hk

open Classical in
/-- When the gap values are trivial and the region between the sides takes them from different
tetrahedra, the labels pick one side at every gap. -/
theorem exists_lift_of_trivial_gaps (hK : K.IsPseudoManifold) (ha : IsDiscLabelling K a)
    (ht : P.IsCoorientation t) (hR : P.IsReduced) (hz : P.IsMinimalFlow z)
    (hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1)
    {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions)
    (hfr : ∀ F x, P.IsIncidence F x → P.frontier X F x = P.sides z F x)
    (hc : ∀ F g, z F g ≠ 0 → ∀ s ∈ K.tetsAt F, X s g.1 + X s g.2 = 1)
    {p : Finset V × ℤ → G} (hp : IsGapPotential P a p)
    (hone₂ : ∀ F g, z F g ≠ 0 → p g.2 * (p g.1)⁻¹ * (p g.2 * (p g.1)⁻¹) = 1)
    (hdeg : ∀ g ∈ P.gaps, flowDegree K z g = 0 ∨ flowDegree K z g = 2) :
    ∃ u, P.IsLift z u := by
  have hzf := hz.1
  have hfr' : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier X F x = P.sides z F x := fun F x hi _ => hfr F x hi
  let n : Finset V → ZMod 2 := fun e =>
    if h : (K.tetsAt e).Nonempty then P.edgeTotal X h.choose e else 0
  have hn : ∀ e ∈ K.edges, ∀ s ∈ K.tetsAt e, n e = P.edgeTotal X s e := by
    intro e he s hs
    have h : (K.tetsAt e).Nonempty := ⟨s, hs⟩
    simp only [n, dif_pos h]
    exact edgeTotal_eq hK hfr' he h.choose_spec hs
  obtain ⟨χ, f, hf⟩ := ha.closed_eq n fun F hF => by
    obtain ⟨s, hs⟩ := tetsAt_nonempty hF
    obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hs
    rw [Finset.sum_congr rfl fun e he => hn e (K.mem_edges.2 ⟨s, hst,
      (Finset.mem_powersetCard.1 he).1.trans hFs, (Finset.mem_powersetCard.1 he).2⟩) s
      (Finset.mem_filter.2 ⟨hst, (Finset.mem_powersetCard.1 he).1.trans hFs⟩)]
    exact sum_edgeTotal_rim hX hst hF hFs
  -- the colour of the region and the coorientation agree up to a region
  have hW : cutRegion P X (lowColour χ f p) t ∈ P.regions :=
    cutRegion_mem_regions ha.labelling ht hX hp fun s hs u hu v hv huv => by
      have hsub : ({u, v} : Finset V) ⊆ s := by simp [Finset.insert_subset_iff, hu, hv]
      rw [← hn _ (K.mem_edges.2 ⟨s, hs, hsub, Finset.card_pair huv⟩) s
        (Finset.mem_filter.2 ⟨hs, hsub⟩), hf s hs u hu v hv huv]
  have hlow : ∀ F g, z F g ≠ 0 → lowColour χ f p g.2 = lowColour χ f p g.1 := fun F g hne => by
    obtain ⟨-, -, he, -, -⟩ := gap_spec (isStrip_of_ne_zero hzf hne).1.1
    have hχ : χ (p g.2) = χ (p g.1) := mul_inv_eq_one.1 <| by
      rw [← map_inv, ← map_mul]
      exact ha.even_involution _ (hone₂ F g hne) χ
    simp only [lowColour, he, hχ]
  set W := cutRegion P X (lowColour χ f p) t
  have hcyc := frontier_mem_cycles hW
  -- the two strips at a gap agree, since the frontier is a cycle
  let u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun g =>
    if h : ∃ F, z F g ≠ 0 then P.frontier W h.choose g.2 else 0
  have hu : ∀ F g, z F g ≠ 0 → u g = P.frontier W F g.2 := by
    intro F g hne
    have hex' : ∃ F, z F g ≠ 0 := ⟨F, hne⟩
    simp only [u, dif_pos hex']
    set G := hex'.choose
    rcases eq_or_ne G F with e | hGF
    · rw [e]
    have hg := (isStrip_of_ne_zero hzf hne).1.1
    have mF := mem_trianglesAt_of_ne_zero hzf hne
    have mG := mem_trianglesAt_of_ne_zero hzf hex'.choose_spec
    have hd : flowDegree K z g = 2 := (hdeg g hg).resolve_left fun h0 =>
      Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0) mF hne
    have hset : ({G, F} : Finset (Finset V)) = {H ∈ K.trianglesAt g.1.1 | z H g ≠ 0} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · simp [Finset.insert_subset_iff, mF, mG, hne, hex'.choose_spec, G]
      · rw [Finset.card_pair hGF]
        exact hd.le
    have hb := congrFun (LinearMap.mem_ker.1 hcyc.2) g.2
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hb
    rw [← (gap_spec hg).2.2.1, ← Finset.sum_subset (s₁ := ({G, F} : Finset (Finset V)))
      (by simp [Finset.insert_subset_iff, mF, mG, G])
      (fun H hH hn => frontier_cutRegion_eq_zero hK ht hR hz hτ hfr _ hg ⟨F, hne⟩ hH
        (by_contra fun h0 => hn (hset ▸ Finset.mem_filter.2 ⟨hH, h0⟩))), Finset.sum_pair hGF] at hb
    exact CharTwo.add_eq_zero.1 hb
  refine ⟨u, fun F g hne => ?_⟩
  obtain ⟨hs, -⟩ := isStrip_of_ne_zero hzf hne
  have hne' : z F (P.mate F g) ≠ 0 := by rwa [hzf.2.1 F g hs]
  rw [hu F g hne, hu F _ hne']
  unfold mate twist
  split_ifs
  · rw [hcyc.1.2 F g.2 hs.incidence_snd, add_zero]
  · rw [hcyc.1.2 F g.1 hs.2.1]
    exact (by decide : ∀ a b : ZMod 2, a + b = 1 → a = b + 1) _ _
      (frontier_cutRegion_strip hK ht hR hz hτ hfr hc hlow hne)

/-- A gap value different from its inverse, inverted where a strip twists, chooses the sides. -/
theorem exists_lift_of_gapValue (hz : P.IsMinimalFlow z)
    {δ : (Finset V × ℤ) × (Finset V × ℤ) → G}
    (hδ : ∀ F g, z F g ≠ 0 → δ (P.mate F g) = if P.twist F g = 0 then δ g else (δ g)⁻¹)
    {F₀ : Finset V} {g₀ : (Finset V × ℤ) × (Finset V × ℤ)} (hne₀ : z F₀ g₀ ≠ 0)
    (hd₁ : δ g₀ ≠ (δ g₀)⁻¹) : ∃ u, P.IsLift z u := by
  classical
  refine ⟨fun g => if δ g = δ g₀ then 0 else 1, fun F g hne => ?_⟩
  have hmem : δ g = δ g₀ ∨ δ g = (δ g₀)⁻¹ := by
    have := hz.eq_of_constant
      (φ := fun _ g => if δ g = δ g₀ ∨ δ g = (δ g₀)⁻¹ then (1 : ZMod 2) else 0)
      (fun F g h => by
        simp only [hδ F g h]
        split_ifs <;> simp_all [inv_eq_iff_eq_inv]) (fun _ _ _ _ _ _ => rfl) hne hne₀
    simp only [true_or, if_true] at this
    by_contra hn
    rw [if_neg hn] at this
    exact zero_ne_one this
  simp only [hδ F g hne]
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (P.twist F g) with e | e
  · simp [e]
  · rcases hmem with h | h <;> simp [e, h, hd₁.symm, CharTwo.add_self_eq_zero]

/-- A coorientation with equal sides at one gap chooses the sides. -/
theorem exists_lift_of_coorientation (ht : P.IsCoorientation t) (hR : P.IsReduced)
    (hz : P.IsMinimalFlow z) {F₀ : Finset V} {g₀ : (Finset V × ℤ) × (Finset V × ℤ)}
    (hne₀ : z F₀ g₀ ≠ 0) (h₀ : ¬ t g₀.1 + t g₀.2 = 1) : ∃ u, P.IsLift z u := by
  have hzf := hz.1
  refine ⟨fun g => t g.1 + 1, fun F g hne => ?_⟩
  have hs := (isStrip_of_ne_zero hzf hne).1
  obtain ⟨h₁, h₂⟩ := ht.partner hR hs
  have hsame : t g.1 + t g.2 = 0 := by
    rw [hz.eq_of_constant (φ := fun _ g => t g.1 + t g.2)
      (fun F g h => ht.add_mate hR (isStrip_of_ne_zero hzf h).1)
        (fun _ _ _ _ _ _ => rfl) hne hne₀]
    exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ h₀
  show t (P.mate F g).1 + 1 = _
  unfold mate
  split_ifs with hl
  · rw [h₁]; exact (by decide : ∀ a r : ZMod 2, a + r + 1 = a + 1 + r) _ _
  · rw [h₂]; exact (by decide : ∀ a b r : ZMod 2, a + b = 0 → b + r + 1 = a + 1 + r) _ _ _ hsame

/-- The sides of a flow that is even at every gap form a cycle. -/
theorem sides_mem_cycles (hR : P.IsReduced) (hz : P.IsMinimalFlow z)
    (hcl : ∀ g ∈ P.gaps, ∑ F ∈ K.trianglesAt g.1.1, z F g = 0) : P.sides z ∈ P.cycles := by
  classical
  have hzf := hz.1
  refine ⟨⟨fun F x hn => ?_, fun F x hi => ?_⟩, LinearMap.mem_ker.2 (funext fun x => ?_)⟩
  · simp only [sides, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun g _ => ite_eq_right_iff.2 fun he => by_contra fun h0 => hn ?_
    have hs := (isStrip_of_ne_zero hzf h0).1
    rcases he with rfl | rfl
    exacts [hs.2.1, hs.incidence_snd]
  · simp only [sides, LinearMap.coe_mk, AddHom.coe_mk]
    have e : ∀ x, ∑ g ∈ P.gaps, (if g.1 = x ∨ g.2 = x then z F g else 0) =
        ∑ g ∈ {g ∈ P.gaps | z F g ≠ 0}, if g.1 = x ∨ g.2 = x then z F g else 0 := fun x => by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun g hg hn => ?_).symm
      simp only [Finset.mem_filter, hg, true_and, not_not] at hn
      simp [hn]
    rw [e, e]
    have hm : ∀ g ∈ {g ∈ P.gaps | z F g ≠ 0}, P.mate F g ∈ {g ∈ P.gaps | z F g ≠ 0} ∧
        P.mate F (P.mate F g) = g := fun g hg => by
      have hne := (Finset.mem_filter.1 hg).2
      obtain ⟨h₁, h₂⟩ := (isStrip_of_ne_zero hzf hne).1.mate_spec hR
      exact ⟨Finset.mem_filter.2 ⟨h₁.1, by rwa [hzf.2.1 F g (isStrip_of_ne_zero hzf hne).1]⟩, h₂⟩
    refine Finset.sum_bij' (fun g _ => P.mate F g) (fun g _ => P.mate F g)
      (fun g hg => (hm g hg).1) (fun g hg => (hm g hg).1) (fun g hg => (hm g hg).2)
      (fun g hg => (hm g hg).2) fun g hg => ?_
    obtain ⟨hs, -⟩ := isStrip_of_ne_zero hzf (Finset.mem_filter.1 hg).2
    rw [hzf.2.1 F g hs]
    refine if_congr ?_ rfl rfl
    have k₁ : P.partner F g.1 = x ↔ g.1 = P.partner F x :=
      ⟨fun h => by rw [← h, hs.2.1.partner_partner], fun h => by rw [h, hi.partner_partner]⟩
    have k₂ : P.partner F g.2 = x ↔ g.2 = P.partner F x :=
      ⟨fun h => by rw [← h, hs.incidence_snd.partner_partner],
        fun h => by rw [h, hi.partner_partner]⟩
    unfold mate
    split_ifs <;> simp only [k₁, k₂, or_comm]
  · simp only [boundary, sides, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g hg => ?_
    by_cases he : g.1 = x ∨ g.2 = x
    · simp only [if_pos he]
      have hx : x.1 = g.1.1 := by
        rcases he with rfl | rfl
        exacts [rfl, (gap_spec hg).2.2.1.symm]
      rw [hx]
      exact hcl g hg
    · simp [he]

open Classical in
/-- The sides of a gap with a flow have one total in all tetrahedra at it. -/
theorem exists_gapColour (hK : K.IsPseudoManifold) (ht : P.IsCoorientation t) (hR : P.IsReduced)
    (hz : P.IsMinimalFlow z) (hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1)
    {X : Finset V → Finset V × ℤ → ZMod 2}
    (hfr : ∀ F x, P.IsIncidence F x → P.frontier X F x = P.sides z F x) :
    ∃ c : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2, ∀ g ∈ P.gaps, (∃ G, z G g ≠ 0) →
      ∀ s ∈ K.tetsAt g.1.1, X s g.1 + X s g.2 = c g := by
  refine ⟨fun g => if h : (K.tetsAt g.1.1).Nonempty then X h.choose g.1 + X h.choose g.2 else 0,
    fun g hg ⟨G, hG⟩ s hs => ?_⟩
  obtain ⟨hp₁, hp₂, he, -, -⟩ := gap_spec hg
  have h : (K.tetsAt g.1.1).Nonempty := ⟨s, hs⟩
  simp only [dif_pos h]
  refine hK.star_connected g.1.1 (P.mem_edges _ hp₁) (fun s => X s g.1 + X s g.2)
    (fun F hF u hu v hv => ?_) s hs _ h.choose_spec
  rcases eq_or_ne u v with rfl | huv
  · rfl
  have hpair : ({u, v} : Finset (Finset V)) ⊆ K.tetsAt F := by
    simp [Finset.insert_subset_iff, hu, hv]
  have hnb : ¬ K.IsBoundaryTriangle F := fun hb => by
    have := Finset.card_le_card hpair
    rw [Finset.card_pair huv, hb.2] at this
    omega
  have hi₁ := isIncidence_of_mem_trianglesAt hp₁ hF
  have hi₂ : P.IsIncidence F g.2 := isIncidence_of_mem_trianglesAt hp₂ (he ▸ hF)
  have e := Finset.eq_of_subset_of_card_le hpair
    (by rw [hK.card_tetsAt_eq hi₁.1 hnb, Finset.card_pair huv])
  have a₁ := hfr F g.1 hi₁
  have a₂ := hfr F g.2 hi₂
  rw [frontier_apply hi₁, ← e, Finset.sum_pair huv,
    sides_eq_of_side ht hR hz hτ hg hG (Or.inl rfl) F] at a₁
  rw [frontier_apply hi₂, ← e, Finset.sum_pair huv,
    sides_eq_of_side ht hR hz hτ hg hG (Or.inr rfl) F] at a₂
  exact (by decide : ∀ a b a' b' k : ZMod 2, a + b = k → a' + b' = k → a + a' = b + b')
    _ _ _ _ _ a₁ a₂

open Classical in
/-- **Lifts.** -/
theorem exists_flowLift (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (ha : IsDiscLabelling K a) (hP : P.IsAcyclic) (hR : P.IsReduced)
    {p : Finset V × ℤ → G} (hp : IsGapPotential P a p) (ht : P.IsCoorientation t)
    (hz : P.IsMinimalFlow z) : ∃ u, P.IsLift z u := by
  have hzf := hz.1
  -- the gap value at the two ends of a strip
  let δ : (Finset V × ℤ) × (Finset V × ℤ) → G := fun g => (p g.2) * (p g.1)⁻¹
  have hδ : ∀ F g, z F g ≠ 0 →
      δ (P.mate F g) = if P.twist F g = 0 then δ g else (δ g)⁻¹ := by
    intro F g hne
    obtain ⟨hs, -⟩ := isStrip_of_ne_zero hzf hne
    have hi₁ := hs.2.1
    have hi₂ := hs.incidence_snd
    obtain ⟨-, -, he, -, -⟩ := gap_spec hs.1
    have hn₁ : g.1.1.Nonempty := Finset.card_pos.1 (by rw [P.card_fst hi₁.2.1]; norm_num)
    have hn₂ : g.2.1.Nonempty := he ▸ hn₁
    have hm₁ : (P.partner F g.1).1.Nonempty :=
      Finset.card_pos.1 (by rw [P.card_fst hi₁.partner.2.1]; norm_num)
    have hm₂ : (P.partner F g.2).1.Nonempty :=
      Finset.card_pos.1 (by rw [P.card_fst hi₂.partner.2.1]; norm_num)
    have e₁ := hp F g.1 hi₁ hn₁ hm₁
    have e₂ := hp F g.2 hi₂ hn₂ hm₂
    simp only [← he, ← hs.2.2] at e₂
    simp only [δ, TetraComplex.Pattern.mate, TetraComplex.Pattern.twist]
    split_ifs <;> simp_all [mul_assoc]
  by_cases hone₂ : ∀ F g, z F g ≠ 0 → δ g * δ g = 1
  swap
  · -- a value different from its inverse chooses the sides
    simp only [not_forall] at hone₂
    obtain ⟨F₀, g₀, hne₀, h₀⟩ := hone₂
    exact exists_lift_of_gapValue hz hδ hne₀ fun h => h₀ (mul_eq_one_iff_eq_inv.2 h)
  by_cases hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1
  swap
  · simp only [not_forall] at hτ
    obtain ⟨F₀, g₀, hne₀, h₀⟩ := hτ
    exact exists_lift_of_coorientation ht hR hz hne₀ h₀
  by_cases hcl : ∀ g ∈ P.gaps, ∑ F ∈ K.trianglesAt g.1.1, z F g = 0
  swap
  · exact exists_lift_of hR hz fun h => absurd h hcl
  have hdeg : ∀ g ∈ P.gaps, flowDegree K z g = 0 ∨ flowDegree K z g = 2 := by
    intro g hg
    obtain ⟨h₁, h₂⟩ := hz.degree hR
    by_cases hb : K.IsBoundaryEdge g.1.1
    · have hle : flowDegree K z g ≤ 2 := le_trans
        (Finset.single_le_sum (f := fun g => flowDegree K z g) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨hg, hb⟩)) h₂
      have heven : ((flowDegree K z g : ℕ) : ZMod 2) = 0 := by
        rw [flowDegree, ← Finset.sum_boole]
        exact (Finset.sum_congr rfl fun F _ =>
          (by decide : ∀ a : ZMod 2, ite (a ≠ 0) 1 0 = a) _).trans (hcl g hg)
      interval_cases (flowDegree K z g) <;> first | omega | exact absurd heven (by decide)
    · exact h₁ g hg hb
  obtain ⟨X, hX, hXz⟩ := exists_region hP (sides_mem_cycles hR hz hcl)
  have hfr : ∀ F x, P.IsIncidence F x → P.frontier X F x = P.sides z F x := fun F x _ => by rw [hXz]
  obtain ⟨c, hc⟩ := exists_gapColour hK ht hR hz hτ hfr
  have hF : ∀ F g, z F g ≠ 0 → ∀ s ∈ K.tetsAt F, s ∈ K.tetsAt g.1.1 := fun F g hne s hs =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
      (isStrip_of_ne_zero hzf hne).1.2.1.2.2.trans (Finset.mem_filter.1 hs).2⟩
  have hcmate : ∀ F g, z F g ≠ 0 → c (P.mate F g) = c g := by
    intro F g hne
    obtain ⟨hs, -⟩ := isStrip_of_ne_zero hzf hne
    have hne' : z F (P.mate F g) ≠ 0 := by rwa [hzf.2.1 F g hs]
    obtain ⟨s, hsF⟩ := tetsAt_nonempty hs.2.1.1
    obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hsF
    rw [← hc g hs.1 ⟨F, hne⟩ s (hF F g hne s hsF),
      ← hc _ (hs.mate_spec hR).1.1 ⟨F, hne'⟩ s (hF F _ hne' s hsF)]
    unfold mate
    split_ifs
    · rw [hX.2 s F g.1 hst hs.2.1 hFs, hX.2 s F g.2 hst hs.incidence_snd hFs]
    · rw [hX.2 s F g.1 hst hs.2.1 hFs, hX.2 s F g.2 hst hs.incidence_snd hFs, add_comm]
  by_cases hsep : ∀ F g, z F g ≠ 0 → c g = 1
  · exact exists_lift_of_trivial_gaps hK ha ht hR hz hτ hX hfr (fun F g hne s hs =>
      (hc g (isStrip_of_ne_zero hzf hne).1.1 ⟨F, hne⟩ s (hF F g hne s hs)).trans
        (hsep F g hne)) hp hone₂ hdeg
  · simp only [not_forall] at hsep
    obtain ⟨F₀, g₀, hne₀, hc₀⟩ := hsep
    refine exists_lift_of hR hz fun _ p hp => sum_twist_eq_zero hK hε ht hR hz hτ hX hfr
      (fun F g hne s hs => CharTwo.add_eq_zero.1 ?_) hdeg hp
    rw [hc g (isStrip_of_ne_zero hzf hne).1.1 ⟨F, hne⟩ s (hF F g hne s hs),
      hz.eq_of_constant (φ := fun _ g => c g) hcmate (fun _ _ _ _ _ _ => rfl) hne hne₀]
    exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ hc₀

end NormalSurfaces.Haken
