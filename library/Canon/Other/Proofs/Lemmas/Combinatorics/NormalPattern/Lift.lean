import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.MinimalFlow

/-!
# Lifting a flow of least support to the surface

The two sides of the strips of a flow of least support split into two chains: one may choose a side
at every gap so that each strip leads from chosen point to chosen point. When the gaps are passed
with the same orientation of the surface on both sides the coorientation chooses; when the surface
turns back, the orientation of the complex or the vanishing of its relative classes does.

## Main definitions

* `Canon.TetraComplex.IsOrientation`, `Canon.TetraComplex.IsExact`: the hypotheses on the complex.
* `Canon.TetraComplex.Pattern.IsCoorientation`: a transverse orientation of the surface.
* `Canon.TetraComplex.Pattern.IsLift`: a choice of sides along a flow.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- An orientation: two tetrahedra sharing a triangle induce opposite directions on it. -/
def IsOrientation (K : TetraComplex V) (ε : Finset V → ZMod 2) : Prop :=
  ∀ F ∈ K.triangles, ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F, s ≠ t →
    ε s + faceSign s F + (ε t + faceSign t F) = 1

/-- An edge function mod 2 that is even on every rim and zero on the boundary is a coboundary. -/
def IsExact (K : TetraComplex V) : Prop :=
  ∀ n : Finset V → ZMod 2, (∀ F ∈ K.triangles, ∑ e ∈ F.powersetCard 2, n e = 0) →
    (∀ e ∈ K.edges, K.IsBoundaryEdge e → n e = 0) →
    ∃ f : V → ZMod 2, ∀ e ∈ K.edges, n e = ∑ v ∈ e, f v

namespace Pattern

variable {P : K.Pattern}

/-- A coorientation: it says whether the plus side is upward at each point, and along every arc the
rim passes it in opposite senses at the two ends. -/
def IsCoorientation (P : K.Pattern) (t : Finset V × ℤ → ZMod 2) : Prop :=
  ∀ F x, P.IsIncidence F x →
    t x + descent F x.1 + (t (P.partner F x) + descent F (P.partner F x).1) = 1

/-- Mod 2, whether a strip exchanges lower and upper side. -/
def twist (P : K.Pattern) (F : Finset V) (g : (Finset V × ℤ) × (Finset V × ℤ)) : ZMod 2 :=
  if (P.partner F g.1).2 < (P.partner F g.2).2 then 0 else 1

/-- The side chosen at a gap: `0` for the lower one. -/
def chosen (u : ZMod 2) (g : (Finset V × ℤ) × (Finset V × ℤ)) : Finset V × ℤ :=
  if u = 0 then g.1 else g.2

/-- A choice of a side at each gap of a flow which the strips respect. -/
def IsLift (P : K.Pattern) (z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2)
    (u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) : Prop :=
  ∀ F g, z F g ≠ 0 → u (P.mate F g) = u g + P.twist F g

variable {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
  {g : (Finset V × ℤ) × (Finset V × ℤ)} {F : Finset V} {t : Finset V × ℤ → ZMod 2}

/-- Where a flow is non-zero there is a strip in the interior. -/
theorem isStrip_of_ne_zero (hz : z ∈ P.flows) (h : z F g ≠ 0) :
    P.IsStrip F g ∧ ¬ K.IsBoundaryTriangle F :=
  by_contra fun hn => h (hz.1 F g hn)

/-- The strip ends at a gap lie in triangles at its edge. -/
theorem mem_trianglesAt_of_ne_zero (hz : z ∈ P.flows) (h : z F g ≠ 0) :
    F ∈ K.trianglesAt g.1.1 :=
  have hs := (isStrip_of_ne_zero hz h).1
  Finset.mem_filter.2 ⟨hs.2.1.1, hs.2.1.2.2⟩

/-- A lift sends chosen points to chosen points. -/
theorem IsLift.partner_chosen {u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
    (hu : P.IsLift z u) (h : z F g ≠ 0) (c : ZMod 2) :
    P.partner F (chosen (u g + c) g) = chosen (u (P.mate F g) + c) (P.mate F g) := by
  rw [hu F g h]
  generalize u g = a
  by_cases hl : (P.partner F g.1).2 < (P.partner F g.2).2
  · simp only [twist, mate, if_pos hl, add_zero, chosen]
    split_ifs <;> rfl
  · simp only [twist, mate, if_neg hl, chosen]
    have : ∀ a c : ZMod 2, a + 1 + c = 0 ↔ ¬ a + c = 0 := by decide
    simp only [this a c]
    split_ifs <;> rfl

/-- The coorientation changes along an arc at a strip by its twist. -/
theorem IsCoorientation.partner (ht : P.IsCoorientation t) (hR : P.IsReduced)
    (hs : P.IsStrip F g) :
    t (P.partner F g.1) = t g.1 + P.twist F g ∧ t (P.partner F g.2) = t g.2 + P.twist F g := by
  have hi₁ := hs.2.1
  have hi₂ := hs.incidence_snd
  obtain ⟨-, -, he, hlt, -⟩ := gap_spec hs.1
  have h₁ := ht F g.1 hi₁
  have h₂ := ht F g.2 hi₂
  rw [← he, ← hs.2.2] at h₂
  have hiff := partner_lt_iff hR hi₁ hi₂ he hs.2.2 hlt
  by_cases hl : (P.partner F g.1).2 < (P.partner F g.2).2
  · have hd := hiff.1 hl
    have solve : ∀ a d b d' : ZMod 2, d + d' = 1 → a + d + (b + d') = 1 → b = a + 0 := by decide
    simp only [twist, if_pos hl]
    exact ⟨solve _ _ _ _ hd h₁, solve _ _ _ _ hd h₂⟩
  · have hd : ¬ descent F g.1.1 + descent F (P.partner F g.1).1 = 1 := fun e => hl (hiff.2 e)
    have solve : ∀ a d b d' : ZMod 2, ¬ d + d' = 1 → a + d + (b + d') = 1 → b = a + 1 := by decide
    simp only [twist, if_neg hl]
    exact ⟨solve _ _ _ _ hd h₁, solve _ _ _ _ hd h₂⟩

/-- Whether the coorientations agree at the two sides of a gap is the same at both ends of a
strip. -/
theorem IsCoorientation.add_mate (ht : P.IsCoorientation t) (hR : P.IsReduced)
    (hs : P.IsStrip F g) :
    t (P.mate F g).1 + t (P.mate F g).2 = t g.1 + t g.2 := by
  obtain ⟨h₁, h₂⟩ := ht.partner hR hs
  unfold mate
  split_ifs <;> simp only [h₁, h₂] <;>
    generalize t g.1 = a, t g.2 = b, P.twist F g = c <;> revert a b c <;> decide

/-- The number mod 2 of marked points of an edge in a tetrahedron. -/
def edgeTotal (P : K.Pattern) (X : Finset V → Finset V × ℤ → ZMod 2) (s e : Finset V) : ZMod 2 :=
  ∑ x ∈ P.pts with x.1 = e, X s x

/-- A chain that takes the two sides of each strip together has even total along an edge. -/
theorem sum_sides {e : Finset V} :
    ∑ x ∈ P.pts with x.1 = e, P.sides z F x = 0 := by
  classical
  simp only [sides, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g hg => ?_
  obtain ⟨h₁, h₂, he, hlt, -⟩ := gap_spec hg
  by_cases hze : z F g = 0
  · exact Finset.sum_eq_zero fun x _ => by simp [hze]
  by_cases hge : g.1.1 = e
  · rw [← Finset.sum_filter,
      show ({x ∈ {x ∈ P.pts | x.1 = e} | g.1 = x ∨ g.2 = x} : Finset _) = {g.1, g.2} from ?_,
      Finset.sum_pair (isAdjacent_gap hg).ne]
    · exact CharTwo.add_self_eq_zero _
    · ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h | h⟩
        exacts [Or.inl h.symm, Or.inr h.symm]
      · rintro (rfl | rfl)
        exacts [⟨⟨h₁, hge⟩, Or.inl rfl⟩, ⟨⟨h₂, he ▸ hge⟩, Or.inr rfl⟩]
  · refine Finset.sum_eq_zero fun x hx => if_neg fun h => hge ?_
    rcases h with rfl | rfl
    exacts [(Finset.mem_filter.1 hx).2, he.trans (Finset.mem_filter.1 hx).2]

open Classical in
/-- Below a point that is not the upper side of a strip of a flow the sides come in pairs. -/
theorem sum_sides_lower {y : Finset V × ℤ} (hy : y ∈ P.pts)
    (hno : ∀ h, z F h ≠ 0 → h.2 ≠ y) :
    ∑ w ∈ P.pts with w.1 = y.1 ∧ w.2 < y.2, P.sides z F w = 0 := by
  simp only [sides, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun h hh => ?_
  by_cases h0 : z F h = 0
  · exact Finset.sum_eq_zero fun w _ => by simp [h0]
  obtain ⟨hp₁, hp₂, he, hl, hout⟩ := gap_spec hh
  rw [← Finset.sum_filter]
  by_cases hin : h.1.1 = y.1 ∧ h.1.2 < y.2
  · have h2 : h.2.2 < y.2 := by
      rcases hout y hy hin.1.symm with e | e
      · omega
      · exact lt_of_le_of_ne e fun e' => hno h h0 (Prod.ext (he.symm.trans hin.1) e')
    rw [show ({w ∈ {w ∈ P.pts | w.1 = y.1 ∧ w.2 < y.2} | h.1 = w ∨ h.2 = w} : Finset _) =
      {h.1, h.2} from ?_, Finset.sum_pair (isAdjacent_gap hh).ne]
    · exact CharTwo.add_self_eq_zero _
    · ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, e | e⟩
        exacts [Or.inl e.symm, Or.inr e.symm]
      · rintro (rfl | rfl)
        exacts [⟨⟨hp₁, hin⟩, Or.inl rfl⟩, ⟨⟨hp₂, he ▸ hin.1, h2⟩, Or.inr rfl⟩]
  · refine Finset.sum_eq_zero fun w hw => absurd ?_ hin
    obtain ⟨hw, e | e⟩ := Finset.mem_filter.1 hw <;> subst e <;>
      obtain ⟨-, hwe, hwl⟩ := Finset.mem_filter.1 hw
    · exact ⟨hwe, hwl⟩
    · exact ⟨he.trans hwe, hl.trans hwl⟩

/-- The marked points of a region with such a frontier count the same from every tetrahedron at an
edge. -/
theorem edgeTotal_eq (hK : K.IsPseudoManifold)
    {X : Finset V → Finset V × ℤ → ZMod 2}
    (hfr : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F → P.frontier X F x = P.sides z F x)
    {e : Finset V} (he : e ∈ K.edges) {s u : Finset V} (hs : s ∈ K.tetsAt e) (hu : u ∈ K.tetsAt e) :
    P.edgeTotal X s e = P.edgeTotal X u e := by
  refine hK.star_connected e he (P.edgeTotal X · e) (fun F hF s hs u hu => ?_) s hs u hu
  rcases eq_or_ne s u with rfl | hne
  · rfl
  have hpair : ({s, u} : Finset (Finset V)) ⊆ K.tetsAt F := by
    simp [Finset.insert_subset_iff, hs, hu]
  have hnb : ¬ K.IsBoundaryTriangle F := fun hb => by
    have := Finset.card_le_card hpair
    rw [Finset.card_pair hne, hb.2] at this
    omega
  refine CharTwo.add_eq_zero.1 ?_
  rw [edgeTotal, edgeTotal, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun x hx => ?_).trans (sum_sides (z := z) (F := F) (e := e))
  obtain ⟨hxp, hxe⟩ := Finset.mem_filter.1 hx
  have hi : P.IsIncidence F x := isIncidence_of_mem_trianglesAt hxp (hxe.symm ▸ hF)
  rw [← hfr F x hi hnb, frontier_apply hi, ← Finset.eq_of_subset_of_card_le hpair
    (by rw [hK.card_tetsAt_eq hi.1 hnb, Finset.card_pair hne]), Finset.sum_pair hne]

/-- The marked points of a region on the rim of a triangle of a tetrahedron are paired by its
arcs. -/
theorem sum_edgeTotal_rim {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions)
    {s : Finset V} (hs : s ∈ K.tets) (hF : F ∈ K.triangles) (hFs : F ⊆ s) :
    ∑ e ∈ F.powersetCard 2, P.edgeTotal X s e = 0 := by
  classical
  simp only [edgeTotal]
  rw [← Finset.sum_biUnion (fun e _ e' _ hne => Finset.disjoint_filter.2 fun x _ h h' =>
    hne (h.symm.trans h'))]
  have hmem : ∀ {x}, x ∈ (F.powersetCard 2).biUnion (fun e => {x ∈ P.pts | x.1 = e}) ↔
      P.IsIncidence F x := by
    intro x
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter]
    exact ⟨fun ⟨e, ⟨he, _⟩, hx, hxe⟩ => ⟨hF, hx, hxe ▸ he⟩,
      fun hi => ⟨x.1, ⟨hi.2.2, P.card_fst hi.2.1⟩, hi.2.1, rfl⟩⟩
  refine Finset.sum_involution (fun x _ => P.partner F x) (fun x hx => ?_)
    (fun x hx _ => (hmem.1 hx).partner_ne) (fun x hx => hmem.2 (hmem.1 hx).partner)
    fun x hx => (hmem.1 hx).partner_partner
  rw [hX.2 s F x hs (hmem.1 hx) hFs]
  exact CharTwo.add_self_eq_zero _

/-- In a sector of tetrahedra at an edge between two marked triangles the twisted orientation
changes once. -/
theorem sum_sector_sign {ε : Finset V → ZMod 2} (hK : K.IsPseudoManifold)
    (hε : K.IsOrientation ε) {e : Finset V} (he : e.card = 2) (X : Finset V → ZMod 2)
    {F₁ F₂ : Finset V} (hne : F₁ ≠ F₂) (h₁ : F₁ ∈ K.trianglesAt e) (h₂ : F₂ ∈ K.trianglesAt e)
    (hb : ∀ F ∈ K.trianglesAt e, K.IsBoundaryTriangle F → ∀ s ∈ K.tetsAt F, X s = 0)
    (hb₁ : ¬ K.IsBoundaryTriangle F₁) (hb₂ : ¬ K.IsBoundaryTriangle F₂)
    (hjump : ∀ F ∈ K.trianglesAt e, ¬ K.IsBoundaryTriangle F →
      ∑ s ∈ K.tetsAt F, X s = if F = F₁ ∨ F = F₂ then 1 else 0) :
    ∑ s ∈ K.tetsAt F₁, X s * (ε s + faceSign s F₁ + descent F₁ e) +
      ∑ s ∈ K.tetsAt F₂, X s * (ε s + faceSign s F₂ + descent F₂ e) = 1 := by
  classical
  let q : Finset V → ZMod 2 := fun F =>
    ∑ s ∈ K.tetsAt F, X s * (ε s + faceSign s F + descent F e)
  let S : Finset V → Finset (Finset V) := fun F => {s ∈ K.tetsAt F | X s ≠ 0}
  let inner := {F ∈ K.trianglesAt e | (S F).card = 2}
  have hsum : ∀ F, q F = ∑ s ∈ S F, (ε s + faceSign s F + descent F e) := fun F => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    generalize X s = a, ε s + faceSign s F + descent F e = b
    revert a b
    decide
  have hcast : ∀ F, ((S F).card : ZMod 2) = ∑ s ∈ K.tetsAt F, X s := fun F => by
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun s _ => (by decide : ∀ a : ZMod 2, ite (a ≠ 0) 1 0 = a) _
  have hle : ∀ F ∈ K.trianglesAt e, (S F).card ≤ 2 := fun F hF =>
    (Finset.card_filter_le _ _).trans (hK.card_tetsAt_le F (Finset.mem_filter.1 hF).1)
  have hdeg : ∀ F ∈ K.trianglesAt e,
      (S F).card = (if F = F₁ ∨ F = F₂ then 1 else 0) + 2 * (if F ∈ inner then 1 else 0) := by
    intro F hF
    have := hle F hF
    by_cases hmark : F = F₁ ∨ F = F₂
    · have hnb : ¬ K.IsBoundaryTriangle F := by rcases hmark with rfl | rfl <;> assumption
      have hodd := hcast F
      rw [hjump F hF hnb, if_pos hmark] at hodd
      have h1 : (S F).card = 1 := by
        interval_cases (S F).card <;> first | rfl | exact absurd hodd (by decide)
      rw [if_pos hmark, if_neg (fun h => by simp [inner, h1] at h), h1]
    · have heven : ((S F).card : ZMod 2) = 0 := by
        by_cases hbF : K.IsBoundaryTriangle F
        · rw [hcast F]
          exact Finset.sum_eq_zero fun s hs => hb F hF hbF s hs
        · rw [hcast F, hjump F hF hbF, if_neg hmark]
      rw [if_neg hmark]
      by_cases h2 : (S F).card = 2
      · rw [if_pos (show F ∈ inner from Finset.mem_filter.2 ⟨hF, h2⟩), h2]
      · rw [if_neg fun h : F ∈ inner => h2 (Finset.mem_filter.1 h).2]
        interval_cases (S F).card <;> first | rfl | exact absurd heven (by decide) | omega
  let T := {s ∈ K.tetsAt e | X s ≠ 0}
  have hin : ∀ s ∈ T, {F ∈ K.trianglesAt e | s ∈ S F} = {F ∈ K.trianglesAt e | F ⊆ s} := by
    intro s hs
    obtain ⟨hs, hXs⟩ := Finset.mem_filter.1 hs
    refine Finset.filter_congr fun F _ => ⟨fun h => (Finset.mem_filter.1
      (Finset.mem_filter.1 h).1).2, fun h => Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, h⟩, hXs⟩⟩
  have hST : ∀ F ∈ K.trianglesAt e, ∀ s ∈ S F, s ∈ T := fun F hF s hs => by
    obtain ⟨hs, hXs⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨hs, (Finset.mem_filter.1 hF).2.trans hFs⟩, hXs⟩
  have hswap : ∀ {M : Type} [AddCommMonoid M] (φ : Finset V → Finset V → M),
      ∑ F ∈ K.trianglesAt e, ∑ s ∈ S F, φ F s =
        ∑ s ∈ T, ∑ F ∈ K.trianglesAt e with F ⊆ s, φ F s := by
    intro M _ φ
    rw [Finset.sum_comm' (t' := T) (s' := fun s => {F ∈ K.trianglesAt e | F ⊆ s})]
    intro F s
    refine ⟨fun ⟨hF, hs⟩ => ⟨(hin s (hST F hF s hs)) ▸ Finset.mem_filter.2 ⟨hF, hs⟩, hST F hF s hs⟩,
      fun ⟨hF, hs⟩ => ?_⟩
    rw [← hin s hs] at hF
    exact Finset.mem_filter.1 hF
  have hcount : 2 + 2 * inner.card = 2 * T.card := by
    have h := hswap (M := ℕ) fun _ _ => 1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_congr rfl fun s hs => sum_trianglesAt_in (Finset.mem_filter.1 hs).1 he,
      Finset.sum_const, smul_eq_mul, Finset.sum_boole, Finset.sum_boole] at h
    have hmarked : {F ∈ K.trianglesAt e | F = F₁ ∨ F = F₂} = {F₁, F₂} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    rw [hmarked, Finset.card_pair hne, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (Finset.filter_subset _ _)] at h
    simp only [Nat.cast_id] at h
    simp only [T, inner] at h ⊢
    omega
  have htotal : ∑ F ∈ K.trianglesAt e, q F = (T.card : ZMod 2) := by
    rw [Finset.sum_congr rfl fun F _ => hsum F, hswap, Finset.card_eq_sum_ones, Nat.cast_sum,
      Nat.cast_one]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hs, -⟩ := Finset.mem_filter.1 hs
    obtain ⟨hst, hes⟩ := Finset.mem_filter.1 hs
    obtain ⟨F, G, hFG, hF, hFs, hG, hGs⟩ := exists_two_trianglesAt hst hes he
    rw [show {F ∈ K.trianglesAt e | F ⊆ s} = {F, G} from (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hF, hFs, hG, hGs])
      (by rw [sum_trianglesAt_in hs he, Finset.card_pair hFG])).symm, Finset.sum_pair hFG]
    have hrel := faceSign_add_descent (K.card_of_mem s hst) he
      ⟨(Finset.mem_filter.1 hF).2, hFs, card_of_mem_triangles (Finset.mem_filter.1 hF).1⟩
      ⟨(Finset.mem_filter.1 hG).2, hGs, card_of_mem_triangles (Finset.mem_filter.1 hG).1⟩ hFG
    have solve : ∀ a p q r w : ZMod 2, p + q + (r + w) = 1 → a + p + q + (a + r + w) = 1 := by
      decide
    exact solve _ _ _ _ _ hrel
  have hinner : ∑ F ∈ inner, q F = (inner.card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨hF, h2⟩ := Finset.mem_filter.1 hF
    obtain ⟨s, u, hsu, hSF⟩ := Finset.card_eq_two.1 h2
    have hs : s ∈ S F := by simp [hSF]
    have hu : u ∈ S F := by simp [hSF]
    have := hε F (Finset.mem_filter.1 hF).1 s (Finset.mem_filter.1 hs).1 u
      (Finset.mem_filter.1 hu).1 hsu
    rw [hsum, hSF, Finset.sum_pair hsu]
    have solve : ∀ a b c : ZMod 2, a + b = 1 → a + c + (b + c) = 1 := by decide
    exact solve _ _ _ this
  have hrest : ∑ F ∈ K.trianglesAt e, q F = q F₁ + q F₂ + ∑ F ∈ inner, q F := by
    have hni : ∀ {H}, H ∈ K.trianglesAt e → (H = F₁ ∨ H = F₂) → H ∉ inner := fun hH hm hi => by
      have h := hdeg _ hH
      rw [if_pos hm, if_pos hi, (Finset.mem_filter.1 hi).2] at h
      omega
    rw [← Finset.sum_pair hne, ← Finset.sum_union (Finset.disjoint_left.2 fun H hH =>
      hni (by rcases Finset.mem_insert.1 hH with rfl | h
              · exact h₁
              · rwa [Finset.mem_singleton.1 h]) (by simpa using hH))]
    refine (Finset.sum_subset (Finset.union_subset (by simp [Finset.insert_subset_iff, h₁, h₂])
      (Finset.filter_subset _ _)) fun F hF hn => ?_).symm
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h := hdeg F hF
    rw [if_neg (not_or.2 hn.1), if_neg hn.2] at h
    rw [hsum, Finset.card_eq_zero.1 h, Finset.sum_empty]
  rw [hrest, hinner, show T.card = inner.card + 1 by omega] at htotal
  push_cast at htotal
  exact (by decide : ∀ a c : ZMod 2, a + c = c + 1 → a = 1) _ _ htotal

/-- Sides of strips at which the coorientations disagree do not meet: a point is the side of one
such gap at most. -/
theorem eq_of_side (ht : P.IsCoorientation t) (hR : P.IsReduced) (hz : P.IsMinimalFlow z)
    (hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1) {F G : Finset V}
    {g h : (Finset V × ℤ) × (Finset V × ℤ)} (hF : z F g ≠ 0) (hG : z G h ≠ 0)
    {x : Finset V × ℤ} (hx : g.1 = x ∨ g.2 = x) (hx' : h.1 = x ∨ h.2 = x) : g = h := by
  have hzf := hz.1
  have hlow : t g.1 = t h.1 := by
    refine hz.eq_of_constant (φ := fun _ g => t g.1) (fun F g hne => ?_)
      (fun _ _ _ _ _ _ => rfl) hF hG
    have hs := (isStrip_of_ne_zero hzf hne).1
    obtain ⟨h₁, h₂⟩ := ht.partner hR hs
    have h0 := hτ F g hne
    show t (P.mate F g).1 = t g.1
    unfold mate
    unfold twist at h₁ h₂
    split_ifs with hl
    · rw [if_pos hl] at h₁; simpa using h₁
    · rw [if_neg hl] at h₂
      rw [h₂]
      exact (by decide : ∀ a b : ZMod 2, a + b = 1 → b + 1 = a) _ _ h0
  have hg := hτ F g hF
  have hh := hτ G h hG
  have hgg := (isStrip_of_ne_zero hzf hF).1.1
  have hhg := (isStrip_of_ne_zero hzf hG).1.1
  have solve : ∀ a b c : ZMod 2, a + b = 1 → a = c → b = c → False := by decide
  rcases hx with e | e <;> rcases hx' with e' | e'
  · exact gap_ext hgg hhg (Or.inl (e.trans e'.symm))
  · exact (solve _ _ _ hh hlow.symm (congrArg t (e'.trans e.symm))).elim
  · exact (solve _ _ _ hg hlow (congrArg t (e.trans e'.symm))).elim
  · exact gap_ext hgg hhg (Or.inr (e.trans e'.symm))

/-- A strip has the same twist from both ends. -/
theorem twist_mate (hs : P.IsStrip F g) : P.twist F (P.mate F g) = P.twist F g := by
  have hi₁ := hs.2.1
  have hi₂ := hs.incidence_snd
  have hlt := (gap_spec hs.1).2.2.2.1
  by_cases hl : (P.partner F g.1).2 < (P.partner F g.2).2
  · simp only [twist, mate, if_pos hl, hi₁.partner_partner, hi₂.partner_partner, if_pos hlt]
  · simp only [twist, mate, if_neg hl, hi₁.partner_partner, hi₂.partner_partner, if_neg hlt.not_gt]

open Classical in
/-- A lift exists unless the twists round a circuit add up to one. -/
theorem exists_lift_of (hR : P.IsReduced) (hz : P.IsMinimalFlow z)
    (h : (∀ g ∈ P.gaps, ∑ F ∈ K.trianglesAt g.1.1, z F g = 0) →
      ∀ p : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2,
        (∀ F g, z F g ≠ 0 → p F g + p F (P.mate F g) = 1) →
        ∑ i ∈ P.flowEnds z, p i.1 i.2 * P.twist i.1 i.2 = 0) :
    ∃ u, P.IsLift z u := by
  obtain ⟨hzf, -, hmin⟩ := hz
  set I := P.flowEnds z with hI
  have hstrip : ∀ i : I, P.IsStrip i.1.1 i.1.2 := fun i =>
    (isStrip_of_ne_zero hzf ((mem_flowEnds hzf).1 i.2)).1
  let m : I → I := fun i => ⟨(i.1.1, P.mate i.1.1 i.1.2),
    (mem_flowEnds hzf).2 (by rw [hzf.2.1 _ _ (hstrip i)]; exact (mem_flowEnds hzf).1 i.2)⟩
  have hmm : Function.Involutive m := fun i =>
    Subtype.ext (Prod.ext rfl ((hstrip i).mate_spec hR).2)
  let D : (((Finset V × ℤ) × (Finset V × ℤ)) → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    { toFun := fun u i => u i.1.2 + u (m i).1.2
      map_add' := fun a b => funext fun i => by simp only [Pi.add_apply]; ring
      map_smul' := fun r a => funext fun i => by simp [mul_add] }
  let r : I → ZMod 2 := fun i => P.twist i.1.1 i.1.2
  by_cases hr : r ∈ LinearMap.range D
  · obtain ⟨u, hu⟩ := hr
    refine ⟨u, fun F g hne => ?_⟩
    have := congrFun hu ⟨(F, g), (mem_flowEnds hzf).2 hne⟩
    simp only [D, m, r, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [← this]
    exact (by decide : ∀ a b : ZMod 2, b = a + (a + b)) _ _
  exfalso
  obtain ⟨ψ, hψr, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hr inferInstance
  have hkill : ∀ u, ψ (D u) = 0 := fun u =>
    (Submodule.mem_bot _).1 (hψ ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self D u))
  let q : I → ZMod 2 := fun i => ψ (Pi.single i 1)
  have hdec : ∀ f, ψ f = ∑ i, f i * q i := fun f => by
    have hf : f = ∑ i, f i • (Pi.single i 1 : I → ZMod 2) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        fun i _ hi => by simp [hi.symm]]
      simp
    conv_lhs => rw [hf]
    simp [q, map_sum]
  let w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun F g =>
    if hi : (F, g) ∈ I then q ⟨(F, g), hi⟩ + q (m ⟨(F, g), hi⟩) else 0
  have hsupp : ∀ F g, z F g = 0 → w F g = 0 := fun F g h0 =>
    dif_neg fun hi => (mem_flowEnds hzf).1 hi h0
  have hnode : ∀ g ∈ P.gaps, ∑ F ∈ K.trianglesAt g.1.1, w F g = 0 := by
    intro g hg
    have hk := hkill (Pi.single g 1)
    rw [hdec] at hk
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib] at hk
    rw [← Equiv.sum_comp (Function.Involutive.toPerm m hmm)
      (fun i : I => (Pi.single g 1 : _ → ZMod 2) (m i).1.2 * q i)] at hk
    simp only [Function.Involutive.coe_toPerm, hmm _, ← Finset.sum_add_distrib, ← mul_add] at hk
    rw [← hk]
    refine Finset.sum_bij_ne_zero (fun F _ hne => (⟨(F, g), by_contra fun hn =>
      hne (dif_neg hn)⟩ : I))
      (fun _ _ _ => Finset.mem_univ _) (fun _ _ _ _ _ _ e => congrArg (fun i : I => i.1.1) e) ?_ ?_
    · rintro ⟨⟨F, g'⟩, hi⟩ - hne
      obtain rfl : g' = g := by_contra fun hn => hne (by simp [Pi.single_eq_of_ne hn])
      refine ⟨F, (Finset.mem_filter.1 hi).2.1, ?_, rfl⟩
      simpa [w, dif_pos hi] using hne
    · intro F _ hne
      have hi : (F, g) ∈ I := by_contra fun hn => hne (dif_neg hn)
      simp [w, dif_pos hi]
  have hw : w ∈ P.flows := by
    refine ⟨fun F g hn => hsupp F g (hzf.1 F g hn), fun F g hs => ?_, fun g hg _ => hnode g hg⟩
    by_cases h0 : z F g = 0
    · rw [hsupp F g h0, hsupp F _ (by rw [hzf.2.1 F g hs, h0])]
    · have hi : (F, g) ∈ I := (mem_flowEnds hzf).2 h0
      have hi' : (F, P.mate F g) ∈ I := (mem_flowEnds hzf).2 (by rwa [hzf.2.1 F g hs])
      simp only [w, dif_pos hi, dif_pos hi']
      rw [show (⟨(F, P.mate F g), hi'⟩ : I) = m ⟨(F, g), hi⟩ from rfl, hmm]
      exact add_comm _ _
  refine hψr ?_
  rw [hdec]
  rcases hmin w hw hsupp with h0 | h0
  · refine Finset.sum_involution (fun i _ => m i) (fun i _ => ?_) (fun i _ _ e => ?_)
      (fun i _ => Finset.mem_univ _) fun i _ => hmm i
    · have hwi := congrFun (congrFun h0 i.1.1) i.1.2
      simp only [w, dif_pos i.2, Pi.zero_apply] at hwi
      have hr' : r (m i) = r i := twist_mate (hstrip i)
      rw [hr', ← mul_add, hwi, mul_zero]
    · have e₁ : (P.mate i.1.1 i.1.2).1.1 = i.1.2.1.1 :=
        congrArg (fun i : I => i.1.2.1.1) e
      have hp := hR.partner_fst_ne (hstrip i).2.1
      unfold mate at e₁
      split_ifs at e₁
      · exact hp e₁
      · exact hp ((hstrip i).2.2.trans e₁)
  · let p : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun F g =>
      if hi : (F, g) ∈ I then q ⟨(F, g), hi⟩ else 0
    have hone : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    have := h (h0 ▸ hnode) p fun F g hne => by
      have hi : (F, g) ∈ I := (mem_flowEnds hzf).2 hne
      have hi' : (F, P.mate F g) ∈ I :=
        (mem_flowEnds hzf).2 (by rwa [hzf.2.1 F g (isStrip_of_ne_zero hzf hne).1])
      have hwi := congrFun (congrFun h0 F) g
      simp only [w, dif_pos hi] at hwi
      simp only [p, dif_pos hi, dif_pos hi']
      exact hwi.trans (hone _ hne)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans ((Finset.sum_coe_sort I fun i =>
      p i.1 i.2 * P.twist i.1 i.2).trans this)
    simp only [p, r, dif_pos i.2]
    exact mul_comm _ _

/-- A point at the side of a gap of a flow of least support with disagreeing coorientations carries
the weights of that gap alone. -/
theorem sides_eq_of_side (ht : P.IsCoorientation t) (hR : P.IsReduced) (hz : P.IsMinimalFlow z)
    (hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1) (hg : g ∈ P.gaps) {G : Finset V}
    (hG : z G g ≠ 0) {x : Finset V × ℤ} (hx : g.1 = x ∨ g.2 = x) (F : Finset V) :
    P.sides z F x = z F g := by
  classical
  simp only [sides, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single_of_mem g hg fun h hh hne => ?_, if_pos hx]
  split_ifs with hx'
  · exact by_contra fun h0 => hne (eq_of_side ht hR hz hτ h0 hG hx' hx)
  · rfl

open Classical in
/-- When the coorientations disagree at the gaps and the region between the sides of a circuit
takes both sides from the same tetrahedra, the orientation makes the twists add up to zero. -/
theorem sum_twist_eq_zero (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (ht : P.IsCoorientation t) (hR : P.IsReduced)
    (hz : P.IsMinimalFlow z) (hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1)
    {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions)
    (hfr : ∀ F x, P.IsIncidence F x → P.frontier X F x = P.sides z F x)
    (hc : ∀ F g, z F g ≠ 0 → ∀ s ∈ K.tetsAt F, X s g.1 = X s g.2)
    (hdeg : ∀ g ∈ P.gaps, flowDegree K z g = 0 ∨ flowDegree K z g = 2)
    {p : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
    (hp : ∀ F g, z F g ≠ 0 → p F g + p F (P.mate F g) = 1) :
    ∑ i ∈ P.flowEnds z, p i.1 i.2 * P.twist i.1 i.2 = 0 := by
  have hzf := hz.1
  set I := P.flowEnds z with hI
  have hone : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  let ψ : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun F g =>
    ∑ s ∈ K.tetsAt F, X s g.1 * (ε s + faceSign s F + descent F g.1.1)
  have hmem : ∀ i ∈ I, (i.1, P.mate i.1 i.2) ∈ I := fun i hi => (mem_flowEnds hzf).2 (by
    rw [hzf.2.1 _ _ (isStrip_of_ne_zero hzf ((mem_flowEnds hzf).1 hi)).1]
    exact (mem_flowEnds hzf).1 hi)
  have hmm : ∀ i ∈ I, (i.1, P.mate i.1 (P.mate i.1 i.2)) = i := fun i hi => Prod.ext rfl
    ((isStrip_of_ne_zero hzf ((mem_flowEnds hzf).1 hi)).1.mate_spec hR).2
  have hfix : ∀ i ∈ I, P.twist i.1 i.2 = 1 + ψ i.1 i.2 + ψ i.1 (P.mate i.1 i.2) := by
    rintro ⟨F, g⟩ hi
    have hne := (mem_flowEnds hzf).1 hi
    obtain ⟨hs, hnb⟩ := isStrip_of_ne_zero hzf hne
    have hi₁ := hs.2.1
    have hi₂ := hs.incidence_snd
    obtain ⟨-, -, he, hlt, -⟩ := gap_spec hs.1
    have hXm : ∀ s ∈ K.tetsAt F, X s (P.mate F g).1 = X s g.1 := fun s hs' => by
      obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hs'
      unfold mate
      split_ifs
      · exact hX.2 s F g.1 hst hi₁ hFs
      · exact (hX.2 s F g.2 hst hi₂ hFs).trans (hc F g hne s hs').symm
    have hone' : ∑ s ∈ K.tetsAt F, X s g.1 = 1 := by
      rw [← frontier_apply hi₁, hfr F g.1 hi₁,
        sides_eq_of_side ht hR hz hτ hs.1 hne (Or.inl rfl), hone _ hne]
    have hme : (P.mate F g).1.1 = (P.partner F g.1).1 := by
      unfold mate
      split_ifs
      exacts [rfl, hs.2.2.symm]
    have hsum : ψ F g + ψ F (P.mate F g) = descent F g.1.1 + descent F (P.partner F g.1).1 := by
      simp only [ψ, hme]
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun s hs' => show
        X s g.1 * (ε s + faceSign s F + descent F g.1.1) +
          X s (P.mate F g).1 * (ε s + faceSign s F + descent F (P.partner F g.1).1) =
        X s g.1 * (descent F g.1.1 + descent F (P.partner F g.1).1) by
          rw [hXm s hs']
          generalize X s g.1 = a, ε s + faceSign s F = b, descent F g.1.1 = c,
            descent F (P.partner F g.1).1 = d
          revert a b c d
          decide, ← Finset.sum_mul, hone', one_mul]
    show P.twist F g = 1 + ψ F g + ψ F (P.mate F g)
    rw [add_assoc, hsum, twist]
    have hiff := partner_lt_iff hR hi₁ hi₂ he hs.2.2 hlt
    split_ifs with hl
    · rw [hiff.1 hl]; rfl
    · have hd := fun h => hl (hiff.2 h)
      revert hd
      generalize descent F g.1.1 + descent F (P.partner F g.1).1 = d
      revert d
      decide
  have hnodes : ∀ g ∈ P.gaps, ∑ i ∈ I with i.2 = g, ψ i.1 i.2 =
      if flowDegree K z g = 2 then 1 else 0 := by
    intro g hg
    have hset : ∀ i, i ∈ {i ∈ I | i.2 = g} ↔
        i.2 = g ∧ i.1 ∈ {F ∈ K.trianglesAt g.1.1 | z F g ≠ 0} := by
      rintro ⟨F, g'⟩
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, rfl⟩
        exact ⟨rfl, mem_trianglesAt_of_ne_zero hzf ((mem_flowEnds hzf).1 hi),
          (mem_flowEnds hzf).1 hi⟩
      · rintro ⟨rfl, -, hne⟩
        exact ⟨(mem_flowEnds hzf).2 hne, rfl⟩
    have hbij : ∑ i ∈ I with i.2 = g, ψ i.1 i.2 =
        ∑ F ∈ K.trianglesAt g.1.1 with z F g ≠ 0, ψ F g :=
      Finset.sum_bij' (fun i _ => i.1) (fun F _ => (F, g)) (fun i hi => ((hset i).1 hi).2)
        (fun F hF => (hset _).2 ⟨rfl, hF⟩) (fun i hi => Prod.ext rfl ((hset i).1 hi).1.symm)
        (fun _ _ => rfl) fun i hi => by rw [((hset i).1 hi).1]
    rw [hbij]
    rcases hdeg g hg with hd | hd
    · rw [Finset.card_eq_zero.1 hd, Finset.sum_empty, if_neg (by omega)]
    · obtain ⟨F₁, F₂, hne, hpair⟩ := Finset.card_eq_two.1 hd
      rw [hpair, Finset.sum_pair hne, if_pos hd]
      have m₁ : F₁ ∈ {F ∈ K.trianglesAt g.1.1 | z F g ≠ 0} := by rw [hpair]; simp
      have m₂ : F₂ ∈ {F ∈ K.trianglesAt g.1.1 | z F g ≠ 0} := by rw [hpair]; simp
      rw [Finset.mem_filter] at m₁ m₂
      have hside : ∀ F ∈ K.trianglesAt g.1.1, ∑ s ∈ K.tetsAt F, X s g.1 = z F g := fun F hF => by
        have hi := isIncidence_of_mem_trianglesAt (gap_spec hg).1 hF
        rw [← frontier_apply hi, hfr F g.1 hi, sides_eq_of_side ht hR hz hτ hg m₁.2 (Or.inl rfl)]
      refine sum_sector_sign hK hε (P.card_fst (gap_spec hg).1) (X · g.1) hne m₁.1 m₂.1
        (fun F hF hb s hs => ?_) (isStrip_of_ne_zero hzf m₁.2).2 (isStrip_of_ne_zero hzf m₂.2).2
        (fun F hF _ => ?_)
      · obtain ⟨s', hs'⟩ := Finset.card_eq_one.1 hb.2
        have := hside F hF
        rw [hs', Finset.sum_singleton, hzf.1 F g fun h => h.2 hb] at this
        rw [hs', Finset.mem_singleton] at hs
        rw [hs, this]
      · rw [hside F hF]
        split_ifs with hm
        · rcases hm with rfl | rfl
          exacts [hone _ m₁.2, hone _ m₂.2]
        · by_contra h0
          have : F ∈ ({F₁, F₂} : Finset _) := hpair ▸ Finset.mem_filter.2 ⟨hF, h0⟩
          exact hm (by simpa using this)
  set N := {g ∈ P.gaps | flowDegree K z g = 2}
  have hgaps : ∀ i ∈ I, i.2 ∈ P.gaps := fun i hi =>
    (isStrip_of_ne_zero hzf ((mem_flowEnds hzf).1 hi)).1.1
  have hψ : ∑ i ∈ I, ψ i.1 i.2 = (N.card : ZMod 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hgaps, Finset.sum_congr rfl hnodes, Finset.sum_boole]
  have hcard : I.card = 2 * N.card := by
    rw [Finset.card_eq_sum_card_fiberwise hgaps,
      ← Finset.sum_subset (s₁ := N) (Finset.filter_subset _ _) fun g hg hn => ?_,
      mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    · refine Finset.sum_congr rfl fun g hg => ?_
      obtain ⟨hg, hd⟩ := Finset.mem_filter.1 hg
      refine Eq.trans (Finset.card_bij' (fun i _ => i.1) (fun F _ => (F, g)) ?_ ?_ ?_ fun _ _ =>
        rfl) hd
      · intro i hi
        obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨mem_trianglesAt_of_ne_zero hzf ((mem_flowEnds hzf).1 hi'),
          (mem_flowEnds hzf).1 hi'⟩
      · intro F hF
        exact Finset.mem_filter.2 ⟨(mem_flowEnds hzf).2 (Finset.mem_filter.1 hF).2, rfl⟩
      · exact fun i hi => Prod.ext rfl (Finset.mem_filter.1 hi).2.symm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hig
      have hd := (hdeg g hg).resolve_right fun h => hn (Finset.mem_filter.2 ⟨hg, h⟩)
      exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hd)
        (hig ▸ mem_trianglesAt_of_ne_zero hzf ((mem_flowEnds hzf).1 hi))
        (hig ▸ (mem_flowEnds hzf).1 hi)
  have hp1 : ∀ i ∈ I, p i.1 i.2 + p i.1 (P.mate i.1 i.2) = 1 := fun i hi =>
    hp _ _ ((mem_flowEnds hzf).1 hi)
  have hpcard : 2 * {i ∈ I | p i.1 i.2 = 1}.card = I.card := by
    rw [two_mul, ← Finset.card_filter_add_card_filter_not (s := I) (fun i => p i.1 i.2 = 1)]
    congr 1
    refine Finset.card_nbij' (fun i => (i.1, P.mate i.1 i.2)) (fun i => (i.1, P.mate i.1 i.2))
      ?_ ?_ (fun i hi => hmm i (Finset.mem_filter.1 hi).1)
      fun i hi => hmm i (Finset.mem_filter.1 hi).1
    · intro i hi
      obtain ⟨hi, hpi⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_filter.2 ⟨hmem i hi, fun h' => ?_⟩
      have := hp1 i hi
      rw [hpi, h'] at this
      exact absurd this (by decide)
    · intro i hi
      obtain ⟨hi, hpi⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_filter.2 ⟨hmem i hi, ?_⟩
      exact (by decide : ∀ a b : ZMod 2, a + b = 1 → a ≠ 1 → b = 1) _ _ (hp1 i hi) hpi
  have hpsum : ∑ i ∈ I, p i.1 i.2 = (N.card : ZMod 2) := by
    have e : {i ∈ I | p i.1 i.2 = 1}.card = N.card := by omega
    rw [← e, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun i _ => (by decide : ∀ a : ZMod 2, a = ite (a = 1) 1 0) _
  have hswap : ∑ i ∈ I, p i.1 i.2 * ψ i.1 (P.mate i.1 i.2) =
      ∑ i ∈ I, p i.1 (P.mate i.1 i.2) * ψ i.1 i.2 :=
    Finset.sum_bij' (fun i _ => (i.1, P.mate i.1 i.2)) (fun i _ => (i.1, P.mate i.1 i.2))
      hmem hmem hmm hmm fun i hi => by
        simp only [show P.mate i.1 (P.mate i.1 i.2) = i.2 from congrArg Prod.snd (hmm i hi)]
  rw [Finset.sum_congr rfl fun i hi => by rw [hfix i hi, mul_add, mul_add, mul_one],
    Finset.sum_add_distrib, Finset.sum_add_distrib, hswap, hpsum, add_assoc,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i hi => by
      rw [← add_mul, hp1 i hi, one_mul], hψ]
  exact CharTwo.add_self_eq_zero _

/-- The two jumps at the sides of a gap between tetrahedra which take different sides add up to
one. -/
theorem add_crossed : ∀ a b a' b' l B B' p q : ZMod 2, a + b = 1 → a' + b' = 1 → a + a' = 1 →
    B + B' = 0 → p + q = 1 →
    a * (l + B + p) + b * (l + B' + p) +
      (a' * (l + (B + a) + q) + b' * (l + (B' + b) + q)) = 1 := by
  intro a b a' b' l B B' p q h₁ h₂ h₃ h₄ h₅
  have e : ∀ x y : ZMod 2, x + y = 1 → y = x + 1 := by decide
  rw [e _ _ h₁, e _ _ h₂, e _ _ h₃, ← CharTwo.add_eq_zero.1 h₄, e _ _ h₅]
  clear h₁ h₂ h₃ h₄ h₅
  revert a l B p
  decide

open Classical in
/-- When the coorientations disagree at the gaps of a circuit and the region between its sides takes
them from different tetrahedra, exactness of the complex picks one side at every gap. -/
theorem exists_lift_of_separated (hK : K.IsPseudoManifold) (hex : K.IsExact)
    (ht : P.IsCoorientation t) (hR : P.IsReduced) (hz : P.IsMinimalFlow z)
    (hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1)
    {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions)
    (hfr : ∀ F x, P.IsIncidence F x → P.frontier X F x = P.sides z F x)
    (hc : ∀ F g, z F g ≠ 0 → ∀ s ∈ K.tetsAt F, X s g.1 + X s g.2 = 1)
    (hdeg : ∀ g ∈ P.gaps, flowDegree K z g = 0 ∨ flowDegree K z g = 2) :
    ∃ u, P.IsLift z u := by
  have hzf := hz.1
  have hone : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have hfr' : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier X F x = P.sides z F x := fun F x hi _ => hfr F x hi
  have hbd : ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → P.sides z F x = 0 := by
    intro F x _ hb
    simp only [sides, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun g _ => by simp [hzf.1 F g fun h => h.2 hb]
  let n : Finset V → ZMod 2 := fun e =>
    if h : (K.tetsAt e).Nonempty then P.edgeTotal X h.choose e else 0
  have hn : ∀ e ∈ K.edges, ∀ s ∈ K.tetsAt e, n e = P.edgeTotal X s e := by
    intro e he s hs
    have h : (K.tetsAt e).Nonempty := ⟨s, hs⟩
    simp only [n, dif_pos h]
    exact edgeTotal_eq hK hfr' he h.choose_spec hs
  obtain ⟨f, hf⟩ := hex n (fun F hF => by
    obtain ⟨s, hs⟩ := tetsAt_nonempty hF
    obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hs
    rw [Finset.sum_congr rfl fun e he => hn e (K.mem_edges.2 ⟨s, hst,
      (Finset.mem_powersetCard.1 he).1.trans hFs, (Finset.mem_powersetCard.1 he).2⟩) s
      (Finset.mem_filter.2 ⟨hst, (Finset.mem_powersetCard.1 he).1.trans hFs⟩)]
    exact sum_edgeTotal_rim hX hst hF hFs) fun e he hb => by
    obtain ⟨F, hF, hFb⟩ := hb
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hFb.2
    have hs' : s ∈ K.tetsAt F := by simp [hs]
    rw [hn e he s (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs').1,
      (Finset.mem_filter.1 hF).2.trans (Finset.mem_filter.1 hs').2⟩), edgeTotal]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨hxp, hxe⟩ := Finset.mem_filter.1 hx
    have hi := isIncidence_of_mem_trianglesAt hxp (hxe.symm ▸ hF)
    have := hfr F x hi
    rw [frontier_apply hi, hs, Finset.sum_singleton, hbd F x hi hFb] at this
    exact this
  -- the colour of the region and the coorientation agree up to a region
  let low : Finset V × ℤ → ZMod 2 := fun x => if h : x.1.Nonempty then f (x.1.min' h) else 0
  let ρ : Finset V → Finset V × ℤ → ZMod 2 := fun s x =>
    low x + ∑ w ∈ P.pts with w.1 = x.1 ∧ w.2 < x.2, X s w + t x
  let W : Finset V → Finset V × ℤ → ZMod 2 := fun s x => X s x * ρ s x
  have hW : W ∈ P.regions := by
    refine ⟨fun s x h => by simp [W, hX.1 s x h], fun s F x hs hi hFs => ?_⟩
    simp only [W, hX.2 s F x hs hi hFs]
    by_cases h0 : X s x = 0
    · simp [h0]
    rw [hone _ h0, one_mul, one_mul]
    let C := {w ∈ P.ptsIn s | X s w = 1}
    have hC : P.IsClosedIn s C := by
      refine ⟨fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1,
        fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2, fun w hw G hG hGs => ?_⟩
      obtain ⟨hw, hXw⟩ := Finset.mem_filter.1 hw
      have hiw := isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hw).1 hG
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hiw.partner.2.1, hiw.partner.2.2.trans hGs⟩,
        (hX.2 s G w hs hiw hGs).trans hXw⟩
    have hcnt : ∀ (e : Finset V) (Q : Finset V × ℤ → Prop) [DecidablePred Q],
        (({c ∈ C | c.1 = e ∧ Q c}.card : ℕ) : ZMod 2) =
          ∑ w ∈ P.pts with w.1 = e ∧ Q w, X s w := by
      intro e Q _
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Eq.trans (Finset.sum_congr rfl fun w hw => ?_)
        (Finset.sum_subset (f := fun w => X s w) (fun w hw => ?_) fun w hw hn => ?_)
      · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2.symm
      · simp only [C, ptsIn, Finset.mem_filter] at hw ⊢
        exact ⟨hw.1.1.1, hw.2⟩
      · by_contra hne
        simp only [Finset.mem_filter] at hw
        have hw' : w ∈ P.ptsIn s := by_contra fun h => hne (hX.1 s w (Or.inr h))
        exact hn (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hw', hone _ hne⟩, hw.2⟩)
    have hcol : ∀ p q : V, p ∈ s → q ∈ s → p < q →
        vertexColour s C p + f p = vertexColour s C q + f q := by
      intro p q hp hq hpq
      have he : ({p, q} : Finset V) ∈ K.edges :=
        K.mem_edges.2 ⟨s, hs, by simp [Finset.insert_subset_iff, hp, hq], Finset.card_pair hpq.ne⟩
      have hsum := hf _ he
      rw [hn _ he s (Finset.mem_filter.2 ⟨hs, by simp [Finset.insert_subset_iff, hp, hq]⟩),
        Finset.sum_pair hpq.ne] at hsum
      have hcard : (({c ∈ C | c.1 = ({p, q} : Finset V)}.card : ℕ) : ZMod 2) =
          P.edgeTotal X s {p, q} := by
        have := hcnt {p, q} fun _ => True
        simpa [edgeTotal] using this
      have := hC.vertexColour_add hs hp hq hpq
      rw [hcard, hsum] at this
      rw [← this]
      exact (by decide : ∀ a b c : ZMod 2, a + b = a + (b + c) + c) _ _ _
    have hpc : ∀ y, y ∈ P.ptsIn s →
        ∀ m ∈ s, (∀ v ∈ s, m ≤ v) → pointColour s C y =
          low y + (vertexColour s C m + f m) +
            ∑ w ∈ P.pts with w.1 = y.1 ∧ w.2 < y.2, X s w := by
      intro y hy m hm hmin
      obtain ⟨hyp, hys⟩ := Finset.mem_filter.1 hy
      have hne : y.1.Nonempty := Finset.card_pos.1 (by rw [P.card_fst hyp]; norm_num)
      simp only [pointColour, low, dif_pos hne, hcnt y.1 (fun c => c.2 < y.2)]
      congr 1
      rcases (hmin _ (hys (y.1.min'_mem hne))).eq_or_lt with e | e
      · rw [← e]; exact (by decide : ∀ a b : ZMod 2, a = b + (a + b)) _ _
      · rw [hcol m _ hm (hys (y.1.min'_mem hne)) e]
        exact (by decide : ∀ a b : ZMod 2, a = b + (a + b)) _ _
    have hxs : x ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩
    have hys : P.partner F x ∈ P.ptsIn s :=
      Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFs⟩
    have hne : s.Nonempty := Finset.card_pos.1 (by rw [K.card_of_mem s hs]; norm_num)
    have hside := hC.side_partner hs hi hFs (Finset.mem_filter.2 ⟨hxs, hone _ h0⟩)
    rw [hpc x hxs _ (s.min'_mem hne) (fun v hv => s.min'_le v hv),
      hpc _ hys _ (s.min'_mem hne) (fun v hv => s.min'_le v hv)] at hside
    have htx := ht F x hi
    have solve : ∀ l' k' l k c a a' d d' : ZMod 2, l' + c + k' + d' = l + c + k + d + 1 →
        a + d + (a' + d') = 1 → l' + k' + a' = l + k + a := by decide
    exact solve _ _ _ _ _ _ _ _ _ hside htx
  -- on every strip the frontier of that region takes one side
  have hjump : ∀ F g, z F g ≠ 0 → P.frontier W F g.1 + P.frontier W F g.2 = 1 := by
    intro F g hne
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
      sides_eq_of_side ht hR hz hτ hs.1 hne (Or.inl rfl) F, hone _ hne] at h₁
    rw [frontier_apply hi₂, hpair, Finset.sum_pair hsu,
      sides_eq_of_side ht hR hz hτ hs.1 hne (Or.inr rfl) F, hone _ hne] at h₂
    rw [frontier_apply hi₁, frontier_apply hi₂, hpair, Finset.sum_pair hsu, Finset.sum_pair hsu]
    simp only [W, ρ]
    have hlow : low g.2 = low g.1 := by simp only [low, he]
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
    rw [hlow, hbelow s, hbelow u]
    exact add_crossed _ _ _ _ _ _ _ _ _ h₁ h₂ (hc F g hne s hsF) hkappa (hτ F g hne)
  have hcyc := frontier_mem_cycles hW
  have hzero : ∀ F g, g ∈ P.gaps → (∃ G, z G g ≠ 0) → F ∈ K.trianglesAt g.1.1 → z F g = 0 →
      P.frontier W F g.2 = 0 := by
    intro F g hg ⟨G, hG⟩ hF h0
    obtain ⟨-, hp₂, he, -, -⟩ := gap_spec hg
    have hi : P.IsIncidence F g.2 := isIncidence_of_mem_trianglesAt hp₂ (he ▸ hF)
    have hX0 := hfr F g.2 hi
    rw [frontier_apply hi, sides_eq_of_side ht hR hz hτ hg hG (Or.inr rfl) F, h0] at hX0
    rw [frontier_apply hi]
    by_cases hb : K.IsBoundaryTriangle F
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hb.2
      rw [hs, Finset.sum_singleton] at hX0 ⊢
      simp [W, hX0]
    · obtain ⟨s, u, hsu, hpair⟩ := Finset.card_eq_two.1 (hK.card_tetsAt_eq hi.1 hb)
      rw [hpair, Finset.sum_pair hsu] at hX0 ⊢
      have hXeq : X s g.2 = X u g.2 := CharTwo.add_eq_zero.1 hX0
      simp only [W, ρ, hXeq]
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
      (fun H hH hn => hzero H g hg ⟨F, hne⟩ hH (by_contra fun h0 =>
        hn (hset ▸ Finset.mem_filter.2 ⟨hH, h0⟩))), Finset.sum_pair hGF] at hb
    exact CharTwo.add_eq_zero.1 hb
  refine ⟨u, fun F g hne => ?_⟩
  obtain ⟨hs, -⟩ := isStrip_of_ne_zero hzf hne
  have hne' : z F (P.mate F g) ≠ 0 := by rwa [hzf.2.1 F g hs]
  rw [hu F g hne, hu F _ hne']
  unfold mate twist
  split_ifs
  · rw [hcyc.1.2 F g.2 hs.incidence_snd, add_zero]
  · rw [hcyc.1.2 F g.1 hs.2.1]
    exact (by decide : ∀ a b : ZMod 2, a + b = 1 → a = b + 1) _ _ (hjump F g hne)

open Classical in
/-- Every flow of least support of an acyclic connected pattern has a lift. -/
theorem IsMinimalFlow.exists_lift (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (hex : K.IsExact) (hP : P.IsAcyclic) (hR : P.IsReduced)
    (ht : P.IsCoorientation t) (hz : P.IsMinimalFlow z) : ∃ u, P.IsLift z u := by
  have hzf := hz.1
  have hone : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  by_cases hτ : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1
  swap
  · simp only [not_forall] at hτ
    obtain ⟨F₀, g₀, hne₀, h₀⟩ := hτ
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
  have hcyc : P.sides z ∈ P.cycles := by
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
  obtain ⟨X, hX, hXz⟩ := exists_region hP hcyc
  have hfr : ∀ F x, P.IsIncidence F x → P.frontier X F x = P.sides z F x := fun F x _ => by rw [hXz]
  let c : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun g =>
    if h : (K.tetsAt g.1.1).Nonempty then X h.choose g.1 + X h.choose g.2 else 0
  have hc : ∀ g ∈ P.gaps, (∃ G, z G g ≠ 0) → ∀ s ∈ K.tetsAt g.1.1, X s g.1 + X s g.2 = c g := by
    intro g hg ⟨G, hG⟩ s hs
    obtain ⟨hp₁, hp₂, he, -, -⟩ := gap_spec hg
    have h : (K.tetsAt g.1.1).Nonempty := ⟨s, hs⟩
    simp only [c, dif_pos h]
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
  · exact exists_lift_of_separated hK hex ht hR hz hτ hX hfr (fun F g hne s hs =>
      (hc g (isStrip_of_ne_zero hzf hne).1.1 ⟨F, hne⟩ s (hF F g hne s hs)).trans
        (hsep F g hne)) hdeg
  · simp only [not_forall] at hsep
    obtain ⟨F₀, g₀, hne₀, hc₀⟩ := hsep
    refine exists_lift_of hR hz fun _ p hp => sum_twist_eq_zero hK hε ht hR hz hτ hX hfr
      (fun F g hne s hs => CharTwo.add_eq_zero.1 ?_) hdeg hp
    rw [hc g (isStrip_of_ne_zero hzf hne).1.1 ⟨F, hne⟩ s (hF F g hne s hs),
      hz.eq_of_constant (φ := fun _ g => c g) hcmate (fun _ _ _ _ _ _ => rfl) hne hne₀]
    exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ hc₀

end Pattern

end Canon.TetraComplex
