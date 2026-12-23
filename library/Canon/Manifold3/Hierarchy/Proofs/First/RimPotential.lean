/-
Potentials of rims under removal of two points.
-/
import Canon.Manifold3.Hierarchy.Proofs.First.RimDefs
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift

/-!
# Removal keeps rims without potential

In an acyclic pattern on an oriented complex a removable pair of a boundary edge lies on one rim,
and that rim leaves both points into the same triangle: the coorientation makes a colour of the
boundary incidences that alternates along the rims and differs at the two points. So the removal
splits the rim, and labels of the smaller pattern, changed by a left factor on one of the two new
rims, extend to the pattern. Hence a pattern without potential reduces to a connected one with
boundary points and without potential.

## Main results

* `NormalSurfaces.Haken.Hierarchy.hasRimPotential_of_deletePair`
* `NormalSurfaces.Haken.Hierarchy.exists_reduced_not_rimPotential`

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace NormalSurfaces.Haken.Hierarchy

variable {V G : Type*} [LinearOrder V] [Group G] {K : TetraComplex V} {P : K.Pattern}
  {a b : Finset V × ℤ}

/-- What is constant on the arcs in a tetrahedron has one value at the ends of a chain there. -/
private theorem apply_eq_of_boundary {s : Finset V}
    {g : Finset V → Finset V × ℤ → ZMod 2} (hg : g ∈ P.chains)
    (hgs : ∀ F x, ¬ F ⊆ s → g F x = 0)
    (hgb : boundary (K := K) g = Pi.single a 1 + Pi.single b 1) (ha : a ∈ P.pts) (hb : b ∈ P.pts)
    (f : Finset V × ℤ → ZMod 2)
    (hf : ∀ F x, P.IsIncidence F x → F ⊆ s → f (P.partner F x) = f x) : f a = f b := by
  classical
  let z : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if P.IsIncidence F x ∧ F ⊆ s then f x else 0
  have hz : z ∈ P.chains := by
    refine ⟨fun F x h => if_neg fun h' => h h'.1, fun F x h => ?_⟩
    by_cases hFs : F ⊆ s
    · simp [z, h, h.partner, hFs, hf F x h hFs]
    · simp [z, hFs]
  have key : ∀ x ∈ P.pts,
      ∑ F ∈ K.trianglesAt x.1, g F x * z F x = f x * boundary (K := K) g x := by
    intro x hx
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    by_cases hFs : F ⊆ s
    · simp [z, isIncidence_of_mem_trianglesAt hx hF, hFs, mul_comm]
    · simp [hgs F x hFs]
  have h := sum_mul_boundary_eq_zero hg hz
  rw [Finset.sum_congr rfl key, hgb] at h
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', ha, hb, if_true] at h
  exact CharTwo.add_eq_zero.1 h

/-- A coorientation differs at the two points of a removable pair. -/
private theorem coorientation_add (hab : P.IsAdjacent a b) (hrem : P.IsRemovable a b)
    {t : Finset V × ℤ → ZMod 2} (ht : P.IsCoorientation t) : t a + t b = 1 := by
  obtain ⟨s, hs, g, hg, hgs, hgb, -⟩ := hrem
  obtain ⟨hs, has⟩ := Finset.mem_filter.1 hs
  have h := apply_eq_of_boundary hg hgs hgb hab.mem_left hab.mem_right
    (fun x => t x + pointColour s (P.ptsIn s) x) fun F x hi hFs => by
      have h₁ := ht F x hi
      have h₂ := isClosedIn_ptsIn.side_partner hs hi hFs
        (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩)
      exact (by decide : ∀ a d b e p q : ZMod 2, a + d + (b + e) = 1 → q + e = p + d + 1 →
        b + q = a + p) _ _ _ _ _ _ h₁ h₂
  have hside := hab.side_eq has s
  simp only [Pattern.side, ← hab.fst_eq] at hside
  exact (by decide : ∀ f d p q a b : ZMod 2, f + d + q = f + d + p + 1 → a + p = b + q →
    a + b = 1) _ _ _ _ _ _ hside h

/-- The twisted orientation changes between the two boundary triangles at an edge. -/
private theorem sum_sign_eq_one (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) {e : Finset V} (he : e.card = 2) {F₁ F₂ : Finset V} (hne : F₁ ≠ F₂)
    (hB : {F ∈ K.trianglesAt e | (K.tetsAt F).card = 1} = {F₁, F₂}) :
    ∑ s ∈ K.tetsAt F₁, (ε s + faceSign s F₁ + descent F₁ e) +
      ∑ s ∈ K.tetsAt F₂, (ε s + faceSign s F₂ + descent F₂ e) = 1 := by
  classical
  set q : Finset V → ZMod 2 := fun F => ∑ s ∈ K.tetsAt F, (ε s + faceSign s F + descent F e)
  let I := {F ∈ K.trianglesAt e | ¬ (K.tetsAt F).card = 1}
  have hI : ∀ F ∈ I, (K.tetsAt F).card = 2 := fun F hF =>
    hK.card_tetsAt_eq (Finset.mem_filter.1 (Finset.mem_filter.1 hF).1).1
      fun h => (Finset.mem_filter.1 hF).2 h.2
  have hswap : ∀ F s, F ∈ K.trianglesAt e ∧ s ∈ K.tetsAt F ↔
      F ∈ {G ∈ K.trianglesAt e | G ⊆ s} ∧ s ∈ K.tetsAt e := fun F s => by
    simp only [trianglesAt, tetsAt, Finset.mem_filter]
    exact ⟨fun ⟨h, hs, hFs⟩ => ⟨⟨h, hFs⟩, hs, h.2.trans hFs⟩,
      fun ⟨⟨h, hFs⟩, hs, _⟩ => ⟨h, hs, hFs⟩⟩
  have hsum : ∑ F ∈ K.trianglesAt e, q F = ((K.tetsAt e).card : ZMod 2) := by
    rw [Finset.sum_comm' hswap, Finset.cast_card]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨F, G, hFG, hpair⟩ := Finset.card_eq_two.1 (sum_trianglesAt_in hs he)
    have hm : ∀ H ∈ ({F, G} : Finset (Finset V)), e ⊆ H ∧ H ⊆ s ∧ H.card = 3 := fun H hH => by
      obtain ⟨hH, hHs⟩ := Finset.mem_filter.1 (hpair ▸ hH)
      exact ⟨(Finset.mem_filter.1 hH).2, hHs, card_of_mem_triangles (Finset.mem_filter.1 hH).1⟩
    rw [hpair, Finset.sum_pair hFG]
    exact (by decide : ∀ u f d g d' : ZMod 2, f + d + (g + d') = 1 →
      u + f + d + (u + g + d') = 1) _ _ _ _ _ (faceSign_add_descent
        (K.card_of_mem s (Finset.mem_filter.1 hs).1) he (hm F (by simp)) (hm G (by simp)) hFG)
  have hin : ∀ F ∈ I, q F = 1 := fun F hF => by
    obtain ⟨s, t, hst, hpair⟩ := Finset.card_eq_two.1 (hI F hF)
    simp only [q, hpair, Finset.sum_pair hst]
    exact (by decide : ∀ u v d : ZMod 2, u + v = 1 → u + d + (v + d) = 1) _ _ _
      (hε F (Finset.mem_filter.1 (Finset.mem_filter.1 hF).1).1 s (by simp [hpair]) t
        (by simp [hpair]) hst)
  have hsplit : ∀ {M : Type} [AddCommMonoid M] (f : Finset V → M),
      ∑ F ∈ K.trianglesAt e, f F = f F₁ + f F₂ + ∑ F ∈ I, f F := fun f => by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun F => (K.tetsAt F).card = 1), hB,
      Finset.sum_pair hne]
  have hone : ∀ F ∈ ({F₁, F₂} : Finset (Finset V)), (K.tetsAt F).card = 1 := fun F hF =>
    (Finset.mem_filter.1 (hB.symm ▸ hF : F ∈ {G ∈ K.trianglesAt e | (K.tetsAt G).card = 1})).2
  have hcount : (K.tetsAt e).card = I.card + 1 := by
    have h₁ : ∑ F ∈ K.trianglesAt e, (K.tetsAt F).card = 2 * (K.tetsAt e).card := by
      simp only [Finset.card_eq_sum_ones (s := K.tetsAt _)]
      rw [Finset.sum_comm' hswap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs => by
        rw [← Finset.card_eq_sum_ones, sum_trianglesAt_in hs he, mul_one]
    have h₂ := hsplit fun F => (K.tetsAt F).card
    rw [h₁, hone F₁ (by simp), hone F₂ (by simp), Finset.sum_congr rfl hI, Finset.sum_const,
      smul_eq_mul] at h₂
    omega
  rw [hsplit q, Finset.sum_congr rfl hin, ← Finset.cast_card, hcount, Nat.cast_add,
    Nat.cast_one] at hsum
  exact (by decide : ∀ u i : ZMod 2, u + i = i + 1 → u = 1) _ _ hsum

/-- Arcs in the boundary join a removable pair of a boundary edge. -/
private theorem exists_chain_pair (hK : K.IsPseudoManifold) (hP : P.IsAcyclic)
    (hab : P.IsAdjacent a b) (hrem : P.IsRemovable a b) (he : K.IsBoundaryEdge a.1) :
    ∃ c ∈ P.chains, (∀ F x, ¬ K.IsBoundaryTriangle F → c F x = 0) ∧
      boundary (K := K) c = Pi.single a 1 + Pi.single b 1 := by
  classical
  obtain ⟨F₁, hF, hb₁⟩ := he
  obtain ⟨s₀, hs₀, g, hg, hgs, hgb, -⟩ := hrem
  -- arcs in the boundary join the points of one rim
  let r : Finset V × ℤ → Finset V × ℤ → Prop := fun x y =>
    ∃ F, K.IsBoundaryTriangle F ∧ P.IsIncidence F x ∧ P.partner F x = y
  let z : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if P.IsIncidence F x ∧ K.IsBoundaryTriangle F ∧ Relation.EqvGen r a x then 1 else 0
  have hz : z ∈ P.cycles := by
    refine ⟨⟨fun F x h => if_neg fun h' => h h'.1, fun F x hi => ?_⟩,
      LinearMap.mem_ker.2 (funext fun x => ?_)⟩
    · by_cases hb : K.IsBoundaryTriangle F
      · have hr : Relation.EqvGen r x (P.partner F x) := .rel _ _ ⟨F, hb, hi, rfl⟩
        have : Relation.EqvGen r a (P.partner F x) ↔ Relation.EqvGen r a x :=
          ⟨fun h => .trans _ _ _ h (.symm _ _ hr), fun h => .trans _ _ _ h hr⟩
        simp [z, hi, hi.partner, hb, this]
      · simp [z, hb]
    · simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hx : x ∈ P.pts ∧ Relation.EqvGen r a x
      · rw [← hK.even_boundary_trianglesAt (P.card_fst hx.1), ← Finset.sum_boole]
        refine Finset.sum_congr rfl fun F hF => ?_
        simp [z, isIncidence_of_mem_trianglesAt hx.1 hF, hx.2]
      · exact Finset.sum_eq_zero fun F _ => if_neg fun h => hx ⟨h.1.2.1, h.2.2⟩
  obtain ⟨X, hX, hXz⟩ := exists_region hP hz
  have hd : ∀ s ∈ K.tetsAt a.1, X s a + X s b = 0 := by
    intro s hs
    rw [hK.star_connected a.1 (P.mem_edges a hab.mem_left) (fun s => X s a + X s b) (fun F hF u hu
      w hw => ?_) s hs s₀ hs₀]
    · show X s₀ a + X s₀ b = 0
      rw [apply_eq_of_boundary hg hgs hgb hab.mem_left hab.mem_right (X s₀) fun F x hi hFs =>
        hX.2 s₀ F x (Finset.mem_filter.1 hs₀).1 hi hFs]
      exact CharTwo.add_self_eq_zero _
    rcases eq_or_ne u w with rfl | huw
    · rfl
    have hsub : ({u, w} : Finset (Finset V)) ⊆ K.tetsAt F := by
      simp [Finset.insert_subset_iff, hu, hw]
    have hnb : ¬ K.IsBoundaryTriangle F := fun hb => by
      have := Finset.card_le_card hsub
      rw [Finset.card_pair huw, hb.2] at this
      omega
    have hval : ∀ x ∈ P.pts, x.1 = a.1 → X u x + X w x = 0 := fun x hx hxe => by
      have h := congrFun (congrFun hXz F) x
      rw [frontier_apply (isIncidence_of_mem_trianglesAt hx (hxe.symm ▸ hF)),
        ← Finset.eq_of_subset_of_card_le hsub (by
          rw [hK.card_tetsAt_eq (Finset.mem_filter.1 hF).1 hnb, Finset.card_pair huw]),
        Finset.sum_pair huw] at h
      simpa [z, hnb] using h
    exact (by decide : ∀ p q p' q' : ZMod 2, p + p' = 0 → q + q' = 0 → p + q = p' + q') _ _ _ _
      (hval a hab.mem_left rfl) (hval b hab.mem_right hab.fst_eq.symm)
  have hrim : Relation.EqvGen r a b := by
    have hia := isIncidence_of_mem_trianglesAt hab.mem_left hF
    have hib := isIncidence_of_mem_trianglesAt hab.mem_right (hab.fst_eq ▸ hF)
    have h : z F₁ a = z F₁ b := by
      rw [← hXz, frontier_apply hia, frontier_apply hib]
      exact Finset.sum_congr rfl fun s hs => CharTwo.add_eq_zero.1 <| hd s <|
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
          (Finset.mem_filter.1 hF).2.trans (Finset.mem_filter.1 hs).2⟩
    by_contra hno
    simp [z, hia, hb₁, hno, Relation.EqvGen.refl] at h
  -- so a chain in the boundary ends at the two points
  have hchain : ∀ x y, Relation.EqvGen r x y →
      ∃ c ∈ P.chains, (∀ F p, ¬ K.IsBoundaryTriangle F → c F p = 0) ∧
        boundary (K := K) c = Pi.single x 1 + Pi.single y 1 := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨F, hb, hi, rfl⟩ := h
      exact ⟨_, (arcChain_spec hi).1, fun H p hH => if_neg fun hh : H = F ∧ _ => hH (hh.1 ▸ hb),
        (arcChain_spec hi).2⟩
    | refl x =>
      exact ⟨0, zero_mem _, fun _ _ _ => rfl, by
        rw [map_zero]; exact (funext fun p => CharTwo.add_self_eq_zero (R := ZMod 2) _).symm⟩
    | symm x y _ ih =>
      obtain ⟨c, hc, hcb, h⟩ := ih
      exact ⟨c, hc, hcb, h.trans (add_comm _ _)⟩
    | trans x y w _ _ ih ih' =>
      obtain ⟨c, hc, hcb, h⟩ := ih
      obtain ⟨c', hc', hcb', h'⟩ := ih'
      refine ⟨c + c', add_mem hc hc', fun F p hF => by simp [hcb F p hF, hcb' F p hF], ?_⟩
      rw [map_add, h, h']
      ext p
      simp only [Pi.add_apply]
      exact (by decide : ∀ u v w : ZMod 2, u + v + (v + w) = u + w) _ _ _
  exact hchain a b hrim

/-- Signed incidences of a chain in the boundary cancel along its arcs when the colour of the
boundary incidences alternates. -/
private theorem sum_signs_eq_zero {c w : Finset V → Finset V × ℤ → ZMod 2} (hc : c ∈ P.chains)
    (hcb : ∀ F x, ¬ K.IsBoundaryTriangle F → c F x = 0)
    (hw : ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → w F x + w F (P.partner F x) = 1)
    (term : ZMod 2 → ZMod 2 → ℤ) (hzero : ∀ p, term 0 p = 0)
    (hterm : ∀ u p q : ZMod 2, p + q = 1 → term u p + term u q = 0) :
    ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, term (c F x) (w F x) = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun q _ => (⟨P.partner q.2 q.1, q.2⟩ :
    (_ : Finset V × ℤ) × Finset V)) ?_ ?_ ?_ ?_
  · rintro ⟨x, F⟩ hq
    rw [Finset.mem_sigma] at hq
    have hi := isIncidence_of_mem_trianglesAt hq.1 hq.2
    show term (c F x) _ + term (c F (P.partner F x)) _ = 0
    by_cases hb : K.IsBoundaryTriangle F
    · rw [hc.2 F x hi]
      exact hterm _ _ _ (hw F x hi hb)
    · simp [hzero, hcb F x hb, hcb F (P.partner F x) hb]
  · rintro ⟨x, F⟩ hq -
    rw [Finset.mem_sigma] at hq
    simp [(isIncidence_of_mem_trianglesAt hq.1 hq.2).partner_ne]
  · rintro ⟨x, F⟩ hq
    rw [Finset.mem_sigma] at hq ⊢
    have hi := (isIncidence_of_mem_trianglesAt hq.1 hq.2).partner
    exact ⟨hi.2.1, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩⟩
  · rintro ⟨x, F⟩ hq
    rw [Finset.mem_sigma] at hq
    simp [(isIncidence_of_mem_trianglesAt hq.1 hq.2).partner_partner]

/-- **The rim of one point of a removable pair meets the other from the same side**: arcs in the
boundary join the two, and leave both into the same triangle. -/
private theorem exists_rimChain (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε)
    (hdeg : ∀ e : Finset V, e.card = 2 → K.IsBoundaryEdge e →
      {F ∈ K.trianglesAt e | (K.tetsAt F).card = 1}.card = 2)
    (hP : P.IsAcyclic) (hab : P.IsAdjacent a b) (hrem : P.IsRemovable a b)
    (he : K.IsBoundaryEdge a.1) :
    ∃ c ∈ P.chains, (∀ F x, ¬ K.IsBoundaryTriangle F → c F x = 0) ∧
      boundary (K := K) c = Pi.single a 1 + Pi.single b 1 ∧ ∀ F, c F a = c F b := by
  classical
  obtain ⟨t, ht⟩ := exists_coorientation hP
  have htab := coorientation_add hab hrem ht
  obtain ⟨c, hc, hcb, hbd⟩ := exists_chain_pair hK hP hab hrem he
  refine ⟨c, hc, hcb, hbd, ?_⟩
  obtain ⟨F₁, F₂, hne, hB⟩ := Finset.card_eq_two.1 (hdeg a.1 (P.card_fst hab.mem_left) he)
  have hmem : ∀ {F}, F ∈ ({F₁, F₂} : Finset (Finset V)) ↔
      F ∈ K.trianglesAt a.1 ∧ (K.tetsAt F).card = 1 := fun {F} => by
    rw [← hB, Finset.mem_filter]
  -- the colour of the boundary incidences
  let w : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    t x + ∑ s ∈ K.tetsAt F, (ε s + faceSign s F + descent F x.1)
  let term : ZMod 2 → ZMod 2 → ℤ := fun u v => if u = 0 then 0 else if v = 0 then 1 else -1
  have hpts : ∀ x ∈ P.pts, ∀ G₁ G₂, G₁ ≠ G₂ →
      {F ∈ K.trianglesAt x.1 | (K.tetsAt F).card = 1} = {G₁, G₂} →
      w G₁ x + w G₂ x = 1 ∧ c G₁ x + c G₂ x = boundary (K := K) c x ∧
        ∑ F ∈ K.trianglesAt x.1, term (c F x) (w F x) =
          term (c G₁ x) (w G₁ x) + term (c G₂ x) (w G₂ x) := by
    intro x hx G₁ G₂ hG hBx
    have hzero : ∀ F ∈ K.trianglesAt x.1, F ∉ ({G₁, G₂} : Finset (Finset V)) → c F x = 0 :=
      fun F hF hF' => hcb F x fun hb => hF' (hBx ▸ Finset.mem_filter.2 ⟨hF, hb.2⟩)
    have hsub : ({G₁, G₂} : Finset (Finset V)) ⊆ K.trianglesAt x.1 := hBx ▸ Finset.filter_subset _ _
    refine ⟨(by decide : ∀ u p q : ZMod 2, p + q = 1 → u + p + (u + q) = 1) _ _ _
      (sum_sign_eq_one hK hε (P.card_fst hx) hG hBx), ?_, ?_⟩
    · simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hG]
    · rw [← Finset.sum_subset hsub fun F hF hF' => by simp [term, hzero F hF hF'],
        Finset.sum_pair hG]
  have harc : ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F →
      w F x + w F (P.partner F x) = 1 := fun F x hi hb => by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hb.2
    simp only [w, hs, Finset.sum_singleton]
    exact (by decide : ∀ a d b e u : ZMod 2, a + d + (b + e) = 1 →
      a + (u + d) + (b + (u + e)) = 1) _ _ _ _ _ (ht F x hi)
  have hD := sum_signs_eq_zero hc hcb harc term (fun _ => rfl) (by decide)
  rw [Finset.sum_eq_add a b hab.ne (fun x hx hxab => ?_) (fun h => (h hab.mem_left).elim)
    (fun h => (h hab.mem_right).elim)] at hD
  swap
  · by_cases hxe : K.IsBoundaryEdge x.1
    · obtain ⟨G₁, G₂, hG, hBx⟩ := Finset.card_eq_two.1 (hdeg x.1 (P.card_fst hx) hxe)
      obtain ⟨hw, hs, hsum⟩ := hpts x hx G₁ G₂ hG hBx
      rw [hbd] at hs
      simp only [Pi.add_apply, Pi.single_eq_of_ne hxab.1, Pi.single_eq_of_ne hxab.2,
        add_zero] at hs
      rw [hsum]
      exact (by decide : ∀ u v p q : ZMod 2, u + v = 0 → p + q = 1 → term u p + term v q = 0)
        _ _ _ _ hs hw
    · refine Finset.sum_eq_zero fun F hF => ?_
      simp [term, hcb F x fun hb => hxe ⟨F, hF, hb⟩]
  obtain ⟨hwa, hsa, hsuma⟩ := hpts a hab.mem_left F₁ F₂ hne hB
  obtain ⟨-, hsb, hsumb⟩ := hpts b hab.mem_right F₁ F₂ hne (hab.fst_eq ▸ hB)
  rw [hsuma, hsumb] at hD
  rw [hbd] at hsa hsb
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab.ne,
    Pi.single_eq_of_ne hab.ne.symm, add_zero, zero_add] at hsa hsb
  have hwb : ∀ F, w F b = w F a + 1 := fun F => by
    simp only [w, ← hab.fst_eq]
    exact (by decide : ∀ p q u : ZMod 2, p + q = 1 → q + u = p + u + 1) _ _ _ htab
  rw [hwb, hwb] at hD
  have hsame : c F₁ a = c F₁ b ∧ c F₂ a = c F₂ b :=
    (by decide : ∀ u v u' v' p q : ZMod 2, u + v = 1 → u' + v' = 1 → p + q = 1 →
      term u p + term v q + (term u' (p + 1) + term v' (q + 1)) = 0 → u = u' ∧ v = v')
      _ _ _ _ _ _ hsa hsb hwa hD
  intro F
  by_cases hF : F ∈ ({F₁, F₂} : Finset (Finset V))
  · rcases Finset.mem_insert.1 hF with rfl | hF
    · exact hsame.1
    · rw [Finset.mem_singleton.1 hF]
      exact hsame.2
  · by_cases hb : K.IsBoundaryTriangle F
    · have hFe : ¬ a.1 ⊆ F := fun h => hF (hmem.2 ⟨Finset.mem_filter.2 ⟨hb.1, h⟩, hb.2⟩)
      rw [hc.1 F a fun hi => hFe hi.2.2, hc.1 F b fun hi => hFe (hab.fst_eq ▸ hi.2.2)]
    · rw [hcb F a hb, hcb F b hb]

/-- Away from the boundary a removal keeps the rims. -/
private theorem hasRimPotential_of_interior {u : Finset V → Finset V → G}
    {W : Finset V → Finset V × ℤ → G} (hab : P.IsAdjacent a b) (he : ¬ K.IsBoundaryEdge a.1)
    (hW : ∀ F x, K.IsBoundaryTriangle F → (deletePair hab).IsIncidence F x →
      W F ((deletePair hab).partner F x) = W F x)
    (hWc : ∀ F F' x, K.IsBoundaryTriangle F → K.IsBoundaryTriangle F' → F ≠ F' →
      (deletePair hab).IsIncidence F x → (deletePair hab).IsIncidence F' x →
        W F' x = W F x * u F F') : HasRimPotential P u := by
  have hout : ∀ {F x}, K.IsBoundaryTriangle F → P.IsIncidence F x → x ≠ a ∧ x ≠ b :=
    fun {F x} hb hi =>
      ⟨fun e => he ⟨F, Finset.mem_filter.2 ⟨hi.1, e ▸ hi.2.2⟩, hb⟩, fun e => he ⟨F,
        Finset.mem_filter.2 ⟨hi.1, hab.fst_eq.symm ▸ e ▸ hi.2.2⟩, hb⟩⟩
  refine ⟨W, fun F x hb hi => ?_, fun F F' x hb hb' hne hi hi' => hWc F F' x hb hb' hne
    ((isIncidence_deletePair hab).2 ⟨hi, hout hb hi⟩)
    ((isIncidence_deletePair hab).2 ⟨hi', hout hb' hi'⟩)⟩
  have := hW F x hb ((isIncidence_deletePair hab).2 ⟨hi, hout hb hi⟩)
  rwa [show (deletePair hab).partner F x = P.partner F x by
    simp [deletePair, deletePartner, (hout hb hi.partner).1, (hout hb hi.partner).2]] at this

/-- Labels of the smaller pattern extend by values at the removed points that fit them. -/
private theorem hasRimPotential_of_extension {u : Finset V → Finset V → G}
    {S : Finset V → Finset V × ℤ → G} {A : Finset V → G} (hab : P.IsAdjacent a b)
    (hS : ∀ F x, K.IsBoundaryTriangle F → (deletePair hab).IsIncidence F x →
      S F ((deletePair hab).partner F x) = S F x)
    (hSc : ∀ F F' x, K.IsBoundaryTriangle F → K.IsBoundaryTriangle F' → F ≠ F' →
      (deletePair hab).IsIncidence F x → (deletePair hab).IsIncidence F' x →
        S F' x = S F x * u F F')
    (hA : ∀ F F', K.IsBoundaryTriangle F → K.IsBoundaryTriangle F' → F ≠ F' →
      P.IsIncidence F a → P.IsIncidence F' a → A F' = A F * u F F')
    (hmain : ∀ F, K.IsBoundaryTriangle F → P.IsIncidence F a → P.partner F a ≠ b →
      A F = S F (P.partner F a) ∧ S F (P.partner F b) = S F (P.partner F a)) :
    HasRimPotential P u := by
  classical
  let U : Finset V → Finset V × ℤ → G := fun F x => if x = a ∨ x = b then A F else S F x
  refine ⟨U, fun F x hb hi => ?_, fun F F' x hb hb' hne' hi hi' => ?_⟩
  · have hat : x = a ∨ x = b ∨ P.partner F x = a ∨ P.partner F x = b →
        P.IsIncidence F a ∧ P.IsIncidence F b := by
      rintro (e | e | e | e)
      · exact ⟨e ▸ hi, hi.1, hab.mem_right, hab.fst_eq ▸ e ▸ hi.2.2⟩
      · exact ⟨⟨hi.1, hab.mem_left, hab.fst_eq.symm ▸ e ▸ hi.2.2⟩, e ▸ hi⟩
      · exact ⟨e ▸ hi.partner, hi.1, hab.mem_right, hab.fst_eq ▸ e ▸ hi.partner.2.2⟩
      · exact ⟨⟨hi.1, hab.mem_left, hab.fst_eq.symm ▸ e ▸ hi.partner.2.2⟩, e ▸ hi.partner⟩
    by_cases hall : x = a ∨ x = b ∨ P.partner F x = a ∨ P.partner F x = b
    swap
    · simp only [not_or] at hall
      have hi' := (isIncidence_deletePair hab).2 ⟨hi, hall.1, hall.2.1⟩
      have := hS F x hb hi'
      simp only [deletePair, deletePartner, if_neg hall.2.2.1, if_neg hall.2.2.2] at this
      simp only [U, hall, or_self, if_false]
      exact this
    obtain ⟨hia, hib⟩ := hat hall
    by_cases hpb : P.partner F a = b
    · have hba : P.partner F b = a := hpb ▸ hia.partner_partner
      rcases hall with e | e | e | e
      · subst e; simp [U, hpb]
      · subst e; simp [U, hba]
      · obtain rfl : x = b := by rw [← hi.partner_partner, e, hpb]
        simp [U, e]
      · obtain rfl : x = a := by rw [← hi.partner_partner, e, hba]
        simp [U, e]
    · obtain ⟨m₁, m₂⟩ := hmain F hb hia hpb
      have hpba : P.partner F b ≠ a := fun e => hpb (by rw [← e, hib.partner_partner])
      rcases hall with e | e | e | e
      · subst e; simp [U, hia.partner_ne, hpb, m₁]
      · subst e; simp [U, hib.partner_ne, hpba, m₁, m₂]
      · obtain rfl : P.partner F a = x := e ▸ hi.partner_partner
        simp [U, e, hia.partner_ne, hpb, m₁]
      · obtain rfl : P.partner F b = x := e ▸ hi.partner_partner
        simp [U, e, hib.partner_ne, hpba, m₁, m₂]
  · by_cases hx : x = a ∨ x = b
    · have hinc : ∀ {H}, P.IsIncidence H x → P.IsIncidence H a := fun {H} h => by
        rcases hx with rfl | rfl
        exacts [h, ⟨h.1, hab.mem_left, hab.fst_eq.symm ▸ h.2.2⟩]
      simp only [U, if_pos hx]
      exact hA F F' hb hb' hne' (hinc hi) (hinc hi')
    · simp only [U, if_neg hx]
      rw [not_or] at hx
      exact hSc F F' x hb hb' hne' ((isIncidence_deletePair hab).2 ⟨hi, hx⟩)
        ((isIncidence_deletePair hab).2 ⟨hi', hx⟩)

/-- A potential of the pattern with the pair removed gives one of the pattern. -/
theorem hasRimPotential_of_deletePair (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε)
    (hdeg : ∀ e : Finset V, e.card = 2 → K.IsBoundaryEdge e →
      {F ∈ K.trianglesAt e | (K.tetsAt F).card = 1}.card = 2)
    {u : Finset V → Finset V → G} (hu : ∀ F F', u F F' * u F' F = 1)
    (hP : P.IsAcyclic) (hab : P.IsAdjacent a b) (hrem : P.IsRemovable a b)
    (h : HasRimPotential (Pattern.deletePair hab) u) : HasRimPotential P u := by
  classical
  obtain ⟨W, hW, hWc⟩ := h
  by_cases he : K.IsBoundaryEdge a.1
  swap
  · exact hasRimPotential_of_interior hab he hW hWc
  obtain ⟨c, hc, hcb, hbd, hd⟩ := exists_rimChain hK hε hdeg hP hab hrem he
  obtain ⟨F₁, F₂, hne, hB, hc₁, hc₂⟩ : ∃ F₁ F₂, F₁ ≠ F₂ ∧
      {F ∈ K.trianglesAt a.1 | (K.tetsAt F).card = 1} = {F₁, F₂} ∧
        c F₁ a = 0 ∧ c F₂ a = 1 := by
    obtain ⟨F₁, F₂, hne, hB⟩ := Finset.card_eq_two.1 (hdeg a.1 (P.card_fst hab.mem_left) he)
    have h := congrFun hbd a
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.ne, add_zero] at h
    rw [← Finset.sum_subset (hB ▸ Finset.filter_subset _ _ :
        ({F₁, F₂} : Finset (Finset V)) ⊆ K.trianglesAt a.1) fun F hF hF' =>
          hcb F a fun hb => hF' (hB ▸ Finset.mem_filter.2 ⟨hF, hb.2⟩), Finset.sum_pair hne] at h
    rcases (by decide : ∀ p q : ZMod 2, p + q = 1 → (p = 0 ∧ q = 1) ∨ (q = 0 ∧ p = 1)) _ _ h
      with h | h
    · exact ⟨F₁, F₂, hne, hB, h⟩
    · exact ⟨F₂, F₁, hne.symm, by rw [hB, Finset.pair_comm], h⟩
  have hmem : ∀ {F}, F ∈ ({F₁, F₂} : Finset (Finset V)) ↔
      F ∈ K.trianglesAt a.1 ∧ (K.tetsAt F).card = 1 := fun {F} => by
    rw [← hB, Finset.mem_filter]
  have hi₁ := isIncidence_of_mem_trianglesAt hab.mem_left (hmem.1 (by simp : F₁ ∈ {F₁, F₂})).1
  have hi₂ := isIncidence_of_mem_trianglesAt hab.mem_left (hmem.1 (by simp : F₂ ∈ {F₁, F₂})).1
  -- the smaller pattern with the labels of one new rim shifted
  let k : G := W F₁ (P.partner F₁ a) * u F₁ F₂ * (W F₂ (P.partner F₂ a))⁻¹
  let S : Finset V → Finset V × ℤ → G := fun F x => (if c F x = 0 then 1 else k) * W F x
  have hS : ∀ F x, K.IsBoundaryTriangle F → (deletePair hab).IsIncidence F x →
      S F ((deletePair hab).partner F x) = S F x := fun F x hb hi => by
    obtain ⟨hr, -⟩ := restrict_spec hab hc hd
    have h := hr.2 F x hi
    simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, if_pos hi, if_pos hi.partner] at h
    simp only [S, h, hW F x hb hi]
  have hSc : ∀ F F' x, K.IsBoundaryTriangle F → K.IsBoundaryTriangle F' → F ≠ F' →
      (deletePair hab).IsIncidence F x → (deletePair hab).IsIncidence F' x →
      S F' x = S F x * u F F' := fun F F' x hb hb' hne hi hi' => by
    obtain ⟨hiP, hxa, hxb⟩ := (isIncidence_deletePair hab).1 hi
    have h := congrFun hbd x
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Pi.single_eq_of_ne hxa, Pi.single_eq_of_ne hxb, add_zero] at h
    have hsub : ({F, F'} : Finset (Finset V)) =
        {H ∈ K.trianglesAt x.1 | (K.tetsAt H).card = 1} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter,
          trianglesAt]
        exact ⟨⟨⟨hi.1, hi.2.2⟩, hb.2⟩, ⟨hi'.1, hi'.2.2⟩, hb'.2⟩
      · rw [hdeg x.1 (P.card_fst hiP.2.1) ⟨F, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hb⟩,
          Finset.card_pair hne]
    rw [← Finset.sum_subset (hsub ▸ Finset.filter_subset _ _ :
        ({F, F'} : Finset (Finset V)) ⊆ K.trianglesAt x.1) fun H hH hH' =>
          hcb H x fun hb => hH' (hsub ▸ Finset.mem_filter.2 ⟨hH, hb.2⟩),
      Finset.sum_pair hne, CharTwo.add_eq_zero] at h
    simp only [S, h, hWc F F' x hb hb' hne hi hi', mul_assoc]
  -- the labels at the removed points
  let A₁ : G := if P.partner F₁ a = b then S F₂ (P.partner F₂ a) * u F₂ F₁
    else S F₁ (P.partner F₁ a)
  let A : Finset V → G := fun F => if F = F₁ then A₁ else A₁ * u F₁ F₂
  have hA₂ : P.partner F₂ a ≠ b → A₁ * u F₁ F₂ = S F₂ (P.partner F₂ a) := fun _ => by
    by_cases h₁ : P.partner F₁ a = b
    · simp only [A₁, if_pos h₁]
      rw [mul_assoc, hu, mul_one]
    · simp only [A₁, if_neg h₁, S, hc.2 F₁ a hi₁, hc.2 F₂ a hi₂, hc₁, hc₂, if_true,
        if_neg (one_ne_zero : (1 : ZMod 2) ≠ 0), one_mul, k, inv_mul_cancel_right]
  have hcase : ∀ {F}, K.IsBoundaryTriangle F → P.IsIncidence F a → F = F₁ ∨ F = F₂ :=
    fun {F} hb hi => by
      simpa using hmem.2 ⟨Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hb.2⟩
  have hmain : ∀ F, K.IsBoundaryTriangle F → P.IsIncidence F a → P.partner F a ≠ b →
      A F = S F (P.partner F a) ∧ S F (P.partner F b) = S F (P.partner F a) := by
    intro F hb hi hpb
    refine ⟨?_, ?_⟩
    · rcases hcase hb hi with rfl | rfl
      · simp only [A, if_true, A₁, if_neg hpb]
      · simp only [A, if_neg hne.symm]
        exact hA₂ hpb
    · have := hS F (P.partner F a) hb
        ((isIncidence_deletePair hab).2 ⟨hi.partner, hi.partner_ne, hpb⟩)
      simpa [deletePair, deletePartner, hi.partner_partner] using this
  refine hasRimPotential_of_extension hab hS hSc
    (fun F F' hb hb' hne' hi hi' => ?_) hmain
  simp only [A]
  rcases hcase hb hi with rfl | rfl <;> rcases hcase hb' hi' with rfl | rfl
  · exact absurd rfl hne'
  · rw [if_neg hne'.symm, if_pos rfl]
  · rw [if_pos rfl, if_neg hne', mul_assoc, hu, mul_one]
  · exact absurd rfl hne'

/-- **A pattern without potential reduces to a connected one without potential.** -/
theorem exists_reduced_not_rimPotential (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε)
    (hdeg : ∀ e : Finset V, e.card = 2 → K.IsBoundaryEdge e →
      {F ∈ K.trianglesAt e | (K.tetsAt F).card = 1}.card = 2)
    {u : Finset V → Finset V → G} (hu : ∀ F F', u F F' * u F' F = 1)
    (hP : P.IsAcyclic) (hno : ¬ HasRimPotential P u) :
    ∃ Q : K.Pattern, Q.IsReduced ∧ Q.IsAcyclic ∧ Q.IsConnected ∧
      (∃ F x, Q.IsIncidence F x ∧ K.IsBoundaryTriangle F) ∧ ¬ HasRimPotential Q u := by
  classical
  induction hn : P.weight using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hred : P.IsReduced
    swap
    · obtain ⟨a, b, hab, hrem⟩ := exists_isRemovable hred
      have hw := weight_deletePair hab
      exact ih (deletePair hab).weight (by omega) (isAcyclic_deletePair hK hP hab hrem)
        (fun h => hno (hasRimPotential_of_deletePair hK hε hdeg hu hP hab hrem h)) rfl
    -- one component
    let r : Finset V × ℤ → Finset V × ℤ → Prop := fun x y =>
      ∃ F, P.IsIncidence F x ∧ P.partner F x = y
    let part : Finset V × ℤ → Finset (Finset V × ℤ) := fun x =>
      {y ∈ P.pts | Relation.EqvGen r x y}
    have hcl : ∀ p F x, P.IsIncidence F x → x ∈ part p → P.partner F x ∈ part p :=
      fun p F x hi hx => Finset.mem_filter.2 ⟨hi.partner.2.1,
        .trans _ _ _ (Finset.mem_filter.1 hx).2 (.rel _ _ ⟨F, hi, rfl⟩)⟩
    let Q := fun p => P.ofClosed (part p) (Finset.filter_subset _ _) (hcl p)
    obtain ⟨p, hp, hQ⟩ : ∃ p ∈ P.pts, ¬ HasRimPotential (Q p) u := by
      by_contra! hall
      choose W hW hWc using hall
      let W' : Finset (Finset V × ℤ) → Finset V → Finset V × ℤ → G := fun S F y =>
        if h : ∃ p, ∃ _ : p ∈ P.pts, part p = S then W h.choose h.choose_spec.choose F y else 1
      refine hno ⟨fun F x => W' (part x) F x, fun F x hb hi => ?_,
        fun F F' x hb hb' hne hi hi' => ?_⟩
      · have hr : Relation.EqvGen r x (P.partner F x) := .rel _ _ ⟨F, hi, rfl⟩
        have hpart : part (P.partner F x) = part x := Finset.filter_congr fun y _ =>
          ⟨fun h => .trans _ _ _ hr h, fun h => .trans _ _ _ (.symm _ _ hr) h⟩
        have h : ∃ p, ∃ _ : p ∈ P.pts, part p = part x := ⟨x, hi.2.1, rfl⟩
        have hx : x ∈ part h.choose := h.choose_spec.choose_spec.symm ▸
          Finset.mem_filter.2 ⟨hi.2.1, .refl x⟩
        simp only [hpart, W', dif_pos h]
        exact hW _ _ F x hb ⟨hi.1, hx, hi.2.2⟩
      · have h : ∃ p, ∃ _ : p ∈ P.pts, part p = part x := ⟨x, hi.2.1, rfl⟩
        have hx : x ∈ part h.choose := h.choose_spec.choose_spec.symm ▸
          Finset.mem_filter.2 ⟨hi.2.1, .refl x⟩
        simp only [W', dif_pos h]
        exact hWc _ _ F F' x hb hb' hne ⟨hi.1, hx, hi.2.2⟩ ⟨hi'.1, hx, hi'.2.2⟩
    have hmemp : p ∈ part p := Finset.mem_filter.2 ⟨hp, .refl p⟩
    refine ⟨Q p, hred.ofClosed, hP.ofClosed, ⟨⟨p, hmemp⟩, fun f hf => ?_⟩, ?_, hQ⟩
    · suffices h : ∀ y ∈ part p, f y = f p from fun x hx y hy => (h x hx).trans (h y hy).symm
      intro y hy
      obtain ⟨hyP, hpy⟩ := Finset.mem_filter.1 hy
      have : ∀ v w, Relation.EqvGen r v w → ((v ∈ part p ↔ w ∈ part p) ∧
          (v ∈ part p → f v = f w)) := by
        intro v w h
        induction h with
        | rel v w h =>
          obtain ⟨F, hi, rfl⟩ := h
          refine ⟨⟨hcl p F v hi, fun hw => ?_⟩,
            fun hv => (hf F v ⟨hi.1, hv, hi.2.2⟩).symm⟩
          simpa [hi.partner_partner] using hcl p F _ hi.partner hw
        | refl v => exact ⟨Iff.rfl, fun _ => rfl⟩
        | symm v w _ ih => exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.2 hw)).symm⟩
        | trans v w o _ _ h h' =>
          exact ⟨h.1.trans h'.1, fun hv => (h.2 hv).trans (h'.2 (h.1.1 hv))⟩
      exact ((this p y hpy).2 hmemp).symm
    · by_contra hnone
      exact hQ ⟨fun _ _ => 1, fun F x hb hi => rfl,
        fun F F' x hb _ _ hi _ => absurd ⟨F, x, hi, hb⟩ hnone⟩

end NormalSurfaces.Haken.Hierarchy
