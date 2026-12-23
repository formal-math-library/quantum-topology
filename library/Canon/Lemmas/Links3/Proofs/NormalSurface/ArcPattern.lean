import Canon.Bridge.Proofs.Export.Knot.ArcPatterns

/-!
# Patterns on a complex of tetrahedra are arc patterns

`Canon.TetraComplex.Pattern` gives a pattern of arcs on the triangles of a finite set of
tetrahedra, `Export.ArcPattern` one on the triangles of a simplicial complex. The tetrahedra
generate a simplicial complex, and the patterns on the first are those on the second, with the same
points and the same arcs. The only difference is that the other end of an arc is prescribed off the
rims in the second and free in the first, so patterns are compared up to those values. The
correspondence keeps numbers of points, reduced patterns and acyclic ones.

## Main results

* `Published3.Links.TetraPattern.patternEquiv`: the correspondence, a bijection.
* `Published3.Links.TetraPattern.agreement`: it keeps points, arcs and the derived notions.
-/

open Finset Export

namespace Published3.Links.TetraPattern

/-- Two ways to say that the pairs of an involution do not interleave along a line: a pair that
starts between the ends of another ends there, and the ends of any two different pairs are in order
an even number of times. -/
theorem noncrossing_iff {α β : Type*} [LinearOrder β] {S : Set α} {k : α → β} (hk : S.InjOn k)
    {p : α → α} (hp : ∀ x ∈ S, p x ∈ S) (hpp : ∀ x ∈ S, p (p x) = x) :
    (∀ x ∈ S, ∀ z ∈ S, k x < k z → k z < k (p x) → k x < k (p z) ∧ k (p z) < k (p x)) ↔
      ∀ x ∈ S, ∀ z ∈ S, z ≠ x → z ≠ p x → ((if k x < k z then 1 else 0) +
        (if k (p x) < k z then 1 else 0) + (if k x < k (p z) then 1 else 0) +
          (if k (p x) < k (p z) then 1 else 0) : ZMod 2) = 0 := by
  have key : ∀ x ∈ S, ∀ z ∈ S, z ≠ x → z ≠ p x → _ := fun x hx z hz hzx hzp =>
    ArcPattern.crossing_iff (hk.ne hz hx hzx) (hk.ne hz (hp x hx) hzp)
      (hk.ne (hp z hz) hx fun h => hzp (by rw [← h, hpp z hz]))
      (hk.ne (hp z hz) (hp x hx) fun h => hzx (by rw [← hpp z hz, h, hpp x hx]))
  constructor
  · intro h x hx z hz hzx hzp
    have inside : ∀ w ∈ S, k x < k w ∧ k w < k (p x) ∨ k (p x) < k w ∧ k w < k x →
        k x < k (p w) ∧ k (p w) < k (p x) ∨ k (p x) < k (p w) ∧ k (p w) < k x := by
      rintro w hw (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact Or.inl (h x hx w hw h₁ h₂)
      · have := h (p x) (hp x hx) w hw h₁
        rw [hpp x hx] at this
        exact Or.inr (this h₂)
    exact (key x hx z hz hzx hzp).2
      ⟨inside z hz, fun h' => by simpa only [hpp z hz] using inside (p z) (hp z hz) h'⟩
  · intro h x hx z hz h₁ h₂
    have hzx : z ≠ x := fun e => lt_irrefl _ (e ▸ h₁)
    have hzp : z ≠ p x := fun e => lt_irrefl _ (e ▸ h₂)
    exact (((key x hx z hz hzx hzp).1 (h x hx z hz hzx hzp)).1 (Or.inl ⟨h₁, h₂⟩)).resolve_right
      fun hh => lt_asymm (h₁.trans h₂) (hh.1.trans hh.2)

variable {V : Type*}

/-- The simplicial complex that a complex of tetrahedra generates: all non-empty sets of vertices
of its tetrahedra. -/
def tetraFaces (K : Canon.TetraComplex V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ K.tets, s ⊆ t}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht, hst⟩ =>
    ⟨hs, fun _ hu hne => ⟨hne, t, ht, hu.trans hst⟩⟩

/-- The faces of a given positive size lie in the tetrahedra. -/
theorem mem_tetraFaces_iff {K : Canon.TetraComplex V} {n : ℕ} (hn : 0 < n) {s : Finset V} :
    s ∈ (tetraFaces K).faces ∧ s.card = n ↔ ∃ t ∈ K.tets, s ⊆ t ∧ s.card = n :=
  ⟨fun ⟨⟨_, t, ht, hst⟩, hs⟩ => ⟨t, ht, hst, hs⟩,
    fun ⟨t, ht, hst, hs⟩ => ⟨⟨card_pos.1 (hs ▸ hn), t, ht, hst⟩, hs⟩⟩

/-- The faces with four vertices are the given tetrahedra. -/
theorem mem_tets_iff {K : Canon.TetraComplex V} {s : Finset V} :
    s ∈ (tetraFaces K).faces ∧ s.card = 4 ↔ s ∈ K.tets := by
  rw [mem_tetraFaces_iff (by norm_num)]
  refine ⟨fun ⟨t, ht, hst, hs⟩ => ?_, fun h => ⟨s, h, Subset.refl s, K.card_of_mem s h⟩⟩
  rwa [eq_of_subset_of_card_le hst (by rw [hs, K.card_of_mem t ht])]

variable [LinearOrder V] {K : Canon.TetraComplex V}

/-- The faces with three vertices are the triangles. -/
theorem mem_triangles_iff {F : Finset V} :
    F ∈ (tetraFaces K).faces ∧ F.card = 3 ↔ F ∈ K.triangles := by
  rw [K.mem_triangles, mem_tetraFaces_iff (by norm_num)]

/-- The faces with two vertices are the edges. -/
theorem mem_edges_iff {e : Finset V} :
    e ∈ (tetraFaces K).faces ∧ e.card = 2 ↔ e ∈ K.edges := by
  rw [K.mem_edges, mem_tetraFaces_iff (by norm_num)]

/-- The points on the rim of a triangle of the complex. -/
theorem isRimPoint_iff {S : Finset (Finset V × ℤ)} {F : Finset V} {x : Finset V × ℤ} :
    IsRimPoint (tetraFaces K) S F x ↔ F ∈ K.triangles ∧ x ∈ S ∧ x.1 ⊆ F := by
  rw [IsRimPoint, ← and_assoc, mem_triangles_iff]

/-- On the rim of a triangle of the complex the two ways to place points agree and tell the points
apart. -/
theorem rimPlace_rimKey {S : Finset (Finset V × ℤ)} (hS : ∀ x ∈ S, x.1 ∈ K.edges)
    (F : Finset V) : (∀ x, IsRimPoint (tetraFaces K) S F x →
      rimPlace F x = Canon.TetraComplex.rimKey F x) ∧
      Set.InjOn (rimPlace F) {x | IsRimPoint (tetraFaces K) S F x} := by
  have h2 : ∀ {x}, IsRimPoint (tetraFaces K) S F x → x.1.card = 2 := fun h =>
    (mem_edges_iff.2 (hS _ h.2.2.1)).2
  have h1 : ∀ x, IsRimPoint (tetraFaces K) S F x →
      rimPlace F x = Canon.TetraComplex.rimKey F x := fun x h =>
    rimPlace_eq_rimKey h.2.1 h.2.2.2 (h2 h)
  refine ⟨h1, fun x hx z hz h => ?_⟩
  rw [h1 x hx, h1 z hz] at h
  exact Canon.TetraComplex.rimKey_inj hx.2.1 hx.2.2.2 (h2 hx) hz.2.2.2 (h2 hz) h

open Classical in
/-- The arc pattern with the points and the arcs of a pattern. -/
noncomputable def toArcPattern (P : K.Pattern) : ArcPattern (tetraFaces K) :=
  have hi : ∀ {F x}, IsRimPoint (tetraFaces K) P.pts F x → P.IsIncidence F x := isRimPoint_iff.1
  have hm : ∀ {F x}, IsRimPoint (tetraFaces K) P.pts F x →
      IsRimPoint (tetraFaces K) P.pts F (P.partner F x) := fun h => isRimPoint_iff.2 (hi h).partner
  { points := P.pts
    edge_mem := fun x hx => mem_edges_iff.2 (P.mem_edges x hx)
    partner := fun F x => if IsRimPoint (tetraFaces K) P.pts F x then P.partner F x else x
    partner_mem := fun F x h => by rw [if_pos h]; exact hm h
    partner_ne := fun F x h => by rw [if_pos h]; exact (hi h).partner_ne
    partner_partner := fun F x h => by rw [if_pos h, if_pos (hm h), (hi h).partner_partner]
    partner_eq_self := fun F x h => if_neg h
    not_crossing := fun F x z hx hz h₁ h₂ => by
      obtain ⟨hk, hinj⟩ := rimPlace_rimKey P.mem_edges F
      rw [if_pos hx] at h₂ ⊢
      rw [if_pos hz]
      refine (noncrossing_iff hinj (p := P.partner F) (fun x h => hm h)
        fun x h => (hi h).partner_partner).2 (fun x hx z hz hzx hzp => ?_) x hx z hz h₁ h₂
      rw [hk x hx, hk z hz, hk _ (hm hx), hk _ (hm hz)]
      exact P.noncrossing F (hi hx).1 x (hi hx).2.1 (hi hx).2.2 z (hi hz).2.1 (hi hz).2.2 hzx hzp }

/-- The pattern with the points and the arcs of an arc pattern. -/
def ofArcPattern (A : ArcPattern (tetraFaces K)) : K.Pattern :=
  have hr : ∀ F ∈ K.triangles, ∀ x ∈ A.points, x.1 ⊆ F →
      IsRimPoint (tetraFaces K) A.points F x := fun F hF x hx hxF =>
    isRimPoint_iff.2 ⟨hF, hx, hxF⟩
  { pts := A.points
    partner := A.partner
    mem_edges := fun x hx => mem_edges_iff.1 (A.edge_mem x hx)
    partner_mem := fun F hF x hx hxF => (A.partner_mem F x (hr F hF x hx hxF)).2.2.1
    partner_subset := fun F hF x hx hxF => (A.partner_mem F x (hr F hF x hx hxF)).2.2.2
    partner_partner := fun F hF x hx hxF => A.partner_partner F x (hr F hF x hx hxF)
    partner_ne := fun F hF x hx hxF => A.partner_ne F x (hr F hF x hx hxF)
    noncrossing := fun F hF x hx hxF z hz hzF hzx hzp => by
      obtain ⟨hk, hinj⟩ := rimPlace_rimKey (fun x hx => mem_edges_iff.1 (A.edge_mem x hx)) F
      have hx := hr F hF x hx hxF
      have hz := hr F hF z hz hzF
      simp only [Canon.TetraComplex.before, ← hk x hx, ← hk z hz,
        ← hk _ (A.partner_mem F x hx), ← hk _ (A.partner_mem F z hz)]
      exact (noncrossing_iff hinj (p := A.partner F) (A.partner_mem F) (A.partner_partner F)).1
        (fun x hx z hz => A.not_crossing F x z hx hz) x hx z hz hzx hzp }

/-- Patterns on the same points with the same arcs. -/
def patternSetoid (K : Canon.TetraComplex V) : Setoid K.Pattern where
  r P Q := P.pts = Q.pts ∧ ∀ F x, P.IsIncidence F x → P.partner F x = Q.partner F x
  iseqv :=
    { refl := fun _ => ⟨rfl, fun _ _ _ => rfl⟩
      symm := fun h => ⟨h.1.symm, fun F x hx => (h.2 F x ⟨hx.1, h.1 ▸ hx.2.1, hx.2.2⟩).symm⟩
      trans := fun h h' => ⟨h.1.trans h'.1, fun F x hx =>
        (h.2 F x hx).trans (h'.2 F x ⟨hx.1, h.1 ▸ hx.2.1, hx.2.2⟩)⟩ }

/-- The arcs of the arc pattern of a pattern are its arcs. -/
theorem toArcPattern_partner {P : K.Pattern} {F : Finset V} {x : Finset V × ℤ}
    (h : P.IsIncidence F x) : (toArcPattern P).partner F x = P.partner F x :=
  if_pos (isRimPoint_iff.2 h)

/-- An arc pattern is given by its points and its arcs. -/
theorem arcPattern_ext {L : PreAbstractSimplicialComplex V} {A B : ArcPattern L}
    (hp : A.points = B.points)
    (h : ∀ F x, IsRimPoint L A.points F x → A.partner F x = B.partner F x) : A = B := by
  have hq : A.partner = B.partner := funext fun F => funext fun x => by
    by_cases hx : IsRimPoint L A.points F x
    · exact h F x hx
    · rw [A.partner_eq_self F x hx, B.partner_eq_self F x (hp ▸ hx)]
  cases A
  cases B
  obtain rfl := hp
  obtain rfl := hq
  rfl

/-- **Patterns are arc patterns.** Up to the other ends that a pattern gives off the rims of its
triangles, the patterns of a complex of tetrahedra are the arc patterns of the simplicial complex
that it generates. -/
noncomputable def patternEquiv (K : Canon.TetraComplex V) :
    Quotient (patternSetoid K) ≃ ArcPattern (tetraFaces K) where
  toFun := Quotient.lift toArcPattern fun P Q h => arcPattern_ext h.1 fun F x hx => by
    have hP : P.IsIncidence F x := isRimPoint_iff.1 hx
    have hQ : Q.IsIncidence F x := ⟨hP.1, h.1 ▸ hP.2.1, hP.2.2⟩
    rw [toArcPattern_partner hP, toArcPattern_partner hQ, h.2 F x hP]
  invFun A := Quotient.mk _ (ofArcPattern A)
  left_inv := Quotient.ind fun P => Quotient.sound
    ⟨rfl, fun _ _ (hx : P.IsIncidence _ _) => toArcPattern_partner hx⟩
  right_inv A := arcPattern_ext rfl fun _ _ hx =>
    toArcPattern_partner (P := ofArcPattern A) (isRimPoint_iff.1 hx)

/-- Two points of a tetrahedron are on one curve of a pattern exactly when they are on one curve of
its arc pattern, and a pattern is reduced exactly when its arc pattern is. -/
theorem isReduced_iff (P : K.Pattern) : (toArcPattern P).IsReduced ↔ P.IsReduced := by
  rw [Canon.TetraComplex.Pattern.isReduced_iff_eqvGen]
  have hrel : ∀ t : Finset V, (fun a b : Finset V × ℤ => a ∈ P.pts ∧
      ∃ F ∈ K.triangles, F ⊆ t ∧ a.1 ⊆ F ∧ P.partner F a = b) =
      fun a b => ∃ F, F ⊆ t ∧ IsRimPoint (tetraFaces K) P.pts F a ∧
        (toArcPattern P).partner F a = b := fun t => funext fun a => funext fun b => propext
    ⟨fun ⟨ha, F, hF, hFt, haF, he⟩ => ⟨F, hFt, isRimPoint_iff.2 ⟨hF, ha, haF⟩,
      (toArcPattern_partner ⟨hF, ha, haF⟩).trans he⟩, fun ⟨F, hFt, hr, he⟩ =>
      have hi : P.IsIncidence F a := isRimPoint_iff.1 hr
      ⟨hi.2.1, F, hi.1, hFt, hi.2.2, (toArcPattern_partner hi).symm.trans he⟩⟩
  simp only [hrel]
  exact ⟨fun H t ht x hx y hy hxt _ hxy he =>
      have ht := mem_tets_iff.2 ht
      H t ht.1 ht.2 x hx y hy hxt hxy he,
    fun H t ht h4 x hx y hy hxt hxy he =>
      H t (mem_tets_iff.1 ⟨ht, h4⟩) x hx y hy hxt (he ▸ hxt) hxy he⟩

/-- A set of arc ends is a cycle of the arc pattern of a pattern exactly when its chain mod 2 is a
cycle of the pattern. -/
theorem isCycle_iff (P : K.Pattern) (A : Finset (Finset V × Finset V × ℤ)) :
    (toArcPattern P).IsCycle A ↔ ArcPattern.chainOf A ∈ P.cycles := by
  have hends : (∀ a ∈ A, P.IsIncidence a.1 a.2) ↔
      ∀ F x, ¬ P.IsIncidence F x → ArcPattern.chainOf A F x = 0 := by
    refine ⟨fun h F x hn => if_neg fun hm => hn (h _ hm), fun h a ha => ?_⟩
    by_contra hn
    exact one_ne_zero ((ArcPattern.chainOf_eq_one.2 ha).symm.trans (h a.1 a.2 hn))
  have hbd : (∀ a ∈ A, P.IsIncidence a.1 a.2) → ∀ x,
      Canon.TetraComplex.Pattern.boundary (K := K) (ArcPattern.chainOf A) x =
        ({a ∈ A | a.2 = x}.card : ZMod 2) := by
    intro hA x
    show ∑ F ∈ K.trianglesAt x.1, ArcPattern.chainOf A F x = _
    simp only [ArcPattern.chainOf, sum_boole]
    congr 1
    refine card_bij (fun F _ => (F, x)) (fun F hF => mem_filter.2 ⟨(mem_filter.1 hF).2, rfl⟩)
      (fun _ _ _ _ he => congrArg Prod.fst he) fun a ha => ?_
    obtain ⟨haA, rfl⟩ := mem_filter.1 ha
    have hi := hA a haA
    exact ⟨a.1, mem_filter.2 ⟨mem_filter.2 ⟨hi.1, hi.2.2⟩, haA⟩, rfl⟩
  have hA' : (∀ a ∈ A, IsRimPoint (tetraFaces K) P.pts a.1 a.2) ↔
      ∀ a ∈ A, P.IsIncidence a.1 a.2 := forall₂_congr fun _ _ => isRimPoint_iff
  show ((∀ a ∈ A, IsRimPoint (tetraFaces K) P.pts a.1 a.2) ∧ _) ↔ (_ ∧ _) ∧ _
  rw [hA', ← hends, and_assoc]
  refine and_congr_right fun hA => and_congr ⟨fun h F x hi => ?_, fun h a ha => ?_⟩ ?_
  · refine if_congr ⟨fun hm => ?_, fun hm => ?_⟩ rfl rfl
    · have := h _ hm
      rwa [toArcPattern_partner hi.partner, hi.partner_partner] at this
    · have := h _ hm
      rwa [toArcPattern_partner hi] at this
  · rw [toArcPattern_partner (hA a ha), ← ArcPattern.chainOf_eq_one, h _ _ (hA a ha)]
    exact ArcPattern.chainOf_eq_one.2 ha
  · rw [SetLike.mem_coe, LinearMap.mem_ker, funext_iff]
    refine forall_congr' fun x => ?_
    rw [hbd hA, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]

/-- Every chain of arcs is the chain of a set of arc ends. -/
theorem exists_chainOf {P : K.Pattern} {c : Finset V → Finset V × ℤ → ZMod 2}
    (hc : c ∈ P.chains) : ∃ A : Finset (Finset V × Finset V × ℤ), ArcPattern.chainOf A = c := by
  refine ⟨(K.triangles ×ˢ P.pts).filter fun a => c a.1 a.2 = 1,
    funext fun F => funext fun x => ?_⟩
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (c F x) with h | h
  · simp [ArcPattern.chainOf, h]
  · have hi : P.IsIncidence F x := by
      by_contra hn
      exact one_ne_zero (h.symm.trans (hc.1 F x hn))
    simp [ArcPattern.chainOf, h, hi.1, hi.2.1]

/-- A set of arc ends is, mod 2, the sum of a family exactly when its chain is the sum of theirs. -/
theorem chainOf_eq_sum_iff {A : Finset (Finset V × Finset V × ℤ)}
    {𝓑 : Finset (Finset (Finset V × Finset V × ℤ))} :
    ArcPattern.chainOf A = ∑ B ∈ 𝓑, ArcPattern.chainOf B ↔
      ∀ a, a ∈ A ↔ Odd {B ∈ 𝓑 | a ∈ B}.card := by
  simp only [funext_iff, ArcPattern.sum_chainOf, Prod.forall, ← ZMod.natCast_eq_one_iff_odd,
    ← ArcPattern.chainOf_eq_one]
  exact forall₃_congr fun F e i =>
    (by decide : ∀ u w : ZMod 2, u = w ↔ (u = 1 ↔ w = 1)) _ _

/-- A pattern is acyclic exactly when its arc pattern is. -/
theorem isAcyclic_iff (P : K.Pattern) : (toArcPattern P).IsAcyclic ↔ P.IsAcyclic := by
  classical
  constructor
  · intro H c hc
    obtain ⟨A, rfl⟩ := exists_chainOf hc.1
    obtain ⟨𝓑, h𝓑, hA⟩ := H A ((isCycle_iff P A).2 hc)
    rw [chainOf_eq_sum_iff.2 hA]
    refine Submodule.sum_mem _ fun B hB => ?_
    obtain ⟨hB, t, ht, ht4, hsub⟩ := h𝓑 B hB
    exact le_iSup₂ (f := fun s (_ : s ∈ K.tets) => P.cyclesIn s) t (mem_tets_iff.1 ⟨ht, ht4⟩)
      ⟨(isCycle_iff P B).1 hB, fun F x hF => if_neg fun hm => hF (hsub _ hm)⟩
  · intro H A hA
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1
      (H ((isCycle_iff P A).1 hA))
    choose B hB using fun s => exists_chainOf (μ s).2.1.1
    refine ⟨{C ∈ K.tets.image B | Odd {s ∈ K.tets | B s = C}.card}, fun C hC => ?_,
      chainOf_eq_sum_iff.1 ?_⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_filter.1 hC).1
      have h4 := mem_tets_iff.2 hs
      refine ⟨(isCycle_iff P _).2 (hB s ▸ (μ s).2.1), s, h4.1, h4.2, fun a ha => ?_⟩
      by_contra hn
      have h := (μ s).2.2 a.1 a.2 hn
      rw [← hB s, ArcPattern.chainOf_eq_one.2 ha] at h
      exact one_ne_zero h
    · rw [← hμ, sum_congr rfl fun s _ => (hB s).symm, sum_comp ArcPattern.chainOf B, sum_filter]
      refine sum_congr rfl fun C _ => ?_
      split_ifs with h
      · rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_eq_one_iff_odd.2 h, one_smul]
      · rw [← Nat.cast_smul_eq_nsmul (ZMod 2),
          ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 h), zero_smul]

/-- **The patterns of a complex of tetrahedra are the arc patterns of the simplicial complex that
it generates.** The bijection `patternEquiv` keeps the points and the arcs, hence the weight and the
number of points on an edge, and on both sides the same patterns are reduced and the same ones
acyclic. -/
theorem agreement (P : K.Pattern) :
    let A := patternEquiv K (Quotient.mk _ P)
    A.points = P.pts ∧ (∀ F x, P.IsIncidence F x → A.partner F x = P.partner F x) ∧
      A.weight = P.weight ∧ (∀ e, A.count e = P.count e) ∧
        (A.IsReduced ↔ P.IsReduced) ∧ (A.IsAcyclic ↔ P.IsAcyclic) :=
  ⟨rfl, fun _ _ => toArcPattern_partner, rfl, fun _ => rfl, isReduced_iff P, isAcyclic_iff P⟩

end Published3.Links.TetraPattern
