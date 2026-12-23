/-
A subdivided gluing gives the skeleton of a sweep.
-/
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideRim
import Canon.Lemmas.NormalSurfaces.Crushing.Fibres
import Canon.Lemmas.NormalSurfaces.Pattern.Edges

/-!
# The skeleton of a sweep over a subdivided gluing

The lifted edges of a subdivision, with the lifts at the points of an order large enough, make the
skeleton over which a sweep is read.  Lifts with one image are glued through points at the same
places, and as no edge is glued to itself reversed the two neighbours of a vertex along an edge of
the gluing differ.

## Main definitions

* `NormalSurfaces.sweptSkeleton`: the skeleton.

## Main results

* `NormalSurfaces.exists_adj_of_isLiftedEdge`: lifted edges along edges join neighbouring points.
* `NormalSurfaces.spot_edgePos_two_neighbours`: the neighbours of a vertex along the edges.
-/

open Set Finset Geometry Canon Canon.BarycentricChamber

noncomputable section

namespace NormalSurfaces

variable {σ : Type} {K : TetrahedralGluing σ} [DecidableEq K.secondSubdivision.Vertices]
  [Fintype K.secondSubdivision.Vertices]
  {T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ)} {hfin : T.faces.Finite} {M : ℕ}

omit [Fintype K.secondSubdivision.Vertices] in
/-- Points with one image are glued. -/
theorem mk_eq_of_spot_eq {t t' : σ} {y y' : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    (hy' : y' ∈ stdSimplex ℝ (Fin 4)) (h : spot K t y = spot K t' y') :
    Quot.mk K.Glued ⟨t, y, hy⟩ = Quot.mk K.Glued ⟨t', y', hy'⟩ := by
  rw [spot, spot, K.pointIn_of_mem t hy, K.pointIn_of_mem t' hy'] at h
  exact K.injective_secondWeights h

omit [DecidableEq K.secondSubdivision.Vertices] [Fintype K.secondSubdivision.Vertices] in
/-- The mate of a glued point is its relabelling. -/
theorem eq_relabel_of_glued {x z : Σ _ : σ, stdSimplex ℝ (Fin 4)} (h : K.Glued x z) :
    ∃ a, (x.2 : Fin 4 → ℝ) a = 0 ∧ z.1 = (K.partner (x.1, a)).1 ∧
      (z.2 : Fin 4 → ℝ) = relabel (K.vertexMap (x.1, a)) (x.2 : Fin 4 → ℝ) := by
  obtain ⟨a, ha, hz, hc⟩ := h
  exact ⟨a, ha, hz.symm, funext fun c => by
    rw [relabel, ← hc, Equiv.apply_symm_apply]⟩

section Places

variable (hT : IsSubdivision T (subdivisionComplex K))
include hT

/-- A lifted end on two faces, or at the vertex of a point, is the lift at a point. -/
theorem exists_edgePos_of_isLiftedEdge (hM : ∀ t, (liftSet K T t Finset.univ).ncard ≤ M) {t : σ}
    {y z : Fin 4 → ℝ} (h : IsLiftedEdge K T t y z)
    (hy : (∃ a b, a ≠ b ∧ y a = 0 ∧ y b = 0) ∨
      ∃ t' q, spot K t y = spot K t' (edgePos K T hfin M t' q)) :
    ∃ p, edgePos K T hfin M t p = y := by
  have hzero : ∃ a b, a ≠ b ∧ y a = 0 ∧ y b = 0 := by
    rcases hy with hy | ⟨t', q, he⟩
    · exact hy
    obtain ⟨hq, hz⟩ := edgePos_mem (hfin := hfin) hT t' q
    obtain ⟨c, d, hcd, h0⟩ := exists_pair q
    obtain ⟨a, b, hab, ha, ha', hb, hb'⟩ : ∃ a b, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d :=
      (by decide : ∀ c d : Fin 4, ∃ a b, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) c d
    refine TetrahedralGluing.mem_of_mk_eq (G := K)
      (S := {x | ∃ a b, a ≠ b ∧ (x.2 : Fin 4 → ℝ) a = 0 ∧ (x.2 : Fin 4 → ℝ) b = 0})
      (fun x ⟨a, b, hab, ha, hb⟩ x' hx => ?_)
      (p := ⟨t', _, hq.1⟩) ⟨a, b, hab, (hz a).2 (h0 a ha ha'), (hz b).2 (h0 b hb hb')⟩
      (mk_eq_of_spot_eq hq.1 h.mem_stdSimplex he.symm)
    obtain ⟨e, -, -, hx'⟩ := eq_relabel_of_glued hx
    exact ⟨_, _, (K.vertexMap (x.1, e)).injective.ne hab, by simp [hx', relabel, ha],
      by simp [hx', relabel, hb]⟩
  obtain ⟨a, b, hab, ha, hb⟩ := hzero
  obtain ⟨c, d, hcd, hopp⟩ := exists_opposite hab
  obtain ⟨p, -, hp⟩ := exists_edgePos_eq (hfin := hfin) hT hM t hcd (y := y)
    ⟨h.mem_stdSimplex, fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      rcases hopp e he.1 he.2 with rfl | rfl <;> assumption, h.spot_mem_vertices⟩
  exact ⟨p, hp⟩

/-- A lifted edge along an edge, or between the vertices of neighbouring points, joins the lifts
at neighbouring points. -/
theorem exists_adj_of_isLiftedEdge (hM : ∀ t, (liftSet K T t Finset.univ).ncard ≤ M) {t : σ}
    {y z : Fin 4 → ℝ} (h : IsLiftedEdge K T t y z)
    (hedge : (∃ a b, a ≠ b ∧ BothOnFace a y z ∧ BothOnFace b y z) ∨
      ∃ t' p q, Point.Adj p q ∧ spot K t' (edgePos K T hfin M t' p) = spot K t y ∧
        spot K t' (edgePos K T hfin M t' q) = spot K t z) :
    ∃ p q, Point.Adj p q ∧ edgePos K T hfin M t p = y ∧ edgePos K T hfin M t q = z := by
  have hzero : ∃ a b, a ≠ b ∧ BothOnFace a y z ∧ BothOnFace b y z := by
    rcases hedge with hedge | ⟨t', p, q, hpq, he, he'⟩
    · exact hedge
    rcases edgePos_adj (hfin := hfin) hT hM t' hpq with e | h'
    · exact absurd (by rw [← he, ← he', e]) h.spot_ne
    obtain ⟨u, v, huv, h0, -, -⟩ := hpq
    obtain ⟨a, b, hab, ha, ha', hb, hb'⟩ : ∃ a b, a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v :=
      (by decide : ∀ u v : Fin 4, ∃ a b, a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v) u v
    set Y := edgePos K T hfin M t' p
    set Z := edgePos K T hfin M t' q
    have hA : BothOnFace a Y Z := ⟨((edgePos_mem hT t' p).2 a).2 (h0 a ha ha').1,
      ((edgePos_mem hT t' q).2 a).2 (h0 a ha ha').2⟩
    have hB : BothOnFace b Y Z := ⟨((edgePos_mem hT t' p).2 b).2 (h0 b hb hb').1,
      ((edgePos_mem hT t' q).2 b).2 (h0 b hb hb').2⟩
    by_cases hint : ∀ c, ¬BothOnFace c y z
    · obtain ⟨-, e, e'⟩ := h.eq_of_interior hint h' he he'
      exact absurd (e' ▸ e ▸ hA) (hint a)
    push Not at hint
    obtain ⟨c, hc⟩ := hint
    by_cases huniq : ∀ d, BothOnFace d y z → d = c
    · rcases h.eq_or_eq_of_face hc huniq h' he he' with ⟨-, e, e'⟩ | ⟨-, e, e'⟩
      · exact absurd ((huniq a (e' ▸ e ▸ hA)).trans (huniq b (e' ▸ e ▸ hB)).symm) hab
      · rw [e, e'] at hA hB
        exact absurd ((K.vertexMap (t, c)).symm.injective
          ((huniq _ hA).trans (huniq _ hB).symm)) hab
    push Not at huniq
    obtain ⟨d, hd, hdc⟩ := huniq
    exact ⟨d, c, hdc, hd, hc⟩
  obtain ⟨a, b, hab, hA, hB⟩ := hzero
  obtain ⟨c, d, hcd, hopp⟩ := exists_opposite hab
  have mem : ∀ {x : Fin 4 → ℝ}, x ∈ stdSimplex ℝ (Fin 4) → spot K t x ∈ T.vertices →
      x a = 0 → x b = 0 → x ∈ liftSet K T t {c, d} := fun {x} hx hv ha hb => by
    refine ⟨hx, fun e he => ?_, hv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    rcases hopp e he.1 he.2 with rfl | rfl <;> assumption
  suffices key : ∀ {y z : Fin 4 → ℝ}, IsLiftedEdge K T t y z → y ∈ liftSet K T t {c, d} →
      z ∈ liftSet K T t {c, d} → y c < z c →
        ∃ p q, Point.Adj p q ∧ edgePos K T hfin M t p = y ∧ edgePos K T hfin M t q = z by
    have hy := mem h.mem_stdSimplex h.spot_mem_vertices hA.1 hB.1
    have hz := mem h.symm.mem_stdSimplex h.symm.spot_mem_vertices hA.2 hB.2
    rcases lt_trichotomy (y c) (z c) with hlt | e | hlt
    · exact key h hy hz hlt
    · exact absurd (liftSet_ext hcd hy hz e) h.ne
    · obtain ⟨p, q, hpq, hp, hq⟩ := key h.symm hz hy hlt
      exact ⟨q, p, hpq.symm, hq, hp⟩
  intro y z h hy hz hlt
  set A := coordValues K T hfin t {c, d} c with hAdef
  obtain ⟨i, hi, hiy⟩ :=
    exists_sortedNth_eq (show y c ∈ A from (mem_coordValues K T).2 ⟨y, hy, rfl⟩)
  obtain ⟨j, hj, hjz⟩ :=
    exists_sortedNth_eq (show z c ∈ A from (mem_coordValues K T).2 ⟨z, hz, rfl⟩)
  have hij : i < j := by
    by_contra! hji
    rcases hji.eq_or_lt with e | hlt'
    · rw [← hiy, ← hjz, e] at hlt; exact lt_irrefl _ hlt
    · have := sortedNth_lt hlt' hi
      rw [hiy, hjz] at this
      exact lt_asymm hlt this
  have hj' : j = i + 1 := by
    by_contra hne
    obtain ⟨w, hw, hwc⟩ := (mem_coordValues K T).1 (sortedNth_mem (by omega : i + 1 < A.card))
    have h₁ : y c < w c := hiy ▸ hwc ▸ sortedNth_lt i.lt_succ_self (by omega)
    have h₂ : w c < z c := hjz ▸ hwc ▸ sortedNth_lt (by omega : i + 1 < j) hj
    rcases h.eq_of_mem_segment (mem_segment_of_apply hcd (fun e he he' =>
      ⟨hy.2.1 e (by simp [he, he']), hz.2.1 e (by simp [he, he']), hw.2.1 e (by simp [he, he'])⟩)
      hy.1 hz.1 hw.1 (by rw [segment_eq_Icc hlt.le]; exact ⟨h₁.le, h₂.le⟩)) hw.2.2 with e | e
    · exact h₁.ne (by rw [e])
    · exact h₂.ne (by rw [e])
  subst hj'
  have hbound := card_coordValues_le (hfin := hfin) hM t {c, d} c
  rw [← hAdef] at hbound
  obtain ⟨k, hk, hki, hki'⟩ := exists_padIndex_succ (n := A.card - 1) (M := M) (i := i)
    (by omega) (by omega)
  obtain ⟨p, hp, hpk⟩ := exists_point (N := 2 * M) hcd (k := k) (by omega)
  obtain ⟨q, hq, hqk⟩ := exists_point (N := 2 * M) hcd (k := k + 1) (by omega)
  obtain ⟨hpm, hpv⟩ := edgePos_spec (hfin := hfin) hT t hcd hp
  obtain ⟨hqm, hqv⟩ := edgePos_spec (hfin := hfin) hT t hcd hq
  refine ⟨p, q, ⟨d, c, hcd.symm, fun e h₁ h₂ => ⟨hp e h₂ h₁, hq e h₂ h₁⟩, ?_, by omega⟩,
    liftSet_ext hcd hpm hy ?_, liftSet_ext hcd hqm hz ?_⟩
  · have := Point.weight_add hcd hp
    have := Point.weight_add hcd hq
    omega
  · rw [hpv, hpk, ← hAdef, hki, hiy]
  · rw [hqv, hqk, ← hAdef, hki', hjz]

/-- The points at one place follow one another. -/
theorem reflTransGen_of_edgePos_eq {t : σ} {p q : Point (2 * M)}
    (h : edgePos K T hfin M t p = edgePos K T hfin M t q) :
    Relation.ReflTransGen
      (fun x y => Point.Adj x y ∧ edgePos K T hfin M t y = edgePos K T hfin M t x) p q := by
  obtain ⟨a, b, hab, hp⟩ := exists_pair p
  have hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 := fun c h₁ h₂ =>
    ((edgePos_mem hT t q).2 c).1 (h ▸ ((edgePos_mem hT t p).2 c).2 (hp c h₁ h₂))
  suffices key : ∀ (n : ℕ) (x z : Point (2 * M)), (∀ c, c ≠ a → c ≠ b → x.1 c = 0) →
      (∀ c, c ≠ a → c ≠ b → z.1 c = 0) → x.1 a + n = z.1 a →
      edgePos K T hfin M t x = edgePos K T hfin M t z →
      Relation.ReflTransGen
        (fun x y => Point.Adj x y ∧ edgePos K T hfin M t y = edgePos K T hfin M t x) x z by
    rcases le_total (p.1 a) (q.1 a) with hle | hle
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
      exact key n p q hp hq hn.symm h
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
      exact Relation.ReflTransGen.mono (fun u v huv => ⟨huv.1.symm, huv.2.symm⟩) p q
        (key n q p hq hp hn.symm h.symm).swap
  intro n
  induction n with
  | zero =>
    intro x z hx hz hxz _
    rw [Point.eq_of_edge hab.symm (fun c h₁ h₂ => hx c h₂ h₁) (fun c h₁ h₂ => hz c h₂ h₁) hxz]
  | succ n ih =>
    intro x z hx hz hxz he
    obtain ⟨s, hs, hsa⟩ := exists_point (N := 2 * M) hab (k := x.1 a + 1)
      (by have := z.le_succ a; omega)
    have h₁ := edgePos_le (hfin := hfin) hT t hab hx hs (by omega)
    have h₂ := edgePos_le (hfin := hfin) hT t hab hs hz (by omega)
    have hsx : edgePos K T hfin M t s = edgePos K T hfin M t x :=
      liftSet_ext hab (edgePos_spec hT t hab hs).1 (edgePos_spec hT t hab hx).1
        (le_antisymm (he ▸ h₂) h₁)
    refine .head ⟨⟨b, a, hab.symm, fun c hb ha => ⟨hx c ha hb, hs c ha hb⟩, ?_, by omega⟩, hsx⟩
      (ih s z hs hz (by omega) (hsx.trans he))
    have := Point.weight_add hab hx
    have := Point.weight_add hab hs
    omega

/-- Points at one vertex are glued up to places. -/
theorem exists_mem_pointClass_of_spot_eq {t t' : σ} {p q : Point (2 * M)}
    (h : spot K t (edgePos K T hfin M t p) = spot K t' (edgePos K T hfin M t' q)) :
    ∃ p', edgePos K T hfin M t p' = edgePos K T hfin M t p ∧ q ∈ pointClass K (t, p') t' := by
  obtain ⟨p', hp', hc⟩ := TetrahedralGluing.mem_of_mk_eq (G := K)
    (S := {x | ∃ r, edgePos K T hfin M x.1 r = (x.2 : Fin 4 → ℝ) ∧
      Relation.EqvGen (PointGlued K) (x.1, r) (t', q)})
    (fun x ⟨r, hr, hc⟩ z hxz => by
      obtain ⟨a, ha, hz, hz'⟩ := eq_relabel_of_glued hxz
      have hra : r.OnFace a := ((edgePos_mem hT x.1 r).2 a).1 (hr ▸ ha)
      refine ⟨r.map (K.vertexMap (x.1, a)), ?_, (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ ⟨a, hra, Prod.ext hz rfl⟩)).trans _ _ _ hc⟩
      rw [hz, hz', ← hr]
      exact edgePos_map (x.1, a) hra)
    (p := ⟨t', _, (edgePos_mem hT t' q).1.1⟩) ⟨q, rfl, Relation.EqvGen.refl _⟩
    (mk_eq_of_spot_eq (edgePos_mem hT t' q).1.1 (edgePos_mem hT t p).1.1 h.symm)
  exact ⟨p', hp', hc⟩

/-- A lift inside an edge whose only lifted edges along the faces at it lead to two places. -/
private def HasEdgeNeighbours (A B : K.secondSubdivision.Vertices → ℝ)
    (x : Σ _ : σ, stdSimplex ℝ (Fin 4)) : Prop :=
  (∃ c d, c ≠ d ∧ ∀ e, (x.2 : Fin 4 → ℝ) e = 0 ↔ e ≠ c ∧ e ≠ d) ∧
    ∀ z, IsLiftedEdge K T x.1 (x.2 : Fin 4 → ℝ) z →
      (∀ e, (x.2 : Fin 4 → ℝ) e = 0 → z e = 0) → spot K x.1 z = A ∨ spot K x.1 z = B

omit hT in
/-- Gluing keeps the two neighbours. -/
private theorem HasEdgeNeighbours.of_glued {A B : K.secondSubdivision.Vertices → ℝ}
    {x x' : Σ _ : σ, stdSimplex ℝ (Fin 4)} (hx' : HasEdgeNeighbours (T := T) A B x)
    (hxx' : K.Glued x x') : HasEdgeNeighbours (T := T) A B x' := by
  obtain ⟨⟨c, d, hcd, hx⟩, hnb⟩ := hx'
  obtain ⟨e, he, hx₁, hx₂⟩ := eq_relabel_of_glued hxx'
  set τ := K.vertexMap (x.1, e)
  have hxe : ∀ i, (x'.2 : Fin 4 → ℝ) (τ i) = 0 ↔ (x.2 : Fin 4 → ℝ) i = 0 := fun i => by
    simp [hx₂, relabel, τ]
  refine ⟨⟨τ c, τ d, τ.injective.ne hcd, fun i => ?_⟩, fun z hz hz0 => ?_⟩
  · rw [← Equiv.apply_symm_apply τ i, hxe, hx]
    simp [Equiv.symm_apply_eq]
  · have hface : BothOnFace (K.partner (x.1, e)).2 (x'.2 : Fin 4 → ℝ) z := by
      rw [← K.vertexMap_self (x.1, e)]
      exact ⟨(hxe e).2 he, hz0 _ ((hxe e).2 he)⟩
    have hback := hz.map hface
    have hf : (x'.1, (K.partner (x.1, e)).2) = K.partner (x.1, e) := by rw [hx₁]
    rw [hf, K.partner_partner, K.vertexMap_partner] at hback
    have hrel : relabel (K.vertexMap (x.1, e))⁻¹ (x'.2 : Fin 4 → ℝ) = (x.2 : Fin 4 → ℝ) :=
      funext fun i => by simp [hx₂, relabel, τ, Equiv.Perm.inv_def]
    rw [hrel] at hback
    have hs := spot_relabel K (t := x'.1) (a := (K.partner (x.1, e)).2) hz.symm.mem_stdSimplex
      hface.2
    rw [hf, K.partner_partner, K.vertexMap_partner] at hs
    rw [← hs]
    refine hnb _ hback fun i hi => ?_
    simpa [relabel, Equiv.Perm.inv_def, τ] using hz0 _ ((hxe i).2 hi)

omit hT in
/-- Two lifted edges from the middle of an edge do not end at one place. -/
private theorem spot_ne_of_middle (hrev : K.HasNoReversedEdge) {t : σ} {a b : Fin 4}
    {P Q R : Fin 4 → ℝ} (mP : P ∈ liftSet K T t {a, b}) (mR : R ∈ liftSet K T t {a, b})
    (hQ0 : ∀ c, Q c = 0 ↔ c ≠ a ∧ c ≠ b) (lPR : P a < R a) (ePQ : IsLiftedEdge K T t P Q)
    (eQR : IsLiftedEdge K T t Q R) : spot K t P ≠ spot K t R := fun he => by
  have hr2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hmk := ePQ.mk_eq eQR.symm he.symm rfl (Ioo_subset_Icc_self hr2)
  have e := injectiveOnInteriors_of_hasNoReversedEdge hrev t _ _ (fun c => ?_) hmk
  · have := congrFun (congrArg Subtype.val e) a
    change AffineMap.lineMap P Q (1 / 2 : ℝ) a = AffineMap.lineMap R Q (1 / 2 : ℝ) a at this
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  · change AffineMap.lineMap P Q (1 / 2 : ℝ) c = 0 ↔ AffineMap.lineMap R Q (1 / 2 : ℝ) c = 0
    simp only [ePQ.lineMap_eq_zero_iff hr2, eQR.symm.lineMap_eq_zero_iff hr2, hQ0]
    exact ⟨fun h => ⟨mR.2.1 c (by simp [h.2.1, h.2.2]), h.2⟩,
      fun h => ⟨mP.2.1 c (by simp [h.2.1, h.2.2]), h.2⟩⟩

omit hT in
/-- Along its edge a middle lift has only the two lifts beside it. -/
private theorem spot_eq_or_eq_of_middle {t : σ} {a b : Fin 4} (hab : a ≠ b)
    {P Q R : Fin 4 → ℝ} (mP : P ∈ liftSet K T t {a, b}) (mQ : Q ∈ liftSet K T t {a, b})
    (mR : R ∈ liftSet K T t {a, b}) (hQ0 : ∀ c, Q c = 0 ↔ c ≠ a ∧ c ≠ b) (lPQ : P a < Q a)
    (lQR : Q a < R a) (mid : ∀ x ∈ liftSet K T t {a, b}, P a < x a → x a < R a → x = Q)
    {z : Fin 4 → ℝ} (hz : IsLiftedEdge K T t Q z) (hz0 : ∀ e, Q e = 0 → z e = 0) :
    spot K t z = spot K t P ∨ spot K t z = spot K t R := by
  have hpq : P ≠ Q := fun e => lPQ.ne (congrFun e a)
  have hqr : Q ≠ R := fun e => lQR.ne (congrFun e a)
  have hz' : z ∈ liftSet K T t {a, b} := ⟨hz.symm.mem_stdSimplex,
    fun c hc => hz0 c ((hQ0 c).2 (by simpa using hc)), hz.symm.spot_mem_vertices⟩
  have seg : ∀ X ∈ liftSet K T t {a, b}, X a ∈ segment ℝ (Q a) (z a) → X = Q ∨ X = z :=
    fun X hX hXs => hz.eq_of_mem_segment (mem_segment_of_apply hab (fun c hc hc' =>
      ⟨mQ.2.1 c (by simp [hc, hc']), hz'.2.1 c (by simp [hc, hc']),
        hX.2.1 c (by simp [hc, hc'])⟩) mQ.1 hz'.1 hX.1 hXs) hX.2.2
  rcases lt_trichotomy (z a) (Q a) with hlt | e | hlt
  · refine .inl ?_
    rcases le_or_gt (z a) (P a) with hle | hgt
    · have := (seg P mP (by
        rw [segment_symm, segment_eq_Icc hlt.le]; exact ⟨hle, lPQ.le⟩)).resolve_left hpq
      exact congrArg (spot K t) this.symm
    · exact absurd (congrFun (mid z hz' hgt (hlt.trans lQR)) a) hlt.ne
  · exact absurd (liftSet_ext hab mQ hz' e.symm) hz.ne
  · refine .inr ?_
    rcases le_or_gt (R a) (z a) with hle | hgt
    · have := (seg R mR (by
        rw [segment_eq_Icc hlt.le]; exact ⟨lQR.le, hle⟩)).resolve_left hqr.symm
      exact congrArg (spot K t) this.symm
    · exact absurd (congrFun (mid z hz' (lPQ.trans hlt) hgt) a) hlt.ne'

/-- A vertex between two others on an edge has them as its only neighbours along the edges, and
they differ. -/
theorem spot_edgePos_two_neighbours (hM : ∀ t, (liftSet K T t Finset.univ).ncard ≤ M)
    (hrev : K.HasNoReversedEdge) {t : σ} {p q r : Point (2 * M)} (hpqr : Point.Between p q r)
    (hpq : edgePos K T hfin M t p ≠ edgePos K T hfin M t q)
    (hqr : edgePos K T hfin M t q ≠ edgePos K T hfin M t r)
    (honly : ∀ x, Point.Between p x r → edgePos K T hfin M t x = edgePos K T hfin M t p ∨
      edgePos K T hfin M t x = edgePos K T hfin M t q ∨
        edgePos K T hfin M t x = edgePos K T hfin M t r) :
    spot K t (edgePos K T hfin M t p) ≠ spot K t (edgePos K T hfin M t r) ∧
      ∀ t' (a b : Point (2 * M)), a.Adj b →
        spot K t' (edgePos K T hfin M t' a) = spot K t (edgePos K T hfin M t q) →
        spot K t' (edgePos K T hfin M t' b) ≠ spot K t (edgePos K T hfin M t q) →
          spot K t' (edgePos K T hfin M t' b) = spot K t (edgePos K T hfin M t p) ∨
            spot K t' (edgePos K T hfin M t' b) = spot K t (edgePos K T hfin M t r) := by
  obtain ⟨b, a, hba, h0, h₁, h₂⟩ := hpqr
  have hab := hba.symm
  have hp : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 := fun c ha hb => (h0 c hb ha).1
  have hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0 := fun c ha hb => (h0 c hb ha).2.1
  have hr : ∀ c, c ≠ a → c ≠ b → r.1 c = 0 := fun c ha hb => (h0 c hb ha).2.2
  set P := edgePos K T hfin M t p with hP
  set Q := edgePos K T hfin M t q with hQ
  set R := edgePos K T hfin M t r with hR
  have mP := (edgePos_spec (hfin := hfin) hT t hab hp).1
  have mQ := (edgePos_spec (hfin := hfin) hT t hab hq).1
  have mR := (edgePos_spec (hfin := hfin) hT t hab hr).1
  rw [← hP] at mP; rw [← hQ] at mQ; rw [← hR] at mR
  have lPQ : P a < Q a := (edgePos_le (hfin := hfin) hT t hab hp hq h₁).lt_of_ne
    fun e => hpq (liftSet_ext hab mP mQ e)
  have lQR : Q a < R a := (edgePos_le (hfin := hfin) hT t hab hq hr h₂).lt_of_ne
    fun e => hqr (liftSet_ext hab mQ mR e)
  have mid : ∀ x ∈ liftSet K T t {a, b}, P a < x a → x a < R a → x = Q := by
    intro x hx hx₁ hx₂
    obtain ⟨s, hs, hsx⟩ := exists_edgePos_eq (hfin := hfin) hT hM t hab hx
    have b₁ : p.1 a ≤ s.1 a := by
      by_contra! hlt
      exact hx₁.not_ge (hsx ▸ edgePos_le hT t hab hs hp hlt.le)
    have b₂ : s.1 a ≤ r.1 a := by
      by_contra! hlt
      exact hx₂.not_ge (hsx ▸ edgePos_le hT t hab hr hs hlt.le)
    rcases honly s ⟨b, a, hba, fun c hb ha => ⟨hp c ha hb, hs c ha hb, hr c ha hb⟩, b₁, b₂⟩ with
      e | e | e
    · exact absurd (congrFun (hsx.symm.trans e) a) hx₁.ne'
    · exact hsx.symm.trans e
    · exact absurd (congrFun (hsx.symm.trans e) a) hx₂.ne
  have ePQ : IsLiftedEdge K T t P Q := isLiftedEdge_of_consecutive hT hab mP mQ lPQ fun x hx => by
    by_contra! hc
    exact hc.2.ne (congrFun (mid x hx hc.1 (hc.2.trans lQR)) a)
  have eQR : IsLiftedEdge K T t Q R := isLiftedEdge_of_consecutive hT hab mQ mR lQR fun x hx => by
    by_contra! hc
    exact hc.1.ne' (congrFun (mid x hx (lPQ.trans hc.1) hc.2) a)
  have hQb : Q b = 1 - Q a := liftSet_apply_snd hab mQ
  have hQ0 : ∀ c, Q c = 0 ↔ c ≠ a ∧ c ≠ b := fun c => by
    refine ⟨fun e => ⟨fun h => ?_, fun h => ?_⟩, fun h => mQ.2.1 c (by simp [h.1, h.2])⟩
    · subst h; linarith [mP.1.1 c]
    · subst h; linarith [mR.1.1 c, liftSet_apply_snd hab mR]
  refine ⟨spot_ne_of_middle hrev mP mR hQ0 (lPQ.trans lQR) ePQ eQR,
    fun t' u v huv hu hv => ?_⟩
  -- the neighbours of the place are kept by gluing
  obtain ⟨hu2, hunb⟩ := TetrahedralGluing.mem_of_mk_eq (G := K)
    (S := {x | HasEdgeNeighbours (T := T) (spot K t P) (spot K t R) x})
    (fun x hx x' hxx' => hx.of_glued hxx') (p := ⟨t, Q, mQ.1⟩)
    ⟨⟨a, b, hab, hQ0⟩, fun z hz hz0 =>
      spot_eq_or_eq_of_middle hab mP mQ mR hQ0 lPQ lQR mid hz hz0⟩
    (mk_eq_of_spot_eq mQ.1 (edgePos_mem hT t' u).1.1 hu.symm)
  obtain ⟨c, d, hcd, hu0⟩ := hu2
  rcases edgePos_adj (hfin := hfin) hT hM t' huv with e | he
  · exact absurd (e ▸ hu) hv
  refine hunb _ he fun i hi => ?_
  obtain ⟨c', d', -, h0', -, -⟩ := huv
  have hsub : ∀ i, i = c ∨ i = d → i = c' ∨ i = d' := fun i hi => by
    by_contra hn
    push Not at hn
    obtain ⟨hne, hne'⟩ := (hu0 i).1
      (((edgePos_mem hT t' u).2 i).2 (h0' i hn.1 hn.2).1)
    exact hi.elim hne hne'
  have hi' : i ≠ c' ∧ i ≠ d' := by
    have := hsub c (.inl rfl)
    have := hsub d (.inr rfl)
    have := (hu0 i).1 hi
    omega
  exact ((edgePos_mem hT t' v).2 i).2 (h0' i hi'.1 hi'.2).2

end Places

variable (K T)

/-- The skeleton of a sweep over a subdivision of the second subdivision of a gluing without
reversed edges, on points of order `2 M`, `M` being at least the numbers of lifts. -/
def sweptSkeleton (hrev : K.HasNoReversedEdge) (hT : IsSubdivision T (subdivisionComplex K))
    (hfin : T.faces.Finite) (M : ℕ) (hM : ∀ t, (liftSet K T t Finset.univ).ncard ≤ M) :
    SweptSkeleton K (2 * M) (K.secondSubdivision.Vertices → ℝ) where
  graph :=
    { Adj := fun u v => u ≠ v ∧ {u, v} ∈ T.faces
      symm := ⟨fun u v h => ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  Tri u v w := u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ {u, v, w} ∈ T.faces
  cell t :=
    { Adj := IsLiftedEdge K T t
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  proj := spot K
  pos := edgePos K T hfin M
  mem_stdSimplex _ _ _ h := h.mem_stdSimplex
  pos_eq_zero_iff t p c := (edgePos_mem hT t p).2 c
  pos_map f p hp := edgePos_map f hp
  cell_map f _ _ h hadj := IsLiftedEdge.map hadj (a := f.2) h
  proj_map f _ _ h hadj := spot_relabel K (t := f.1) hadj.mem_stdSimplex h.1
  proj_pos_map f p hp := by
    rw [edgePos_map f hp]
    exact spot_relabel K (t := f.1) (edgePos_mem hT f.1 p).1.1
      (((edgePos_mem hT f.1 p).2 f.2).2 hp)
  adj_proj _ _ _ h := ⟨h.spot_ne, h.pair_mem⟩
  pos_adj t p q h := edgePos_adj hT hM t h
  tri_lift u v w h := by
    obtain ⟨huv, hvw, huw, hs⟩ := h
    obtain ⟨t, π, ρ, l, hl⟩ := exists_lifts_of_mem_faces hT hs
    have edge : ∀ {x x' : K.secondSubdivision.Vertices → ℝ}, x ≠ x' →
        x ∈ ({u, v, w} : Finset _) → x' ∈ ({u, v, w} : Finset _) →
        IsLiftedEdge K T t (l x) (l x') := fun {x x'} hne hx hx' =>
      ⟨fun e => hne ((hl x hx).2.symm.trans ((congrArg (spot K t) e).trans (hl x' hx').2)),
        ⟨π, ρ, (hl x hx).1, (hl x' hx').1⟩, by
          rw [(hl x hx).2, (hl x' hx').2]
          exact T.down_closed hs (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hx'))
            (Finset.insert_nonempty _ _)⟩
    exact ⟨t, l u, l v, l w, edge huv (by simp) (by simp), edge hvw (by simp) (by simp),
      edge huw (by simp) (by simp), (hl u (by simp)).2, (hl v (by simp)).2, (hl w (by simp)).2⟩
  interior_unique t y z h hint t' y' z' h' he he' :=
    IsLiftedEdge.eq_of_interior h hint h' he he'
  face_unique f y z h ha huniq t' y' z' h' he he' :=
    IsLiftedEdge.eq_or_eq_of_face h ha huniq h' he he'
  exists_pos t y y' h hy := exists_edgePos_of_isLiftedEdge hT hM h hy
  edge_lift t y y' h hy := exists_adj_of_isLiftedEdge hT hM h hy
  pos_connected t p q h := reflTransGen_of_edgePos_eq hT h
  proj_eq t t' p q _ h := exists_mem_pointClass_of_spot_eq hT h
  two_neighbours t p q r hb h₁ h₂ h₃ := spot_edgePos_two_neighbours hT hM hrev hb h₁ h₂ h₃
  walks_meet f p q r s G hG hmem hside P R :=
    exists_mem_support_of_lifted hT f p q r s G hG hmem hside P R

end NormalSurfaces
