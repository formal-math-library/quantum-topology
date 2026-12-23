import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.WeightedFaces
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Canon.Other.Proofs.Lemmas.Topology.CircleArcLengths
import Canon.Other.Proofs.Lemmas.Topology.TubeWeights

/-!
# Extending weights over a core of a subdivision

A circle of a subcomplex of faces is the axis of an open tube holding the star of the circle, and
values of paths off the subcomplex vanish on the meridian of the tube. Then the values of the
segments between barycentres are, up to a coboundary, weights that extend over the circle as a
cocycle and wind round it as often as the longitude.

## Main results

* `Canon.exists_coreExtension`
-/

noncomputable section

open Set Topology Finset AffineMap
open scoped unitInterval Real

namespace Canon

open BasedChainComplex (weighted)

/-- A barycentre lies off a face subcomplex all along the segment to the barycentre of a face of
its own that is not in it. -/
theorem lineMap_barycentre_notMem_closedSimplex {V : Type*} [Fintype V] [DecidableEq V]
    {r s C : Finset V} (hs : s.Nonempty) (hrs : r ⊆ s) (hr : ¬r ⊆ C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    lineMap (simplexBarycentre s) (simplexBarycentre r) t ∉ closedSimplex C := by
  obtain ⟨v, hvr, hvC⟩ := Finset.not_subset.1 hr
  intro h
  have h0 := h.2 v hvC
  have hs0 : (0 : ℝ) < (s.card : ℝ)⁻¹ := by
    have := Finset.card_pos.2 hs
    positivity
  have hr0 : (0 : ℝ) < (r.card : ℝ)⁻¹ := by
    have := Finset.card_pos.2 ⟨v, hvr⟩
    positivity
  rw [lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, simplexBarycentre,
    simplexBarycentre, if_pos (hrs hvr), if_pos hvr, smul_eq_mul, smul_eq_mul] at h0
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [hs.ne_empty] at h0
  · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hs0.le, mul_pos ht0 hr0]

/-- A closed simplex is convex. -/
theorem convex_closedSimplex_face {V : Type*} [Fintype V] (s : Finset V) :
    Convex ℝ (closedSimplex s) := fun x hx y hy a b ha hb hab =>
  ⟨convex_stdSimplex ℝ V hx.1 hy.1 ha hb hab, fun v hv => by simp [hx.2 v hv, hy.2 v hv]⟩

/-- A closed simplex mapped injectively into `ℝ` has dimension at most one. -/
theorem card_le_two_of_injOn {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V}
    {f : (V → ℝ) → ℝ} (hf : ContinuousOn f (closedSimplex s)) (hinj : InjOn f (closedSimplex s)) :
    s.card ≤ 2 := by
  by_contra hs
  push Not at hs
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hs
  let e : V → V → ℝ := fun v => Pi.single v 1
  have he : ∀ v ∈ s, e v ∈ closedSimplex s := fun v hv =>
    ⟨single_mem_stdSimplex ℝ v, fun w hw => Pi.single_eq_of_ne
        (fun h : w = v => hw (h.symm ▸ hv)) _⟩
  -- the middle one of three values is taken again on the segment of the other two
  have key : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, q ≠ p → q ≠ r → f (e q) ∈ uIcc (f (e p)) (f (e r)) →
      False := by
    intro p hp q hq r hr hqp hqr hmem
    have hseg : segment ℝ (e p) (e r) ⊆ closedSimplex s := fun x hx => by
      obtain ⟨u, w, hu, hw, huw, rfl⟩ := hx
      exact ⟨convex_stdSimplex ℝ V (he p hp).1 (he r hr).1 hu hw huw, fun v hv => by
        simp [(he p hp).2 v hv, (he r hr).2 v hv]⟩
    obtain ⟨x, hx, hxq⟩ := (((convex_segment (e p) (e r)).isPreconnected.image f
      (hf.mono hseg)).ordConnected.uIcc_subset (mem_image_of_mem f (left_mem_segment ℝ _ _))
        (mem_image_of_mem f (right_mem_segment ℝ _ _))) hmem
    obtain rfl : x = e q := hinj (hseg hx) (he q hq) hxq
    obtain ⟨u, w, -, -, -, h⟩ := hx
    have := congrFun h q
    simp [e, hqp, hqr] at this
  rcases le_total (f (e a)) (f (e b)) with h₁ | h₁ <;>
    rcases le_total (f (e b)) (f (e c)) with h₂ | h₂ <;>
      rcases le_total (f (e a)) (f (e c)) with h₃ | h₃
  all_goals first
    | exact key a ha b hb c hc hab.symm hbc (Set.mem_uIcc.2 (Or.inl ⟨h₁, h₂⟩))
    | exact key a ha b hb c hc hab.symm hbc (Set.mem_uIcc.2 (Or.inr ⟨h₂, h₁⟩))
    | exact key a ha c hc b hb hac.symm hbc.symm (Set.mem_uIcc.2 (Or.inl ⟨h₃, h₂⟩))
    | exact key a ha c hc b hb hac.symm hbc.symm (Set.mem_uIcc.2 (Or.inr ⟨h₂, h₃⟩))
    | exact key b hb a ha c hc hab hac (Set.mem_uIcc.2 (Or.inl ⟨h₁, h₃⟩))
    | exact key b hb a ha c hc hab hac (Set.mem_uIcc.2 (Or.inr ⟨h₃, h₁⟩))

variable {M : Type*} [TopologicalSpace M] {V : Type*} [Fintype V] [LinearOrder V]
  {ι : Type*} [Fintype ι]

open Classical in
/-- The lifts of the edges of a circle on the axis of a tube move along it by one in all. -/
theorem sum_abs_edgeLift_sub_eq_one {face : ι → Finset V} (hface : Function.Injective face)
    (hdown : ∀ s, ∀ t ⊆ face s, t.Nonempty → ∃ r, face r = t)
    {P : Set (V → ℝ)} (hP : P = ⋃ s, closedSimplex (face s)) (h : C(P, M))
    (hinjh : Function.Injective h) {Qb : Finset V} {Φ : C(ℝ × ℂ, M)}
    (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p)
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hcore : range (fun t : ℝ => Φ (t, 0)) = h '' {y | (y : V → ℝ) ∈ closedSimplex Qb})
    (hcard : ∀ t, face t ⊆ Qb → (face t).card ≤ 2)
    (pv pw : {t // (face t).card = 2 ∧ face t ⊆ Qb} → V) (hlt : ∀ t, pv t < pw t)
    (hpair : ∀ t, face t.1 = {pv t, pw t}) (ℓ : {t // (face t).card = 2 ∧ face t ⊆ Qb} → C(I, ℝ))
    (hℓ : ∀ t (a : I), ∃ y : P, (y : V → ℝ) =
      lineMap (Pi.single (pv t) 1 : V → ℝ) (Pi.single (pw t) 1 : V → ℝ) (a : ℝ) ∧
        Φ (ℓ t a, 0) = h y)
    (hℓinj : ∀ t, Function.Injective fun a => (ℓ t a : UnitAddCircle)) :
    ∑ t, |ℓ t 1 - ℓ t 0| = 1 := by
  let E : ι → Prop := fun t => (face t).card = 2 ∧ face t ⊆ Qb
  have hline : ∀ (t : {t // E t}) (a : I),
      lineMap (Pi.single (pv t) 1 : V → ℝ) (Pi.single (pw t) 1 : V → ℝ) (a : ℝ) ∈
        closedSimplex (face t.1) := fun t a =>
    (convex_closedSimplex_face (face t.1)).lineMap_mem
      ⟨single_mem_stdSimplex ℝ _, fun x hx => Pi.single_eq_of_ne
        (fun e => hx (by simp [hpair, e])) _⟩
      ⟨single_mem_stdSimplex ℝ _, fun x hx => Pi.single_eq_of_ne
        (fun e => hx (by simp [hpair, e])) _⟩ a.2
  replace hℓ : ∀ (t : {t // E t}) (a : I), Φ (ℓ t a, 0) =
      h ⟨_, (hP ▸ mem_iUnion_of_mem t.1 (hline t a))⟩ :=
    fun t a => by
      obtain ⟨y, hy, e⟩ := hℓ t a
      exact e.trans (congrArg h (Subtype.ext hy))
  have hpoint : ∀ (t : {t // E t}) (a : I), ∀ v ∉ face t,
      lineMap (Pi.single (pv t) 1 : V → ℝ) (Pi.single (pw t) 1 : V → ℝ) (a : ℝ) v = 0 :=
    fun t a => (hline t a).2
  refine sum_abs_lift_sub_eq_one ℓ hℓinj
    (Z := (fun r : ℝ => (r : UnitAddCircle)) '' {r ∈ Ico (0 : ℝ) 1 |
      ∃ v, ∃ y : P, (y : V → ℝ) = Pi.single v 1 ∧ Φ (r, 0) = h y})
    ((Set.Finite.image _) ?_) ?_ ?_
  · refine Set.Finite.subset (Set.finite_iUnion fun v : V => (Set.Subsingleton.finite
      (s := {r ∈ Ico (0 : ℝ) 1 | ∃ y : P, (y : V → ℝ) = Pi.single v 1 ∧ Φ (r, 0) = h y}) ?_))
      fun r ⟨hr, v, hv⟩ => mem_iUnion.2 ⟨v, hr, hv⟩
    rintro r ⟨hr, y, hy, hry⟩ r' ⟨hr', y', hy', hry'⟩
    rw [show y' = y from Subtype.ext (hy'.trans hy.symm)] at hry'
    obtain ⟨-, k, hk⟩ := hinj _ _ (hry.trans hry'.symm)
    simp only at hk
    have h1 : -1 < (k : ℝ) := by linarith [hr.2, hr'.1]
    have h2 : (k : ℝ) < 1 := by linarith [hr.1, hr'.2]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
    exact hk.symm
  · intro x hx
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, hyQ, hy⟩ := hcore.le (mem_range_self r)
    obtain ⟨s, hs⟩ := mem_iUnion.1 (hP.le y.2)
    let S := univ.filter fun v => (y : V → ℝ) v ≠ 0
    have hSs : S ⊆ face s := fun v hv =>
      by_contra fun h' => (Finset.mem_filter.1 hv).2 (hs.2 v h')
    have hSQ : S ⊆ Qb := fun v hv =>
      by_contra fun h' => (Finset.mem_filter.1 hv).2 (hyQ.2 v h')
    have hS0 : S.Nonempty := by
      obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero
        (by rw [hs.1.2]; exact one_ne_zero : ∑ v, (y : V → ℝ) v ≠ 0)
      exact ⟨v, by simp [S, hv]⟩
    obtain ⟨t, ht⟩ := hdown s S hSs hS0
    have hyS : (y : V → ℝ) ∈ closedSimplex S :=
      ⟨hs.1, fun v hv => by simpa [S] using hv⟩
    have h12 : S.card = 1 ∨ S.card = 2 := by
      have := hcard t (ht ▸ hSQ)
      rw [ht] at this
      have := Finset.card_pos.2 hS0
      omega
    rcases h12 with h1 | h2
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
      refine absurd ⟨Int.fract r, ⟨⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, v, y, ?_, ?_⟩, ?_⟩ hx
      · have hsum : (y : V → ℝ) v = 1 := by
          rw [← hyS.1.2, Finset.sum_eq_single v (fun w _ hw => hyS.2 w (by simp [hv, hw]))
            (fun h => absurd (Finset.mem_univ v) h)]
        funext w
        by_cases hw : w = v
        · subst hw; simpa using hsum
        · simp [hw, hyS.2 w (by simp [hv, hw])]
      · rw [hy, show Int.fract r = r + ((-⌊r⌋ : ℤ) : ℝ) by
          rw [Int.fract]; push_cast; ring]
        exact hper (r, 0) _
      · show ((Int.fract r : ℝ) : UnitAddCircle) = _
        rw [show Int.fract r = r - ⌊r⌋ from rfl, AddCircle.coe_sub]
        refine sub_eq_self.2 ((AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨⌊r⌋, by simp⟩)
    · have hE : E t := ⟨ht ▸ h2, ht ▸ hSQ⟩
      have hd := hpair ⟨t, hE⟩
      rw [show face t = S from ht] at hd
      have hy01 := fun v => hyS.1.1 v
      have hsum : (y : V → ℝ) (pv ⟨t, hE⟩) + (y : V → ℝ) (pw ⟨t, hE⟩) = 1 := by
        rw [← Finset.sum_pair (hlt ⟨t, hE⟩).ne, ← hd, ← hyS.1.2]
        exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hyS.2 v hv
      refine ⟨⟨t, hE⟩, ⟨(y : V → ℝ) (pw ⟨t, hE⟩), hy01 _,
        by linarith [hy01 (pv ⟨t, hE⟩)]⟩, tube_coe_fst_eq hinj (p := (_, 0)) (q := (r, 0)) ?_⟩
      rw [hℓ, ← hy]
      refine congrArg h (Subtype.ext (funext fun v => ?_))
      simp only [lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hv : v ∈ S
      · rw [hd, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · simp [(hlt ⟨t, hE⟩).ne]
          linarith
        · simp [(hlt ⟨t, hE⟩).ne']
      · rw [hyS.2 v hv]
        simp only [hd, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hv.1, hv.2]
  · intro t t' htt
    refine ((Set.toFinite ({ℓ t 0, ℓ t 1} : Set ℝ)).image
      fun r : ℝ => (r : UnitAddCircle)).subset ?_
    rintro _ ⟨⟨a, rfl⟩, ⟨b, hba⟩⟩
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      (show ((ℓ t' b - ℓ t a : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub]; exact sub_eq_zero.2 hba)
    simp only [zsmul_eq_mul, mul_one] at hk
    have hpt := congrArg Subtype.val (hinjh ((hℓ t a).symm.trans
      ((hper (ℓ t a, 0) k).symm.trans ((congrArg (fun r => Φ (r, 0))
        (show ℓ t a + k = ℓ t' b by linarith)).trans (hℓ t' b)))))
    -- a vertex of `t` that is no vertex of `t'` has coordinate zero
    have hne' : ¬face t.1 ⊆ face t'.1 := fun hsub' => htt (Subtype.ext (hface
      (Finset.eq_of_subset_of_card_le hsub' (by rw [t.2.1, t'.2.1]))))
    obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 hne'
    have h0 : lineMap (Pi.single (pv t) 1 : V → ℝ) (Pi.single (pw t) 1 : V → ℝ) (a : ℝ) v = 0 :=
      (congrFun hpt v).trans (hpoint t' b v hv')
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp [lineMap_apply_module, (hlt t).ne] at h0
      refine ⟨_, Or.inr rfl, ?_⟩
      rw [show a = 1 from Subtype.ext (by rw [Set.Icc.coe_one]; linarith)]
    · simp [lineMap_apply_module, (hlt t).ne'] at h0
      refine ⟨_, Or.inl rfl, ?_⟩
      rw [show a = 0 from Subtype.ext (by simpa using h0)]

open Classical in
/-- Segment values off a subcomplex that vanish on the meridian of a tube about one of its
circles are, up to a coboundary, a cocycle on the star of the circle whose sum over the edges of
the circle, run along the tube, is the value of the longitude. -/
theorem exists_coreExtension {face : ι → Finset V} (hface : Function.Injective face)
    (hne : ∀ s, (face s).Nonempty)
    (hdown : ∀ s, ∀ t ⊆ face s, t.Nonempty → ∃ r, face r = t)
    {d : ι → ι → ℤ} (hsub : ∀ r s, d r s ≠ 0 → face r ⊆ face s)
    (hedge : ∀ t v w, v < w → face t = {v, w} →
      (∀ x, face x = {w} → d x t = 1) ∧ ∀ x, face x = {v} → d x t = -1)
    {P : Set (V → ℝ)} (hP : P = ⋃ s, closedSimplex (face s)) (h : C(P, M))
    (hinjh : Function.Injective h) {C Qb : Finset V} (hQC : Qb ⊆ C) {Φ : C(ℝ × ℂ, M)}
    (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p) (hopen : IsOpenMap Φ)
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ h '' {y | (y : V → ℝ) ∈ closedSimplex C})
    (hcore : range (fun t : ℝ => Φ (t, 0)) = h '' {y | (y : V → ℝ) ∈ closedSimplex Qb})
    (hstar : ∀ s, (∃ v ∈ face s, v ∈ Qb) →
      ∀ y : P, (y : V → ℝ) ∈ closedSimplex (face s) → h y ∈ range Φ)
    (val : ∀ ⦃x y : ↥(h '' {y | (y : V → ℝ) ∈ closedSimplex C})ᶜ⦄, Path x y → ℝ)
    (htrans : ∀ ⦃x y z : ↥(h '' {y | (y : V → ℝ) ∈ closedSimplex C})ᶜ⦄ (p : Path x y)
        (q : Path y z), val (p.trans q) = val p + val q)
    (hhom : ∀ ⦃x y : ↥(h '' {y | (y : V → ℝ) ∈ closedSimplex C})ᶜ⦄ (p q : Path x y),
        p.Homotopic q → val p = val q) {c : ℝ}
    (hc : ∀ (x y : ↥(h '' {y | (y : V → ℝ) ∈ closedSimplex C})ᶜ)
      (γ : Path x y), (∀ t : I, (γ t : M) = Φ ((t : ℝ), 1)) → val γ = c)
    (hm : ∀ (x y : ↥(h '' {y | (y : V → ℝ) ∈ closedSimplex C})ᶜ)
      (γ : Path x y),
      (∀ t : I, (γ t : M) = Φ (0, Complex.exp (2 * π * t * Complex.I))) → val γ = 0)
    (g : ι → ι → ℝ)
    (hg : ∀ r s, (∃ v ∈ face s, v ∈ Qb) → face r ⊆ face s → ¬face r ⊆ C →
      ∀ (x y : ↥(h '' {y | (y : V → ℝ) ∈ closedSimplex C})ᶜ)
        (γ : Path x y), (∀ t : I, ∃ z : P,
        (z : V → ℝ) = lineMap (simplexBarycentre (face s)) (simplexBarycentre (face r)) (t : ℝ) ∧
          (γ t : M) = h z) → g r s = val γ) :
    ∃ (u : ι → ι → ℝ) (φ : ι → ℝ) (e : ι → ℝ),
      (∀ t, ¬face t ⊆ C → e t = 0) ∧
      (∀ x t t' s, (face x).card = 1 → face x ⊆ Qb → d x t ≠ 0 → d t s ≠ 0 → d x t' ≠ 0 →
        d t' s ≠ 0 → u x t + u t s = u x t' + u t' s) ∧
      (∀ x t s, face x ⊆ Qb → d x t ≠ 0 → ¬face t ⊆ C → d t s ≠ 0 →
        g t s = u t s + (φ s - φ t)) ∧
      (∀ t, ¬((face t).card = 2 ∧ face t ⊆ Qb) → e t = 0) ∧
      (∀ t v w, v < w → face t = {v, w} → face t ⊆ Qb → ∀ θ : C(I, ℝ),
        (∀ (a : I) (z : P), (z : V → ℝ) = lineMap (Pi.single v 1 : V → ℝ)
          (Pi.single w 1 : V → ℝ) (a : ℝ) →
          Φ (θ a, 0) = h z) → e t = if θ 0 < θ 1 then 1 else -1) ∧
      ∑ x with (face x).card = 1 ∧ face x ⊆ Qb, ∑ t with (face t).card = 2,
        weighted d u x t * e t = c := by
  have hA : ∀ s, Convex ℝ (closedSimplex (face s)) := fun s => convex_closedSimplex_face (face s)
  have hAP : ∀ s, closedSimplex (face s) ⊆ P := fun s => hP ▸ subset_iUnion_of_subset s subset_rfl
  have hb : ∀ s, simplexBarycentre (face s) ∈ closedSimplex (face s) := fun s =>
    (simplexBarycentre_mem_openSimplex (hne s)).1
  have hmono : ∀ r s, closedSimplex (face r) ⊆ closedSimplex (face s) → face r ⊆ face s :=
    fun r s hrs v hv => by
      by_contra hvs
      exact ((simplexBarycentre_mem_openSimplex (hne r)).2 v hv).ne' ((hrs (hb r)).2 v hvs)
  -- the weights on the star
  obtain ⟨u, φ, hu, hgu, hul⟩ := exists_tubeWeights
    (star := fun s => ∃ v ∈ face s, v ∈ Qb) (off := fun s => ¬face s ⊆ C) hper hopen hinj
    (fun t => by
      obtain ⟨y, hy, e⟩ := hcore.le (mem_range_self t)
      exact ⟨y, closedSimplex_mono hQC hy, e⟩)
    hoffC val htrans hhom hc hm h (fun s => closedSimplex (face s)) hA hAP
    (fun s => simplexBarycentre (face s)) hb hstar
    (fun r s hrs hr y hy ⟨y', hy', e⟩ => by
      rw [segment_eq_image_lineMap] at hy
      obtain ⟨a, ha, hay⟩ := hy
      refine lineMap_barycentre_notMem_closedSimplex (hne s) (hmono r s hrs) hr ha ?_
      rw [hay, ← hinjh e]
      exact hy')
    g (fun r s hs hrs => hg r s hs (hmono r s hrs))
  -- lifts of the edges of the circle
  let E : ι → Prop := fun t => (face t).card = 2 ∧ face t ⊆ Qb
  have hlift : ∀ t, face t ⊆ Qb → ∃ L : C(closedSimplex (face t), ℝ),
      ∀ a, Φ (L a, 0) = h ⟨a, hAP t a.2⟩ := by
    intro t ht
    have : ContractibleSpace (closedSimplex (face t)) := (hA t).contractibleSpace ⟨_, hb t⟩
    have : LocallyPathConnectedSpace (closedSimplex (face t)) := (hA t).locallyPathConnectedSpace
    have hax : ∀ a : closedSimplex (face t), ∃ r : ℝ, Φ (r, 0) = h ⟨a, hAP t a.2⟩ := fun a =>
      hcore.ge (mem_image_of_mem h (show (⟨a, hAP t a.2⟩ : P) ∈ {y : P | (y : V → ℝ) ∈ _} from
        closedSimplex_mono ht a.2))
    obtain ⟨ℓ, hℓ⟩ := exists_tube_lift hper hopen hinj
      (h.comp ⟨fun a : closedSimplex (face t) => (⟨a, hAP t a.2⟩ : P),
        continuous_inclusion (hAP t)⟩)
      (range_subset_iff.2 fun a => ⟨_, (hax a).choose_spec⟩)
    refine ⟨ContinuousMap.fst.comp ℓ, fun a => ?_⟩
    obtain ⟨r, hr⟩ := hax a
    show Φ ((ℓ a).1, 0) = _
    rw [show ((ℓ a).1, (0 : ℂ)) = ℓ a from
      Prod.ext rfl ((hinj _ _ (hr.trans (hℓ a).symm)).1.symm), hℓ]
    rfl
  choose! L hL using hlift
  -- so the simplices of the circle are edges and vertices
  have hcard : ∀ t, face t ⊆ Qb → (face t).card ≤ 2 := by
    intro t ht
    let f : (V → ℝ) → ℝ := fun x => if hx : x ∈ closedSimplex (face t) then L t ⟨x, hx⟩ else 0
    have hfr : (closedSimplex (face t)).domRestrict f = L t :=
      funext fun a => by simp [f]
    refine card_le_two_of_injOn (f := f) ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict, hfr]
      exact (L t).continuous
    · intro a ha b hb' hab
      simp only [f, dif_pos ha, dif_pos hb'] at hab
      exact congrArg Subtype.val (hinjh ((hL t ht ⟨a, ha⟩).symm.trans
        ((congrArg (fun r => Φ (r, 0)) hab).trans (hL t ht ⟨b, hb'⟩))))
  have hline : ∀ t v w, face t = {v, w} → ∀ a : I,
      lineMap (Pi.single v 1 : V → ℝ) (Pi.single w 1 : V → ℝ) (a : ℝ) ∈ closedSimplex (face t) :=
    fun t v w hvw a => (hA t).lineMap_mem
      ⟨single_mem_stdSimplex ℝ v, fun x hx => Pi.single_eq_of_ne
        (fun e => hx (by simp [hvw, e])) _⟩
      ⟨single_mem_stdSimplex ℝ w, fun x hx => Pi.single_eq_of_ne
        (fun e => hx (by simp [hvw, e])) _⟩ a.2
  -- the ends and the lifts of the edges
  have hends : ∀ t : {t // E t}, ∃ v w, v < w ∧ face t = {v, w} := fun t => by
    obtain ⟨v, w, hvw, ht⟩ := Finset.card_eq_two.1 t.2.1
    rcases lt_or_gt_of_ne hvw with hl | hl
    exacts [⟨v, w, hl, ht⟩, ⟨w, v, hl, ht.trans (Finset.pair_comm v w)⟩]
  choose pv pw hlt hpair using hends
  let ℓ : {t // E t} → C(I, ℝ) := fun t => (L t).comp
    ⟨fun a => ⟨_, hline t _ _ (hpair t) a⟩,
      (lineMap_continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hℓ : ∀ t (a : I), Φ (ℓ t a, 0) = h ⟨_, hAP _ (hline t _ _ (hpair t) a)⟩ :=
    fun t a => hL t t.2.2 _
  let e : ι → ℝ := fun t => if ht : E t then (if ℓ ⟨t, ht⟩ 0 < ℓ ⟨t, ht⟩ 1 then 1 else -1) else 0
  have hℓinj : ∀ t, Function.Injective fun a => (ℓ t a : UnitAddCircle) := by
    intro t a b hab
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      (show ((ℓ t b - ℓ t a : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub]; exact sub_eq_zero.2 hab.symm)
    simp only [zsmul_eq_mul, mul_one] at hk
    have h' := congrArg Subtype.val (hinjh ((hℓ t a).symm.trans ((hper (ℓ t a, 0) k).symm.trans
      ((congrArg (fun r => Φ (r, 0)) (show ℓ t a + k = ℓ t b by linarith)).trans (hℓ t b)))))
    simp only [lineMap_apply_module] at h'
    have := congrFun h' (pw t)
    simp [(hlt t).ne'] at this
    exact Subtype.ext this
  -- they make up the circle
  have hlen : ∑ t : {t // E t}, |ℓ t 1 - ℓ t 0| = 1 :=
    sum_abs_edgeLift_sub_eq_one hface hdown hP h hinjh hper hinj hcore hcard pv pw hlt hpair ℓ
      (fun t a => ⟨_, rfl, hℓ t a⟩) hℓinj
  refine ⟨u, fun s => -φ s, e, fun t ht => dif_neg fun hE : E t => ht (hE.2.trans hQC),
    fun x t t' s hx hxQ h₁ h₂ h₃ h₄ => ?_, fun x t s hxQ h₁ ht h₂ => ?_,
    fun t ht => dif_neg ht, fun t v w hvw ht htQ θ hθ => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hne x
    have hst : ∀ {t}, face x ⊆ face t → ∃ v ∈ face t, v ∈ Qb :=
      fun hxt => ⟨v, hxt hv, hxQ hv⟩
    rw [hu x t s (hst (hsub _ _ h₁)) (hst ((hsub _ _ h₁).trans (hsub _ _ h₂)))
        (closedSimplex_mono (hsub _ _ h₁)) (closedSimplex_mono (hsub _ _ h₂)),
      hu x t' s (hst (hsub _ _ h₃)) (hst ((hsub _ _ h₁).trans (hsub _ _ h₂)))
        (closedSimplex_mono (hsub _ _ h₃)) (closedSimplex_mono (hsub _ _ h₄))]
  · obtain ⟨v, hv⟩ := hne x
    rw [hgu t s ⟨v, hsub _ _ h₂ (hsub _ _ h₁ hv), hxQ hv⟩
      (closedSimplex_mono (hsub _ _ h₂)) ht]
    ring
  · have hE : E t := ⟨by rw [ht, Finset.card_pair hvw.ne], htQ⟩
    simp only [e, dif_pos hE]
    have hp := hpair ⟨t, hE⟩
    rw [show face t = {v, w} from ht] at hp
    have hlt' := hlt ⟨t, hE⟩
    have hv : pv ⟨t, hE⟩ = v ∧ pw ⟨t, hE⟩ = w := by
      have h1 : pv ⟨t, hE⟩ ∈ ({v, w} : Finset V) := by simp [hp]
      have h2 : pw ⟨t, hE⟩ ∈ ({v, w} : Finset V) := by simp [hp]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hlt'
      exacts [(lt_irrefl _ hlt').elim, ⟨h1, h2⟩, (lt_asymm hvw hlt').elim,
        (lt_irrefl _ hlt').elim]
    have := tubeLift_fst_sub_eq hinj (A := I) (ℓ := fun a => (ℓ ⟨t, hE⟩ a, (0 : ℂ)))
      (ℓ' := fun a => (θ a, (0 : ℂ))) (by fun_prop) (by fun_prop)
      (fun a => (hℓ ⟨t, hE⟩ a).trans (hθ a _ (by simp [hv.1, hv.2])).symm) 1 0
    simp only [show ℓ ⟨t, hE⟩ 0 < ℓ ⟨t, hE⟩ 1 ↔ θ 0 < θ 1 by
      constructor <;> intro <;> linarith]
  · -- the sum
    have hweight : ∀ t : {t // E t}, ∑ x with (face x).card = 1 ∧ face x ⊆ Qb,
        weighted d u x t.1 = c * (ℓ t 1 - ℓ t 0) := by
      intro t
      obtain ⟨xw, hxw⟩ := hdown t {pw t} (by simp [hpair]) (by simp)
      obtain ⟨xv, hxv⟩ := hdown t {pv t} (by simp [hpair]) (by simp)
      have hxne : xv ≠ xw := fun h' => (hlt t).ne (by simpa [hxv, hxw] using congrArg face h')
      rw [Finset.sum_eq_add_of_mem xv xw (by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hxv], ?_⟩
          rw [hxv]; exact (Finset.subset_of_eq rfl).trans ((by simp [hpair] :
            ({pv t} : Finset V) ⊆ face t.1).trans t.2.2)) (by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hxw], ?_⟩
          rw [hxw]; exact ((by simp [hpair] : ({pw t} : Finset V) ⊆ face t.1).trans t.2.2))
        hxne ?_]
      · simp only [weighted]
        rw [(hedge t _ _ (hlt t) (hpair t)).1 xw hxw, (hedge t _ _ (hlt t) (hpair t)).2 xv hxv]
        have hstar' : ∃ v ∈ face t.1, v ∈ Qb :=
          ⟨pv t, by simp [hpair], t.2.2 (by simp [hpair])⟩
        have hval : ∀ x v, face x = {v} → ∀ hvt : v ∈ face t.1, u x t.1 =
            c * (L t.1 ⟨Pi.single v 1, ⟨single_mem_stdSimplex ℝ v, fun y hy =>
              Pi.single_eq_of_ne (fun e' => hy (by rw [e']; exact hvt)) _⟩⟩ -
              L t.1 ⟨simplexBarycentre (face t.1), hb t.1⟩) := by
          intro x v hx hvt
          have hsub' : face x ⊆ face t.1 := by simp [hx, hvt]
          have hmem : ∀ a : I, lineMap (simplexBarycentre (face t.1)) (simplexBarycentre (face x))
              (a : ℝ) ∈ closedSimplex (face t.1) := fun a =>
            (hA t.1).lineMap_mem (hb t.1) (closedSimplex_mono hsub' (hb x)) a.2
          rw [hul x t.1 hstar' (closedSimplex_mono hsub') (fun a => (L t.1 ⟨_, hmem a⟩, 0))
            (((L t.1).continuous.comp ((lineMap_continuous.comp
              continuous_subtype_val).subtype_mk hmem)).prodMk continuous_const)
            fun a z hz => (hL t.1 t.2.2 ⟨_, hmem a⟩).trans (congrArg h (Subtype.ext hz.symm))]
          have hbx : simplexBarycentre (face x) = Pi.single v (1 : ℝ) := by
            funext y; simp [simplexBarycentre, hx, Pi.single_apply]
          simp [hbx]
        rw [hval xw _ hxw (by simp [hpair]), hval xv _ hxv (by simp [hpair])]
        have h0 : ℓ t 0 = L t.1 ⟨Pi.single (pv t) 1, by
            simpa using hline t _ _ (hpair t) 0⟩ := congrArg (L t.1) (Subtype.ext (by simp))
        have h1 : ℓ t 1 = L t.1 ⟨Pi.single (pw t) 1, by
            simpa using hline t _ _ (hpair t) 1⟩ := congrArg (L t.1) (Subtype.ext (by simp))
        rw [h0, h1]
        push_cast
        ring
      · intro x hx h'
        obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hx).2.1
        by_cases hd0 : d x t.1 = 0
        · simp [weighted, hd0]
        · have := hsub _ _ hd0
          rw [hv, Finset.singleton_subset_iff, hpair, Finset.mem_insert,
            Finset.mem_singleton] at this
          rcases this with rfl | rfl
          exacts [(h'.1 (hface (hv.trans hxv.symm))).elim, (h'.2 (hface (hv.trans hxw.symm))).elim]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [← Finset.sum_filter_of_ne (p := E) (s := univ.filter fun t => (face t).card = 2)
      fun t _ ht => by_contra fun hE => ht (by simp [e, hE]), Finset.filter_filter,
      Finset.sum_subtype (p := E) _ (fun t => by simp [E]) _]
    rw [Finset.sum_congr rfl fun t _ => show _ = c * |ℓ t 1 - ℓ t 0| from ?_, ← Finset.mul_sum,
      hlen, mul_one]
    rw [hweight t, show e t.1 = if ℓ t 0 < ℓ t 1 then 1 else -1 from dif_pos t.2]
    split_ifs with hl
    · rw [abs_of_pos (sub_pos.2 hl)]; ring
    · rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 hl))]; ring

end Canon

end
