/-
Lemmas only: a generator to which no positive disc leads from the upper arcs.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.EdgeTurns
import Canon.Lemmas.FloerAnalysis.SURG.WindingRadius
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns

/-!
# Exits from the halves of circles

The entries of a generator `x` of two families of circles `a`, `b` divide an arc of each circle `b`
into two halves.  Let an exit lead from each half, just beside `x`, to the basepoint: a connected
set off the circles `a` that crosses the arcs only on halves of greater rank.  Then no disc of
multiplicity zero at the basepoint and with positive domain leads to `x` from another generator on
the arcs, if its boundary does not run round the circles `b`: on the last half along which it runs
the domain is zero on one side and negative on the other.

## Main definitions

* `RefinedNotions.OpenBookClass.IsExit`: a set that leads from a half to the basepoint.

## Main results

* `RefinedNotions.OpenBookClass.hasValueNear_eq`: a value near the points of a connected set.
* `RefinedNotions.OpenBookClass.exists_turns`: the boundary of a class between generators on arcs.
* `RefinedNotions.OpenBookClass.eq_of_forall_exists_isExit`: the generator is `x`.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Real Manifold Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Circle → S}

/-- A function that has a value near each point of a connected set has one value there. -/
theorem hasValueNear_eq {f : S → ℤ} {C : Set S} (hC : IsPreconnected C)
    (h : ∀ p ∈ C, ∃ c, HasValueNear a b f p c) {p q : S} (hp : p ∈ C) (hq : q ∈ C) {c c' : ℤ}
    (hc : HasValueNear a b f p c) (hc' : HasValueNear a b f q c') : c = c' := by
  classical
  have huniq : ∀ {p : S} {c c' : ℤ}, HasValueNear a b f p c → HasValueNear a b f p c' → c = c' := by
    intro p c c' h h'
    obtain ⟨z, ⟨h1, h2⟩, hz⟩ := mem_closure_iff_nhds.1 h.2 _ (h.1.and h'.1)
    exact (h1 hz).symm.trans (h2 hz)
  let v : S → ℤ := fun p => if h : ∃ c, HasValueNear a b f p c then h.choose else 0
  have hv : ∀ {p c}, HasValueNear a b f p c → v p = c := fun {p c} h => by
    have h' : ∃ c, HasValueNear a b f p c := ⟨c, h⟩
    simp only [v, dif_pos h']
    exact huniq h'.choose_spec h
  rw [← hv hc, ← hv hc']
  refine hC.constant (fun r hr => ?_) hp hq
  obtain ⟨e, he⟩ := h r hr
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds he.1.eventually_nhds] with z hz hez
  obtain ⟨e', he'⟩ := h z hz
  rw [hv he, hv he']
  exact huniq he' ⟨hez, he'.2⟩

variable [ChartedSpace ℂ S] {R : Type*} [LinearOrder R] {t : Fin d → ℝ} {P : Fin d → Set ℝ}
  {r : Fin d → SignType → R} {w : S}

/-- The set `C` is an *exit* to the point `w` from the half of the circle `b j` on the side `s` of
the angle `t j`: it is connected, misses the circles `a`, begins beside a point of this half up to
which there is no circle `a`, on the left as seen from the angle `t j`, and meets the arcs `P l` of
the circles `b l` only on halves of greater rank. -/
structure IsExit (a b : Fin d → Circle → S) (t : Fin d → ℝ) (P : Fin d → Set ℝ)
    (r : Fin d → SignType → R) (w : S) (j : Fin d) (s : SignType) (C : Set S) : Prop where
  isPreconnected : IsPreconnected C
  mem : w ∈ C
  notMem : ∀ p ∈ C, ∀ i, p ∉ range (a i)
  exists_start : ∃ e : ℝ, SignType.sign (e - t j) = s ∧
    (∀ θ ∈ uIcc (t j) e, θ ≠ t j → ∀ i, b j (Circle.exp θ) ∉ range (a i)) ∧
    ∃ᶠ δ in 𝓝[>] (0 : ℝ), sidePoint (b j) e (s * δ) ∈ C
  lt_rank : ∀ l, ∀ θ ∈ P l, b l (Circle.exp θ) ∈ C → r j s < r l (SignType.sign (θ - t l))

/-- In an interval of one turn an angle is passed only by the paths round it. -/
theorem crossCount_of_mem_Ico {τ θ u v : ℝ} (hθ : θ ∈ Ico τ (τ + 2 * π))
    (hu : u ∈ Ico τ (τ + 2 * π)) (hv : v ∈ Ico τ (τ + 2 * π)) :
    crossCount θ u v = (if θ ≤ v then 1 else 0) - if θ ≤ u then 1 else 0 := by
  have h := Surgery.crossCount_zero_left (θ := θ - u) (t := v - u)
    (abs_lt.2 ⟨by linarith [hθ.1, hu.2], by linarith [hθ.2, hu.1]⟩)
    (abs_lt.2 ⟨by linarith [hv.1, hθ.2], by linarith [hv.2, hθ.1]⟩)
  simpa [crossCount, sub_le_sub_iff_right, sub_nonpos] using h

variable [RiemannSurface S] [Nonempty S] {y : SymmetricProductSpace S d}

/-- **The boundary of a class between generators on the arcs** runs along each circle `b k` between
two points of its arc and `m k` times round it; so the domain jumps. -/
theorem exists_turns (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y
      (SymmetricProductSpace.mk fun k => b k (Circle.exp (t k)))} {g : S → ℤ}
    (hg : IsDomain (range ∘ a) (range ∘ b) ψ g)
    (hy : ∃ q, SymmetricProductSpace.mk q = y ∧ ∀ k, ∃ l, ∃ θ ∈ P l, q k = b l (Circle.exp θ)) :
    ∃ (φ : Fin d → ℝ) (m : Fin d → ℤ), (∀ k, φ k ∈ P k) ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (φ k))) = y ∧
      (∀ k, ∃ i, b k (Circle.exp (φ k)) ∈ range (a i)) ∧
      (∀ k, ∃ i, b k (Circle.exp (t k)) ∈ range (a i)) ∧
      ∀ k θ, (∀ i, b k (Circle.exp θ) ∉ range (a i)) →
        HasJump g (b k) θ (crossCount θ (t k) (φ k) + m k) := by
  obtain ⟨u, u', s₁, t₁, huy, hux, hs₁, ht₁, -, hj⟩ := exists_boundary_jumps ha hb hg
  obtain ⟨q, hq, hqP⟩ := hy
  have hs : ∀ k, ∃ m : ℤ, t k = s₁ k + m * (2 * π) := fun k =>
    Circle.exp_eq_exp.1 (congrFun ((isClosedEmbedding_mk_curves hb).injective
      (a₁ := fun k => Circle.exp (t k)) (a₂ := fun k => Circle.exp (s₁ k)) hs₁.symm) k)
  have ht : ∀ k, ∃ θ ∈ P k, ∃ m : ℤ, t₁ k = θ + m * (2 * π) := fun k => by
    obtain ⟨e, he⟩ := (mk_fibres _ _).1 (hq.trans ht₁.symm)
    obtain ⟨l, θ, hθ, hl⟩ := hqP (e k)
    have h : b k (Circle.exp (t₁ k)) = b l (Circle.exp θ) := (congrFun he k).trans hl
    obtain rfl : k = l := by
      by_contra hkl
      exact disjoint_left.1 (hb.disjoint hkl) (mem_range_self _) ⟨_, h.symm⟩
    exact ⟨θ, hθ, Circle.exp_eq_exp.1 (hb.injective k h)⟩
  choose m hm using hs
  choose φ hφ n hn using ht
  have hφy : SymmetricProductSpace.mk (fun k => b k (Circle.exp (φ k))) = y := by
    rw [← ht₁]
    exact congrArg _ (funext fun k => congrArg (b k) (Circle.exp_eq_exp.2 ⟨n k, hn k⟩).symm)
  refine ⟨φ, fun k => m k + n k, hφ, hφy, fun k => ?_, fun k => ?_, fun k θ h => ?_⟩
  · obtain ⟨e, he⟩ := (mk_fibres _ _).1 (huy.trans hφy.symm)
    exact ⟨e k, _, (congrFun he k).symm⟩
  · obtain ⟨e, he⟩ := (mk_fibres _ _).1 hux
    exact ⟨e k, _, (congrFun he k).symm⟩
  · have h1 := DomainDetermines.crossCount_add_int_mul θ (s₁ k) (m k)
    have h2 := DomainDetermines.crossCount_add_int_mul θ (φ k) (n k)
    rw [← hm] at h1
    rw [← hn] at h2
    have h3 := hj k θ h
    rwa [← crossCount_add _ _ (t k), ← crossCount_add _ (t k) (φ k), h1, h2, add_left_comm] at h3

/-- **No positive disc leads to `x`** from another generator on the arcs, when every half has an
exit to a point at which its domain is zero and the domain does not jump at the angles `τ`. -/
theorem eq_of_forall_exists_isExit (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y
      (SymmetricProductSpace.mk fun k => b k (Circle.exp (t k)))} {g : S → ℤ}
    (hg : IsDomain (range ∘ a) (range ∘ b) ψ g)
    (hpos : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), 0 ≤ g p)
    (hw : w ∈ offCurves (range ∘ a) (range ∘ b)) (hw0 : g w = 0) {τ : Fin d → ℝ}
    (hP : ∀ l, (P l).OrdConnected) (hPτ : ∀ l, P l ⊆ Ioo (τ l) (τ l + 2 * π))
    (ht : ∀ l, t l ∈ P l) (hτ : ∀ l i, b l (Circle.exp (τ l)) ∉ range (a i))
    (hjump : ∀ l, HasJump g (b l) (τ l) 0)
    (hy : ∃ q, SymmetricProductSpace.mk q = y ∧ ∀ k, ∃ l, ∃ θ ∈ P l, q k = b l (Circle.exp θ))
    (hexit : ∀ j, ∀ θ ∈ P j, θ ≠ t j → (∃ i, b j (Circle.exp θ) ∈ range (a i)) →
      ∃ C, IsExit a b t P r w j (SignType.sign (θ - t j)) C) :
    y = SymmetricProductSpace.mk fun k => b k (Circle.exp (t k)) := by
  have hIco : ∀ l, ∀ θ ∈ P l, θ ∈ Ico (τ l) (τ l + 2 * π) := fun l θ h =>
    Ioo_subset_Ico_self (hPτ l h)
  have hπ := Real.two_pi_pos
  obtain ⟨φ, m, hφ, hφy, hya, hxa, hj⟩ := exists_turns ha hb hg hy
  have hm : ∀ k, m k = 0 := fun k => by
    have h := (hj k (τ k) (hτ k)).unique (hjump k)
    rwa [crossCount_of_mem_Ico ⟨le_rfl, by linarith⟩ (hIco k _ (ht k))
      (hIco k _ (hφ k)), if_pos (hIco k _ (ht k)).1, if_pos (hIco k _ (hφ k)).1, sub_self,
      zero_add] at h
  simp only [hm, add_zero] at hj
  by_contra hne
  -- the last half along which the boundary runs
  have hex : ∃ k, φ k ≠ t k := by
    by_contra! h
    exact hne (hφy.symm.trans (congrArg _ (funext fun k => by rw [h k])))
  obtain ⟨j, hjt, hmax⟩ := (toFinite {k | φ k ≠ t k}).exists_maximalFor
    (fun k => r k (SignType.sign (φ k - t k))) _ hex
  obtain ⟨C, hC⟩ := hexit j (φ j) (hφ j) hjt (hya j)
  have hloc : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, g z = g p := fun p hp =>
    hg.eventually_eq ha hb hp
  -- the domain has a value near the points of the exit
  have hval : ∀ p ∈ C, ∃ c, HasValueNear a b g p c := fun p hp => by
    by_cases hpo : p ∈ offCurves (range ∘ a) (range ∘ b)
    · exact ⟨g p, (hloc p hpo).mono fun z hz _ => hz, subset_closure hpo⟩
    obtain ⟨l, θ, hθ, rfl⟩ : ∃ l, ∃ θ ∈ Ico (τ l) (τ l + 2 * π), p = b l (Circle.exp θ) := by
      rcases not_not.1 hpo with h | h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact absurd hi (hC.notMem p hp i)
      · obtain ⟨l, z, rfl⟩ := mem_iUnion.1 h
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        exact ⟨l, toIcoMod hπ (τ l) θ, toIcoMod_mem_Ico _ _ _, congrArg (b l)
          (Circle.exp_eq_exp.2 ⟨toIcoDiv hπ (τ l) θ, by rw [toIcoMod, zsmul_eq_mul]; ring⟩)⟩
    have hoff := hC.notMem _ hp
    have h0 : crossCount θ (t l) (φ l) = 0 := by
      rw [crossCount_of_mem_Ico hθ (hIco l _ (ht l)) (hIco l _ (hφ l))]
      by_contra h
      have hne : ∀ s, (∃ i, b l (Circle.exp s) ∈ range (a i)) → θ ≠ s := by
        rintro s ⟨i, hi⟩ rfl
        exact hoff i hi
      have h1 := hne _ (hxa l)
      have h2 := hne _ (hya l)
      have h3 : θ ∈ uIcc (t l) (φ l) ∧ φ l ≠ t l ∧
          SignType.sign (θ - t l) = SignType.sign (φ l - t l) := by
        rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
        · simp [h1.le, h2.le] at h
        · exact ⟨mem_uIcc.2 (.inr ⟨h2.le, h1.le⟩), (h2.trans h1).ne,
            (sign_neg (sub_neg.2 h1)).trans (sign_neg (sub_neg.2 (h2.trans h1))).symm⟩
        · exact ⟨mem_uIcc.2 (.inl ⟨h1.le, h2.le⟩), (h1.trans h2).ne',
            (sign_pos (sub_pos.2 h1)).trans (sign_pos (sub_pos.2 (h1.trans h2))).symm⟩
        · simp [h1.not_ge, h2.not_ge] at h
      have h4 := hC.lt_rank l θ ((hP l).uIcc_subset (ht l) (hφ l) h3.1) hp
      rw [h3.2.2] at h4
      exact (hmax h3.2.1 h4.le).not_gt h4
    obtain ⟨c, hc, hcl⟩ := exists_hasValueNear_of_mem_lower hb ha
      (f := g) (by rwa [offCurves_swap]) l θ hoff (h0 ▸ hj l θ hoff)
    rw [offCurves_swap] at hc hcl
    exact ⟨c, hc, hcl⟩
  obtain ⟨e, hes, hea, heC⟩ := hC.exists_start
  -- beside the start the domain would be negative
  have heφ : φ j ∉ uIcc (t j) e := fun h => by
    obtain ⟨i, hi⟩ := hya j
    exact hea _ h hjt i hi
  have hzero : ∀ p ∈ C, p ∈ offCurves (range ∘ a) (range ∘ b) → g p = 0 := fun p hp hpo => by
    rw [← hw0]
    exact hasValueNear_eq hC.isPreconnected hval hp hC.mem
      ⟨(hloc p hpo).mono fun z hz _ => hz, subset_closure hpo⟩
      ⟨(hloc w hw).mono fun z hz _ => hz, subset_closure hw⟩
  have hea' : ∀ i, b j (Circle.exp e) ∉ range (a i) := by
    refine hea e right_mem_uIcc fun h => hjt ?_
    rw [h, sub_self, sign_zero, eq_comm, sign_eq_zero_iff, sub_eq_zero] at hes
    exact hes
  have hJ := hj j e hea'
  have hside := Stab.eventually_sidePoint_mem_offCurves hb ha hea'
  rw [offCurves_swap] at hside
  obtain ⟨δ, hδC, hδ, hδo, hδo'⟩ := (heC.and_eventually (hJ.and hside)).exists
  have hjIco := hIco j _ (ht j)
  have hφIco := hIco j _ (hφ j)
  rcases lt_or_gt_of_ne hjt with h | h
  · have h1 := sign_neg (sub_neg.2 h)
    rw [h1] at hes hδC
    have h2 : e < t j := sub_neg.1 (sign_eq_neg_one_iff.1 hes)
    have h3 : φ j < e := not_le.1 fun h3 => heφ (mem_uIcc.2 (.inr ⟨h3, h.le⟩))
    rw [crossCount_of_mem_Ico ⟨hφIco.1.trans h3.le, h2.trans hjIco.2⟩ hjIco hφIco,
      if_neg h3.not_ge, if_pos h2.le] at hδ
    have h4 := hzero _ hδC (by simpa using hδo')
    have h5 := hpos _ hδo
    simp only [SignType.coe_neg_one, neg_one_mul] at h4
    omega
  · have h1 := sign_pos (sub_pos.2 h)
    rw [h1] at hes hδC
    have h2 : t j < e := sub_pos.1 (sign_eq_one_iff.1 hes)
    have h3 : e < φ j := not_le.1 fun h3 => heφ (mem_uIcc.2 (.inl ⟨h.le, h3⟩))
    rw [crossCount_of_mem_Ico ⟨hjIco.1.trans h2.le, h3.trans hφIco.2⟩ hjIco hφIco,
      if_pos h3.le, if_neg h2.not_ge] at hδ
    have h4 := hzero _ hδC (by simpa using hδo)
    have h5 := hpos _ hδo'
    simp only [SignType.coe_one, one_mul] at h4
    omega

end RefinedNotions.OpenBookClass

end
