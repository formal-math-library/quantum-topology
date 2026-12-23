/-
Homeomorphisms of a completion by circles are isotopic to standard ones near the circles.
-/
import Canon.Lemmas.Surface.CircleCompletion
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Topology.IsotopyClasses

/-!
# Standard homeomorphisms near the boundary circles

A homeomorphism of a compact space completed by circles permutes the circles.  It is isotopic to
one which, in low collars, keeps the height and turns the circles by the identity or by the
inversion: push the space off its collars, carry the homeomorphism along, and fill in the collars
by an isotopy of the circle.

## Main results

* `Surface.IsCircleCompletion.exists_boundary_perm`: the circles are permuted.
* `Surface.IsCircleCompletion.exists_isotopicThrough_standard`: the standard form.
-/

open Set Topology
open Homeomorph (IsotopicThrough)
open scoped NNReal unitInterval

noncomputable section

/-- A homeomorphism of the cylinder that keeps the levels is an isotopy. -/
theorem Homeomorph.exists_isotopicThrough_of_levels {X : Type*} [TopologicalSpace X]
    (B : I × X ≃ₜ I × X) (hB : ∀ p, (B p).1 = p.1) {f : X ≃ₜ X} (h0 : ∀ x, (B (0, x)).2 = f x) :
    ∃ g : X ≃ₜ X, IsotopicThrough ⊤ f g ∧ ∀ x, g x = (B (1, x)).2 := by
  have hB' : ∀ p, (B.symm p).1 = p.1 := fun p => by rw [← hB, B.apply_symm_apply]
  let g : I → X ≃ₜ X := fun t =>
    { toFun := fun x => (B (t, x)).2
      invFun := fun x => (B.symm (t, x)).2
      left_inv := fun x => by
        show (B.symm (t, (B (t, x)).2)).2 = x
        rw [show (t, (B (t, x)).2) = B (t, x) from Prod.ext (hB (t, x)).symm rfl,
          B.symm_apply_apply]
      right_inv := fun x => by
        show (B (t, (B.symm (t, x)).2)).2 = x
        rw [show (t, (B.symm (t, x)).2) = B.symm (t, x) from Prod.ext (hB' (t, x)).symm rfl,
          B.apply_symm_apply] }
  exact ⟨g 1, isotopicThrough_iff.2 ⟨⟨fun p => (B p).2, by fun_prop⟩, h0, fun x => rfl, fun t =>
    ⟨g t, Subgroup.mem_top _, fun x => rfl⟩⟩, fun x => rfl⟩

namespace Surface

/-- The height raised by `t` at the bottom and unchanged from the height `2 t` on. -/
def raise (t y : ℝ≥0) : ℝ≥0 := max y (t + y / 2)

/-- Raising is continuous. -/
theorem continuous_raise : Continuous fun p : ℝ≥0 × ℝ≥0 => raise p.1 p.2 := by
  unfold raise
  fun_prop

/-- Raising is increasing. -/
theorem strictMono_raise (t : ℝ≥0) : StrictMono (raise t) := fun y z h => by
  refine max_lt_max h ?_
  have : y / 2 < z / 2 := div_lt_div_of_pos_right h two_pos
  gcongr

/-- The bottom is raised by `t`. -/
theorem raise_zero (t : ℝ≥0) : raise t 0 = t := by simp [raise]

/-- Every height is raised to at least `t`. -/
theorem le_raise (t y : ℝ≥0) : t ≤ raise t y := le_max_of_le_right le_self_add

/-- Great heights are unchanged. -/
theorem raise_of_le {t y : ℝ≥0} (h : 2 * t ≤ y) : raise t y = y := by
  refine max_eq_left ?_
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast at h ⊢
  linarith

/-- Every height from `t` on is reached. -/
theorem exists_raise_eq {t s : ℝ≥0} (h : t ≤ s) : ∃ y, raise t y = s := by
  rcases le_total (2 * t) s with h' | h'
  · exact ⟨s, raise_of_le h'⟩
  · obtain ⟨r, rfl⟩ := exists_add_of_le h
    refine ⟨2 * r, ?_⟩
    rw [raise, mul_div_cancel_left₀ r two_ne_zero]
    refine max_eq_right ?_
    rw [← NNReal.coe_le_coe] at h' ⊢
    push_cast at h' ⊢
    linarith

namespace IsCircleCompletion

variable {S F κ : Type*} [TopologicalSpace S] [TopologicalSpace F] [TopologicalSpace κ]
  [DiscreteTopology κ] {j : S → F} {c : κ × Circle × ℝ≥0 → F}

/-- A homeomorphism which keeps the open piece permutes the circles. -/
theorem exists_boundary_perm (hF : IsCircleCompletion j c) (e : F ≃ₜ F)
    (he : ∀ x, x ∈ range j ↔ e x ∈ range j) :
    ∃ (τ : κ → κ) (β : κ → Circle ≃ₜ Circle), τ.Bijective ∧
      ∀ k u, e (c (k, u, 0)) = c (τ k, β k u, 0) := by
  have key : ∀ f : F ≃ₜ F, (∀ x, x ∈ range j ↔ f x ∈ range j) →
      ∃ b : κ × Circle → κ × Circle, Continuous b ∧
        ∀ p, f (c (p.1, p.2, 0)) = c ((b p).1, (b p).2, 0) := fun f hf => by
    have h : ∀ p : κ × Circle, ∃ q : κ × Circle,
        f (c (p.1, p.2, 0)) = c (q.1, q.2, 0) := fun p => by
      have h1 : f (c (p.1, p.2, 0)) ∉ range j := fun h =>
        hF.apply_mem_range_iff.1 ((hf _).2 h) rfl
      rw [hF.mem_range_iff] at h1
      push Not at h1
      obtain ⟨k, u, h⟩ := h1
      exact ⟨(k, u), h.symm⟩
    choose b hb using h
    refine ⟨b, ?_, hb⟩
    have h1 : Continuous fun p => ((b p).1, (b p).2, (0 : ℝ≥0)) := by
      refine hF.collar.isInducing.continuous_iff.2 ?_
      refine (f.continuous.comp (hF.collar.continuous.comp (by fun_prop :
        Continuous fun p : κ × Circle => (p.1, p.2, (0 : ℝ≥0))))).congr fun p => hb p
    exact h1.fst.prodMk h1.snd.fst
  obtain ⟨b, hbc, hb⟩ := key e he
  obtain ⟨b', hbc', hb'⟩ := key e.symm fun x => by
    rw [he (e.symm x), e.apply_symm_apply]
  have hinj : ∀ p q : κ × Circle, c (p.1, p.2, 0) = c (q.1, q.2, 0) → p = q := fun p q h => by
    have h1 := Prod.ext_iff.1 (hF.collar.injective h)
    exact Prod.ext h1.1 (Prod.ext_iff.1 h1.2).1
  have hbb' : ∀ p, b' (b p) = p := fun p => hinj _ _ (by rw [← hb', ← hb, e.symm_apply_apply])
  have hb'b : ∀ p, b (b' p) = p := fun p => hinj _ _ (by rw [← hb, ← hb', e.apply_symm_apply])
  have hconst : ∀ {a : κ × Circle → κ × Circle}, Continuous a →
      ∀ k u, (a (k, u)).1 = (a (k, 1)).1 := fun {a} ha k u =>
    PreconnectedSpace.constant inferInstance (f := fun u => (a (k, u)).1) (by fun_prop)
  have hτ : ∀ k, (b' ((b (k, 1)).1, 1)).1 = k := fun k => by
    rw [← hconst hbc' _ (b (k, 1)).2, Prod.mk.eta, hbb']
  have hτ' : ∀ k, (b ((b' (k, 1)).1, 1)).1 = k := fun k => by
    rw [← hconst hbc _ (b' (k, 1)).2, Prod.mk.eta, hb'b]
  have hbk : ∀ k u, b (k, u) = ((b (k, 1)).1, (b (k, u)).2) := fun k u =>
    Prod.ext (hconst hbc k u) rfl
  have hbk' : ∀ k v, b' ((b (k, 1)).1, v) = (k, (b' ((b (k, 1)).1, v)).2) := fun k v =>
    Prod.ext ((hconst hbc' _ v).trans (hτ k)) rfl
  refine ⟨fun k => (b (k, 1)).1, fun k => ⟨⟨fun u => (b (k, u)).2,
    fun v => (b' ((b (k, 1)).1, v)).2, fun u => ?_, fun v => ?_⟩, ?_, ?_⟩, ⟨fun k k' h => ?_,
      fun k => ⟨(b' (k, 1)).1, hτ' k⟩⟩, fun k u => ?_⟩
  · show (b' ((b (k, 1)).1, (b (k, u)).2)).2 = u
    rw [← hbk, hbb']
  · show (b (k, (b' ((b (k, 1)).1, v)).2)).2 = v
    rw [← hbk', hb'b]
  · fun_prop
  · fun_prop
  · rw [← hτ k, ← hτ k', show (b (k, 1)).1 = (b (k', 1)).1 from h]
  · rw [hb (k, u), hconst hbc k u]
    rfl

/-- **Standard form near the circles.**  A homeomorphism which keeps the open piece is isotopic to
one which, in low collars, keeps the height and turns the circles by the identity or the
inversion. -/
theorem exists_isotopicThrough_standard [CompactSpace F] [T2Space F] [Finite κ]
    (hF : IsCircleCompletion j c) (e : F ≃ₜ F) (he : ∀ x, x ∈ range j ↔ e x ∈ range j) :
    ∃ (e' : F ≃ₜ F) (τ : κ → κ) (ε : κ → ℤ), IsotopicThrough ⊤ e e' ∧ τ.Bijective ∧
      (∀ k, ε k = 1 ∨ ε k = -1) ∧ ∀ k u, ∀ y ≤ 1 / 2, e' (c (k, u, y)) = c (τ k, u ^ ε k, y) := by
  obtain ⟨τ, β, hτ, hβ⟩ := hF.exists_boundary_perm e he
  choose ε hε G hGc hGb hG0 hG1 using fun k => Circle.exists_isotopy_zpow (β k)
  have hGc' : Continuous fun p : κ × I × Circle => G p.1 p.2.1 p.2.2 :=
    continuous_prod_of_discrete_left.2 hGc
  have hcomp : ∀ r : ℝ≥0, IsCompact {p : κ × Circle × ℝ≥0 | p.2.2 ≤ r} := fun r => by
    have h := (isCompact_univ (X := κ)).prod ((isCompact_univ (X := Circle)).prod
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)))
    convert h using 1
    ext p
    simp
  -- the space pushed off its collars
  let T : I → ℝ≥0 := unitInterval.toNNReal
  have hT1 : ∀ t, T t ≤ 1 := fun t => t.2.2
  let L : I → F → F := fun t => extendThrough c fun p => (p.1, p.2.1, raise (T t) p.2.2)
  have hLc : ∀ t p, L t (c p) = c (p.1, p.2.1, raise (T t) p.2.2) := fun t p =>
    extendThrough_apply hF.collar.injective _ _
  have hLn : ∀ t, ∀ x ∉ range c, L t x = x := fun t x hx => extendThrough_of_notMem _ hx
  have hL : Continuous fun p : I × F => L p.1 p.2 := by
    refine continuous_extendThrough hF.collar
      (g := fun t (p : κ × Circle × ℝ≥0) => (p.1, p.2.1, raise (T t) p.2.2)) ?_ (hcomp 2)
      fun t p hp => ?_
    · have hT : Continuous T := by fun_prop
      exact (continuous_snd.fst).prodMk ((continuous_snd.snd.fst).prodMk
        (continuous_raise.comp ((hT.comp continuous_fst).prodMk continuous_snd.snd.snd)))
    · have hp' : 2 < p.2.2 := not_le.1 hp
      rw [raise_of_le ((mul_le_of_le_one_right' (hT1 t)).trans hp'.le)]
  have hLi : ∀ t, (L t).Injective := fun t x y h => by
    by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      rw [hLc, hLc] at h
      have h1 := Prod.ext_iff.1 (hF.collar.injective h)
      have h2 := Prod.ext_iff.1 h1.2
      rw [show p = q from Prod.ext h1.1 (Prod.ext h2.1 ((strictMono_raise _).injective h2.2))]
    · obtain ⟨p, rfl⟩ := hx
      rw [hLc, hLn t y hy] at h
      exact absurd ⟨_, h⟩ hy
    · obtain ⟨q, rfl⟩ := hy
      rw [hLc, hLn t x hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [hLn t x hx, hLn t y hy] at h
  -- the cylinder over the space, glued from the pushed space and the collars
  have hLbot : ∀ t x (p : κ × Circle × ℝ≥0), p.2.2 ≤ T t →
      (L t x = c p ↔ x = c (p.1, p.2.1, 0) ∧ p.2.2 = T t) := fun t x p hp => by
    constructor
    · intro h
      obtain ⟨q, rfl⟩ : x ∈ range c := by
        by_contra hx
        exact hx ⟨p, by rw [← h, hLn t x hx]⟩
      rw [hLc] at h
      obtain rfl := hF.collar.injective h
      have h1 : raise (T t) q.2.2 ≤ raise (T t) 0 := by rwa [raise_zero]
      have h2 : q.2.2 = 0 := le_antisymm ((strictMono_raise _).le_iff_le.1 h1) zero_le
      refine ⟨congrArg c (Prod.ext rfl (Prod.ext rfl h2)), ?_⟩
      rw [h2, raise_zero]
    · rintro ⟨rfl, h⟩
      rw [hLc, raise_zero, ← h]
  let θ : I → ℝ≥0 → I := fun t y => projIcc 0 1 zero_le_one (2 * ((t : ℝ) - y))
  have hθ : Continuous fun p : I × ℝ≥0 => θ p.1 p.2 := continuous_projIcc.comp (by fun_prop)
  let Z := (I × F) ⊕ {p : I × κ × Circle × ℝ≥0 // p.2.2.2 ≤ T p.1}
  let u : Z → I × F := Sum.elim (fun p => (p.1, L p.1 p.2)) fun p => (p.1.1, c p.1.2)
  let K : I × κ × Circle × ℝ≥0 → κ × Circle × ℝ≥0 := fun p =>
    (τ p.2.1, G p.2.1 (θ p.1 p.2.2.2) p.2.2.1, p.2.2.2)
  let u' : Z → I × F := Sum.elim (fun p => (p.1, L p.1 (e p.2))) fun p => (p.1.1, c (K p.1))
  have hZ : CompactSpace {p : I × κ × Circle × ℝ≥0 // p.2.2.2 ≤ T p.1} := by
    refine isCompact_iff_compactSpace.1 (((isCompact_univ (X := I)).prod
      (hcomp 1)).of_isClosed_subset (isClosed_le (by fun_prop) (by fun_prop)) fun p hp =>
        ⟨trivial, (show p.2.2.2 ≤ T p.1 from hp).trans (hT1 _)⟩)
  have hK : Continuous K := by
    have h1 : Continuous τ := continuous_of_discreteTopology
    have h2 : Continuous fun p : I × κ × Circle × ℝ≥0 => G p.2.1 (θ p.1 p.2.2.2) p.2.2.1 :=
      hGc'.comp (continuous_snd.fst.prodMk ((hθ.comp
        (continuous_fst.prodMk continuous_snd.snd.snd)).prodMk continuous_snd.snd.fst))
    fun_prop
  have hu : Continuous u := (continuous_fst.prodMk hL).sumElim ((continuous_subtype_val.fst).prodMk
    (hF.collar.continuous.comp continuous_subtype_val.snd))
  have hu' : Continuous u' := (continuous_fst.prodMk (hL.comp (continuous_fst.prodMk
    (e.continuous.comp continuous_snd)))).sumElim ((continuous_subtype_val.fst).prodMk
      (hF.collar.continuous.comp (hK.comp continuous_subtype_val)))
  -- both maps reach every point
  have hcov : ∀ t x, (∃ y, L t y = x) ∨ ∃ p : κ × Circle × ℝ≥0, p.2.2 ≤ T t ∧ c p = x := by
    intro t x
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rcases le_total p.2.2 (T t) with h | h
      · exact .inr ⟨p, h, rfl⟩
      · obtain ⟨y, hy⟩ := exists_raise_eq h
        exact .inl ⟨c (p.1, p.2.1, y), by rw [hLc, hy]⟩
    · exact .inl ⟨x, hLn t x hx⟩
  have hus : u.Surjective := fun ⟨t, x⟩ => by
    obtain ⟨y, rfl⟩ | ⟨p, hp, rfl⟩ := hcov t x
    · exact ⟨.inl (t, y), rfl⟩
    · exact ⟨.inr ⟨(t, p), hp⟩, rfl⟩
  have hus' : u'.Surjective := fun ⟨t, x⟩ => by
    obtain ⟨y, rfl⟩ | ⟨⟨k, v, y⟩, hp, rfl⟩ := hcov t x
    · exact ⟨.inl (t, e.symm y), by simp [u']⟩
    · obtain ⟨k, rfl⟩ := hτ.2 k
      obtain ⟨v, rfl⟩ := (hGb k (θ t y)).2 v
      exact ⟨.inr ⟨(t, k, v, y), hp⟩, rfl⟩
  -- the seam
  have hmix : ∀ a (b : {p : I × κ × Circle × ℝ≥0 // p.2.2.2 ≤ T p.1}),
      u (.inl a) = u (.inr b) ↔ u' (.inl a) = u' (.inr b) := by
    rintro ⟨t, x⟩ ⟨⟨t', k, v, y⟩, hp⟩
    show (t, L t x) = (t', c (k, v, y)) ↔ (t, L t (e x)) = (t', c (K (t', k, v, y)))
    rw [Prod.ext_iff, Prod.ext_iff]
    refine and_congr_right fun ht => ?_
    obtain rfl : t = t' := ht
    refine (hLbot t x (k, v, y) hp).trans (Iff.trans (and_congr_left fun hy => ?_)
      (hLbot t (e x) (K (t, k, v, y)) hp).symm)
    have hy' : y = T t := hy
    have hθ0 : θ t y = 0 := by
      rw [hy']
      show projIcc 0 1 zero_le_one (2 * ((t : ℝ) - t)) = 0
      rw [sub_self, mul_zero, projIcc_left]
      rfl
    show x = c (k, v, 0) ↔ e x = c (τ k, G k (θ t y) v, 0)
    rw [hθ0, hG0, ← hβ, e.injective.eq_iff]
  obtain ⟨B, hB⟩ := exists_homeomorph_of_eq_iff hu hu' hus hus' (by
    rintro (⟨t, x⟩ | ⟨⟨t, k, v, y⟩, hp⟩) (⟨t', x'⟩ | ⟨⟨t', k', v', y'⟩, hp'⟩)
    · show (t, L t x) = (t', L t' x') ↔ (t, L t (e x)) = (t', L t' (e x'))
      rw [Prod.ext_iff, Prod.ext_iff]
      refine and_congr_right fun ht => ?_
      obtain rfl : t = t' := ht
      exact (hLi t).eq_iff.trans (e.injective.eq_iff.symm.trans (hLi t).eq_iff.symm)
    · exact hmix _ _
    · exact eq_comm.trans ((hmix _ _).trans eq_comm)
    · show (t, c (k, v, y)) = (t', c (k', v', y')) ↔
        (t, c (K (t, k, v, y))) = (t', c (K (t', k', v', y')))
      rw [Prod.ext_iff, Prod.ext_iff]
      refine and_congr_right fun ht => ?_
      obtain rfl : t = t' := ht
      refine hF.collar.injective.eq_iff.trans (Iff.trans ?_ hF.collar.injective.eq_iff.symm)
      constructor
      · intro h
        rw [h]
      · intro h
        have h1 := Prod.ext_iff.1 h
        have h2 := Prod.ext_iff.1 h1.2
        obtain rfl : k = k' := hτ.1 h1.1
        obtain rfl : y = y' := h2.2
        obtain rfl : v = v' := (hGb k (θ t y)).1 h2.1
        rfl)
  have hB1 : ∀ p, (B p).1 = p.1 := fun p => by
    obtain ⟨a, rfl⟩ := hus p
    rw [hB]
    rcases a with a | a <;> rfl
  have hL0 : ∀ x, L 0 x = x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [hLc, raise_of_le]
      simp [T]
    · exact hLn 0 x hx
  obtain ⟨e', he', h1⟩ := Homeomorph.exists_isotopicThrough_of_levels B hB1 (f := e) fun x => by
    have h := hB (.inl (0, x))
    change B (0, L 0 x) = (0, L 0 (e x)) at h
    rw [hL0, hL0] at h
    rw [h]
  refine ⟨e', τ, ε, he', hτ, hε, fun k v y hy => ?_⟩
  have hy1 : y ≤ T 1 := hy.trans (by simp [T])
  have h := hB (.inr ⟨(1, k, v, y), hy1⟩)
  change B (1, c (k, v, y)) = (1, c (K (1, k, v, y))) at h
  have hθ1 : θ 1 y = 1 := projIcc_of_right_le _ (by
    have : (y : ℝ) ≤ 1 / 2 := by exact_mod_cast hy
    show (1 : ℝ) ≤ 2 * (1 - y)
    linarith)
  rw [h1, h]
  show c (τ k, G k (θ 1 y) v, y) = _
  rw [hθ1, hG1]

end IsCircleCompletion

end Surface
