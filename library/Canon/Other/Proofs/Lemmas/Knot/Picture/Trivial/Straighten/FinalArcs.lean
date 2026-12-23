import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Motion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialOuter

/-!
# The link at the end of a radial motion

At the end of a motion of descending arcs to shapes the moved arcs are descending arcs over the
same disc with the same ends, and with a radial shape and distinct meetings the link is in general
position if the one moved was.

## Main definitions

* `Canon.Link.DescendingArcs.IsShapeMotion.finalArcs`.

## Main results

* `Canon.Link.DescendingArcs.IsShapeMotion.isGeneric_final`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Link.DescendingArcs.IsShapeMotion

variable {L : Link} {c : ℝ × ℝ} {r r₁ : ℝ} {m : ℕ} {A : L.DescendingArcs c r m}
  {a b : Fin m → ℝ} {q : Fin m → ℝ → ℝ × ℝ} {F : CurveFamily}
  {e : Fin L.numComponents ≃ Fin F.numComponents}

/-- The end of the motion. -/
abbrev finalLink (_ : A.IsShapeMotion r₁ a b q F e) : Link := F.link ⟨zero_le_one, le_rfl⟩

variable (h : A.IsShapeMotion r₁ a b q F e)

include h

theorem openRoundDisc_subset : openRoundDisc c r₁ ⊆ openRoundDisc c r := fun _ hP =>
  lt_trans hP (pow_lt_pow_left₀ h.lt h.pos.le two_ne_zero)

theorem shadow_finalLink (i : Fin L.numComponents) (s : ℝ) :
    h.finalLink.shadow (e i) s = F.plane (e i) (1, s) :=
  congrFun (CurveFamily.link_shadow _ (e i)) s

theorem height_finalLink (i : Fin L.numComponents) (s : ℝ) :
    h.finalLink.curve (e i) s 2 = F.height (e i) (1, s) :=
  CurveFamily.link_height _ (e i) s

/-- Off the smaller disc nothing has moved. -/
theorem final_eq {i : Fin L.numComponents} {s : ℝ} (hs : L.shadow i s ∉ openRoundDisc c r₁) :
    h.finalLink.shadow (e i) s = L.shadow i s ∧ h.finalLink.curve (e i) s 2 = L.curve i s 2 := by
  rw [h.shadow_finalLink, h.height_finalLink]
  exact h.outside 1 i s hs

/-- Outside the disc of the arcs are the same points as before. -/
theorem notMem_iff {i : Fin L.numComponents} {s : ℝ} {U : Set (ℝ × ℝ)}
    (hU : openRoundDisc c r₁ ⊆ U) :
    h.finalLink.shadow (e i) s ∈ U ↔ L.shadow i s ∈ U := by
  by_cases hs : L.shadow i s ∈ openRoundDisc c r₁
  · exact iff_of_true (hU (h.shadow_finalLink i s ▸ h.inside 1 i s hs)) (hU hs)
  · rw [(h.final_eq hs).1]

/-- Next to a point off the closed smaller disc the shadow is unchanged. -/
theorem deriv_final_eq {i : Fin L.numComponents} {s : ℝ} (hs : L.shadow i s ∉ roundDisc c r₁) :
    deriv (h.finalLink.shadow (e i)) s = deriv (L.shadow i) s := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hev : ∀ᶠ x in 𝓝 s, r₁ ^ 2 < L.sqDist c i x :=
    (L.continuous_sqDist c i).continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hs))
  exact hev.mono fun x hx => (h.final_eq fun hm => hx.not_gt hm).1

theorem sqDist_final {i : Fin L.numComponents} {s : ℝ} (hs : L.shadow i s ∉ openRoundDisc c r₁) :
    h.finalLink.sqDist c (e i) s = L.sqDist c i s :=
  congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) (h.final_eq hs).1

/-- The moved arcs are descending arcs of the link at the end. -/
def finalArcs : h.finalLink.DescendingArcs c r m where
  comp j := e (A.comp j)
  lo := A.lo
  hi := A.hi
  dir := A.dir
  dir_eq := A.dir_eq
  radius_pos := A.radius_pos
  lo_lt := A.lo_lt
  hi_lt := A.hi_lt
  cover i s hs := by
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, hj, hk⟩ := A.cover i s ((h.notMem_iff (U := roundDisc c r)
      (h.openRoundDisc_subset.trans (fun _ hP => le_of_lt (α := ℝ) hP))).1 hs)
    exact ⟨j, congrArg e hj, hk⟩
  inj j j' s hs u hu he := by
    obtain ⟨hj, k, hk⟩ := h.finalLink.eq_imp _ _ s u he
    refine A.inj j j' s hs u hu ?_
    rw [e.injective hj, hk, L.curve_add_int]
  mem_open j s hs := (h.notMem_iff h.openRoundDisc_subset).2 (A.mem_open j s hs)
  sqDist_lo j := by
    have hs : L.shadow (A.comp j) (A.lo j) ∉ openRoundDisc c r₁ := fun hm =>
      (h.openRoundDisc_subset hm : L.sqDist c _ _ < r ^ 2).ne (A.sqDist_lo j)
    exact (h.sqDist_final hs).trans (A.sqDist_lo j)
  sqDist_hi j := by
    have hs : L.shadow (A.comp j) (A.hi j) ∉ openRoundDisc c r₁ := fun hm =>
      (h.openRoundDisc_subset hm : L.sqDist c _ _ < r ^ 2).ne (A.sqDist_hi j)
    exact (h.sqDist_final hs).trans (A.sqDist_hi j)
  speed_lo j := by
    have hs : L.shadow (A.comp j) (A.lo j) ∉ roundDisc c r₁ := fun hm =>
      (lt_of_le_of_lt (hm : L.sqDist c _ _ ≤ r₁ ^ 2)
        (pow_lt_pow_left₀ h.lt h.pos.le two_ne_zero)).ne (A.sqDist_lo j)
    refine lt_of_eq_of_lt ?_ (A.speed_lo j)
    exact congrArg₂ (fun (P v : ℝ × ℝ) => (P.1 - c.1) * v.1 + (P.2 - c.2) * v.2)
      (h.final_eq fun hm => hs (le_of_lt (α := ℝ) hm)).1 (h.deriv_final_eq hs)
  speed_hi j := by
    have hs : L.shadow (A.comp j) (A.hi j) ∉ roundDisc c r₁ := fun hm =>
      (lt_of_le_of_lt (hm : L.sqDist c _ _ ≤ r₁ ^ 2)
        (pow_lt_pow_left₀ h.lt h.pos.le two_ne_zero)).ne (A.sqDist_hi j)
    refine lt_of_lt_of_eq (A.speed_hi j) (Eq.symm ?_)
    exact congrArg₂ (fun (P v : ℝ × ℝ) => (P.1 - c.1) * v.1 + (P.2 - c.2) * v.2)
      (h.final_eq fun hm => hs (le_of_lt (α := ℝ) hm)).1 (h.deriv_final_eq hs)
  rim_injective j j' s hs u hu he := by
    have key : ∀ j, ∀ s ∈ ({A.lo j, A.hi j} : Set ℝ),
        L.shadow (A.comp j) s ∉ openRoundDisc c r₁ := fun j s hs hm => by
      have hm' : L.sqDist c (A.comp j) s < r ^ 2 := h.openRoundDisc_subset hm
      rcases hs with rfl | rfl
      exacts [hm'.ne (A.sqDist_lo j), hm'.ne (A.sqDist_hi j)]
    rw [(h.final_eq (key j s hs)).1, (h.final_eq (key j' u hu)).1] at he
    exact A.rim_injective j j' s hs u hu he
  later_higher j j' s hs u hu hord he := by
    rw [h.shadow_finalLink, h.shadow_finalLink] at he
    rw [h.height_finalLink, h.height_finalLink]
    exact h.final_higher j j' s hs u hu hord he
  steady j s hs := by
    rcases h.final_steady j s hs with h' | h'
    · exact .inl fun h0 => h'
        ((CurveFamily.deriv_link_shadow _ (e (A.comp j)) s).symm.trans h0)
    · refine .inr ?_
      rw [show (fun x => h.finalLink.curve (e (A.comp j)) x 2) =
        fun x => F.height (e (A.comp j)) (1, x) from funext fun x => h.height_finalLink _ x,
        (hasDerivAt_param ((F.contDiff_height _).differentiable (by simp) (1, s))).deriv]
      exact h'

/-- A link in general position moved to radial arcs with distinct meetings stays so. -/
theorem isGeneric_final (hL : L.IsGeneric) {n : ℕ} {σ : Fin n ≃ Fin m × Bool} {α ρ₀ ρ₁ : ℝ}
    {ψ φ : Fin m × Bool → ℝ} {R Θ : Fin m → ℝ → ℝ} {t : Fin m → ℝ}
    (hS : IsRadialShape α ψ φ A.lo A.hi R Θ t ρ₀ ρ₁)
    (hshadow : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
      F.plane (e (A.comp j)) (1, s) = radialCurve c R Θ j s)
    (hT : (h.finalArcs.legTable σ ψ φ).IsSimple) : h.finalLink.IsGeneric := by
  have hout : ∀ {i s}, h.finalLink.shadow (e i) s ∉ roundDisc c r →
      h.finalLink.shadow (e i) s = L.shadow i s ∧
        deriv (h.finalLink.shadow (e i)) s = deriv (L.shadow i) s := fun {i s} hs => by
    have hold : L.shadow i s ∉ roundDisc c r := fun hm =>
      hs ((h.notMem_iff (U := roundDisc c r)
        (h.openRoundDisc_subset.trans (fun _ hP => le_of_lt (α := ℝ) hP))).2 hm)
    exact ⟨(h.final_eq fun hm => hold (le_of_lt (α := ℝ) (h.openRoundDisc_subset hm))).1,
      h.deriv_final_eq fun hm => hold (le_trans hm (pow_le_pow_left₀ h.pos.le h.lt.le 2))⟩
  refine isGeneric_of_radial (A := h.finalArcs) hS
    (fun j s hs => (h.shadow_finalLink _ _).trans (hshadow j s hs)) hT
    (fun i s hs => ?_) (fun p p' p'' hp hp' hp'' hs h₁ h₂ => ?_)
    (fun p p' hp hp' hne hs h₁ => ?_)
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [(hout hs).2]
    exact hL.immersed i s
  · obtain ⟨⟨i, x⟩, rfl⟩ : ∃ z : Fin L.numComponents × ℝ, (e z.1, z.2) = p :=
      ⟨(e.symm p.1, p.2), Prod.ext (e.apply_symm_apply p.1) rfl⟩
    obtain ⟨⟨i', x'⟩, rfl⟩ : ∃ z : Fin L.numComponents × ℝ, (e z.1, z.2) = p' :=
      ⟨(e.symm p'.1, p'.2), Prod.ext (e.apply_symm_apply p'.1) rfl⟩
    obtain ⟨⟨i'', x''⟩, rfl⟩ : ∃ z : Fin L.numComponents × ℝ, (e z.1, z.2) = p'' :=
      ⟨(e.symm p''.1, p''.2), Prod.ext (e.apply_symm_apply p''.1) rfl⟩
    dsimp only at hs h₁ h₂ ⊢
    have hs' := h₁ ▸ hs
    have hs'' := h₂ ▸ hs
    rw [(hout hs).1, (hout hs').1] at h₁
    rw [(hout hs).1, (hout hs'').1] at h₂
    have hmap : ∀ {a a' : Fin L.numComponents × ℝ}, a = a' → (e a.1, a.2) = (e a'.1, a'.2) :=
      fun ha => ha ▸ rfl
    exact (hL.double (i, x) (i', x') (i'', x'') hp hp' hp'' h₁ h₂).imp hmap (Or.imp hmap hmap)
  · obtain ⟨⟨i, x⟩, rfl⟩ : ∃ z : Fin L.numComponents × ℝ, (e z.1, z.2) = p :=
      ⟨(e.symm p.1, p.2), Prod.ext (e.apply_symm_apply p.1) rfl⟩
    obtain ⟨⟨i', x'⟩, rfl⟩ : ∃ z : Fin L.numComponents × ℝ, (e z.1, z.2) = p' :=
      ⟨(e.symm p'.1, p'.2), Prod.ext (e.apply_symm_apply p'.1) rfl⟩
    dsimp only at hs h₁ ⊢
    have hs' := h₁ ▸ hs
    rw [(hout hs).1, (hout hs').1] at h₁
    rw [(hout hs).2, (hout hs').2]
    exact hL.transverse (i, x) (i', x') hp hp'
      (fun he => hne (congrArg (fun a : Fin L.numComponents × ℝ => (e a.1, a.2)) he)) h₁

end Canon.Link.DescendingArcs.IsShapeMotion

end
