/-
Shapes made of strands that run through a shell and of curves born in it.
-/
import Canon.Models.StatementNotions.Shapes.Profile

/-!
# Strands and arcs

The cobordisms of the cabling system consist of strands, graphs over the radius, and of curves
that are born in the shell and end on the outer cable.  Their shapes are unions over sets of
parameters, so stacking shells is a union of such sets.

## Main definitions and results

* `Lasagna.Shape.strands k w J`: moving strands over the radii in `J`.
* `Lasagna.Shape.arc i M J`: a curve over the parameters in `J`.
* `Lasagna.Shape.isProfile_layers`: strands with born curves are a profile.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna.Shape

variable {m : ℕ} {k l : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The shape of a curve over a set of parameters. -/
def arc (i : Fin m) (M : ℝ → ℝ × ℂ) (J : Set ℝ) : Shape m :=
  {q | ∃ u ∈ J, ∃ c : ℝ, 0 < c ∧ q = (i, M u, c • deriv M u)}

/-- The shape of strands moving over a set of radii, each run in its direction. -/
def strands (k : (Fin m → ℕ) × (Fin m → ℕ)) (w : Strand k → ℝ → ℂ) (J : Set ℝ) : Shape m :=
  {q | ∃ a : Strand k, ∃ ρ ∈ J, ∃ c : ℝ, 0 < c ∧
    q = (a.1, (ρ, w a ρ), (c * a.direction) • ((1 : ℝ), deriv (w a) ρ))}

/-- An arc over a union of sets of parameters. -/
theorem arc_union (i : Fin m) (M : ℝ → ℝ × ℂ) (J J' : Set ℝ) :
    arc i M (J ∪ J') = arc i M J ∪ arc i M J' := by
  ext q
  simp only [arc, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨u, h | h, hc⟩
    exacts [.inl ⟨u, h, hc⟩, .inr ⟨u, h, hc⟩]
  · rintro (⟨u, h, hc⟩ | ⟨u, h, hc⟩)
    exacts [⟨u, .inl h, hc⟩, ⟨u, .inr h, hc⟩]

/-- Strands over a union of sets of radii. -/
theorem strands_union (w : Strand k → ℝ → ℂ) (J J' : Set ℝ) :
    strands k w (J ∪ J') = strands k w J ∪ strands k w J' := by
  ext q
  simp only [strands, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨a, u, h | h, hc⟩
    exacts [.inl ⟨a, u, h, hc⟩, .inr ⟨a, u, h, hc⟩]
  · rintro (⟨a, u, h, hc⟩ | ⟨a, u, h, hc⟩)
    exacts [⟨a, u, .inl h, hc⟩, ⟨a, u, .inr h, hc⟩]

/-- A moved arc is the arc of the moved curve. -/
theorem map_arc (Φ : Fin m → ℝ × ℂ → ℝ × ℂ) (i : Fin m) (M : ℝ → ℝ × ℂ) (J : Set ℝ)
    (hΦ : Differentiable ℝ (Φ i)) (hM : Differentiable ℝ M) :
    map Φ (arc i M J) = arc i (Φ i ∘ M) J := by
  have hd : ∀ u, deriv (Φ i ∘ M) u = fderiv ℝ (Φ i) (M u) (deriv M u) := fun u =>
    ((hΦ (M u)).hasFDerivAt.comp_hasDerivAt u (hM u).hasDerivAt).deriv
  ext q
  constructor
  · rintro ⟨_, ⟨u, hu, c, hc, rfl⟩, rfl⟩
    refine ⟨u, hu, c, hc, ?_⟩
    dsimp only
    rw [map_smul, hd]
    rfl
  · rintro ⟨u, hu, c, hc, rfl⟩
    refine ⟨_, ⟨u, hu, c, hc, rfl⟩, ?_⟩
    dsimp only
    rw [map_smul, hd]
    rfl

/-- A scaled arc is the arc of the scaled curve. -/
theorem scale_arc (c : ℝ) (i : Fin m) (M : ℝ → ℝ × ℂ) (J : Set ℝ) (hM : Differentiable ℝ M) :
    scale c (arc i M J) = arc i (fun u => (c * (M u).1, (M u).2)) J := by
  rw [← map_scale, map_arc _ _ _ _ (fun p => (hasFDerivAt_scale c p).differentiableAt) hM]
  rfl

/-- Scaled strands are strands over the scaled radii. -/
theorem scale_strands {c : ℝ} (hc : 0 < c) (w : Strand k → ℝ → ℂ) (J : Set ℝ)
    (hw : ∀ a, Differentiable ℝ (w a)) :
    scale c (strands k w J) = strands k (fun a ρ => w a (ρ / c)) ((fun ρ => c * ρ) '' J) := by
  have hd : ∀ a ρ, deriv (fun x => w a (x / c)) (c * ρ) = c⁻¹ • deriv (w a) ρ := by
    intro a ρ
    have h : HasDerivAt (fun x : ℝ => x / c) c⁻¹ (c * ρ) := by
      simpa using (hasDerivAt_id (c * ρ)).div_const c
    exact (((mul_div_cancel_left₀ ρ hc.ne').symm ▸ (hw a ρ).hasDerivAt :
      HasDerivAt (w a) (deriv (w a) ρ) (c * ρ / c)).scomp (c * ρ) h).deriv
  ext q
  constructor
  · rintro ⟨_, ⟨a, ρ, hρ, s, hs, rfl⟩, rfl⟩
    refine ⟨a, c * ρ, ⟨ρ, hρ, rfl⟩, s * c, mul_pos hs hc, ?_⟩
    simp only [hd, mul_div_cancel_left₀ ρ hc.ne']
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, smul_eq_mul, mul_one]; ring
    · simp only [Prod.smul_snd, smul_smul]
      congr 1
      field_simp
  · rintro ⟨a, _, ⟨ρ, hρ, rfl⟩, s, hs, rfl⟩
    refine ⟨_, ⟨a, ρ, hρ, s / c, div_pos hs hc, rfl⟩, ?_⟩
    simp only [hd, mul_div_cancel_left₀ ρ hc.ne']
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, smul_eq_mul, mul_one]; field_simp
    · simp only [Prod.smul_snd, smul_smul]
      congr 1
      field_simp

/-- The parameter of a strand over the radii from `r` to `1`, run in its direction. -/
def strandRadius (r : ℝ) (a : Strand k) (u : ℝ) : ℝ :=
  (r + 1) / 2 + a.direction * (1 - r) * (u - 1 / 2)

/-- The curves of strands over `[r, 1]` and of born curves over their intervals, on the unit
interval. -/
def layerCurves {β : Type} (r : ℝ) (k : (Fin m → ℕ) × (Fin m → ℕ)) (w : Strand k → ℝ → ℂ)
    (M : β → ℝ → ℝ × ℂ) (lo hi : β → ℝ) : Strand k ⊕ β → ℝ → ℝ × ℂ
  | .inl a, u => (strandRadius r a u, w a (strandRadius r a u))
  | .inr j, u => M j (lo j + (hi j - lo j) * u)

/-- The components of strands and born curves. -/
def layerComp {β : Type} (comp : β → Fin m) : Strand k ⊕ β → Fin m :=
  Sum.elim (fun a => a.1) comp

/-- The velocities of the layer curves. -/
theorem deriv_layerCurves {β : Type} {r : ℝ} {w : Strand k → ℝ → ℂ} {M : β → ℝ → ℝ × ℂ}
    {lo hi : β → ℝ} (hw : ∀ a, Differentiable ℝ (w a)) (hM : ∀ j, Differentiable ℝ (M j))
    (x : Strand k ⊕ β) (u : ℝ) :
    deriv (layerCurves r k w M lo hi x) u = match x with
      | .inl a => (a.direction * (1 - r)) • ((1 : ℝ), deriv (w a) (strandRadius r a u))
      | .inr j => (hi j - lo j) • deriv (M j) (lo j + (hi j - lo j) * u) := by
  rcases x with a | j
  · have h : HasDerivAt (strandRadius r a) (a.direction * (1 - r)) u := by
      have := (((hasDerivAt_id u).sub_const (1 / 2)).const_mul
        (a.direction * (1 - r))).const_add ((r + 1) / 2)
      rw [mul_one] at this
      exact this
    refine (h.prodMk ((hw a _).hasDerivAt.scomp u h)).deriv.trans ?_
    simp
  · have h : HasDerivAt (fun u => lo j + (hi j - lo j) * u) (hi j - lo j) u := by
      simpa using ((hasDerivAt_id u).const_mul (hi j - lo j)).const_add (lo j)
    exact ((hM j _).hasDerivAt.scomp u h).deriv

/-- The shape of strands with born curves. -/
theorem ofCurves_layers {β : Type} {r : ℝ} (hr : r < 1) {w : Strand k → ℝ → ℂ}
    {comp : β → Fin m} {M : β → ℝ → ℝ × ℂ} {lo hi : β → ℝ}
    (hlh : ∀ j, lo j < hi j) (hw : ∀ a, Differentiable ℝ (w a))
    (hM : ∀ j, Differentiable ℝ (M j)) :
    ofCurves (layerComp comp) (layerCurves r k w M lo hi) =
      strands k w (Icc r 1) ∪ ⋃ j, arc (comp j) (M j) (Icc (lo j) (hi j)) := by
  have hr' : 0 < 1 - r := by linarith
  ext q
  constructor
  · rintro ⟨x, u, hu, c, hc, rfl⟩
    rw [deriv_layerCurves hw hM]
    rcases x with a | j
    · refine .inl ⟨a, strandRadius r a u, ?_, c * (1 - r), mul_pos hc hr', ?_⟩
      · rcases a.direction_eq with h | h <;> simp only [strandRadius, h] <;>
          constructor <;> nlinarith [hu.1, hu.2]
      · exact Prod.ext rfl (Prod.ext rfl ((smul_smul _ _ _).trans (congrArg
          (· • ((1 : ℝ), deriv (w a) (strandRadius r a u))) (by ring))))
    · refine .inr (mem_iUnion.2 ⟨j, lo j + (hi j - lo j) * u, ?_, c * (hi j - lo j),
        mul_pos hc (sub_pos.2 (hlh j)), ?_⟩)
      · constructor <;> nlinarith [hu.1, hu.2, hlh j]
      · exact Prod.ext rfl (Prod.ext rfl (smul_smul _ _ _))
  · rintro (⟨a, ρ, hρ, c, hc, rfl⟩ | hq)
    · obtain ⟨v, hv, hvρ⟩ : ∃ v ∈ Icc (0 : ℝ) 1, strandRadius r a v = ρ := by
        rcases a.direction_eq with h | h
        · refine ⟨(ρ - r) / (1 - r), ⟨div_nonneg (by linarith [hρ.1]) hr'.le,
            (div_le_one hr').2 (by linarith [hρ.2])⟩, ?_⟩
          simp only [strandRadius, h]
          field_simp
          ring
        · refine ⟨(1 - ρ) / (1 - r), ⟨div_nonneg (by linarith [hρ.2]) hr'.le,
            (div_le_one hr').2 (by linarith [hρ.1])⟩, ?_⟩
          simp only [strandRadius, h]
          field_simp
          ring
      refine ⟨.inl a, v, hv, c / (1 - r), div_pos hc hr', ?_⟩
      rw [deriv_layerCurves hw hM]
      refine Prod.ext rfl (Prod.ext (Prod.ext hvρ.symm (by rw [← hvρ]; rfl)) ?_)
      simp only [hvρ, smul_smul]
      congr 1
      field_simp
    · obtain ⟨j, u, hu, c, hc, rfl⟩ := mem_iUnion.1 hq
      have hd : 0 < hi j - lo j := sub_pos.2 (hlh j)
      have hv : lo j + (hi j - lo j) * ((u - lo j) / (hi j - lo j)) = u := by field_simp; ring
      refine ⟨.inr j, (u - lo j) / (hi j - lo j), ⟨div_nonneg (by linarith [hu.1]) hd.le,
        (div_le_one hd).2 (by linarith [hu.2])⟩, c / (hi j - lo j), div_pos hc hd, ?_⟩
      rw [deriv_layerCurves hw hM]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp only [layerCurves, hv]
      · simp only [hv, smul_smul]
        rw [div_mul_cancel₀ c hd.ne']

/-- **Strands and born curves make a profile.**  The strands run over `[r, 1]` without meeting
and end on the strands `old a` of the outer cable; every born curve runs in the open shell over
its interval, immersed with `I` not tangent, and ends on the other strands of the outer cable. -/
theorem isProfile_layers {β : Type} {r : ℝ} (hr : r < 1)
    (w : Strand k → ℝ → ℂ) (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (old : Strand k → Strand l)
    (hold : ∀ a, (old a).1 = a.1 ∧ (old a).direction = a.direction)
    (hw0 : ∀ a, w a r = a.point) (hw1 : ∀ a, w a 1 = (old a).point)
    (hwinj : ∀ a b, ∀ ρ ∈ Icc r 1, a.1 = b.1 → w a ρ = w b ρ → a = b)
    (comp : β → Fin m) (M : β → ℝ → ℝ × ℂ) (hM : ∀ j, ContDiff ℝ ∞ (M j)) (lo hi : β → ℝ)
    (hlh : ∀ j, lo j < hi j) (hrad : ∀ j, ∀ u ∈ Icc (lo j) (hi j), (M j u).1 ∈ Ioc r 1)
    (hrad' : ∀ j, ∀ u ∈ Ioo (lo j) (hi j), (M j u).1 < 1)
    (hre : ∀ j, ∀ u ∈ Icc (lo j) (hi j), (deriv (M j) u).1 = 0 → (deriv (M j) u).2.re ≠ 0)
    (hinj : ∀ i j, ∀ u ∈ Icc (lo i) (hi i), ∀ v ∈ Icc (lo j) (hi j), comp i = comp j →
      M i u = M j v → i = j ∧ u = v)
    (hdisj : ∀ a j, ∀ u ∈ Icc (lo j) (hi j), a.1 = comp j → (M j u).2 ≠ w a (M j u).1)
    (hend : ∀ j u, u = lo j ∨ u = hi j → ∃ a : Strand l, comp j = a.1 ∧
      M j u = (1, a.point) ∧ 0 < a.direction * (deriv (M j) u).1)
    (hsurj : ∀ a : Strand l, (∃ a', old a' = a) ∨
      ∃ j u, (u = lo j ∨ u = hi j) ∧ comp j = a.1 ∧ M j u = (1, a.point)) :
    IsProfile r k l (layerComp comp) (layerCurves r k w M lo hi) := by
  have hr' : 0 < 1 - r := by linarith
  have hwd := fun a => (hw a).differentiable (by simp)
  have hMd := fun j => (hM j).differentiable (by simp)
  have hsr : ∀ (a : Strand k), ∀ u ∈ Icc (0 : ℝ) 1, strandRadius r a u ∈ Icc r 1 := by
    intro a u hu
    rcases a.direction_eq with h | h <;> simp only [strandRadius, h] <;>
      constructor <;> nlinarith [hu.1, hu.2]
  have hpar : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, lo j + (hi j - lo j) * u ∈ Icc (lo j) (hi j) := by
    intro j u hu
    constructor <;> nlinarith [hu.1, hu.2, hlh j]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | j)
    · have h : ContDiff ℝ ∞ (strandRadius r a) :=
        contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
      exact h.prodMk ((hw a).comp h)
    · exact (hM j).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  · rintro (a | j) u hu
    · exact hsr a u hu
    · exact Ioc_subset_Icc_self (hrad j _ (hpar j u hu))
  · rintro (a | j) u hu
    · show strandRadius r a u ∈ Ioo r 1
      rcases a.direction_eq with h | h <;> simp only [strandRadius, h] <;>
        constructor <;> nlinarith [hu.1, hu.2]
    · exact ⟨(hrad j _ (hpar j u (Ioo_subset_Icc_self hu))).1, hrad' j _
        ⟨by nlinarith [hu.1, hlh j], by nlinarith [hu.2, hlh j]⟩⟩
  · intro x u hu h
    rw [deriv_layerCurves hwd hMd] at h ⊢
    rcases x with a | j
    · simp [a.direction_ne_zero, hr'.ne'] at h
    · have hd : hi j - lo j ≠ 0 := (sub_pos.2 (hlh j)).ne'
      simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, hd, false_or] at h
      simp only [Prod.smul_snd, Complex.smul_re, smul_eq_mul]
      exact mul_ne_zero hd (hre j _ (hpar j u hu) h)
  · rintro (a | i) (b | j) u hu v hv hc h
    · have h1 : strandRadius r a u = strandRadius r b v := congrArg Prod.fst h
      have h2 : w a (strandRadius r a u) = w b (strandRadius r b v) := congrArg Prod.snd h
      rw [← h1] at h2
      obtain rfl := hwinj a b _ (hsr a u hu) hc h2
      refine ⟨rfl, ?_⟩
      simp only [strandRadius, add_right_inj, mul_eq_mul_left_iff, sub_left_inj] at h1
      exact h1.resolve_right (mul_ne_zero a.direction_ne_zero hr'.ne')
    · have h1 : strandRadius r a u = (M j (lo j + (hi j - lo j) * v)).1 := congrArg Prod.fst h
      have h2 : w a (strandRadius r a u) = (M j (lo j + (hi j - lo j) * v)).2 :=
        congrArg Prod.snd h
      rw [h1] at h2
      exact absurd h2.symm (hdisj a j _ (hpar j v hv) hc)
    · have h1 : (M i (lo i + (hi i - lo i) * u)).1 = strandRadius r b v := congrArg Prod.fst h
      have h2 : (M i (lo i + (hi i - lo i) * u)).2 = w b (strandRadius r b v) :=
        congrArg Prod.snd h
      rw [← h1] at h2
      exact absurd h2 (hdisj b i _ (hpar i u hu) hc.symm)
    · obtain ⟨rfl, huv⟩ := hinj i j _ (hpar i u hu) _ (hpar j v hv) hc h
      refine ⟨rfl, mul_left_cancel₀ (sub_pos.2 (hlh i)).ne' ?_⟩
      linarith
  · rintro (a | j) u hu
    · have hd := deriv_layerCurves (r := r) (lo := lo) (hi := hi) hwd hMd (.inl a) u
      have key : ∀ (b : ℝ), b = a.direction →
          0 < b * (deriv (layerCurves r k w M lo hi (.inl a)) u).1 := fun b hb => by
        rw [hd, hb]
        rcases a.direction_eq with h | h <;> simp [h, hr']
      have hru : strandRadius r a u = r ∨ strandRadius r a u = 1 := by
        rcases hu with rfl | rfl <;> rcases a.direction_eq with h | h <;>
          simp only [strandRadius, h] <;> first | (left; ring1) | (right; ring1)
      rcases hru with h | h
      · exact .inl ⟨a, rfl, by simp [layerCurves, h, hw0], key _ rfl⟩
      · exact .inr ⟨old a, (hold a).1.symm, by simp [layerCurves, h, hw1], key _ (hold a).2⟩
    · obtain ⟨a, ha, he, hs⟩ := hend j (lo j + (hi j - lo j) * u) (by
        rcases hu with rfl | rfl
        · left; ring
        · right; ring)
      refine .inr ⟨a, ha, he, ?_⟩
      rw [deriv_layerCurves hwd hMd]
      simp only [Prod.smul_fst, smul_eq_mul]
      nlinarith [mul_pos hs (sub_pos.2 (hlh j))]
  · intro a
    obtain ⟨u, hu, hru⟩ : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ strandRadius r a u = r := by
      rcases a.direction_eq with h | h
      · exact ⟨0, .inl rfl, by simp only [strandRadius, h]; ring⟩
      · exact ⟨1, .inr rfl, by simp only [strandRadius, h]; ring⟩
    exact ⟨.inl a, u, hu, rfl, by simp [layerCurves, hru, hw0]⟩
  · intro a
    rcases hsurj a with ⟨b, rfl⟩ | ⟨j, u, hu, hj, he⟩
    · obtain ⟨u, hu, hru⟩ : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ strandRadius r b u = 1 := by
        rcases b.direction_eq with h | h
        · exact ⟨1, .inr rfl, by simp only [strandRadius, h]; ring⟩
        · exact ⟨0, .inl rfl, by simp only [strandRadius, h]; ring⟩
      exact ⟨.inl b, u, hu, (hold b).1.symm, by simp [layerCurves, hru, hw1]⟩
    · rcases hu with rfl | rfl
      · exact ⟨.inr j, 0, .inl rfl, hj, by simp [layerCurves, he]⟩
      · exact ⟨.inr j, 1, .inr rfl, hj, by simp [layerCurves, he]⟩

end Lasagna.Shape

end
