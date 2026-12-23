/-
A diagram with one of its ribbons cut and the two new ends moved to the top face.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.RibbonGraph.Assembly
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# Cutting a ribbon

A ribbon of a diagram is cut at two parameters, the part between them is left out and the rest of
the diagram is moved by a map of space which fixes the coupons and the ends of the diagram and
carries the two new ends vertically to the top face.  An annulus becomes one ribbon, any other
ribbon two.

## Main results

* `RibbonGraphB.Diagram.exists_cutRibbon`: the cut diagram, with its figure.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff Manifold

universe v u

noncomputable section

namespace RibbonGraphB

open Chain

section Pieces

variable {n : ℕ} (ρ : Fin n)

/-- The piece with the base `e` of the ribbon `r` when the ribbon `ρ` is cut into two. -/
def cutBase (r : Fin n) (e : Bool) : Fin n ⊕ Unit :=
  if r = ρ ∧ e = true then Sum.inr () else Sum.inl r

/-- The ribbon of a piece. -/
def cutParent (p : Fin n ⊕ Unit) : Fin n :=
  Sum.elim id (fun _ => ρ) p

@[simp]
theorem cutParent_cutBase (r : Fin n) (e : Bool) : cutParent ρ (cutBase ρ r e) = r := by
  unfold cutBase cutParent
  split_ifs with h
  · exact h.1.symm
  · rfl

/-- Every base of a piece is a base of a ribbon or one of the two bases at the cut. -/
theorem cut_base_cases (z : (Fin n ⊕ Unit) × Bool) :
    z.1 = cutBase ρ (cutParent ρ z.1) z.2 ∨ z = (Sum.inl ρ, true) ∨ z = (Sum.inr (), false) := by
  obtain ⟨p | p, e⟩ := z
  · cases e
    · exact Or.inl (by simp [cutBase, cutParent])
    · by_cases h : p = ρ
      · subst h
        exact Or.inr (Or.inl rfl)
      · exact Or.inl (by simp [cutBase, cutParent, h])
  · cases e
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (by simp [cutBase, cutParent])

/-- The matching of the bases of the pieces: the two bases of an annulus are joined. -/
def cutMatching (ann : Fin n → Bool) : Matching (Fin n ⊕ Unit) where
  mate z := if z.1 = cutBase ρ (cutParent ρ z.1) z.2 ∧ ann (cutParent ρ z.1) = true then
    (cutBase ρ (cutParent ρ z.1) (!z.2), !z.2) else z
  mate_mate := by
    rintro ⟨p, e⟩
    by_cases h : p = cutBase ρ (cutParent ρ p) e ∧ ann (cutParent ρ p) = true
    · simp only [if_pos h, cutParent_cutBase, Bool.not_not, true_and, if_pos h.2]
      exact Prod.ext h.1.symm rfl
    · simp only [if_neg h]

theorem cutMatching_mate_eq {ann : Fin n → Bool} {z : (Fin n ⊕ Unit) × Bool} :
    (cutMatching ρ ann).mate z = z ↔
      ¬(z.1 = cutBase ρ (cutParent ρ z.1) z.2 ∧ ann (cutParent ρ z.1) = true) := by
  refine ⟨fun h hc => ?_, fun h => if_neg h⟩
  have := congrArg Prod.snd h
  simp [cutMatching, if_pos hc] at this

end Pieces

/-- Increasing changes of parameter of the interval onto the two parts left of it by a cut, which
fix the parameters near `0` and near `1`. -/
theorem exists_cut_parameter {t₀ t₁ : ℝ} (h₀ : 0 < t₀) (h₁ : t₁ < 1) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ s, 0 < deriv f s) ∧
      (∀ s, 0 < deriv g s) ∧ (∀ᶠ s in 𝓝 (0 : ℝ), f s = s) ∧ f 1 = t₀ ∧ g 0 = t₁ ∧
      ∀ᶠ s in 𝓝 (1 : ℝ), g s = s := by
  set a := min t₀ 1 / 4 with ha
  have hm : 0 < min t₀ 1 := lt_min h₀ one_pos
  obtain ⟨f, -, hf, hf₀, hf₁, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := a) (b := 1 - a) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := t₀ - 1)
    (by linarith [min_le_right t₀ 1]) one_pos one_pos (by linarith [min_le_left t₀ 1])
  set c := min (1 - t₁) 1 / 4 with hc
  have hm' : 0 < min (1 - t₁) 1 := lt_min (by linarith) one_pos
  obtain ⟨g, -, hg, hg₀, hg₁, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := c) (b := 1 - c) (α₀ := 1) (β₀ := t₁) (α₁ := 1) (β₁ := 0)
    (by linarith [min_le_right (1 - t₁) 1]) one_pos one_pos
    (by linarith [min_le_left (1 - t₁) 1])
  refine ⟨f, g, f.contMDiff.contDiff, g.contMDiff.contDiff, hf, hg, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < a by linarith)] with s hs
    simpa using hf₀ s hs.le
  · simpa using hf₁ 1 (by linarith)
  · simpa using hg₀ 0 (by linarith)
  · filter_upwards [Ioi_mem_nhds (show 1 - c < (1 : ℝ) by linarith)] with s hs
    simpa using hg₁ s hs.le

/-- Changes of parameter of the pieces which fix the parameters near the old bases and cover,
each point once, the parameters outside the part that is left out. -/
theorem exists_cut_family {n : ℕ} (ρ : Fin n) {t₀ t₁ : ℝ} (h₀ : 0 < t₀) (h₀₁ : t₀ < t₁)
    (h₁ : t₁ < 1) :
    ∃ τ : Fin n ⊕ Unit → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (τ p) ∧ ∀ s, 0 < deriv (τ p) s) ∧
      (∀ p, ∀ s ∈ Icc (0 : ℝ) 1, τ p s ∈ Icc (0 : ℝ) 1) ∧
      (∀ r e, ∀ᶠ s in 𝓝 (level e), τ (cutBase ρ r e) s = s) ∧
      (∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ e, τ p s = level e →
        p = cutBase ρ (cutParent ρ p) e ∧ s = level e) ∧
      (∀ p p', cutParent ρ p = cutParent ρ p' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        τ p s = τ p' s' → p = p' ∧ s = s') ∧
      (∀ p, cutParent ρ p = ρ → ∀ s ∈ Icc (0 : ℝ) 1, τ p s ∈ Icc t₀ t₁ →
        τ p s ∉ Ioo t₀ t₁ ∧ ((p = Sum.inl ρ ∧ s = 1) ∨ (p = Sum.inr () ∧ s = 0))) ∧
      (∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ¬(r = ρ ∧ u ∈ Ioo t₀ t₁) →
        ∃ p, ∃ s ∈ Icc (0 : ℝ) 1, cutParent ρ p = r ∧ τ p s = u) ∧
      τ (Sum.inl ρ) 1 = t₀ ∧ τ (Sum.inr ()) 0 = t₁ := by
  classical
  obtain ⟨f, g, hf, hg, hfd, hgd, hf0, hf1, hg0, hg1⟩ := exists_cut_parameter h₀ h₁
  -- the changes of parameter of the pieces
  set par := cutParent ρ with hpar
  set bas := cutBase ρ with hbas
  set τ : Fin n ⊕ Unit → ℝ → ℝ :=
    Sum.elim (fun r => if r = ρ then f else id) fun _ => g with hτ
  have hτρ : τ (Sum.inl ρ) = f := by simp [hτ]
  have hτne : ∀ r, r ≠ ρ → τ (Sum.inl r) = id := fun r hr => by simp [hτ, hr]
  have hτr : τ (Sum.inr ()) = g := rfl
  have hτs : ∀ p, ContDiff ℝ ∞ (τ p) ∧ ∀ s, 0 < deriv (τ p) s := by
    rintro (r | _)
    · by_cases hr : r = ρ
      · subst hr; rw [hτρ]; exact ⟨hf, hfd⟩
      · rw [hτne r hr]; exact ⟨contDiff_id, fun s => by simp⟩
    · exact ⟨hg, hgd⟩
  have hmono : ∀ p, StrictMono (τ p) := fun p => strictMono_of_deriv_pos (hτs p).2
  have hf00 : f 0 = 0 := hf0.self_of_nhds
  have hg11 : g 1 = 1 := hg1.self_of_nhds
  have hrange : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, τ p s ∈ Icc (0 : ℝ) 1 := by
    intro p s hs
    have ha := (hmono p).monotone hs.1
    have hb := (hmono p).monotone hs.2
    rcases p with r | _
    · by_cases hr : r = ρ
      · subst hr
        rw [hτρ] at ha hb ⊢
        exact ⟨hf00 ▸ ha, by linarith⟩
      · rwa [hτne r hr]
    · rw [hτr] at ha hb ⊢
      exact ⟨by linarith, hg11 ▸ hb⟩
  have hnear : ∀ r e, ∀ᶠ s in 𝓝 (level e), τ (bas r e) s = s := by
    intro r e
    cases e
    · by_cases hr : r = ρ
      · subst hr
        filter_upwards [hf0] with s hs
        simpa [hbas, cutBase, hτρ] using hs
      · exact Eventually.of_forall fun s => by simp [hbas, cutBase, hτne r hr]
    · by_cases hr : r = ρ
      · subst hr
        filter_upwards [hg1] with s hs
        simpa [hbas, cutBase, hτr] using hs
      · exact Eventually.of_forall fun s => by simp [hbas, cutBase, hr, hτne r hr]
  have hlev : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ e, τ p s = level e →
      p = bas (par p) e ∧ s = level e := by
    intro p s hs e he
    have hp : p = bas (par p) e := by
      by_contra hne
      rcases cut_base_cases ρ (p, e) with h | h | h
      · exact hne h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hτρ] at he
        linarith [(hτρ ▸ hmono (Sum.inl ρ)).monotone hs.2, (show level true = 1 by rfl)]
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hτr] at he
        linarith [(hτr ▸ hmono (Sum.inr ())).monotone hs.1, (show level false = 0 by rfl)]
    refine ⟨hp, (hmono p).injective ?_⟩
    have := (hnear (par p) e).self_of_nhds
    rw [← hp] at this
    rw [he, this]
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, f s ≤ t₀ ∧ (f s = t₀ → s = 1) := fun s hs =>
    ⟨hf1 ▸ (hτρ ▸ hmono (Sum.inl ρ)).monotone hs.2,
      fun h => (hτρ ▸ hmono (Sum.inl ρ)).injective (h.trans hf1.symm)⟩
  have hhigh : ∀ s ∈ Icc (0 : ℝ) 1, t₁ ≤ g s ∧ (g s = t₁ → s = 0) := fun s hs =>
    ⟨hg0 ▸ (hτr ▸ hmono (Sum.inr ())).monotone hs.1,
      fun h => (hτr ▸ hmono (Sum.inr ())).injective (h.trans hg0.symm)⟩
  have hsame : ∀ p p', par p = par p' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      τ p s = τ p' s' → p = p' ∧ s = s' := by
    intro p p' hpp s hs s' hs' he
    have : p = p' := by
      rcases p with r | _ <;> rcases p' with r' | _
      · exact congrArg Sum.inl hpp
      · obtain rfl : r = ρ := hpp
        rw [hτρ, hτr] at he
        linarith [(hlow s hs).1, (hhigh s' hs').1]
      · obtain rfl : ρ = r' := hpp
        rw [hτρ, hτr] at he
        linarith [(hlow s' hs').1, (hhigh s hs).1]
      · rfl
    subst this
    exact ⟨rfl, (hmono p).injective he⟩
  have hkept : ∀ p, par p = ρ → ∀ s ∈ Icc (0 : ℝ) 1, τ p s ∈ Icc t₀ t₁ →
      τ p s ∉ Ioo t₀ t₁ ∧ ((p = Sum.inl ρ ∧ s = 1) ∨ (p = Sum.inr () ∧ s = 0)) := by
    rintro (r | _) hp s hs ⟨hl, hh⟩
    · obtain rfl : r = ρ := hp
      rw [hτρ] at hl ⊢
      exact ⟨fun h => h.1.not_ge (hlow s hs).1,
        Or.inl ⟨rfl, (hlow s hs).2 (le_antisymm (hlow s hs).1 hl)⟩⟩
    · rw [hτr] at hh ⊢
      exact ⟨fun h => h.2.not_ge (hhigh s hs).1,
        Or.inr ⟨rfl, (hhigh s hs).2 (le_antisymm hh (hhigh s hs).1)⟩⟩
  have hsplit : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ¬(r = ρ ∧ u ∈ Ioo t₀ t₁) →
      ∃ p, ∃ s ∈ Icc (0 : ℝ) 1, par p = r ∧ τ p s = u := by
    intro r u hu hne
    have hiv : ∀ p : Fin n ⊕ Unit, u ∈ Icc (τ p 0) (τ p 1) →
        ∃ s ∈ Icc (0 : ℝ) 1, τ p s = u := fun p h =>
      intermediate_value_Icc zero_le_one (hτs p).1.continuous.continuousOn h
    by_cases hr : r = ρ
    · subst hr
      rcases le_or_gt u t₀ with h | h
      · obtain ⟨s, hs, e⟩ := hiv (Sum.inl r) (by rw [hτρ, hf00, hf1]; exact ⟨hu.1, h⟩)
        exact ⟨_, s, hs, rfl, e⟩
      · obtain ⟨s, hs, e⟩ := hiv (Sum.inr ()) (by
          rw [hτr, hg0, hg11]
          exact ⟨not_lt.1 fun h' => hne ⟨rfl, h, h'⟩, hu.2⟩)
        exact ⟨_, s, hs, rfl, e⟩
    · exact ⟨Sum.inl r, u, hu, rfl, by rw [hτne r hr]; rfl⟩
  exact ⟨τ, hτs, hrange, hnear, hlev, hsame, hkept, hsplit, hτρ ▸ hf1, hτr ▸ hg0⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B B' : Boundary C} (D : Diagram A B)

/-- **A cut ribbon.**  The ribbon `ρ` of `D` is cut at `t₀` and `t₁`, and the rest of the diagram
is moved by `θ`, which fixes the coupons and the ends and carries the new ends vertically to the
points `a₀`, `a₁` of the top face. -/
theorem exists_cutRibbon (ρ : Fin D.graph.ribbons) {t₀ t₁ : ℝ} (h₀ : 0 < t₀) (h₀₁ : t₀ < t₁)
    (h₁ : t₁ < 1) {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hinj : Function.Injective θ) (hdθ : ∀ x, Function.Injective (fderiv ℝ θ x))
    (hplaque : ∀ c, ∀ q ∈ unitSquare, θ =ᶠ[𝓝 (D.plaque c q)] id)
    (hends : ∀ top, ∀ a ∈ (if top then B else A).pts,
      θ =ᶠ[𝓝 (a.1.1, a.1.2, level top)] id)
    (hcube : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, D.strand r u ∈ openCube →
      D.strand r u ∉ D.strand ρ '' Icc t₀ t₁ → θ (D.strand r u) ∈ openCube)
    {a₀ a₁ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (hB' : B'.pts = insert a₀ (insert a₁ B.pts))
    (hc₀ : D.colouring.ribbon ρ = a₀.2.2.1) (hd₀ : a₀.2.2.2 = D.graph.dir ρ)
    (hp₀ : θ (D.strand ρ t₀) = (a₀.1.1, a₀.1.2, 1))
    (hv₀ : fderiv ℝ θ (D.strand ρ t₀) (D.framing ρ t₀) = (a₀.2.1.1, a₀.2.1.2, 0))
    (hl₀ : ∀ᶠ s in 𝓝 t₀, (θ (D.strand ρ s)).1 = a₀.1.1 ∧ (θ (D.strand ρ s)).2.1 = a₀.1.2 ∧
      fderiv ℝ θ (D.strand ρ s) (D.framing ρ s) = (a₀.2.1.1, a₀.2.1.2, 0))
    (hc₁ : D.colouring.ribbon ρ = a₁.2.2.1) (hd₁ : a₁.2.2.2 = !D.graph.dir ρ)
    (hp₁ : θ (D.strand ρ t₁) = (a₁.1.1, a₁.1.2, 1))
    (hv₁ : fderiv ℝ θ (D.strand ρ t₁) (D.framing ρ t₁) = (a₁.2.1.1, a₁.2.1.2, 0))
    (hl₁ : ∀ᶠ s in 𝓝 t₁, (θ (D.strand ρ s)).1 = a₁.1.1 ∧ (θ (D.strand ρ s)).2.1 = a₁.1.2 ∧
      fderiv ℝ θ (D.strand ρ s) (D.framing ρ s) = (a₁.2.1.1, a₁.2.1.2, 0)) :
    ∃ D' : Diagram A B', D'.figure = Figure.map θ
      ({w ∈ D.figure.1 | w.1 ∉ D.strand ρ '' Ioo t₀ t₁}, D.figure.2) := by
  classical
  obtain ⟨τ, hτs, hrange, hnear, hlev, hsame, hkept, hsplit, hτ₀, hτ₁⟩ :=
    exists_cut_family ρ h₀ h₀₁ h₁
  set par := cutParent ρ with hpar
  set bas := cutBase ρ with hbas
  have hout : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc t₀ t₁,
      D.strand (par p) (τ p s) = D.strand ρ w → par p = ρ ∧ τ p s = w := by
    intro p s hs w hw he
    obtain ⟨h, h' | ⟨-, h'⟩⟩ := D.strand_injective _ _ _ _ (hrange p s hs)
      ⟨h₀.le.trans hw.1, hw.2.trans h₁.le⟩ he
    · exact ⟨h, h'⟩
    · obtain ⟨h2, h3⟩ := hrange p s hs
      rcases (abs_eq zero_le_one).1 h' with h' | h' <;> linarith [hw.1, hw.2]
  -- the curves of the pieces
  set γ : Fin D.graph.ribbons ⊕ Unit → ℝ → ℝ × ℝ × ℝ :=
    fun p s => θ (D.strand (par p) (τ p s)) with hγdef
  set ν : Fin D.graph.ribbons ⊕ Unit → ℝ → ℝ × ℝ × ℝ :=
    fun p s => fderiv ℝ θ (D.strand (par p) (τ p s)) (D.framing (par p) (τ p s)) with hνdef
  have hγd : ∀ p s, deriv (γ p) s = deriv (τ p) s •
      fderiv ℝ θ (D.strand (par p) (τ p s)) (deriv (D.strand (par p)) (τ p s)) := fun p s => by
    rw [← map_smul]
    exact ((hθ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((D.strand_contDiff (par p)).differentiable (by simp) _).hasDerivAt.scomp s
        ((hτs p).1.differentiable (by simp) s).hasDerivAt)).deriv
  have hkeep : ∀ r e, D.graph.annular r = true ∨ (∃ c top, (r, e) ∈ D.graph.legs c top) ∨
      D.graph.IsFree (r, e) → ∀ᶠ s in 𝓝 (level e),
        γ (bas r e) s = θ (D.strand r s) ∧
          ν (bas r e) s = fderiv ℝ θ (D.strand r s) (D.framing r s) := fun r e _ => by
    filter_upwards [hnear r e] with s hs
    simp only [hγdef, hνdef, hpar, hbas, cutParent_cutBase]
    rw [hbas] at hs
    rw [hs]
    exact ⟨rfl, rfl⟩
  have hfix : ∀ r e, D.graph.IsFree (r, e) ∨ (∃ c top, (r, e) ∈ D.graph.legs c top) →
      γ (bas r e) =ᶠ[𝓝 (level e)] D.strand r ∧ ν (bas r e) =ᶠ[𝓝 (level e)] D.framing r := by
    intro r e hre
    have hid : θ =ᶠ[𝓝 (D.strand r (level e))] id := by
      rcases hre with hfree | ⟨c, top, hl⟩
      · obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end (r, e) hfree
        rw [show D.strand r (level e) = (a.1.1, a.1.2, level top) from hv.1]
        exact hends top a ha
      · obtain ⟨xs, -, hxs, hall⟩ := D.legs_attached c top
        obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hall
        obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hl
        have hmem : ((r, e), xs[i]'(hlen ▸ hi)) ∈ (D.graph.legs c top).zip xs :=
          List.mem_iff_getElem.2 ⟨i, by simp [← hlen, hi], by simp [hie]⟩
        rw [(hzip hmem).1]
        exact hplaque c _ ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)),
          by cases top <;> simp [level]⟩
    have hev := (D.strand_contDiff r).continuous.continuousAt.eventually
      (hid.eventuallyEq_nhds)
    constructor
    · filter_upwards [hkeep r e (Or.inr hre.symm), hev] with s hs hs'
      rw [hs.1, hs'.self_of_nhds]
      rfl
    · filter_upwards [hkeep r e (Or.inr hre.symm), hev] with s hs hs'
      rw [hs.2, hs'.fderiv_eq, fderiv_id]
      rfl
  have hfree_mate : ∀ z : (Fin D.graph.ribbons ⊕ Unit) × Bool,
      z.1 = bas (par z.1) z.2 → (cutMatching ρ D.graph.annular).mate z = z →
      (∀ c top, z ∉ (D.graph.legs c top).map fun b => (bas b.1 b.2, b.2)) →
      D.graph.IsFree (par z.1, z.2) := by
    intro z hz hm hl
    refine ⟨?_, fun c top hmem => hl c top (List.mem_map.2 ⟨_, hmem, Prod.ext hz.symm rfl⟩)⟩
    by_contra h
    exact (cutMatching_mate_eq ρ).1 hm ⟨hz, by simpa using h⟩
  have hlegs : ∀ b c top, (bas (b : Fin D.graph.ribbons × Bool).1 b.2, b.2) ∈
      (D.graph.legs c top).map (fun b => (bas b.1 b.2, b.2)) → b ∈ D.graph.legs c top := by
    intro b c top hb
    obtain ⟨b', hb', he⟩ := List.mem_map.1 hb
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have h3 := congrArg par h1
    simp only [hpar, hbas, cutParent_cutBase] at h3
    rwa [show b = b' from Prod.ext h3.symm h2.symm]
  have hnewfree : ∀ c top, (Sum.inl ρ, true) ∉
      (D.graph.legs c top).map (fun b => (bas b.1 b.2, b.2)) ∧
      ((Sum.inr (), false) : (Fin D.graph.ribbons ⊕ Unit) × Bool) ∉
      (D.graph.legs c top).map (fun b => (bas b.1 b.2, b.2)) := by
    intro c top
    constructor <;> intro h <;> obtain ⟨b, -, hb⟩ := List.mem_map.1 h <;>
      obtain ⟨hb1, hb2⟩ := Prod.mk.inj hb <;>
      simp only [hbas, cutBase, hb2, and_true, Bool.false_eq_true, and_false, if_false,
        reduceCtorEq] at hb1
    split_ifs at hb1 with hb3
    exact hb3 (Sum.inl.inj hb1)
  have hnewmate : (cutMatching ρ D.graph.annular).mate (Sum.inl ρ, true) = (Sum.inl ρ, true) ∧
      (cutMatching ρ D.graph.annular).mate (Sum.inr (), false) = (Sum.inr (), false) :=
    ⟨(cutMatching_mate_eq ρ).2 (by simp [cutBase, cutParent]),
      (cutMatching_mate_eq ρ).2 (by simp [cutBase, cutParent])⟩
  have hl_add : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 (level true)) := by
    simpa [level] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add 1
  have hl_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 (level false)) := by
    exact tendsto_id
  have hl_neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (level false)) := by
    simpa [level] using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have hl_sub : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 (level true)) := by
    simpa [level] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_sub 1
  let T : Assembly A B' (Fin D.graph.ribbons ⊕ Unit) (Fin D.graph.coupons) :=
    { M := cutMatching ρ D.graph.annular
      dir := D.graph.dir ∘ par
      col := D.colouring.ribbon ∘ par
      legs := fun c top => (D.graph.legs c top).map fun b => (bas b.1 b.2, b.2)
      arrow := fun c => Arrow.mk (D.colouring.coupon c)
      curve := γ
      frame := ν
      plaque := D.plaque
      legs_nodup := fun c top => (D.graph.legs_nodup c top).map_on fun b _ b' _ h =>
        Prod.ext (by
          have := congrArg par (Prod.mk.inj h).1
          simpa [hpar, hbas] using this) (Prod.mk.inj h).2
      legs_disjoint := fun c top c' top' hne z hz hz' => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
        exact D.graph.legs_disjoint c top c' top' hne hb (hlegs b c' top' hz')
      legs_unmatched := fun c top z hz => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
        refine (cutMatching_mate_eq ρ).2 fun h => D.graph.annular_not_leg b.1 b.2 c top ?_ hb
        simpa [hbas] using h.2
      mate_col := fun z => by
        by_cases h : (cutMatching ρ D.graph.annular).mate z = z
        · rw [h]
        · simp only [cutMatching_mate_eq, not_not] at h
          simp [cutMatching, if_pos h, hpar]
      mate_dir := fun z h => by
        simp only [ne_eq, cutMatching_mate_eq, not_not] at h
        simp [cutMatching, if_pos h, hpar]
      arrow_left := fun c => by
        show D.graph.baseColour D.colouring.ribbon c false = _
        refine (congrArg tensorList (List.map_congr_left fun b _ => ?_)).trans
          (congrArg tensorList List.map_map).symm
        show _ = D.graph.legColour D.colouring.ribbon true (par (bas b.1 b.2), b.2)
        rw [show par (bas b.1 b.2) = b.1 from cutParent_cutBase ρ _ _]
        rfl
      arrow_right := fun c => by
        show D.graph.baseColour D.colouring.ribbon c true = _
        refine (congrArg tensorList (List.map_congr_left fun b _ => ?_)).trans
          (congrArg tensorList List.map_map).symm
        show _ = D.graph.legColour D.colouring.ribbon false (par (bas b.1 b.2), b.2)
        rw [show par (bas b.1 b.2) = b.1 from cutParent_cutBase ρ _ _]
        rfl
      curve_contDiff := fun p => hθ.comp ((D.strand_contDiff _).comp (hτs p).1)
      frame_contDiff := fun p => contDiff_fderiv_comp_apply hθ
        ((D.strand_contDiff _).comp (hτs p).1) ((D.framing_contDiff _).comp (hτs p).1)
      plaque_contDiff := D.plaque_contDiff
      fits_curve := fun x hx => by
        simp only [ne_eq, cutMatching_mate_eq, not_not] at hx
        obtain ⟨p, e⟩ := x
        obtain ⟨hp, hann⟩ := hx
        simp only [turn] at hp hann
        have hper := (D.annular_periodic _ hann).1
        have h1 := hkeep (cutParent ρ p) (!e) (Or.inl hann)
        have h2 := hkeep (cutParent ρ p) e (Or.inl hann)
        simp only [hbas] at h1 h2
        rw [← hp] at h1
        cases e
        · filter_upwards [hl_add.eventually h1,
            hl_id.eventually h2] with t ht1 ht2
          simp only [trav, cutMatching, turn, if_pos (And.intro hp hann), Bool.not_not,
            Bool.false_eq_true, if_false]
          rw [ht1.1, ht2.1, add_comm (1 : ℝ), hper t]
        · filter_upwards [hl_neg.eventually h1,
            hl_sub.eventually h2]
            with t ht1 ht2
          simp only [trav, cutMatching, turn, if_pos (And.intro hp hann), Bool.not_not, if_true]
          rw [show (1 : ℝ) - (1 + t) = -t by ring, ht1.1, ht2.1,
            show 1 - t = -t + 1 by ring, hper]
      fits_frame := fun x hx => by
        simp only [ne_eq, cutMatching_mate_eq, not_not] at hx
        obtain ⟨p, e⟩ := x
        obtain ⟨hp, hann⟩ := hx
        simp only [turn] at hp hann
        obtain ⟨hper, hper'⟩ := D.annular_periodic _ hann
        have h1 := hkeep (cutParent ρ p) (!e) (Or.inl hann)
        have h2 := hkeep (cutParent ρ p) e (Or.inl hann)
        simp only [hbas] at h1 h2
        rw [← hp] at h1
        cases e
        · filter_upwards [hl_add.eventually h1,
            hl_id.eventually h2] with t ht1 ht2
          simp only [trav, cutMatching, turn, if_pos (And.intro hp hann), Bool.not_not,
            Bool.false_eq_true, if_false]
          rw [ht1.2, ht2.2, add_comm (1 : ℝ), hper t, hper' t]
        · filter_upwards [hl_neg.eventually h1,
            hl_sub.eventually h2]
            with t ht1 ht2
          simp only [trav, cutMatching, turn, if_pos (And.intro hp hann), Bool.not_not, if_true]
          rw [show (1 : ℝ) - (1 + t) = -t by ring, ht1.2, ht2.2,
            show 1 - t = -t + 1 by ring, hper, hper']
      independent := fun p s hs => by
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        rw [hγd, smul_smul] at hxy
        simp only [hνdef, ← map_smul, ← map_add] at hxy
        obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1
          (D.framing_independent _ _ (hrange p s hs)) _ _
          (hdθ _ (hxy.trans (map_zero _).symm))
        exact ⟨(mul_eq_zero.1 hx).resolve_right ((hτs p).2 s).ne', hy⟩
      curve_injective := fun p p' s s' hs hs' he => by
        obtain ⟨hpp, hu⟩ := D.strand_injective _ _ _ _ (hrange p s hs) (hrange p' s' hs')
          (hinj he)
        rcases hu with hu | ⟨hann, hu⟩
        · exact Or.inl (hsame p p' hpp s hs s' hs' hu)
        · obtain ⟨e, h1, h2⟩ : ∃ e, τ p s = level e ∧ τ p' s' = level (!e) := by
            obtain ⟨a1, a2⟩ := hrange p s hs
            obtain ⟨b1, b2⟩ := hrange p' s' hs'
            rcases (abs_eq zero_le_one).1 hu with hu | hu
            · exact ⟨true, by show _ = (1 : ℝ); linarith, by show _ = (0 : ℝ); linarith⟩
            · exact ⟨false, by show _ = (0 : ℝ); linarith, by show _ = (1 : ℝ); linarith⟩
          obtain ⟨hp1, hs1⟩ := hlev p s hs e h1
          obtain ⟨hp2, hs2⟩ := hlev p' s' hs' (!e) h2
          refine Or.inr ⟨e, !e, hs1, hs2, ?_, by simp⟩
          simp only [cutMatching]
          rw [if_pos ⟨hp1, hann⟩]
          exact Prod.ext (hp2.trans (congrArg (bas · (!e)) hpp.symm)).symm rfl
      plaque_upward := D.plaque_upward
      plaque_immersion := D.plaque_immersion
      plaque_injective := fun c c' q q' => D.plaque_injective c c' q q'
      plaque_mem_openCube := D.plaque_mem_openCube
      curve_plaque := fun p c s q hs hq he => by
        obtain ⟨e, top, hl, hu, hq2⟩ := D.strand_plaque _ c _ q (hrange p s hs) hq
          (hinj (he.trans (hplaque c q hq).self_of_nhds.symm))
        obtain ⟨hp, hse⟩ := hlev p s hs e hu
        exact ⟨e, top, List.mem_map.2 ⟨_, hl, Prod.ext hp.symm rfl⟩, hse, hq2⟩
      legs_attached := fun c top => by
        obtain ⟨xs, hsort, hxs, hall⟩ := D.legs_attached c top
        obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hall
        refine ⟨xs, hsort, hxs,
          List.forall₂_map_left_iff.2 (List.forall₂_iff_zip.2 ⟨hlen, fun {b x} hbx => ?_⟩)⟩
        obtain ⟨h1, h2, h3⟩ := hzip hbx
        obtain ⟨e1, e2⟩ := hfix b.1 b.2 (Or.inr ⟨c, top, (List.of_mem_zip hbx).1⟩)
        exact ⟨e1.self_of_nhds.trans h1, by rw [e1.deriv_eq]; exact h2,
          by rw [e2.self_of_nhds]; exact h3⟩
      curve_mem_openCube := fun p s hs h => by
        refine hcube _ _ (hrange p s hs) ?_ ?_
        · refine D.strand_mem_openCube _ _ (hrange p s hs) fun e hfree he => ?_
          obtain ⟨hp, hse⟩ := hlev p s hs e he
          refine h e ((cutMatching_mate_eq ρ).2 fun hh => ?_) (fun c top hm => ?_) hse
          · exact Bool.false_ne_true (hfree.1.symm.trans hh.2)
          · rw [hp] at hm
            exact hfree.2 c top (hlegs (par p, e) c top hm)
        · rintro ⟨w, hw, he⟩
          obtain ⟨hpρ, rfl⟩ := hout p s hs w hw he.symm
          rcases (hkept p hpρ s hs hw).2 with ⟨rfl, hse⟩ | ⟨rfl, hse⟩
          · exact h true hnewmate.1 (fun c top => (hnewfree c top).1) hse
          · exact h false hnewmate.2 (fun c top => (hnewfree c top).2) hse
      outer_end := fun z hm hl => by
        rcases cut_base_cases ρ z with hz | rfl | rfl
        · obtain ⟨top, a, ha, hcol, hup, h1, h2, h3⟩ := D.free_end _ (hfree_mate z hz hm hl)
          obtain ⟨e1, e2⟩ := hfix _ _ (Or.inl (hfree_mate z hz hm hl))
          simp only [hbas] at e1 e2
          rw [← hz] at e1 e2
          refine ⟨top, a, ?_, hcol, hup, e1.self_of_nhds.trans h1,
            e2.self_of_nhds.trans h2, ?_⟩
          · cases top
            · exact ha
            · simp only [if_true, hB']
              exact mem_insert_of_mem _ (mem_insert_of_mem _ ha)
          · filter_upwards [h3, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2] with s hs hs1 hs2
            rw [hs1, hs2, e2.self_of_nhds]
            exact hs
        · refine ⟨true, a₀, by simp [hB'], hc₀, ?_, ?_, ?_, ?_⟩
          · simpa [hpar, cutParent] using hd₀
          · simpa [hγdef, hpar, cutParent, hτ₀, level] using hp₀
          · simpa [hνdef, hpar, cutParent, hτ₀, level] using hv₀
          · have hlim : Tendsto (τ (Sum.inl ρ)) (𝓝 (level true)) (𝓝 t₀) := by
              rw [← hτ₀]; exact (hτs _).1.continuous.continuousAt
            filter_upwards [nhdsWithin_le_nhds (hlim.eventually hl₀)] with s hs
            simp only [hγdef, hνdef, hpar, cutParent, Sum.elim_inl, id_eq,
              show level true = (1 : ℝ) from rfl, hτ₀, hv₀]
            exact hs
        · refine ⟨true, a₁, by simp [hB'], hc₁, ?_, ?_, ?_, ?_⟩
          · simpa [hpar, cutParent] using hd₁
          · simpa [hγdef, hpar, cutParent, hτ₁, level] using hp₁
          · simpa [hνdef, hpar, cutParent, hτ₁, level] using hv₁
          · have hlim : Tendsto (τ (Sum.inr ())) (𝓝 (level false)) (𝓝 t₁) := by
              rw [← hτ₁]; exact (hτs _).1.continuous.continuousAt
            filter_upwards [nhdsWithin_le_nhds (hlim.eventually hl₁)] with s hs
            simp only [hγdef, hνdef, hpar, cutParent, Sum.elim_inr,
              show level false = (0 : ℝ) from rfl, hτ₁, hv₁]
            exact hs
      boundary_covered := fun top a ha => by
        have hold : a ∈ (if top then B else A).pts →
            ∃ z, (cutMatching ρ D.graph.annular).mate z = z ∧
              (∀ c top, z ∉ (D.graph.legs c top).map fun b => (bas b.1 b.2, b.2)) ∧
              γ z.1 (level z.2) = (a.1.1, a.1.2, level top) := fun ha => by
          obtain ⟨⟨r, e⟩, hfree, he⟩ := D.boundary_covered top a ha
          refine ⟨(bas r e, e), (cutMatching_mate_eq ρ).2 fun h => ?_,
            fun c t hm => hfree.2 c t (hlegs (r, e) c t hm),
            (hfix r e (Or.inl hfree)).1.self_of_nhds.trans he⟩
          exact Bool.false_ne_true (hfree.1.symm.trans (by simpa [hbas] using h.2))
        cases top
        · exact hold ha
        · simp only [if_true, hB', mem_insert_iff] at ha
          rcases ha with rfl | rfl | ha
          · exact ⟨(Sum.inl ρ, true), hnewmate.1, fun c t => (hnewfree c t).1,
              by simpa [hγdef, hpar, cutParent, hτ₀, level] using hp₀⟩
          · exact ⟨(Sum.inr (), false), hnewmate.2, fun c t => (hnewfree c t).2,
              by simpa [hγdef, hpar, cutParent, hτ₁, level] using hp₁⟩
          · exact hold ha }
  refine ⟨T.diagram, T.figure_diagram.trans (Prod.ext ?_ ?_)⟩
  · ext z
    constructor
    · rintro ⟨p, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨(D.strand (par p) (τ p s), (a * deriv (τ p) s * outward (D.graph.dir (par p))) •
          deriv (D.strand (par p)) (τ p s), b • D.framing (par p) (τ p s) +
          (c * deriv (τ p) s) • deriv (D.strand (par p)) (τ p s), D.colouring.ribbon (par p)),
        ⟨⟨par p, τ p s, hrange p s hs, a * deriv (τ p) s, mul_pos ha ((hτs p).2 s), b, hb,
          _, rfl⟩, fun ⟨w, hw, he⟩ => ?_⟩, ?_⟩
      · obtain ⟨hpρ, rfl⟩ := hout p s hs w (Ioo_subset_Icc_self hw) he.symm
        exact (hkept p hpρ s hs (Ioo_subset_Icc_self hw)).1 hw
      · show (θ _, fderiv ℝ θ _ _, fderiv ℝ θ _ _, _) = (γ p s, (a * outward _) • deriv (γ p) s,
          b • ν p s + c • deriv (γ p) s, _)
        rw [hγd, map_smul, map_add, map_smul, map_smul, smul_smul, smul_smul, mul_right_comm]
        rfl
    · rintro ⟨_, ⟨⟨r, u, hu, a, ha, b, hb, c, rfl⟩, hnot⟩, rfl⟩
      obtain ⟨p, s, hs, rfl, rfl⟩ := hsplit r u hu fun h => hnot ⟨u, h.2, by rw [h.1]⟩
      have hd := (hτs p).2 s
      refine ⟨p, s, hs, a / deriv (τ p) s, div_pos ha hd, b, hb, c / deriv (τ p) s, ?_⟩
      show (θ _, fderiv ℝ θ _ _, fderiv ℝ θ _ _, _) = (γ p s,
        (a / deriv (τ p) s * outward (D.graph.dir (par p))) • deriv (γ p) s,
        b • ν p s + (c / deriv (τ p) s) • deriv (γ p) s, _)
      rw [hγd, map_smul, map_add, map_smul, map_smul, smul_smul, smul_smul,
        div_mul_cancel₀ _ hd.ne', mul_right_comm, div_mul_cancel₀ _ hd.ne']
      rfl
  · show range (fun κ => (unitSquare.domRestrict (D.plaque κ), Arrow.mk (D.colouring.coupon κ))) =
      (fun w => (θ ∘ w.1, w.2)) '' D.couponFigure
    rw [Diagram.couponFigure, ← range_comp]
    exact congrArg range (funext fun κ => Prod.ext (funext fun q =>
      ((hplaque κ q.1 q.2).self_of_nhds).symm) rfl)

end Diagram

end RibbonGraphB

end
