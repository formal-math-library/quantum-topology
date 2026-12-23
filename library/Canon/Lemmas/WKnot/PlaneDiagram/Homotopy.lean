import Canon.Lemmas.Analysis.PlaneFamily
import Canon.Lemmas.WKnot.PlaneDiagram.Basic

/-!
# Homotopies that keep the real crossings

Planar isotopies, the virtual Reidemeister moves and the mixed move are homotopies of an arc which
keep its real crossings.  Diagrams that are joined by such a homotopy have one Gauss diagram.

## Main definitions

* `WKnot.PlaneDiagram.VirtuallyHomotopic`: some homotopy that keeps the real crossings joins two
  long v-knot diagrams.

## Main results

* `WKnot.PlaneDiagram.VirtuallyHomotopic.hasGaussDiagram`: it keeps the Gauss diagram.
-/

open Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace WKnot.PlaneDiagram

/-- Two long v-knot diagrams are **virtually homotopic** if a smooth homotopy, fixed far out,
carries the arc of one to that of the other and takes the real crossings along: the two strands
of each stay together and transverse, and no two real crossings meet.  Otherwise the arc moves
freely, so that virtual crossings come and go. -/
def VirtuallyHomotopic (D D' : PlaneDiagram) : Prop :=
  ∃ (c : ℝ → ℝ → ℂ) (θ : ℝ × ℝ → ℝ → ℝ × ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1 p.2) ∧
    (∃ R : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ |t| → c u t = t) ∧ c 0 = D.curve ∧ c 1 = D'.curve ∧
    (∀ x ∈ D.real, Continuous (θ x) ∧ θ x 0 = x) ∧ D.real.image (θ · 1) = D'.real ∧
    ∀ u ∈ Icc (0 : ℝ) 1, (∀ x ∈ D.real, c u (θ x u).1 = c u (θ x u).2 ∧
      (conj (deriv (c u) (θ x u).1) * deriv (c u) (θ x u).2).im ≠ 0) ∧
      ∀ x ∈ D.real, ∀ y ∈ D.real, c u (θ x u).1 = c u (θ y u).1 → x = y

/-- A continuous function on the unit interval without zeros does not change its sign. -/
theorem pos_of_ne_zero {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ u ∈ Icc (0 : ℝ) 1, g u ≠ 0)
    (h0 : 0 < g 0) : 0 < g 1 := by
  by_contra h1
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn ⟨not_lt.1 h1, h0.le⟩
  exact h u hu hu0

variable {D D' : PlaneDiagram} {G : LongGaussDiagram}

/-- A homotopy that keeps the real crossings keeps the Gauss diagram. -/
theorem VirtuallyHomotopic.hasGaussDiagram (h : D.VirtuallyHomotopic D')
    (hG : D.HasGaussDiagram G) : D'.HasGaussDiagram G := by
  obtain ⟨c, θ, hc, -, hc0, hc1, hθ, himage, hcross⟩ := h
  obtain ⟨w, hw, hmem, rfl⟩ := hG
  have hvalid := D.valid_word hw hmem
  let f : (ℝ × ℝ) × ℤˣ → (ℝ × ℝ) × ℤˣ := fun a => (θ a.1 1, a.2)
  -- the sign of a crossing does not change
  have hdet (x : ℝ × ℝ) (hx : x ∈ D.real) : Continuous fun u =>
      (conj (deriv (c u) (θ x u).1) * deriv (c u) (θ x u).2).im := by
    have h0 := Knot.continuous_deriv_slice (hc.of_le (by simp))
    have h1 : Continuous fun u => deriv (c u) (θ x u).1 :=
      h0.comp (continuous_id.prodMk (continuous_fst.comp (hθ x hx).1))
    have h2 : Continuous fun u => deriv (c u) (θ x u).2 :=
      h0.comp (continuous_id.prodMk (continuous_snd.comp (hθ x hx).1))
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp h1).mul h2)
  have hsign (a : (ℝ × ℝ) × ℤˣ) (ha : D.IsSigned a) : D'.IsSigned (f a) := by
    refine ⟨himage ▸ Finset.mem_image_of_mem _ ha.1, ?_⟩
    have h1 := pos_of_ne_zero (g := fun u => ((a.2 : ℤ) : ℝ) *
      (conj (deriv (c u) (θ a.1 u).1) * deriv (c u) (θ a.1 u).2).im)
      (continuous_const.mul (hdet a.1 ha.1)) (fun u hu =>
        mul_ne_zero (Int.cast_ne_zero.2 a.2.ne_zero) ((hcross u hu).1 _ ha.1).2) (by
          rw [hc0, (hθ _ ha.1).2]
          exact ha.2)
    beta_reduce at h1
    rwa [hc1] at h1
  -- the order of the passages does not change
  let q (x : ((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ)) (u : ℝ) : ℝ :=
    passage (Sum.map (fun a => (θ a.1 u, a.2)) (fun a => (θ a.1 u, a.2)) x)
  have hq (x) (hx : x ∈ w) : Continuous (q x) ∧ q x 0 = passage x := by
    rcases x with a | a <;> have ha := hθ a.1 ((hmem _).1 hx).1
    · exact ⟨continuous_fst.comp ha.1, congrArg Prod.fst ha.2⟩
    · exact ⟨continuous_snd.comp ha.1, congrArg Prod.snd ha.2⟩
  have hqc (x) (hx : x ∈ w) (u) (hu : u ∈ Icc (0 : ℝ) 1) :
      c u (q x u) = c u (θ (arrowOf x).1 u).1 := by
    rcases x with a | a
    · rfl
    · exact (((hcross u hu).1 a.1 ((hmem _).1 hx).1).1).symm
  have hne (x) (hx : x ∈ w) (y) (hy : y ∈ w) (hxy : x ≠ y) (u) (hu : u ∈ Icc (0 : ℝ) 1) :
      q x u ≠ q y u := by
    intro h
    have h1 := (hcross u hu).2 _ ((hmem _).1 hx).1 _ ((hmem _).1 hy).1 (by
      rw [← hqc x hx u hu, ← hqc y hy u hu, h])
    have h2 : ∀ z ∈ D.real, (θ z u).1 ≠ (θ z u).2 := fun z hz e =>
      ((hcross u hu).1 z hz).2 (by rw [e, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im])
    have h3 := IsSigned.eq ((hmem _).1 hx) ((hmem _).1 hy) h1
    rcases x with a | a <;> rcases y with b | b <;> obtain rfl : a = b := h3
    exacts [hxy rfl, h2 a.1 ((hmem _).1 hx).1 h, h2 a.1 ((hmem _).1 hx).1 h.symm, hxy rfl]
  refine ⟨w.map (Sum.map f f), ?_, fun x => ?_, ?_⟩
  · rw [List.map_map, List.pairwise_map]
    refine (List.pairwise_map.1 hw).imp_of_mem fun {x y} hx hy h => ?_
    have h1 := pos_of_ne_zero (g := fun u => q y u - q x u) ((hq y hy).1.sub (hq x hx).1)
      (fun u hu => sub_ne_zero.2 (hne y hy x hx (fun e => h.ne (by rw [e])) u hu)) (by
        rw [(hq y hy).2, (hq x hx).2]
        exact sub_pos.2 h)
    exact sub_pos.1 h1
  · rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 := hsign _ ((hmem y).1 hy)
      rcases y with a | a <;> exact h1
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (himage ▸ hx.1)
      obtain ⟨ε, hε⟩ := exists_isSigned hy
      have h1 : f (y, ε) = arrowOf x := IsSigned.eq (hsign _ hε) hx hyx
      rcases x with a | a
      · exact ⟨Sum.inl (y, ε), (hmem _).2 hε, congrArg Sum.inl h1⟩
      · exact ⟨Sum.inr (y, ε), (hmem _).2 hε, congrArg Sum.inr h1⟩
  · refine (LongGaussDiagram.ofWord_map f (fun _ => rfl) w fun a ha b hb hab => ?_).symm
    have ha' := (hmem _).1 (mem_tails.1 (hvalid.mem_arrows_iff.1 ha))
    have hb' := (hmem _).1 (mem_tails.1 (hvalid.mem_arrows_iff.1 hb))
    exact IsSigned.eq ha' hb' ((hcross 1 (right_mem_Icc.2 zero_le_one)).2 _ ha'.1 _ hb'.1
      (congrArg (fun p : (ℝ × ℝ) × ℤˣ => c 1 p.1.1) hab))

end WKnot.PlaneDiagram
