/-
Ribbon diagrams over a surface with a common figure have the same coupons.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.SameCores
import Canon.Other.Proofs.Lemmas.Analysis.SquareIsotopy.Basic

/-!
# Coupons of ribbon diagrams over a surface with a common figure

When one figure belongs to the pictures of two ribbon diagrams given by band vectors, the coupons of
the diagrams have the same labels and differ by changes of parameters that fix the places.

## Main results

* `Links5.SurfaceSkein.exists_isSquareDiffeo`: the changes of parameters.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram EmbeddedRibbonGraph IsSquareDiffeo CouponLabel CouponColour)
open FurtherNotions.CouponTurn
open RibbonGraphB (SurfaceFigure level unitSquare)
open RibbonSkein.OtherBridge (labelArrow labelColour portPoint_mem unitSquare_eq)

/-- Increasing maps between the places of two lists along a side, in both directions, fix the places
when they keep the entries. -/
theorem eq_of_places {α : Type*} {s s' : List α} {f g : ℝ → ℝ} (hf : StrictMonoOn f (Icc 0 1))
    (hg : StrictMonoOn g (Icc 0 1))
    (h : ∀ j : Fin s'.length, ∃ k : Fin s.length,
      f (((j : ℕ) + 1 : ℝ) / (s'.length + 1)) = ((k : ℕ) + 1 : ℝ) / (s.length + 1) ∧
        s'.get j = s.get k)
    (h' : ∀ j : Fin s.length, ∃ k : Fin s'.length,
      g (((j : ℕ) + 1 : ℝ) / (s.length + 1)) = ((k : ℕ) + 1 : ℝ) / (s'.length + 1)) :
    s' = s ∧ ∀ j : Fin s'.length,
      f (((j : ℕ) + 1 : ℝ) / (s'.length + 1)) = ((j : ℕ) + 1 : ℝ) / (s'.length + 1) := by
  have key : ∀ {n m : ℕ} {f : ℝ → ℝ} (k : Fin n → Fin m), StrictMonoOn f (Icc 0 1) →
      (∀ j : Fin n, f (((j : ℕ) + 1 : ℝ) / (n + 1)) = ((k j : ℕ) + 1 : ℝ) / (m + 1)) →
        StrictMono k := fun {n m f} k hf hk j j' hj => by
    have hm : ∀ j : Fin n, ((j : ℕ) + 1 : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 := fun j =>
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ j.2.le)⟩
    have h := hf (hm j) (hm j') (by gcongr; exact hj)
    rw [hk, hk, div_lt_div_iff_of_pos_right (by positivity), add_lt_add_iff_right] at h
    exact_mod_cast h
  choose k hk hs using h
  choose k' hk' using h'
  have hkm := key k hf hk
  have hn : s'.length = s.length := le_antisymm
    (by simpa using Fintype.card_le_of_injective k hkm.injective)
    (by simpa using Fintype.card_le_of_injective k' (key k' hg hk').injective)
  obtain rfl : k = finCongr hn := (StrictMono.range_inj hkm fun _ _ hj => hj).1
    (((Fintype.bijective_iff_injective_and_card k).2 ⟨hkm.injective, by simp [hn]⟩).2.range_eq.trans
      (finCongr hn).surjective.range_eq.symm)
  exact ⟨List.ext_get hn fun i h₁ _ => hs ⟨i, h₁⟩, fun j => (hk j).trans (by simp [hn])⟩

/-- A change of parameters of the square is increasing along the two horizontal sides. -/
theorem strictMonoOn_side {ρ : ℝ × ℝ → ℝ × ℝ} (H : IsSquareMap ρ) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    StrictMonoOn (fun x => (ρ (x, y)).1) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (H.smooth.fst.continuous.comp (by fun_prop)).continuousOn fun x hx =>
      (H.base (q := (x, y)) ⟨interior_subset hx, by rcases hy with rfl | rfl <;> simp⟩
        hy).2.1.trans_eq ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt x (hasDerivAt_fst (q := (x, y))
          (H.smooth.differentiable (by simp) _))).deriv.symm

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A label is determined by its two sides and the colour of the coupon as an arrow. -/
theorem label_eq_of_labelArrow_eq {l l' : CouponLabel V (CouponColour V)}
    (hb : l.bottom = l'.bottom) (ht : l.top = l'.top) (h : labelArrow l = labelArrow l') :
    l = l' := by
  obtain ⟨s, t, f⟩ := l
  obtain ⟨s', t', f'⟩ := l'
  obtain rfl : s = s' := hb
  obtain rfl : t = t' := ht
  simpa [labelColour] using (Arrow.mk_inj _ _).1 h

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {T T' : SkeinDiagram X Y} {F : SurfaceFigure M V}
  (h : IsFigureOf T.picture F) (h' : IsFigureOf T'.picture F)
include h h'

/-- Under a change of parameters of a coupon the places go to places with the same ends, and the
direction across the side is kept. -/
theorem exists_portPoint_eq {c : Fin T.graph.numCoupons} {c' : Fin T'.graph.numCoupons}
    {ρ : ℝ × ℝ → ℝ × ℝ} (H : IsSquareMap ρ)
    (hρ : ∀ q ∈ unitSquare, T'.graph.coupon c' q = T.graph.coupon c (ρ q))
    (p' : (T'.graph.label c').Port) : ∃ p : (T.graph.label c).Port,
      ρ ((T'.graph.label c').portPoint p') = (T.graph.label c).portPoint p ∧
      p'.isRight = p.isRight ∧ (T'.graph.label c').portEnd p' = (T.graph.label c).portEnd p ∧
      ∃ d : ℝ, 0 < d ∧ fderiv ℝ ρ ((T'.graph.label c').portPoint p') (0, 1) = (0, d) := by
  obtain ⟨⟨i', b'⟩, hx'⟩ := T'.graph.endpoint.surjective (Sum.inl ⟨c', p'⟩)
  obtain ⟨hX', -, hat', a', _, ha', -, hv', -⟩ := T'.graph.attached i' b' c' p' hx'
  obtain ⟨e, t, ht, hc, hX, r, hr, hv⟩ := coresLie_of_isFigureOf h' h (Sum.inr i') _
    (Canon.arcEnd_mem_Icc b')
  obtain ⟨hm, hl⟩ := portPoint_mem p'
  set x' := (T'.graph.label c').portPoint p'
  obtain ⟨i, b, q, rfl, rfl, hx, hq⟩ := T.graph.exists_port_of_curve_eq_coupon ht
    (unitSquare_eq ▸ H.bijOn.mapsTo hm) (hc.trans (hat'.trans (hρ x' hm)))
  obtain ⟨hX₀, -, -, a, _, ha, -, hv₀, -⟩ := T.graph.attached i b c q hx
  -- the directions across the side
  set D : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (T.graph.coupon c) (ρ x')
  have hD : a' • fderiv ℝ ρ x' (0, 1) = (r * a) • ((0 : ℝ), (1 : ℝ)) := by
    refine T.graph.immersed_coupon c (ρ x') (unitSquare_eq ▸ H.bijOn.mapsTo hm) ?_
    have h₁ := differential_coupon_eq H.smooth hρ hm (0, 1)
    show D (a' • fderiv ℝ ρ x' (0, 1)) = D ((r * a) • ((0 : ℝ), (1 : ℝ)))
    rw [map_smul, map_smul, ← h₁, mul_smul]
    refine hv'.symm.trans (hv.trans (congrArg (r • ·) (hv₀.trans ?_)))
    rw [← hq]
  have hl' : x'.2 = 0 ∨ x'.2 = 1 := by rw [hl]; cases p'.isRight <;> simp [level]
  have hside : x'.2 = (ρ x').2 := hl'.elim (fun e => e.trans ((H.snd_iff x' hm).1.2 e).symm)
    fun e => e.trans ((H.snd_iff x' hm).2.2 e).symm
  obtain ⟨-, -, hpos⟩ := H.base hm hl'
  have ha₀ : a' ≠ 0 := fun e => by simp [e] at ha'
  rw [← eq_inv_smul_iff₀ ha₀, smul_smul] at hD
  simp only [hD, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] at hpos ⊢
  have hsign : ∀ {e : Bool} {a : ℝ}, 0 < (if e then a else -a) → (e = true ↔ 0 < a) :=
    fun {e a} h => by cases e <;> simp_all [le_of_lt]
  have haa : 0 < a' ↔ 0 < a := by simpa [hr] using pos_iff_pos_of_mul_pos hpos
  exact ⟨q, hq, RibbonGraphB.level_injective (hl.symm.trans (hside.trans
    ((congrArg Prod.snd hq).trans (portPoint_mem q).2))), Prod.ext (hX'.symm.trans (hX.symm.trans
      hX₀)) (Bool.eq_iff_iff.2 ((hsign ha').trans (haa.trans (hsign ha).symm))), _, hpos, rfl⟩

/-- **Coupons of two ribbon diagrams with a common figure differ by changes of parameters** that fix
the places. -/
theorem exists_isSquareDiffeo (c : Fin T.graph.numCoupons) :
    ∃ (c' : Fin T'.graph.numCoupons) (R : ℝ × ℝ → ℝ × ℝ), T'.graph.label c' = T.graph.label c ∧
      IsSquareDiffeo (range (T.graph.label c).portPoint) R ∧
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T'.graph.coupon c' p = T.graph.coupon c (R p) := by
  obtain ⟨c', harr, hs⟩ := exists_isSameCoupon h h' c
  obtain ⟨ρ, H, hρ⟩ := exists_isSquareMap (T.graph.smooth_coupon c)
    (fun q hq => T.graph.immersed_coupon c q (unitSquare_eq ▸ hq)) (T'.graph.smooth_coupon c')
    (fun q hq => T'.graph.immersed_coupon c' q (unitSquare_eq ▸ hq)) hs
  obtain ⟨g, G, hg⟩ := H.exists_inverse
  have hP := exists_portPoint_eq h h' H hρ
  have hP' := exists_portPoint_eq h' h G (c := c') (c' := c) fun q hq => by
    rw [hρ _ (G.bijOn.mapsTo hq), (hg q hq).2]
  obtain ⟨hb, hb'⟩ := eq_of_places (s := (T.graph.label c).bottom)
    (s' := (T'.graph.label c').bottom) (strictMonoOn_side H (.inl rfl))
    (strictMonoOn_side G (.inl rfl)) (fun j => by
      obtain ⟨k | k, hk, hr, he, -⟩ := hP (Sum.inl j)
      exacts [⟨k, congrArg Prod.fst hk, he⟩, absurd hr (by simp)]) fun j => by
      obtain ⟨k | k, hk, hr, -⟩ := hP' (Sum.inl j)
      exacts [⟨k, congrArg Prod.fst hk⟩, absurd hr (by simp)]
  obtain ⟨ht, ht'⟩ := eq_of_places (s := (T.graph.label c).top) (s' := (T'.graph.label c').top)
    (strictMonoOn_side H (.inr rfl)) (strictMonoOn_side G (.inr rfl)) (fun j => by
      obtain ⟨k | k, hk, hr, he, -⟩ := hP (Sum.inr j)
      exacts [absurd hr (by simp), ⟨k, congrArg Prod.fst hk, he⟩]) fun j => by
      obtain ⟨k | k, hk, hr, -⟩ := hP' (Sum.inr j)
      exacts [absurd hr (by simp), ⟨k, congrArg Prod.fst hk⟩]
  have hlab := label_eq_of_labelArrow_eq hb ht harr.symm
  have hsq : unitSquare = Canon.paramSquare := unitSquare_eq
  refine ⟨c', ρ, hlab, hlab ▸ ⟨H.smooth, hsq ▸ H.bijOn, fun q hq => ?_, ?_, ?_, ?_⟩,
    fun p hp => hρ p (hsq ▸ hp)⟩
  · exact (injective_fderiv_pair_iff (H.smooth.differentiable (by simp) q).fst
      (H.smooth.differentiable (by simp) q).snd).2 (H.jac_pos q (hsq ▸ hq)).ne'
  · rintro q (hq | ⟨p, rfl⟩)
    · have hq' := hsq ▸ Canon.paramSquareCorners_subset hq
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (H.fst_iff q hq') (H.snd_iff q hq')
      rcases hq with rfl | rfl | rfl | rfl
      exacts [Prod.ext (h₁.2 rfl) (h₃.2 rfl), Prod.ext (h₂.2 rfl) (h₃.2 rfl),
        Prod.ext (h₁.2 rfl) (h₄.2 rfl), Prod.ext (h₂.2 rfl) (h₄.2 rfl)]
    · obtain ⟨k, hk, hr, -⟩ := hP p
      refine Prod.ext ?_ ((congrArg Prod.snd hk).trans ((portPoint_mem k).2.trans
        ((congrArg level hr).symm.trans (portPoint_mem p).2.symm)))
      rcases p with j | j
      exacts [hb' j, ht' j]
  · exact (T'.graph.label c').mem_side_portPoint
  · rintro _ ⟨p, rfl⟩
    obtain ⟨-, -, -, -, hd⟩ := hP p
    exact hd

end Links5.SurfaceSkein

end
