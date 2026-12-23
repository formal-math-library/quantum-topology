/-
A loop of the cut standard surface that leaves one sheet only over a collar of the seams is
homotopic to a loop inside the sheet.
-/
import Canon.Lemmas.Surface.StandardCutCover

/-!
# Pushing a loop into one sheet of the cut standard surface

The standard surface of genus `g` cut by the half-space `x ≤ level g` is the union of two sheets
over the cut holed disc, which agree over the zero set of the profile.  Let `N` be a collar of
this zero set with a deformation `Φ` onto it that fixes the zero set.  A loop of the cut surface
based on the side `s` whose points on the other side lie over `N` is homotopic to a loop inside
the sheet `s`: the points on the side `s` stay where they are, and the points on the other side
slide, in the other sheet, along the lift of the deformation of the collar to the seams, where
the two sheets agree.

## Main statements

* `Surface.StandardCut.exists_homotopic_map_sheetMap`: the statement above.
-/

open Set Metric unitInterval Topology

namespace Surface.StandardCut

open StandardModel FundamentalGroup

/-- **Pushing a loop into one sheet.**  Let `N` be a set of the plane and `Φ` a deformation of
`N ∩ disc g` inside itself onto the zero set of the profile that fixes the zero set.  Let `ℓ` be
a loop of the cut surface, based at a point on the side `s`, each of whose points lies over `N`
or strictly on the side `s`.  Then `ℓ` is homotopic to the image under the sheet `s` of a loop
of the cut holed disc. -/
theorem exists_homotopic_map_sheetMap {g : ℕ} {N : Set ℂ} {Φ : ℂ × ℝ → ℂ}
    (hΦc : ContinuousOn Φ ((N ∩ disc g) ×ˢ Icc (0 : ℝ) 1))
    (hΦ0 : ∀ w ∈ N ∩ disc g, Φ (w, 0) = w)
    (hΦm : ∀ w ∈ N ∩ disc g, ∀ t ∈ Icc (0 : ℝ) 1, Φ (w, t) ∈ N ∩ disc g)
    (hΦ1 : ∀ w ∈ N ∩ disc g, profile g (Φ (w, 1)).re (Φ (w, 1)).im = 0)
    (hΦs : ∀ w ∈ disc g, profile g w.re w.im = 0 → ∀ t ∈ Icc (0 : ℝ) 1, Φ (w, t) = w)
    (s : ℝ) (hs : s ^ 2 = 1) {x : ↥(carrier g)}
    (hx : 0 ≤ s * (x : EuclideanSpace ℝ (Fin 3)) 2) (ℓ : Path x x)
    (hℓ : ∀ t, (⟨(ℓ t : EuclideanSpace ℝ (Fin 3)) 0, (ℓ t : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) ∈ N ∨
      0 < s * (ℓ t : EuclideanSpace ℝ (Fin 3)) 2) :
    ∃ (b : ↥(disc g)) (hb : sheetMap g s hs b = x) (ℓ' : Path b b),
      ℓ.Homotopic ((ℓ'.map (sheetMap g s hs).continuous).cast hb.symm hb.symm) := by
  have hs' : (-s) ^ 2 = 1 := by rw [neg_sq]; exact hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  -- the projection of the loop and its side
  let W : I → ℂ := fun t =>
    ⟨(ℓ t : EuclideanSpace ℝ (Fin 3)) 0, (ℓ t : EuclideanSpace ℝ (Fin 3)) 1⟩
  have hWc : Continuous W := (continuous_shadow g).comp ℓ.continuous
  have hWd : ∀ t, W t ∈ disc g := fun t => shadow_mem_disc (ℓ t)
  have hside : Continuous fun t : I => s * (ℓ t : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
  have hN : ∀ t, s * (ℓ t : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → W t ∈ N ∩ disc g := fun t ht =>
    ⟨(hℓ t).resolve_right (not_lt.2 ht), hWd t⟩
  have hseam : ∀ t, s * (ℓ t : EuclideanSpace ℝ (Fin 3)) 2 = 0 →
      profile g (W t).re (W t).im = 0 := by
    intro t ht
    have h2 : (ℓ t : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = profile g (W t).re (W t).im := (ℓ t).2.1
    rw [← h2, (mul_eq_zero.1 ht).resolve_left hs0]
    norm_num
  -- the deformation of the projection: the points on the other side slide to the seams
  let G : I × I → ℂ := fun p =>
    if 0 ≤ s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 then W p.2 else Φ (W p.2, (p.1 : ℝ))
  have hGA : ∀ p : I × I, 0 ≤ s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 → G p = W p.2 :=
    fun p hp => if_pos hp
  have hGB : ∀ p : I × I, s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 →
      G p = Φ (W p.2, (p.1 : ℝ)) := by
    intro p hp
    rcases hp.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [hGA p h.ge]
      exact (hΦs _ (hWd _) (hseam _ h) _ p.1.2).symm
  have hGc : Continuous G := by
    have hA : IsClosed {p : I × I | 0 ≤ s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2} :=
      isClosed_le continuous_const (hside.comp continuous_snd)
    have hB : IsClosed {p : I × I | s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} :=
      isClosed_le (hside.comp continuous_snd) continuous_const
    have hcA : ContinuousOn G {p : I × I | 0 ≤ s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2} :=
      (hWc.comp continuous_snd).continuousOn.congr fun p hp => hGA p hp
    have hcB : ContinuousOn G {p : I × I | s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} := by
      have h1 : ContinuousOn (fun p : I × I => Φ (W p.2, (p.1 : ℝ)))
          {p | s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} :=
        hΦc.comp (by fun_prop : Continuous fun p : I × I => (W p.2, (p.1 : ℝ))).continuousOn
          fun p hp => ⟨hN p.2 hp, p.1.2⟩
      exact h1.congr fun p hp => hGB p hp
    have hU : {p : I × I | 0 ≤ s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2} ∪
        {p : I × I | s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} = univ :=
      eq_univ_of_forall fun p => le_total 0 (s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2)
    rw [← continuousOn_univ, ← hU]
    exact hcA.union_of_isClosed hcB hA hB
  have hGd : ∀ p, G p ∈ disc g := by
    intro p
    by_cases hp : 0 ≤ s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2
    · rw [hGA p hp]
      exact hWd _
    · rw [hGB p (not_le.1 hp).le]
      exact (hΦm _ (hN _ (not_le.1 hp).le) _ p.1.2).2
  -- its lift: the points on the side `s` stay, the others move in the other sheet
  let FB : I × I → ↥(carrier g) := fun p => sheetMap g (-s) hs' ⟨G p, hGd p⟩
  have hFBc : Continuous FB := (sheetMap g (-s) hs').continuous.comp (hGc.subtype_mk _)
  have hFB : ∀ p : I × I, s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → G p = W p.2 →
      FB p = ℓ p.2 := by
    intro p hp hG
    have e : (⟨G p, hGd p⟩ : ↥(disc g)) = ⟨W p.2, hWd p.2⟩ := Subtype.ext hG
    change sheetMap g (-s) hs' ⟨G p, hGd p⟩ = ℓ p.2
    rw [e]
    exact sheetMap_shadow hs' (ℓ p.2) (by rw [neg_mul]; linarith)
  let F : I × I → ↥(carrier g) := fun p =>
    if 0 ≤ s * (ℓ p.2 : EuclideanSpace ℝ (Fin 3)) 2 then ℓ p.2 else FB p
  have hFc : Continuous F :=
    Continuous.if_le (ℓ.continuous.comp continuous_snd) hFBc continuous_const
      (hside.comp continuous_snd) fun p hp => (hFB p hp.ge (hGA p hp.le)).symm
  have hF0 : ∀ t, F (0, t) = ℓ t := by
    intro t
    by_cases ht : 0 ≤ s * (ℓ t : EuclideanSpace ℝ (Fin 3)) 2
    · exact if_pos ht
    · have h1 : F (0, t) = FB (0, t) := if_neg ht
      rw [h1]
      refine hFB (0, t) (not_le.1 ht).le ?_
      rw [hGB (0, t) (not_le.1 ht).le]
      exact hΦ0 _ (hN t (not_le.1 ht).le)
  have hFx : ∀ (τ t : I), ℓ t = x → F (τ, t) = x := by
    intro τ t ht
    have h1 : F (τ, t) = ℓ t := if_pos (by rw [ht]; exact hx)
    rw [h1, ht]
  have hFs : ∀ t, 0 ≤ s * (F (1, t) : EuclideanSpace ℝ (Fin 3)) 2 := by
    intro t
    by_cases ht : 0 ≤ s * (ℓ t : EuclideanSpace ℝ (Fin 3)) 2
    · have h1 : F (1, t) = ℓ t := if_pos ht
      rw [h1]
      exact ht
    · have h1 : F (1, t) = FB (1, t) := if_neg ht
      have h2 : profile g (G (1, t)).re (G (1, t)).im = 0 := by
        rw [hGB (1, t) (not_le.1 ht).le]
        exact hΦ1 _ (hN t (not_le.1 ht).le)
      rw [h1]
      change 0 ≤ s * (-s * Real.sqrt (profile g (G (1, t)).re (G (1, t)).im))
      rw [h2, Real.sqrt_zero, mul_zero, mul_zero]
  -- the end of the deformation is a loop of the sheet `s`
  have hb : sheetMap g s hs ⟨⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩,
      shadow_mem_disc x⟩ = x := sheetMap_shadow hs x hx
  let ℓ' : Path (⟨⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩,
      shadow_mem_disc x⟩ : ↥(disc g)) ⟨⟨(x : EuclideanSpace ℝ (Fin 3)) 0,
        (x : EuclideanSpace ℝ (Fin 3)) 1⟩, shadow_mem_disc x⟩ :=
    { toFun := fun t => ⟨⟨(F (1, t) : EuclideanSpace ℝ (Fin 3)) 0,
        (F (1, t) : EuclideanSpace ℝ (Fin 3)) 1⟩, shadow_mem_disc (F (1, t))⟩
      continuous_toFun := ((continuous_shadow g).comp
        (hFc.comp (continuous_const.prodMk continuous_id))).subtype_mk _
      source' := by
        have h := hFx 1 0 ℓ.source
        exact Subtype.ext (by rw [h])
      target' := by
        have h := hFx 1 1 ℓ.target
        exact Subtype.ext (by rw [h]) }
  refine ⟨_, hb, ℓ', ⟨{ toFun := F
                        continuous_toFun := hFc
                        map_zero_left := hF0
                        map_one_left := fun t => ?_
                        prop' := fun τ t ht => ?_ }⟩⟩
  · exact (sheetMap_shadow hs (F (1, t)) (hFs t)).symm
  · rcases ht with rfl | rfl
    · exact (hFx τ 0 ℓ.source).trans ℓ.source.symm
    · exact (hFx τ 1 ℓ.target).trans ℓ.target.symm

end Surface.StandardCut
