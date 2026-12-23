import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Drawing

/-!
# Layers without fingers

A word moved two positions to the right and drawn between straight outer arcs gives the class of
the strands of the word.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Manifold
open Real (smoothTransition)

namespace Canon.BraidWord.Finger

open Layer

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- A word moved two positions to the right among two more positions at each side. -/
def shiftTwo (w : BraidWord m) : BraidWord (m + 4) :=
  w.map fun l => (⟨2 + l.1, by have := l.1.isLt; omega⟩, l.2)

lemma shiftTwo_append (v w : BraidWord m) :
    shiftTwo (v ++ w : BraidWord m) = shiftTwo v ++ shiftTwo w := List.map_append

lemma ofWord_shiftTwo (w : BraidWord m) :
    BraidGroup.ofWord (shiftTwo w) =
      BraidGroup.shift 2 (show 2 + m ≤ m + 4 by omega) (BraidGroup.ofWord w) := by
  induction w with
  | nil => simp [shiftTwo, BraidGroup.ofWord]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    simp only [shiftTwo, List.map_cons] at ih ⊢
    rw [BraidGroup.ofWord_cons, BraidGroup.ofWord_cons, map_mul, ih]
    cases b <;> simp [map_inv]

/-- The strand in position `q` of the moved word is the strand of the word, two to the right. -/
lemma coord_shiftTwo : ∀ (w : BraidWord m) (q : Fin m),
    bottom (Layer.ofWord (shiftTwo w)) (col m (q + 2)) =
        col m ((bottom (Layer.ofWord w) q : ℕ) + 2) ∧
      ∀ u, x (Layer.ofWord (shiftTwo w)) (col m (q + 2)) u = x (Layer.ofWord w) q u + 2 ∧
        y (Layer.ofWord (shiftTwo w)) (col m (q + 2)) u = y (Layer.ofWord w) q u
  | [], q => ⟨rfl, fun u => by
      have : (col m (q + 2) : ℕ) = q + 2 := col_val (by omega)
      simp [shiftTwo, Layer.ofWord, x, y, this]; ring⟩
  | (i, b) :: w, q => by
    have hi := i.isLt
    set c : ℝ := if b then 1 else -1
    set i' : Fin (m + 4 - 1) := ⟨2 + i, by omega⟩
    have e : Layer.ofWord (shiftTwo ((i, b) :: w)) = some (i', c) :: Layer.ofWord (shiftTwo w) :=
      rfl
    have e' : Layer.ofWord ((i, b) :: w) = some (i, c) :: Layer.ofWord w := rfl
    set g : Fin m → Fin (m + 4) := fun q => col m (q + 2)
    have hg : ∀ q, (g q : ℕ) = q + 2 := fun q => col_val (by omega)
    have hgi : Injective g := fun p q e => Fin.ext (by
      have := congrArg Fin.val e
      rw [hg, hg] at this
      omega)
    have hl : BraidGroup.left i' = g (BraidGroup.left i) :=
      Fin.ext (by rw [hg]; simp [BraidGroup.left, i']; omega)
    have hr : BraidGroup.right i' = g (BraidGroup.right i) :=
      Fin.ext (by rw [hg]; simp [BraidGroup.right, i']; omega)
    have hp : perm (some (i', c)) (g q) = g (perm (some (i, c)) q) := by
      simp only [perm, hl, hr]
      exact hgi.swap_apply _ _ _
    have hpush : push (some (i', c)) (g q) = push (some (i, c)) q := by
      simp only [push, hl, hr, hgi.eq_iff]
    obtain ⟨h₁, h₂⟩ := coord_shiftTwo w (perm (some (i, c)) q)
    refine ⟨by simp [e, e', bottom, hp, g, h₁] , fun u => ?_⟩
    have hv₁ : ((g q : Fin (m + 4)) : ℝ) = (q : ℝ) + 2 := by exact_mod_cast hg q
    have hv₂ : ((g (perm (some (i, c)) q) : Fin (m + 4)) : ℝ) =
        (perm (some (i, c)) q : ℝ) + 2 := by exact_mod_cast hg _
    show x _ (g q) u = _ ∧ y _ (g q) u = _
    simp only [e, e', x, y, hp, hpush, hv₁, hv₂]
    simp only [g, (h₂ _).1, (h₂ _).2]
    exact ⟨by ring, trivial⟩

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {e : V → M} {L : ProperLink J M c a}

/-- Without fingers the class is that of the word. -/
theorem fingerClass_plain (h : SeesBraidIn e ([] : BraidWord m) L) (hm : 2 ≤ m) (w : BraidWord m)
    (hw : bottom (Layer.ofWord w) = 1) :
    fingerClass h false false (Layer.ofWord (shiftTwo w)) =
      h.relinkClass (Layer.strands (Layer.ofWord w)) := by
  set σ := smoothTransition
  set u := Layer.ofWord w with hu
  set u' := Layer.ofWord (shiftTwo w) with hu'
  have hlen : u'.length = u.length := by simp [hu, hu', Layer.ofWord, shiftTwo]
  have hs : IsSigned u := isSigned_ofWord w
  set d : ℝ → ℝ → ℝ := fun s t => depth u.length (2 / 3 + σ s / 3) (1 / 3 - σ s / 3) t with hd
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hσc : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 := smoothTransition.contDiff.comp contDiff_fst
  have hdc : ContDiff ℝ ∞ fun q : ℝ × ℝ => d q.1 q.2 :=
    contDiff_const.mul (((contDiff_const.add (hσc.div_const 3)).sub contDiff_snd).div
      ((contDiff_const.add (hσc.div_const 3)).sub (contDiff_const.sub (hσc.div_const 3)))
      fun q => by have := (hσ q.1).1; linarith)
  set κ : ℝ := ((m : ℝ) + 1) / (m + 5) with hκdef
  have hκ : 0 < κ := by positivity
  have hκm : κ * (m + 5) = m + 1 := div_mul_cancel₀ _ (by positivity)
  set f : ℝ → ℝ → ℝ → ℝ := fun s t X => (1 - σ s) * ((1 - plateau 0 (1 / 16) t) * (X - 2) +
    plateau 0 (1 / 16) t * (X * κ)) + σ s * (X - 2) with hf
  set P : ℝ → Fin m → ℝ → V := fun s p t =>
    !₂[f s t (x u p (d s t) + 2), y u p (d s t), t] with hP
  have hPc : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 p q.2 := fun p => by
    have hX := (Layer.contDiff_x u p).comp hdc
    have hY := (Layer.contDiff_y u p).comp hdc
    have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => plateau 0 (1 / 16) q.2 :=
      (contDiff_plateau _ _).comp contDiff_snd
    have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2 (x u p (d q.1 q.2) + 2) :=
      ((contDiff_const.sub hσc).mul (((contDiff_const.sub hχ).mul
        ((hX.add contDiff_const).sub contDiff_const)).add
        (hχ.mul ((hX.add contDiff_const).mul contDiff_const)))).add
        (hσc.mul ((hX.add contDiff_const).sub contDiff_const))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [hP]
    exacts [hF, hY, contDiff_snd]
  have hPs : ∀ s, IsStrands (P s) := fun s => by
    obtain ⟨σ₀, σ₁⟩ := hσ s
    refine
      { contDiff := fun p => (hPc p).comp (contDiff_const.prodMk contDiff_id)
        height := fun p t => by simp [hP]
        straight := fun p t ht => ?_
        mem := fun p t ht => ?_
        injective := fun p q t _ e => ?_ }
    · have hd' : d s t ∉ Ioo (0 : ℝ) u.length := by
        simp only [mem_Ioo, not_and_or, not_lt] at ht ⊢
        rcases ht with ht | ht
        · exact Or.inr (le_depth (fun _ => by linarith) (by linarith))
        · exact Or.inl (depth_nonpos (by linarith) (by linarith))
      obtain ⟨ex, ey⟩ := straight_of_bottom u hw p hd'
      rw [BraidWord.strand_nil]
      ext j
      fin_cases j <;> simp [hP, hf, ex, ey]
      have hp0 := plateau_of_notMem (by norm_num : (0 : ℝ) < 1 / 16)
          (show t ∉ Ioo 0 (1 - 0) by simpa using ht)
      simp at hp0
      simp [hp0]
      ring
    · obtain ⟨⟨x₀, x₁⟩, hy⟩ := Layer.bounds u (fun l hl => (hs l hl).le) p (d s t)
      obtain ⟨p₀, p₁⟩ := plateau_mem 0 (1 / 16) t
      rw [abs_le] at hy
      set X := x u p (d s t)
      set χ := plateau 0 (1 / 16) t
      have h₁ : 0 ≤ (1 - χ) * X + χ * ((X + 2) * κ) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg p₀ (mul_nonneg (by linarith) hκ.le))
      have h₂ : (1 - χ) * X + χ * ((X + 2) * κ) ≤ m + 1 :=
        calc _ ≤ (1 - χ) * ((m : ℝ) + 1) + χ * ((m : ℝ) + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
                (mul_le_mul_of_nonneg_left (by nlinarith) p₀)
          _ = _ := by ring
      have e : f s t (X + 2) = (1 - σ s) * ((1 - χ) * X + χ * ((X + 2) * κ)) + σ s * X := by
        simp only [hf, χ]; ring
      refine ⟨?_, ?_, ?_⟩
      · show f s t (X + 2) ∈ Icc (0 : ℝ) (m + 1)
        rw [e]
        exact ⟨add_nonneg (mul_nonneg (by linarith) h₁) (mul_nonneg σ₀ (by linarith)),
          (add_le_add (mul_le_mul_of_nonneg_left h₂ (by linarith))
            (mul_le_mul_of_nonneg_left (show X ≤ (m : ℝ) + 1 by linarith) σ₀)).trans_eq (by ring)⟩
      · simpa [hP] using ⟨(by linarith : -1 ≤ y u p (d s t)), (by linarith : y u p (d s t) ≤ 1)⟩
      · simpa [hP] using ht
    · have e₀ := congrArg (fun v : V => v 0) e
      have e₁ := congrArg (fun v : V => v 1) e
      simp [hP] at e₀ e₁
      refine injective_of_coeff_ne_zero u (fun r hr e => by simpa [e] using hs r hr) ?_ e₁
      obtain ⟨p₀, p₁⟩ := plateau_mem 0 (1 / 16) t
      set X := x u p (d s t)
      set Y := x u q (d s t)
      set χ := plateau 0 (1 / 16) t
      have hk : 0 < (1 - σ s) * ((1 - χ) + χ * κ) + σ s := by
        rcases σ₀.eq_or_lt with h0 | h0
        · rw [← h0]
          rcases p₁.eq_or_lt with h1 | h1
          · rw [h1]; nlinarith
          · nlinarith [mul_nonneg p₀ hκ.le]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - σ s)
            (add_nonneg (by linarith : (0 : ℝ) ≤ 1 - χ) (mul_nonneg p₀ hκ.le))]
      have hd0 : ((1 - σ s) * ((1 - χ) + χ * κ) + σ s) * (X - Y) = 0 := by
        simp only [hf] at e₀
        simp only [χ, one_div] at e₀ ⊢
        linear_combination e₀
      exact sub_eq_zero.1 ((mul_eq_zero.1 hd0).resolve_left hk.ne')
  have key := arcsClass_move h hPc fun s => (hPs s).isArcs
  have e₀ : P 0 = drawing (slab u') (leftArc false (slab u')) (rightArc false (slab u')) := by
    funext p t
    have hp := p.isLt
    have hS : slab u' (col m (p + 2)) t =
        !₂[x u p (d 0 t) + 2, y u p (d 0 t), t] := by
      rw [slab, blockStrands_contiguous u' [] [] (by norm_num), List.append_nil, List.append_nil]
      simp only [layerPoint, hlen]
      simp only [hu', (coord_shiftTwo w p).2]
      simp [hd, σ, hu]
    have hwide : wide (slab u') (leftArc false (slab u')) (rightArc false (slab u')) p t =
        slab u' (col m (p + 2)) t := by
      simp only [wide, leftArc, rightArc, Bool.false_eq_true, if_false]
      split_ifs with h₀ h₁
      · rw [h₀]
      · rw [show (p : ℕ) + 2 = m + 1 by omega]
      · rfl
    rw [drawing, hwide, hS]
    ext j
    fin_cases j <;> simp [hP, hf, narrow, σ, κ]
  have e₁ : P 1 = Layer.strands u := by
    funext p t
    have : d 1 t = u.length * (1 - t) := by
      simp [hd, depth, σ]
      norm_num
    ext j
    fin_cases j <;> simp [hP, hf, σ, Layer.strands, Layer.graph, this]
  rw [fingerClass, ← e₀, key, e₁, h.arcsClass_strands (e₁ ▸ hPs 1)]

end Canon.BraidWord.Finger
