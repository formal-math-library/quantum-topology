import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Retraction

/-!
# Fingers turned about the vertical axis

A half turn of the box about its vertical axis exchanges the two fingers and mirrors the layers
between them, so the left finger can be pulled back as the right one.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Manifold

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The half turn about the vertical axis in the middle of a box of width `w`. -/
def halfTurn (w : ℝ) (v : V) : V := !₂[w - v 0, -v 1, v 2]

lemma halfTurn_halfTurn (w : ℝ) (v : V) : halfTurn w (halfTurn w v) = v := by
  ext i
  fin_cases i <;> simp [halfTurn]

lemma contDiff_halfTurn (w : ℝ) : ContDiff ℝ ∞ (halfTurn w) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [halfTurn]
  exacts [contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg,
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff]

/-- The half turn as a homeomorphism. -/
def halfTurnHomeo (w : ℝ) : V ≃ₜ V where
  toFun := halfTurn w
  invFun := halfTurn w
  left_inv := halfTurn_halfTurn w
  right_inv := halfTurn_halfTurn w
  continuous_toFun := (contDiff_halfTurn w).continuous
  continuous_invFun := (contDiff_halfTurn w).continuous

lemma bijective_fderiv_halfTurn (w : ℝ) (x : V) : Bijective (fderiv ℝ (halfTurn w) x) := by
  have key : ∀ y v, fderiv ℝ (halfTurn w) (halfTurn w y) (fderiv ℝ (halfTurn w) y v) = v := by
    intro y v
    have hd := (contDiff_halfTurn w).differentiable (by simp)
    have := (hd (halfTurn w y)).hasFDerivAt.comp y (hd y).hasFDerivAt
    rw [show halfTurn w ∘ halfTurn w = id from funext (halfTurn_halfTurn w)] at this
    exact DFunLike.congr_fun (this.unique (hasFDerivAt_id y)) v
  refine bijective_iff_has_inverse.2 ⟨fderiv ℝ (halfTurn w) (halfTurn w x), key x, fun v => ?_⟩
  have := key (halfTurn w x) v
  rwa [halfTurn_halfTurn] at this

/-- The arcs turned about the vertical axis. -/
def turnedArcs (P : Fin m → ℝ → V) (p : Fin m) (t : ℝ) : V :=
  halfTurn (m + 1) (P p.rev t)

lemma turnedArcs_turnedArcs (P : Fin m → ℝ → V) : turnedArcs (turnedArcs P) = P := by
  funext p t
  simp [turnedArcs, halfTurn_halfTurn]

lemma strand_nil_rev (p : Fin m) (z : ℝ) :
    halfTurn (m + 1) (strand ([] : BraidWord m) p.rev z) = strand ([] : BraidWord m) p z := by
  rw [strand_nil, strand_nil]
  ext i
  fin_cases i <;> simp [halfTurn]

lemma halfTurn_mem_box {v : V} (h : v ∈ box m) : halfTurn (m + 1) v ∈ box m := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := h
  simp [box, halfTurn]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h₅⟩

lemma image_halfTurn_box : halfTurn (m + 1) '' box m = box m := by
  refine Subset.antisymm (image_subset_iff.2 fun v hv => halfTurn_mem_box hv) fun v hv => ?_
  exact ⟨_, halfTurn_mem_box hv, halfTurn_halfTurn _ _⟩

lemma IsArcs.turned {P : Fin m → ℝ → V} (hP : IsArcs P) : IsArcs (turnedArcs P) where
  contDiff p := (contDiff_halfTurn _).comp (hP.contDiff _)
  straight p t ht := by rw [turnedArcs, hP.straight _ t ht, strand_nil_rev]
  mem p t ht := halfTurn_mem_box (hP.mem _ t ht)
  injective p q s hs t ht e := by
    obtain ⟨e₁, e₂⟩ := hP.injective _ _ s hs t ht
      ((halfTurnHomeo _).injective e)
    exact ⟨Fin.rev_injective e₁, e₂⟩
  deriv_ne_zero p t h0 := by
    have hd : HasDerivAt (P p.rev) (deriv (P p.rev) t) t :=
      ((hP.contDiff _).differentiable (by simp) t).hasDerivAt
    have h := (((contDiff_halfTurn ((m : ℝ) + 1)).differentiable (by simp)
      (P p.rev t)).hasFDerivAt.comp_hasDerivAt t hd).deriv
    change deriv (turnedArcs P p) t = _ at h
    rw [h0] at h
    exact hP.deriv_ne_zero _ t
      ((bijective_fderiv_halfTurn _ _).injective (h.symm.trans (map_zero _).symm))

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {e : V → M} {L : ProperLink J M c a}

/-- A link that sees straight strands sees them also after a half turn. -/
theorem SeesBraidIn.turned (h : SeesBraidIn e ([] : BraidWord m) L) :
    SeesBraidIn (e ∘ halfTurn (m + 1)) ([] : BraidWord m) L where
  isOpenEmbedding := h.isOpenEmbedding.comp (halfTurnHomeo _).isOpenEmbedding
  contMDiff := h.contMDiff.comp (contDiff_halfTurn _).contMDiff
  bijective x := by
    rw [mfderiv_comp x (h.contMDiff.mdifferentiableAt (by simp))
      ((contDiff_halfTurn _).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (h.bijective _).comp (bijective_fderiv_halfTurn _ x)
  isPure := h.isPure
  inter_box := by
    rw [image_comp, image_comp, image_halfTurn_box, h.inter_box]
    congr 1
    ext v
    simp only [geometricBraid, mem_iUnion, mem_image]
    constructor
    · rintro ⟨p, z, hz, rfl⟩
      exact ⟨_, ⟨p.rev, z, hz, rfl⟩, strand_nil_rev p z⟩
    · rintro ⟨w, ⟨p, z, hz, rfl⟩, rfl⟩
      exact ⟨p.rev, z, hz, by rw [← strand_nil_rev p.rev z, Fin.rev_rev]⟩

/-- Turned arcs in the turned box give the same class. -/
theorem SeesBraidIn.arcsClass_turned (h : SeesBraidIn e ([] : BraidWord m) L)
    (P : Fin m → ℝ → V) : h.turned.arcsClass (turnedArcs P) = h.arcsClass P := by
  by_cases hP : IsArcs P
  swap
  · have hP' : ¬IsArcs (turnedArcs P) := fun hP' => hP (turnedArcs_turnedArcs P ▸ hP'.turned)
    simp only [arcsClass, dif_neg hP, dif_neg hP']
  have key : ∀ x ∈ L.image,
      relink (e ∘ halfTurn (m + 1)) (strand ([] : BraidWord m)) (turnedArcs P) x =
        relink e (strand ([] : BraidWord m)) P x := by
    intro x hx
    rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hx'
    · rw [h.relink_strand P p hz]
      have e₁ : e (strand ([] : BraidWord m) p z) =
          (e ∘ halfTurn (m + 1)) (strand ([] : BraidWord m) p.rev z) := by
        rw [← strand_nil_rev p z]
        rfl
      rw [e₁, h.turned.relink_strand (turnedArcs P) p.rev hz]
      simp [turnedArcs, halfTurn_halfTurn]
    · rw [relink_of_notMem P hx']
      exact relink_of_notMem _ (by rwa [image_comp, image_halfTurn_box])
  rw [h.turned.arcsClass_eq hP.turned, h.arcsClass_eq hP]
  refine Quot.eqvGen_sound (.rel _ _ (ProperLink.isIsotopic_of_range_eq (fun i => ⟨?_, ?_⟩)
    fun i => ⟨?_, ?_, ?_⟩))
  · exact congrArg range (funext fun t => key _ (circle_mem_image L i t))
  · refine ⟨0, 0, key _ (circle_mem_image L i 0), ?_⟩
    show SameRay ℝ (curveVelocity J (fun t => relink (e ∘ halfTurn (m + 1))
      (strand ([] : BraidWord m)) (turnedArcs P) (L.circle i t)) 0 : V)
      (curveVelocity J (fun t => relink e (strand ([] : BraidWord m)) P (L.circle i t)) 0)
    rw [funext fun t => key _ (circle_mem_image L i t)]
    exact SameRay.rfl
  · exact image_congr fun t ht => key _ (arc_mem_image L i ht)
  · exact key _ (arc_mem_image L i (by simp))
  · exact key _ (arc_mem_image L i (by simp))

namespace Finger

open Layer

lemma col_rev {i : ℕ} (hi : i ≤ m + 3) : (col m i).rev = col m (m + 3 - i) :=
  Fin.ext (by rw [Fin.val_rev, col_val hi, col_val (by omega)]; omega)

lemma slab_mirror (u : List (Layer (m + 4))) (j : Fin (m + 4)) (z : ℝ) :
    slab (u.map mirror) j z = halfTurn (m + 5) (slab u j.rev z) := by
  have h := blockStrands_mirror u [] [] (contiguous u [] [] (2 / 3) (1 / 3)) j.rev z
  simp only [List.map_nil, Fin.rev_rev] at h
  simp only [slab, contiguous, List.length_map] at h ⊢
  rw [h]
  ext i
  fin_cases i <;> simp [halfTurn, blockStrands]
  ring

/-- A half turn exchanges the two fingers. -/
theorem fingerClass_turned (h : SeesBraidIn e ([] : BraidWord m) L) (hm : 2 ≤ m) (l r : Bool)
    (u : List (Layer (m + 4))) :
    fingerClass h.turned r l (u.map mirror) = fingerClass h l r u := by
  rw [fingerClass, fingerClass, ← h.arcsClass_turned]
  congr 1
  funext p t
  have hp := p.isLt
  set S := slab u
  set T := halfTurn ((m : ℝ) + 5)
  have hS : slab (u.map mirror) = fun j z => T (S j.rev z) := by
    funext j z
    exact slab_mirror u j z
  have hT : ∀ v : V, narrow m (T v) = halfTurn (m + 1) (narrow m v) := fun v => by
    have : ((m : ℝ) + 5) * ((m + 1) / (m + 5)) = m + 1 :=
      mul_div_cancel₀ _ (by positivity)
    ext i
    fin_cases i <;> simp [narrow, T, halfTurn]
    linear_combination Finger.plateau 0 16⁻¹ (v 2) * this
  have hfinger : ∀ (R P N : Fin (m + 4)),
      finger (fun j z => T (S j.rev z)) R P N height t =
        T (finger S R.rev P.rev N.rev height t) := fun R P N => by
    ext i
    fin_cases i <;> simp [finger, T, halfTurn] <;> ring
  simp only [turnedArcs, drawing, wide, hS, ← hT, Fin.val_rev]
  congr 1
  have h₁ : (col m (m + 1)).rev = col m 2 := by rw [col_rev (by omega)]; congr 1; omega
  have h₂ : (col m (m + 2)).rev = col m 1 := by rw [col_rev (by omega)]; congr 1; omega
  have h₃ : (col m (m + 3)).rev = col m 0 := by rw [col_rev le_rfl]; congr 1; omega
  have g₁ : (col m 2).rev = col m (m + 1) := by rw [col_rev (by omega)]; congr 1
  have g₂ : (col m 1).rev = col m (m + 2) := by rw [col_rev (by omega)]; congr 1
  have g₃ : (col m 0).rev = col m (m + 3) := by rw [col_rev (by omega)]; congr 1
  have left' : leftArc r (fun j z => T (S j.rev z)) t = T (rightArc r S t) := by
    cases r <;> simp [leftArc, rightArc, hfinger, g₁, g₂, g₃]
  have right' : rightArc l (fun j z => T (S j.rev z)) t = T (leftArc l S t) := by
    cases l <;> simp [leftArc, rightArc, hfinger, h₁, h₂, h₃]
  by_cases h₀ : (p : ℕ) = 0
  · rw [if_pos h₀, if_neg (by omega), if_pos (by omega)]
    exact left'
  by_cases h₁ : (p : ℕ) + 1 = m
  · rw [if_neg h₀, if_pos h₁, if_pos (by omega)]
    exact right'
  · rw [if_neg h₀, if_neg h₁, if_neg (by omega), if_neg (by omega), col_rev (by omega),
      show m + 3 - ((p : ℕ) + 2) = m - ((p : ℕ) + 1) + 2 by omega]

/-- The crossing of the two upward parts of the left finger. -/
def crossL (m : ℕ) : Layer (m + 4) := some (⟨1, by omega⟩, 1)

lemma mirror_crossL (m : ℕ) : mirror (crossL m) = crossR m := by
  simp [crossL, crossR, mirror, Fin.ext_iff, Fin.val_rev]

/-- The left finger with one crossing is pulled back. -/
theorem fingerClass_retract_left (h : SeesBraidIn e ([] : BraidWord m) L) {r : Bool}
    {u v : List (Layer (m + 4))} (huv : IsBeside (u.map mirror) (v.map mirror) r) :
    fingerClass h true r (u ++ [crossL m] ++ v) = fingerClass h false r (u ++ v) := by
  rw [← fingerClass_turned h huv.two_le true r, ← fingerClass_turned h huv.two_le false r,
      List.map_append,
    List.map_append, List.map_append, List.map_singleton, mirror_crossL]
  exact fingerClass_retract_right h.turned huv

end Finger

end Canon.BraidWord
