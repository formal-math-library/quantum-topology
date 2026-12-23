/-
Handle slides and births of attaching links in the unit sphere, as moves of Kirby diagrams.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.Published5.Cerf.BallDiagram
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree
import Canon.Published5.Cerf.HandleMove

/-!
# Slides and births in the unit sphere

For attaching links in the unit sphere of four-space, the slides of 2-handles and the births of a
2-handle and a 3-handle are the moves of Kirby diagrams with these names.

## Main results

* `Published5.Cerf.Ball.isHandleSlideAt`: slides are handle slides of framed links.
* `Published5.Cerf.Ball.isUnknotAddition`: births add a distant unknot with the framing zero.
-/

open Manifold Metric Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Published5.Cerf.Ball

variable {L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))} (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1)
  (hL' : ∀ x, L'.cut x = 0 → ‖x‖ = 1)

/-- The solid tori of an attaching link on four-space are smooth. -/
theorem contDiff_tube (i : Fin L.numTubes) : ContDiff ℝ ∞ (L.tube i) := by
  have h := L.isTubeFamily.contMDiff i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

/-! ### Slides -/

variable {e : Fin L.numTubes ≃ Fin L'.numTubes} {i j : Fin L.numTubes}
  {b : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}

/-- A number between `0` and `1` as a point of the disc. -/
def real (u : Icc (0 : ℝ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨(u : ℝ), mem_closedBall_zero_iff.2 (by
    rw [Complex.norm_real, Real.norm_of_nonneg u.2.1]; exact u.2.2)⟩

/-- The number `(2 + u) / 3`. -/
def outerPart (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(2 + u) / 3, by have := u.2.1; have := u.2.2; constructor <;> linarith⟩

/-- The slices of the thickened square of a slide as bands in the sphere. -/
theorem exists_slice (h : L.IsSlideAlong L' e i j b) (u : Icc (0 : ℝ) 1) :
    ∃ c : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, (c p : EuclideanSpace ℝ (Fin 4)) = b (u, p)) ∧
      Kirby.IsBandSum c (ring hL i (real u)) (ring hL j (real (outerPart u)))
        (ring hL' (e i) (real u)) := by
  have hu : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ((u : ℝ), p) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp =>
    ⟨⟨u.2.1, hp.1⟩, ⟨u.2.2, hp.2⟩⟩
  obtain ⟨c, hc, hcb⟩ := exists_contMDiff_sphere (isCompact_Icc : IsCompact (Icc (0 : ℝ × ℝ) 1))
    (convex_Icc _ _) ⟨0, le_rfl, zero_le_one⟩ (b := fun p => b (u, p))
    ((contMDiff_iff_contDiff.1 h.contMDiff).comp (contDiff_const.prodMk contDiff_id))
    fun p hp => hL _ (h.cut_apply _ (hu p hp))
  refine ⟨c, hcb, isBandSum_sphere hc hcb (mem_carrier_ring hL i _) (mem_carrier_ring hL j _)
    (mem_carrier_ring hL' (e i) _) (h.isBandSum u _ _ u.2.1 rfl ?_)⟩
  show (((2 + u) / 3 : ℝ) : ℂ) = (2 + (u : ℝ)) / 3
  push_cast
  ring

/-- The parallels of the new circle run along those of an old one in one direction, which is the
same for all of them. -/
theorem exists_direction {K K' : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hK : ContDiff ℝ ∞ K)
    (hK' : ContDiff ℝ ∞ K')
    {R R' : Icc (0 : ℝ) 1 → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hR : ∀ u t, (R u 0 t : EuclideanSpace ℝ (Fin 4)) = K (t, u))
    (hR' : ∀ u t, (R' u 0 t : EuclideanSpace ℝ (Fin 4)) = K' (t, u))
    (pK : ∀ t u, K (t + 2 * Real.pi, u) = K (t, u))
    (pK' : ∀ t u, K' (t + 2 * Real.pi, u) = K' (t, u))
    (hmeet : ∀ u, ∃ x, x ∈ (R u).carrier ∧ x ∈ (R' u).carrier)
    (hdir : ∀ u, ∃ δ : Bool, Kirby.Codirected (R' u) ((R u).reorient fun _ => δ)) :
    ∃ δ : Bool, ∀ u, Kirby.Codirected (R' u) ((R u).reorient fun _ => δ) := by
  have hR1 : ∀ u, (fun s => (R u 0 s : EuclideanSpace ℝ (Fin 4))) = fun s => K (s, u) := fun u =>
    funext (hR u)
  have hR1' : ∀ u, (fun s => (R' u 0 s : EuclideanSpace ℝ (Fin 4))) = fun s => K' (s, u) :=
    fun u => funext (hR' u)
  have hmeet' : ∀ u, ∃ s t, R' u 0 s = R u 0 t := fun u => by
    obtain ⟨x, hx, hx'⟩ := hmeet u
    rw [Kirby.carrier_knot] at hx hx'
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨s, hs⟩ := hx'
    exact ⟨s, t, hs⟩
  obtain ⟨δ, hδ⟩ := exists_sign hK hK' pK pK' (fun u hu => by
      obtain ⟨s, t, hst⟩ := hmeet' ⟨u, hu⟩
      exact ⟨s, t, by rw [← hR' ⟨u, hu⟩, ← hR ⟨u, hu⟩, hst]⟩) (fun u hu => by
      obtain ⟨δ, hδ⟩ := hdir ⟨u, hu⟩
      refine ⟨bif δ then (-1 : ℝ) else 1, fun s t hst => ?_⟩
      have := inner_pos_of_codirected hδ (s := s) (t := t) (Subtype.ext (by
        rw [hR', hR]; exact hst))
      rwa [hR1, hR1'] at this)
  refine ⟨δ, fun u => ?_⟩
  obtain ⟨δ', hδ'⟩ := hdir u
  obtain ⟨s, t, hst⟩ := hmeet' u
  have h1 := inner_pos_of_codirected hδ' hst
  have h2 := hδ u u.2 s t (by rw [← hR', ← hR, hst])
  rw [hR1, hR1'] at h1
  obtain rfl : δ' = δ := by
    cases δ <;> cases δ' <;> simp at h1 h2 ⊢ <;> linarith
  exact hδ'

/-- The components that do not slide keep their framings. -/
theorem framing_eq (h : L.IsSlideAlong L' e i j b) {k : Fin L.numTubes} (hk : k ≠ i) :
    (framedLink hL').framing (e k) = (framedLink hL).framing k := by
  obtain ⟨r, hr0, hr1, hr⟩ := h.tube_eq k hk
  refine sphereLinkingNumber_eq_framing hL (v := r * (2 / 3)) ?_ ?_ (fun t => ?_) fun t => ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    norm_num
    nlinarith
  · simpa using hr0.ne'
  · refine Subtype.ext ?_
    show L'.tube (e k) (t, shrink ((0 : ℕ) : ℂ)) = L.tube k (t, 0)
    rw [Nat.cast_zero, shrink_zero, hr t 0 (by simp), mul_zero]
  · refine Subtype.ext ?_
    show L'.tube (e k) (t, shrink ((1 : ℕ) : ℂ)) = L.tube k (t, _)
    rw [Nat.cast_one, shrink_one, hr t _ (by norm_num)]

/-- The new circle runs along the two old ones in one direction each, and so do its parallels. -/
theorem exists_directions (h : L.IsSlideAlong L' e i j b) : ∃ δ₁ δ₂ : Bool, ∀ u,
    Kirby.Codirected (ring hL' (e i) (real u)) ((ring hL i (real u)).reorient fun _ => δ₁) ∧
      Kirby.Codirected (ring hL' (e i) (real u))
        ((ring hL j (real (outerPart u))).reorient fun _ => δ₂) := by
  have hcast : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, ((p.2 : ℝ) : ℂ)) :=
    contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have hcast' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (((2 + p.2) / 3 : ℝ) : ℂ)) :=
    contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.add contDiff_snd).div_const 3))
  obtain ⟨δ₁, h₁⟩ := exists_direction ((contDiff_tube i).comp hcast)
    ((contDiff_tube (e i)).comp hcast) (R := fun u => ring hL i (real u))
    (R' := fun u => ring hL' (e i) (real u)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t u => L.isTubeFamily.periodic i t u) (fun t u => L'.isTubeFamily.periodic (e i) t u)
    (fun u => by
      obtain ⟨c, -, hc⟩ := exists_slice hL hL' h u
      exact ⟨_, hc.1.corner_left_mem, hc.corner_left_mem⟩)
    fun u => by
      obtain ⟨c, -, hc⟩ := exists_slice hL hL' h u
      exact exists_codirected_left hc
  obtain ⟨δ₂, h₂⟩ := exists_direction ((contDiff_tube j).comp hcast')
    ((contDiff_tube (e i)).comp hcast) (R := fun u => ring hL j (real (outerPart u)))
    (R' := fun u => ring hL' (e i) (real u)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t u => L.isTubeFamily.periodic j t _) (fun t u => L'.isTubeFamily.periodic (e i) t u)
    (fun u => by
      obtain ⟨c, -, hc⟩ := exists_slice hL hL' h u
      exact ⟨_, hc.1.corner_right_mem, hc.corner_right_mem⟩)
    fun u => by
      obtain ⟨c, -, hc⟩ := exists_slice hL hL' h u
      exact exists_codirected_right hc
  exact ⟨δ₁, δ₂, fun u => ⟨h₁ u, h₂ u⟩⟩

/-- The push-offs of the tube of the reoriented link. -/
theorem pushOff_eq {ε : Fin L.numTubes → Bool} {T' : Knot.Tube ((link hL).reorient ε)}
    (hT' : ∀ k p, T' k p = tube hL k
      ((bif ε k then Knot.Tube.halfTurn else ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)) p))
    (k : Fin L.numTubes) {w : ℂ} {u : Icc (0 : ℝ) 1} (hw : shrink w = (u : ℝ)) :
    T'.pushOff k w = (ring hL k (real u)).reorient fun _ => ε k := by
  refine Knot.Link.ext fun _ t => ?_
  show T' k (t, w) = solid hL k (Knot.Link.flip (ε k) t, ((u : ℝ) : ℂ))
  rw [hT']
  cases ε k
  · exact congrArg (fun v => solid hL k (t, v)) hw
  · show solid hL k (-t, shrink ((starRingEnd ℂ) w)) = solid hL k (-t, _)
    rw [shrink_conj, hw, Complex.conj_ofReal]

/-- A slice of the thickened square misses the other parallels of the sliding circle. -/
theorem slice_notMem_left (h : L.IsSlideAlong L' e i j b) {u v : Icc (0 : ℝ) 1} (huv : u ≠ v)
    {c : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hcb : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (c p : EuclideanSpace ℝ (Fin 4)) = b (u, p))
    {K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hc : Kirby.IsBand c (ring hL i (real u)) K₂) {p : ℝ × ℝ} (hp : p ∈ Icc 0 1) :
    c p ∉ (ring hL i (real v)).carrier := fun hv => by
  rw [Kirby.carrier_knot] at hv
  obtain ⟨t, ht⟩ := hv
  have h1 : b (u, p) = L.tube i (t, ((v : ℝ) : ℂ)) :=
    (hcb p hp).symm.trans (congrArg Subtype.val ht.symm)
  have h2 := h.left (u, p) ⟨⟨u.2.1, hp.1⟩, ⟨u.2.2, hp.2⟩⟩ t v v.2 h1
  have h3 := (hc.2.2.2.1 p hp).2 h2
  rw [Kirby.carrier_knot] at h3
  obtain ⟨s, hs⟩ := h3
  have h4 := (solid_injective hL (mem_closedBall_zero_iff.1 (real u).2)
    (mem_closedBall_zero_iff.1 (real v).2) (hs.trans ht.symm)).2.1
  exact huv (Subtype.ext (Complex.ofReal_injective h4))

/-- A slice of the thickened square misses the other parallels of the second circle. -/
theorem slice_notMem_right (h : L.IsSlideAlong L' e i j b) {u v : Icc (0 : ℝ) 1} (huv : u ≠ v)
    {c : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hcb : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (c p : EuclideanSpace ℝ (Fin 4)) = b (u, p))
    {K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hc : Kirby.IsBand c K₁ (ring hL j (real (outerPart u)))) {p : ℝ × ℝ} (hp : p ∈ Icc 0 1) :
    c p ∉ (ring hL j (real (outerPart v))).carrier := fun hv => by
  rw [Kirby.carrier_knot] at hv
  obtain ⟨t, ht⟩ := hv
  have h1 : b (u, p) = L.tube j (t, ((outerPart v : ℝ) : ℂ)) :=
    (hcb p hp).symm.trans (congrArg Subtype.val ht.symm)
  have h2 := h.right (u, p) ⟨⟨u.2.1, hp.1⟩, ⟨u.2.2, hp.2⟩⟩ t _ (outerPart v).2 h1
  have h3 := (hc.2.2.2.2 p hp).2 h2
  rw [Kirby.carrier_knot] at h3
  obtain ⟨s, hs⟩ := h3
  have h4 := (solid_injective hL (mem_closedBall_zero_iff.1 (real (outerPart u)).2)
    (mem_closedBall_zero_iff.1 (real (outerPart v)).2) (hs.trans ht.symm)).2.1
  have h5 : (2 + (u : ℝ)) / 3 = (2 + (v : ℝ)) / 3 := Complex.ofReal_injective h4
  exact huv (Subtype.ext (by linarith))

/-- **A slide is a handle slide of framed links.**  If the level is the unit sphere, then the framed
link changes by a handle slide: the component is replaced by its band sum with a push-off, and its
framing becomes `n_i + n_j + 2 lk`. -/
theorem isHandleSlideAt (h : L.IsSlideAlong L' e i j b) :
    Kirby.IsHandleSlideAt e i j (framedLink hL) (framedLink hL') := by
  obtain ⟨δ₁, δ₂, hδ⟩ := exists_directions hL hL' h
  set ε : Fin L.numTubes → Bool := Function.update (fun _ => δ₂) i δ₁ with hε
  have hεi : ε i = δ₁ := by rw [hε, Function.update_self]
  have hεj : ε j = δ₂ := by rw [hε, Function.update_of_ne h.ne.symm]
  obtain ⟨T', hT'⟩ := HandleCalculus.exists_tube_reorient (tube hL) ε
  -- the slices at the distances `0` and `2 / 3`
  set u₀ : Icc (0 : ℝ) 1 := ⟨0, by simp⟩ with hu₀
  set u₁ := outerPart u₀ with hu₁
  have hv₁ : (u₁ : ℝ) = 2 / 3 := by rw [hu₁]; norm_num [outerPart, hu₀]
  have hv₂ : (outerPart u₁ : ℝ) = 8 / 9 := by norm_num [outerPart, hv₁]
  obtain ⟨c₀, hcb₀, hc₀⟩ := exists_slice hL hL' h u₀
  obtain ⟨c₁, hcb₁, hc₁⟩ := exists_slice hL hL' h u₁
  have hu : u₀ ≠ u₁ := fun h0 => by
    have := congrArg Subtype.val h0
    rw [hv₁] at this
    norm_num [hu₀] at this
  obtain ⟨z, hz⟩ := exists_shrink_eq (v := ((outerPart u₁ : ℝ) : ℂ)) (by
    rw [hv₂, Complex.norm_real]; norm_num)
  have hw : shrink 1 = ((u₁ : ℝ) : ℂ) := by rw [shrink_one, hv₁]; push_cast; rfl
  have hz1 : z ≠ 1 := fun h0 => by
    rw [h0, hw, hv₁, hv₂] at hz
    norm_num [Complex.ext_iff] at hz
  have hcar : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (δ : Bool),
      (K.reorient fun _ => δ).carrier = K.carrier := fun K δ => by
    rw [Kirby.carrier_knot, Kirby.carrier_knot]
    exact (show Function.Surjective (Knot.Link.flip δ) from
      fun t => ⟨_, Knot.Link.flip_flip _ t⟩).range_comp (K 0)
  set P := (tube hL').corePair (e i) with hP
  -- the six knots
  have hreal : ((real u₀ : closedBall (0 : ℂ) 1) : ℂ) = 0 := Complex.ofReal_zero
  have k₀ : ((link hL).reorient ε).component i = (ring hL i (real u₀)).reorient fun _ => δ₁ :=
    Knot.Link.ext fun _ t => by
      show solid hL i (Knot.Link.flip (ε i) t, 0) = solid hL i (Knot.Link.flip δ₁ t, real u₀)
      rw [hεi, hreal]
  have k₁ : T'.parallel j = (ring hL j (real u₁)).reorient fun _ => δ₂ := by
    rw [← hεj]; exact pushOff_eq hL hT' j hw
  have k₂ : T'.pushOff i 1 = (ring hL i (real u₁)).reorient fun _ => δ₁ := by
    rw [← hεi]; exact pushOff_eq hL hT' i hw
  have k₃ : T'.pushOff j z = (ring hL j (real (outerPart u₁))).reorient fun _ => δ₂ := by
    rw [← hεj]; exact pushOff_eq hL hT' j hz
  have p₀ : (link hL').component (e i) = ring hL' (e i) (real u₀) := Knot.Link.ext fun _ t => by
    show solid hL' (e i) (t, 0) = solid hL' (e i) (t, real u₀)
    rw [hreal]
  have p₀' : P.component 0 = ring hL' (e i) (real u₀) := Knot.Link.ext fun _ t => by
    show solid hL' (e i) (t, shrink ((0 : ℕ) : ℂ)) = solid hL' (e i) (t, real u₀)
    rw [hreal, Nat.cast_zero, shrink_zero]
  have p₁ : P.component 1 = ring hL' (e i) (real u₁) := Knot.Link.ext fun _ t => by
    show solid hL' (e i) (t, shrink ((1 : ℕ) : ℂ)) = solid hL' (e i) (t, real u₁)
    rw [Nat.cast_one, hw]
    rfl
  -- the two band sums
  have H₀ : Kirby.IsBandSum c₀ (((link hL).reorient ε).component i) (T'.parallel j)
      (P.component 0) := by
    rw [k₀, k₁, p₀']
    exact hc₀.of_carrier_eq (hcar _ _) (hcar _ _) rfl
  have H₁ : Kirby.IsBandSum c₁ (T'.pushOff i 1) (T'.pushOff j z) (P.component 1) := by
    rw [k₂, k₃, p₁]
    exact hc₁.of_carrier_eq (hcar _ _) (hcar _ _) rfl
  have D₀ := hδ u₀
  have D₁ := hδ u₁
  rw [← p₀', ← k₀, ← hu₁, ← k₁] at D₀
  rw [← p₁, ← k₂, ← k₃] at D₁
  have E₀ := H₀
  have E₁ := H₁
  simp only [Kirby.IsBandSum, Kirby.IsBand, Kirby.carrier_knot] at E₀ E₁
  have hmiss : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, c₁ p ∉ range (((link hL).reorient ε) i) := fun p hp => by
    have h1 := slice_notMem_left hL h hu.symm hcb₁ hc₁.1 hp
    rw [← hcar _ δ₁, ← k₀, Kirby.carrier_knot] at h1
    exact h1
  have hmiss' : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, c₁ p ∉ range (T'.parallel j 0) := fun p hp => by
    have h1 := slice_notMem_right hL h hu.symm hcb₁ hc₁.1 hp
    rw [← hu₁, ← hcar _ δ₂, ← k₁, Kirby.carrier_knot] at h1
    exact h1
  have key : P.sphereLinkingNumber 0 1 = (T'.corePair i).sphereLinkingNumber 0 1 +
      (T'.corePair j).sphereLinkingNumber 0 1 +
        2 * ((link hL).reorient ε).sphereLinkingNumber i j := by
    refine Kirby.sphereLinkingNumber_bandSum_pushOff T' h.ne one_ne_zero hz1
      (b := c₀) (b' := c₁) H₀.1.1 H₀.1.2.1 E₀.1.2.2.2.1 E₀.1.2.2.2.2 E₀.2.2.1 E₀.2.2.2.1
      E₀.2.2.2.2.1 D₀.1 D₀.2 H₁.1.1 H₁.1.2.1 E₁.1.2.2.2.1 E₁.1.2.2.2.2 E₁.2.2.1 E₁.2.2.2.1
      E₁.2.2.2.2.1 D₁.1 D₁.2 ?_ hmiss hmiss'
    rintro t ⟨p, hp, hpt⟩
    rcases E₁.2.2.1 ⟨t, rfl⟩ with (h1 | ⟨q, hq, hqt⟩) | h1
    · have h2 := slice_notMem_left hL h hu hcb₀ hc₀.1 hp
      rw [← hcar _ δ₁, ← k₂, Kirby.carrier_knot, hpt] at h2
      exact h2 h1
    · have h2 : b (u₀, p) = b (u₁, q) := by
        rw [← hcb₀ p hp, ← hcb₁ q hq]
        exact congrArg Subtype.val (hpt.trans hqt.symm)
      have h3 := h.injOn ⟨⟨u₀.2.1, hp.1⟩, ⟨u₀.2.2, hp.2⟩⟩ ⟨⟨u₁.2.1, hq.1⟩, ⟨u₁.2.2, hq.2⟩⟩ h2
      exact hu (Subtype.ext (congrArg Prod.fst h3))
    · have h2 := slice_notMem_right hL h hu hcb₀ hc₀.1 hp
      rw [← hcar _ δ₂, ← k₃, Kirby.carrier_knot, hpt] at h2
      exact h2 h1
  have hcore : ∀ k, (T'.corePair k).sphereLinkingNumber 0 1 = (framedLink hL).framing k :=
    fun k => by
      have h1 : T'.corePair k = ((tube hL).corePair k).reorient fun _ => ε k :=
        Knot.Link.ext fun l t => by
          show T' k (t, _) = tube hL k (Knot.Link.flip (ε k) t, _)
          rw [hT']
          cases ε k
          · rfl
          · show tube hL k (-t, (starRingEnd ℂ) _) = tube hL k (-t, _)
            rw [map_natCast]
      rw [h1]
      exact Knot.Link.sphereLinkingNumber_reorient_of_eq ((tube hL).corePair k)
        (ε := fun _ => ε k) (i := 0) (j := 1) rfl
  refine ⟨h.ne, fun k hk => ⟨?_, framing_eq hL hL' h hk⟩, ε, T', c₀, hcore j, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · obtain ⟨r, hr0, hr1, hr⟩ := h.tube_eq k hk
    funext t
    refine Subtype.ext ?_
    show L'.tube (e k) (t, 0) = L.tube k (t, 0)
    rw [hr t 0 (by simp), mul_zero]
  · rintro p hp k hk ⟨t, ht⟩
    exact h.apply_ne_tube (u₀, p) ⟨⟨u₀.2.1, hp.1⟩, ⟨u₀.2.2, hp.2⟩⟩ k hk t 0 (by norm_num)
      ((hcb₀ p hp).symm.trans (congrArg Subtype.val ht.symm))
  · rintro p hp ⟨⟨t, w⟩, ⟨-, hw'⟩, ht⟩
    rw [hT'] at ht
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw'
    have h1 : ∃ (s : ℝ) (v : ℂ), ‖v‖ < 2 / 3 ∧ solid hL j (s, v) = c₀ p := by
      cases hj : ε j
      · rw [hj] at ht
        exact ⟨t, shrink w, norm_shrink_lt hw1, ht⟩
      · rw [hj] at ht
        exact ⟨-t, shrink ((starRingEnd ℂ) w), norm_shrink_lt (by rwa [Complex.norm_conj]), ht⟩
    obtain ⟨s, v, hv, hs⟩ := h1
    exact h.apply_ne_tube (u₀, p) ⟨⟨u₀.2.1, hp.1⟩, ⟨u₀.2.2, hp.2⟩⟩ j h.ne.symm s v hv
      ((hcb₀ p hp).symm.trans (congrArg Subtype.val hs.symm))
  · show Kirby.IsBandSum c₀ _ _ ((link hL').component (e i))
    rw [p₀, ← p₀']
    exact H₀
  · show Kirby.Codirected ((link hL').component (e i)) _
    rw [p₀, ← p₀']
    exact D₀.1
  · show Kirby.Codirected ((link hL').component (e i)) _
    rw [p₀, ← p₀']
    exact D₀.2
  · show P.sphereLinkingNumber 0 1 = _
    rw [key, hcore, hcore]
    rfl

/-! ### Births -/

/-- A curve in the interior of an embedded disc does not link the boundary of the disc. -/
theorem sphereLinkingNumber_eq_zero_of_mem_disc
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hd : Continuous d) (hi : InjOn d (closedBall 0 1))
    (h0 : ∀ t : ℝ, P 0 t = d (Complex.exp (t * Complex.I)))
    (h1 : ∀ t, P 1 t ∈ d '' closedBall 0 1) : P.sphereLinkingNumber 0 1 = 0 := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  choose z hz hdz using h1
  -- the curve as a curve in the disc
  have hemb := (hd.comp continuous_subtype_val : Continuous fun z : closedBall (0 : ℂ) 1 => d z)
    |>.isClosedEmbedding fun a b hab => Subtype.ext (hi a.2 b.2 hab)
  have hzc : Continuous z := continuous_subtype_val.comp (hemb.isEmbedding.continuous_iff.2 (by
    show Continuous fun t => d (z t)
    simp only [hdz]
    exact (P.contMDiff 1).continuous) : Continuous fun t => (⟨z t, hz t⟩ : closedBall (0 : ℂ) 1))
  have hzp : ∀ t, z (t + 2 * Real.pi) = z t := fun t =>
    hi (hz _) (hz _) (by rw [hdz, hdz, P.periodic 1])
  have hz1 : ∀ t, ‖z t‖ < 1 := fun t => by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hz t)) fun h => ?_
    have h2 : P 0 (z t).arg = P 1 t := by
      rw [h0, ← hdz t]
      congr 1
      have := Complex.norm_mul_exp_arg_mul_I (z t)
      rwa [h, Complex.ofReal_one, one_mul] at this
    exact zero_ne_one (P.injective h2).1
  refine SkeinStructure.NullType.sphereLinkingNumber_eq_zero_of_contraction P
    (G := fun p => d ((1 - (p.1 : ℝ) : ℝ) * z p.2)) ?_ (fun u t => ?_) ?_ (fun t => ?_) fun t => ?_
  · exact hd.comp ((Complex.continuous_ofReal.comp (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).mul (hzc.comp continuous_snd))
  · show d (_ * z (t + 2 * Real.pi)) = d (_ * z t)
    rw [hzp]
  · rintro ⟨u, t⟩ ⟨s, hs⟩
    rw [h0] at hs
    have hn : ‖((1 - (u : ℝ) : ℝ) : ℂ) * z t‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [u.2.2])]
      have := hz1 t
      have := u.2.1
      have := u.2.2
      nlinarith [norm_nonneg (z t)]
    have h2 := hi (by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])
      (mem_closedBall_zero_iff.2 hn.le) hs
    rw [← h2, Complex.norm_exp_ofReal_mul_I] at hn
    exact lt_irrefl _ hn
  · show d (((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * z t) = _
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, Complex.ofReal_one, one_mul, hdz]
  · show d (((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * z t) =
      d (((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * z 0)
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, Complex.ofReal_zero, zero_mul,
      zero_mul]

/-- **The birth of a 2-handle and a 3-handle adds a distant `0`-framed unknot.**  If the level is
the unit sphere, then the Kirby diagram changes by the addition of an unknot with the framing zero
that bounds a disc off the other circles. -/
theorem isUnknotAddition (h : L.IsBirthTwoThree L') :
    (diagram hL).IsUnknotAddition (diagram hL') := by
  obtain ⟨-, e, d, hkeep, hd, hi, hm, hoff, hb, hpar⟩ := h
  obtain ⟨d', hd', hdd'⟩ := exists_contMDiff_sphere (isCompact_closedBall (0 : ℂ) 1)
    (convex_closedBall _ _) ⟨0, mem_closedBall_self zero_le_one⟩ (contMDiff_iff_contDiff.1 hd)
    fun z hz => hL _ (hoff z hz).1
  have hi' : InjOn d' (closedBall 0 1) := fun z hz w hw hzw =>
    hi hz hw ((hdd' z hz).symm.trans ((congrArg Subtype.val hzw).trans (hdd' w hw)))
  have hcore : ∀ t : ℝ, solid hL' (e none) (t, 0) = d' (Complex.exp (t * Complex.I)) := fun t =>
    Subtype.ext ((hb t).trans (hdd' _ (by
      rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I])).symm)
  have hrange : range (fun k : Fin L.numTubes => e (some k)) = {e none}ᶜ := by
    ext a
    obtain ⟨k, rfl⟩ := e.surjective a
    cases k <;> simp
  refine ⟨e none, ⟨fun k => e (some k), fun k l hkl => Option.some_injective _ (e.injective hkl)⟩,
    id, ?_, ?_, fun k => ?_, fun _ => Iff.rfl, ?_, d', hd', hi', fun z hz => ?_,
    fun t => (hcore t).symm, ?_⟩
  · exact hrange
  · exact Knot.Link.ext fun k t => Subtype.ext (hkeep k t 0 (by simp))
  · refine sphereLinkingNumber_eq_framing hL (v := 2 / 3) (by norm_num) (by norm_num)
      (fun t => Subtype.ext ?_) fun t => Subtype.ext ?_
    · show L'.tube (e (some k)) (t, shrink ((0 : ℕ) : ℂ)) = L.tube k (t, 0)
      rw [Nat.cast_zero, shrink_zero, hkeep k t 0 (by simp)]
    · show L'.tube (e (some k)) (t, shrink ((1 : ℕ) : ℂ)) = L.tube k (t, _)
      rw [Nat.cast_one, shrink_one, hkeep k t _ (by norm_num)]
  · refine sphereLinkingNumber_eq_zero_of_mem_disc hd'.continuous hi' (fun t => ?_) fun t => ?_
    · rw [← hcore]
      show solid hL' (e none) (t, shrink ((0 : ℕ) : ℂ)) = _
      rw [Nat.cast_zero, shrink_zero]
    · obtain ⟨z, hz, hzt⟩ := hpar t (2 / 3) (by norm_num)
      refine ⟨z, hz, Subtype.ext ((hdd' z hz).trans (hzt.trans ?_))⟩
      show _ = L'.tube (e none) (t, shrink ((1 : ℕ) : ℂ))
      rw [Nat.cast_one, shrink_one]
      push_cast
      rfl
  · exact mfderiv_injective_of_convex (convex_closedBall _ _) ⟨0, by
      rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos⟩ hd hd' hdd' hz (hm z hz)
  · rintro a ha t ⟨z, hz, hzt⟩
    obtain ⟨k, rfl⟩ := e.surjective a
    cases k with
    | none => exact ha rfl
    | some k =>
      refine (hoff z hz).2 k t 0 (by simp)
        ((hdd' z hz).symm.trans ((congrArg Subtype.val hzt).trans ?_))
      exact hkeep k t 0 (by simp)

end Published5.Cerf.Ball
