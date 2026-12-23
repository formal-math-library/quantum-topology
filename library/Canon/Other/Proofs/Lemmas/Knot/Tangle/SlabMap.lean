import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabVerticalisation

/-!
# Slab bands under maps of space that keep the level

A slab band is carried by maps of space, one for each component, that keep the level, have
injective differentials along the band, separate its points and keep the field in its half plane at
the ends. The main instances scale the two horizontal coordinates by one factor and add to the
first a function of the other two.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m n' m' a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- The differential of a map that keeps the level keeps it. -/
lemma fderiv_apply_two {Φ : E → E} (hlevel : ∀ x, Φ x 2 = x 2) {x : E}
    (hΦ : DifferentiableAt ℝ Φ x) (v : E) : fderiv ℝ Φ x v 2 = v 2 := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp x hΦ.hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => y 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have e : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ Φ = fun y : E => y 2 := funext hlevel
  rw [e] at h1
  exact congrArg (fun L => L v) (h1.unique h2)

/-- A slab band carried by maps that keep the level, the ends numbered in their new order. -/
theorem IsSlabBand.map (h : IsSlabBand e γ W) {e' : Fin a × Fin 2 ≃ Fin n' ⊕ Fin m'}
    {Φ : Fin a ⊕ Fin l → E → E} (hΦ : ∀ c, ∀ t ∈ slabTimes c, ContDiffAt ℝ ∞ (Φ c) (γ c t))
    (hlevel : ∀ c x, Φ c x 2 = x 2)
    (hinj : ∀ c, ∀ t ∈ slabTimes c, Injective (fderiv ℝ (Φ c) (γ c t)))
    (heq : ∀ c d, ∀ s ∈ slabTimes c, ∀ t ∈ slabTimes d,
      Φ c (γ c s) = Φ d (γ d t) → γ c s = γ d t)
    (he : IsEndNumbering (fun p => (e p).isRight)
      (fun p => Φ (.inl p.1) (γ (.inl p.1) ((p.2 : ℕ) : ℝ)) 0) e')
    (hfield : ∀ i (b : Fin 2),
      fderiv ℝ (Φ (.inl i)) (γ (.inl i) ((b : ℕ) : ℝ)) (W (.inl i) ((b : ℕ) : ℝ)) 1 <
        fderiv ℝ (Φ (.inl i)) (γ (.inl i) ((b : ℕ) : ℝ)) (W (.inl i) ((b : ℕ) : ℝ)) 0) :
    IsSlabBand e' (fun c t => Φ c (γ c t)) fun c t => fderiv ℝ (Φ c) (γ c t) (W c t) := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hder : ∀ c, ∀ t ∈ slabTimes c, derivWithin (fun s => Φ c (γ c s)) (slabTimes c) t =
      fderiv ℝ (Φ c) (γ c t) (derivWithin (γ c) (slabTimes c) t) := fun c t ht =>
    (((hΦ c t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t
      ((h.smooth c).differentiableOn (by simp) t ht).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_slabTimes c t ht)
  exact
  { smooth := fun c t ht => (hΦ c t ht).comp_contDiffWithinAt t (h.smooth c t ht)
    smooth_field := fun c t ht => (((hΦ c t ht).fderiv_right (m := ∞) (by simp))
      |>.comp_contDiffWithinAt t (h.smooth c t ht)).clm_apply (h.smooth_field c t ht)
    periodic := fun i t => congrArg (Φ _) (h.periodic i t)
    periodic_field := fun i t => by
      simp only [h.periodic i t, h.periodic_field i t]
    independent := fun c t ht => by
      rw [hder c t ht]
      refine LinearIndependent.pair_iff.2 fun x y he' =>
        LinearIndependent.pair_iff.1 (h.independent c t ht) x y (hinj c t ht ?_)
      rw [map_add, map_smul, map_smul, map_zero]
      exact he'
    eq_imp := fun c d s hs t ht he' => h.eq_imp c d s hs t ht (heq c d s hs t ht he')
    arc_mem_slab := fun i t ht => by rw [hlevel]; exact h.arc_mem_slab i t ht
    circle_mem_slab := fun i t => by rw [hlevel]; exact h.circle_mem_slab i t
    end_height := fun i b => by
      rw [hlevel, h.end_height, tangleBoundaryPoint_two, tangleBoundaryPoint_two, he.isRight_eq]
    bottom_strictMono := he.bottom_strictMono
    top_strictMono := he.top_strictMono
    transverse := fun i b => by
      have hf : faceSign (e' (i, b)) = faceSign (e (i, b)) := by
        have h' := he.isRight_eq (i, b)
        revert h'
        rcases e (i, b) with x | x <;> rcases e' (i, b) with y | y <;> simp [faceSign]
      rw [show derivWithin (fun s => Φ (.inl i) (γ (.inl i) s)) (Icc 0 1) ((b : ℕ) : ℝ) = _ from
        hder (.inl i) _ (hb b), fderiv_apply_two (hlevel _)
          ((hΦ (.inl i) _ (hb b)).differentiableAt (by simp)), hf]
      exact h.transverse i b
    end_field := fun i b => by
      refine ⟨?_, hfield i b⟩
      rw [fderiv_apply_two (hlevel _) ((hΦ (.inl i) _ (hb b)).differentiableAt (by simp))]
      exact (h.end_field i b).1 }

/-- A smooth family carried by a smooth family of maps of space is a smooth family. -/
theorem IsSlabFamily.map {F G : Fin a ⊕ Fin l → ℝ × ℝ → E} (h : IsSlabFamily e F G)
    {e' : Fin a × Fin 2 ≃ Fin n' ⊕ Fin m'} {Φ : Fin a ⊕ Fin l → ℝ × E → E}
    (hΦ : ∀ c, ∀ p ∈ univ ×ˢ slabTimes c, ContDiffAt ℝ ∞ (Φ c) (p.1, F c p))
    (hband : ∀ u, IsSlabBand e' (fun c t => Φ c (u, F c (u, t)))
      fun c t => fderiv ℝ (fun x => Φ c (u, x)) (F c (u, t)) (G c (u, t))) :
    IsSlabFamily e' (fun c p => Φ c (p.1, F c p))
      fun c p => fderiv ℝ (fun x => Φ c (p.1, x)) (F c p) (G c p) := by
  refine ⟨fun c p hp => (hΦ c p hp).comp_contDiffWithinAt p
    (contDiff_fst.contDiffAt.contDiffWithinAt.prodMk (h.smooth c p hp)), fun c => ?_, hband⟩
  have key : ∀ p ∈ univ ×ˢ slabTimes c, fderiv ℝ (fun x => Φ c (p.1, x)) (F c p) (G c p) =
      fderiv ℝ (Φ c) (p.1, F c p) (0, G c p) := fun p hp => by
    exact congrArg (fun L : E →L[ℝ] E => L (G c p))
      (((hΦ c p hp).differentiableAt (by simp)).hasFDerivAt.comp (F c p)
        (hasFDerivAt_prodMk_right p.1 (F c p))).fderiv
  refine ContDiffOn.congr (fun p hp => ?_) key
  exact (((hΦ c p hp).fderiv_right (m := ∞) (by simp)).comp_contDiffWithinAt p
    (contDiff_fst.contDiffAt.contDiffWithinAt.prodMk (h.smooth c p hp))).clm_apply
      ((contDiffWithinAt_const (c := (0 : ℝ))).prodMk (h.smooth_field c p hp))

/-- The horizontal coordinates scaled by `s` and `r`, and `f` of the other two added to the
first. -/
def slabShear (s r : ℝ) (f : ℝ × ℝ → ℝ) (x : E) : E :=
  !₂[s * x 0 + f (x 1, x 2), r * x 1, x 2]

@[simp] lemma slabShear_zero (s r : ℝ) (f : ℝ × ℝ → ℝ) (x : E) :
    slabShear s r f x 0 = s * x 0 + f (x 1, x 2) := by simp [slabShear]

@[simp] lemma slabShear_one (s r : ℝ) (f : ℝ × ℝ → ℝ) (x : E) : slabShear s r f x 1 = r * x 1 := by
  simp [slabShear]

@[simp] lemma slabShear_two (s r : ℝ) (f : ℝ × ℝ → ℝ) (x : E) : slabShear s r f x 2 = x 2 := by
  simp [slabShear]

lemma slabShear_injective {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) (f : ℝ × ℝ → ℝ) :
    Injective (slabShear s r f) := by
  intro x y h
  have h2 := congrArg (fun z : E => z 2) h
  have h1 := congrArg (fun z : E => z 1) h
  have h0 := congrArg (fun z : E => z 0) h
  simp only [slabShear_two, slabShear_one, slabShear_zero] at h0 h1 h2
  have h1' : x 1 = y 1 := mul_left_cancel₀ hr h1
  rw [h1', h2, add_left_inj] at h0
  ext j
  fin_cases j
  exacts [mul_left_cancel₀ hs h0, h1', h2]

lemma hasFDerivAt_slabShear {s r : ℝ} {f : ℝ × ℝ → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (x 1, x 2)) :
    DifferentiableAt ℝ (slabShear s r f) x ∧ ∀ v, fderiv ℝ (slabShear s r f) x v =
      !₂[s * v 0 + fderiv ℝ f (x 1, x 2) (v 1, v 2), r * v 1, v 2] := by
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : E => y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h0 := ((hp 0).const_mul s).add (hf.hasFDerivAt.comp x ((hp 1).prodMk (hp 2)))
  have h1 := (hp 1).const_mul r
  have hd : DifferentiableAt ℝ (slabShear s r f) x := by
    refine differentiableAt_euclidean.2 fun j => ?_
    fin_cases j
    exacts [h0.differentiableAt, h1.differentiableAt, (hp 2).differentiableAt]
  refine ⟨hd, fun v => ?_⟩
  have key : ∀ (j : Fin 3) {L : E →L[ℝ] ℝ}, HasFDerivAt (fun y => slabShear s r f y j) L x →
      fderiv ℝ (slabShear s r f) x v j = L v := fun j L hL =>
    congrArg (fun M => M v)
      (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hd.hasFDerivAt).unique hL)
  ext j
  fin_cases j
  · exact (key _ (h0.congr_of_eventuallyEq (.of_forall fun y => slabShear_zero s r f y))).trans
      (by simp)
  · exact (key _ (h1.congr_of_eventuallyEq (.of_forall fun y => slabShear_one s r f y))).trans
      (by simp)
  · exact (key _ ((hp 2).congr_of_eventuallyEq (.of_forall fun y => slabShear_two s r f y))).trans
      (by simp)

lemma injective_fderiv_slabShear {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) {f : ℝ × ℝ → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (x 1, x 2)) : Injective (fderiv ℝ (slabShear s r f) x) := by
  intro v w h
  rw [(hasFDerivAt_slabShear hf).2, (hasFDerivAt_slabShear hf).2] at h
  have h2 := congrArg (fun z : E => z 2) h
  have h1 := congrArg (fun z : E => z 1) h
  have h0 := congrArg (fun z : E => z 0) h
  simp at h0 h1 h2
  have h1' : v 1 = w 1 := h1.resolve_right hr
  rw [h1', h2, add_left_inj, mul_eq_mul_left_iff] at h0
  ext j
  fin_cases j
  exacts [h0.resolve_right hs, h1', h2]

lemma contDiffAt_slabShear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s r : P → ℝ}
    {f : P → ℝ × ℝ → ℝ} {x : P → E} {p : P} (hs : ContDiffAt ℝ ∞ s p) (hr : ContDiffAt ℝ ∞ r p)
    (hx : ContDiffAt ℝ ∞ x p)
    (hf : ContDiffAt ℝ ∞ (fun q : P × (ℝ × ℝ) => f q.1 q.2) (p, (x p 1, x p 2))) :
    ContDiffAt ℝ ∞ (fun q => slabShear (s q) (r q) (f q) (x q)) p := by
  have hp := fun j : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p hx
  refine (contDiffAt_piLp 2).2 fun j => ?_
  fin_cases j
  · exact (hs.mul (hp 0)).add
      (hf.comp (f := fun q => (q, (x q 1, x q 2))) p
        (contDiffAt_id.prodMk ((hp 1).prodMk (hp 2))))
  exacts [hr.mul (hp 1), hp 2]

/-- The horizontal coordinates scaled by one factor. -/
def slabSqueeze {X : Type*} (s : ℝ) (γ : X → ℝ → E) (c : X) (t : ℝ) : E :=
  slabShear s s (fun _ => 0) (γ c t)

lemma fderiv_slabSqueeze (s : ℝ) (x v : E) :
    fderiv ℝ (slabShear s s fun _ => (0 : ℝ)) x v = slabShear s s (fun _ => 0) v := by
  rw [(hasFDerivAt_slabShear (differentiableAt_const _)).2]
  simp [slabShear]

/-- A squeezed slab band is a slab band. -/
theorem IsSlabBand.slabSqueeze (h : IsSlabBand e γ W) {s : ℝ} (hs : 0 < s) :
    IsSlabBand e (Canon.slabSqueeze s γ) (Canon.slabSqueeze s W) := by
  have e₂ : Canon.slabSqueeze s W = fun c t =>
      fderiv ℝ (slabShear s s fun _ => (0 : ℝ)) (γ c t) (W c t) :=
    funext fun c => funext fun t => (fderiv_slabSqueeze s _ _).symm
  rw [e₂]
  exact h.map (fun c t _ => contDiffAt_slabShear contDiffAt_const contDiffAt_const contDiffAt_id
      contDiffAt_const) (fun c x => slabShear_two _ _ _ x)
    (fun c t _ => injective_fderiv_slabShear hs.ne' hs.ne' (differentiableAt_const _))
    (fun c d u _ t _ he => slabShear_injective hs.ne' hs.ne' _ he)
    ⟨fun p => rfl, fun j k hjk => by simpa [hs] using h.bottom_strictMono hjk,
      fun j k hjk => by simpa [hs] using h.top_strictMono hjk⟩
    fun i b => by simpa [fderiv_slabSqueeze, hs] using (h.end_field i b).2

end Canon
