/-
Webs of the thickened half-plane made of arcs between points of the wall.
-/
import Canon.Lemmas.SLnSkein.SpaceEdges

/-!
# Arcs between points of the wall

Arcs of the thickened half-plane that start and end on the wall, stay away from it in between and
have nowhere a vertical velocity form a web with the vertical framing, with no vertex, as soon as
they are embedded and disjoint and their ends have different heights.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.WebPicture

/-- The velocity of the curve with the coordinates `X`, `Y` and the height `Z`. -/
def arcVelocity (X Y Z : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((!₂[deriv X t, deriv Y t] : EuclideanSpace ℝ (Fin 2)), deriv Z t)

/-- The pair of vectors of such a curve at a time, with the parameters `a`, `b`, `c`. -/
def arcPair (X Y Z : ℝ → ℝ) (t a b c : ℝ) :
    TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  ⟨(halfPoint (X t) (Y t), Z t), a • arcVelocity X Y Z t,
    b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) + c • arcVelocity X Y Z t⟩

variable {X Y Z X' Y' Z' : ℝ → ℝ}

/-- The velocity of the curve on a set of times. -/
theorem curveVelocity_arc (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    {s : Set ℝ} {t : ℝ} (hu : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (h0 : ∀ u ∈ s, 0 ≤ X u) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity (halfCurve X Y Z) s t)
      (arcVelocity X Y Z t) :=
  curveVelocity_halfCurve hu ht (hX.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    (hY.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    (hZ.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt h0

/-- The framed points of the curve. -/
theorem mem_framedPoints_arc (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    {s : Set ℝ} (hu : UniqueDiffOn ℝ s) (h0 : ∀ u ∈ s, 0 ≤ X u)
    (x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    x ∈ framedPoints (halfCurve X Y Z) s ↔
      ∃ t ∈ s, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = arcPair X Y Z t a b c := by
  constructor <;> rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩ <;>
    refine ⟨t, ht, a, b, c, ha, hb, ?_⟩
  · exact tangentPair_ext rfl (congrArg (a • ·) (curveVelocity_arc hX hY hZ (hu t ht) ht h0))
      (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => b • x + c • y) rfl
        (curveVelocity_arc hX hY hZ (hu t ht) ht h0))
  · exact tangentPair_ext rfl
      (congrArg (a • ·) (curveVelocity_arc hX hY hZ (hu t ht) ht h0).symm)
      (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => b • x + c • y) rfl
        (curveVelocity_arc hX hY hZ (hu t ht) ht h0).symm)

/-- Where two curves agree nearby, their pairs of vectors are the same. -/
theorem arcPair_congr {t : ℝ} (hX : X =ᶠ[𝓝 t] X') (hY : Y =ᶠ[𝓝 t] Y') (hZ : Z =ᶠ[𝓝 t] Z')
    (a b c : ℝ) : arcPair X Y Z t a b c = arcPair X' Y' Z' t a b c := by
  have hw : arcVelocity X Y Z t = arcVelocity X' Y' Z' t := by
    simp only [arcVelocity, hX.deriv_eq, hY.deriv_eq, hZ.deriv_eq]
  exact tangentPair_ext (by rw [hX.eq_of_nhds, hY.eq_of_nhds, hZ.eq_of_nhds]) (by rw [hw])
    (by rw [hw])

/-- A change of parameter `t ↦ ε t + d` multiplies the velocity by `ε`. -/
theorem arcVelocity_comp (ε d t : ℝ) :
    arcVelocity (fun u => X (ε * u + d)) (fun u => Y (ε * u + d)) (fun u => Z (ε * u + d)) t =
      ε • arcVelocity X Y Z (ε * t + d) := by
  have h : ∀ F : ℝ → ℝ, deriv (fun u => F (ε * u + d)) t = ε * deriv F (ε * t + d) := fun F => by
    rw [deriv_comp_mul_left (f := fun v => F (v + d)), smul_eq_mul, deriv_comp_add_const]
  ext l
  · fin_cases l <;> simp [arcVelocity, h]
  · simp [arcVelocity, h]

/-- Data of an arc between two points of the wall. -/
structure IsWallArc (lo hi : ℝ) (X Y Z : ℝ → ℝ) : Prop where
  bounds : lo < hi
  smooth : ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ Z
  ends : X lo = 0 ∧ X hi = 0
  pos : ∀ t ∈ Ioo lo hi, 0 < X t
  immersed : ∀ t ∈ Icc lo hi, deriv X t ≠ 0 ∨ deriv Y t ≠ 0
  embedded : ∀ t ∈ Icc lo hi, ∀ u ∈ Icc lo hi, X t = X u → Y t = Y u → Z t = Z u → t = u

/-- The piece of the curve over `[lo, hi]`, parametrised by `[0, 1]`. -/
def wallArc (lo hi : ℝ) (X Y Z : ℝ → ℝ) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  fun s => halfCurve X Y Z (affineTime lo hi s)

/-- The curve of such data stays in the half-plane. -/
theorem IsWallArc.nonneg {lo hi : ℝ} (h : IsWallArc lo hi X Y Z) {t : ℝ} (ht : t ∈ Icc lo hi) :
    0 ≤ X t := by
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · exact h.ends.1.ge
  · rcases eq_or_lt_of_le ht.2 with rfl | h2
    · exact h.ends.2.ge
    · exact (h.pos t ⟨h1, h2⟩).le

/-- The times of such an arc. -/
theorem IsWallArc.time_mem {lo hi : ℝ} (h : IsWallArc lo hi X Y Z) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : affineTime lo hi s ∈ Icc lo hi :=
  image_affineTime h.bounds ▸ mem_image_of_mem _ hs

/-- The framed points of such an arc. -/
theorem IsWallArc.framedPoints_wallArc {lo hi : ℝ} (h : IsWallArc lo hi X Y Z) :
    framedPoints (wallArc lo hi X Y Z) (Icc 0 1) =
      {x | ∃ t ∈ Icc lo hi, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = arcPair X Y Z t a b c} := by
  obtain ⟨hX, hY, hZ⟩ := h.smooth
  have h0 : ∀ u ∈ Icc lo hi, 0 ≤ X u := fun u hu => h.nonneg hu
  have e : framedPoints (wallArc lo hi X Y Z) (Icc 0 1) =
      framedPoints (halfCurve X Y Z) (Icc lo hi) :=
    framedPoints_comp_affine (F := halfCurve X Y Z) (s := Icc lo hi) h.bounds subset_rfl
      fun t ht => ((contMDiffOn_halfCurve hX.contDiffOn hY.contDiffOn hZ.contDiffOn h0) t
        ht).mdifferentiableWithinAt (by simp)
  ext x
  rw [e, mem_framedPoints_arc hX hY hZ (uniqueDiffOn_Icc h.bounds) h0]
  rfl

/-- Such an arc is a regular framed curve in the interior between its ends. -/
theorem IsWallArc.isFramedCurve {lo hi : ℝ} (h : IsWallArc lo hi X Y Z) :
    IsFramedCurve (wallArc lo hi X Y Z) (Icc 0 1) ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
      (wallArc lo hi X Y Z s).proj.1 ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  obtain ⟨hX, hY, hZ⟩ := h.smooth
  have ha : ContDiff ℝ ∞ (affineTime lo hi) := by unfold affineTime; fun_prop
  refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun s hs => ?_⟩
  · exact contMDiffOn_halfCurve (x := X ∘ affineTime lo hi) (y := Y ∘ affineTime lo hi)
      (h := Z ∘ affineTime lo hi) (hX.comp ha).contDiffOn (hY.comp ha).contDiffOn
      (hZ.comp ha).contDiffOn fun u hu => h.nonneg (h.time_mem hu)
  · exact continuousOn_halfCurve (x := X ∘ affineTime lo hi) (y := Y ∘ affineTime lo hi)
      (h := Z ∘ affineTime lo hi) (hX.comp ha).continuous.continuousOn
      (hY.comp ha).continuous.continuousOn (hZ.comp ha).continuous.continuousOn
  · have hv : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
        (curveVelocity (wallArc lo hi X Y Z) (Icc 0 1) s)
        ((hi - lo) • arcVelocity X Y Z (affineTime lo hi s)) :=
      (curveVelocity_comp_affine (F := halfCurve X Y Z) (s := Icc lo hi) h.bounds hs subset_rfl
        ((contMDiffOn_halfCurve hX.contDiffOn hY.contDiffOn hZ.contDiffOn
          (fun u hu => h.nonneg hu) _ (h.time_mem hs)).mdifferentiableWithinAt (by simp))).trans
        (congrArg ((hi - lo) • ·) (curveVelocity_arc hX hY hZ
          (uniqueDiffOn_Icc h.bounds _ (h.time_mem hs)) (h.time_mem hs) fun _ hu => h.nonneg hu))
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hab' : a • ((hi - lo) • arcVelocity X Y Z (affineTime lo hi s)) +
        b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 :=
      (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => a • x + b • y) hv.symm rfl).trans hab
    have hlen : hi - lo ≠ 0 := sub_ne_zero.2 h.bounds.ne'
    have h₀ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) hab'
    have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) hab'
    have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) hab'
    simp [arcVelocity] at h₀ h₁ h₂
    have ha0 : a = 0 := by
      rcases h.immersed _ (h.time_mem hs) with hd | hd
      · exact h₀.resolve_right (not_or_intro hlen hd)
      · exact h₁.resolve_right (not_or_intro hlen hd)
    subst ha0
    exact ⟨rfl, by simpa using h₂⟩
  · show halfPoint (X (affineTime lo hi s)) _ ∈ _
    have hpos : 0 < X (affineTime lo hi s) := by
      refine h.pos _ ⟨?_, ?_⟩ <;> simp only [affineTime] <;>
        nlinarith [hs.1, hs.2, h.bounds]
    rw [mem_interior_halfPlane, coe_halfPoint hpos.le]
    simpa using hpos

variable {m : ℕ} {lo hi : Fin m → ℝ} {X Y Z : Fin m → ℝ → ℝ}

/-- The point of an end of one of several arcs. -/
theorem endFrame_wallArc (h : ∀ i, IsWallArc (lo i) (hi i) (X i) (Y i) (Z i)) (i : Fin m)
    (b : Bool) :
    (endFrame (fun i => wallArc (lo i) (hi i) (X i) (Y i) (Z i)) (i, b)).proj =
      (halfPoint 0 (Y i (bif b then hi i else lo i)), Z i (bif b then hi i else lo i)) := by
  cases b <;> simp [endFrame, endTime, wallArc, halfCurve, affineTime, (h i).ends]

/-- Arcs between points of the wall that meet nowhere and whose ends have different heights form
a web for every `n`. -/
theorem isWebParam_wallArcs (n : ℕ) (h : ∀ i, IsWallArc (lo i) (hi i) (X i) (Y i) (Z i))
    (hdis : ∀ i j, i ≠ j → ∀ t ∈ Icc (lo i) (hi i), ∀ u ∈ Icc (lo j) (hi j),
      Y i t ≠ Y j u)
    (hheight : Function.Injective fun x : Fin m × Bool =>
      Z x.1 (bif x.2 then hi x.1 else lo x.1)) :
    IsWebParam n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      fun i => wallArc (lo i) (hi i) (X i) (Y i) (Z i) := by
  refine ⟨fun i => i.elim0, fun j => (h j).isFramedCurve, fun i => i.elim0, fun i => i.elim0,
    fun i j s hs s' hs' e => Or.inl ?_, fun x _ => ⟨1, one_pos, rfl⟩, fun x y _ _ _ e => ?_,
    fun x hx => ?_⟩
  · have e0 := congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.1) e
    change (halfPoint _ _).1 = (halfPoint _ _).1 at e0
    rw [coe_halfPoint ((h i).nonneg ((h i).time_mem hs)),
      coe_halfPoint ((h j).nonneg ((h j).time_mem hs'))] at e0
    have ey := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e0
    simp at ey
    rcases eq_or_ne i j with rfl | hij
    · have et := (h i).embedded _ ((h i).time_mem hs) _ ((h i).time_mem hs')
        (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e0) ey (congrArg Prod.snd e)
      simp only [affineTime, add_right_inj] at et
      exact ⟨rfl, mul_right_cancel₀ (sub_ne_zero.2 (h i).bounds.ne') et⟩
    · exact absurd ey (hdis i j hij _ ((h i).time_mem hs) _ ((h j).time_mem hs'))
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    rw [endFrame_wallArc h, endFrame_wallArc h] at e
    exact hheight e
  · obtain ⟨i, b⟩ := x
    rw [endFrame_wallArc h, mem_interior_halfPlane, coe_halfPoint le_rfl] at hx
    simp at hx

/-- The web of such arcs with the states `s`. -/
def wallArcsWeb {n : ℕ}
    (hp : IsWebParam n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      fun i => wallArc (lo i) (hi i) (X i) (Y i) (Z i))
    (s : Fin m → Bool → Fin n) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) fun i => wallArc (lo i) (hi i) (X i) (Y i) (Z i)
  vertices := webVertices fun i => wallArc (lo i) (hi i) (X i) (Y i) (Z i)
  states := webStates (fun i => wallArc (lo i) (hi i) (X i) (Y i) (Z i)) s
  exists_param := ⟨_, _, _, _, _, hp, rfl, rfl, rfl⟩

/-- What a web of arcs records. -/
theorem wallArcsWeb_eq {n : ℕ}
    (hp : IsWebParam n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      fun i => wallArc (lo i) (hi i) (X i) (Y i) (Z i))
    (h : ∀ i, IsWallArc (lo i) (hi i) (X i) (Y i) (Z i)) (s : Fin m → Bool → Fin n) :
    (wallArcsWeb hp s).frames = {x | ∃ i, ∃ t ∈ Icc (lo i) (hi i), ∃ a b c : ℝ,
        0 < a ∧ 0 < b ∧ x = arcPair (X i) (Y i) (Z i) t a b c} ∧
      (wallArcsWeb hp s).vertices = ∅ ∧
      ∀ k, (wallArcsWeb hp s).states k = {p | ∃ i b, s i b = k ∧
        p = (halfPoint 0 (Y i (bif b then hi i else lo i)), Z i (bif b then hi i else lo i))} := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · show (⋃ i : Fin 0, _) ∪ (⋃ i, framedPoints (wallArc _ _ _ _ _) (Icc 0 1)) = _
    simp only [(h _).framedPoints_wallArc, iUnion_of_empty, empty_union]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨hp', ⟨i, b⟩, rfl⟩
    rw [endFrame_wallArc h, mem_interior_halfPlane, coe_halfPoint le_rfl] at hp'
    simp at hp'
  · ext p
    constructor
    · rintro ⟨-, ⟨i, b⟩, rfl, hk⟩
      exact ⟨i, b, hk, endFrame_wallArc h i b⟩
    · rintro ⟨i, b, hk, rfl⟩
      refine ⟨?_, (i, b), endFrame_wallArc h i b, hk⟩
      rw [mem_boundary_halfPlane, coe_halfPoint le_rfl]
      simp

end Skein.WebPicture

end
