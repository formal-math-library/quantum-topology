/-
Reflected and twisted copies of the examples of H-moves.
-/
import Canon.Lemmas.SpineCalculus.MoveModels.Links

/-!
# Reflected and twisted copies

Reflections and twists of the 3-sphere give triangulations which look like those of the examples
but sit wrongly: the sheets of a bubble or lune move exchanged, the interior of a kept
tetrahedron pushed aside, the pentagon replaced by its mirror image. The map that presses a
bubble and exchanges the two sheets is homotopic to the identity, although no deformation through
homeomorphisms ends in it.

## Main definitions

* `SpineCalculus.MoveModels.mapped`: an H-triangulation moved by a homeomorphism.
* `SpineCalculus.MoveModels.wrapFamily`: a homotopy from the identity to the crushing after the
  exchange of sheets.
* `SpineCalculus.MoveModels.twist`: a homeomorphism which moves only two tetrahedra inside.
* `SpineCalculus.MoveModels.exchangedMirrorH`, `SpineCalculus.MoveModels.bubbledCrossedH`: other
  pentagons.
-/

noncomputable section

open Set Equiv TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus.MoveModels

/-- An H-triangulation with each tetrahedron mapped on by a homeomorphism. -/
@[reducible] def mapped {M : Type*} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)
    (f : M ≃ₜ M) : HTriangulation M (f '' L) where
  tri :=
    { Tet := H.tri.Tet
      Face := H.tri.Face
      fintypeTet := H.tri.fintypeTet
      fintypeFace := H.tri.fintypeFace
      side := H.tri.side
      perm := H.tri.perm
      perm_apex := H.tri.perm_apex
      ideal := H.tri.ideal
      ideal_perm := H.tri.ideal_perm
      homeo := H.tri.homeo.trans f }
  quasiRegular := ⟨H.quasiRegular.1, fun t _ _ h => H.quasiRegular.2 t (f.injective h)⟩
  linkEdges := H.linkEdges
  two_edges t a x hx := by
    refine Eq.trans (congrArg Set.ncard (Set.ext fun e => and_congr_right fun _ => ?_))
      (H.two_edges t a x hx)
    exact ⟨fun ⟨u, s, y, he, hy, hp⟩ => ⟨u, s, y, he, hy, f.injective hp⟩,
      fun ⟨u, s, y, he, hy, hp⟩ => ⟨u, s, y, he, hy, congrArg f hp⟩⟩
  union_edges := by
    conv_rhs => rw [← H.union_edges]
    simp only [Set.image_iUnion₂]
    refine Set.iUnion₂_congr fun e _ => Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨u, s, y, he, hy, hp⟩
      exact ⟨_, ⟨u, s, y, he, hy, rfl⟩, hp⟩
    · rintro ⟨q, ⟨u, s, y, he, hy, rfl⟩, hp⟩
      exact ⟨u, s, y, he, hy, hp⟩

/-! ### The sheets exchanged -/

/-- The reflection in the last coordinate. -/
def flipThree (u : Space) : Space :=
  !₂[u 0, u 1, u 2, -u 3]

/-- The coefficient on the axis of the half turn and the one across it. -/
def wrapped (r : ℝ) (u : Space) : Space :=
  let ρ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 3 ^ 2)
  let α := u 2 + r * ρ
  let β := 1 - r + r * max 0 (-u 2)
  let A := α ^ 2 - β ^ 2 * ρ ^ 2
  let B := 2 * α * β
  let k := u 2 * B - A
  !₂[k * (Real.cos (r * Real.pi) * u 0 - Real.sin (r * Real.pi) * u 1),
    k * (Real.sin (r * Real.pi) * u 0 + Real.cos (r * Real.pi) * u 1), u 2 * A + ρ ^ 2 * B, k * u 3]

/-- The wrapping is continuous in both arguments. -/
theorem continuous_wrapped : Continuous fun p : ℝ × Space => wrapped p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

/-- The squares of the coordinates of a point of the sphere add up to one. -/
theorem sum_sq (p : Sphere) :
    (p : Space) 0 ^ 2 + (p : Space) 1 ^ 2 + (p : Space) 2 ^ 2 + (p : Space) 3 ^ 2 = 1 := by
  have h : ‖(p : Space)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- On the unit circle of the axis and a direction across it the wrapping does not vanish. -/
theorem wrap_algebra {r a ρ α β A B : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hρ : 0 ≤ ρ)
    (hs : a ^ 2 + ρ ^ 2 = 1) (hα : α = a + r * ρ) (hβ : β = 1 - r + r * max 0 (-a))
    (hA : A = α ^ 2 - β ^ 2 * ρ ^ 2) (hB : B = 2 * α * β)
    (hacross : (a * B - A) * ρ = 0) (haxis : a * A + ρ ^ 2 * B = 0) : False := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have ha : a ≠ 0 := fun h => by simp [h] at hs
    have : a ^ 3 = 0 := by rw [hA, hα] at haxis; linear_combination haxis
    exact ha ((pow_eq_zero_iff three_ne_zero).1 this)
  have hk : a * B - A = 0 := (mul_eq_zero.1 hacross).resolve_right hρ0
  have hB0 : B = 0 := by linear_combination haxis + a * hk - B * hs
  have hA0 : A = 0 := by linear_combination a * hB0 - hk
  have hα0 : α = 0 := by
    rcases mul_eq_zero.1 (hB.symm.trans hB0) with h | h
    · linarith
    · rw [hA, h] at hA0
      exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  have hm : 0 ≤ max 0 (-a) := le_max_left _ _
  have hβ0 : β = 0 := by
    rw [hA, hα0] at hA0
    have : β ^ 2 * ρ ^ 2 = 0 := by linarith
    simpa [hρ0] using this
  have hr1 : r = 1 := le_antisymm h1 (by linarith [mul_nonneg h0 hm])
  subst hr1
  have ha : 0 ≤ a := by linarith [le_max_right 0 (-a)]
  exact hρ0 (by linarith)

/-- The wrapping does not vanish on the sphere. -/
theorem wrapped_ne_zero {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (p : Sphere) : wrapped r p ≠ 0 := by
  intro h
  have hρ := Real.sq_sqrt (show 0 ≤ (p : Space) 0 ^ 2 + (p : Space) 1 ^ 2 + (p : Space) 3 ^ 2 by
    positivity)
  have hc := Real.sin_sq_add_cos_sq (r * Real.pi)
  have e := fun i => congrArg (fun v : Space => v i) h
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [wrapped, PiLp.toLp_apply, Matrix.cons_val, PiLp.zero_apply] at e0 e1 e2 e3
  generalize Real.cos (r * Real.pi) = c at hc e0 e1
  generalize Real.sin (r * Real.pi) = s at hc e0 e1
  have hs := sum_sq p
  have hρ0 := Real.sqrt_nonneg ((p : Space) 0 ^ 2 + (p : Space) 1 ^ 2 + (p : Space) 3 ^ 2)
  generalize Real.sqrt ((p : Space) 0 ^ 2 + (p : Space) 1 ^ 2 + (p : Space) 3 ^ 2) = ρ
    at hρ hρ0 e0 e1 e2 e3
  generalize hkd : (p : Space) 2 * (2 * ((p : Space) 2 + r * ρ) *
    (1 - r + r * max 0 (-(p : Space) 2))) - (((p : Space) 2 + r * ρ) ^ 2 -
      (1 - r + r * max 0 (-(p : Space) 2)) ^ 2 * ρ ^ 2) = k at e0 e1 e3
  have hk : k ^ 2 * ρ ^ 2 = 0 := by
    rw [hρ]
    linear_combination k * (c * (p : Space) 0 - s * (p : Space) 1) * e0 +
      k * (s * (p : Space) 0 + c * (p : Space) 1) * e1 + k * (p : Space) 3 * e3 -
      k ^ 2 * ((p : Space) 0 ^ 2 + (p : Space) 1 ^ 2) * hc
  exact wrap_algebra (a := (p : Space) 2) h0 h1 hρ0 (by linarith) rfl rfl rfl rfl
    (by rw [hkd]; exact (pow_eq_zero_iff two_ne_zero).1 ((mul_pow k ρ 2).trans hk)) e2

/-- A homotopy from the identity to the crushing after the exchange of sheets. -/
def wrapFamily : C(I × Sphere, Sphere) :=
  crushFamily.comp
    ⟨fun p => (p.1, direction (wrapped p.1 p.2) (wrapped_ne_zero p.1.2.1 p.1.2.2 p.2)),
    continuous_fst.prodMk (continuous_direction (continuous_wrapped.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _)⟩

/-- The homotopy starts at the identity. -/
theorem wrapFamily_zero (p : Sphere) : wrapFamily (0, p) = p := by
  show crushFamily (0, _) = p
  rw [crushFamily_zero]
  refine (direction_eq_of_smul (coe_ne_zero p) (wrapped_ne_zero le_rfl zero_le_one p) one_pos
    ?_).trans (direction_coe p)
  set u := (p : Space)
  have hρ : Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 3 ^ 2) ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 3 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs := sum_sq p
  ext i
  fin_cases i <;> simp [wrapped, hρ]
  · linear_combination u 0 * hs
  · linear_combination u 1 * hs
  · linear_combination u 2 * hs
  · linear_combination u 3 * hs

/-- At the end the homotopy presses a reflected kept tetrahedron onto the old one. -/
theorem wrap_point {T T' F F' : Type} [Fintype T] [Fintype T'] [Fintype F] [Fintype F']
    (C : SphereChart T F) (C' : SphereChart T' F') (t : T) (t' : T') (x x' : Tetra)
    (h0 : 0 ≤ C'.vec t' (push (C'.lab t') x') 2)
    (h : crush 1 (flipThree (C'.vec t' (push (C'.lab t') x'))) = C.vec t (push (C.lab t) x)) :
    wrapFamily (1, C'.point t' x') = C.point t x := by
  set q := C'.point t' x'
  have hv := C'.vec_ne_zero t' x'.2.1
  set u := (q : Space) with hu
  have h2 : 0 ≤ u 2 := by
    show 0 ≤ ‖_‖⁻¹ * C'.vec t' (push (C'.lab t') x') 2
    positivity
  set ρ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 3 ^ 2)
  have hρ : ρ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hA : 0 < (u 2 + ρ) ^ 2 := by
    refine sq_pos_of_pos (lt_of_le_of_ne (add_nonneg h2 (Real.sqrt_nonneg _)) fun h => ?_)
    have hρ' : ρ = 0 := by linarith [Real.sqrt_nonneg (u 0 ^ 2 + u 1 ^ 2 + u 3 ^ 2)]
    have h2' : u 2 = 0 := by linarith
    have := sum_sq q
    rw [hρ'] at hρ
    nlinarith
  have hw : wrapped 1 u = ((u 2 + ρ) ^ 2) • flipThree u := by
    have hm : max 0 (-u 2) = 0 := max_eq_left (by linarith)
    ext i
    fin_cases i <;> simp [wrapped, flipThree, hm, ρ]
    all_goals ring
  refine direction_eq_of_smul (C.vec_ne_zero t x.2.1) (crush_ne_zero zero_le_one le_rfl
    (coe_ne_zero _)) (c := ‖wrapped 1 u‖⁻¹ * ((u 2 + ρ) ^ 2 *
      ‖C'.vec t' (push (C'.lab t') x')‖⁻¹)) ?_ ?_
  · have : 0 < ‖wrapped 1 u‖ :=
      norm_pos_iff.2 (wrapped_ne_zero zero_le_one le_rfl q)
    have := norm_pos_iff.2 hv
    positivity
  · show crush ((1 : I) : ℝ) (‖wrapped ((1 : I) : ℝ) u‖⁻¹ • wrapped ((1 : I) : ℝ) u) = _
    have hf : ∀ (c : ℝ) v, flipThree (c • v) = c • flipThree v := fun c v => by
      ext i; fin_cases i <;> simp [flipThree]
    rw [show ((1 : I) : ℝ) = 1 from rfl, crush_smul _ _ _ (inv_nonneg.2 (norm_nonneg _)), hw,
      crush_smul _ _ _ hA.le, hu]
    show _ • _ • crush 1 (flipThree (‖C'.vec t' (push (C'.lab t') x')‖⁻¹ • _)) = _
    rw [hf, crush_smul _ _ _ (inv_nonneg.2 (norm_nonneg _)), h, smul_smul, smul_smul, mul_assoc]

/-! ### The twist -/

/-- The height of the twist, which vanishes outside the last two tetrahedra of `exchanged` and
on their sides. -/
def twistHeight (u : Space) : ℝ := min (max (-u 3) 0) |u 2|

/-- The twisting of space. -/
def twistVec (s : ℝ) (u : Space) : Space :=
  !₂[u 0 + s * twistHeight u, u 1, u 2, u 3]

/-- Twistings add. -/
theorem twistVec_twistVec (r s : ℝ) (u : Space) :
    twistVec r (twistVec s u) = twistVec (r + s) u := by
  have h : twistHeight (twistVec s u) = twistHeight u := by simp [twistHeight, twistVec]
  ext i
  rw [twistVec, h]
  fin_cases i <;> simp [twistVec]; ring

/-- Twisting is positively homogeneous. -/
theorem twistVec_smul (s c : ℝ) (u : Space) (hc : 0 ≤ c) :
    twistVec s (c • u) = c • twistVec s u := by
  have h : twistHeight (c • u) = c * twistHeight u := by
    simp only [twistHeight, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_neg, max_zero_mul hc, abs_mul, abs_of_nonneg hc, mul_min_of_nonneg _ _ hc]
  ext i
  fin_cases i <;> simp [twistVec, h]; ring

/-- The twisting is continuous. -/
theorem continuous_twistVec (s : ℝ) : Continuous (twistVec s) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp [twistHeight] <;> fun_prop)

/-- A twisted point is not the origin. -/
theorem twistVec_ne_zero (s : ℝ) (p : Sphere) : twistVec s p ≠ 0 := fun h => by
  have := congrArg (twistVec (-s)) h
  rw [twistVec_twistVec, neg_add_cancel] at this
  refine coe_ne_zero p ?_
  ext i
  have := congrArg (fun v : Space => v i) this
  fin_cases i <;> simpa [twistVec, twistHeight] using this

/-- The twisting of the sphere by a given amount. -/
def twistMap (s : ℝ) (p : Sphere) : Sphere :=
  direction (twistVec s p) (twistVec_ne_zero s p)

/-- Opposite twistings undo each other. -/
theorem twistMap_twistMap {r s : ℝ} (h : r + s = 0) (p : Sphere) :
    twistMap r (twistMap s p) = p := by
  refine (direction_eq_of_smul (coe_ne_zero p) _
    (inv_pos.2 (norm_pos_iff.2 (twistVec_ne_zero s p))) ?_).trans (direction_coe p)
  show twistVec r (‖twistVec s p‖⁻¹ • twistVec s p) = _
  rw [twistVec_smul _ _ _ (inv_nonneg.2 (norm_nonneg _)), twistVec_twistVec, h,
    show twistVec 0 (p : Space) = p by ext i; fin_cases i <;> simp [twistVec]]

/-- The twist. -/
def twist : Sphere ≃ₜ Sphere where
  toFun := twistMap 1
  invFun := twistMap (-1)
  left_inv := twistMap_twistMap (neg_add_cancel _)
  right_inv := twistMap_twistMap (add_neg_cancel _)
  continuous_toFun := continuous_direction ((continuous_twistVec 1).comp continuous_subtype_val) _
  continuous_invFun :=
    continuous_direction ((continuous_twistVec (-1)).comp continuous_subtype_val) _

/-- The exchanged triangulation with its two kept tetrahedra twisted. -/
@[reducible] def twistedH : HTriangulation Sphere (twist '' exchanged.carrier exchangedPentagon) :=
  mapped exchangedH twist

/-! ### Other pentagons -/

/-- The pentagon `0 1 3 2 4` after the exchange. -/
def mirrorPentagon : Finset (Fin 5 × TetEdge) :=
  {(3, side2 0 1), (3, side2 1 3), (3, side2 2 3), (4, side2 2 3), (4, side2 1 3)}

/-- The five tetrahedra with the mirror image of the pentagon. -/
@[reducible] def exchangedMirrorH : HTriangulation Sphere (exchanged.carrier mirrorPentagon) :=
  SphereChart.hTri isKey_exchanged mirrorPentagon vec_single.2.2.2.1 (by decide +kernel)

/-- The pentagon `1 4 2 0 3` after the bubble. -/
def bubbledCrossing : Finset ((Bool × Bool) × TetEdge) :=
  {((false, false), side2 0 2), ((false, false), side2 0 3), ((false, false), side2 1 3),
    ((true, false), side2 0 3), ((true, false), side2 2 3)}

/-- The four tetrahedra after the bubble with the other pentagon. -/
@[reducible] def bubbledCrossedH : HTriangulation Sphere (bubbled.carrier bubbledCrossing) :=
  SphereChart.hTri isKey_bubbled bubbledCrossing vec_single.2.2.1 (by decide +kernel)

end SpineCalculus.MoveModels
