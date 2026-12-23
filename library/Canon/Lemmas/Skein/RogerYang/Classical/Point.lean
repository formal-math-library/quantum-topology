/-
Horocycle vectors of a decorated hyperbolic surface and the values of arcs and loops.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspVectors
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinateLink
import Canon.Lemmas.Teichmuller.Penner.LengthTrace
import Canon.Lemmas.Teichmuller.Penner.SignedLengthExists
import Canon.Lemmas.Teichmuller.Penner.SignedLengthUnique

/-!
# The vectors of a point of decorated Teichmüller space

A cusp coordinate `g` and a length `h` of a horocycle give the vector `g (1 / √h, 0)`, determined
up to sign by the cusp and the length. It carries the classical values of the skein algebra of
arcs and links: the lambda length of an arc is the absolute determinant of the vectors at the
two ends of a lift, the value of a loop is the absolute trace of its deck matrix, and minus the
shear around the cusp has the parameter `h` along the vector.

## Main definitions

* `Skein.RogerYang.Classical.cuspVec`.

## Main statements

* `Skein.RogerYang.Classical.cuspVec_eq_or_neg`: independence of the coordinate.
* `Skein.RogerYang.Classical.exp_signedLength_div_two`: the value of an arc.
* `Skein.RogerYang.Classical.two_cosh_lengthFunction`: the value of a loop.
* `Skein.RogerYang.Classical.mobVec_neg_cuspShear`: the parameter of a puncture.
-/

open Teichmuller UpperHalfPlane Filter Topology Set
open scoped MatrixGroups

noncomputable section

namespace Skein.RogerYang.Classical

/-- The vector of the horocycle of length `h` in the cusp coordinate `g`. -/
def cuspVec (g : SL(2, ℝ)) (h : ℝ) : ℝ × ℝ :=
  mobVec g ((√h)⁻¹, 0)

variable {g g' N : SL(2, ℝ)} {h : ℝ}

/-- The vector moves with the coordinate. -/
theorem cuspVec_mul (N g : SL(2, ℝ)) (h : ℝ) : cuspVec (N * g) h = mobVec N (cuspVec g h) :=
  mobVec_mul N g _

/-- The height for the vector, read in the coordinate. -/
theorem horoHeight_cuspVec (g : SL(2, ℝ)) (hh : 0 < h) (z : ℍ) :
    horoHeight z (cuspVec g h) = 1 / (h * (g⁻¹ • z).im) := by
  conv_lhs => rw [← smul_inv_smul g z]
  rw [cuspVec, horoHeight_smul_fst, inv_pow, Real.sq_sqrt hh.le, one_div, mul_inv, div_eq_mul_inv]

/-- The horocycle of a vector is the lifted horocycle. -/
theorem horoHeight_cuspVec_eq_one (g : SL(2, ℝ)) (hh : 0 < h) (z : ℍ) :
    horoHeight z (cuspVec g h) = 1 ↔ z ∈ liftedHorocycle g h := by
  have := (g⁻¹ • z).im_pos
  rw [horoHeight_cuspVec g hh, mem_liftedHorocycle_iff, div_eq_one_iff_eq (by positivity),
    eq_div_iff hh.ne', eq_comm, mul_comm]

/-- Going to the cusp of a coordinate is going into the horoballs of its vector. -/
theorem tendsto_cuspVec_iff (g : SL(2, ℝ)) (hh : 0 < h) {T : Type*} {l : Filter T} {β : T → ℍ} :
    Tendsto β l (comap (fun z => horoHeight z (cuspVec g h)) (𝓝 0)) ↔
      Tendsto (fun t => g⁻¹ • β t) l atImInfty := by
  rw [cuspVec, comap_horoHeight_mobVec g (inv_ne_zero (Real.sqrt_pos.2 hh).ne'),
    map_eq_comap_of_inverse (n := fun z : ℍ => g⁻¹ • z) (funext fun z => smul_inv_smul g z)
      (funext fun z => inv_smul_smul g z), tendsto_comap_iff]
  rfl

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {genus n : ℕ}

/-- A translate of a cusp coordinate by the group is a cusp coordinate at the same puncture. -/
theorem isCuspCoordinate_mul (hp : IsUniformization Δ p) (hN : N ∈ Δ) {q : Puncture ι}
    (hg : IsCuspCoordinate ι p q g) : IsCuspCoordinate ι p q (N * g) := by
  obtain ⟨h₀, h₁, h₂⟩ := hg
  simp only [IsCuspCoordinate, mul_smul, hp.apply_smul hN]
  exact ⟨h₀, h₁, h₂⟩

omit [TopologicalSpace S] in
/-- Two coordinates of one cusp give the same vector up to sign. -/
theorem cuspVec_eq_or_neg {q q' : Puncture ι} (hg : IsCuspCoordinate ι p q g)
    (hg' : IsCuspCoordinate ι p q' g')
    (e : map (fun z : ℍ => g • z) atImInfty = map (fun z : ℍ => g' • z) atImInfty) (h : ℝ) :
    cuspVec g h = cuspVec g' h ∨ cuspVec g h = -cuspVec g' h := by
  have hs : ∀ a : SL(2, ℝ), cuspVec a h = (√h)⁻¹ • mobVec a (1, 0) := fun a => by
    simp [cuspVec, mobVec, mul_comm]
  rcases mobVec_fst_eq_or_neg p e hg.2.1 hg'.2.1 hg.2.2 hg'.2.2 with e' | e'
  · exact Or.inl (by rw [hs, hs, e'])
  · exact Or.inr (by rw [hs, hs, e', smul_neg])

variable {x : DecoratedSpace ι} {hpA : IsFiniteAreaUniformization p}

/-- An arc whose lift runs between two cusps with independent vectors has twice the logarithm of
their determinant as a signed length. -/
theorem hasSignedLength_of_lift (hx : FiniteAreaSpace.mk p hpA = x.forget) {a : C(ℝ, S)}
    (ha : IsEmbedding a) {l : C(ℝ, ℍ)} (hl : ∀ t, p (l t) = a t) {q q' : Puncture ι}
    (hg : IsCuspCoordinate ι p q g) (hg' : IsCuspCoordinate ι p q' g')
    (h₀ : Tendsto (fun t => g⁻¹ • l t) atBot atImInfty)
    (h₁ : Tendsto (fun t => g'⁻¹ • l t) atTop atImInfty)
    (hne : vecDet (cuspVec g' (x.horocycleLength q')) (cuspVec g (x.horocycleLength q)) ≠ 0) :
    DecoratedSpace.HasSignedLength x (range a) (2 * Real.log
      |vecDet (cuspVec g' (x.horocycleLength q')) (cuspVec g (x.horocycleLength q))|) := by
  obtain ⟨γ, hγ, e₀, e₁, hb, ht⟩ := exists_geodesic_horoHeight hne
  have hq := (x.horocycleLength q).2
  have hq' := (x.horocycleLength q').2
  exact ⟨p, hpA, a, l, γ, g, g', q, q', hx, ha, rfl, hl, hg, hg', hγ, h₀, h₁,
    (tendsto_cuspVec_iff g hq).1 hb, (tendsto_cuspVec_iff g' hq').1 ht,
    (horoHeight_cuspVec_eq_one g hq _).1 e₀, (horoHeight_cuspVec_eq_one g' hq' _).1 e₁⟩

/-- **The value of an arc.** Its lambda length is the absolute determinant of the vectors at the
ends of a lift. -/
theorem exp_signedLength_div_two (hι : Surface.IsPuncturedSurface ι genus n)
    (hx : FiniteAreaSpace.mk p hpA = x.forget) {a : C(ℝ, S)} (ha : IsEmbedding a)
    {l : C(ℝ, ℍ)} (hl : ∀ t, p (l t) = a t) {q q' : Puncture ι}
    (hg : IsCuspCoordinate ι p q g) (hg' : IsCuspCoordinate ι p q' g')
    (h₀ : Tendsto (fun t => g⁻¹ • l t) atBot atImInfty)
    (h₁ : Tendsto (fun t => g'⁻¹ • l t) atTop atImInfty)
    (hne : vecDet (cuspVec g (x.horocycleLength q)) (cuspVec g' (x.horocycleLength q')) ≠ 0) :
    Real.exp (DecoratedSpace.signedLength x (range a) / 2) =
      |vecDet (cuspVec g (x.horocycleLength q)) (cuspVec g' (x.horocycleLength q'))| := by
  rw [vecDet_swap, abs_neg]
  rw [vecDet_swap, neg_ne_zero] at hne
  rw [(hasSignedLength_of_lift hx ha hl hg hg' h₀ h₁ hne).signedLength_eq hι,
    mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.2 hne)]

omit [TopologicalSpace Sbar] in
/-- **The value of a loop.** Twice the hyperbolic cosine of half the length is the absolute trace
of the matrix that moves a lift forward, or `2` when this trace is smaller. -/
theorem two_cosh_lengthFunction [T2Space S] (hp : IsUniformization Δ p)
    (hx : FiniteAreaSpace.mk p hpA = x.forget) {c : C(Circle, S)} {l : C(ℝ, ℍ)}
    (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) {M : SL(2, ℝ)} (hM : M ∈ Δ)
    (h : M • l 0 = l 1) :
    2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) =
      max 2 |M 0 0 + M 1 1| := by
  rw [← hx, FiniteAreaSpace.lengthFunction_mk hp hpA hl hM h,
    mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arcosh (le_max_left _ _),
    mul_max_of_nonneg _ _ zero_le_two, mul_one, mul_div_cancel₀ _ two_ne_zero]

/-- **The parameter of a puncture.** Minus the backward shear around the cusp is minus the
identity plus the shear of parameter `h` along the vector. -/
theorem mobVec_neg_cuspShear (g : SL(2, ℝ)) (hh : 0 < h) (v : ℝ × ℝ) :
    mobVec (-(g * trans (-1) * g⁻¹)) v =
      -v + (h * vecDet (cuspVec g h) v) • cuspVec g h := by
  have hv : v = mobVec g (mobVec g⁻¹ v) := by rw [← mobVec_mul, mul_inv_cancel, mobVec_one]
  generalize mobVec g⁻¹ v = w at hv
  subst hv
  have hs : (√h)⁻¹ * (√h)⁻¹ * h = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hh.le, inv_mul_cancel₀ hh.ne']
  have hneg : ∀ (A : SL(2, ℝ)) (u : ℝ × ℝ), mobVec (-A) u = -mobVec A u := fun A u => by
    simp only [mobVec, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Prod.neg_mk,
      Prod.mk.injEq]
    constructor <;> ring
  rw [hneg, ← mobVec_mul, inv_mul_cancel_right, mobVec_mul, cuspVec, vecDet_mobVec]
  simp only [mobVec, vecDet, trans_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.smul_mk, smul_eq_mul, Prod.neg_mk,
    Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · linear_combination (-(g 0 0 * w.2)) * hs
  · linear_combination (-(g 1 0 * w.2)) * hs

end Skein.RogerYang.Classical

end
