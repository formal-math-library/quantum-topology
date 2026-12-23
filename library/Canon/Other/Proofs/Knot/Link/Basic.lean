import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth links in Euclidean three-space

A link with `n ≥ 0` components is given by `n` smooth regular closed curves with disjoint simple
images, each written as a map `ℝ → ℝ³` of period one. Ambient isotopy allows the components
to be renumbered and each one to be reparametrised preserving its direction.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A parametrised smooth link in `ℝ³`: finitely many (possibly no) closed curves of period one,
each smooth with nowhere vanishing velocity, injective modulo the period and pairwise disjoint.

-/
structure Link where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The components, as periodic curves. -/
  curve : Fin numComponents → ℝ → EuclideanSpace ℝ (Fin 3)
  smooth : ∀ i, ContDiff ℝ ∞ (curve i)
  periodic : ∀ i, Function.Periodic (curve i) 1
  deriv_ne_zero : ∀ i t, deriv (curve i) t ≠ 0
  eq_imp : ∀ i j s t, curve i s = curve j t → i = j ∧ ∃ k : ℤ, t = s + k

namespace Link

/-- The subset of `ℝ³` covered by a link. -/
def image (L : Link) : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, Set.range (L.curve i)

/-- A knot is a link with exactly one component.
-/
def IsKnot (L : Link) : Prop := L.numComponents = 1

/-- The complement of a link in `ℝ³`.

-/
def complement (L : Link) : Set (EuclideanSpace ℝ (Fin 3)) := L.imageᶜ

end Link

/-- A direction-preserving diffeomorphism of the circle `ℝ/ℤ`, lifted to the line.

-/
structure CircleReparam where
  /-- The lift. -/
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ t, 0 < deriv toFun t
  map_add_one : ∀ t, toFun (t + 1) = toFun t + 1

namespace CircleReparam

/-- The identity reparametrisation. -/
protected def id : CircleReparam where
  toFun t := t
  smooth := contDiff_id
  deriv_pos t := by simp
  map_add_one _ := rfl

lemma differentiable (h : CircleReparam) : Differentiable ℝ h.toFun :=
  h.smooth.differentiable (by simp)

lemma strictMono (h : CircleReparam) : StrictMono h.toFun := strictMono_of_deriv_pos h.deriv_pos

lemma map_add_int (h : CircleReparam) (t : ℝ) (k : ℤ) : h.toFun (t + k) = h.toFun t + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => push_cast at ih ⊢; rw [← add_assoc, h.map_add_one, ih, add_assoc]
  | pred n ih =>
    push_cast at ih ⊢
    have := h.map_add_one (t + (-(n : ℝ) - 1))
    rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, ih] at this
    linarith

lemma surjective (h : CircleReparam) : Function.Surjective h.toFun := by
  intro y
  have e₀ := h.map_add_int 0 (⌊y - h.toFun 0⌋)
  have e₁ := h.map_add_int 0 (⌊y - h.toFun 0⌋ + 1)
  have hy₀ := Int.floor_le (y - h.toFun 0)
  have hy₁ := Int.lt_floor_add_one (y - h.toFun 0)
  push_cast at e₁
  have hle : ((⌊y - h.toFun 0⌋ : ℤ) : ℝ) ≤ (⌊y - h.toFun 0⌋ : ℝ) + 1 := by linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle h.smooth.continuous.continuousOn
    (show y ∈ Set.Icc (h.toFun ⌊y - h.toFun 0⌋) (h.toFun ((⌊y - h.toFun 0⌋ : ℝ) + 1)) by
      rw [zero_add] at e₀ e₁
      constructor <;> linarith)
  exact ⟨x, hx⟩

/-- The composite of two reparametrisations. -/
def trans (g h : CircleReparam) : CircleReparam where
  toFun := h.toFun ∘ g.toFun
  smooth := h.smooth.comp g.smooth
  deriv_pos t := by
    rw [deriv_comp t (h.differentiable _) (g.differentiable _)]
    exact mul_pos (h.deriv_pos _) (g.deriv_pos _)
  map_add_one t := by simp [Function.comp, g.map_add_one, h.map_add_one]

/-- The lift as an order isomorphism of the line. -/
def toOrderIso (h : CircleReparam) : ℝ ≃o ℝ :=
  h.strictMono.orderIsoOfSurjective h.toFun h.surjective

lemma toFun_symm (h : CircleReparam) (y : ℝ) : h.toFun (h.toOrderIso.symm y) = y :=
  h.toOrderIso.apply_symm_apply y

lemma contDiff_symm (h : CircleReparam) : ContDiff ℝ ∞ h.toOrderIso.symm := by
  refine h.toOrderIso.toHomeomorph.contDiff_symm_deriv (f' := deriv h.toFun)
    (fun t => (h.deriv_pos t).ne') (fun t => ?_) h.smooth
  exact (h.differentiable t).hasDerivAt

/-- The inverse reparametrisation. -/
def symm (h : CircleReparam) : CircleReparam where
  toFun := h.toOrderIso.symm
  smooth := h.contDiff_symm
  deriv_pos t := by
    have hd : Differentiable ℝ h.toOrderIso.symm := h.contDiff_symm.differentiable (by simp)
    have hcomp : deriv (h.toFun ∘ h.toOrderIso.symm) t = 1 := by
      rw [show h.toFun ∘ h.toOrderIso.symm = id from funext h.toFun_symm]
      simp
    rw [deriv_comp t (h.differentiable _) (hd t)] at hcomp
    have hp := h.deriv_pos (h.toOrderIso.symm t)
    by_contra hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp hn)]
  map_add_one t := h.strictMono.injective <| by
    rw [h.map_add_one, h.toFun_symm, h.toFun_symm]

end CircleReparam

/-- An ambient isotopy of `ℝ³`: a smooth family of diffeomorphisms starting at the identity,
with the inverse family also smooth.

-/
structure AmbientIsotopy where
  /-- The family. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The family of inverses. -/
  invFun : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  smooth : ContDiff ℝ ∞ (Function.uncurry toFun)
  smooth_inv : ContDiff ℝ ∞ (Function.uncurry invFun)
  left_inv : ∀ t x, invFun t (toFun t x) = x
  right_inv : ∀ t x, toFun t (invFun t x) = x
  map_zero : ∀ x, toFun 0 x = x

namespace AmbientIsotopy

/-- The constant isotopy. -/
protected def refl : AmbientIsotopy where
  toFun _ x := x
  invFun _ x := x
  smooth := contDiff_snd
  smooth_inv := contDiff_snd
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  map_zero _ := rfl

/-- The inverse isotopy. -/
def symm (ψ : AmbientIsotopy) : AmbientIsotopy where
  toFun := ψ.invFun
  invFun := ψ.toFun
  smooth := ψ.smooth_inv
  smooth_inv := ψ.smooth
  left_inv := ψ.right_inv
  right_inv := ψ.left_inv
  map_zero x := by simpa [ψ.map_zero] using ψ.left_inv 0 x

/-- The pointwise composite of two isotopies. -/
def trans (φ ψ : AmbientIsotopy) : AmbientIsotopy where
  toFun t x := ψ.toFun t (φ.toFun t x)
  invFun t x := φ.invFun t (ψ.invFun t x)
  smooth := ψ.smooth.comp (contDiff_fst.prodMk φ.smooth)
  smooth_inv := φ.smooth_inv.comp (contDiff_fst.prodMk ψ.smooth_inv)
  left_inv t x := by simp [ψ.left_inv, φ.left_inv]
  right_inv t x := by simp [φ.right_inv, ψ.right_inv]
  map_zero x := by simp [φ.map_zero, ψ.map_zero]

end AmbientIsotopy

namespace Link

/-- Ambient isotopy of oriented links with unnumbered components: an ambient isotopy carries
one link onto the other, respecting the direction of every component.

-/
def IsIsotopic (L L' : Link) : Prop :=
  ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
    (h : Fin L.numComponents → CircleReparam),
    ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((h i).toFun t)

lemma isIsotopic_refl (L : Link) : L.IsIsotopic L :=
  ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl⟩

lemma IsIsotopic.symm {L L' : Link} (hL : L.IsIsotopic L') : L'.IsIsotopic L := by
  obtain ⟨e, ψ, h, H⟩ := hL
  refine ⟨e.symm, ψ.symm, fun j => (h (e.symm j)).symm, fun j t => ?_⟩
  have := H (e.symm j) (((h (e.symm j)).symm).toFun t)
  rw [Equiv.apply_symm_apply, show (h (e.symm j)).toFun ((h (e.symm j)).symm.toFun t) = t from
    (h (e.symm j)).toFun_symm t] at this
  rw [← this]
  exact ψ.left_inv 1 _

lemma IsIsotopic.trans {L L' L'' : Link} (h₁ : L.IsIsotopic L') (h₂ : L'.IsIsotopic L'') :
    L.IsIsotopic L'' := by
  obtain ⟨e, φ, g, G⟩ := h₁
  obtain ⟨e', ψ, h, H⟩ := h₂
  refine ⟨e.trans e', φ.trans ψ, fun i => (g i).trans (h (e i)), fun i t => ?_⟩
  show ψ.toFun 1 (φ.toFun 1 (L.curve i t)) = _
  rw [G, H]
  rfl

/-- Isotopy as a setoid on links. -/
def isotopySetoid : Setoid Link :=
  ⟨IsIsotopic, isIsotopic_refl, IsIsotopic.symm, IsIsotopic.trans⟩

/-- The link obtained by reversing the components singled out by `r`.
-/
def reverseComponents (L : Link) (r : Fin L.numComponents → Bool) : Link where
  numComponents := L.numComponents
  curve i t := if r i then L.curve i (-t) else L.curve i t
  smooth i := by
    cases r i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact L.smooth i
    · exact (L.smooth i).comp contDiff_neg
  periodic i t := by
    cases r i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact L.periodic i t
    · rw [neg_add, ← sub_eq_add_neg]; exact (L.periodic i).sub_eq (-t)
  deriv_ne_zero i t := by
    cases r i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact L.deriv_ne_zero i t
    · rw [deriv_comp_neg]; simpa using L.deriv_ne_zero i (-t)
  eq_imp i j s t hst := by
    obtain ⟨hij, k, hk⟩ := L.eq_imp i j (if r i then -s else s) (if r j then -t else t) (by
      simpa [apply_ite] using hst)
    subst hij
    refine ⟨rfl, ?_⟩
    cases hr : r i <;> simp [hr] at hk
    · exact ⟨k, hk⟩
    · exact ⟨-k, by push_cast; linarith⟩

/-- The reverse of an oriented link: every component is run backwards.
-/
def reverse (L : Link) : Link := L.reverseComponents fun _ => true

/-- Ambient isotopy of unoriented links: the links become isotopic as oriented links once some
components are reversed.
-/
def IsIsotopicUnoriented (L L' : Link) : Prop :=
  ∃ r : Fin L.numComponents → Bool, (L.reverseComponents r).IsIsotopic L'

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of space. -/
def zReflection (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, -p 2]

lemma zReflection_zReflection (p : EuclideanSpace ℝ (Fin 3)) :
    zReflection (zReflection p) = p := by
  ext i; fin_cases i <;> simp [zReflection]

lemma zReflection_eq_linear :
    ∃ f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), ⇑f = zReflection := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := zReflection, map_add' := ?_, map_smul' := ?_ }, rfl⟩
  · intro p q; ext i; fin_cases i <;> simp [zReflection]; ring
  · intro c p; ext i; fin_cases i <;> simp [zReflection]

/-- The mirror image of a link, by reflection in the horizontal plane `z = 0`.

-/
def mirror (L : Link) : Link where
  numComponents := L.numComponents
  curve i t := zReflection (L.curve i t)
  smooth i := by
    obtain ⟨f, hf⟩ := zReflection_eq_linear
    rw [← hf]; exact f.contDiff.comp (L.smooth i)
  periodic i t := congrArg zReflection (L.periodic i t)
  deriv_ne_zero i t := by
    obtain ⟨f, hf⟩ := zReflection_eq_linear
    have hd := ((L.smooth i).differentiable (by simp) t).hasDerivAt
    have h2 : deriv (fun u => zReflection (L.curve i u)) t = f (deriv (L.curve i) t) := by
      rw [← hf]; exact (f.hasFDerivAt.comp_hasDerivAt t hd).deriv
    rw [h2]
    intro h0
    refine L.deriv_ne_zero i t ?_
    have h1 := congrArg zReflection h0
    rw [hf, zReflection_zReflection] at h1
    rw [h1]; ext j; fin_cases j <;> simp [zReflection]
  eq_imp i j s t hst := L.eq_imp i j s t <| by
    simpa [zReflection_zReflection] using congrArg zReflection hst

/-- The circle of unit radius centred at `(3m, 0, 0)` in the horizontal plane, run once
anticlockwise as the parameter increases by one. -/
def unitCircleAt (m : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 * m + Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]

/-- The standard unlink of `n` components: unit circles in the horizontal plane with centres
three units apart.
-/
def unlink (n : ℕ) : Link where
  numComponents := n
  curve i := unitCircleAt (i : ℝ)
  smooth i := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [unitCircleAt] <;> fun_prop
  periodic i t := by
    ext j; fin_cases j <;> simp [unitCircleAt, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  deriv_ne_zero i t := by
    have hs : DifferentiableAt ℝ (unitCircleAt (i : ℝ)) t :=
      (show ContDiff ℝ 1 (unitCircleAt (i : ℝ)) from contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp [unitCircleAt] <;> fun_prop).differentiable one_ne_zero t
    have hc : ∀ j : Fin 3, (deriv (unitCircleAt (i : ℝ)) t) j =
        deriv (fun u => unitCircleAt (i : ℝ) u j) t := fun j =>
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt).deriv.symm
    have ha : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    intro h0
    have e1 := hc 0
    have e2 := hc 1
    simp [unitCircleAt, h0, (ha.cos.const_add (3 * (i : ℝ))).deriv, ha.sin.deriv] at e1 e2
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp_all
  eq_imp i j s t hst := by
    have h0 : 3 * (i : ℝ) + Real.cos (2 * Real.pi * s) = 3 * (j : ℝ) + Real.cos (2 * Real.pi * t) :=
      by simpa [unitCircleAt] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hst
    have h1 : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
      simpa [unitCircleAt] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hst
    have hij : i = j := by
      have b1 := Real.abs_cos_le_one (2 * Real.pi * s)
      have b2 := Real.abs_cos_le_one (2 * Real.pi * t)
      rw [abs_le] at b1 b2
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith
      · exact Fin.ext h
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith
    subst hij
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj (by linarith) h1 :
        ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * t : ℝ) : Real.Angle))
    refine ⟨-k, ?_⟩
    push_cast
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    linear_combination -hk

/-- An unknot: a knot isotopic, up to direction, to a round circle in a plane.
-/
def IsUnknot (L : Link) : Prop := L.IsIsotopicUnoriented (unlink 1)

/-- A trivial link: one isotopic, up to direction, to a standard unlink.
-/
def IsUnlink (L : Link) : Prop := L.IsIsotopicUnoriented (unlink L.numComponents)

/-- A split link: after an isotopy, some but not all components lie strictly on one side of a
plane and the others strictly on the other side.

-/
def IsSplit (L : Link) : Prop :=
  ∃ L' : Link, L.IsIsotopic L' ∧ ∃ r : Fin L'.numComponents → Bool,
    (∃ i, r i = true) ∧ (∃ i, r i = false) ∧
      ∀ i t, if r i then (L'.curve i t) 0 < 0 else 0 < (L'.curve i t) 0

end Link

/-- A parametrised knot: one smoothly embedded circle in `ℝ³`, that is, a link with one component.
It represents an oriented knot, directed by increasing parameter.

-/
def Knot : Type := {L : Link // L.IsKnot}

/-- The set of oriented link types: links up to ambient isotopy.
-/
def LinkType : Type := Quotient Link.isotopySetoid

end Canon
