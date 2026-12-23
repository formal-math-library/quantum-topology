/-
Poincaré's homotopy on the components of a field that form de Rham complexes of the plane.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotAlgebra
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.RefinedNotions.LocalConstancy.RadialMean

/-!
# Poincaré's homotopy for fields on the plane

Some components of the fields of a theory on `ℝ²` may be the coefficients of differential forms,
with the exterior derivative as linear operator.  Poincaré's homotopy about a point `a`, multiplied
by a cut-off function, is then a proper map of fields of degree `-1`, and near a given compact set
the commutator with the operator is the identity minus the map that keeps of the forms the value of
the functions at `a`.

## Main definitions

* `BVTheory.IsExteriorOn`: operators that are the exterior derivative on some components.
* `BVTheory.constantPart`: the value at a point of the functions among the forms.

## Main results

* `BVTheory.IsExteriorOn.exists_homotopy`: Poincaré's homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BVTheory

section RadialOp

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The `c`-th component of a field, averaged over the segments from `a` and multiplied by a
function, as component `b`. -/
def radialOp (E : FieldBundle n (EuclideanSpace ℝ (Fin n))) (j : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (b c : Fin E.size) : FieldOp E :=
  fun u x => Pi.single b (w x * radialMean j a (fun y => u y c) x)

/-- The union of the segments from `a` to the points of a set. -/
def segments (a : EuclideanSpace ℝ (Fin n)) (C : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun q : ℝ × EuclideanSpace ℝ (Fin n) => a + q.1 • (q.2 - a)) '' (Icc 0 1 ×ˢ C)

theorem isCompact_segments {a : EuclideanSpace ℝ (Fin n)} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsCompact C) : IsCompact (segments a C) :=
  (isCompact_Icc.prod hC).image (by fun_prop)

theorem segments_subset {a : EuclideanSpace ℝ (Fin n)} {C U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : Convex ℝ U) (ha : a ∈ U) (hCU : C ⊆ U) : segments a C ⊆ U := by
  rintro _ ⟨⟨τ, x⟩, ⟨hτ, hx⟩, rfl⟩
  exact hU.add_smul_sub_mem ha (hCU hx) hτ

variable {j : ℕ} {a : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n) → ℝ}
  {b c : Fin E.size}

/-- The value vanishes where the argument is zero on the segment. -/
theorem radialOp_eq_zero {u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (h : ∀ y ∈ segments a C, u =ᶠ[𝓝 y] 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) : radialOp E j a w b c u x = 0 := by
  rw [radialOp, radialMean_eq_zero, mul_zero, Pi.single_zero]
  intro τ hτ
  simp [(h _ ⟨(τ, x), ⟨hτ, hx⟩, rfl⟩).eq_of_nhds]

/-- The averages over segments form a proper map of fields. -/
theorem isProperFieldMap_radialOp (hE : ∀ x, E.proj x = 1) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) : IsProperFieldMap (radialOp E j a w b c) := by
  have hP : ∀ u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ, E.projectField u = u := fun u =>
    funext fun x => by rw [FieldBundle.projectField, hE, Matrix.one_mulVec]
  have hcont : ∀ u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Continuous fun y => u y c := fun u hu =>
    (continuous_apply c).comp hu.continuous
  refine ⟨fun u v hu hv => funext fun x => ?_, fun r u _ => funext fun x => ?_, fun m Φ hΦ => ?_,
    fun u _ => by rw [hP], fun u _ => hP _,
    fun C hC => ⟨segments a C, isCompact_segments hC, fun u _ h0 x hx => radialOp_eq_zero h0 hx⟩,
    fun C _ => ⟨tsupport w, hwc, fun u _ _ x hx => ?_⟩⟩
  · simp only [radialOp, Pi.add_apply, radialMean_add j a (hcont u hu) (hcont v hv), mul_add,
      Pi.single_add]
  · simp only [radialOp, Pi.smul_apply, smul_eq_mul, radialMean_const_mul, mul_left_comm _ r]
    rw [← smul_eq_mul, Pi.single_smul]
  · have hs : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        Φ q.1 q.2 := contMDiff_iff_contDiff.1 (hΦ.comp
          (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
    have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        w q.2 * radialMean j a (fun y => Φ q.1 y c) q.2 :=
      (hw.comp contDiff_snd).mul (contDiff_radialMean j a (Φ := fun p y => Φ p y c)
        (contDiff_pi.1 hs c))
    exact ((LinearMap.single ℝ (fun _ => ℝ) b).toContinuousLinearMap.contDiff.comp
      h1).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  · rw [radialOp, image_eq_zero_of_notMem_tsupport hx, zero_mul, Pi.single_zero]

/-- The degree of the averages is that of the letters. -/
theorem isHomogeneousFieldMap_radialOp {d : ℤ} (h : E.degree c + d = E.degree b) :
    IsHomogeneousFieldMap d (radialOp E j a w b c) := by
  intro u _ b' x h0
  rcases eq_or_ne b' b with rfl | hb
  · rw [radialOp, radialMean_eq_zero j a fun τ _ => h0 _ c h, mul_zero, Pi.single_zero,
      Pi.zero_apply]
  · rw [radialOp, Pi.single_eq_of_ne hb]

/-- Over a compact subset of a convex set with the point `a` the averages depend on the argument
near a compact subset of it. -/
theorem keepsCompactsIn_radialOp {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (ha : a ∈ U) : KeepsCompactsIn (radialOp E j a w b c) U := fun C hCU hC =>
  ⟨segments a C, segments_subset hU ha hCU, isCompact_segments hC,
    fun _ _ h0 _ hx => radialOp_eq_zero h0 hx⟩

end RadialOp

/-- A map of fields that depends near compact sets only keeps this property in a sum. -/
theorem KeepsCompactsIn.add {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {A B : FieldOp E} {U : Set M}
    (hA : KeepsCompactsIn A U) (hB : KeepsCompactsIn B U) : KeepsCompactsIn (A + B) U :=
  fun C hCU hC => by
  obtain ⟨C₁, h₁, hc₁, e₁⟩ := hA C hCU hC
  obtain ⟨C₂, h₂, hc₂, e₂⟩ := hB C hCU hC
  refine ⟨C₁ ∪ C₂, union_subset h₁ h₂, hc₁.union hc₂, fun u hu h0 x hx => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, e₁ u hu (fun y hy => h0 y (.inl hy)) x hx,
    e₂ u hu (fun y hy => h0 y (.inr hy)) x hx, add_zero]

variable {E : FieldBundle 2 (EuclideanSpace ℝ (Fin 2))}

/-- On the components `g i 0, …, g i 3` the operator `Q` is the exterior derivative of the
coefficients of `1`, `dx`, `dy` and `dx ∧ dy`, and the other components of its values do not depend
on these. -/
structure IsExteriorOn (Q : FieldOp E) (g : Fin 2 → Fin 4 → Fin E.size) : Prop where
  /-- The components are different. -/
  injective : Injective (uncurry g)
  /-- The degree of a coefficient is that of the form less one. -/
  degree_eq : ∀ i k, E.degree (g i k) = ![-1, 0, 0, 1] k
  /-- No function is a derivative. -/
  apply_zero : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, ContDiff ℝ ∞ u → ∀ x i,
    Q u x (g i 0) = 0
  /-- The first partial derivative of a function. -/
  apply_one : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, ContDiff ℝ ∞ u → ∀ x i,
    Q u x (g i 1) = fderiv ℝ (fun y => u y (g i 0)) x (EuclideanSpace.single 0 1)
  /-- The second partial derivative of a function. -/
  apply_two : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, ContDiff ℝ ∞ u → ∀ x i,
    Q u x (g i 2) = fderiv ℝ (fun y => u y (g i 0)) x (EuclideanSpace.single 1 1)
  /-- The derivative of a one-form. -/
  apply_three : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, ContDiff ℝ ∞ u → ∀ x i,
    Q u x (g i 3) = fderiv ℝ (fun y => u y (g i 2)) x (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun y => u y (g i 1)) x (EuclideanSpace.single 1 1)
  /-- The other components do not see the forms. -/
  apply_other : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, ContDiff ℝ ∞ u →
    (∀ x, ∀ b ∉ range (uncurry g), u x b = 0) → ∀ x, ∀ b ∉ range (uncurry g), Q u x b = 0

open scoped Classical in
/-- Of the forms the values of the functions at `a`, and the other components as they are. -/
def constantPart (g : Fin 2 → Fin 4 → Fin E.size) (a : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ) : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ :=
  fun x b => if b ∈ range fun i => g i 0 then u a b else if b ∈ range (uncurry g) then 0 else u x b

/-- Poincaré's homotopy about `a` for the forms with coefficients `g 0, …, g 3`, multiplied by a
function. -/
def poincareOp (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (a : EuclideanSpace ℝ (Fin 2))
    (g : Fin 4 → Fin E.size) : FieldOp E :=
  radialOp E 0 a (fun x => χ x * (x - a) 0) (g 0) (g 1) +
    radialOp E 0 a (fun x => χ x * (x - a) 1) (g 0) (g 2) +
    radialOp E 1 a (fun x => χ x * -(x - a) 1) (g 1) (g 3) +
    radialOp E 1 a (fun x => χ x * (x - a) 0) (g 2) (g 3)

namespace IsExteriorOn

variable {Q : FieldOp E} {g : Fin 2 → Fin 4 → Fin E.size} {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
  {a : EuclideanSpace ℝ (Fin 2)}

/-- Two components are equal only if their numbers are. -/
theorem eq_iff (h : IsExteriorOn Q g) (i i' : Fin 2) (k k' : Fin 4) :
    g i k = g i' k' ↔ i = i' ∧ k = k' :=
  ⟨fun e => Prod.mk.inj (h.injective (a₁ := (i, k)) (a₂ := (i', k')) e), by rintro ⟨rfl, rfl⟩; rfl⟩

/-- The homotopy for all forms. -/
abbrev homotopy (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (a : EuclideanSpace ℝ (Fin 2))
    (g : Fin 2 → Fin 4 → Fin E.size) : FieldOp E :=
  poincareOp χ a (g 0) + poincareOp χ a (g 1)

theorem homotopy_zero (h : IsExteriorOn Q g) (u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    homotopy χ a g u x (g i 0) = χ x * ((x - a) 0 * radialMean 0 a (fun y => u y (g i 1)) x +
      (x - a) 1 * radialMean 0 a (fun y => u y (g i 2)) x) := by
  fin_cases i <;> simp [homotopy, poincareOp, radialOp, h.eq_iff] <;> ring

theorem homotopy_one (h : IsExteriorOn Q g) (u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    homotopy χ a g u x (g i 1) = χ x * -((x - a) 1 * radialMean 1 a (fun y => u y (g i 3)) x) := by
  fin_cases i <;> simp [homotopy, poincareOp, radialOp, h.eq_iff] <;> ring

theorem homotopy_two (h : IsExteriorOn Q g) (u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    homotopy χ a g u x (g i 2) = χ x * ((x - a) 0 * radialMean 1 a (fun y => u y (g i 3)) x) := by
  fin_cases i <;> simp [homotopy, poincareOp, radialOp, h.eq_iff] <;> ring

theorem homotopy_three (h : IsExteriorOn Q g) (u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : homotopy χ a g u x (g i 3) = 0 := by
  fin_cases i <;> simp [homotopy, poincareOp, radialOp, h.eq_iff]

theorem homotopy_other (u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) {b : Fin E.size} (hb : b ∉ range (uncurry g)) :
    homotopy χ a g u x b = 0 := by
  have hne : ∀ i k, b ≠ g i k := fun i k e => hb ⟨(i, k), e.symm⟩
  simp [homotopy, poincareOp, radialOp, hne]

/-- The derivative of the product with a coordinate. -/
theorem fderiv_coord_mul {R : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hR : DifferentiableAt ℝ R x) (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y => (y - a) i * R y) x v = (x - a) i * fderiv ℝ R x v + v i * R x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => (y - a) i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by
    simpa using ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := x)).sub_const (a i)
  have h2 : HasFDerivAt (fun y => (y - a) i * R y) _ x := h1.mul hR.hasFDerivAt
  rw [h2.fderiv]
  simp [mul_comm]

/-- The mean of the radial derivative through the partial derivatives. -/
theorem radialMean_fderiv (j : ℕ) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialMean j a (fun y => fderiv ℝ f y (x - a)) x =
      (x - a) 0 * radialMean j a (fun y => fderiv ℝ f y (EuclideanSpace.single 0 1)) x +
        (x - a) 1 * radialMean j a (fun y => fderiv ℝ f y (EuclideanSpace.single 1 1)) x := by
  have hc : ∀ v, Continuous fun y => fderiv ℝ f y v := fun v =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [← radialMean_const_mul, ← radialMean_const_mul,
    ← radialMean_add j a ((hc _).const_mul _) ((hc _).const_mul _)]
  congr 1
  funext y
  have e : x - a = (x - a) 0 • EuclideanSpace.single 0 (1 : ℝ) +
      (x - a) 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [e]
  simp

/-- The homotopy is a proper map of fields. -/
theorem isProperFieldMap_homotopy (hE : ∀ x, E.proj x = 1) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) : IsProperFieldMap (homotopy χ a g) := by
  have hcoord : ∀ i : Fin 2, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => (x - a) i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hp : ∀ (j : ℕ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) (b c : Fin E.size), ContDiff ℝ ∞ w →
      IsProperFieldMap (radialOp E j a (fun x => χ x * w x) b c) := fun j w b c hw =>
    isProperFieldMap_radialOp hE (hχ.mul hw) (hχc.mul_right (f' := w))
  have hg : ∀ g : Fin 4 → Fin E.size, IsProperFieldMap (poincareOp χ a g) := fun g =>
    (((hp 0 _ _ _ (hcoord 0)).add (hp 0 _ _ _ (hcoord 1))).add (hp 1 _ _ _ (hcoord 1).neg)).add
      (hp 1 _ _ _ (hcoord 0))
  exact (hg _).add (hg _)

/-- **Poincaré's homotopy.**  Where the function `χ` is one, the identity minus the commutator of
the operator with the homotopy is the constant part. -/
theorem homotopyRemainder_homotopy (h : IsExteriorOn Q g) (hQ : IsFieldOperator 1 Q)
    (hE : ∀ x, E.proj x = 1) {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχV : ∀ x ∈ V, χ x = 1)
    {u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ}
    (hu : ContDiff ℝ ∞ u) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ V) :
    homotopyRemainder Q (homotopy χ a g) u x = constantPart g a u x := by
  have hP : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, E.projectField u = u := fun u =>
    funext fun x => by rw [FieldBundle.projectField, hE, Matrix.one_mulVec]
  have hQu : ContDiff ℝ ∞ (Q u) :=
    contMDiff_iff_contDiff.1 (hQ.isProperFieldMap.contMDiff_apply hu.contMDiff)
  have hHu : ContDiff ℝ ∞ (homotopy χ a g u) :=
    contMDiff_iff_contDiff.1 ((isProperFieldMap_homotopy hE hχ hχc).contMDiff_apply hu.contMDiff)
  have hc : ∀ b, ContDiff ℝ ∞ fun y => u y b := fun b => contDiff_pi.1 hu b
  have hR : ∀ j b, ContDiff ℝ ∞ (radialMean j a fun y => u y b) := fun j b =>
    contDiff_radialMean' j a (hc b)
  have hRd : ∀ j b, DifferentiableAt ℝ (radialMean j a fun y => u y b) x := fun j b =>
    ((hR j b).differentiable (by simp)).differentiableAt
  have hd : ∀ {f f' : EuclideanSpace ℝ (Fin 2) → ℝ}, (∀ y, f y = χ y * f' y) →
      fderiv ℝ f x = fderiv ℝ f' x := fun {f f'} e => Filter.EventuallyEq.fderiv_eq (by
    filter_upwards [hV.mem_nhds hx] with y hy
    rw [e, hχV y hy, one_mul])
  have hx1 := hχV x hx
  funext b
  have e : homotopyRemainder Q (homotopy χ a g) u x b =
      u x b - Q (homotopy χ a g u) x b - homotopy χ a g (Q u) x b := by
    simp only [homotopyRemainder, hP, Pi.sub_apply]
  rw [e]
  have hcd : ∀ b v, Continuous fun y => fderiv ℝ (fun y => u y b) y v := fun b v =>
    ((hc b).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcm : ∀ i j b, DifferentiableAt ℝ
      (fun y => (y - a) i * radialMean j a (fun y => u y b) y) x := fun i j b =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp x
      (differentiableAt_id.sub_const a)).mul (hRd j b)
  by_cases hb : b ∈ range (uncurry g)
  · obtain ⟨⟨i, k⟩, rfl⟩ := hb
    have hrange : ∀ k, g i k ∈ range (uncurry g) := fun k => ⟨(i, k), rfl⟩
    have hmem : ∀ k, g i k ∈ (range fun i => g i 0) ↔ k = 0 := fun k => by
      simp [h.eq_iff, eq_comm]
    simp only [uncurry_apply_pair, constantPart, hmem, hrange, if_true]
    fin_cases k
    · have e0 := radialMean_zero_radial a (hc (g i 0)) x
      rw [radialMean_fderiv 0 (hc (g i 0))] at e0
      simp only [Fin.zero_eta, h.apply_zero _ hHu, h.homotopy_zero, hx1, h.apply_one u hu,
        h.apply_two u hu, if_true]
      linarith
    · have e1 := radialMean_succ_radial 0 a (hc (g i 1)) x
      rw [radialMean_fderiv _ (hc (g i 1))] at e1
      simp only [Fin.mk_one, h.apply_one _ hHu, h.homotopy_one, hx1, h.apply_three u hu,
        hd fun y => h.homotopy_zero u y i, one_ne_zero, if_false]
      rw [fderiv_fun_add (hcm _ _ _) (hcm _ _ _), add_apply,
        fderiv_coord_mul (hRd _ _), fderiv_coord_mul (hRd _ _), fderiv_radialMean 0 a (hc _),
        fderiv_radialMean 0 a (hc _), radialMean_sub 1 a (hcd _ _) (hcd _ _)]
      simp only [CharP.cast_eq_zero, zero_add, one_mul, PiLp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, PiLp.single_eq_of_ne, zero_mul, add_zero] at e1 ⊢
      linarith
    · have e2 := radialMean_succ_radial 0 a (hc (g i 2)) x
      rw [radialMean_fderiv _ (hc (g i 2))] at e2
      simp only [Fin.reduceFinMk, h.apply_two _ hHu, h.homotopy_two, hx1, h.apply_three u hu,
        hd fun y => h.homotopy_zero u y i, Fin.reduceEq, if_false]
      rw [fderiv_fun_add (hcm _ _ _) (hcm _ _ _), add_apply,
        fderiv_coord_mul (hRd _ _), fderiv_coord_mul (hRd _ _), fderiv_radialMean 0 a (hc _),
        fderiv_radialMean 0 a (hc _), radialMean_sub 1 a (hcd _ _) (hcd _ _)]
      simp only [CharP.cast_eq_zero, zero_add, one_mul, ne_eq, zero_ne_one, not_false_eq_true,
        PiLp.single_eq_of_ne, zero_mul, add_zero, PiLp.single_eq_same] at e2 ⊢
      linarith
    · have e3 := radialMean_succ_radial 1 a (hc (g i 3)) x
      rw [radialMean_fderiv _ (hc (g i 3))] at e3
      simp only [Fin.reduceFinMk, h.apply_three _ hHu, h.homotopy_three,
        hd fun y => h.homotopy_two u y i, hd fun y => h.homotopy_one u y i, Fin.reduceEq, if_false]
      rw [fderiv_fun_neg, neg_apply, fderiv_coord_mul (hRd _ _), fderiv_coord_mul (hRd _ _),
        fderiv_radialMean 1 a (hc _), fderiv_radialMean 1 a (hc _)]
      simp only [Nat.cast_one, Nat.reduceAdd, PiLp.single_eq_same, one_mul] at e3 ⊢
      linarith
  · have hb' : b ∉ range fun i => g i 0 := fun ⟨i, hi⟩ => hb ⟨(i, 0), hi⟩
    rw [h.apply_other _ hHu (fun y c hc => homotopy_other u y hc) x b hb, homotopy_other _ _ hb]
    simp [constantPart, hb, hb']

/-- **Poincaré's homotopy as a proper map of fields.**  For a compact set `C` and a convex set `U`
with the point `a` there is a proper map of degree `-1` that keeps compact subsets of `U`, and the
identity minus its commutator with the operator is the constant part near `C`. -/
theorem exists_homotopy (h : IsExteriorOn Q g) (hQ : IsFieldOperator 1 Q)
    (hE : ∀ x, E.proj x = 1) {U C : Set (EuclideanSpace ℝ (Fin 2))} (hU : Convex ℝ U) (ha : a ∈ U)
    (hC : IsCompact C) :
    ∃ H : FieldOp E, IsProperFieldMap H ∧ IsHomogeneousFieldMap (-1) H ∧ KeepsCompactsIn H U ∧
      ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ u : EuclideanSpace ℝ (Fin 2) → Fin E.size → ℝ, ContDiff ℝ ∞ u →
        ∀ x ∈ V, homotopyRemainder Q H u x = constantPart g a u x := by
  obtain ⟨r, hr⟩ := hC.isBounded.subset_ball a
  let χ : ContDiffBump a := ⟨max r 1, max r 1 + 1, by positivity, lt_add_one _⟩
  refine ⟨homotopy χ a g, isProperFieldMap_homotopy hE χ.contDiff χ.hasCompactSupport, ?_, ?_,
    Metric.ball a (max r 1), Metric.isOpen_ball,
    hr.trans (Metric.ball_subset_ball (le_max_left _ _)), fun u hu x hx =>
      h.homotopyRemainder_homotopy hQ hE Metric.isOpen_ball χ.contDiff χ.hasCompactSupport
        (fun y hy => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)) hu hx⟩
  · have hd : ∀ i, IsHomogeneousFieldMap (-1) (poincareOp χ a (g i)) := fun i =>
      (((isHomogeneousFieldMap_radialOp (by simp [h.degree_eq])).add
        (isHomogeneousFieldMap_radialOp (by simp [h.degree_eq]))).add
        (isHomogeneousFieldMap_radialOp (by simp [h.degree_eq]))).add
        (isHomogeneousFieldMap_radialOp (by simp [h.degree_eq]))
    exact (hd 0).add (hd 1)
  · have hk : ∀ i, KeepsCompactsIn (poincareOp χ a (g i)) U := fun i =>
      (((keepsCompactsIn_radialOp hU ha).add (keepsCompactsIn_radialOp hU ha)).add
        (keepsCompactsIn_radialOp hU ha)).add (keepsCompactsIn_radialOp hU ha)
    exact (hk 0).add (hk 1)

end IsExteriorOn

end BVTheory
