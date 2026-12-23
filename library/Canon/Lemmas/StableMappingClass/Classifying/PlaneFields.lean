/-
Fields of planes in a vector space, their continuous coordinates and complex structures.
-/
import Canon.Lemmas.StableMappingClass.ComplexLines.Theta
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt

/-!
# Fields of planes and their complex structures

A field of planes in a vector space with local frames has continuous coordinates.  The complex
structures of a plane with a fixed one `J₀`, inducing the same orientation, are the
`√(1 + q) J₀ + β` for the endomorphisms `β` that anticommute with `J₀`, where `β² = q`; so they
form a linear space and extend wherever linear data do.

## Main definitions

* `StableMappingClass.Classifying.PlaneField Y W`, with its total space `PlaneField.Point`.
* `StableMappingClass.Classifying.IsFinitary`: continuous maps to `ℝ^∞` with locally bounded
  supports.
* `StableMappingClass.Classifying.PlaneField.IsStructure`: structures of complex lines.
* `StableMappingClass.Classifying.PlaneField.twist`: the complex structure of an antilinear
  endomorphism.

## Main results

* `StableMappingClass.Classifying.continuousAt_coefficients`
* `StableMappingClass.Classifying.PlaneField.eq_twist_or_eq_neg_twist`
* `StableMappingClass.Classifying.PlaneField.IsStructure.exists_complexStructure`
-/

open Set Filter Topology Function

noncomputable section

namespace StableMappingClass.Classifying

section Coefficients

variable {Z : Type*} [TopologicalSpace Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V]

/-- The determinant of two vectors of `ℝ × ℝ`. -/
def pairDet (x y : ℝ × ℝ) : ℝ :=
  x.1 * y.2 - y.1 * x.2

/-- **Coefficients in a continuous frame are continuous.** -/
theorem continuousAt_coefficients {π : V →L[ℝ] ℝ × ℝ} {w₁ w₂ v : Z → V} {a b : Z → ℝ} {z : Z}
    (h₁ : ContinuousAt w₁ z) (h₂ : ContinuousAt w₂ z) (hv : ContinuousAt v z)
    (hπ : pairDet (π (w₁ z)) (π (w₂ z)) ≠ 0)
    (h : ∀ᶠ x in 𝓝 z, v x = a x • w₁ x + b x • w₂ x) : ContinuousAt a z ∧ ContinuousAt b z := by
  have hd : ∀ {f g : Z → V}, ContinuousAt f z → ContinuousAt g z →
      ContinuousAt (fun x => pairDet (π (f x)) (π (g x))) z := fun {f g} hf hg =>
    (((continuous_fst.comp π.continuous).continuousAt.comp hf).mul
      ((continuous_snd.comp π.continuous).continuousAt.comp hg)).sub
      (((continuous_fst.comp π.continuous).continuousAt.comp hg).mul
        ((continuous_snd.comp π.continuous).continuousAt.comp hf))
  have hne : ∀ᶠ x in 𝓝 z, pairDet (π (w₁ x)) (π (w₂ x)) ≠ 0 :=
    (hd h₁ h₂).eventually_ne hπ
  constructor
  · refine ((hd hv h₂).div (hd h₁ h₂) hπ).congr_of_eventuallyEq ?_
    filter_upwards [h, hne] with x hx hx'
    rw [Pi.div_apply, eq_div_iff hx', hx]
    simp [pairDet]
    ring
  · refine ((hd h₁ hv).div (hd h₁ h₂) hπ).congr_of_eventuallyEq ?_
    filter_upwards [h, hne] with x hx hx'
    rw [Pi.div_apply, eq_div_iff hx', hx]
    simp [pairDet]
    ring

/-- Two independent vectors have independent images under some continuous map to `ℝ × ℝ`. -/
theorem exists_pairDet_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {u w : V} (h : ∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0) :
    ∃ π : V →L[ℝ] ℝ × ℝ, pairDet (π u) (π w) ≠ 0 := by
  let f : ℝ × ℝ →ₗ[ℝ] V := (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x hx => by
    obtain ⟨h1, h2⟩ := h x.1 x.2 (by simpa [f] using hx)
    exact Prod.ext h1 h2)
  have h1 : g u = (1, 0) := by simpa [f] using LinearMap.congr_fun hg (1, 0)
  have h2 : g w = (0, 1) := by simpa [f] using LinearMap.congr_fun hg (0, 1)
  refine ⟨LinearMap.toContinuousLinearMap g, ?_⟩
  show pairDet (g u) (g w) ≠ 0
  simp [pairDet, h1, h2]

end Coefficients

section Finitary

variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']

/-- A map to `ℝ^∞` with continuous coordinates and locally bounded supports. -/
structure IsFinitary (h : Z → ℕ →₀ ℝ) : Prop where
  /-- The coordinates are continuous. -/
  continuous_apply : ∀ n, Continuous fun z => h z n
  /-- The supports are locally bounded. -/
  exists_bound : ∀ z, ∃ N, ∀ᶠ x in 𝓝 z, ∀ n, N ≤ n → h x n = 0

namespace IsFinitary

variable {h h' : Z → ℕ →₀ ℝ}

/-- Continuity in the product topology. -/
theorem continuous_coe (hh : IsFinitary h) : Continuous fun z => (h z : ℕ → ℝ) :=
  continuous_pi hh.continuous_apply

/-- Constant maps. -/
theorem const (v : ℕ →₀ ℝ) : IsFinitary fun _ : Z => v :=
  ⟨fun _ => continuous_const, fun _ => ⟨v.support.sup id + 1, Eventually.of_forall fun _ n hn =>
    Finsupp.notMem_support_iff.1 fun hmem => by
      have := Finset.le_sup (f := id) hmem
      simp only [id_eq] at this
      omega⟩⟩

/-- Sums. -/
theorem add (hh : IsFinitary h) (hh' : IsFinitary h') : IsFinitary fun z => h z + h' z := by
  refine ⟨fun n => (hh.continuous_apply n).add (hh'.continuous_apply n), fun z => ?_⟩
  obtain ⟨N, hN⟩ := hh.exists_bound z
  obtain ⟨N', hN'⟩ := hh'.exists_bound z
  refine ⟨max N N', ?_⟩
  filter_upwards [hN, hN'] with x hx hx' n hn
  simp [hx n (le_of_max_le_left hn), hx' n (le_of_max_le_right hn)]

/-- Continuous multiples. -/
theorem smul {c : Z → ℝ} (hc : Continuous c) (hh : IsFinitary h) :
    IsFinitary fun z => c z • h z := by
  refine ⟨fun n => hc.mul (hh.continuous_apply n), fun z => ?_⟩
  obtain ⟨N, hN⟩ := hh.exists_bound z
  exact ⟨N, hN.mono fun x hx n hn => by simp [hx n hn]⟩

/-- Differences. -/
theorem sub (hh : IsFinitary h) (hh' : IsFinitary h') : IsFinitary fun z => h z - h' z := by
  simpa [sub_eq_add_neg] using hh.add
      (hh'.smul (continuous_const : Continuous fun _ : Z => (-1 : ℝ)))

/-- Composition with a continuous map. -/
theorem comp (hh : IsFinitary h) {f : Z' → Z} (hf : Continuous f) :
    IsFinitary fun x => h (f x) :=
  ⟨fun n => (hh.continuous_apply n).comp hf, fun x => (hh.exists_bound (f x)).imp fun _ hN =>
    hf.continuousAt.eventually hN⟩

/-- Multiplication by `i`. -/
theorem complexJ (hh : IsFinitary h) : IsFinitary fun z => StableMappingClass.complexJ (h z) := by
  refine ⟨fun n => ?_, fun z => ?_⟩
  · simp only [complexJ_apply]
    exact continuous_const.mul (hh.continuous_apply (pairIndex n))
  · obtain ⟨N, hN⟩ := hh.exists_bound z
    refine ⟨N + 1, hN.mono fun x hx n hn => ?_⟩
    rw [complexJ_apply, hx _ ?_, mul_zero]
    unfold pairIndex
    split_ifs <;> omega

/-- A map that agrees near each point with a finitary one is finitary. -/
theorem congr_local {h : Z → ℕ →₀ ℝ}
    (H : ∀ z, ∃ g : Z → ℕ →₀ ℝ, IsFinitary g ∧ h =ᶠ[𝓝 z] g) : IsFinitary h := by
  refine ⟨fun n => continuous_iff_continuousAt.2 fun z => ?_, fun z => ?_⟩
  · obtain ⟨g, hg, he⟩ := H z
    exact (hg.continuous_apply n).continuousAt.congr_of_eventuallyEq
      (he.mono fun x hx => congrArg (fun v : ℕ →₀ ℝ => v n) hx)
  · obtain ⟨g, hg, he⟩ := H z
    obtain ⟨N, hN⟩ := hg.exists_bound z
    exact ⟨N, by filter_upwards [hN, he] with x hx hx'; simpa [hx'] using hx⟩

/-- Finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {g : ι → Z → ℕ →₀ ℝ} (hg : ∀ i ∈ s, IsFinitary (g i)) :
    IsFinitary fun z => ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (Z := Z) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

end IsFinitary

end Finitary

/-- A field of planes in `W` with continuous local frames. -/
structure PlaneField (Y W : Type) [TopologicalSpace Y] [NormedAddCommGroup W]
    [NormedSpace ℝ W] where
  /-- The planes. -/
  plane : Y → Submodule ℝ W
  /-- The local frames. -/
  exists_frame : ∀ y, ∃ (U : Set Y) (w₁ w₂ : Y → W), IsOpen U ∧ y ∈ U ∧ ContinuousOn w₁ U ∧
    ContinuousOn w₂ U ∧ ∀ x ∈ U, w₁ x ∈ plane x ∧ w₂ x ∈ plane x ∧
      (∀ a b : ℝ, a • w₁ x + b • w₂ x = 0 → a = 0 ∧ b = 0) ∧
      ∀ v ∈ plane x, ∃ a b : ℝ, v = a • w₁ x + b • w₂ x

namespace PlaneField

variable {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (P : PlaneField Y W)

/-- The total space of a field of planes. -/
abbrev Point : Type :=
  {z : Y × W // z.2 ∈ P.plane z.1}

/-- A point of the total space. -/
def point (y : Y) (v : P.plane y) : P.Point :=
  ⟨(y, v.1), v.2⟩

/-- The vector of a point. -/
def vector (z : P.Point) : P.plane z.1.1 :=
  ⟨z.1.2, z.2⟩

/-- The field of linear maps to `ℝ^∞` is continuous with locally bounded supports. -/
def IsContinuousHom (L : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)) : Prop :=
  IsFinitary fun z : P.Point => L z.1.1 (P.vector z)

/-- The field of endomorphisms is continuous. -/
def IsContinuousEnd (A : ∀ y, P.plane y →ₗ[ℝ] P.plane y) : Prop :=
  Continuous fun z : P.Point => (A z.1.1 (P.vector z) : W)

/-- A structure of complex lines on the field. -/
structure IsStructure (L : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)) : Prop where
  /-- It is continuous. -/
  continuous : P.IsContinuousHom L
  /-- It is injective on each plane. -/
  injective : ∀ y, Injective (L y)
  /-- The images are complex lines. -/
  complexJ_mem : ∀ y v, complexJ (L y v) ∈ LinearMap.range (L y)

variable {P}

/-- A continuous field of endomorphisms moves points continuously. -/
theorem IsContinuousEnd.continuous_point {A : ∀ y, P.plane y →ₗ[ℝ] P.plane y}
    (hA : P.IsContinuousEnd A) :
    Continuous fun z : P.Point => P.point z.1.1 (A z.1.1 (P.vector z)) :=
  ((continuous_fst.comp continuous_subtype_val).prodMk hA).subtype_mk _

/-- Composition of a field of linear maps with one of endomorphisms. -/
theorem IsContinuousHom.comp {L : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)} (hL : P.IsContinuousHom L)
    {A : ∀ y, P.plane y →ₗ[ℝ] P.plane y} (hA : P.IsContinuousEnd A) :
    P.IsContinuousHom fun y => L y ∘ₗ A y :=
  IsFinitary.comp (h := fun z : P.Point => L z.1.1 (P.vector z)) hL hA.continuous_point

/-- Composition of fields of endomorphisms. -/
theorem IsContinuousEnd.comp {A A' : ∀ y, P.plane y →ₗ[ℝ] P.plane y} (hA : P.IsContinuousEnd A)
    (hA' : P.IsContinuousEnd A') : P.IsContinuousEnd fun y => A y ∘ₗ A' y :=
  Continuous.comp (g := fun z : P.Point => (A z.1.1 (P.vector z) : W)) hA hA'.continuous_point

/-- Sums of fields of endomorphisms. -/
theorem IsContinuousEnd.add {A A' : ∀ y, P.plane y →ₗ[ℝ] P.plane y} (hA : P.IsContinuousEnd A)
    (hA' : P.IsContinuousEnd A') : P.IsContinuousEnd fun y => A y + A' y := by
  simp only [IsContinuousEnd, LinearMap.add_apply, Submodule.coe_add] at *
  exact hA.add hA'

/-- Continuous multiples of fields of endomorphisms. -/
theorem IsContinuousEnd.smul {c : Y → ℝ} (hc : Continuous c)
    {A : ∀ y, P.plane y →ₗ[ℝ] P.plane y} (hA : P.IsContinuousEnd A) :
    P.IsContinuousEnd fun y => c y • A y := by
  simp only [IsContinuousEnd, LinearMap.smul_apply, Submodule.coe_smul] at *
  exact (hc.comp (continuous_fst.comp continuous_subtype_val)).smul hA

/-- A frame at a point, in the plane. -/
theorem exists_basis (y : Y) : ∃ u w : P.plane y, (∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0) ∧
    ∀ v, ∃ a b : ℝ, v = a • u + b • w := by
  obtain ⟨U, w₁, w₂, -, hyU, -, -, h⟩ := P.exists_frame y
  obtain ⟨h1, h2, hi, hs⟩ := h y hyU
  refine ⟨⟨w₁ y, h1⟩, ⟨w₂ y, h2⟩, fun a b e => hi a b (congrArg Subtype.val e), fun v => ?_⟩
  obtain ⟨a, b, e⟩ := hs v.1 v.2
  exact ⟨a, b, Subtype.ext e⟩

instance instFiniteDimensional (y : Y) : FiniteDimensional ℝ (P.plane y) := by
  obtain ⟨u, w, -, hs⟩ := P.exists_basis y
  refine Module.Finite.of_surjective
    ((LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight w) fun v => ?_
  obtain ⟨a, b, rfl⟩ := hs v
  exact ⟨(a, b), rfl⟩

/-- The planes have dimension two. -/
theorem finrank_plane (y : Y) : Module.finrank ℝ (P.plane y) = 2 := by
  obtain ⟨u, w, hi, hs⟩ := P.exists_basis y
  let e : (ℝ × ℝ) ≃ₗ[ℝ] P.plane y := LinearEquiv.ofBijective
    ((LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight w)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨h1, h2⟩ := hi x.1 x.2 hx
      exact Prod.ext h1 h2, fun v => by
        obtain ⟨a, b, rfl⟩ := hs v
        exact ⟨(a, b), rfl⟩⟩
  rw [← e.finrank_eq]
  simp

/-! ### Linear algebra of a plane -/

section Algebra

variable {y : Y} {J₀ : P.plane y →ₗ[ℝ] P.plane y}

/-- A vector and its multiple by a complex structure span the plane. -/
theorem exists_eq_add_smul (hJ : ∀ v, J₀ (J₀ v) = -v) {u : P.plane y} (hu : u ≠ 0)
    (v : P.plane y) : ∃ a b : ℝ, v = a • u + b • J₀ u := by
  have hi : ∀ a b : ℝ, a • u + b • J₀ u = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have h' : a • J₀ u - b • u = 0 := by
      have := congrArg J₀ h
      simpa [hJ, sub_eq_add_neg] using this
    have e : (a * a + b * b) • u = a • (a • u + b • J₀ u) - b • (a • J₀ u - b • u) := by
      module
    rw [h, h', smul_zero, smul_zero, sub_zero] at e
    have : a * a + b * b = 0 := (smul_eq_zero.1 e).resolve_right hu
    exact mul_self_add_mul_self_eq_zero.1 this
  let f : ℝ × ℝ →ₗ[ℝ] P.plane y :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight (J₀ u)
  have hf : Injective f := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨h1, h2⟩ := hi x.1 x.2 hx
    exact Prod.ext h1 h2
  obtain ⟨⟨a, b⟩, hab⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_plane]; simp)).1 hf v
  exact ⟨a, b, hab.symm⟩

/-- A nonzero vector of the plane. -/
theorem exists_ne_zero (y : Y) : ∃ u : P.plane y, u ≠ 0 := by
  obtain ⟨u, w, hi, -⟩ := P.exists_basis y
  exact ⟨u, fun h => one_ne_zero (hi 1 0 (by simp [h])).1⟩

/-- The square of an endomorphism, as half its trace. -/
def squareScalar (β : P.plane y →ₗ[ℝ] P.plane y) : ℝ :=
  LinearMap.trace ℝ _ (β ∘ₗ β) / 2

/-- An endomorphism anticommuting with a complex structure squares to a non-negative number. -/
theorem comp_self_of_anticomm (hJ : ∀ v, J₀ (J₀ v) = -v) {β : P.plane y →ₗ[ℝ] P.plane y}
    (hβ : ∀ v, β (J₀ v) = -J₀ (β v)) :
    0 ≤ squareScalar β ∧ ∀ v, β (β v) = squareScalar β • v := by
  obtain ⟨u, hu⟩ := exists_ne_zero (P := P) y
  obtain ⟨a, b, hab⟩ := exists_eq_add_smul hJ hu (β u)
  have hJu : β (J₀ u) = b • u - a • J₀ u := by
    rw [hβ, hab, map_add, map_smul, map_smul, hJ]
    module
  have key : ∀ v, β (β v) = (a * a + b * b) • v := fun v => by
    obtain ⟨c, e, rfl⟩ := exists_eq_add_smul hJ hu v
    simp only [map_add, map_smul, hab, hJu, map_sub]
    module
  have hq : squareScalar β = a * a + b * b := by
    rw [squareScalar, show β ∘ₗ β = (a * a + b * b) • LinearMap.id from LinearMap.ext key,
      map_smul, LinearMap.trace_id, finrank_plane]
    push_cast
    simp [smul_eq_mul]
  exact ⟨hq ▸ add_nonneg (mul_self_nonneg a) (mul_self_nonneg b), fun v => by rw [hq, key]⟩

variable (J₀) in
/-- The complex structure of an antilinear endomorphism. -/
def twist (β : P.plane y →ₗ[ℝ] P.plane y) : P.plane y →ₗ[ℝ] P.plane y :=
  Real.sqrt (1 + squareScalar β) • J₀ + β

/-- The twist is a complex structure. -/
theorem twist_twist (hJ : ∀ v, J₀ (J₀ v) = -v) {β : P.plane y →ₗ[ℝ] P.plane y}
    (hβ : ∀ v, β (J₀ v) = -J₀ (β v)) (v : P.plane y) :
    twist J₀ β (twist J₀ β v) = -v := by
  obtain ⟨hq, hsq⟩ := comp_self_of_anticomm hJ hβ
  set s := Real.sqrt (1 + squareScalar β) with hs
  have hs2 : s * s = 1 + squareScalar β := Real.mul_self_sqrt (by linarith)
  show s • J₀ (s • J₀ v + β v) + β (s • J₀ v + β v) = -v
  simp only [map_add, map_smul, hJ, hsq, hβ, smul_neg, smul_add, smul_smul, hs2]
  module

variable (J₀) in
/-- The antilinear part of an endomorphism. -/
def antiPart (J : P.plane y →ₗ[ℝ] P.plane y) : P.plane y →ₗ[ℝ] P.plane y :=
  (1 / 2 : ℝ) • (J + J₀ ∘ₗ J ∘ₗ J₀)

/-- The antilinear part anticommutes. -/
theorem antiPart_anticomm (hJ : ∀ v, J₀ (J₀ v) = -v) (J : P.plane y →ₗ[ℝ] P.plane y)
    (v : P.plane y) : antiPart J₀ J (J₀ v) = -J₀ (antiPart J₀ J v) := by
  simp only [antiPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, hJ,
    map_smul, map_add, map_neg]
  module

variable (J₀) in
/-- The orientation of an endomorphism against a complex structure. -/
def orientationScalar (J : P.plane y →ₗ[ℝ] P.plane y) : ℝ :=
  -LinearMap.trace ℝ _ (J₀ ∘ₗ J) / 2

/-- The orientation is never zero for complex structures, and positive ones are twists. -/
theorem eq_twist_or_eq_neg_twist (hJ : ∀ v, J₀ (J₀ v) = -v) {J : P.plane y →ₗ[ℝ] P.plane y}
    (hJ' : ∀ v, J (J v) = -v) :
    orientationScalar J₀ J ≠ 0 ∧ (0 < orientationScalar J₀ J → twist J₀ (antiPart J₀ J) = J) := by
  obtain ⟨u, hu⟩ := exists_ne_zero (P := P) y
  obtain ⟨p, r, hpr⟩ := exists_eq_add_smul hJ hu (J u)
  obtain ⟨s, t, hst⟩ := exists_eq_add_smul hJ hu (J (J₀ u))
  have hind : ∀ a b : ℝ, a • u + b • J₀ u = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have h' : a • J₀ u - b • u = 0 := by
      simpa [hJ, sub_eq_add_neg] using congrArg J₀ h
    have e : (a * a + b * b) • u = a • (a • u + b • J₀ u) - b • (a • J₀ u - b • u) := by
      module
    rw [h, h', smul_zero, smul_zero, sub_zero] at e
    exact mul_self_add_mul_self_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hu)
  have e1 : (p * p + r * s + 1) • u + (r * (p + t)) • J₀ u = 0 := by
    have := hJ' u
    rw [hpr, map_add, map_smul, map_smul, hpr, hst, eq_neg_iff_add_eq_zero] at this
    rw [← this]
    module
  have e2 : (s * (p + t)) • u + (t * t + r * s + 1) • J₀ u = 0 := by
    have := hJ' (J₀ u)
    rw [hst, map_add, map_smul, map_smul, hpr, hst, eq_neg_iff_add_eq_zero] at this
    rw [← this]
    module
  obtain ⟨h1, h2⟩ := hind _ _ e1
  have hr : r ≠ 0 := fun h => by rw [h] at h1; nlinarith [mul_self_nonneg p]
  have ht : t = -p := by linarith [(mul_eq_zero.1 h2).resolve_left hr]
  subst ht
  -- the trace
  let b : Module.Basis (Fin 2) ℝ (P.plane y) := Module.Basis.mk (v := ![u, J₀ u])
    (Fintype.linearIndependent_iff.2 fun g hg => by
      have := hind (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
      exact Fin.forall_fin_two.2 this)
    (fun v _ => by
      obtain ⟨a, c, rfl⟩ := exists_eq_add_smul hJ hu v
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
  have hb0 : b 0 = u := by simp [b]
  have hb1 : b 1 = J₀ u := by simp [b]
  have htr : ∀ f : P.plane y →ₗ[ℝ] P.plane y, ∀ a c a' c' : ℝ, f u = a • u + c • J₀ u →
      f (J₀ u) = a' • u + c' • J₀ u → LinearMap.trace ℝ _ f = a + c' := by
    intro f a c a' c' h h'
    have r0 : b.repr u = Finsupp.single 0 1 := hb0 ▸ b.repr_self 0
    have r1 : b.repr (J₀ u) = Finsupp.single 1 1 := hb1 ▸ b.repr_self 1
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace_fin_two, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, hb0, hb1, h, h']
    simp [r0, r1]
  have hor : orientationScalar J₀ J = (r - s) / 2 := by
    rw [orientationScalar, htr (J₀ ∘ₗ J) (-r) p p s
      (by simp only [LinearMap.comp_apply, hpr, map_add, map_smul, hJ]; module)
      (by simp only [LinearMap.comp_apply, hst, map_add, map_smul, hJ]; module)]
    ring
  have hsq : squareScalar (antiPart J₀ J) = p * p + (r + s) / 2 * ((r + s) / 2) := by
    have hu' : antiPart J₀ J u = p • u + ((r + s) / 2) • J₀ u := by
      simp only [antiPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, hpr,
        hst, map_add, map_smul, hJ]
      module
    have hu'' : antiPart J₀ J (J₀ u) = ((r + s) / 2) • u - p • J₀ u := by
      rw [antiPart_anticomm hJ, hu', map_add, map_smul, map_smul, hJ]
      module
    rw [squareScalar, htr _ (p * p + (r + s) / 2 * ((r + s) / 2)) 0 0
      (p * p + (r + s) / 2 * ((r + s) / 2))
      (by simp only [LinearMap.comp_apply, hu', map_add, map_smul, hu'']; module)
      (by simp only [LinearMap.comp_apply, hu'', map_sub, map_smul, hu']; module)]
    ring
  have hsq' : 1 + squareScalar (antiPart J₀ J) = (r - s) / 2 * ((r - s) / 2) := by
    rw [hsq]; linarith
  refine ⟨fun h0 => ?_, fun hpos => ?_⟩
  · rw [hor] at h0
    rw [h0, mul_zero] at hsq'
    nlinarith [mul_self_nonneg p, mul_self_nonneg ((r + s) / 2)]
  · rw [hor] at hpos
    rw [twist, hsq', Real.sqrt_mul_self hpos.le]
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, c, rfl⟩ := exists_eq_add_smul hJ hu v
    simp only [antiPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
      map_smul, hpr, hst, hJ, map_neg]
    module

end Algebra

/-! ### Continuity -/

/-- A continuous frame near a point of the total space with a functional separating it. -/
theorem exists_frame_pairDet [FiniteDimensional ℝ W] (y : Y) :
    ∃ (U : Set Y) (w₁ w₂ : Y → W) (π : W →L[ℝ] ℝ × ℝ), IsOpen U ∧ y ∈ U ∧ ContinuousOn w₁ U ∧
      ContinuousOn w₂ U ∧ pairDet (π (w₁ y)) (π (w₂ y)) ≠ 0 ∧
      ∀ x ∈ U, w₁ x ∈ P.plane x ∧ w₂ x ∈ P.plane x ∧
        (∀ a b : ℝ, a • w₁ x + b • w₂ x = 0 → a = 0 ∧ b = 0) ∧
        ∀ v ∈ P.plane x, ∃ a b : ℝ, v = a • w₁ x + b • w₂ x := by
  obtain ⟨U, w₁, w₂, hU, hy, h1, h2, h⟩ := P.exists_frame y
  obtain ⟨π, hπ⟩ := exists_pairDet_ne_zero (h y hy).2.2.1
  exact ⟨U, w₁, w₂, π, hU, hy, h1, h2, hπ, h⟩

/-- Scalar fields read off continuous fields of endomorphisms by the trace are continuous. -/
theorem IsContinuousEnd.continuous_trace [FiniteDimensional ℝ W]
    {A : ∀ y, P.plane y →ₗ[ℝ] P.plane y} (hA : P.IsContinuousEnd A) :
    Continuous fun y => LinearMap.trace ℝ _ (A y) := by
  classical
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨U, w₁, w₂, -, hU, hy, hc1, hc2, -, h⟩ := P.exists_frame_pairDet y
  have coe : ∀ x : U, ∀ v : P.plane x.1, ∃ a b : ℝ, (v : W) = a • w₁ x + b • w₂ x := fun x v =>
    (h x x.2).2.2.2 v.1 v.2
  choose a b hab using coe
  let z₁ : U → P.Point := fun x => ⟨(x.1, w₁ x), (h x x.2).1⟩
  let z₂ : U → P.Point := fun x => ⟨(x.1, w₂ x), (h x x.2).2.1⟩
  have hz₁ : Continuous z₁ := (continuous_subtype_val.prodMk hc1.domRestrict).subtype_mk _
  have hz₂ : Continuous z₂ := (continuous_subtype_val.prodMk hc2.domRestrict).subtype_mk _
  refine ((continuousOn_iff_continuous_domRestrict (s := U)
    (f := fun y => LinearMap.trace ℝ _ (A y))).2 ?_).continuousAt (hU.mem_nhds hy)
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨π', hπ'⟩ := exists_pairDet_ne_zero (h x₀ x₀.2).2.2.1
  have hw₁' : ContinuousAt (fun x : U => w₁ x) x₀ := hc1.domRestrict.continuousAt
  have hw₂' : ContinuousAt (fun x : U => w₂ x) x₀ := hc2.domRestrict.continuousAt
  have ha' := (continuousAt_coefficients hw₁' hw₂' (Continuous.comp hA hz₁).continuousAt hπ'
    (a := fun x => a x (A x.1 (P.vector (z₁ x)))) (b := fun x => b x (A x.1 (P.vector (z₁ x))))
    (Eventually.of_forall fun x => hab x _)).1
  have hb' := (continuousAt_coefficients hw₁' hw₂' (Continuous.comp hA hz₂).continuousAt hπ'
    (a := fun x => a x (A x.1 (P.vector (z₂ x)))) (b := fun x => b x (A x.1 (P.vector (z₂ x))))
    (Eventually.of_forall fun x => hab x _)).2
  refine (ha'.add hb').congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  obtain ⟨-, -, hi, hs⟩ := h x x.2
  let bs : Module.Basis (Fin 2) ℝ (P.plane x.1) := Module.Basis.mk
    (v := ![P.vector (z₁ x), P.vector (z₂ x)])
    (Fintype.linearIndependent_iff.2 fun g hg => by
      have := hi (g 0) (g 1) (by
        simpa [Fin.sum_univ_two, PlaneField.vector, z₁, z₂] using congrArg Subtype.val hg)
      exact Fin.forall_fin_two.2 this)
    (fun v _ => by
      obtain ⟨c, e, he⟩ := hs v.1 v.2
      have : v = c • P.vector (z₁ x) + e • P.vector (z₂ x) := Subtype.ext he
      rw [this]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
  have hb0 : bs 0 = P.vector (z₁ x) := by simp [bs]
  have hb1 : bs 1 = P.vector (z₂ x) := by simp [bs]
  have hexp : ∀ v : P.plane x.1, v = a x v • bs 0 + b x v • bs 1 := fun v => by
    rw [hb0, hb1]; exact Subtype.ext (hab x v)
  show LinearMap.trace ℝ _ (A x.1) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ bs, Matrix.trace_fin_two, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply]
  conv_lhs => arg 1; rw [hexp (A x.1 (bs 0))]
  conv_lhs => arg 2; rw [hexp (A x.1 (bs 1))]
  have r0 : bs.repr (P.vector (z₁ x)) = Finsupp.single 0 1 := hb0 ▸ bs.repr_self 0
  have r1 : bs.repr (P.vector (z₂ x)) = Finsupp.single 1 1 := hb1 ▸ bs.repr_self 1
  simp [hb0, hb1, r0, r1]

/-- Twisting is continuous. -/
theorem IsContinuousEnd.twist [FiniteDimensional ℝ W] {J₀ β : ∀ y, P.plane y →ₗ[ℝ] P.plane y}
    (hJ : P.IsContinuousEnd J₀) (hβ : P.IsContinuousEnd β) :
    P.IsContinuousEnd fun y => PlaneField.twist (J₀ y) (β y) :=
  (hJ.smul (continuous_const.add ((hβ.comp hβ).continuous_trace.div_const 2)).sqrt).add hβ

/-- **A structure induces a continuous field of complex structures.** -/
theorem IsStructure.exists_complexStructure [FiniteDimensional ℝ W]
    {L : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)} (hL : P.IsStructure L) :
    ∃ J : ∀ y, P.plane y →ₗ[ℝ] P.plane y, P.IsContinuousEnd J ∧
      (∀ y v, L y (J y v) = complexJ (L y v)) ∧ ∀ y v, J y (J y v) = -v := by
  choose j hj using hL.complexJ_mem
  let J : ∀ y, P.plane y →ₗ[ℝ] P.plane y := fun y =>
    { toFun := j y
      map_add' := fun v w => hL.injective y (by rw [map_add, hj, hj, hj, map_add, map_add])
      map_smul' := fun c v => hL.injective y (by
        rw [RingHom.id_apply, map_smul, hj, hj, map_smul, map_smul]) }
  refine ⟨J, ?_, hj, fun y v => hL.injective y ?_⟩
  swap
  · show L y (j y (j y v)) = _
    rw [hj, hj, complexJ_complexJ, map_neg]
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨U, w₁, w₂, π, hU, hy, hc1, hc2, -, h⟩ := P.exists_frame_pairDet z₀.1.1
  set O : Set P.Point := (fun z : P.Point => z.1.1) ⁻¹' U with hO
  have hOo : IsOpen O := hU.preimage (continuous_fst.comp continuous_subtype_val)
  refine ((continuousOn_iff_continuous_domRestrict
    (s := O) (f := fun z : P.Point => (J z.1.1 (P.vector z) : W))).2 ?_).continuousAt
    (hOo.mem_nhds hy)
  refine continuous_iff_continuousAt.2 fun z₁ => ?_
  let e₁ : O → P.Point := fun z => ⟨(z.1.1.1, w₁ z.1.1.1), (h _ z.2).1⟩
  let e₂ : O → P.Point := fun z => ⟨(z.1.1.1, w₂ z.1.1.1), (h _ z.2).2.1⟩
  have hb : Continuous fun z : O => z.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hf₁ : Continuous fun z : O => w₁ z.1.1.1 := hc1.comp_continuous hb fun z => z.2
  have hf₂ : Continuous fun z : O => w₂ z.1.1.1 := hc2.comp_continuous hb fun z => z.2
  have he₁ : Continuous e₁ := (hb.prodMk hf₁).subtype_mk _
  have he₂ : Continuous e₂ := (hb.prodMk hf₂).subtype_mk _
  choose a b hab using fun z : O => (h _ z.2).2.2.2 _ (J z.1.1.1 (P.vector z.1)).2
  have key : ∀ z : O, complexJ (L z.1.1.1 (P.vector z.1)) =
      a z • L z.1.1.1 (P.vector (e₁ z)) + b z • L z.1.1.1 (P.vector (e₂ z)) := fun z => by
    rw [← hj, ← map_smul, ← map_smul, ← map_add]
    exact congrArg (L z.1.1.1) (Subtype.ext (hab z))
  obtain ⟨-, -, hi, -⟩ := h _ z₁.2
  set N := ((L z₁.1.1.1 (P.vector (e₁ z₁))).support ∪
    (L z₁.1.1.1 (P.vector (e₂ z₁))).support).sup id + 1 with hN
  obtain ⟨σ, hσ⟩ := exists_pairDet_ne_zero (V := Fin N → ℝ)
    (u := fun i => L z₁.1.1.1 (P.vector (e₁ z₁)) i) (w := fun i => L z₁.1.1.1 (P.vector (e₂ z₁)) i)
    (fun c e he => by
      have hzero : c • L z₁.1.1.1 (P.vector (e₁ z₁)) + e • L z₁.1.1.1 (P.vector (e₂ z₁)) = 0 := by
        refine Finsupp.ext fun n => ?_
        by_cases hn : n < N
        · simpa using congrFun he ⟨n, hn⟩
        · have hout : ∀ v ∈ [L z₁.1.1.1 (P.vector (e₁ z₁)), L z₁.1.1.1 (P.vector (e₂ z₁))],
              v n = 0 := by
            intro v hv
            refine Finsupp.notMem_support_iff.1 fun hmem => hn ?_
            have : n ≤ ((L z₁.1.1.1 (P.vector (e₁ z₁))).support ∪
                (L z₁.1.1.1 (P.vector (e₂ z₁))).support).sup id := by
              refine Finset.le_sup (f := id) ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_union_left _ hmem
              · exact Finset.mem_union_right _ hmem
            omega
          simp [hout _ (List.mem_cons_self ..),
              hout _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
      rw [← map_smul, ← map_smul, ← map_add] at hzero
      exact hi c e (congrArg Subtype.val
          (((injective_iff_map_eq_zero _).1 (hL.injective _)) _ hzero)))
  let π' : (ℕ → ℝ) →L[ℝ] ℝ × ℝ :=
    σ.comp (ContinuousLinearMap.pi fun i : Fin N => ContinuousLinearMap.proj (i : ℕ))
  have hLc : ∀ e : O → P.Point, Continuous e →
      Continuous fun z : O => (L (e z).1.1 (P.vector (e z)) : ℕ → ℝ) := fun e he =>
    (IsFinitary.comp (h := fun z : P.Point => L z.1.1 (P.vector z)) hL.continuous he).continuous_coe
  have hv : Continuous fun z : O => (complexJ (L z.1.1.1 (P.vector z.1)) : ℕ → ℝ) :=
    ((IsFinitary.comp (h := fun z : P.Point => L z.1.1 (P.vector z)) hL.continuous
      (continuous_subtype_val (p := (· ∈ O)))).complexJ).continuous_coe
  obtain ⟨ha, hb'⟩ := continuousAt_coefficients (π := π') (hLc e₁ he₁).continuousAt
    (hLc e₂ he₂).continuousAt hv.continuousAt (z := z₁) hσ (Eventually.of_forall fun z => by
      simp only [key z, Finsupp.coe_add, Finsupp.coe_smul]
      rfl)
  exact ((ha.smul hf₁.continuousAt).add (hb'.smul hf₂.continuousAt)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => hab z)

end PlaneField

end StableMappingClass.Classifying
