import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.Lemmas.StableHomotopy.ActMap
import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.SignTwistPeriod

/-!
# The Euler class of the sign representation

For a spectrum `J` the map `e : J → J ∧ S¹`, `x ↦ [x, 1/2]`, is the inclusion of the points fixed
by the reflection `ρ : [x, t] ↦ [x, 1 - t]` of the circle coordinate. With the trivial involution
on `J` and the involution `ρ` on `J ∧ S¹ = J ∧ S^σ` it is the Euler class of the sign
representation of `ℤ/2`. It is null-homotopic as a map of spectra, by two null-homotopies that `ρ`
exchanges; they give two sections of the projection of the homotopy fibre of `e`.

For a map `f : X → Y` and a self-map `τ` of `Y` with `τ ∘ f = f`, the difference loop of a point
`(x, γ)` of the homotopy fibre of `f` is the loop `γ⁻¹ * (τ ∘ γ)` of `Y`.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

/-- A group that embeds in the additive group of `ℂ` has no element of order two. -/
theorem Complex.eq_one_of_mul_self_eq_one_of_injective {K : Type*} [Group K]
    (κ : K →* Multiplicative ℂ) (hκ : Function.Injective κ) (c : K) (hc : c * c = 1) : c = 1 := by
  refine hκ ?_
  have h := congrArg (fun z => Multiplicative.toAdd (κ z)) hc
  simp only [map_mul, toAdd_mul, map_one, toAdd_one] at h
  rw [map_one]
  exact Multiplicative.toAdd.injective (by simpa using h)

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y)

/-- The path of a point of the homotopy fibre of `f`, from the image of its projection to the
base point. -/
def fiberPathAt (n : ℕ) (q : (fiber f).space n) : Path (Hom.app f n q.1.1) (Y.base n) :=
  ⟨q.1.2, q.2.1, q.2.2⟩

variable (τ : Y ⟶ Y) (hτ : f ≫ τ = f)

/-- The image under `τ` of the path of a point of the homotopy fibre of `f`, when `τ ∘ f = f`:
again a path from the image of the projection to the base point. -/
def fiberPathMapAt (n : ℕ) (q : (fiber f).space n) : Path (Hom.app f n q.1.1) (Y.base n) :=
  ⟨(Hom.app τ n).comp q.1.2,
    (congrArg (Hom.app τ n) q.2.1).trans (congrArg (fun φ : X ⟶ Y => Hom.app φ n q.1.1) hτ),
    (congrArg (Hom.app τ n) q.2.2).trans (τ.app_base n)⟩

/-- The difference loop of a point `(x, γ)` of the homotopy fibre of `f : X → Y`, for a self-map
`τ` of `Y` with `τ ∘ f = f`: the loop `γ⁻¹ * (τ ∘ γ)` of `Y_n`. -/
def fiberDiffApp (n : ℕ) : C((fiber f).space n, Y.loop.space n) :=
  ⟨fun q => (fiberPathAt f n q).symm.trans (fiberPathMapAt f τ hτ n q),
    Path.continuous_uncurry_iff.1 (Path.trans_continuous_family
      (fun q => (fiberPathAt f n q).symm)
      (show Continuous fun p : (fiber f).space n × I => p.1.1.2 (unitInterval.symm p.2) from
        continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
          continuous_fst)).prodMk (unitInterval.continuous_symm.comp continuous_snd)))
      (fun q => fiberPathMapAt f τ hτ n q)
      (show Continuous fun p : (fiber f).space n × I => Hom.app τ n (p.1.1.2 p.2) from
        (Hom.app τ n).continuous.comp (continuous_eval.comp ((continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))))⟩

/-- The difference loop of a point of the homotopy fibre is the reversed path of the point
followed by its image under `τ`. -/
theorem fiberDiffApp_apply (n : ℕ) (q : (fiber f).space n) :
    fiberDiffApp f τ hτ n q = (fiberPathAt f n q).symm.trans (fiberPathMapAt f τ hτ n q) := rfl

/-- The difference loop of the homotopy fibre of `f : X → Y` for a self-map `τ` of `Y` with
`τ ∘ f = f`: the map of spectra `fib f → ΩY` sending a point `(x, γ)` to the loop
`γ⁻¹ * (τ ∘ γ)`. -/
def fiberDiff : fiber f ⟶ Y.loop where
  app n := fiberDiffApp f τ hτ n
  app_base n := Path.ext (funext fun t => by
    rw [fiberDiffApp_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact τ.app_base n)
  app_structMap n s q := Path.ext (funext fun t => by
    rw [fiberDiffApp_apply, Path.trans_apply]
    show _ = Y.structMap n (s, (fiberDiffApp f τ hτ n q : Path (Y.base n) (Y.base n)) t)
    rw [fiberDiffApp_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact τ.app_structMap n s _)

/-- On the loops of `Y`, included in the homotopy fibre, the difference loop of a loop `a` is
`a⁻¹ * (τ ∘ a)`. -/
theorem fiberIncl_fiberDiff :
    fiberIncl f ≫ fiberDiff f τ hτ = prodLift (loopInv Y) (loopMap τ) ≫ loopMul Y :=
  hom_ext fun n a => Path.ext (funext fun t => by
    show (fiberDiffApp f τ hτ n (Hom.app (fiberIncl f) n a) : Path (Y.base n) (Y.base n)) t =
      ((a : Path (Y.base n) (Y.base n)).symm.trans
        (Hom.app (loopMap τ) n a : Path (Y.base n) (Y.base n))) t
    rw [fiberDiffApp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl)

/-- For an involution `τ` of `Y` with `τ ∘ f = f`, the map that `τ` induces on the homotopy fibre
of `f` reverses the difference loops. -/
theorem fiberMap_fiberDiff (hττ : τ ≫ τ = 𝟙 Y) (h : f ≫ τ = 𝟙 X ≫ f) :
    fiberMap (𝟙 X) τ h ≫ fiberDiff f τ hτ = fiberDiff f τ hτ ≫ loopInv Y :=
  hom_ext fun n q => Path.ext (funext fun t => by
    show (fiberDiffApp f τ hτ n (Hom.app (fiberMap (𝟙 X) τ h) n q) :
        Path (Y.base n) (Y.base n)) t =
      (fiberDiffApp f τ hτ n q : Path (Y.base n) (Y.base n)).symm t
    rw [fiberDiffApp_apply, fiberDiffApp_apply, Path.trans_symm, Path.trans_apply,
      Path.trans_apply]
    split_ifs with ht
    · rfl
    · rw [Path.symm_symm]
      exact congrArg (fun φ : Y ⟶ Y => Hom.app φ n (q.1.2 ⟨2 * (t : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩)) hττ)

/-- The concatenation of the loops of two maps into a loop spectrum induces the product of the
two induced homomorphisms of homotopy groups. -/
theorem homotopyGroupMap_prodLift_loopMul {A Z : SequentialSpectrum.{u}} (a b : A ⟶ Z.loop)
    (n : ℤ) (x : A.homotopyGroup n) :
    (prodLift a b ≫ loopMul Z).homotopyGroupMap n x =
      a.homotopyGroupMap n x * b.homotopyGroupMap n x := by
  have h := hoHomotopyGroupCommGrp_map_add n (toHomotopyCategory.map a) (toHomotopyCategory.map b) x
  rw [map_add_map_loop] at h
  exact h

/-- On the homotopy groups, the difference loop of the class of a loop `a` of `Y` is
`a⁻¹ * τ a`. -/
theorem homotopyGroupMap_fiberDiff_fiberIncl (n : ℤ) (a : Y.loop.homotopyGroup n) :
    (fiberDiff f τ hτ).homotopyGroupMap n ((fiberIncl f).homotopyGroupMap n a) =
      a⁻¹ * (loopMap τ).homotopyGroupMap n a := by
  rw [← Hom.homotopyGroupMap_comp, fiberIncl_fiberDiff, homotopyGroupMap_prodLift_loopMul,
    homotopyGroupMap_loopInv]

/-- On the homotopy groups, the map that an involution `τ` of `Y` with `τ ∘ f = f` induces on the
homotopy fibre of `f` inverts the difference loops. -/
theorem homotopyGroupMap_fiberDiff_fiberMap (hττ : τ ≫ τ = 𝟙 Y) (h : f ≫ τ = 𝟙 X ≫ f) (n : ℤ)
    (z : (fiber f).homotopyGroup n) :
    (fiberDiff f τ hτ).homotopyGroupMap n ((fiberMap (𝟙 X) τ h).homotopyGroupMap n z) =
      ((fiberDiff f τ hτ).homotopyGroupMap n z)⁻¹ := by
  rw [← Hom.homotopyGroupMap_comp, fiberMap_fiberDiff f τ hτ hττ h, Hom.homotopyGroupMap_comp,
    homotopyGroupMap_loopInv]

end SequentialSpectrum

namespace GSpectrum

open SequentialSpectrum

/-- The middle point `1/2` of the interval, the point of the sphere `S^σ = [0, 1]/{0, 1}` other
than the base point that the reflection `t ↦ 1 - t` fixes. -/
def signHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The reflection of the interval fixes its middle point. -/
theorem signReflection_signHalf (g : ℤˣ) : signReflection g signHalf = signHalf := by
  rw [signReflection_apply]
  split_ifs
  · rfl
  · exact Subtype.ext (by rw [unitInterval.coe_symm_eq]; norm_num [signHalf])

/-- The Euler class of the sign representation `σ` of `ℤ/2`, for a naive `ℤ/2`-spectrum `X`: the
equivariant map `X → X ∧ S^σ`, `x ↦ [x, 1/2]`, induced by the inclusion `S⁰ → S^σ` of the two
points of the sphere of the sign representation that the group fixes. -/
def eulerSign (X : GSpectrum.{0} ℤˣ) : X ⟶ X.smashSign where
  hom :=
    { app := fun _ => ⟨fun x => Quot.mk _ (x, signHalf),
        continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩
      app_base := fun _ => X.toSequentialSpectrum.smashSpace_eq_base 0 (Or.inl rfl)
      app_structMap := fun _ _ _ => rfl }
  hom_act _ g _ := congrArg (Quot.mk _) (Prod.ext rfl (signReflection_signHalf g).symm)

variable (J : SequentialSpectrum.{0})

/-- The reflection `[x, t] ↦ [x, 1 - t]` of the circle coordinate of the suspension `J ∧ S¹`: the
action of `-1` on `J ∧ S^σ`, for the trivial involution on `J`. -/
def suspensionReflect : J.suspension ⟶ J.suspension :=
  ((trivial ℤˣ).obj J).smashSign.actMap (-1)

/-- The reflection of the circle coordinate sends the class `[x, t]` to `[x, 1 - t]`. -/
theorem suspensionReflect_app_mk (n : ℕ) (x : J.space n) (t : I) :
    Hom.app (suspensionReflect J) n (J.suspensionMk n (x, t)) =
      J.suspensionMk n (x, unitInterval.symm t) :=
  congrArg (fun u => J.suspensionMk n (x, u)) (signReflection_apply (-1) t)

/-- The map `e : J → J ∧ S¹`, `x ↦ [x, 1/2]`, underlying the Euler class of the sign
representation for the trivial involution on `J`. -/
def eulerMap : J ⟶ J.suspension :=
  (eulerSign ((trivial ℤˣ).obj J)).hom

/-- The reflection of the circle coordinate fixes the image of the Euler class. -/
theorem eulerMap_suspensionReflect : eulerMap J ≫ suspensionReflect J = eulerMap J :=
  SequentialSpectrum.hom_ext fun n x =>
    ((eulerSign ((trivial ℤˣ).obj J)).hom_act n (-1) x).symm

/-- The reflection of the circle coordinate is an involution. -/
theorem suspensionReflect_suspensionReflect :
    suspensionReflect J ≫ suspensionReflect J = 𝟙 J.suspension :=
  SequentialSpectrum.hom_ext fun n z =>
    ((((trivial ℤˣ).obj J).smashSign.act_mul n (-1) (-1) z).symm.trans
      ((congrArg (fun g => ((trivial ℤˣ).obj J).smashSign.act n g z)
        (show (-1 : ℤˣ) * -1 = 1 by decide)).trans
          (((trivial ℤˣ).obj J).smashSign.act_one n z)))

/-- On the loops `u ↦ [x, u]` of `J ∧ S¹` the reflection of the circle coordinate is the reversal
of loops. -/
theorem loopUnit_loopMap_suspensionReflect :
    J.loopUnit ≫ loopMap (suspensionReflect J) = J.loopUnit ≫ loopInv J.suspension :=
  SequentialSpectrum.hom_ext fun n x => Path.ext (funext fun t =>
    suspensionReflect_app_mk J n x t)

/-- The point `(1 - u)/2` of the interval: the arc `u ↦ (1 - u)/2` runs from the middle point
`1/2` to the end point `0`. -/
def lowerArc (u : I) : I :=
  ⟨(1 - (u : ℝ)) / 2, by have := u.2.2; linarith, by have := u.2.1; linarith⟩

/-- The arc `u ↦ (1 - u)/2` is continuous. -/
theorem continuous_lowerArc : Continuous lowerArc :=
  Continuous.subtype_mk ((continuous_const.sub continuous_subtype_val).div_const 2) _

/-- The arc `u ↦ (1 - u)/2` starts at the middle point. -/
theorem lowerArc_zero : lowerArc 0 = signHalf := Subtype.ext (by norm_num [lowerArc, signHalf])

/-- The arc `u ↦ (1 - u)/2` ends at `0`. -/
theorem lowerArc_one : lowerArc 1 = 0 := Subtype.ext (by norm_num [lowerArc])

/-- A section of the projection of the homotopy fibre of the Euler class `e : J → J ∧ S¹`: a
point `x` goes to `[x, 1/2]` with the arc `u ↦ [x, (1 - u)/2]` from `[x, 1/2]` to the base
point `[x, 0]`. It is a null-homotopy of `e` as a map of spectra; the reflection of the circle
coordinate takes it to the null-homotopy through the arcs `u ↦ [x, (1 + u)/2]`. -/
def eulerSection : J ⟶ fiber (eulerMap J) where
  app n :=
    ⟨fun x => ⟨(x, ⟨fun u => J.suspensionMk n (x, lowerArc u),
        (J.suspensionMk n).continuous.comp (continuous_const.prodMk continuous_lowerArc)⟩),
        congrArg (fun u => J.suspensionMk n (x, u)) lowerArc_zero,
        J.suspensionMk_eq_base (Or.inr (Or.inl lowerArc_one))⟩,
      Continuous.subtype_mk (continuous_id.prodMk
        (ContinuousMap.continuous_of_continuous_uncurry
          (fun x : J.space n => (⟨fun u => J.suspensionMk n (x, lowerArc u),
            (J.suspensionMk n).continuous.comp (continuous_const.prodMk continuous_lowerArc)⟩ :
              C(I, J.suspension.space n)))
          (show Continuous fun p : J.space n × I => J.suspensionMk n (p.1, lowerArc p.2) from
            (J.suspensionMk n).continuous.comp
              (continuous_fst.prodMk (continuous_lowerArc.comp continuous_snd))))) _⟩
  app_base _ := ContinuousMap.MappingFiber.ext rfl fun _ =>
    J.suspensionMk_eq_base (Or.inl rfl)
  app_structMap _ _ _ := ContinuousMap.MappingFiber.ext rfl fun _ => rfl

/-- The section lifts the identity of `J`. -/
theorem eulerSection_fiberProj : eulerSection J ≫ fiberProj (eulerMap J) = 𝟙 J := rfl

/-- The difference loop of the section at a point `x`, for the reflection of the circle
coordinate, is the loop `u ↦ [x, u]`: the two arcs from `[x, 1/2]` to the base point make up the
circle of `x`. -/
theorem eulerSection_fiberDiff :
    eulerSection J ≫ fiberDiff (eulerMap J) (suspensionReflect J)
      (eulerMap_suspensionReflect J) = J.loopUnit :=
  SequentialSpectrum.hom_ext fun n x => Path.ext (funext fun t => by
    show (fiberDiffApp (eulerMap J) (suspensionReflect J) (eulerMap_suspensionReflect J) n
        (Hom.app (eulerSection J) n x) : Path (J.suspension.base n) (J.suspension.base n)) t =
      J.suspensionMk n (x, t)
    rw [fiberDiffApp_apply, Path.trans_apply]
    split_ifs with ht
    · exact congrArg (fun u => J.suspensionMk n (x, u))
        (Subtype.ext (by simp [lowerArc, unitInterval.coe_symm_eq]))
    · exact (suspensionReflect_app_mk J n x _).trans
        (congrArg (fun u => J.suspensionMk n (x, u))
          (Subtype.ext (by simp [lowerArc, unitInterval.coe_symm_eq]; ring))))

/-- The involution of the homotopy fibre of the Euler class `e : J → J ∧ S¹`, for the trivial
involution on `J` and the reflection of the circle coordinate on `J ∧ S¹`: a point `(x, γ)` goes
to `(x, ρ ∘ γ)`. -/
def eulerFiberAct : fiber (eulerMap J) ⟶ fiber (eulerMap J) :=
  fiberMap (((trivial ℤˣ).obj J).actMap (-1)) (suspensionReflect J)
    (SequentialSpectrum.hom_ext fun n x =>
      ((eulerSign ((trivial ℤˣ).obj J)).hom_act n (-1) x).symm)

/-- The difference loop of the homotopy fibre of the Euler class `e : J → J ∧ S¹` for the
reflection `ρ` of the circle coordinate: the map `fib e → Ω (J ∧ S¹)`, `(x, γ) ↦ γ⁻¹ * (ρ ∘ γ)`. -/
def eulerDiff : fiber (eulerMap J) ⟶ J.suspension.loop :=
  fiberDiff (eulerMap J) (suspensionReflect J) (eulerMap_suspensionReflect J)

variable (n : ℤ)

/-- The involution of the homotopy fibre of the Euler class inverts the difference loops. -/
theorem homotopyGroupMap_eulerDiff_eulerFiberAct (z : (fiber (eulerMap J)).homotopyGroup n) :
    (eulerDiff J).homotopyGroupMap n ((eulerFiberAct J).homotopyGroupMap n z) =
      ((eulerDiff J).homotopyGroupMap n z)⁻¹ :=
  homotopyGroupMap_fiberDiff_fiberMap (eulerMap J) (suspensionReflect J)
    (eulerMap_suspensionReflect J) (suspensionReflect_suspensionReflect J)
    ((eulerMap_suspensionReflect J).trans (Category.id_comp _).symm) n z

/-- The reflection of the circle coordinate inverts the homotopy groups of `Ω (J ∧ S¹)`. -/
theorem homotopyGroupMap_loopMap_suspensionReflect (a : J.suspension.loop.homotopyGroup n) :
    (loopMap (suspensionReflect J)).homotopyGroupMap n a = a⁻¹ :=
  homotopyGroupMap_eq_inv_of_loopUnit_comp J _ (loopUnit_loopMap_suspensionReflect J) n a

/-- The difference loop of the class of a loop `a` of `J ∧ S¹` is `a⁻²`. -/
theorem homotopyGroupMap_eulerDiff_fiberIncl (a : J.suspension.loop.homotopyGroup n) :
    (eulerDiff J).homotopyGroupMap n ((fiberIncl (eulerMap J)).homotopyGroupMap n a) =
      a⁻¹ * a⁻¹ := by
  rw [eulerDiff, homotopyGroupMap_fiberDiff_fiberIncl, homotopyGroupMap_loopMap_suspensionReflect]

/-- The difference loop of the section, on a class `s` of `π_n J`, is the image of `s` under the
isomorphism `π_n J → π_n (Ω (J ∧ S¹))`. -/
theorem homotopyGroupMap_eulerDiff_eulerSection (s : J.homotopyGroup n) :
    (eulerDiff J).homotopyGroupMap n ((eulerSection J).homotopyGroupMap n s) =
      J.loopUnit.homotopyGroupMap n s := by
  rw [← Hom.homotopyGroupMap_comp, eulerDiff, eulerSection_fiberDiff]

/-- The section lifts every class of `π_n J` to the homotopy fibre. -/
theorem homotopyGroupMap_fiberProj_eulerSection (s : J.homotopyGroup n) :
    (fiberProj (eulerMap J)).homotopyGroupMap n ((eulerSection J).homotopyGroupMap n s) = s := by
  rw [← Hom.homotopyGroupMap_comp, eulerSection_fiberProj, Hom.homotopyGroupMap_id]

/-- The involution of the homotopy fibre of the Euler class covers the identity of `J`. -/
theorem homotopyGroupMap_fiberProj_eulerFiberAct (z : (fiber (eulerMap J)).homotopyGroup n) :
    (fiberProj (eulerMap J)).homotopyGroupMap n ((eulerFiberAct J).homotopyGroupMap n z) =
      (fiberProj (eulerMap J)).homotopyGroupMap n z := by
  rw [← Hom.homotopyGroupMap_comp]
  rfl

/-- The involution of the homotopy fibre of the Euler class inverts the classes of the loops of
`J ∧ S¹`. -/
theorem homotopyGroupMap_eulerFiberAct_fiberIncl (a : J.suspension.loop.homotopyGroup n) :
    (eulerFiberAct J).homotopyGroupMap n ((fiberIncl (eulerMap J)).homotopyGroupMap n a) =
      (fiberIncl (eulerMap J)).homotopyGroupMap n a⁻¹ := by
  have key : fiberIncl (eulerMap J) ≫ eulerFiberAct J =
      loopMap (suspensionReflect J) ≫ fiberIncl (eulerMap J) :=
    fiberIncl_fiberMap _ _ _
  rw [← Hom.homotopyGroupMap_comp, key, Hom.homotopyGroupMap_comp,
    homotopyGroupMap_loopMap_suspensionReflect]

variable {J n}

/-- If `π_n J` has no element of order two, neither has `π_n (Ω (J ∧ S¹))`. -/
theorem eq_one_of_mul_self_eq_one_loop (H : ∀ c : J.homotopyGroup n, c * c = 1 → c = 1)
    (w : J.suspension.loop.homotopyGroup n) (hw : w * w = 1) : w = 1 := by
  obtain ⟨b, rfl⟩ := (J.weakEquivalences_loopUnit n).2 w
  rw [← map_mul] at hw
  rw [H b ((J.weakEquivalences_loopUnit n).1 (hw.trans (map_one _).symm)), map_one]

/-- When `π_n J` has no element of order two, the loops of `J ∧ S¹` act freely on the classes of
the homotopy fibre of the Euler class: the inclusion of the loops is injective on `π_n`. -/
theorem injective_homotopyGroupMap_fiberIncl_eulerMap
    (H : ∀ c : J.homotopyGroup n, c * c = 1 → c = 1) :
    Function.Injective ((fiberIncl (eulerMap J)).homotopyGroupMap n) := by
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  have h := homotopyGroupMap_eulerDiff_fiberIncl J n a
  rw [ha, map_one] at h
  exact inv_eq_one.1 (eq_one_of_mul_self_eq_one_loop H a⁻¹ h.symm)

/-- When `π_n J` has no element of order two, the involution of the homotopy fibre of the Euler
class moves the section on a class `s` of `π_n J` by the class of `s` in `π_n (Ω (J ∧ S¹))`: the
involution exchanges the two null-homotopies of the Euler class, which differ by the loops
`u ↦ [x, u]`. -/
theorem homotopyGroupMap_eulerFiberAct_eulerSection
    (H : ∀ c : J.homotopyGroup n, c * c = 1 → c = 1) (s : J.homotopyGroup n) :
    (eulerFiberAct J).homotopyGroupMap n ((eulerSection J).homotopyGroupMap n s) =
      (fiberIncl (eulerMap J)).homotopyGroupMap n (J.loopUnit.homotopyGroupMap n s) *
        (eulerSection J).homotopyGroupMap n s := by
  obtain ⟨w, hw⟩ := exists_homotopyGroupMap_fiberIncl_eq (eulerMap J) n
    ((eulerFiberAct J).homotopyGroupMap n ((eulerSection J).homotopyGroupMap n s) *
      ((eulerSection J).homotopyGroupMap n s)⁻¹)
    (by rw [map_mul, map_inv, homotopyGroupMap_fiberProj_eulerFiberAct, mul_inv_cancel])
  have h1 := eq_mul_inv_iff_mul_eq.1 hw
  have h2 := congrArg ((eulerDiff J).homotopyGroupMap n) h1
  rw [map_mul, homotopyGroupMap_eulerDiff_fiberIncl, homotopyGroupMap_eulerDiff_eulerFiberAct,
    homotopyGroupMap_eulerDiff_eulerSection] at h2
  have h3 : w * (J.loopUnit.homotopyGroupMap n s)⁻¹ = 1 :=
    eq_one_of_mul_self_eq_one_loop H _ (by
      rw [mul_mul_mul_comm, ← mul_inv_rev, mul_inv_eq_one]
      have h4 := congrArg (fun v => w * w * v * J.loopUnit.homotopyGroupMap n s) h2
      simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one] at h4
      exact h4.symm)
  rw [← h1, mul_inv_eq_one.1 h3]

end GSpectrum

