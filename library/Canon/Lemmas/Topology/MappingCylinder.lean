/-
The mapping cylinder of a map: its points, its maps, and its shape for a homeomorphism.
-/
import Canon.Topology.MappingCylinder
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# The mapping cylinder of a map

The mapping cylinder `MappingCylinder f` of `f : X → Y` receives the cylinder `[0, 1] × X`
(`MappingCylinder.cyl`) and the target `Y` (`MappingCylinder.top`), and the only identifications
are those of `(1, x)` with `f x`.

## Main definitions and statements

* `MappingCylinder.cyl_one`, `MappingCylinder.cyl_eq_top_iff`, `MappingCylinder.cyl_eq_cyl_iff`,
  `MappingCylinder.top_injective`: the points of the mapping cylinder.
* `MappingCylinder.lift`, `MappingCylinder.continuous_iff`: maps out of the mapping cylinder are
  pairs of compatible maps of the cylinder and of the target, and such a map is continuous exactly
  when both parts are.
* `MappingCylinder.homeomorphProd`: the mapping cylinder of a homeomorphism `e : X ≃ₜ Y` is the
  cylinder `[0, 1] × X`, the point `y` of the target being the point `(1, e⁻¹ y)`.
* `MappingCylinder.exists_homeomorph_of_isotopy`: isotopic homeomorphisms have homeomorphic mapping
  cylinders, by a homeomorphism which is the identity on both ends.
-/

open Function

universe u v w

namespace MappingCylinder

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map of the cylinder `[0, 1] × X` to the mapping cylinder of `f`. -/
def cyl (f : X → Y) (p : unitInterval × X) : MappingCylinder f :=
  Quot.mk _ (Sum.inl p)

/-- The inclusion of the target `Y` in the mapping cylinder of `f`. -/
def top (f : X → Y) (y : Y) : MappingCylinder f :=
  Quot.mk _ (Sum.inr y)

variable {f : X → Y}

/-- **The gluing.**  The point `(1, x)` of the cylinder is the point `f x` of the target. -/
theorem cyl_one (f : X → Y) (x : X) : cyl f (1, x) = top f (f x) :=
  Quot.sound ⟨x, rfl, rfl⟩

/-- Every point of the mapping cylinder comes from the cylinder or from the target. -/
theorem ind {P : MappingCylinder f → Prop} (hc : ∀ p, P (cyl f p)) (ht : ∀ y, P (top f y))
    (z : MappingCylinder f) : P z := by
  induction z using Quot.ind with
  | mk a =>
    cases a with
    | inl p => exact hc p
    | inr y => exact ht y

/-- The map out of the mapping cylinder given by a map `h` of the cylinder and a map `k` of the
target that agree along the gluing. -/
def lift {Z : Type w} (h : unitInterval × X → Z) (k : Y → Z) (hk : ∀ x, h (1, x) = k (f x)) :
    MappingCylinder f → Z :=
  Quot.lift (Sum.elim h k) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    exact hk x)

/-- The lifted map on the cylinder. -/
@[simp]
theorem lift_cyl {Z : Type w} (h : unitInterval × X → Z) (k : Y → Z)
    (hk : ∀ x, h (1, x) = k (f x)) (p : unitInterval × X) : lift h k hk (cyl f p) = h p :=
  rfl

/-- The lifted map on the target. -/
@[simp]
theorem lift_top {Z : Type w} (h : unitInterval × X → Z) (k : Y → Z)
    (hk : ∀ x, h (1, x) = k (f x)) (y : Y) : lift h k hk (top f y) = k y :=
  rfl

/-- The cylinder maps continuously to the mapping cylinder. -/
theorem continuous_cyl (f : X → Y) : Continuous (cyl f) :=
  continuous_quot_mk.comp continuous_inl

/-- The target maps continuously to the mapping cylinder. -/
theorem continuous_top (f : X → Y) : Continuous (top f) :=
  continuous_quot_mk.comp continuous_inr

/-- **The quotient topology.**  A map out of the mapping cylinder is continuous exactly when it
is continuous on the cylinder and on the target. -/
theorem continuous_iff {Z : Type w} [TopologicalSpace Z] {g : MappingCylinder f → Z} :
    Continuous g ↔ Continuous (fun p => g (cyl f p)) ∧ Continuous fun y => g (top f y) := by
  constructor
  · exact fun h => ⟨h.comp (continuous_cyl f), h.comp (continuous_top f)⟩
  · rintro ⟨h1, h2⟩
    refine isQuotientMap_quot_mk.continuous_iff.2 ?_
    exact continuous_sum_dom.2 ⟨h1, h2⟩

/-- The map out of the mapping cylinder given by two continuous maps is continuous. -/
theorem continuous_lift {Z : Type w} [TopologicalSpace Z] {h : unitInterval × X → Z} {k : Y → Z}
    (hk : ∀ x, h (1, x) = k (f x)) (hh : Continuous h) (hc : Continuous k) :
    Continuous (lift h k hk) :=
  continuous_iff.2 ⟨hh, hc⟩

/-- The height of a point of the mapping cylinder: the parameter on the cylinder, and `1` on the
target. -/
def height (f : X → Y) : MappingCylinder f → unitInterval :=
  lift (fun p => p.1) (fun _ => 1) fun _ => rfl

/-- The retraction of the mapping cylinder onto the target: it sends `(t, x)` to `f x`. -/
def retraction (f : X → Y) : MappingCylinder f → Y :=
  lift (fun p => f p.2) id fun _ => rfl

/-- The point of `X` under a point of the cylinder below the height `1`, and nothing for the
points of the target. -/
noncomputable def base (f : X → Y) : MappingCylinder f → Option X := by
  classical
  exact lift (fun p => if p.1 = 1 then none else some p.2) (fun _ => none) fun x => if_pos rfl

/-- Below the height `1` the point of `X` under a point of the cylinder is recovered. -/
theorem base_cyl_of_ne {p : unitInterval × X} (hp : p.1 ≠ 1) : base f (cyl f p) = some p.2 := by
  classical
  exact if_neg hp

/-- The retraction is continuous when `f` is. -/
theorem continuous_retraction (hf : Continuous f) : Continuous (retraction f) :=
  continuous_lift _ (hf.comp continuous_snd) continuous_id

/-- The inclusion of the target is injective. -/
theorem top_injective (f : X → Y) : Injective (top f) := fun y y' h => by
  have := congrArg (retraction f) h
  exact this

/-- A point of the cylinder is a point of the target only at the height `1`, where `(1, x)` is
the point `f x`. -/
theorem cyl_eq_top_iff {t : unitInterval} {x : X} {y : Y} :
    cyl f (t, x) = top f y ↔ t = 1 ∧ f x = y := by
  constructor
  · intro h
    have h1 : t = 1 := congrArg (height f) h
    exact ⟨h1, congrArg (retraction f) h⟩
  · rintro ⟨rfl, rfl⟩
    exact cyl_one f x

/-- Two points of the cylinder give the same point of the mapping cylinder only if they are equal
or both lie at the height `1` over points with the same image. -/
theorem cyl_eq_cyl_iff {p q : unitInterval × X} :
    cyl f p = cyl f q ↔ p = q ∨ (p.1 = 1 ∧ q.1 = 1 ∧ f p.2 = f q.2) := by
  constructor
  · intro h
    have h1 : p.1 = q.1 := congrArg (height f) h
    by_cases hp : p.1 = 1
    · exact Or.inr ⟨hp, h1 ▸ hp, congrArg (retraction f) h⟩
    · have h2 := congrArg (base f) h
      rw [base_cyl_of_ne hp, base_cyl_of_ne (h1 ▸ hp)] at h2
      exact Or.inl (Prod.ext h1 (Option.some.inj h2))
  · rintro (rfl | ⟨hp, hq, h⟩)
    · rfl
    · obtain ⟨t, x⟩ := p
      obtain ⟨t', x'⟩ := q
      obtain rfl : t = 1 := hp
      obtain rfl : t' = 1 := hq
      rw [cyl_one, cyl_one]
      exact congrArg (top f) h

/-- The bottom end of the cylinder is disjoint from the target. -/
theorem cyl_zero_ne_top (x : X) (y : Y) : cyl f (0, x) ≠ top f y := fun h =>
  zero_ne_one (cyl_eq_top_iff.1 h).1

/-- The bottom end `x ↦ (0, x)` of the mapping cylinder is injective. -/
theorem cyl_zero_injective (f : X → Y) : Injective fun x => cyl f (0, x) := fun x x' h => by
  rcases cyl_eq_cyl_iff.1 h with h | h
  · exact (Prod.ext_iff.1 h).2
  · exact absurd h.1 zero_ne_one

/-- The target is embedded in the mapping cylinder of a continuous map. -/
theorem isEmbedding_top (hf : Continuous f) : Topology.IsEmbedding (top f) :=
  Function.LeftInverse.isEmbedding (f := retraction f) (fun _ => rfl)
    (continuous_retraction hf) (continuous_top f)

/-! ### The mapping cylinder of a homeomorphism -/

/-- **The mapping cylinder of a homeomorphism is a cylinder.**  For a homeomorphism `e` from `X`
to `Y` the mapping cylinder is the cylinder `[0, 1] × X`; the point `y` of the target is the
point `(1, e⁻¹ y)` of its end. -/
def homeomorphProd (e : X ≃ₜ Y) : MappingCylinder e ≃ₜ unitInterval × X where
  toFun := lift id (fun y => (1, e.symm y)) fun x => by simp
  invFun := cyl e
  left_inv z := by
    induction z using ind with
    | hc p => rfl
    | ht y =>
      rw [lift_top, cyl_one, e.apply_symm_apply]
  right_inv _ := rfl
  continuous_toFun := continuous_lift _ continuous_id (by fun_prop)
  continuous_invFun := continuous_cyl e

/-- The cylinder of a homeomorphism, on the points of the cylinder. -/
@[simp]
theorem homeomorphProd_cyl (e : X ≃ₜ Y) (p : unitInterval × X) :
    homeomorphProd e (cyl e p) = p :=
  rfl

/-- The cylinder of a homeomorphism, on the points of the target. -/
@[simp]
theorem homeomorphProd_top (e : X ≃ₜ Y) (y : Y) : homeomorphProd e (top e y) = (1, e.symm y) :=
  rfl

/-- **Isotopic homeomorphisms have the same mapping cylinder.**  Let `G` be a homeomorphism of
the cylinder `[0, 1] × X` which is the identity on the bottom end and sends the point `(1, x)`
of the top end to `(1, ψ⁻¹ (φ x))`: an isotopy from the identity to `ψ⁻¹ ∘ φ`, if it preserves
the levels.  Then the mapping cylinders of `φ` and `ψ` are homeomorphic by a homeomorphism which
is the identity on the bottom end and on the target. -/
theorem exists_homeomorph_of_isotopy (φ ψ : X ≃ₜ Y)
    (G : unitInterval × X ≃ₜ unitInterval × X) (h0 : ∀ x, G (0, x) = (0, x))
    (h1 : ∀ x, G (1, x) = (1, ψ.symm (φ x))) :
    ∃ e : MappingCylinder φ ≃ₜ MappingCylinder ψ,
      (∀ x, e (cyl φ (0, x)) = cyl ψ (0, x)) ∧ ∀ y, e (top φ y) = top ψ y := by
  have hG : ∀ x, cyl ψ (G (1, x)) = top ψ (φ x) := fun x => by
    rw [h1, cyl_one, ψ.apply_symm_apply]
  have hG' : ∀ x, cyl φ (G.symm (1, x)) = top φ (ψ x) := fun x => by
    have : G.symm (1, x) = (1, φ.symm (ψ x)) := by
      rw [Homeomorph.symm_apply_eq, h1, φ.apply_symm_apply, ψ.symm_apply_apply]
    rw [this, cyl_one, φ.apply_symm_apply]
  refine ⟨⟨⟨lift (fun p => cyl ψ (G p)) (top ψ) hG, lift (fun p => cyl φ (G.symm p)) (top φ) hG',
    fun z => ?_, fun z => ?_⟩, ?_, ?_⟩, fun x => ?_, fun y => rfl⟩
  · induction z using ind with
    | hc p => simp
    | ht y => rfl
  · induction z using ind with
    | hc p => simp
    | ht y => rfl
  · exact continuous_lift hG ((continuous_cyl ψ).comp G.continuous) (continuous_top ψ)
  · exact continuous_lift hG' ((continuous_cyl φ).comp G.symm.continuous) (continuous_top φ)
  · show cyl ψ (G (0, x)) = cyl ψ (0, x)
    rw [h0]

/-- **Isotopic homeomorphisms of a compact Hausdorff space have the same mapping cylinder.**
Let `F t` be a family of homeomorphisms of the compact Hausdorff space `X`, one for each real
time, such that `(t, x) ↦ F t x` is continuous, with `F 0 = φ` and `F 1 = ψ`.  Then the mapping
cylinders of `φ` and `ψ` are homeomorphic by a homeomorphism which is the identity on the bottom
end and on the target. -/
theorem exists_homeomorph_of_family [CompactSpace X] [T2Space X] {φ ψ : X ≃ₜ X}
    (F : ℝ → X ≃ₜ X) (hF : Continuous fun p : ℝ × X => F p.1 p.2) (h0 : F 0 = φ)
    (h1 : F 1 = ψ) :
    ∃ e : MappingCylinder φ ≃ₜ MappingCylinder ψ,
      (∀ x, e (cyl φ (0, x)) = cyl ψ (0, x)) ∧ ∀ y, e (top φ y) = top ψ y := by
  subst h0 h1
  let G₀ : unitInterval × X ≃ unitInterval × X :=
    { toFun := fun p => (p.1, (F 1).symm (F (1 - (p.1 : ℝ)) p.2))
      invFun := fun p => (p.1, (F (1 - (p.1 : ℝ))).symm (F 1 p.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hG₀ : Continuous G₀ := by
    refine continuous_fst.prodMk ((F 1).symm.continuous.comp ?_)
    exact hF.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd)
  refine exists_homeomorph_of_isotopy (F 0) (F 1) (hG₀.homeoOfEquivCompactToT2 (f := G₀))
    (fun x => ?_) fun x => ?_
  · show (0, (F 1).symm (F (1 - ((0 : unitInterval) : ℝ)) x)) = ((0 : unitInterval), x)
    simp
  · show (1, (F 1).symm (F (1 - ((1 : unitInterval) : ℝ)) x)) = ((1 : unitInterval), _)
    simp

end MappingCylinder
