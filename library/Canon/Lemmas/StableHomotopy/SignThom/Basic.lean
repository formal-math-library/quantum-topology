import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix

/-!
# The Thom spectrum of `1 - σ` over the projective spaces

Over the projective space of the lines of `ℝ^{n+1}` the virtual bundle `1 - σ` of the sign
representation `σ` of `ℤ/2` is, up to a trivial bundle, the complement of the line.  On the double
cover by the sphere `S^n` this is the tangent bundle, on which `-1` acts by `(y, v) ↦ (-y, v)`.  The
Thom spaces of these bundles form a naive `ℤ/2`-spectrum.

## Main definitions

* `GSpectrum.signThom`: the `ℤ/2`-spectrum `{Thom(S^n; TS^n)}`.
-/

open CategoryTheory Matrix
open scoped unitInterval

namespace GSpectrum

namespace SignThom

/-- The unit disc bundle, for the supremum norm, of the tangent bundle of the sphere `S^n`: the
pairs of a unit vector `y` of `ℝ^{n+1}` and a vector `v` orthogonal to it. -/
def Disc (n : ℕ) : Type :=
  {q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) // q.1 ⬝ᵥ q.1 = 1 ∧ q.1 ⬝ᵥ q.2 = 0 ∧ ∀ i, |q.2 i| ≤ 1}

instance (n : ℕ) : TopologicalSpace (Disc n) := instTopologicalSpaceSubtype

/-- The Thom space of the tangent bundle of `S^n`: the disc bundle and a point, to which the vectors
of norm one are glued. -/
def Space (n : ℕ) : Type :=
  Quot fun a b : Disc n ⊕ Unit => ∃ q : Disc n, a = .inl q ∧ b = .inr () ∧ ∃ i, |q.1.2 i| = 1

instance (n : ℕ) : TopologicalSpace (Space n) := instTopologicalSpaceQuot

variable {n : ℕ}

/-- The class of a point of the disc bundle. -/
def mk (q : Disc n) : Space n := Quot.mk _ (.inl q)

/-- The point at infinity. -/
def base : Space n := Quot.mk _ (.inr ())

/-- The vectors of norm one are at infinity. -/
theorem mk_eq_base {q : Disc n} (h : ∃ i, |q.1.2 i| = 1) : mk q = base :=
  Quot.sound ⟨q, rfl, rfl, h⟩

theorem continuous_mk : Continuous (mk : Disc n → Space n) :=
  continuous_quot_mk.comp continuous_inl

/-- A map out of the Thom space. -/
def lift {Y : Type*} (f : Disc n → Y) (y₀ : Y) (h : ∀ q : Disc n, (∃ i, |q.1.2 i| = 1) → f q = y₀) :
    Space n → Y :=
  Quot.lift (Sum.elim f fun _ => y₀) (by rintro _ _ ⟨q, rfl, rfl, hq⟩; exact h q hq)

/-- A map out of `A × Thom(S^n; TS^n)` is continuous if it is so on the disc bundle and at
infinity. -/
theorem continuous_of_comp_mk {A Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace Y] {f : A × Space n → Y}
    (hf : Continuous fun p : A × Disc n => f (p.1, mk p.2))
    (hb : Continuous fun a => f (a, base)) : Continuous f := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have hc : Continuous fun x : (A × Disc n) ⊕ (A × Unit) => Sum.elim
      (fun p => f (p.1, mk p.2)) (fun p => f (p.1, base)) x :=
    continuous_sum_dom.2 ⟨hf, hb.comp continuous_fst⟩
  refine (hc.comp Homeomorph.prodSumDistrib.continuous).congr ?_
  rintro ⟨a, q | q⟩ <;> rfl

/-- Every point is at infinity or comes from the disc bundle. -/
theorem induction {motive : Space n → Prop} (hq : ∀ q, motive (mk q)) (hb : motive base) (x) :
    motive x :=
  Quot.ind (Sum.rec hq fun _ => hb) x

/-- The point `(y, v)` over the sphere `S^{n+1}`, with the height `2 t - 1` in the new
coordinate. -/
def join (t : I) (q : Disc n) : Disc (n + 1) :=
  ⟨(vecCons 0 q.1.1, vecCons (2 * (t : ℝ) - 1) q.1.2), by
    refine ⟨by simpa using q.2.1, by simpa using q.2.2.1, Fin.cases ?_ fun i => ?_⟩
    · exact abs_le.2 ⟨by simpa using t.2.1, by simpa using by linarith [t.2.2]⟩
    · simpa using q.2.2.2 i⟩

/-- The action of `ℤ/2`, through the antipodal map of the sphere. -/
def translate (g : ℤˣ) (q : Disc n) : Disc n :=
  ⟨(((g : ℤ) : ℝ) • q.1.1, q.1.2), by
    refine ⟨?_, by simp [q.2.2.1], q.2.2.2⟩
    rcases Int.units_eq_one_or g with rfl | rfl <;> simpa using q.2.1⟩

theorem translate_one (q : Disc n) : translate 1 q = q :=
  Subtype.ext (Prod.ext (by simp [translate]) rfl)

theorem translate_mul (g h : ℤˣ) (q : Disc n) : translate (g * h) q = translate g (translate h q) :=
  Subtype.ext (Prod.ext (by simp [translate, mul_smul]) rfl)

theorem translate_join (g : ℤˣ) (t : I) (q : Disc n) :
    translate g (join t q) = join t (translate g q) :=
  Subtype.ext (Prod.ext (by simp [translate, join]) rfl)

theorem continuous_join : Continuous fun p : I × Disc n => join p.1 p.2 := by
  have h : Continuous fun p : I × Disc n => p.2.1 := continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk ((continuous_const.matrixVecCons h.fst).prodMk
    (Continuous.matrixVecCons ?_ h.snd)) _
  fun_prop

theorem continuous_translate (n : ℕ) : Continuous fun p : ℤˣ × Disc n => translate p.1 p.2 := by
  have h : Continuous fun p : ℤˣ × Disc n => p.2.1 := continuous_subtype_val.comp continuous_snd
  have h' : Continuous fun p : ℤˣ × Disc n => ((p.1 : ℤ) : ℝ) :=
    (continuous_of_discreteTopology (f := fun g : ℤˣ => ((g : ℤ) : ℝ))).comp continuous_fst
  exact Continuous.subtype_mk ((h'.smul h.fst).prodMk h.snd) _

/-- The structure map `S¹ ∧ Thom(S^n; TS^n) → Thom(S^{n+1}; TS^{n+1})`. -/
def structMap (n : ℕ) : C(I × Space n, Space (n + 1)) where
  toFun p := lift (fun q => mk (join p.1 q)) base
    (fun _ ⟨i, hi⟩ => mk_eq_base ⟨i.succ, by simpa [join] using hi⟩) p.2
  continuous_toFun := continuous_of_comp_mk (continuous_mk.comp continuous_join) continuous_const

/-- The action of an element of `ℤ/2` on the Thom space. -/
def act (n : ℕ) (g : ℤˣ) : Space n → Space n :=
  lift (fun q => mk (translate g q)) base fun _ h => mk_eq_base h

end SignThom

open SignThom

/-- The `ℤ/2`-spectrum of the Thom spaces of the tangent bundles of the spheres `S^n`, on which `-1`
acts by `(y, v) ↦ (-y, v)`: the equivariant Thom spectrum of the virtual bundle `1 - σ` over the
projective spaces.  The structure maps come from the inclusions `S^n ⊂ S^{n+1}`, over which the
tangent bundle gets one more dimension. -/
def signThom : GSpectrum.{0} ℤˣ where
  space := SignThom.Space
  base _ := base
  structMap := SignThom.structMap
  structMap_zero n := SignThom.induction (fun q => mk_eq_base ⟨0, by simp [join]⟩) rfl
  structMap_one n := SignThom.induction (fun q => mk_eq_base ⟨0, by norm_num [join]⟩) rfl
  structMap_base _ _ := rfl
  act := SignThom.act
  act_one n := SignThom.induction (fun q => congrArg SignThom.mk (translate_one q)) rfl
  act_mul n g h := SignThom.induction (fun q => congrArg SignThom.mk (translate_mul g h q)) rfl
  continuous_act n := continuous_of_comp_mk (continuous_mk.comp (continuous_translate n))
    continuous_const
  act_base _ _ := rfl
  act_structMap n g t :=
    SignThom.induction (fun q => congrArg SignThom.mk (translate_join g t q)) rfl

end GSpectrum
