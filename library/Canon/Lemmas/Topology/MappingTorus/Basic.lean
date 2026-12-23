import Canon.Topology.MappingTorus
import Canon.Lemmas.Topology.MappingTorus.Presentation
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Basic lemmas on mapping tori

The mapping torus `MappingTorusB φ` of a homeomorphism `φ` of `X` is the quotient of `X × ℝ` by
the integers acting through the homeomorphisms `MappingTorusB.shift φ n`,
`(x, t) ↦ (φ ^ n x, t + n)`.  This file collects the first consequences: the quotient map
`MappingTorusB.mk φ` is a surjective open local homeomorphism, injective on every strip
`X × (t₀, t₀ + 1)`, and maps out of the mapping torus are the maps out of `X × ℝ` that are
invariant under `(x, t) ↦ (φ x, t + 1)`.
-/

open Real Set Topology

namespace MappingTorusB

variable {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X)

/-- Two points of `X × ℝ` have the same class in the mapping torus exactly when an integer
translate of the first is the second. -/
theorem mk_eq_mk_iff {a b : X × ℝ} :
    mk φ a = mk φ b ↔ ∃ n : ℤ, b = ((φ ^ n) a.1, a.2 + n) :=
  Quotient.eq (r := setoid φ)

/-- Every point of the mapping torus is the class of a point of `X × ℝ`. -/
theorem mk_surjective : Function.Surjective (mk φ) :=
  Quotient.mk_surjective

/-- Induction principle: a property of the points of the mapping torus holds as soon as it holds
for the classes of all points of `X × ℝ`. -/
theorem ind {p : MappingTorusB φ → Prop} (h : ∀ a : X × ℝ, p (mk φ a)) (q : MappingTorusB φ) :
    p q :=
  Quotient.ind h q

/-- The quotient map onto the mapping torus is continuous. -/
theorem continuous_mk : Continuous (mk φ) :=
  continuous_quotient_mk'

/-- The map `X × ℝ → MappingTorusB φ` is a topological quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk φ) :=
  isQuotientMap_quotient_mk'

/-- The class of `(φ ^ n x, t + n)` is the class of `(x, t)`. -/
theorem mk_zpow (n : ℤ) (x : X) (t : ℝ) : mk φ ((φ ^ n) x, t + n) = mk φ (x, t) :=
  ((mk_eq_mk_iff φ (a := (x, t))).2 ⟨n, rfl⟩).symm

/-- The class of `(φ x, t + 1)` is the class of `(x, t)`: this is the gluing of the mapping
torus. -/
theorem mk_apply_add_one (x : X) (t : ℝ) : mk φ (φ x, t + 1) = mk φ (x, t) := by
  simpa using mk_zpow φ 1 x t

/-- The class of `(x, t + 1)` is the class of `(φ⁻¹ x, t)`. -/
theorem mk_add_one (x : X) (t : ℝ) : mk φ (x, t + 1) = mk φ (φ.symm x, t) := by
  simpa using mk_apply_add_one φ (φ.symm x) t

/-- The projection to the circle sends the class of `(x, t)` to `exp (2πit)`. -/
theorem proj_mk (x : X) (t : ℝ) : proj φ (mk φ (x, t)) = Circle.exp (2 * π * t) :=
  rfl

/-- The action of the integers does not change the class in the mapping torus. -/
theorem mk_shift (n : ℤ) (a : X × ℝ) : mk φ (shift φ n a) = mk φ a :=
  mk_zpow φ n a.1 a.2

/-- The saturation of a set `U` of `X × ℝ` is the union of its integer translates. -/
theorem preimage_mk_image_mk (U : Set (X × ℝ)) :
    mk φ ⁻¹' (mk φ '' U) = ⋃ n : ℤ, shift φ n '' U := by
  ext b
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨a, ha, hab⟩
    obtain ⟨n, rfl⟩ := (mk_eq_mk_iff φ).1 hab
    exact ⟨n, a, ha, rfl⟩
  · rintro ⟨n, a, ha, rfl⟩
    exact ⟨a, ha, (mk_shift φ n a).symm⟩

/-- The quotient map onto the mapping torus is open. -/
theorem isOpenMap_mk : IsOpenMap (mk φ) := by
  intro U hU
  rw [← (isQuotientMap_mk φ).isOpen_preimage, preimage_mk_image_mk]
  exact isOpen_iUnion fun n => (shift φ n).isOpenMap U hU

/-- The quotient map is injective on every strip `X × (t₀, t₀ + 1)` of width one. -/
theorem injOn_mk_strip (t₀ : ℝ) : InjOn (mk φ) {a : X × ℝ | a.2 ∈ Ioo t₀ (t₀ + 1)} := by
  rintro a ha b hb hab
  obtain ⟨n, rfl⟩ := (mk_eq_mk_iff φ).1 hab
  have ha' : t₀ < a.2 ∧ a.2 < t₀ + 1 := ha
  have hb' : t₀ < a.2 + n ∧ a.2 + n < t₀ + 1 := hb
  have h1 : (n : ℝ) < 1 := by linarith [ha'.1, hb'.2]
  have h2 : (-1 : ℝ) < n := by linarith [ha'.2, hb'.1]
  have hn : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  subst hn
  simp

/-- The quotient map onto the mapping torus is a local homeomorphism. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph (mk φ) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro a
  have hU : IsOpen {b : X × ℝ | b.2 ∈ Ioo (a.2 - 1 / 2) (a.2 - 1 / 2 + 1)} :=
    isOpen_Ioo.preimage continuous_snd
  refine ⟨_, hU.mem_nhds ?_, ?_⟩
  · change a.2 - 1 / 2 < a.2 ∧ a.2 < a.2 - 1 / 2 + 1
    constructor <;> linarith
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((continuous_mk φ).comp continuous_subtype_val) ?_ ((isOpenMap_mk φ).domRestrict hU)
    exact (injOn_iff_injective.1 (injOn_mk_strip φ (a.2 - 1 / 2)))

variable {Y : Type*}

/-- A map out of `X × ℝ` that is invariant under `(x, t) ↦ (φ x, t + 1)` descends to the mapping
torus of `φ`. -/
def lift (f : X × ℝ → Y) (h : ∀ a : X × ℝ, f (φ a.1, a.2 + 1) = f a) : MappingTorusB φ → Y :=
  Quotient.lift f (by
    rintro a b ⟨n, rfl⟩
    exact (apply_shift_of_invariant φ h n a).symm)

theorem lift_mk (f : X × ℝ → Y) (h : ∀ a : X × ℝ, f (φ a.1, a.2 + 1) = f a) (a : X × ℝ) :
    lift φ f h (mk φ a) = f a :=
  rfl

/-- The descended map is continuous when the map on `X × ℝ` is. -/
theorem continuous_lift [TopologicalSpace Y] {f : X × ℝ → Y}
    (h : ∀ a : X × ℝ, f (φ a.1, a.2 + 1) = f a) (hf : Continuous f) :
    Continuous (lift φ f h) :=
  Continuous.quotient_lift hf _

end MappingTorusB
