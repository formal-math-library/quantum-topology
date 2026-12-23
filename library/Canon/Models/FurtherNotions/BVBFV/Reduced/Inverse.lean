/-
Compatible identifications are the inverses of extension from the reduced space.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.SeamExact
import Canon.Models.FurtherNotions.BVBFV.Reduced.Choices

/-!
# Inverses of extension from the reduced space

For given choices the classes of the reduced space of two pieces extend to the glued manifold, and
this is an isomorphism.  Its inverse is a compatible identification.  Conversely every compatible
identification is a right inverse of the extension of classes, for some extensions.

## Main results

* `FurtherNotions.ReducedSpace.isCompatibleIdentification_of_glue`
* `FurtherNotions.ReducedSpace.isCompatibleIdentification_iff_exists_extensions`
-/

open scoped Manifold ContDiff
open Manifold Module Set Function BVBFV FurtherNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ReducedSpace

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}
  (C : Choices G) (E : Extensions G)

/-- The vectors of the reduced space are determined by the classes that they are glued to. -/
theorem eq_of_glue_eq {g : ℤ} {v w : PairResidual P₁ P₂ g} (hv : C.IsReduced v)
    (hw : C.IsReduced w) (h : E.glue g v = E.glue g w) : v = w := by
  obtain ⟨hv₁, hv₂, hv₃, hv₄⟩ := hv
  obtain ⟨hw₁, hw₂, hw₃, hw₄⟩ := hw
  have hA : ∀ k, E.extA k.1 (v.1.1 k) + extendA G k.1 (v.2.1 k) =
      E.extA k.1 (w.1.1 k) + extendA G k.1 (w.2.1 k) := congrFun (congrArg Prod.fst h)
  have hB : ∀ k, extendB G k.1 (v.1.2 k) + E.extB k.1 (v.2.2 k) =
      extendB G k.1 (w.1.2 k) + E.extB k.1 (w.2.2 k) := congrFun (congrArg Prod.snd h)
  have e₁ : v.1.1 = w.1.1 := funext fun k => by
    have e := congrArg (restrictA G k.1) (hA k)
    rwa [map_add, map_add, restrictA_extendA, restrictA_extendA, add_zero, add_zero,
      E.restrictA_extA _ _ (hv₁ k), E.restrictA_extA _ _ (hw₁ k)] at e
  have e₂ : v.2.2 = w.2.2 := funext fun k => by
    have e := congrArg (restrictB G k.1) (hB k)
    rwa [map_add, map_add, restrictB_extendB, restrictB_extendB, zero_add, zero_add,
      E.restrictB_extB _ _ (hv₂ k), E.restrictB_extB _ _ (hw₂ k)] at e
  have e₃ : v.2.1 = w.2.1 := funext fun k => by
    have e := hA k
    rw [e₁, add_right_inj] at e
    exact sub_eq_zero.1 (C.eq_zero_of_extendA
      (fun q d hd => by rw [map_sub, hv₃ k q d hd, hw₃ k q d hd, sub_zero])
      (by rw [map_sub, e, sub_self]))
  have e₄ : v.1.2 = w.1.2 := funext fun k => by
    have e := hB k
    rw [e₂, add_left_inj] at e
    exact sub_eq_zero.1 (C.eq_zero_of_extendB
      (fun p c hc => by rw [map_sub, LinearMap.sub_apply, hv₄ k p c hc, hw₄ k p c hc, sub_zero])
      (by rw [map_sub, e, sub_self]))
  exact Prod.ext (Prod.ext e₁ e₄) (Prod.ext e₃ e₂)

variable {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- The maps of residual fields with the restrictions as `a₁` and `b₂` and given maps as `a₂` and
`b₁`. -/
def ofMaps (G : BoundaryGluing P₁ P₂ P) (τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
    (σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q) (g : ℤ) :
    ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g :=
  (residualMap (restrictA G) σ g).prod (residualMap τ (restrictB G) g)

section

variable {E} {τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p}
  {σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q}
  (hτ : ∀ p x, extendA G p (τ p x) = x - E.extA p (restrictA G p x))
  (hσ : ∀ q y, extendB G q (σ q y) = y - E.extB q (restrictB G q y))

include hτ hσ

/-- The extension to the glued manifold of the residual fields that belong to a class is this class.
-/
theorem glue_ofMaps {g : ℤ} (x : ResidualFields P g) : E.glue g (ofMaps G τ σ g x) = x := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show E.extA k.1 (restrictA G k.1 (x.1 k)) + extendA G k.1 (τ k.1 (x.1 k)) = x.1 k
    rw [hτ, add_sub_cancel]
  · show extendB G k.1 (σ k.1 (x.2 k)) + E.extB k.1 (restrictB G k.1 (x.2 k)) = x.2 k
    rw [hσ, sub_add_cancel]

/-- The pairings of the components add up to the pairing on the glued manifold. -/
theorem classPairing_add (p q : ℕ) (x : P.cohomologyA p) (y : P.cohomologyB q) :
    classPairing P₁ p q (σ q y) (restrictA G p x) + classPairing P₂ p q (restrictB G q y) (τ p x) =
      classPairing P p q y x := by
  by_cases hpq : q + p = n + 1
  swap
  · rw [classPairing_eq_zero P₁ (by omega), classPairing_eq_zero P₂ (by omega),
      classPairing_eq_zero P (by omega)]
    simp
  have hx := (exists_restrictA_iff_mem G).1 ⟨x, rfl⟩
  have hy := (exists_restrictB_iff_mem G).1 ⟨y, rfl⟩
  have e : classPairing P p q (extendB G q (σ q y) + E.extB q (restrictB G q y))
      (E.extA p (restrictA G p x) + extendA G p (τ p x)) = classPairing P p q y x := by
    rw [hτ, hσ, add_sub_cancel, sub_add_cancel]
  rw [← e, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    classPairing_extendA G hpq, classPairing_extendA G hpq, restrictB_extendB, map_zero,
    LinearMap.zero_apply, zero_add, E.orthogonal p q _ _ hx hy, classPairing_extendB G hpq,
    E.restrictA_extA p _ hx, E.restrictB_extB q _ hy, add_zero]

end

/-- There are maps to the reduced space whose components extend to the differences that are missing.
-/
theorem exists_inverse_ofMaps : ∃ τ σ,
    (∀ p x, extendA G p (τ p x) = x - E.extA p (restrictA G p x)) ∧
    (∀ q y, extendB G q (σ q y) = y - E.extB q (restrictB G q y)) ∧
    ∀ g (x : ResidualFields P g), C.IsReduced (ofMaps G τ σ g x) := by
  choose τ hτ₁ hτ₂ using C.exists_secondA E
  choose σ hσ₁ hσ₂ using C.exists_firstB E
  exact ⟨τ, σ, hτ₂, hσ₂, fun g x => ⟨fun k => (exists_restrictA_iff_mem G).1 ⟨x.1 k, rfl⟩,
    fun k => (exists_restrictB_iff_mem G).1 ⟨x.2 k, rfl⟩,
    fun k => C.mem_annihilatorA.1 (hτ₁ k.1 (x.1 k)),
    fun k => C.mem_annihilatorB.1 (hσ₁ k.1 (x.2 k))⟩⟩

/-- **Extension is an isomorphism** of the reduced space with the residual fields of the glued
manifold. -/
theorem existsUnique_glue_eq {g : ℤ} (x : ResidualFields P g) :
    ∃! v : PairResidual P₁ P₂ g, C.IsReduced v ∧ E.glue g v = x := by
  obtain ⟨τ, σ, hτ, hσ, h⟩ := exists_inverse_ofMaps C E
  exact ⟨_, ⟨h g x, glue_ofMaps hτ hσ x⟩, fun w hw =>
    eq_of_glue_eq C E hw.1 (h g x) (hw.2.trans (glue_ofMaps hτ hσ x).symm)⟩

/-- The inverse is linear. -/
theorem exists_inverse : ∃ Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g,
    ∀ g x, C.IsReduced (Φ g x) ∧ E.glue g (Φ g x) = x := by
  obtain ⟨τ, σ, hτ, hσ, h⟩ := exists_inverse_ofMaps C E
  exact ⟨ofMaps G τ σ, fun g x => ⟨h g x, glue_ofMaps hτ hσ x⟩⟩

/-- **Inverses of extension are compatible**: a map into the reduced space that is inverse to the
extension of classes to the glued manifold is a compatible identification. -/
theorem isCompatibleIdentification_of_glue (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (h : ∀ g x, C.IsReduced (Φ g x) ∧ E.glue g (Φ g x) = x) :
    IsCompatibleIdentification G b₁ b₂ b Φ := by
  obtain ⟨τ, σ, hτ, hσ, h'⟩ := exists_inverse_ofMaps C E
  obtain rfl : Φ = ofMaps G τ σ := funext fun g => LinearMap.ext fun x =>
    eq_of_glue_eq C E (h g x).1 (h' g x) ((h g x).2.trans (glue_ofMaps hτ hσ x).symm)
  exact isCompatibleIdentification_of_maps G (fun _ => restrictA_class G)
    (fun _ => restrictB_class G) (classPairing_add hτ hσ) hb₁ hb₂ hb
    (fun p x => Prod.ext (residualMap_residualA _ σ p x) (residualMap_residualA τ _ p x))
    fun q y => Prod.ext (residualMap_residualB _ σ q y) (residualMap_residualB τ _ q y)

section

variable {τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p}
  {σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q}
  (h : ∀ p q x y, classPairing P₁ p q (σ q y) (restrictA G p x) +
    classPairing P₂ p q (restrictB G q y) (τ p x) = classPairing P p q y x)

include h

/-- A class that dies on the first piece is the extension by zero of its `a₂`. -/
theorem extendA_eq_of_add {x : P.cohomologyA p} (hx : restrictA G p x = 0) :
    extendA G p (τ p x) = x := by
  by_cases hp : p ≤ n + 1
  swap
  · exact (P.cohomologyA_eq_zero (by omega) _).trans (P.cohomologyA_eq_zero (by omega) _).symm
  refine sub_eq_zero.1 (eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_)
  rw [map_sub, classPairing_extendA G (by omega), ← h, hx, map_zero, zero_add, sub_self]

/-- A class that dies on the second piece is the extension by zero of its `b₁`. -/
theorem extendB_eq_of_add {y : P.cohomologyB q} (hy : restrictB G q y = 0) :
    extendB G q (σ q y) = y := by
  by_cases hq : q ≤ n + 1
  swap
  · exact (P.cohomologyB_eq_zero (by omega) _).trans (P.cohomologyB_eq_zero (by omega) _).symm
  refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := n + 1 - q) (by omega) _ fun x => ?_)
  rw [map_sub, LinearMap.sub_apply, classPairing_extendB G (by omega), ← h, hy, map_zero,
    LinearMap.zero_apply, add_zero, sub_self]

end

/-- A linear map that vanishes on the kernel of another one factors through it. -/
theorem exists_factor {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] (r : X →ₗ[ℝ] Y) (f : X →ₗ[ℝ] Z)
    (h : ∀ x, r x = 0 → f x = 0) : ∃ e : Y →ₗ[ℝ] Z, ∀ x, e (r x) = f x := by
  obtain ⟨s, hs⟩ := exists_section r
  exact ⟨f.comp s, fun x => sub_eq_zero.1 ((map_sub f _ _).symm.trans
    (h _ (by rw [map_sub, hs, sub_self])))⟩

/-- A compatible identification is given by its maps `a₂` and `b₁`. -/
theorem exists_eq_ofMaps (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) :
    ∃ τ σ, (∀ p q x y, classPairing P₁ p q (σ q y) (restrictA G p x) +
      classPairing P₂ p q (restrictB G q y) (τ p x) = classPairing P p q y x) ∧
        Φ = ofMaps G τ σ := by
  obtain ⟨τ, σ, hτσ, hΦA, hΦB⟩ := exists_maps_of_compatible G (fun _ => restrictA_class G)
    (fun _ => restrictB_class G) hb₁ hb₂ hb hΦ
  exact ⟨τ, σ, hτσ, residual_ext P
    (fun p x => (hΦA p x).trans
      (Prod.ext (residualMap_residualA _ σ p x) (residualMap_residualA τ _ p x)).symm)
    fun q y => (hΦB q y).trans
      (Prod.ext (residualMap_residualB _ σ q y) (residualMap_residualB τ _ q y)).symm⟩

/-- **Compatible identifications are right inverses of extension**: for every compatible
identification there are extensions of classes to the glued manifold that take the components of a
class back to it. -/
theorem exists_extensions (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) :
    ∃ E : Extensions G, ∀ g x, E.glue g (Φ g x) = x := by
  obtain ⟨τ, σ, hτσ, rfl⟩ := exists_eq_ofMaps hb₁ hb₂ hb hΦ
  choose eA hA using fun p => exists_factor (restrictA G p)
    (LinearMap.id - (extendA G p).comp (τ p)) fun x hx =>
      sub_eq_zero.2 (extendA_eq_of_add hτσ hx).symm
  choose eB hB using fun q => exists_factor (restrictB G q)
    (LinearMap.id - (extendB G q).comp (σ q)) fun y hy =>
      sub_eq_zero.2 (extendB_eq_of_add hτσ hy).symm
  have hA' : ∀ p x, eA p (restrictA G p x) = x - extendA G p (τ p x) := hA
  have hB' : ∀ q y, eB q (restrictB G q y) = y - extendB G q (σ q y) := hB
  refine ⟨⟨eA, fun p x hx => ?_, eB, fun q y hy => ?_, fun p q x y hx hy => ?_⟩, fun g x =>
    glue_ofMaps (fun p x => ?_) (fun q y => ?_) x⟩
  · obtain ⟨x, rfl⟩ := (exists_restrictA_iff_mem G).2 hx
    rw [hA', map_sub, restrictA_extendA, sub_zero]
  · obtain ⟨y, rfl⟩ := (exists_restrictB_iff_mem G).2 hy
    rw [hB', map_sub, restrictB_extendB, sub_zero]
  · obtain ⟨x, rfl⟩ := (exists_restrictA_iff_mem G).2 hx
    obtain ⟨y, rfl⟩ := (exists_restrictB_iff_mem G).2 hy
    by_cases hpq : q + p = n + 1
    swap
    · rw [classPairing_eq_zero P (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
    rw [hA', hB', map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      classPairing_extendA G hpq, classPairing_extendA G hpq, classPairing_extendB G hpq,
      restrictB_extendB, ← hτσ, map_zero, LinearMap.zero_apply]
    ring
  · exact (sub_sub_cancel _ _).symm.trans (congrArg (x - ·) (hA' p x).symm)
  · exact (sub_sub_cancel _ _).symm.trans (congrArg (y - ·) (hB' q y).symm)

/-- **The compatible identifications are the right inverses of extension** that have restriction as
`a₁` and `b₂`: for some extensions of classes to the glued manifold the components of each class
are glued to it. -/
theorem isCompatibleIdentification_iff_exists_extensions (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b) :
    IsCompatibleIdentification G b₁ b₂ b Φ ↔
      ∃ (E : Extensions G) (τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
        (σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q),
        Φ = ofMaps G τ σ ∧ ∀ g x, E.glue g (Φ g x) = x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_extensions hb₁ hb₂ hb h
    obtain ⟨τ, σ, -, e⟩ := exists_eq_ofMaps hb₁ hb₂ hb h
    exact ⟨E, τ, σ, e, hE⟩
  · rintro ⟨E, τ, σ, rfl, h⟩
    have hA : ∀ {g : ℤ} (x : ResidualFields P g) k, E.extA k.1 (restrictA G k.1 (x.1 k)) +
        extendA G k.1 (τ k.1 (x.1 k)) = x.1 k := fun x k => congrFun (congrArg Prod.fst (h _ x)) k
    have hB : ∀ {g : ℤ} (x : ResidualFields P g) k, extendB G k.1 (σ k.1 (x.2 k)) +
        E.extB k.1 (restrictB G k.1 (x.2 k)) = x.2 k := fun x k =>
      congrFun (congrArg Prod.snd (h _ x)) k
    have hτ : ∀ p x, extendA G p (τ p x) = x - E.extA p (restrictA G p x) := fun p x => by
      have e := hA (residualA P p x) ⟨p, by ring⟩
      rw [show (residualA P p x).1 ⟨p, _⟩ = x from Pi.single_eq_same _ _] at e
      exact eq_sub_of_add_eq' e
    have hσ : ∀ q y, extendB G q (σ q y) = y - E.extB q (restrictB G q y) := fun q y => by
      have e := hB (residualB P q y) ⟨q, by ring⟩
      rw [show (residualB P q y).2 ⟨q, _⟩ = y from Pi.single_eq_same _ _] at e
      exact eq_sub_of_add_eq e
    exact isCompatibleIdentification_of_maps G (fun _ => restrictA_class G)
      (fun _ => restrictB_class G) (classPairing_add hτ hσ) hb₁ hb₂ hb
      (fun p x => Prod.ext (residualMap_residualA _ σ p x) (residualMap_residualA τ _ p x))
      fun q y => Prod.ext (residualMap_residualB _ σ q y) (residualMap_residualB τ _ q y)

/-- Two compatible identifications that are right inverses of extension for the same extensions
differ by **exact** vectors, values of the differential of the seam. -/
theorem sub_mem_range_differential (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) {G₁ : GaugeFixing P₁} {G₂ : GaugeFixing P₂}
    {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D)
    {Ψ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (hΨ : IsCompatibleIdentification G b₁ b₂ b Ψ)
    {g : ℤ} {x : ResidualFields P g} (h : E.glue g (Φ g x) = E.glue g (Ψ g x)) :
    Φ g x - Ψ g x ∈ LinearMap.range (D (g + 1) g) := by
  obtain ⟨τ, σ, -, rfl⟩ := exists_eq_ofMaps hb₁ hb₂ hb hΦ
  obtain ⟨τ', σ', -, rfl⟩ := exists_eq_ofMaps hb₁ hb₂ hb hΨ
  have hA : ∀ k, extendA G k.1 (τ k.1 (x.1 k) - τ' k.1 (x.1 k)) = 0 := fun k => by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel (congrFun (congrArg Prod.fst h) k)
  have hB : ∀ k, extendB G k.1 (σ k.1 (x.2 k) - σ' k.1 (x.2 k)) = 0 := fun k => by
    rw [map_sub, sub_eq_zero]
    exact add_right_cancel (congrFun (congrArg Prod.snd h) k)
  refine mem_range_seamDifferential G G₁ G₂ (fun _ => restrictA_class G)
    (fun _ => restrictB_class G) hb₁ hb₂ hD (funext fun k => sub_self _)
    (funext fun k => sub_self _) (fun p q y => ?_) fun p q y => ?_
  · by_cases hpq : q + p = n + 1
    swap
    · rw [classPairing_eq_zero P₂ (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
    by_cases hp : (p : ℤ) = 1 - g
    · rw [compA_apply hp, ← classPairing_extendA G hpq]
      exact (congrArg _ (hA ⟨p, hp⟩)).trans (map_zero _)
    · rw [compA, dif_neg hp, LinearMap.zero_apply, map_zero]
  · by_cases hpq : q + p = n + 1
    swap
    · rw [classPairing_eq_zero P₁ (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
    by_cases hq : (q : ℤ) = (n : ℤ) - 1 - g
    · rw [compB_apply hq, ← classPairing_extendB G hpq]
      exact LinearMap.congr_fun ((congrArg _ (hB ⟨q, hq⟩)).trans (map_zero _)) y
    · rw [compB, dif_neg hq, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- The extensions can be chosen. -/
instance (G : BoundaryGluing P₁ P₂ P) : Nonempty (Extensions G) := by
  obtain ⟨Φ, hΦ⟩ := G.exists_compatibleIdentification (isResidualPairing_residualPairing P₁)
    (isResidualPairing_residualPairing P₂) (isResidualPairing_residualPairing P)
  exact (exists_extensions (isResidualPairing_residualPairing P₁)
    (isResidualPairing_residualPairing P₂) (isResidualPairing_residualPairing P) hΦ).nonempty

end FurtherNotions.ReducedSpace
