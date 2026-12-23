import Canon.Lemmas.Topology.OnePointSmash
import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The sphere of a product

For a homeomorphism `e : P × Q ≃ₜ G` of locally compact Hausdorff spaces, the one-point
compactification of `G` is the smash product of those of `P` and `Q`. This file gives the collapse
map `OnePoint P × OnePoint Q → OnePoint G` and the exponential law for based maps that comes with it.

## Main definitions

* `OnePoint.join`: the collapse map.
* `OnePoint.loopJoinHomeomorph`: based maps out of `OnePoint G` are based maps from `OnePoint P` to
  based maps out of `OnePoint Q`.
-/

open OnePoint Topology Set

namespace OnePoint

variable {P Q R G H K Z : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace Z]

variable [T2Space P] [T2Space Q]

/-- The collapse map of the product of two one-point compactifications onto that of the product. -/
def join (e : P × Q ≃ₜ G) : C(OnePoint P × OnePoint Q, OnePoint G) :=
  ⟨prodExt e, continuous_prodExt e⟩

@[simp]
theorem join_coe (e : P × Q ≃ₜ G) (p : P) (q : Q) :
    join e ((p : OnePoint P), (q : OnePoint Q)) = (e (p, q) : OnePoint G) := rfl

@[simp]
theorem join_infty_left (e : P × Q ≃ₜ G) (q : OnePoint Q) : join e (∞, q) = ∞ := rfl

@[simp]
theorem join_infty_right (e : P × Q ≃ₜ G) (p : OnePoint P) : join e (p, ∞) = ∞ :=
  prodExt_of_eq_infty e (Or.inr rfl)

theorem join_surjective (e : P × Q ≃ₜ G) : Function.Surjective (join e) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe g => exact ⟨(↑(e.symm g).1, ↑(e.symm g).2), congrArg some (e.apply_symm_apply g)⟩

/-- The only identifications made by `join` are those of the wedge. -/
theorem eq_or_wedge_of_join_eq (e : P × Q ≃ₜ G) {z z' : OnePoint P × OnePoint Q}
    (h : join e z = join e z') :
    z = z' ∨ (z.1 = ∞ ∨ z.2 = ∞) ∧ (z'.1 = ∞ ∨ z'.2 = ∞) := by
  obtain ⟨p, q⟩ := z
  obtain ⟨p', q'⟩ := z'
  induction p using OnePoint.rec <;> induction q using OnePoint.rec <;>
    induction p' using OnePoint.rec <;> induction q' using OnePoint.rec <;>
      simp_all [join, prodExt, e.injective.eq_iff]

variable [LocallyCompactSpace G] [T2Space G]

theorem isQuotientMap_join (e : P × Q ≃ₜ G) : IsQuotientMap (join e) :=
  (join e).continuous.isProperMap.isClosedMap.isQuotientMap (join e).continuous (join_surjective e)

omit [LocallyCompactSpace G] [T2Space G] in
/-- A based map that is constant on the wedge factors through `join`. -/
theorem factorsThrough_join (e : P × Q ≃ₜ G) {W : Type*} (f : OnePoint P × OnePoint Q → W) (w : W)
    (hl : ∀ q, f (∞, q) = w) (hr : ∀ p, f (p, ∞) = w) :
    Function.FactorsThrough f (join e) := by
  intro z z' h
  have hw : ∀ y : OnePoint P × OnePoint Q, y.1 = ∞ ∨ y.2 = ∞ → f y = w := by
    rintro ⟨p, q⟩ (rfl | rfl)
    exacts [hl q, hr p]
  rcases eq_or_wedge_of_join_eq e h with rfl | ⟨h₁, h₂⟩
  exacts [rfl, (hw _ h₁).trans (hw _ h₂).symm]

variable [LocallyCompactSpace P] [LocallyCompactSpace Q] in
/-- The based exponential law: a based map out of `OnePoint G` is a based map from `OnePoint P` to
the based maps out of `OnePoint Q`. -/
noncomputable def loopJoinHomeomorph (e : P × Q ≃ₜ G) (z₀ : Z) :
    ContinuousMap.BasedMap (∞ : OnePoint G) z₀ ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint P)
        (⟨ContinuousMap.const _ z₀, rfl⟩ : ContinuousMap.BasedMap (∞ : OnePoint Q) z₀) :=
  let fwd (φ : ContinuousMap.BasedMap (∞ : OnePoint G) z₀) :
      ContinuousMap.BasedMap (∞ : OnePoint P)
        (⟨ContinuousMap.const _ z₀, rfl⟩ : ContinuousMap.BasedMap (∞ : OnePoint Q) z₀) :=
    ⟨⟨fun p => ⟨(φ.1.comp (join e)).curry p, (congrArg φ.1 (join_infty_right e p)).trans φ.2⟩,
      (φ.1.comp (join e)).curry.continuous.subtype_mk _⟩,
      Subtype.ext (ContinuousMap.ext fun _ => φ.2)⟩
  let unc (ψ : ContinuousMap.BasedMap (∞ : OnePoint P)
      (⟨ContinuousMap.const _ z₀, rfl⟩ : ContinuousMap.BasedMap (∞ : OnePoint Q) z₀)) :
      C(OnePoint P × OnePoint Q, Z) :=
    ⟨fun x => (ψ.1 x.1).1 x.2, (ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun p => (ψ.1 p).1, continuous_subtype_val.comp ψ.1.continuous⟩)⟩
  have hfac : ∀ ψ, Function.FactorsThrough (unc ψ) (join e) := fun ψ =>
    factorsThrough_join e _ z₀ (fun q => congrArg (fun r => r.1 q) ψ.2) fun p => (ψ.1 p).2
  have hlift : ∀ ψ x, (isQuotientMap_join e).lift (unc ψ) (hfac ψ) (join e x) = unc ψ x :=
    fun ψ x => congrArg (fun f : C(_, Z) => f x) ((isQuotientMap_join e).lift_comp _ (hfac ψ))
  { toFun := fwd
    invFun := fun ψ => ⟨(isQuotientMap_join e).lift (unc ψ) (hfac ψ),
      (hlift ψ (∞, ∞)).trans (ψ.1 ∞).2⟩
    left_inv := fun φ => Subtype.ext <| ContinuousMap.ext fun g => by
      obtain ⟨x, rfl⟩ := join_surjective e g
      exact hlift (fwd φ) x
    right_inv := fun ψ => Subtype.ext <| ContinuousMap.ext fun p => Subtype.ext <|
      ContinuousMap.ext fun q => hlift ψ (p, q)
    continuous_toFun := by
      refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      exact continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk
        ((join e).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    continuous_invFun := by
      refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      refine ((isProperMap_id.prodMap (join e).continuous.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap (join e).continuous)
        (Function.surjective_id.prodMap (join_surjective e))).continuous_iff.2 ?_
      exact (continuous_eval.comp ((continuous_subtype_val.comp (continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))).congr fun x => by
        obtain ⟨ψ, p, q⟩ := x
        show unc ψ (p, q) = (isQuotientMap_join e).lift (unc ψ) (hfac ψ) (join e (p, q))
        exact (hlift ψ (p, q)).symm }

variable [LocallyCompactSpace P] [LocallyCompactSpace Q] in
@[simp]
theorem loopJoinHomeomorph_apply (e : P × Q ≃ₜ G) (z₀ : Z)
    (φ : ContinuousMap.BasedMap (∞ : OnePoint G) z₀) (p : OnePoint P) (q : OnePoint Q) :
    ((loopJoinHomeomorph e z₀ φ).1 p).1 q = φ.1 (join e (p, q)) := rfl

omit [LocallyCompactSpace G] [T2Space G] in
/-- Associativity of the collapse maps. -/
theorem join_assoc [T2Space R] [T2Space G] [T2Space H] (e₁ : P × Q ≃ₜ G) (e₂ : G × R ≃ₜ K) (e₃ : Q × R ≃ₜ H)
    (e₄ : P × H ≃ₜ K) (he : ∀ p q r, e₂ (e₁ (p, q), r) = e₄ (p, e₃ (q, r)))
    (p : OnePoint P) (q : OnePoint Q) (r : OnePoint R) :
    join e₂ (join e₁ (p, q), r) = join e₄ (p, join e₃ (q, r)) := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe p =>
    induction q using OnePoint.rec with
    | infty => simp
    | coe q =>
      induction r using OnePoint.rec with
      | infty => simp
      | coe r => simp [he]

end OnePoint
