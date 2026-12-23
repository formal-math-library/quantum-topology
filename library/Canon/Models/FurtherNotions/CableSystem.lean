/-
The directed system of the cables of a framed link under dotted annuli.
-/
import Canon.Lasagna.CabledKhR
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two
import Canon.Lemmas.FurtherNotions.Models.Shapes.PointDot
import Canon.Models.StatementNotions.DotSlide.UnknotClasses
import Canon.Models.StatementNotions.Shapes.DottedAnnuli
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Order.DirectedInverseSystem

/-!
# The directed system of the cables of a framed link

Annuli with dots along different components of a framed link commute on `gl₂` homology.  So the
maps of dotted annuli are the first maps of a directed system on the cables of one class.

## Main results

* `FurtherNotions.exists_directedSystem_of_commute`: a directed system from commuting first maps.
* `FurtherNotions.exists_directedSystem_dottedAnnulus`: that of the dotted annuli.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions

universe v w

variable {m : ℕ}

/-- Commuting elements of a monoid have products of powers, one for every family of exponents. -/
theorem exists_powers_of_commute {M : Type*} [Monoid M] (U : Fin m → M)
    (h : ∀ i j, Commute (U i) (U j)) : ∃ I : (Fin m → ℕ) → M,
      I 0 = 1 ∧ (∀ r s, I (r + s) = I r * I s) ∧ ∀ i, I (Pi.single i 1) = U i := by
  let Φ : (Fin m → Multiplicative ℕ) →* M :=
    MonoidHom.noncommPiCoprod (fun i => powersHom M (U i)) fun i j _ x y => (h i j).pow_pow _ _
  refine ⟨fun r => Φ fun i => Multiplicative.ofAdd (r i), map_one Φ, fun r s => map_mul Φ _ _,
    fun i => ?_⟩
  have hi : Φ (Pi.mulSingle i (Multiplicative.ofAdd 1)) = U i ^ 1 :=
    (MonoidHom.noncommPiCoprod_mulSingle (fun i => powersHom M (U i)) i _).trans
      (powersHom_apply _ _)
  refine Eq.trans (congrArg Φ (funext fun j => ?_)) (hi.trans (pow_one _))
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- **A directed system from its first maps.**  Let each pair `k` of multiplicities have a module,
and maps to those with a further pair of parallels that commute for different components.  On the
multiplicities of one class they are the first maps of a directed system. -/
theorem exists_directedSystem_of_commute {R : Type w} [CommRing R]
    (H : (Fin m → ℕ) × (Fin m → ℕ) → Type v) [∀ k, AddCommGroup (H k)] [∀ k, Module R (H k)]
    (ψ : ∀ i k, H k →ₗ[R] H (addPair k i))
    (hψ : ∀ i j k v, i ≠ j → (⟨_, ψ i (addPair k j) (ψ j k v)⟩ : Σ l, H l) =
      ⟨_, ψ j (addPair k i) (ψ i k v)⟩) (α : Fin m → ℤ) :
    ∃ φ : ∀ c c' : Multiplicity α, c ≤ c' → H c.1 →ₗ[R] H c'.1,
      DirectedSystem (fun c : Multiplicity α => H c.1) (fun c c' h => φ c c' h) ∧
      ∀ (c : Multiplicity α) i h, φ c (c.addPair i) h = ψ i c.1 := by
  classical
  let M := ⨁ k, H k
  let U : Fin m → Module.End R M := fun i => DirectSum.toModule R _ _ fun k =>
    (DirectSum.lof R _ H (addPair k i)).comp (ψ i k)
  have hU : ∀ i k v, U i (DirectSum.lof R _ H k v) = DirectSum.lof R _ H (addPair k i) (ψ i k v) :=
    fun i k v => DirectSum.toModule_lof R k v
  have hcomm : ∀ i j, Commute (U i) (U j) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    refine DirectSum.linearMap_ext R fun k => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, Module.End.mul_apply, hU]
    exact congrArg (fun q : Σ l, H l => DirectSum.lof R _ H q.1 q.2) (hψ i j k v hij)
  obtain ⟨I, hI0, hIadd, hI1⟩ := exists_powers_of_commute U hcomm
  -- the composites are homogeneous
  have hhom : ∀ r k v, ∃ l w, l = (k.1 + r, k.2 + r) ∧
      I r (DirectSum.lof R _ H k v) = DirectSum.lof R _ H l w := by
    intro r
    have h0 : ∀ k v, ∃ l w, l = (k.1 + 0, k.2 + 0) ∧
        I 0 (DirectSum.lof R _ H k v) = DirectSum.lof R _ H l w := fun k v =>
      ⟨k, v, by simp, by rw [hI0]; rfl⟩
    have hadd : ∀ r s : Fin m → ℕ,
        (∀ k v, ∃ l w, l = (k.1 + r, k.2 + r) ∧
          I r (DirectSum.lof R _ H k v) = DirectSum.lof R _ H l w) →
        (∀ k v, ∃ l w, l = (k.1 + s, k.2 + s) ∧
          I s (DirectSum.lof R _ H k v) = DirectSum.lof R _ H l w) →
        ∀ k v, ∃ l w, l = (k.1 + (r + s), k.2 + (r + s)) ∧
          I (r + s) (DirectSum.lof R _ H k v) = DirectSum.lof R _ H l w := by
      intro r s hr hs k v
      obtain ⟨_, w, rfl, hw⟩ := hs k v
      obtain ⟨_, u, rfl, hu⟩ := hr _ w
      exact ⟨_, u, by simp [add_assoc, add_comm s r], by rw [hIadd, Module.End.mul_apply, hw, hu]⟩
    rw [← Finset.univ_sum_single r]
    refine Finset.sum_induction _ (fun r => ∀ k v, ∃ l w, l = (k.1 + r, k.2 + r) ∧
      I r (DirectSum.lof R _ H k v) = DirectSum.lof R _ H l w) hadd h0 fun i _ => ?_
    induction r i with
    | zero => simpa using h0
    | succ n ih =>
      rw [Pi.single_add]
      exact hadd _ _ ih fun k v => ⟨_, _, rfl, by rw [hI1, hU]; rfl⟩
  have hle : ∀ c c' : Multiplicity α, c ≤ c' →
      c'.1 = (c.1.1 + (c'.1.2 - c.1.2), c.1.2 + (c'.1.2 - c.1.2)) := fun c c' h => by
    have h' : c.1.1 ≤ c'.1.1 ∧ c.1.2 ≤ c'.1.2 := h
    refine Prod.ext (funext fun i => ?_) (add_tsub_cancel_of_le h'.2).symm
    have h₁ : c.1.1 i ≤ c'.1.1 i := h'.1 i
    have h₂ : c.1.2 i ≤ c'.1.2 i := h'.2 i
    have h₃ := c.2 i
    have h₄ := c'.2 i
    show c'.1.1 i = c.1.1 i + (c'.1.2 i - c.1.2 i)
    omega
  let φ : ∀ c c' : Multiplicity α, c ≤ c' → H c.1 →ₗ[R] H c'.1 := fun c c' _ =>
    (DirectSum.component R _ H c'.1).comp ((I (c'.1.2 - c.1.2)).comp (DirectSum.lof R _ H c.1))
  have hφ : ∀ c c' h v, DirectSum.lof R _ H c'.1 (φ c c' h v) =
      I (c'.1.2 - c.1.2) (DirectSum.lof R _ H c.1 v) := fun c c' h v => by
    obtain ⟨l, w, hl, hw⟩ := hhom (c'.1.2 - c.1.2) c.1 v
    obtain rfl : l = c'.1 := hl.trans (hle c c' h).symm
    have : φ c c' h v = w := by
      show DirectSum.component R _ H c'.1 (I (c'.1.2 - c.1.2) (DirectSum.lof R _ H c.1 v)) = w
      rw [hw, DirectSum.component.lof_self]
    rw [this, hw]
  have hinj : ∀ k, Function.Injective (DirectSum.lof R _ H k) := fun k => DirectSum.of_injective k
  refine ⟨φ, ⟨fun c v => hinj _ ?_, fun c'' c' c h h' v => hinj _ ?_⟩, fun c i h =>
    LinearMap.ext fun v => hinj _ ?_⟩
  · rw [hφ c c le_rfl, tsub_self, hI0]
    rfl
  · have h₁ : c.1.2 ≤ c'.1.2 := h.2
    have h₂ : c'.1.2 ≤ c''.1.2 := h'.2
    rw [hφ c' c'' h', hφ c c' h, hφ c c'' (h.trans h'), ← Module.End.mul_apply, ← hIadd,
      tsub_add_tsub_cancel h₂ h₁]
  · have e : (c.addPair i).1.2 - c.1.2 = Pi.single i 1 := add_tsub_cancel_left _ _
    rw [hφ c (c.addPair i) h, e, hI1, hU]
    rfl

variable {F : Type} [Field F] [CharZero F]
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

attribute [local instance] optionOrder

/-- **The dotted annuli make a directed system** on the `gl₂` homologies of the cables of one
class. -/
theorem exists_directedSystem_dottedAnnulus (K : {A : Theory.{0} F 2 // A.IsKhRTwo})
    (T : Knot.Tube L) (α : Fin m → ℤ) :
    ∃ φ : ∀ c c' : Multiplicity α, c ≤ c' →
        (⨁ d, K.1.space (cable T c.1) d) →ₗ[F] ⨁ d, K.1.space (cable T c'.1) d,
      DirectedSystem (fun c : Multiplicity α => ⨁ d, K.1.space (cable T c.1) d)
        (fun c c' h => φ c c' h) ∧
      ∀ (c : Multiplicity α) i h E x,
        FurtherTheory.IsDottedAnnulusCobordism K.1 T (k := c.1) i E x →
        ∀ d (v : K.1.space (cable T c.1) d),
          φ c (c.addPair i) h (DirectSum.of (fun p => K.1.space (cable T c.1) p) d v) =
            DirectSum.of (fun p => K.1.space (cable T (c.addPair i).1) p)
              (E.surface.degree 2 fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
              (K.1.evaluate E (fun b : Option Unit => b.elim (0, ((2 : ℕ) : ℤ) - 1) fun _ => d)
                fun b => match b with
                | none => x
                | some () => v) := by
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo K.2
  obtain ⟨φ, hφ, h₁⟩ := exists_directedSystem_of_commute (R := F)
    (fun k => ⨁ d, K.1.space (cable T k) d)
    (fun i k => K.1.strandDot T (Strand.newPos k i) x ∘ₗ K.1.bareMap T k i)
    (fun i j k v hij => K.1.strandDot_bareMap_comm T Even.zero x hij k v) α
  refine ⟨φ, hφ, fun c i h E y hE d v => ?_⟩
  obtain rfl := Theory.isDot_unique K.2.hasUnlinkValues hx hE.1
  rw [h₁]
  refine (LinearMap.congr_fun (K.1.dotMap_eq_strandDot_comp_bareMap hE.2 Even.zero x) _).symm.trans
    ((Theory.dotMap_of _ _ _ _ _).trans ?_)
  congr 3

end FurtherNotions

end
