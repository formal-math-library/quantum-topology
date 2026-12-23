/-
Tools for reading Sol extensions from presentations by generators.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Extension
import Canon.Lemmas.LowDimensionalTopology.Presentation.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Sol extensions from generators

The value of a word in any group, words for powers, homomorphisms out of listed presentations, and
a criterion by generators for a group to be an extension of Sol type: conjugation of the lattice on
the generators, an action by permutations that separates the lattice, and a section modulo the
lattice.

## Main results

* `LowDimensionalTopology.Sol.exists_hom_of_eval`: homomorphisms out of a listed presentation.
* `LowDimensionalTopology.Sol.exists_isSolExtension`: the criterion.
-/

open Matrix Multiplicative NormalSurfaces.Conjugacy
open FreeGroup (mk invRev)

namespace LowDimensionalTopology.Sol

section Words

variable {H : Type*} [Group H]

/-- The value of a word at given values of the letters. -/
def eval (f : ℕ → H) (w : GenWord) : H :=
  FreeGroup.lift f (mk w)

variable (f : ℕ → H)

/-- The empty word has value `1`. -/
@[simp] theorem eval_nil : eval f [] = 1 := map_one _

/-- The value of a product of words. -/
@[simp] theorem eval_append (u v : GenWord) : eval f (u ++ v) = eval f u * eval f v := by
  simp [eval, ← FreeGroup.mul_mk]

/-- The value of an inverse word. -/
@[simp] theorem eval_invRev (u : GenWord) : eval f (invRev u) = (eval f u)⁻¹ := by
  simp [eval, ← FreeGroup.inv_mk]

/-- The value of a letter followed by a word. -/
@[simp] theorem eval_cons (k : ℕ) (b : Bool) (w : GenWord) :
    eval f ((k, b) :: w) = (bif b then f k else (f k)⁻¹) * eval f w := by
  rw [show (k, b) :: w = [(k, b)] ++ w from rfl, eval_append]
  congr 1
  cases b <;> simp [eval]

/-- The word of an integer power. -/
def powWord (w : GenWord) (z : ℤ) : GenWord :=
  (List.range z.natAbs).flatMap fun _ => bif decide (0 ≤ z) then w else invRev w

/-- The value of a power. -/
@[simp] theorem eval_powWord (w : GenWord) (z : ℤ) : eval f (powWord w z) = eval f w ^ z := by
  have h : ∀ (n : ℕ) (u : GenWord),
      eval f ((List.range n).flatMap fun _ => u) = eval f u ^ n := fun n u => by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, pow_succ]
  rw [powWord, h]
  rcases le_or_gt 0 z with hz | hz
  · rw [decide_eq_true hz, cond_true, ← zpow_natCast, Int.natAbs_of_nonneg hz]
  · rw [decide_eq_false hz.not_ge, cond_false, eval_invRev, inv_pow, ← zpow_natCast, ← zpow_neg,
      Int.ofNat_natAbs_of_nonpos hz.le, neg_neg]

end Words

section Presentations

variable {P : Presentation}

/-- A generator of a listed presentation. -/
def gen (P : Presentation) (k : ℕ) : listedGroup P :=
  listedVal P [(k, true)]

/-- The value of a word is its value at the generators. -/
theorem listedVal_eq_eval (w : GenWord) : listedVal P w = eval (gen P) w :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom (PresentedGroup.mk (relations P)) (FreeGroup.lift (gen P)) fun k => by
      rw [FreeGroup.lift_apply_of]; rfl) (mk w)

/-- The relators have value `1` at the generators. -/
theorem eval_gen_relator {r : GenWord} (h : r ∈ P.2) : eval (gen P) r = 1 := by
  rw [← listedVal_eq_eval]
  exact listedVal_relator h

/-- **Values of the letters that kill the relators give a homomorphism.** -/
theorem exists_hom_of_eval {H : Type*} [Group H] (f : ℕ → H) (hf : ∀ k, P.1 ≤ k → f k = 1)
    (hr : ∀ r ∈ P.2, eval f r = 1) :
    ∃ φ : listedGroup P →* H, ∀ k, φ (gen P k) = f k := by
  have h : ∀ r ∈ relations P, FreeGroup.lift f r = 1 := by
    rintro _ (hm | ⟨k, hk, rfl⟩)
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hm
      exact hr r hr'
    · rw [FreeGroup.lift_apply_of, hf k hk]
  exact ⟨PresentedGroup.toGroup h, fun k => PresentedGroup.toGroup.of h⟩

/-- The used generators generate. -/
theorem closure_gen (P : Presentation) :
    Subgroup.closure {x | ∃ k < P.1, gen P k = x} = ⊤ := by
  refine top_unique fun x hx => ?_
  clear hx
  obtain ⟨w, rfl⟩ := exists_listedVal_eq x
  rw [listedVal_eq_eval]
  induction w with
  | nil => rw [eval_nil]; exact one_mem _
  | cons p t ih =>
    obtain ⟨k, b⟩ := p
    rw [eval_cons]
    refine mul_mem ?_ ih
    have hk : gen P k ∈ Subgroup.closure {x | ∃ k < P.1, gen P k = x} := by
      rcases lt_or_ge k P.1 with hlt | hle
      · exact Subgroup.subset_closure ⟨k, hlt, rfl⟩
      · rw [gen, listedVal_of_le hle]
        exact one_mem _
    cases b
    · exact inv_mem hk
    · exact hk

/-- Two homomorphisms that agree on the used generators are equal. -/
theorem hom_ext_gen {H : Type*} [Group H] {φ ψ : listedGroup P →* H}
    (h : ∀ k < P.1, φ (gen P k) = ψ (gen P k)) : φ = ψ :=
  MonoidHom.eq_of_eqOn_dense (closure_gen P) fun _ ⟨k, hk, e⟩ => e ▸ h k hk

end Presentations

section Criterion

variable {G : Type*} [Group G] {ι : Multiplicative Vec →* G}
  {ρ : G →* Matrix (Fin 2) (Fin 2) ℤ}

/-- Conjugation on generators determines it everywhere. -/
theorem conj_of_closure {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hconj : ∀ x ∈ S, ∀ v : Vec, x * ι (ofAdd v) * x⁻¹ = ι (ofAdd (ρ x *ᵥ v))) (g : G) (v : Vec) :
    g * ι (ofAdd v) * g⁻¹ = ι (ofAdd (ρ g *ᵥ v)) := by
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction generalizing v with
  | mem x hx => exact hconj x hx v
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [map_mul, ← mulVec_mulVec, ← ihx, ← ihy]
    group
  | inv x _ ihx =>
    have h := ihx (ρ x⁻¹ *ᵥ v)
    rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec] at h
    rw [← h]
    group

/-- A lattice stable under conjugation by generators is normal. -/
theorem normal_range {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hconj : ∀ x ∈ S, ∀ v : Vec, x * ι (ofAdd v) * x⁻¹ = ι (ofAdd (ρ x *ᵥ v))) :
    ι.range.Normal :=
  ⟨fun _ ⟨v, hv⟩ g => ⟨ofAdd (ρ g *ᵥ toAdd v), by
    rw [← conj_of_closure hS hconj, ofAdd_toAdd, hv]⟩⟩

/-- **A Sol extension from generators.**  The conjugation is read on generators, the lattice is
separated by an action and the quotient has a section modulo the lattice. -/
theorem exists_isSolExtension {Q : Type*} [Group Q] (π : G →* Q) (hπ : Function.Surjective π)
    {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hconj : ∀ x ∈ S, ∀ v : Vec, x * ι (ofAdd v) * x⁻¹ = ι (ofAdd (ρ x *ᵥ v)))
    (hρι : ∀ v : Vec, ρ (ι (ofAdd v)) = 1) (hπι : ∀ v : Vec, π (ι (ofAdd v)) = 1)
    (σ : G →* Equiv.Perm Vec) (c : ℤ) (hc : c ≠ 0) (hσ : ∀ v : Vec, σ (ι (ofAdd v)) 0 = c • v)
    (hψ : ∀ [ι.range.Normal], ∃ ψ : Q →* G ⧸ ι.range, ∀ x ∈ S, ψ (π x) = QuotientGroup.mk x)
    (hsol : ∀ g, π g ≠ 1 → (ρ g - 1) * (ρ g - 1) ≠ 0) :
    ∃ act : Q →* Matrix (Fin 2) (Fin 2) ℤ, IsSolExtension ι π act ∧ ∀ g, act (π g) = ρ g := by
  have := normal_range hS hconj
  obtain ⟨ψ, hψ⟩ := hψ
  have hmk : ψ.comp π = QuotientGroup.mk' ι.range := MonoidHom.eq_of_eqOn_dense hS hψ
  have hker : ∀ g, π g = 1 → ∃ v : Vec, ι (ofAdd v) = g := fun g hg => by
    have e := DFunLike.congr_fun hmk g
    rw [MonoidHom.comp_apply, hg, map_one, QuotientGroup.mk'_apply] at e
    obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff g).1 e.symm
    exact ⟨toAdd v, by rwa [ofAdd_toAdd]⟩
  have hfac : π.ker ≤ ρ.ker := fun g hg => by
    obtain ⟨v, rfl⟩ := hker g hg
    exact hρι v
  choose s hs using hπ
  have hρs : ∀ g, ρ (s (π g)) = ρ g := fun g => by
    have h1 : ρ (g⁻¹ * s (π g)) = 1 := hfac (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel])
    rw [show s (π g) = g * (g⁻¹ * s (π g)) by group, map_mul, h1, mul_one]
  let act : Q →* Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := fun q => ρ (s q)
      map_one' := by
        have h1 := hρs 1
        rwa [map_one π, map_one ρ] at h1
      map_mul' := fun a b => by rw [← map_mul, ← hρs (s a * s b), map_mul, hs, hs] }
  have hact : ∀ g, act (π g) = ρ g := hρs
  refine ⟨act, ⟨fun a b hab => ?_, fun q => ⟨s q, hs q⟩, fun g => ⟨hker g, ?_⟩,
    fun g v => by rw [hact]; exact conj_of_closure hS hconj g v, fun q hq => ?_⟩, hact⟩
  · have := congrArg (fun x => σ x 0) hab
    have e : c • toAdd a = c • toAdd b := by
      rw [← hσ, ← hσ, ofAdd_toAdd, ofAdd_toAdd]; exact this
    exact toAdd.injective (smul_right_injective Vec hc e)
  · rintro ⟨v, rfl⟩
    exact hπι v
  · rw [← hs q, hact]
    exact hsol _ (by rwa [hs])

end Criterion

/-- An affine permutation of the lattice. -/
def affinePerm (M M' : Matrix (Fin 2) (Fin 2) ℤ) (h : M' * M = 1) (h' : M * M' = 1) (t : Vec) :
    Equiv.Perm Vec where
  toFun v := M *ᵥ v + t
  invFun v := M' *ᵥ (v - t)
  left_inv v := by simp [mulVec_mulVec, h]
  right_inv v := by simp [mulVec_mulVec, h']

/-- The value of an affine permutation. -/
@[simp] theorem affinePerm_apply (M M' : Matrix (Fin 2) (Fin 2) ℤ) (h h') (t v : Vec) :
    affinePerm M M' h h' t v = M *ᵥ v + t := rfl

/-- A homomorphism out of the lattice from two commuting elements. -/
def latticeHom {H : Type*} [Group H] (x y : H) (hxy : Commute x y) :
    Multiplicative Vec →* H :=
  MonoidHom.mk' (fun v => x ^ toAdd v 0 * y ^ toAdd v 1) fun v w => by
    simp only [toAdd_mul, Pi.add_apply, zpow_add]
    rw [mul_mul_mul_comm_of_commute]
    exact (hxy.zpow_zpow _ _)
where
  mul_mul_mul_comm_of_commute {a b c d : H} (h : Commute b c) :
      a * b * (c * d) = a * c * (b * d) := by
    rw [mul_assoc, ← mul_assoc b, h.eq, mul_assoc c, ← mul_assoc]

end LowDimensionalTopology.Sol
