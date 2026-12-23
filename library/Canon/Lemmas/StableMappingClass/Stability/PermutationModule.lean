/-
Permutation modules with coefficients and the vanishing of their group homology for free actions.
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Permutation modules with coefficients

For a representation `A` of `G` and a `G`-set `X` the finitely supported functions `X →₀ A` form
a representation, `g` sending `x ↦ a` to `g • x ↦ g a`.  If `X` has an equivariant map to `G`
(the action is free) its homology vanishes in positive degrees, by the contracting homotopy that
puts one more element in front of a chain.
-/

open CategoryTheory Finsupp Limits

noncomputable section

namespace StableMappingClass.GroupStability

variable {k G : Type} [CommRing k] [Group G] (A : Rep.{0} k G) (X : Type) [MulAction G X]

/-- The diagonal action on finitely supported functions with values in a representation. -/
def permRepresentation : Representation k G (X →₀ A) where
  toFun g := lsum (R := k) k fun x => lsingle (g • x) ∘ₗ A.ρ g
  map_one' := lhom_ext fun x a => by simp
  map_mul' g h := lhom_ext fun x a => by simp [mul_smul]

/-- The permutation module of `X` with coefficients in `A`. -/
abbrev permRep : Rep.{0} k G := Rep.of (permRepresentation A X)

/-- The action on a single function translates the point and acts on the value. -/
@[simp]
theorem permRepresentation_single (g : G) (x : X) (a : A) :
    permRepresentation A X g (single x a) = single (g • x) (A.ρ g a) := by
  simp [permRepresentation]

variable {A X}

/-- The contracting homotopy of the chains of a free permutation module, given by an equivariant
map to the group: the inverse of the value at the coefficient is put in front. -/
def freeHomotopy (q : X → G) (n : ℕ) :
    ((Fin n → G) →₀ (X →₀ A)) →ₗ[k] ((Fin (n + 1) → G) →₀ (X →₀ A)) :=
  lsum (R := k) k fun w => lsum (R := k) k fun y =>
    lsingle (Fin.cons (q y)⁻¹ w) ∘ₗ lsingle ((q y)⁻¹ • y) ∘ₗ A.ρ (q y)⁻¹

/-- The homotopy on a single chain puts the inverse of the group value in front. -/
@[simp]
theorem freeHomotopy_single (q : X → G) (n : ℕ) (w : Fin n → G) (y : X) (a : A) :
    freeHomotopy q n (single w (single y a)) =
      single (Fin.cons (q y)⁻¹ w) (single ((q y)⁻¹ • y) (A.ρ (q y)⁻¹ a)) := by
  rw [freeHomotopy, lsum_single, lsum_single]
  rfl

/-- Contracting the first pair of an extended tuple. -/
theorem contractNth_zero_cons {n : ℕ} (h : G) (w : Fin (n + 1) → G) :
    Fin.contractNth 0 (· * ·) (Fin.cons h w) = Fin.cons (h * w 0) (fun i => w i.succ) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.contractNth]
  | succ i => simp [Fin.contractNth]

/-- Contracting a later pair of an extended tuple. -/
theorem contractNth_succ_cons {n : ℕ} (h : G) (w : Fin (n + 1) → G) (j : Fin (n + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons h w) = Fin.cons h (Fin.contractNth j (· * ·) w) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.contractNth]
  | succ i => simp [Fin.contractNth]

/-- The homotopy identity in positive degrees. -/
theorem d_freeHomotopy {q : X → G} (hq : ∀ (g : G) x, q (g • x) = g * q x) (n : ℕ)
    (c : (Fin (n + 1) → G) →₀ (X →₀ A)) :
    (groupHomology.inhomogeneousChains.d (permRep A X) (n + 1)).hom (freeHomotopy q (n + 1) c) +
      freeHomotopy q n ((groupHomology.inhomogeneousChains.d (permRep A X) n).hom c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, add_add_add_comm, hv, hw]
  | single w s =>
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' =>
      simp only [single_add, map_add]
      rw [add_add_add_comm]
      exact congrArg₂ (· + ·) hv hv'
    | single y a =>
      simp only [freeHomotopy_single]
      erw [groupHomology.inhomogeneousChains.d_single, groupHomology.inhomogeneousChains.d_single]
      simp only [Fin.cons_zero, Fin.cons_succ, inv_inv, permRepresentation_single, map_add,
        map_sum, map_smul, freeHomotopy_single, hq, mul_inv_rev, smul_inv_smul,
        Representation.self_inv_apply]
      rw [Fin.sum_univ_succ]
      simp only [contractNth_zero_cons, contractNth_succ_cons, Fin.val_zero, Fin.val_succ,
        zero_add, pow_one, neg_smul, one_smul]
      have hy : ((q y)⁻¹ * w 0) • (w 0)⁻¹ • y = (q y)⁻¹ • y := by simp [mul_smul]
      have ha : A.ρ ((q y)⁻¹ * w 0) (A.ρ (w 0)⁻¹ a) = A.ρ (q y)⁻¹ a := by simp
      simp only [hy, ha, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
      abel

/-- A free permutation module has no homology in positive degrees. -/
theorem isZero_groupHomology_permRep {q : X → G} (hq : ∀ (g : G) x, q (g • x) = g * q x)
    (n : ℕ) : IsZero (groupHomology (permRep A X) (n + 1)) := by
  refine ((groupHomology.inhomogeneousChains (permRep A X)).exactAt_iff_isZero_homology _).1 ?_
  rw [HomologicalComplex.exactAt_iff'
    _ (n + 2) (n + 1) n (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro c hc
  refine ⟨freeHomotopy q (n + 1) c, ?_⟩
  have h := d_freeHomotopy hq n c
  have hc' : (groupHomology.inhomogeneousChains.d (permRep A X) n).hom c = 0 := by
    have := hc
    simp [ChainComplex.of.d] at this
    exact this
  rw [hc', map_zero, add_zero] at h
  simp [ChainComplex.of.d]
  exact h

/-- Sum of the translates: the map onto `A` from the free module on it. -/
def freeCover (A : Rep.{0} k G) : permRep (Rep.trivial k G A) G ⟶ A :=
  Rep.ofHom ⟨lsum (R := k) k fun g => A.ρ g, fun g => lhom_ext fun h a => by simp⟩

/-- The free cover sends a translate of a value to the translated value. -/
@[simp]
theorem freeCover_single (A : Rep.{0} k G) (g : G) (a : A) :
    (freeCover A).hom (single g a) = A.ρ g a := by
  change lsum (R := k) k (fun g => A.ρ g) (single g a) = _
  exact lsum_single _ _ _ _

/-- The free cover is surjective. -/
theorem freeCover_surjective (A : Rep.{0} k G) : Function.Surjective (freeCover A).hom :=
  fun a => ⟨single 1 a, by erw [freeCover_single, A.ρ.map_one]; rfl⟩

end StableMappingClass.GroupStability
