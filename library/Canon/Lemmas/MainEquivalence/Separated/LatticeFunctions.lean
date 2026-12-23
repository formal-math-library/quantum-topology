/-
Functions on a torsor that are integral at a frame.
-/
import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.AffineGroup.TorsorLifting.SplitForms
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Functions that are integral at a frame

A torsor over `S` is a lattice in its restriction to a localisation `S'` of `S` at an element `s₀`.
A function on the restriction all translates of which are integral at a frame of the lattice is a
function on the lattice.  So two lattices with a common frame are equal.

## Main results

* `MainEquivalence.exists_mul_eq_of_forall`: denominators of functions on a torsor.
* `MainEquivalence.mem_range_of_map_coact_mem_range`: functions with integral translates.
* `MainEquivalence.exists_apply_eq_of_comp_eq`: two lattices with a common frame.
-/

noncomputable section

universe u

open HopfAlgebra WithConv
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S S' S₁ : Type u} [CommRing S]
  [Algebra k S] [CommRing S'] [Algebra k S'] [CommRing S₁] [Algebra k S₁] {φ : S →ₐ[k] S'}
  {φ₁ : S₁ →ₐ[k] S'} {T : AffineTorsor k H S} {T' : AffineTorsor k H S₁} {U : AffineTorsor k H S'}
  {E O F : Type u} [CommRing E] [Algebra k E] [CommRing O] [Algebra k O] [CommRing F] [Algebra k F]

/-- If the functions on the base have denominators in a monoid, so have the functions on a
torsor. -/
theorem exists_mul_eq_of_forall (m : AffineTorsor.Hom φ T U) {M : Submonoid S}
    (h : ∀ s', ∃ t ∈ M, ∃ s, φ t * s' = φ s) (w : U.A) :
    ∃ t ∈ M, ∃ a, algebraMap S' U.A (φ t) * w = m.toAlgHom a := by
  induction w using m.induction_on with
  | zero => exact ⟨1, M.one_mem, 0, by rw [mul_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨t, ht, a, hx⟩ := hx
    obtain ⟨t', ht', b, hy⟩ := hy
    refine ⟨t * t', M.mul_mem ht ht', algebraMap S T.A t' * a + algebraMap S T.A t * b, ?_⟩
    simp only [map_add, map_mul, m.map_algebraMap, ← hx, ← hy]
    ring
  | mul x a =>
    obtain ⟨t, ht, s, h⟩ := h x
    refine ⟨t, ht, algebraMap S T.A s * a, ?_⟩
    rw [← mul_assoc, ← map_mul, h, map_mul, m.map_algebraMap]

/-- A function on a torsor whose translates vanish at a point comes from the functions on the base
that vanish there. -/
private theorem mem_smul_top_of_map_coact_eq_zero (x : T.A →ₐ[k] E) {a : T.A}
    (ha : Algebra.TensorProduct.map x (AlgHom.id k H) (T.coaction.coact a) = 0) :
    a ∈ RingHom.ker (x.toRingHom.comp (algebraMap S T.A)) • (⊤ : Submodule S T.A) := by
  let _ : Algebra S E := (x.toRingHom.comp (algebraMap S T.A)).toAlgebra
  have : IsScalarTower k S E := .of_algebraMap_eq fun c => by
    change _ = x (algebraMap S T.A (algebraMap k S c))
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  have hfl := T.isTorsor.faithfullyFlat
  let I := RingHom.ker (algebraMap S E)
  let x₁ : T.A →ₐ[k] E ⊗[S] T.A :=
    ((Algebra.TensorProduct.includeLeft (R := S) (S := S) (B := T.A)).restrictScalars k).comp x
  let y₁ : T.A →ₐ[k] E ⊗[S] T.A :=
    (Algebra.TensorProduct.includeRight (R := S) (A := E)).restrictScalars k
  obtain ⟨g, hg, -⟩ := T.isTorsor.existsUnique_act_eq x₁ y₁ fun s => by
    change (algebraMap S E s) ⊗ₜ[S] (1 : T.A) = 1 ⊗ₜ[S] algebraMap S T.A s
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul s
  have h1 : (1 : E) ⊗ₜ[S] a = 0 := by
    have h2 : ∀ z : T.A ⊗[k] H, Algebra.TensorProduct.lift x₁ g.ofConv (fun _ _ => Commute.all _ _)
        z = Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeLeft (R := S) (S := S)
          (A := E) (B := T.A)).restrictScalars k) g.ofConv (fun _ _ => Commute.all _ _)
            (Algebra.TensorProduct.map x (AlgHom.id k H) z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [x₁]
    have h4 : T.isAlgebraCoaction.act x₁ g a = (1 : E) ⊗ₜ[S] a := by rw [hg]; rfl
    rw [← h4, RightComodule.IsAlgebraCoaction.act_apply, h2, ha, map_zero]
  have h3 : (Ideal.Quotient.mk I 1) ⊗ₜ[S] a = 0 := by
    let f₀ : S ⧸ I →ₐ[S] E := Ideal.Quotient.liftₐ I (Algebra.ofId S E) fun s hs => hs
    let f : S ⧸ I →ₗ[S] E := f₀.toLinearMap
    have hf : Function.Injective f := (injective_iff_map_eq_zero _).2 fun s hs => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact Ideal.Quotient.eq_zero_iff_mem.2 hs
    refine Module.Flat.rTensor_preserves_injective_linearMap f hf ?_
    rw [map_zero, LinearMap.rTensor_tmul]
    exact (congrArg (· ⊗ₜ[S] a) (map_one f₀)).trans h1
  have h4 := congrArg (TensorProduct.quotTensorEquivQuotSMul T.A I) h3
  rw [map_zero, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] at h4
  exact (Submodule.Quotient.mk_eq_zero _).1 h4

/-- If the functions on the base that vanish at the point are the multiples of one of them, so are
the functions on the torsor whose translates vanish at it. -/
private theorem dvd_of_map_coact_eq_zero (x : T.A →ₐ[k] E) {s₀ : S}
    (hs₀ : ∀ s, x (algebraMap S T.A s) = 0 → s₀ ∣ s) {a : T.A}
    (ha : Algebra.TensorProduct.map x (AlgHom.id k H) (T.coaction.coact a) = 0) :
    algebraMap S T.A s₀ ∣ a := by
  refine Submodule.smul_induction_on (mem_smul_top_of_map_coact_eq_zero x ha) (fun s hs b _ => ?_)
    fun a b => dvd_add
  rw [Algebra.smul_def]
  exact (map_dvd (algebraMap S T.A) (hs₀ s hs)).mul_right b

/-- Maps of torsors and points move the coactions. -/
private theorem map_coact_hom (m : AffineTorsor.Hom φ T U) {x : T.A →ₐ[k] O} {z : U.A →ₐ[k] F}
    {i : O →ₐ[k] F} (hzx : z.comp m.toAlgHom = i.comp x) (a : T.A) :
    Algebra.TensorProduct.map z (AlgHom.id k H) (U.coaction.coact (m.toAlgHom a)) =
      Algebra.TensorProduct.map i (AlgHom.id k H) (Algebra.TensorProduct.map x (AlgHom.id k H)
        (T.coaction.coact a)) := by
  have h : U.coaction.coact (m.toAlgHom a) =
      Algebra.TensorProduct.map m.toAlgHom (AlgHom.id k H) (T.coaction.coact a) :=
    (m.isEquivariant.apply a).symm
  rw [h, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp, hzx]

variable (m : AffineTorsor.Hom φ T U) {s₀ : S} (hu : IsUnit (φ s₀))
  (hdiv : ∀ s', ∃ t ∈ Submonoid.powers s₀, ∃ s, φ t * s' = φ s) {x : T.A →ₐ[k] O}
  {z : U.A →ₐ[k] F} {i : O →ₐ[k] F} (hi : Function.Injective i)
  (hzx : z.comp m.toAlgHom = i.comp x) {q : O →ₐ[k] E} (hq : q (x (algebraMap S T.A s₀)) = 0)
  (hker : ∀ s, q (x (algebraMap S T.A s)) = 0 → s₀ ∣ s)

include hu hdiv hi hzx hq hker

/-- **Functions with integral translates** at a point of a lattice are functions on the lattice. -/
theorem mem_range_of_map_coact_mem_range {w : U.A} {b : O ⊗[k] H}
    (hb : Algebra.TensorProduct.map z (AlgHom.id k H) (U.coaction.coact w) =
      Algebra.TensorProduct.map i (AlgHom.id k H) b) : ∃ a, m.toAlgHom a = w := by
  obtain ⟨_, ⟨N, rfl⟩, a, h⟩ := exists_mul_eq_of_forall m hdiv w
  simp only [map_pow] at h
  induction N generalizing a with
  | zero => exact ⟨a, by rw [← h, pow_zero, one_mul]⟩
  | succ N ih =>
    have hi' : Function.Injective (Algebra.TensorProduct.map i (AlgHom.id k H)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := H) i.toLinearMap hi
    have h1 : Algebra.TensorProduct.map x (AlgHom.id k H) (T.coaction.coact a) =
        (x (algebraMap S T.A s₀) ^ (N + 1)) ⊗ₜ[k] (1 : H) * b := hi' (by
      have h5 : U.coaction.coact (algebraMap S' U.A (φ s₀) ^ (N + 1)) =
          (algebraMap S' U.A (φ s₀) ^ (N + 1)) ⊗ₜ[k] (1 : H) := by
        rw [← map_pow]
        exact RightComodule.mem_invariants.1 (U.isTorsor.isInvariantOver _)
      have h6 : z (algebraMap S' U.A (φ s₀)) = i (x (algebraMap S T.A s₀)) := by
        rw [← m.map_algebraMap]
        exact DFunLike.congr_fun hzx _
      rw [← map_coact_hom m hzx, ← h, U.isAlgebraCoaction.coact_mul, h5, map_mul, map_mul, ← hb,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_pow, map_pow, h6])
    have h2 : Algebra.TensorProduct.map (q.comp x) (AlgHom.id k H) (T.coaction.coact a) = 0 := by
      have h3 := congrArg (Algebra.TensorProduct.map q (AlgHom.id k H)) h1
      rw [map_mul, Algebra.TensorProduct.map_tmul, map_pow, hq, zero_pow N.succ_ne_zero,
        TensorProduct.zero_tmul, zero_mul, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
        AlgHom.comp_id] at h3
      exact h3
    obtain ⟨a', rfl⟩ := dvd_of_map_coact_eq_zero (q.comp x) hker h2
    refine ih a' ((hu.map (algebraMap S' U.A)).mul_left_cancel ?_)
    rw [← mul_assoc, ← pow_succ', h, map_mul, m.map_algebraMap]

/-- **Two lattices with a common frame agree.** -/
theorem exists_apply_eq_of_comp_eq (n : AffineTorsor.Hom φ₁ T' U) {y : T'.A →ₐ[k] O}
    (hzy : z.comp n.toAlgHom = i.comp y) (b : T'.A) : ∃ a, m.toAlgHom a = n.toAlgHom b :=
  mem_range_of_map_coact_mem_range m hu hdiv hi hzx hq hker (map_coact_hom n hzy b)

end MainEquivalence

end
