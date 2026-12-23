import Canon.Other.Proofs.Lemmas.Knot.Flyping.PiecePotential
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Potentials on a spherical frame

The white corners of a frame are the vertices of a graph whose arrows run from a corner to the
next one along its edge and across its crossing, with a cell in each face of either colour. On a
spherical frame a function on the arrows with sum zero round every face is therefore the
difference of a function on the corners, over any field.

## Main results

* `Canon.Flyping.Frame.eq_of_invariant`
* `Canon.Flyping.Frame.exists_potential`
-/

namespace Canon.Flyping.Frame

open Finset Module
open scoped Classical

variable {C : Type*} (F : Frame C)

/-- The white faces. -/
abbrev WhiteFace : Type _ :=
  Quotient (Relation.EqvGen.setoid fun k l => F.whiteNext k = l)

/-- The white face of a corner. -/
abbrev whiteFace (k : C × Bool) : F.WhiteFace :=
  Quotient.mk _ k

noncomputable instance [Finite C] : Fintype F.WhiteFace :=
  Fintype.ofFinite _

/-- A corner and the next one round its white face lie on one face. -/
theorem whiteFace_whiteNext (k : C × Bool) : F.whiteFace (F.whiteNext k) = F.whiteFace k :=
  (Quotient.sound (Relation.EqvGen.rel k (F.whiteNext k) rfl)).symm

variable {F} [Fintype C]

/-- A spherical frame has a crossing. -/
theorem IsSpherical.nonempty (hF : F.IsSpherical) : Nonempty (C × Bool) :=
  (Nat.card_eq_one_iff_unique.1 hF.1).2.map Quotient.out

/-- On a spherical frame a function of the corners that is unchanged along the edges and across
the crossings is constant. -/
theorem eq_of_invariant (hF : F.IsSpherical) {α : Sort*} (φ : C × Bool → α)
    (hu : ∀ k, φ (F.under k) = φ k) (hf : ∀ k, φ (flip k) = φ k) (k l : C × Bool) : φ k = φ l := by
  have := (Nat.card_eq_one_iff_unique.1 hF.1).1
  refine congrArg (Quot.lift φ ?_) (Quot.eqvGen_sound
    (Quotient.exact (Subsingleton.elim (Quotient.mk (Relation.EqvGen.setoid
      fun a b => F.under a = b ∨ flip a = b) k) (Quotient.mk _ l))))
  rintro a b (rfl | rfl)
  exacts [(hu a).symm, (hf a).symm]

variable (F) in
/-- The sums of a function on the arrows round the faces of both colours. -/
noncomputable def faceSum (K : Type*) [Field K] :
    ((C × Bool → K) × (C → K)) →ₗ[K] (F.BlackFace → K) × (F.WhiteFace → K) where
  toFun := fun p => (fun r => ∑ k with F.blackFace k = r, p.1 k,
      fun r => ∑ k with F.whiteFace k = r,
        ((if (F.under.symm k).2 then -p.2 (F.under.symm k).1 else p.2 (F.under.symm k).1) -
          p.1 (F.under.symm k)))
  map_add' p q := by
      refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
      · simp [Finset.sum_add_distrib]
      · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
  map_smul' a p := by
      refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
      · simp [Finset.mul_sum]
      · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring

/-- The sums round the faces miss at most one dimension. -/
theorem card_faces_le_finrank_range_faceSum (hF : F.IsSpherical) (K : Type*) [Field K] :
    F.numBlack + F.numWhite ≤ finrank K (LinearMap.range (F.faceSum K)) + 1 := by
  classical
  obtain ⟨k₀⟩ := hF.nonempty
  set W := LinearMap.range (F.faceSum K)
  let e : W.dualAnnihilator →ₗ[K] K :=
    { toFun := fun ψ => ψ.1 (Pi.single (F.blackFace k₀) 1, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro ψ h0
    have h0' : ψ.1 (Pi.single (F.blackFace k₀) 1, 0) = 0 := h0
    have hψ : ∀ p, ψ.1 (F.faceSum K p) = 0 := fun p =>
      (Submodule.mem_dualAnnihilator _).1 ψ.2 _ ⟨p, rfl⟩
    set A : C × Bool → K := fun k => ψ.1 (Pi.single (F.blackFace k) 1, 0)
    set B : C × Bool → K := fun k => ψ.1 (0, Pi.single (F.whiteFace k) 1)
    have hAB : ∀ k, A k = B (F.under k) := by
      intro k
      have h := hψ (Pi.single k 1, 0)
      have he : F.faceSum K (Pi.single k 1, 0) = (Pi.single (F.blackFace k) 1, 0) -
          ((0, Pi.single (F.whiteFace (F.under k)) 1) : (F.BlackFace → K) × (F.WhiteFace → K)) := by
        refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
        · simp only [faceSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter]
          rw [Finset.sum_eq_single k (fun x _ hx => by simp [hx]) (by simp)]
          simp [Pi.single_apply, eq_comm]
        · simp only [faceSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter]
          rw [← Equiv.sum_comp F.under,
            Finset.sum_eq_single k (fun x _ hx => by simp [hx]) (by simp)]
          simp only [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.zero_apply, neg_zero, ite_self,
            zero_sub, Prod.snd_sub, Pi.sub_apply, Pi.single_apply, eq_comm (a := r)]
          split_ifs <;> simp
      rw [he, map_sub] at h
      exact sub_eq_zero.1 h
    have hflip : ∀ c, B (F.under (c, false)) = B (F.under (c, true)) := by
      intro c
      have h := hψ (0, Pi.single c 1)
      have he : F.faceSum K (0, Pi.single c 1) =
          ((0, Pi.single (F.whiteFace (F.under (c, false))) 1) :
              (F.BlackFace → K) × (F.WhiteFace → K)) -
            (0, Pi.single (F.whiteFace (F.under (c, true))) 1) := by
        refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
        · simp [faceSum]
        · simp only [faceSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_zero,
            Prod.snd_sub, Pi.sub_apply, Finset.sum_filter]
          rw [← Equiv.sum_comp F.under, Fintype.sum_prod_type,
            Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp), Fintype.sum_bool]
          simp only [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_apply,
            eq_comm (a := r)]
          split_ifs <;> simp_all
      rw [he, map_sub] at h
      exact sub_eq_zero.1 h
    have hA : ∀ k, A k = 0 := fun k => by
      refine (eq_of_invariant hF A (fun k => ?_) (fun k => ?_) k k₀).trans h0'
      · exact congrArg (fun r => ψ.1 (Pi.single r 1, 0)) (F.blackFace_under k)
      · rw [hAB, hAB]
        obtain ⟨c, b⟩ := k
        cases b
        exacts [(hflip c).symm, hflip c]
    have hB : ∀ k, B k = 0 := fun k => by
      rw [← F.under.apply_symm_apply k, ← hAB, hA]
    refine Subtype.ext (LinearMap.prod_ext ?_ ?_) <;> refine LinearMap.pi_ext fun r x => ?_ <;>
      induction r using Quotient.inductionOn with | _ k => ?_
    · have h := (map_smul ψ.1 x (Pi.single (F.blackFace k) 1, 0)).trans
        ((congrArg (x • ·) (hA k)).trans (smul_zero x))
      simpa [Prod.smul_mk, ← Pi.single_smul'] using h
    · have h := (map_smul ψ.1 x (0, Pi.single (F.whiteFace k) 1)).trans
        ((congrArg (x • ·) (hB k)).trans (smul_zero x))
      simpa [Prod.smul_mk, ← Pi.single_smul'] using h
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_self] at h1
  simp only [finrank_prod, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h2
  change Nat.card F.BlackFace + Nat.card F.WhiteFace ≤ _
  omega

/-- **Potentials on a sphere.** On a spherical frame values on the arrows along the edges and
across the crossings with sum zero round each face of either colour are the differences of one
function of the corners. -/
theorem exists_potential (hF : F.IsSpherical) {K : Type*} [Field K] (f g : C × Bool → K)
    (hg : ∀ k, g (flip k) = -g k)
    (hblack : ∀ r, ∑ k with F.blackFace k = r, f k = 0)
    (hwhite : ∀ r, ∑ k with F.whiteFace k = r, (g (F.under.symm k) - f (F.under.symm k)) = 0) :
    ∃ φ : C × Bool → K, ∀ k, φ (F.under k) = φ k + f k ∧ φ (flip k) = φ k + g k := by
  classical
  let d : (C × Bool → K) →ₗ[K] (C × Bool → K) × (C → K) :=
    { toFun := fun φ => (fun k => φ (F.under k) - φ k, fun c => φ (c, true) - φ (c, false))
      map_add' := fun φ ψ => by
        refine Prod.ext (funext fun k => ?_) (funext fun c => ?_) <;> simp <;> ring
      map_smul' := fun a φ => by
        refine Prod.ext (funext fun k => ?_) (funext fun c => ?_) <;> simp <;> ring }
  have hle : LinearMap.range d ≤ LinearMap.ker (F.faceSum K) := by
    rintro _ ⟨φ, rfl⟩
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · show ∑ k with F.blackFace k = r, (φ (F.under k) - φ k) = 0
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Finset.sum_equiv F.under (fun k => by simp [blackFace_under]) fun k _ => rfl
    · calc _ = ∑ k with F.whiteFace k = r, (φ (F.whiteNext k) - φ k) := by
            refine Finset.sum_congr (by ext; simp) fun k _ => ?_
            simp only [d, LinearMap.coe_mk, AddHom.coe_mk]
            rw [F.under.apply_symm_apply]
            simp only [whiteNext, Equiv.trans_apply, flip_apply]
            rcases F.under.symm k with ⟨c, b⟩
            cases b <;> simp
        _ = 0 := by
            rw [Finset.sum_sub_distrib, sub_eq_zero]
            exact Finset.sum_equiv F.whiteNext (fun k => by simp [whiteFace_whiteNext])
              fun k _ => rfl
  obtain ⟨k₀⟩ := hF.nonempty
  let ev : LinearMap.ker d →ₗ[K] K := (LinearMap.proj k₀).comp (LinearMap.ker d).subtype
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨φ, hφ⟩ h0
    rw [LinearMap.mem_ker] at hφ
    refine Subtype.ext (funext fun k =>
      (eq_of_invariant hF φ (fun k => ?_) (fun k => ?_) k k₀).trans h0)
    · exact sub_eq_zero.1 (congrFun (congrArg Prod.fst hφ) k)
    · have h := sub_eq_zero.1 (congrFun (congrArg Prod.snd hφ) k.1)
      obtain ⟨c, b⟩ := k
      cases b
      exacts [h, h.symm]
  have h1 := LinearMap.finrank_le_finrank_of_injective hev
  have h2 := LinearMap.finrank_range_add_finrank_ker d
  have h3 := LinearMap.finrank_range_add_finrank_ker (F.faceSum K)
  have h4 := card_faces_le_finrank_range_faceSum hF K
  rw [finrank_self] at h1
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_bool]
    at h2 h3
  have h5 := hF.2
  have heq : LinearMap.range d = LinearMap.ker (F.faceSum K) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hmem : (f, fun c => g (c, false)) ∈ LinearMap.ker (F.faceSum K) := by
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · simpa [faceSum, Finset.sum_filter] using hblack r
    · refine Eq.trans ?_ (hwhite r)
      refine Finset.sum_congr (by ext; simp) fun k _ => ?_
      rcases F.under.symm k with ⟨c, b⟩
      cases b
      · simp
      · have := hg (c, false)
        simp at this
        simp [this]
  rw [← heq] at hmem
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨φ, fun k => ⟨?_, ?_⟩⟩
  · have h := congrFun (congrArg Prod.fst hφ) k
    simp only [d, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [← h]; ring
  · obtain ⟨c, b⟩ := k
    have h : φ (c, true) - φ (c, false) = g (c, false) := congrFun (congrArg Prod.snd hφ) c
    have hg' := hg (c, false)
    cases b
    · simp [← h]
    · simp only [flip_apply, Bool.not_false, Bool.not_true] at hg' ⊢
      rw [hg', ← h]; ring

end Canon.Flyping.Frame
