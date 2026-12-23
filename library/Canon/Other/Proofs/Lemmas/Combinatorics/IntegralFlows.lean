import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Complex flows that are balanced modulo two

On a finite directed graph, complex weights of the edges whose net flow out of every vertex is an
even integer are twice integers plus a complex combination of integral flows.

## Main results

* `Canon.exists_integral_flows`
-/

noncomputable section

open Finset

namespace Canon

variable {E C : Type*} [Fintype E] [DecidableEq C] (src tgt : E → C)

/-- The net flow of weights of the edges out of a vertex. -/
def netFlow {R : Type*} [AddCommGroup R] (g : E → R) (c : C) : R :=
  ∑ e, ((if src e = c then g e else 0) - if tgt e = c then g e else 0)

lemma map_netFlow {R S F : Type*} [AddCommGroup R] [AddCommGroup S] [FunLike F R S]
    [AddMonoidHomClass F R S] (φ : F) (g : E → R) (c : C) :
    φ (netFlow src tgt g c) = netFlow src tgt (fun e => φ (g e)) c := by
  simp only [netFlow, map_sum, map_sub, apply_ite φ, map_zero]

lemma netFlow_add {R : Type*} [AddCommGroup R] (g g' : E → R) (c : C) :
    netFlow src tgt (g + g') c = netFlow src tgt g c + netFlow src tgt g' c := by
  simp only [netFlow, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> abel

variable [Fintype C]

/-- Weights on the vertices pair with a flow through their differences along the edges. -/
lemma sum_netFlow_mul {R : Type*} [CommRing R] (g : E → R) (P : C → R) :
    ∑ c, netFlow src tgt g c * P c = ∑ e, g e * (P (src e) - P (tgt e)) := by
  simp only [netFlow, sum_mul, sub_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib, sum_ite_eq univ (src e), sum_ite_eq univ (tgt e)]
  simp [mul_sub]

/-- Integers that are half of the net flow of complex weights are a net flow of integers. -/
theorem exists_netFlow_eq {g : E → ℂ} {b : C → ℤ}
    (h : ∀ c, netFlow src tgt g c = 2 * b c) : ∃ n : E → ℤ, ∀ c, netFlow src tgt n c = b c := by
  let D : (E → ℤ) →+ C → ℤ := AddMonoidHom.mk' (fun n c => netFlow src tgt n c)
    fun n n' => funext fun c => netFlow_add src tgt n n' c
  suffices hb : b ∈ D.range by
    obtain ⟨n, hn⟩ := hb
    exact ⟨n, congrFun hn⟩
  rw [← QuotientAddGroup.eq_zero_iff]
  refine CharacterModule.eq_zero_of_character_apply fun φ => ?_
  classical
  let p : C → AddCircle (1 : ℚ) := fun c => φ (QuotientAddGroup.mk (Pi.single c 1))
  have hp : ∀ e, p (src e) = p (tgt e) := fun e => by
    have hmem : (Pi.single (src e) 1 - Pi.single (tgt e) 1 : C → ℤ) ∈ D.range :=
      ⟨Pi.single e 1, funext fun c => by
        rw [show D (Pi.single e 1) c = netFlow src tgt (Pi.single e 1) c from rfl, netFlow,
          sum_eq_single e (fun e' _ he => by simp [he]) (fun h => absurd (mem_univ e) h)]
        simp [Pi.single_apply, eq_comm]⟩
    have := congrArg φ ((QuotientAddGroup.eq_zero_iff _).2 hmem)
    rwa [QuotientAddGroup.mk_sub, map_sub, map_zero, sub_eq_zero] at this
  let P : C → ℚ := fun c => (p c).out
  have hP : ∀ c, ((P c : ℚ) : AddCircle (1 : ℚ)) = p c := fun c => Quotient.out_eq _
  have hval : φ (QuotientAddGroup.mk b) = ((∑ c, b c • P c : ℚ) : AddCircle (1 : ℚ)) := by
    have e : b = ∑ c, b c • (Pi.single c 1 : C → ℤ) := funext fun c => by
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e]
    rw [show (QuotientAddGroup.mk (∑ c, b c • (Pi.single c 1 : C → ℤ)) : _ ⧸ D.range) =
      ∑ c, b c • QuotientAddGroup.mk (Pi.single c 1) from
      (map_sum (QuotientAddGroup.mk' D.range) _ _).trans (sum_congr rfl fun c _ => map_zsmul _ _ _),
      map_sum, show ((∑ c, b c • P c : ℚ) : AddCircle (1 : ℚ)) =
        ∑ c, b c • ((P c : ℚ) : AddCircle (1 : ℚ)) from
      (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) (fun c => b c • P c) _).trans
        (sum_congr rfl fun c _ => map_zsmul _ _ _)]
    exact sum_congr rfl fun c _ => by rw [map_zsmul, hP]
  have hPe : ∀ e, P (src e) = P (tgt e) := fun e => congrArg Quotient.out (hp e)
  have hsum : (2 : ℂ) * ((∑ c, b c • P c : ℚ) : ℂ) = 0 := by
    have e := sum_netFlow_mul src tgt g fun c => (P c : ℂ)
    simp only [h, hPe, sub_self, mul_zero, sum_const_zero] at e
    rw [← e, Rat.cast_sum, mul_sum]
    exact sum_congr rfl fun c _ => by simp [zsmul_eq_mul, mul_assoc]
  rw [hval, Rat.cast_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left two_ne_zero)]
  rfl

/-- **Weights balanced modulo two are combinations of integral flows, up to twice integers.** -/
theorem exists_integral_flows {g : E → ℂ} (h : ∀ c, ∃ b : ℤ, netFlow src tgt g c = 2 * b) :
    ∃ (m : ℕ) (a : Fin m → ℂ) (w : Fin m → E → ℤ) (n : E → ℤ),
      (∀ j c, netFlow src tgt (w j) c = 0) ∧ ∀ e, g e = 2 * n e + ∑ j, a j * w j e := by
  classical
  choose b hb using h
  obtain ⟨n, hn⟩ := exists_netFlow_eq src tgt hb
  let f : E → ℂ := fun e => g e - 2 * n e
  have hf : ∀ c, netFlow src tgt f c = 0 := fun c => by
    have e : netFlow src tgt f c + netFlow src tgt (fun e => (2 : ℂ) * n e) c =
        netFlow src tgt g c := by
      rw [← netFlow_add]
      congr 1
      funext e
      simp [f]
    have e2 : netFlow src tgt (fun e => (2 : ℂ) * n e) c = 2 * (b c : ℂ) := by
      rw [← hn c]
      exact (map_netFlow src tgt ((AddMonoidHom.mulLeft (2 : ℂ)).comp (Int.castAddHom ℂ)) n c).symm
    rw [hb, e2] at e
    linear_combination e
  let W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range f)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range f)
  let B := Module.finBasis ℚ W
  let F : E → W := fun e => ⟨f e, Submodule.subset_span ⟨e, rfl⟩⟩
  have hF : ∀ c, netFlow src tgt F c = 0 := fun c =>
    W.subtype_injective (by rw [map_netFlow, map_zero]; exact hf c)
  let q : Fin (Module.finrank ℚ W) → E → ℚ := fun j e => B.coord j (F e)
  have hq : ∀ j c, netFlow src tgt (q j) c = 0 := fun j c => by
    rw [← map_netFlow src tgt (B.coord j) F c, hF, map_zero]
  let d : ℕ := ∏ j, ∏ e, (q j e).den
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2
    (prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun e _ => (q j e).den_pos.ne')
  have hw : ∀ j e, ∃ z : ℤ, (z : ℚ) = d * q j e := fun j e => by
    obtain ⟨k, hk⟩ : (q j e).den ∣ d :=
      (dvd_prod_of_mem (fun e => (q j e).den) (mem_univ e)).trans
        (dvd_prod_of_mem (fun j => ∏ e, (q j e).den) (mem_univ j))
    refine ⟨(q j e).num * k, ?_⟩
    rw [hk]
    push_cast
    linear_combination (-(k : ℚ)) * (q j e).mul_den_eq_num
  choose w hw using hw
  refine ⟨_, fun j => (B j : ℂ) / d, w, n, fun j c => ?_, fun e => ?_⟩
  · refine Int.cast_injective (α := ℚ) ?_
    refine (map_netFlow src tgt (Int.castAddHom ℚ) (w j) c).trans ?_
    simp only [Int.coe_castAddHom, hw, Int.cast_zero]
    rw [show netFlow src tgt (fun e => (d : ℚ) * q j e) c = (d : ℚ) * netFlow src tgt (q j) c from
      (map_netFlow src tgt (AddMonoidHom.mulLeft (d : ℚ)) (q j) c).symm, hq, mul_zero]
  · have he : f e = ∑ j, (q j e : ℂ) * (B j : ℂ) := by
      have e' : ((∑ j, B.repr (F e) j • B j : W) : ℂ) = f e := by rw [B.sum_repr]
      rw [← e', Submodule.coe_sum]
      exact sum_congr rfl fun j _ => by simp [q, Rat.smul_def]
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (fun h => hd (by simp [h]))
    calc g e = 2 * n e + f e := by simp [f]
      _ = _ := by
        rw [he]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [show ((w j e : ℤ) : ℂ) = (d : ℂ) * (q j e : ℂ) by exact_mod_cast hw j e]
        field_simp

end Canon

end
