import Canon.Other.Proofs.Lemmas.Manifold.FillingTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Straightening
import Mathlib.Topology.Separation.Connected

/-!
# Bands round meridians of the torus

A band round a simple closed curve of meridian slope is, after a linear change of its height and
a homeomorphism of the torus, the standard band round the meridian, the parameter of the curve
kept.

## Main results

* `Canon.exists_homeomorph_meridianBand`
-/

noncomputable section

open Set Function Topology
open scoped Real

namespace Canon

/-- The exchange of the factors takes curves of meridian slope to curves of slope zero. -/
theorem isRepresentedBy_zero_swap {C : Set Torus} (h : Slope.meridian.IsRepresentedBy C) :
    (Slope.ofRat ((0 : ℚ) : OnePoint ℚ)).IsRepresentedBy
      (Homeomorph.prodComm Circle Circle '' C) := by
  have h0 : Slope.ofRat ((0 : ℚ) : OnePoint ℚ) = Slope.ofCoprime 0 1 isCoprime_one_right := rfl
  rw [h0]
  refine Slope.IsRepresentedBy.map_ofCoprime (p := 1) (q := 0) (h := isCoprime_one_left) _ ?_ h
  rw [← range_comp]
  exact congrArg range (funext fun z => by simp [torusCurve])

/-- A band round a curve of meridian slope in the torus is, near the curve, carried to the
standard band round the meridian by a homeomorphism of the torus, after scaling its heights by
`1 / 2π`. -/
theorem exists_homeomorph_meridianBand {j : Circle × ℝ → Torus} (hj : IsOpenEmbedding j)
    (hslope : Slope.meridian.IsRepresentedBy (range fun z => j (z, 0))) :
    ∃ g : Torus ≃ₜ Torus, ∀ (z : Circle) (s : ℝ), |s| ≤ π / 2 →
      j (z, 1 / (2 * π) * s) = g (Circle.exp s, z) := by
  let sw : Torus ≃ₜ Torus := Homeomorph.prodComm Circle Circle
  let i : Circle → Torus := fun z => sw (j (z, 0))
  have hic : Continuous i := sw.continuous.comp (hj.continuous.comp (Continuous.prodMk_left 0))
  have hii : Injective i := fun z w h =>
    congrArg Prod.fst (hj.injective (sw.injective h))
  set B := range i
  let hom : Circle ≃ₜ B := (hic.isClosedEmbedding hii).isEmbedding.toHomeomorph
  let k : B × Ioo (-1 : ℝ) 1 → Torus := fun p => sw (j (hom.symm p.1, p.2))
  have hk : IsOpenEmbedding k := sw.isOpenEmbedding.comp
    (hj.comp (hom.symm.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal))
  have hk0 : ∀ b, k (b, ⟨0, by norm_num⟩) = b := fun b => by
    show i (hom.symm b) = b
    exact congrArg Subtype.val (hom.apply_symm_apply b)
  have hBc : IsConnected B := isConnected_range hic
  have hBs : ∀ x ∈ B, (Slope.ofRat ((0 : ℚ) : OnePoint ℚ)).IsRepresentedBy
      (connectedComponentIn B x) := fun x hx => by
    rw [hBc.isPreconnected.connectedComponentIn hx]
    convert isRepresentedBy_zero_swap hslope using 1
    rw [← range_comp]
    rfl
  obtain ⟨n, hn, -, ε, hεc, hε, ψ, -, hψB, hψ⟩ := exists_torus_straightening
    (isCompact_range hic) hBc.nonempty hk hk0 hBs (β := fun _ => 0) continuous_const
    (fun _ => by simp) (a := 1 / 4) (by norm_num) (by norm_num)
  have hψ' : ψ '' B = {z : Torus | ∃ k : ℤ, z.2 = Circle.exp (k * (2 * π / n))} := by
    rw [hψB]
    ext ⟨u, v⟩
    constructor
    · rintro ⟨x, y, h, k, hk⟩
      exact ⟨k, (congrArg Prod.snd h).trans (by rw [sub_zero] at hk; rw [hk])⟩
    · rintro ⟨k, hk : v = _⟩
      exact ⟨Complex.arg u, _, Prod.ext (Circle.exp_arg u).symm hk, k, sub_zero _⟩
  -- there is one circle only
  have hn1 : n = 1 := by
    by_contra h1
    have hconn := (hBc.image ψ ψ.continuous.continuousOn).image Prod.snd continuousOn_snd
    set S := Prod.snd '' (ψ '' B)
    have hS : S = range fun k : ℤ => Circle.exp (k * (2 * π / n)) := by
      simp only [S, hψ']
      ext v
      exact ⟨fun ⟨z, ⟨k, hk⟩, hz⟩ => ⟨k, hk.symm.trans hz⟩,
        fun ⟨k, hk⟩ => ⟨(1, v), ⟨k, hk.symm⟩, rfl⟩⟩
    have hfin : S.Finite := by
      refine (finite_range fun k : Fin n => Circle.exp ((k : ℕ) * (2 * π / n))).subset ?_
      rw [hS]
      rintro _ ⟨k, rfl⟩
      refine ⟨⟨(k % n).toNat, ?_⟩, ?_⟩
      · have := Int.emod_lt_of_pos k (show (0 : ℤ) < n by exact_mod_cast hn)
        have := Int.emod_nonneg k (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
        omega
      · refine Circle.exp_eq_exp.2 ⟨-(k / n), ?_⟩
        have h2 : ((k % n).toNat : ℤ) = k % n :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hn.ne'))
        have h3 : (((k % n).toNat : ℕ) : ℝ) = (k : ℝ) - n * (k / n : ℤ) := by
          exact_mod_cast h2.trans (Int.emod_def k n)
        show (((k % n).toNat : ℕ) : ℝ) * (2 * π / n) = _
        rw [h3]
        push_cast
        field_simp
        ring
    have hsub : S.Subsingleton := Set.not_nontrivial_iff.1 fun hnt =>
      IsPreconnected.infinite_of_nontrivial hconn.isPreconnected hnt hfin
    have h2 : Circle.exp (((1 : ℤ) : ℝ) * (2 * π / n)) = Circle.exp (((0 : ℤ) : ℝ) * (2 * π / n)) :=
      hsub (hS ▸ ⟨1, rfl⟩) (hS ▸ ⟨0, rfl⟩)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have hm' : (1 : ℝ) = n * m := by
      push_cast at hm
      field_simp at hm
      nlinarith [Real.pi_pos]
    have : (1 : ℤ) = n * m := by exact_mod_cast hm'
    exact h1 (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) this.symm)
  subst hn1
  have hsnd : ∀ b : B, (ψ b).2 = 1 := fun b => by
    obtain ⟨k, hk⟩ := hψ'.le (mem_image_of_mem ψ b.2)
    rw [hk, Nat.cast_one, div_one, Circle.exp_int_mul_two_pi]
  -- the parameter of the curve
  let lam : Circle → Circle := fun z => (ψ (hom z : Torus)).1
  have hlc : Continuous lam := by fun_prop
  have hlb : Bijective lam := by
    refine ⟨fun z w h => hom.injective (Subtype.ext (ψ.injective (Prod.ext h ?_))), fun u => ?_⟩
    · rw [hsnd, hsnd]
    · obtain ⟨b, hb, hbu⟩ := hψ'.ge (show ((u, 1) : Torus) ∈ _ from ⟨0, by simp⟩)
      exact ⟨hom.symm ⟨b, hb⟩, by simp [lam, hbu]⟩
  let lamH : Circle ≃ₜ Circle := hlc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective lam hlb)
  set b₀ : B := ⟨i 1, mem_range_self 1⟩
  have hconst : ∀ b, ε b = ε b₀ := fun b => by
    have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.1 hBc.isPreconnected
    exact hεc.apply_eq_of_preconnectedSpace b b₀
  let flip : Circle ≃ₜ Circle := if ε b₀ = 1 then Homeomorph.refl _ else Homeomorph.inv Circle
  have hflip : ∀ s : ℝ, flip (Circle.exp s) = Circle.exp (ε b₀ * s) := fun s => by
    rcases hε b₀ with h | h
    · simp [flip, h]
    · simp [flip, h, Circle.exp_neg]
      norm_num
  let M : Torus ≃ₜ Torus := sw.trans (lamH.prodCongr flip)
  refine ⟨(M.trans ψ.symm).trans sw, fun z s hs => ?_⟩
  have ht : |1 / (2 * π) * s| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
    calc 1 / (2 * π) * |s| ≤ 1 / (2 * π) * (π / 2) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 / 4 := by field_simp; ring
  have hlt := abs_lt.1 (ht.trans_lt (by norm_num : (1 / 4 : ℝ) < 1))
  have h := hψ (hom z) ⟨_, hlt⟩ ht
  have hM : ψ (sw (j (z, 1 / (2 * π) * s))) = M (Circle.exp s, z) := by
    have hk' : k (hom z, ⟨_, hlt⟩) = sw (j (z, 1 / (2 * π) * s)) := by
      simp only [k, hom.symm_apply_apply]
    rw [← hk', h, hsnd, hconst]
    show (lam z, _) = (lam z, flip (Circle.exp s))
    rw [hflip, one_mul]
    congr 2
    push_cast
    field_simp
  show j (z, 1 / (2 * π) * s) = sw (ψ.symm (M (Circle.exp s, z)))
  rw [← hM, ψ.symm_apply_apply]
  simp [sw]

end Canon

end
