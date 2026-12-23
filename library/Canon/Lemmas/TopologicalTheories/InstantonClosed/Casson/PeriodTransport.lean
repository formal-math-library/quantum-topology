/-
Twisted cocycles on loops as periods on all paths, and twisted cocycles of free groups.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatTransport
import Canon.Lemmas.InstantonFloer.Closed.HolonomyWeight
import Mathlib.Algebra.DualNumber
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Periods of twisted cocycles

Over a path transport with values in the unit quaternions a twisted cocycle `c` on the loops,
`c (g g') = h'⁻¹ (c g) h' + c g'` for the holonomies `h'` as for left translated derivatives, is
the value on loops of periods on all paths, additive up to the transport and invariant under
homotopy.  On a free group such cocycles take every value on the generators: they are read from
homomorphisms to the units of the dual quaternions.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_periodTransport`: periods on all paths.
* `FarTopology.InstantonClosed.Casson.exists_freeTwistedCocycle`,
  `FarTopology.InstantonClosed.Casson.continuous_freeTwistedCocycle`: cocycles of free groups.
-/

open scoped Quaternion
open InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

/-- The vector `v` read after the transport `k`. -/
def transportVector (k : unitary ℍ[ℝ]) (v : ℍ[ℝ]) : ℍ[ℝ] := star (k : ℍ[ℝ]) * v * (k : ℍ[ℝ])

/-- The transport of a vector by a product. -/
theorem transportVector_mul (k k' : unitary ℍ[ℝ]) (v : ℍ[ℝ]) :
    transportVector (k * k') v = transportVector k' (transportVector k v) := by
  simp [transportVector, mul_assoc]

/-- The unit moves nothing. -/
theorem transportVector_one (v : ℍ[ℝ]) : transportVector 1 v = v := by simp [transportVector]

/-- The transport of vectors is additive. -/
theorem transportVector_add (k : unitary ℍ[ℝ]) (v w : ℍ[ℝ]) :
    transportVector k (v + w) = transportVector k v + transportVector k w := by
  simp [transportVector, mul_add, add_mul]

/-- The transport of a difference. -/
theorem transportVector_sub (k : unitary ℍ[ℝ]) (v w : ℍ[ℝ]) :
    transportVector k (v - w) = transportVector k v - transportVector k w := by
  simp [transportVector, mul_sub, sub_mul]

/-- The transport keeps the Lie algebra. -/
theorem re_transportVector (k : unitary ℍ[ℝ]) {v : ℍ[ℝ]} (hv : v.re = 0) :
    (transportVector k v).re = 0 := by
  rw [transportVector, re_star_mul_mul (Unitary.mem_iff.1 k.2).1, hv]

/-- The transport of vectors is continuous. -/
theorem continuous_transportVector {Q : Type*} [TopologicalSpace Q] {k : Q → unitary ℍ[ℝ]}
    {v : Q → ℍ[ℝ]} (hk : Continuous fun q => (k q : ℍ[ℝ])) (hv : Continuous v) :
    Continuous fun q => transportVector (k q) (v q) :=
  (hk.star.mul hv).mul hk

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]

/-- **Periods on all paths** of a family of twisted cocycles on the loops, moving continuously
where the transports and the cocycles do. -/
theorem exists_periodTransport {Q : Type*} [TopologicalSpace Q]
    (τ : Q → PathTransport X (unitary ℍ[ℝ]))
    (hτc : ∀ {a b : X} (p : Path a b), Continuous fun q => ((τ q).toFun p : ℍ[ℝ])) (x₀ : X)
    {c : Q → FundamentalGroup X x₀ → ℍ[ℝ]} (hre : ∀ q g, (c q g).re = 0)
    (hcc : ∀ g, Continuous fun q => c q g)
    (hc : ∀ q g g', c q (g * g') = transportVector ((τ q).holonomyHom x₀ g') (c q g) + c q g') :
    ∃ P : Q → ∀ {a b : X}, Path a b → ℍ[ℝ],
      (∀ {a b : X} (r : Path a b), Continuous fun q => P q r) ∧ ∀ q,
      (∀ {a b : X} (r : Path a b), (P q r).re = 0) ∧
      (∀ {a b d : X} (r : Path a b) (r' : Path b d),
        P q (r.trans r') = transportVector ((τ q).toFun r') (P q r) + P q r') ∧
      (∀ {a b : X} {r r' : Path a b}, r.Homotopic r' → P q r = P q r') ∧
      ∀ p : Path x₀ x₀, P q p = transportVector ((τ q).toFun p)
        (c q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) := by
  let s : ∀ y, Path x₀ y := fun y => PathConnectedSpace.somePath x₀ y
  let γ : ∀ y, Path x₀ y := fun y => (s x₀).symm.trans (s y)
  have hγ : Path.Homotopic.Quotient.mk (γ x₀) = Path.Homotopic.Quotient.mk (Path.refl x₀) :=
    Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflSymmTrans _).symm⟩
  let l : ∀ {a b : X}, Path a b → Path x₀ x₀ := fun {a b} r => ((γ a).trans r).trans (γ b).symm
  let C : Q → ∀ {a b : X}, Path a b → ℍ[ℝ] := fun q {a b} r =>
    c q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l r)))
  refine ⟨fun q {a b} r => transportVector ((τ q).toFun (γ b))
    (transportVector ((τ q).toFun (l r)) (C q r)), fun r => ?_, fun q => ⟨fun r =>
      re_transportVector _ (re_transportVector _ (hre q _)), ?_, ?_, fun p => ?_⟩⟩
  · exact continuous_transportVector (hτc _) (continuous_transportVector (hτc _) (hcc _))
  · intro a b d r r'
    have hmk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l (r.trans r'))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l r')) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l r)) := by
      rw [FundamentalGroup.mul_def]
      simp only [l, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
        (Path.Homotopic.Quotient.mk (γ b)), Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    have hτ : (τ q).toFun (l (r.trans r')) = (τ q).toFun (l r) * (τ q).toFun (l r') := by
      simp only [l, (τ q).map_trans, (τ q).toFun_symm]
      group
    show transportVector ((τ q).toFun (γ d)) (transportVector ((τ q).toFun (l (r.trans r')))
        (c q _)) = transportVector ((τ q).toFun r') (transportVector ((τ q).toFun (γ b))
          (transportVector ((τ q).toFun (l r)) (C q r))) + transportVector ((τ q).toFun (γ d))
            (transportVector ((τ q).toFun (l r')) (C q r'))
    rw [hmk, hc, PathTransport.holonomyHom_mk, hτ, transportVector_add, transportVector_add]
    simp only [← transportVector_mul]
    rw [add_comm]
    congr 2
    · simp only [l, (τ q).map_trans, (τ q).toFun_symm]
      group
    · simp only [← mul_assoc, inv_mul_cancel, one_mul]
  · intro a b r r' h
    have hl : (l r).Homotopic (l r') :=
      ((Path.Homotopic.refl (γ a)).hcomp h).hcomp (Path.Homotopic.refl (γ b).symm)
    simp only [C, (τ q).map_homotopic hl, Path.Homotopic.Quotient.eq.2 hl]
  · have hl : Path.Homotopic.Quotient.mk (l p) = Path.Homotopic.Quotient.mk p := by
      simp only [l, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hγ]
      rw [← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
    show transportVector ((τ q).toFun (γ x₀)) (transportVector ((τ q).toFun (l p)) (C q p)) = _
    rw [(τ q).map_homotopic (Path.Homotopic.Quotient.eq.1 hγ), (τ q).map_refl, transportVector_one,
      (τ q).map_homotopic (Path.Homotopic.Quotient.eq.1 hl)]
    simp only [C, hl]

/-- **Twisted cocycles of a free group** take every value on the generators. -/
theorem exists_freeTwistedCocycle {ι : Type*} (h : FreeGroup ι →* unitary ℍ[ℝ]) (z : ι → ℍ[ℝ])
    (hz : ∀ i, (z i).re = 0) :
    ∃ c : FreeGroup ι → ℍ[ℝ], (∀ w, (c w).re = 0) ∧ (∀ i, c (FreeGroup.of i) = z i) ∧
      ∀ v w, c (v * w) = transportVector (h w) (c v) + c w := by
  let ε : ι → (DualNumber ℍ[ℝ])ˣ := fun i =>
    { val := 1 + TrivSqZeroExt.inr (z i)
      inv := 1 - TrivSqZeroExt.inr (z i)
      val_inv := by ext <;> simp
      inv_val := by ext <;> simp }
  let incl : unitary ℍ[ℝ] →* (DualNumber ℍ[ℝ])ˣ :=
    (Units.map (TrivSqZeroExt.inlHom ℍ[ℝ] ℍ[ℝ]).toMonoidHom).comp Unitary.toUnits
  let Φ : FreeGroup ι →* (DualNumber ℍ[ℝ])ˣ :=
    FreeGroup.lift fun i => incl (h (FreeGroup.of i)) * ε i
  have hfst : ∀ w, TrivSqZeroExt.fst (Φ w : DualNumber ℍ[ℝ]) = (h w : ℍ[ℝ]) := by
    intro w
    have he : ((TrivSqZeroExt.fstHom ℝ ℍ[ℝ] ℍ[ℝ]).toMonoidHom.comp
        ((Units.coeHom _).comp Φ)) = (Submonoid.subtype _).comp h := by
      apply FreeGroup.ext_hom
      intro i
      simp [Φ, incl, ε]
    exact DFunLike.congr_fun he w
  refine ⟨fun w => imPart (star (h w : ℍ[ℝ]) * TrivSqZeroExt.snd (Φ w : DualNumber ℍ[ℝ])),
    fun w => re_imPart _, fun i => ?_, fun v w => ?_⟩
  · have h1 : star (h (FreeGroup.of i) : ℍ[ℝ]) * (h (FreeGroup.of i) : ℍ[ℝ]) = 1 :=
      (Unitary.mem_iff.1 (h (FreeGroup.of i)).2).1
    have h2 : TrivSqZeroExt.snd (Φ (FreeGroup.of i) : DualNumber ℍ[ℝ]) =
        (h (FreeGroup.of i) : ℍ[ℝ]) * z i := by simp [Φ, incl, ε]
    show imPart _ = _
    rw [h2, ← mul_assoc, h1, one_mul]
    ext <;> simp [imPart, hz i] <;> ring
  · have hv : star (h v : ℍ[ℝ]) * (h v : ℍ[ℝ]) = 1 := (Unitary.mem_iff.1 (h v).2).1
    have key : star (h (v * w) : ℍ[ℝ]) * TrivSqZeroExt.snd (Φ (v * w) : DualNumber ℍ[ℝ]) =
        star (h w : ℍ[ℝ]) * (star (h v : ℍ[ℝ]) * TrivSqZeroExt.snd (Φ v : DualNumber ℍ[ℝ])) *
          (h w : ℍ[ℝ]) + star (h w : ℍ[ℝ]) * TrivSqZeroExt.snd (Φ w : DualNumber ℍ[ℝ]) := by
      simp only [map_mul, Submonoid.coe_mul, star_mul, Units.val_mul, DualNumber.snd_mul, hfst,
        mul_add]
      rw [add_comm]
      congr 1
      · simp only [mul_assoc]
      · rw [mul_assoc (star (h w : ℍ[ℝ])), ← mul_assoc (star (h v : ℍ[ℝ])), hv, one_mul]
    show imPart _ = transportVector _ (imPart _) + imPart _
    rw [key]
    simp only [transportVector, imPart, star_add, star_mul, star_star, mul_sub, sub_mul,
      smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel

/-- A family of twisted cocycles of a free group moves continuously where the holonomies and the
values on the generators do. -/
theorem continuous_freeTwistedCocycle {ι Q : Type*} [TopologicalSpace Q]
    {h : Q → FreeGroup ι →* unitary ℍ[ℝ]} (hh : ∀ w, Continuous fun q => (h q w : ℍ[ℝ]))
    {c : Q → FreeGroup ι → ℍ[ℝ]} (hc : ∀ i, Continuous fun q => c q (FreeGroup.of i))
    (hlaw : ∀ q v w, c q (v * w) = transportVector (h q w) (c q v) + c q w) (w : FreeGroup ι) :
    Continuous fun q => c q w := by
  have h1 : ∀ q, c q 1 = 0 := fun q => by
    have h := hlaw q 1 1
    rw [mul_one, map_one, transportVector_one] at h
    exact left_eq_add.1 h
  induction w using FreeGroup.induction_on with
  | C1 => simpa only [h1] using continuous_const
  | of i => exact hc i
  | inv_of i hi =>
    have he : ∀ q, c q (FreeGroup.of i)⁻¹ =
        -transportVector (h q (FreeGroup.of i)⁻¹) (c q (FreeGroup.of i)) := fun q => by
      have h := hlaw q (FreeGroup.of i) (FreeGroup.of i)⁻¹
      rw [mul_inv_cancel, h1] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    exact (continuous_transportVector (hh _) (hc i)).neg.congr fun q => (he q).symm
  | mul v w hv hw =>
    simp only [hlaw]
    exact (continuous_transportVector (hh w) hv).add hw

end FarTopology.InstantonClosed.Casson

end
