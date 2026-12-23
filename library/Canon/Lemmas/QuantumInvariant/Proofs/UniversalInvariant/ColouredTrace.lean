/-
The quantum invariant of a closed braid as a coloured trace over power series.
-/
import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Lemmas.SharedLemmasB.Proofs.CartanDatum
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Links3.QuantumInvariant.RelabelledLink

/-!
# The quantum invariant of a closed braid over power series

At `v = e^{h/2}` the modules of the dominant weights have lattices over `k⟦h⟧`, and the braiding
preserves them. The trace of a braid word in these lattices, with `K_2ρ` and the colours of the
components, is the quantum invariant of the closure.

## Main result

* `QuantumInvariant.isLinkValue_colouredTrace`
-/

noncomputable section

open scoped Manifold
open Canon (evalLaurent LusztigSpecialisation)
open Canon.LusztigSpecialisation Canon.FormalQuantumGroup
open QuantumGroup QuantumInvariant.IsLinkValue

namespace QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type} [Field k]
  [Algebra ℚ k] [CharZero k]

attribute [local instance] charZero_laurentSeries

omit [CharZero k] in
/-- The powers of `exp (h / 2D)`. -/
theorem laurentParam_inv_index_zpow (hC : C.IsFiniteType) {a : ℤ} {n : ℕ} (h : a * n = C.index) :
    (laurentParam ((C.index : k)⁻¹)) ^ a = laurentParam ((n : k)⁻¹) := by
  have : CharZero k := algebraRat.charZero k
  have hi : (C.index : k) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC).ne'
  have ha : (a : k) * n = C.index := by exact_mod_cast congrArg (Int.cast (R := k)) h
  rw [laurentParam, laurentParam, ← map_zpow, ← Canon.QuantumGroup.formalExp_intCast_mul]
  refine congrArg (fun t : k => Units.map _ (Canon.QuantumGroup.formalExp t)) ?_
  rw [← ha] at hi ⊢
  have h1 := left_ne_zero_of_mul hi
  have h2 := right_ne_zero_of_mul hi
  field_simp

/-- **The quantum invariant of a closed braid is the trace over power series.** -/
theorem isLinkValue_colouredTrace (hd : ∃ i, C.d i = 1) {d : I → kˣ} {w₀ : List I}
    (h : IsStandardData C.toOther d w₀) {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
    (Λ : ∀ j, LatticeRep C.toOther (1 : k) d (size j)) {g : J → I → ℕ}
    {top : ∀ j, Fin (size j)} (hΛ : ∀ j, IsSimpleLattice (Λ j) (fun i => (g j i : ℤ)) (top j))
    {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {u : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component u}
    (hu : Braid.IsFramedClosure u L e) (κ : ReshetikhinTuraev.Component u → J) :
    IsLinkValue C (laurentParam ((C.index : k)⁻¹)) L (fun c i => (g (κ (e c)) i : ℤ))
      (algebraMap (PowerSeries k) (LaurentSeries k)
        (colouredTrace Λ h (κ ∘ ReshetikhinTuraev.Component.mk u) u)) := by
  classical
  have hD := h.isFiniteType
  have hC : C.IsFiniteType := SharedLemmasB.isFiniteType_of_toOther hD
  obtain ⟨w₁, hw₁⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C hC
  set s := laurentParam ((C.index : k)⁻¹) with hsdef
  have hidx := C.natCast_connectionIndex_toOther hC
  have hdvd := hD.weightDenominator_dvd_connectionIndex
  have hq : genericParam k = s ^ C.index := by
    rw [genericParam, hsdef, laurentParam_inv_index_zpow hC (n := 1) (by simp)]
    simp
  have ht : laurentParam ((C.toOther.weightDenominator : k)⁻¹) =
      s ^ (C.index / C.toOther.weightDenominator) :=
    (laurentParam_inv_index_zpow hC
      (Int.ediv_mul_cancel (hidx ▸ Int.natCast_dvd_natCast.2 hdvd))).symm
  have hinj : Function.Injective (evalLaurent (s ^ C.index)) :=
    hq ▸ evalLaurent_genericParam_injective k
  set y := algebraMap (PowerSeries k) (LaurentSeries k)
    (colouredTrace Λ h (κ ∘ ReshetikhinTuraev.Component.mk u) u) with hy
  have key : IsColouredInvariant C.toOther (s ^ C.index)
      (s ^ (C.index / C.toOther.weightDenominator)) (fun j => WeylModule C.toOther (s ^ C.index) (g j))
      (Canon.BraidGroup.ofWord u) (κ ∘ ReshetikhinTuraev.Component.mk u) y := by
    have key := isColouredInvariant_colouredTrace Λ hΛ h u (κ ∘ ReshetikhinTuraev.Component.mk u)
      (Braid.comp_mk_toPerm_ofWord u κ)
    rw [ht] at key
    clear_value s
    generalize s ^ C.index = q at hq ⊢
    subst hq
    exact key
  clear_value y
  -- one module for each colour that occurs
  let g' : {x // x ∈ Finset.univ.image fun c => g (κ c)} → I → ℕ := Subtype.val
  let φ : ReshetikhinTuraev.Component u → {x // x ∈ Finset.univ.image fun c => g (κ c)} :=
    fun c => ⟨g (κ c), Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
  obtain ⟨N, b, part, wt, hoff, hsurj, hb, hsum⟩ :=
    exists_basis_isHighestWeightSum_weylModule C s hinj hw₁ g'
  have hsum' := hsum Subtype.val_injective
  have htL : (s ^ (C.index / C.toOther.weightDenominator)) ^ C.toOther.weightDenominator =
      s ^ C.index := by
    rw [← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hidx ▸ Int.natCast_dvd_natCast.2 hdvd)]
  obtain ⟨x₀, hx₀⟩ := exists_isColouredInvariant_weylModule (fun c => g (κ c)) hD htL
    (Canon.BraidGroup.ofWord u) (ReshetikhinTuraev.Component.mk u)
    (Braid.comp_mk_toPerm_ofWord u fun c => c)
  obtain ⟨x₁, hx₁⟩ := exists_isColouredInvariant_weylModule g' hD htL (Canon.BraidGroup.ofWord u)
    (φ ∘ ReshetikhinTuraev.Component.mk u) (Braid.comp_mk_toPerm_ofWord u φ)
  obtain ⟨-, -, -, -, word, R, θ, hR, hθ, -⟩ := hx₁.exists_eq_trace
  have hname : Function.Injective fun j => -C.weightWord w₁ fun i => (g' j i : ℤ) := by
    intro j j' h
    have h' := congrArg (C.weightWord w₁.reverse) (neg_inj.1 h)
    rw [C.weightWord_reverse_weightWord, C.weightWord_reverse_weightWord] at h'
    exact Subtype.val_injective (funext fun i => Int.ofNat_inj.1 (congrFun h' i))
  have hval := isColouredInvariant_braidValue C s hinj part hoff hb
    (fun j => isTypeOne_weylModule C.toOther _ (g' j)) hname (w₀ := w₁) hsum' hw₁ hd rfl hR hθ u φ
  have hyx : y = _ := (IsColouredInvariant.eq_of_rename (g := g) hD κ hx₀ key).symm.trans
    (IsColouredInvariant.eq_of_rename (g := g') hD φ hx₀ hval)
  have hlink : IsLinkValue C s L (fun c => -C.weightWord w₁ fun i => (g (κ (e c)) i : ℤ)) y := by
    refine ⟨fun hf => ?_, n, u, e, hu, N, _, _, hsum', fun c => ?_, w₁, hw₁, ?_⟩
    · obtain ⟨r, hr, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
      exact pow_index_pow_ne_one_of_injective C s hinj r hr.ne'
        (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow])
    · obtain ⟨a, ha⟩ := hsurj (φ (e c))
      exact ⟨a, by simp [ha, g', φ]⟩
    · rw [hyx]
      congr 1
      funext c μ
      obtain ⟨a, rfl⟩ := hu.bijective.surjective c
      refine if_congr ⟨fun h => ⟨a, rfl, h⟩, ?_⟩ rfl rfl
      rintro ⟨a', ha', h⟩
      rw [hu.bijective.injective ha'] at h
      exact h
  have h2 := hlink.neg_weightWord (CartanDatum.IsLongestWord.reverse C hw₁)
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C (CartanDatum.IsLongestWord.reverse C hw₁)
  convert h2 using 2 with c
  rw [show (-C.weightWord w₁.reverse (-C.weightWord w₁ fun i => (g (κ (e c)) i : ℤ))) =
      C.weightWord w₁.reverse (C.weightWord w₁ fun i => (g (κ (e c)) i : ℤ)) from
    funext fun i => by simp [hσ], C.weightWord_reverse_weightWord]

end QuantumInvariant
