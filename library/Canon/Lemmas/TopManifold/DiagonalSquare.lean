/-
The Steenrod square of a class of the diagonal and the squares of relative classes.
-/
import Canon.Lemmas.FurtherNotions.SpinFourManifold.InteriorRestriction
import Canon.Lemmas.RelativeCohomology.CrossSquare
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.SingularCohomology.ModTwoPairing
import Canon.Lemmas.TopManifold.DiagonalCup
import Canon.Lemmas.TopManifold.InteriorFinite
import Canon.Lemmas.TopManifold.ModTwoFundamental.Local
import Canon.Lemmas.TopManifold.ModTwoFundamental.TopCocycle

/-!
# The square of a class of the diagonal

Let `W` be a compact oriented topological four-manifold with interior `M`, and `u` a class of
`M × W` modulo two, relative to the pairs of different points, that is not zero on the slices.  If
`Sq² u = w ∪ u` for a class `w` of `M`, then `w` is zero exactly when all squares of relative classes
of `(W, ∂W)` of degree `2` are zero.  This is Wu's formula for the second Stiefel–Whitney class.

## Main result

* `TopManifold.mem_singularCoboundaries_iff_forall_square`.
-/

open AlgebraicTopology AlgebraicTopology.CrossSquare Module Set

noncomputable section

namespace TopManifold

/-- Let the matrix of a symmetric form over the field with two elements in the vectors `b i` give a
linear map `j` by the vectors `a i`, and let the form be zero on the kernel of `j`.  Then its squares
are zero exactly when the combination of the `a i` with the squares of the `b i` is. -/
theorem sum_smul_eq_zero_iff_forall_self {V H ι : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup H] [Module (ZMod 2) H] [Fintype ι] (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ x y, B x y = B y x) (j : V →ₗ[ZMod 2] H) (a : ι → H) (b : ι → V)
    (hj : ∀ y, j y = ∑ i, B y (b i) • a i) (hr : ∀ y, j y = 0 → B y = 0) :
    ∑ i, B (b i) (b i) • a i = 0 ↔ ∀ y, B y y = 0 := by
  refine ⟨fun h => ?_, fun h => Finset.sum_eq_zero fun i _ => by rw [h, zero_smul]⟩
  let φ : V →ₗ[ZMod 2] ZMod 2 := AddMonoidHom.toZModLinearMap 2
    { toFun := fun y => B y y
      map_zero' := by simp
      map_add' := fun x y => by
        have h2 : B x y + B y x = 0 := by rw [hB y x]; exact CharTwo.add_self_eq_zero _
        simp only [map_add, LinearMap.add_apply]
        linear_combination h2 }
  have hφ : ∀ y, φ y = B y y := fun y => rfl
  let T : V →ₗ[ZMod 2] ι → ZMod 2 := LinearMap.pi fun i => B.flip (b i)
  have hT : LinearMap.ker T ≤ LinearMap.ker φ := fun y hy => by
    have hy' : ∀ i, B y (b i) = 0 := fun i => congrFun (LinearMap.mem_ker.1 hy) i
    rw [LinearMap.mem_ker, hφ, hr y (by rw [hj]; simp [hy']), LinearMap.zero_apply]
  obtain ⟨g, hg⟩ : φ ∈ LinearMap.range T.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun y hy => hT hy
  classical
  let v : V := ∑ i, g (Pi.single i 1) • b i
  have hv : ∀ y, B y y = B y v := fun y => by
    rw [← hφ, ← hg, LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    congr 2
    funext k
    simp [Pi.single_apply, eq_comm]
  have hv0 : B v = 0 := hr v (by rw [hj, ← h]; exact Finset.sum_congr rfl fun i _ => by rw [hv, hB])
  intro y
  rw [hv, hB, hv0, LinearMap.zero_apply]

section Pairing

variable {Y : Type} [TopologicalSpace Y]

/-- A coboundary relative to a subset is one relative to a smaller subset. -/
theorem relativeCoboundaries_anti {S T : Set Y} (h : S ⊆ T) (n : ℕ) :
    relativeCoboundaries (ZMod 2) Y (ZMod 2) T n ≤
      relativeCoboundaries (ZMod 2) Y (ZMod 2) S n := by
  have h' : ∀ k, relativeCochains (ZMod 2) Y (ZMod 2) T k ≤
      relativeCochains (ZMod 2) Y (ZMod 2) S k := fun k η hη =>
    mem_relativeCochains_iff_isVanishingOn.2 ((mem_relativeCochains_iff_isVanishingOn.1 hη).mono h)
  cases n with
  | zero => exact fun _ h => h
  | succ n => exact Submodule.map_mono (h' n)

variable {B : Set Y}

/-- A relative coboundary takes the value zero on a relative cycle. -/
theorem linearCombination_eq_zero_of_mem {n : ℕ} {z : singularChain Y n}
    (hz : singularChainBoundary Y n z ∈ singularChainsIn Y B (n - 1))
    {χ : singularCochain Y (ZMod 2) n} (hχ : χ ∈ relativeCoboundaries (ZMod 2) Y (ZMod 2) B n) :
    Finsupp.linearCombination ℤ χ z = 0 := by
  obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_iff.1 hχ
  rw [linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hη hz

/-- The values of the cup products of relative cocycles of degree `2` on a chain. -/
def cupPairing (B : Set Y) (z : singularChain Y 4) :
    relativeCocycles (ZMod 2) Y (ZMod 2) B 2 →ₗ[ZMod 2]
      relativeCocycles (ZMod 2) Y (ZMod 2) B 2 →ₗ[ZMod 2] ZMod 2 :=
  ((cup 2 2).compr₂ (cochainEval (ZMod 2) (ZMod 2) z)).domRestrict₁₂ _ _

variable {z : singularChain Y 4} (hz : singularChainBoundary Y 4 z ∈ singularChainsIn Y B 3)

include hz

/-- On a relative cycle the pairing is symmetric. -/
theorem cupPairing_comm (x y : relativeCocycles (ZMod 2) Y (ZMod 2) B 2) :
    cupPairing B z x y = cupPairing B z y x := by
  have h := cochainCup_sub_mem_relativeCoboundaries (LinearMap.mul (ZMod 2) (ZMod 2)) x.2 y.2
  rw [show (-1 : ℤ) ^ (2 * 2) = 1 from rfl, one_smul, LinearMap.flip_mul] at h
  have h' := linearCombination_eq_zero_of_mem (n := 4) hz h
  rw [← cochainEval_apply (ZMod 2), map_sub, sub_eq_zero] at h'
  exact h'

/-- On a relative cycle the pairing with a coboundary is zero. -/
theorem cupPairing_eq_zero {y : relativeCocycles (ZMod 2) Y (ZMod 2) B 2}
    (hy : y.1 ∈ singularCoboundariesB (ZMod 2) Y (ZMod 2) 2) : cupPairing B z y = 0 := by
  ext t
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 hy
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left (S := ∅)
    (LinearMap.mul (ZMod 2) (ZMod 2)) (show y.1 ∈ relativeCoboundaries (ZMod 2) Y (ZMod 2) ∅ 2 from
      ⟨η, mem_relativeCochains_empty η, hη⟩) t.2
  exact linearCombination_eq_zero_of_mem (n := 4) hz (mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, h⟩)

/-- If the squares take the value zero, then so do their products with cocycles of degree zero. -/
theorem linearCombination_cup_square_eq_zero (h : ∀ y, cupPairing B z y y = 0)
    {e : singularCochain Y (ZMod 2) 0} (he : e ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 0)
    {y : singularCochain Y (ZMod 2) 2} (hy : y ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 2) :
    Finsupp.linearCombination ℤ (cup 0 4 e (cup 2 2 y y)) z = 0 := by
  have hey : cup 0 2 e y ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B 2 :=
    ⟨cochainCup_mem_relativeCochains_right (q := 2) (LinearMap.mul (ZMod 2) (ZMod 2)) 0 e hy.1,
      cochainCup_mem_singularCocycles (p := 0) (q := 2) (LinearMap.mul (ZMod 2) (ZMod 2)) he hy.2⟩
  have h0 : cup 2 2 (cup 0 2 e y) (cup 0 2 e y) + cup 0 4 e (cup 2 2 y y) ∈
      relativeCoboundaries (ZMod 2) Y (ZMod 2) B 4 := by
    have h := cartan_mem_relativeCoboundaries 0 4 he hy
    simp only [← cochainCupI_zero_eq_cochainCup]
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
    simp only [cochainCupI_top_self, Nat.reduceAdd, Nat.reduceSub] at h ⊢
    exact h
  have h1 := linearCombination_eq_zero_of_mem (n := 4) hz h0
  rw [← cochainEval_apply (ZMod 2), map_add] at h1
  have h2 : cochainEval (ZMod 2) (ZMod 2) z (cup 2 2 (cup 0 2 e y) (cup 0 2 e y)) = 0 :=
    h ⟨cup 0 2 e y, hey⟩
  rw [h2, zero_add] at h1
  exact h1

end Pairing

variable {W : Type} [TopologicalSpace W] [CompactSpace W]

/-- **Wu's formula.**  Let `u` be a relative class of `(M × W, {x ≠ y})` of degree `4`, where `M` is
the interior of the compact oriented four-manifold `W`, that is not zero on the slices `{x} × W`, and
let `Sq² u = φ ∪ u`.  The class `φ` of `M` is zero exactly when the square of every class of
`(W, ∂W)` of degree `2` is zero. -/
theorem mem_singularCoboundaries_iff_forall_square (hW : IsTopologicalManifold 4 W)
    (o : Orientation 4 W) {u : singularCochain (↥(manifoldInterior 4 W) × W) (ZMod 2) 4}
    (hu : u ∈ relativeCocycles (ZMod 2) (↥(manifoldInterior 4 W) × W) (ZMod 2)
      {p | (p.1 : W) ≠ p.2} 4)
    (hx : ∀ x : ↥(manifoldInterior 4 W), singularCochainMap (ZMod 2) (ZMod 2) 4
      ⟨fun y : W => (x, y), Continuous.prodMk_right x⟩ u ∉
        relativeCoboundaries (ZMod 2) W (ZMod 2) {(x : W)}ᶜ 4)
    {φ : singularCochain ↥(manifoldInterior 4 W) (ZMod 2) 2}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2)
    (h : cup 2 4 (pullFst _ W 2 φ) u - cochainCupI 2 4 4 6 u u ∈
      relativeCoboundaries (ZMod 2) (↥(manifoldInterior 4 W) × W) (ZMod 2)
        {p | (p.1 : W) ≠ p.2} 6) :
    φ ∈ singularCoboundariesB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2 ↔
      ∀ y ∈ relativeCocycles (ZMod 2) W (ZMod 2) (boundary 4 W) 2,
        cup 2 2 y y ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) (boundary 4 W) 4 := by
  obtain ⟨N, hN⟩ := hW.exists_isHomologyFinite_manifoldInterior
  obtain ⟨z, hz, hz1⟩ := exists_fundamentalChain_modTwo hW o
  have hBD : (Prod.snd ⁻¹' boundary 4 W : Set (↥(manifoldInterior 4 W) × W)) ⊆
      {p | (p.1 : W) ≠ p.2} := fun p hp e => p.1.2 (e ▸ hp)
  have huB : u ∈ relativeCocycles (ZMod 2) (↥(manifoldInterior 4 W) × W) (ZMod 2)
      (Prod.snd ⁻¹' boundary 4 W) 4 :=
    ⟨mem_relativeCochains_iff_isVanishingOn.2
      ((mem_relativeCochains_iff_isVanishingOn.1 hu.1).mono hBD), hu.2⟩
  obtain ⟨d, a, b, hab⟩ := exists_crossEvaluation hN hz huB fun x =>
    hz1 x x.2 _ (relativeCocycleMap (ZMod 2) (ZMod 2) 4
      (⟨fun y : W => (x, y), Continuous.prodMk_right x⟩ : C(W, ↥(manifoldInterior 4 W) × W))
      (show MapsTo _ {(x : W)}ᶜ {p | (p.1 : W) ≠ p.2} from fun y hy e => hy e.symm)
      ⟨u, hu⟩).2 (hx x)
  have hc : ∀ {c : singularChain ↥(manifoldInterior 4 W) 2} {e},
      singularChainBoundary _ 2 c = (2 : ℤ) • e →
        ∀ θ : singularCochain ↥(manifoldInterior 4 W) (ZMod 2) 1,
          Finsupp.linearCombination ℤ θ (singularChainBoundary _ 2 c) = 0 := fun he θ => by
    rw [he, map_smul, zsmul_eq_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  obtain ⟨α, hα⟩ : ∃ α : Fin d → singularCohomologyB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2,
      ∀ i, Submodule.Quotient.mk (a i) = α i := ⟨_, fun i => rfl⟩
  -- classes of `M` are determined by their values on the cycles modulo two
  have key : ∀ (ψ : singularCocyclesB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2)
      (t : Fin d → ZMod 2), (∀ c e, singularChainBoundary _ 2 c = (2 : ℤ) • e →
        Finsupp.linearCombination ℤ ψ.1 c = ∑ i, Finsupp.linearCombination ℤ (a i).1 c * t i) →
      (Submodule.Quotient.mk ψ :
        singularCohomologyB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2) = ∑ i, t i • α i :=
      fun ψ t ht => by
    have h1 := mem_singularCoboundaries_of_forall_linearCombination_eq_zero
      (φ := ψ.1 - ∑ i, t i • (a i).1) fun c e he => by
        rw [← cochainEval_apply (ZMod 2), map_sub, cochainEval_apply, ht c e he, map_sum,
          sub_eq_zero]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul, smul_eq_mul, mul_comm, cochainEval_apply]
    have h2 : (Submodule.Quotient.mk ψ :
        singularCohomologyB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2) =
          Submodule.Quotient.mk (∑ i, t i • a i) := by
      refine (Submodule.Quotient.eq _).2 ?_
      change ψ.1 - (∑ i, t i • a i).1 ∈
        singularCoboundariesB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2
      rw [AddSubmonoidClass.coe_finsetSum]
      exact h1
    rw [h2]
    refine (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← hα]
    rfl
  let j : relativeCocycles (ZMod 2) W (ZMod 2) (boundary 4 W) 2 →ₗ[ZMod 2]
      singularCohomologyB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2 :=
    Submodule.mkQ _ ∘ₗ
      singularCocycleMap (ZMod 2) (ZMod 2) 2 ⟨Subtype.val, continuous_subtype_val⟩ ∘ₗ
        Submodule.inclusion inf_le_right
  have hj : ∀ y, j y = ∑ i, cupPairing (boundary 4 W) z y (b i) • α i := fun y => by
    refine key _ _ fun c e he => ?_
    obtain ⟨E, h0, h1, h2, -⟩ := hab c (hc he)
    have h3 := h0 _ (relativeCoboundaries_anti hBD 6
      (cup_diagonal_mem_relativeCoboundaries hW y.2.2 hu))
    rw [map_add] at h3
    refine (h1 _ (singularCocycleMap (ZMod 2) (ZMod 2) 2 (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(manifoldInterior 4 W), W)) ⟨y.1, y.2.2⟩).2).symm.trans
      ((CharTwo.add_eq_zero.1 h3).trans ((h2 y.1 y.2).trans ?_))
    exact Finset.sum_congr rfl fun i _ => congrArg _ (cupPairing_comm hz (b i) y)
  have hr : ∀ y, j y = 0 → cupPairing (boundary 4 W) z y = 0 := fun y hy =>
    cupPairing_eq_zero hz (mem_singularCoboundaries_of_interior hW y.2.2
      (singularCohomologyB.mk_eq_zero_iff.1 hy))
  have hφ' : (Submodule.Quotient.mk ⟨φ, hφ⟩ :
      singularCohomologyB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2) =
        ∑ i, cupPairing (boundary 4 W) z (b i) (b i) • α i := by
    refine key ⟨φ, hφ⟩ _ fun c e he => ?_
    obtain ⟨E, h0, h1, -, h2⟩ := hab c (hc he)
    have h3 := h0 _ (relativeCoboundaries_anti hBD 6 h)
    rw [map_sub, sub_eq_zero] at h3
    exact (h1 φ hφ).symm.trans (h3.trans h2)
  have hiff := sum_smul_eq_zero_iff_forall_self (cupPairing (boundary 4 W) z) (cupPairing_comm hz)
    j α b hj hr
  rw [← hφ', singularCohomologyB.mk_eq_zero_iff] at hiff
  refine hiff.trans ⟨fun h y hy => ?_, fun h y => ?_⟩
  · exact mem_relativeCoboundaries_of_forall_cup_zero hW hz hz1 (cochainCup_mem_relativeCocycles
      (p := 2) (q := 2) (LinearMap.mul (ZMod 2) (ZMod 2)) hy hy) fun e he =>
        linearCombination_cup_square_eq_zero hz h he hy
  · exact linearCombination_eq_zero_of_mem (n := 4) hz (h y.1 y.2)

end TopManifold
