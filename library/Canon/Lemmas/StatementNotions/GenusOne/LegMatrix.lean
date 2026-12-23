/-
Matrices with one leg on an object and one leg in the quantum group.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.Coefficients
import Canon.Lemmas.QuantumGroup.DCK.LatticeDecomposition
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily

/-!
# Matrices with two homogeneous legs

The two halves of the R-matrix with one leg on an object `V` and one in the quantum group are sums
`∑ u_n ⊗ b_n`, corrected by the weights of `V`, where `u_n` is homogeneous in the divided powers of
the `E_i` or of the `F_i`.

## Main results

* `StatementNotions.GenusOne.legMatrix`: such a matrix.
* `StatementNotions.GenusOne.coef_legMatrix`: its coefficients on a weight vector.
* `StatementNotions.GenusOne.coef_legMatrix_eq_smul`: the diagonal is that of the torus if the matrix
  is `1` on the unit object.
-/

open CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

variable {ι : Type} (u : ι → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q)
  (b : ι → Uq.latticeSpecialization ℂ G.weightDatum q)

/-- The matrix on an object with the legs `u` and `b`. The matrices `HalfRMatrix.lowerMatrix` and
`HalfRMatrix.upperMatrix` are of this form. -/
def legMatrix (V : FreeLusztigRep G ℂ q) :
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  ∑ᶠ p : ι × Λ,
    (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) * V.obj.proj p.2) ⊗ₜ[ℂ]
      (b p.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2))

variable {u}

/-- The coefficients of a matrix with two legs. -/
theorem coef_legMatrix {V : FreeLusztigRep G ℂ q}
    (hu : {p : ι × Λ |
      V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) * V.obj.proj p.2 ≠ 0}.Finite)
    {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) (φ : Module.Dual ℂ V.obj.V) :
    coef (legMatrix u b V) v φ =
      ∑ᶠ n, φ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u n)) v) •
        (b n * Uq.latticeSpecialization.K ℂ G.weightDatum q (-x)) := by
  let F : Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q →ₗ[ℂ]
      Uq.latticeSpecialization ℂ G.weightDatum q :=
    LinearMap.applyₗ (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) ∘ₗ entriesOf
  have h1 : (fun p : ι × Λ =>
      (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) * V.obj.proj p.2) ⊗ₜ[ℂ]
        (b p.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2))).HasFiniteSupport :=
    hu.subset fun p hp h0 => hp (by simp [h0])
  refine (map_finsum F h1).trans ?_
  have h2 (p : ι × Λ) :
      F ((V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) * V.obj.proj p.2) ⊗ₜ[ℂ]
        (b p.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2))) =
      φ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) (V.obj.proj p.2 v)) •
        (b p.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2)) := coef_tmul _ _ v φ
  simp only [h2]
  rw [finsum_curry]
  · refine finsum_congr fun n => (finsum_eq_single _ x fun z hz => ?_).trans ?_
    · rw [V.obj.proj_of_mem_of_ne hv hz.symm, map_zero, map_zero, zero_smul]
    · rw [V.obj.proj_of_mem hv]
  · refine hu.subset fun p hp h0 => hp ?_
    have h3 := LinearMap.congr_fun h0 v
    change V.obj.ρ _ (V.obj.proj p.2 v) = 0 at h3
    simp only [h3, map_zero, zero_smul]

variable {deg : ι → I →₀ ℕ} {X : I → ℕ → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
  (hu : ∀ ν, Submodule.span ℂ (u '' {n | deg n = ν}) = Submodule.span ℂ
    {a | ∃ w : List (I × ℕ), (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
      (w.map fun p => X p.1 p.2).prod = a})
  (hX0 : ∀ i, X i 0 = 1)

include hu hX0 in
/-- The members of degree zero are scalars. -/
theorem exists_eq_smul_one : ∃ c : ι → ℂ, ∀ n, (deg n ≠ 0 → c n = 0) ∧
    (deg n = 0 → u n = c n • 1) := by
  classical
  suffices h : ∀ n, ∃ c : ℂ, (deg n ≠ 0 → c = 0) ∧ (deg n = 0 → u n = c • 1) from
    ⟨fun n => (h n).choose, fun n => (h n).choose_spec⟩
  intro n
  by_cases hn : deg n = 0
  · have h1 : u n ∈ Submodule.span ℂ (u '' {m | deg m = 0}) := Submodule.subset_span ⟨n, hn, rfl⟩
    rw [hu] at h1
    have h2 : u n ∈ Submodule.span ℂ {1} := by
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨w, hw, rfl⟩
      rw [List.sum_eq_zero_iff] at hw
      refine List.prod_eq_one fun a ha => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      have h3 := hw _ (List.mem_map_of_mem hp)
      rw [Finsupp.single_eq_zero] at h3
      rw [h3, hX0]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
    exact ⟨c, fun h => absurd hn h, fun _ => hc.symm⟩
  · exact ⟨0, fun _ => rfl, fun h => absurd h hn⟩

variable {ε : ℤ} (hε : ε ≠ 0) (hX : ∀ (V : LusztigRep G ℂ q) i r x, ∀ v ∈ V.weight x,
    V.ρ (RestrictedUq.ofRootLattice _ ℂ q (X i r)) v ∈ V.weight (x + ε • r • G.root i))
  (hdeg : ∀ ν, {n | deg n = ν}.Finite)

include hu hX0 hε hX hdeg in
/-- **The diagonal coefficients** of a matrix with two homogeneous legs that is `1` on the unit. -/
theorem coef_legMatrix_eq_smul (h1 : legMatrix u b (𝟙_ _) = 1) {V : FreeLusztigRep G ℂ q} {x : Λ}
    {v : V.obj.V} (hv : v ∈ V.obj.weight x) {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ z ≠ x, ∀ w ∈ V.obj.weight z, φ w = 0) :
    coef (legMatrix u b V) v φ = φ v • Uq.latticeSpecialization.K ℂ G.weightDatum q (-x) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one hu hX0
  have hfin : {n | c n ≠ 0}.Finite :=
    (hdeg 0).subset fun n hn => by_contra fun h0 => hn ((hc n).1 h0)
  have hinj : Function.Injective fun ν : I →₀ ℕ => ε • Finsupp.linearCombination ℕ G.root ν :=
    (smul_right_injective Λ hε).comp (LinearIndependent.restrict_scalars (R := ℕ) (K := ℤ)
      (fun m n h => by simpa using h) G.linearCombination_root_injective)
  have key (W : FreeLusztigRep G ℂ q) {y : Λ} {w : W.obj.V} (hw : w ∈ W.obj.weight y)
      {ψ : Module.Dual ℂ W.obj.V} (hψ : ∀ z ≠ y, ∀ w ∈ W.obj.weight z, ψ w = 0) :
      coef (legMatrix u b W) w ψ = ψ w •
        ((∑ᶠ n, c n • b n) * Uq.latticeSpecialization.K ℂ G.weightDatum q (-y)) := by
    rw [coef_legMatrix b (finite_setOf_rho_mul_proj_ne_zero hu (hX _) hε hdeg) hw, finsum_mul',
      smul_finsum']
    · refine finsum_congr fun n => ?_
      rw [smul_mul_assoc, smul_smul]
      congr 1
      by_cases hn : deg n = 0
      · rw [(hc n).2 hn]
        simp [mul_comm]
      · rw [(hc n).1 hn, mul_zero]
        refine hψ _ (fun h => hn ?_) _ (rho_mem_weight hu (hX _) n hw)
        exact hinj ((add_eq_left.1 h).trans (by simp))
    · exact hfin.subset fun n hn h0 => hn (by simp [h0])
    · exact hfin.subset fun n hn h0 => hn (by simp [h0])
  have h2 := key (𝟙_ _) (y := 0) (w := (1 : ℂ)) (ψ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    (by
      change (1 : ℂ) ∈ singleDegree ℂ ℂ 0 0
      simp [singleDegree])
    fun z hz w hw => eq_zero_of_mem_singleDegree ℂ ℂ hz hw
  have h3 : (1 : ℂ) • ((∑ᶠ n, c n • b n) * Uq.latticeSpecialization.K ℂ G.weightDatum q (-0)) =
      algebraMap ℂ _ 1 :=
    h2.symm.trans ((congrArg (fun Y => coef Y _ _) h1).trans (coef_one _ _))
  rw [neg_zero, Uq.latticeSpecialization.K_zero, mul_one, map_one, one_smul] at h3
  rw [key V hv hφ, h3, one_mul]

include hu in
/-- The members preserve what the generators preserve. -/
theorem rho_mem_of_forall_mem {V : LusztigRep G ℂ q} {W : Submodule ℂ V.V}
    (hW : ∀ i r, ∀ w ∈ W, V.ρ (RestrictedUq.ofRootLattice _ ℂ q (X i r)) w ∈ W) (n : ι) {w : V.V}
    (hw : w ∈ W) : V.ρ (RestrictedUq.ofRootLattice _ ℂ q (u n)) w ∈ W := by
  have h : u n ∈ Submodule.span ℂ (u '' {m | deg m = deg n}) := Submodule.subset_span ⟨n, rfl, rfl⟩
  rw [hu] at h
  refine (Submodule.span_le (p := W.comap (LinearMap.applyₗ (R := ℂ) w ∘ₗ
    (V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)).toLinearMap))).2 ?_ h
  rintro _ ⟨w, -, rfl⟩
  clear h
  induction w with
  | nil => simpa using hw
  | cons p w ih => simpa using hW p.1 p.2 _ ih

end StatementNotions.GenusOne
