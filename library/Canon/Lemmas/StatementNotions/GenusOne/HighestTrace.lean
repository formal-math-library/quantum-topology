/-
The quantum traces at a highest vector of a module of the quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.LowestEntries
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional
import Canon.Lemmas.StatementNotions.SmallHopf.WeightIdempotent

/-!
# The quantum traces at a highest vector

The quantum trace of the double braiding `R₂₁ R` on an object is an element of the quantum group.
It multiplies a vector which the `E_i` kill by the sum of its values at the weights of the object.

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.apply_quantumTrace_matrix`
-/

open ChainFactorization Module QuantumGroup StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q}

/-- **The quantum traces at a highest vector** of a module of the quantum group. -/
theorem HalfRMatrix.IsRMatrix.apply_quantumTrace_matrix (hP : P.IsRMatrix) {A Z : Type*}
    [CommRing A] [Algebra ℂ A] [AddCommGroup Z] [Module A Z] [Module ℂ Z] [IsScalarTower ℂ A Z]
    {π : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] Module.End A Z} {v : Z}
    (hE : ∀ i, π (Uq.latticeSpecialization.E ℂ _ q i) v = 0) {c : Multiplicative Λ →* A}
    (hK : ∀ x, π (Uq.latticeSpecialization.K ℂ _ q x) v = c (.ofAdd x) • v) (μ : Λ →+ ℤ)
    (V : FreeLusztigRep G ℂ q) :
    π (entriesOf (P.matrix V) (quantumTrace μ V)) v = (∑ᶠ x, algebraMap ℂ A
      (finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ)) * c (.ofAdd (-(2 • x)))) • v := by
  obtain ⟨n₀, hn₀, ⟨a, b, hab, ha, hb⟩, a', b', hab', ha', hb'⟩ := hP.exists_index_zero
  obtain ⟨S, hS, h0⟩ := P.exists_entriesOf_matrix V
  have hs {u : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q} {r : ℂ} (h : u = r • 1) :
      V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q u) = r • 1 := by
    rw [h, map_smul, map_one, map_smul, map_one]
  -- the elements of positive degree kill the vector
  have h1 {n : P.ι} (hn : n ≠ n₀) : π (P.e n) v = 0 := by
    have h2 : P.e n ∈ Submodule.span ℂ {u | ∃ w : List I,
        (w.map fun i => Finsupp.single i 1).sum = P.deg n ∧
        (w.map (Uq.latticeSpecialization.E ℂ G.weightDatum q)).prod = u} :=
      (P.span_e _).le (Submodule.subset_span ⟨n, rfl, rfl⟩)
    refine Submodule.span_induction (p := fun u _ => π u v = 0) ?_ (by simp)
      (fun x y _ _ hx hy => by simp [hx, hy]) (fun r x _ hx => by simp [hx]) h2
    rintro _ ⟨w, hw, rfl⟩
    rcases w.eq_nil_or_concat with rfl | ⟨w, i, rfl⟩
    · exact absurd ((hn₀ n).1 hw.symm) hn
    · simp [hE]
  have h2 (m : P.ι) (x y : Λ) : P.entryOperator V m x n₀ y = a •
      (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) * (V.obj.proj x * V.obj.proj y)) := by
    rw [entryOperator, hs ha, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
  have h3 {x y : Λ} (h : x ≠ y) : V.obj.proj x * V.obj.proj y = 0 :=
    LinearMap.ext fun u => V.obj.proj_of_mem_of_ne (V.obj.proj_mem y u) h.symm
  have h4 (x : Λ) : V.obj.proj x * V.obj.proj x = V.obj.proj x := V.obj.proj_comp_proj x
  -- operators of positive degree have no trace
  have h5 {m : P.ι} (hm : m ≠ n₀) (x : Λ) : quantumTrace μ V
      (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) * V.obj.proj x) = 0 := by
    refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, LinearMap.ext fun u => ?_⟩).eq_zero
    have h6 := P.raise_mem_weight V m (V.obj.proj_mem x u)
    have h7 : x + Finsupp.linearCombination ℕ G.root (P.deg m) ≠ x := fun h => mt (hn₀ m).1 hm
      (linearCombination_root_injective G ((add_eq_left.1 h).trans (map_zero _).symm))
    rw [pow_two]
    change rep V (K G q (-μ)) (V.obj.ρ _ (V.obj.proj x (rep V (K G q (-μ)) (V.obj.ρ _
      (V.obj.proj x u))))) = 0
    rw [rep_K_apply V _ h6, map_smul, V.obj.proj_of_mem_of_ne h6 h7, smul_zero, map_zero, map_zero]
  have h6 (x : Λ) : quantumTrace μ V (V.obj.proj x) =
      finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ) := by
    have h7 : rep V (K G q (-μ)) * V.obj.proj x = ((q ^ (-μ x) : ℂˣ) : ℂ) • V.obj.proj x :=
      LinearMap.ext fun u => rep_K_apply V (-μ) (V.obj.proj_mem x u)
    have h8 : LinearMap.IsProj (V.obj.weight x) (V.obj.proj x) :=
      ⟨V.obj.proj_mem x, fun u hu => V.obj.proj_of_mem hu⟩
    change LinearMap.trace ℂ _ (rep V (K G q (-μ)) * V.obj.proj x) = _
    rw [h7, map_smul, h8.trace, smul_eq_mul, mul_comm]
  let F : (P.ι × Λ) × P.ι × Λ → Z := fun p =>
    quantumTrace μ V (P.entryOperator V p.1.1 p.1.2 p.2.1 p.2.2) •
      π (P.f p.1.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.1.2) *
        (P.e p.2.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2.2))) v
  have hF : π (entriesOf (P.matrix V) (quantumTrace μ V)) v = ∑ p ∈ S, F p := by
    rw [h0, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul]; rfl
  have hi : Function.Injective fun x : Λ => ((n₀, x), n₀, x) := fun x y h => by simpa using h
  have h7 (p : (P.ι × Λ) × P.ι × Λ) (hp : F p ≠ 0) : p ∈ Set.range fun x => ((n₀, x), n₀, x) := by
    obtain ⟨⟨m, x⟩, n, y⟩ := p
    obtain rfl : n = n₀ := by
      by_contra hn
      exact hp (by simp [F, hK, h1 hn])
    change quantumTrace μ V (P.entryOperator V m x n y) • _ ≠ 0 at hp
    rw [h2] at hp
    obtain rfl : x = y := by
      by_contra hxy
      exact hp (by rw [h3 hxy, mul_zero, smul_zero, map_zero, zero_smul])
    obtain rfl : m = n := by
      by_contra hm
      exact hp (by rw [h4, map_smul, h5 hm, smul_zero, zero_smul])
    exact ⟨x, rfl⟩
  have h8 (x : Λ) : quantumTrace μ V (P.entryOperator V n₀ x n₀ x) =
      a * a' * (finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ)) := by
    rw [h2, h4, hs ha', smul_mul_assoc, one_mul, map_smul, map_smul, h6, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  have h9 (x : Λ) : F ((n₀, x), n₀, x) = (algebraMap ℂ A
      (finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ)) * c (.ofAdd (-(2 • x)))) • v := by
    have h10 : π (P.f n₀ * Uq.latticeSpecialization.K ℂ G.weightDatum q (-x) *
        (P.e n₀ * Uq.latticeSpecialization.K ℂ G.weightDatum q (-x))) v =
          (b * b') • c (.ofAdd (-(2 • x))) • v := by
      rw [hb, hb', two_nsmul, neg_add, ofAdd_add, map_mul]
      simp [hK, smul_smul]
    change quantumTrace μ V (P.entryOperator V n₀ x n₀ x) • _ = _
    rw [h8, h10, smul_smul, mul_smul (algebraMap ℂ A _), algebraMap_smul]
    congr 1
    linear_combination (finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ) : ℂ) * (a' * b' * hab + hab')
  have h10 : (Function.support fun x => algebraMap ℂ A
      (finrank ℂ (V.obj.weight x) * (q ^ (-μ x) : ℂˣ)) * c (.ofAdd (-(2 • x)))).Finite := by
    refine (S.finite_toSet.preimage hi.injOn).subset fun x hx => ?_
    by_contra h
    have h11 := h8 x
    rw [hS _ h, map_zero] at h11
    have h12 := (mul_eq_zero.1 h11.symm).resolve_left
      (mul_ne_zero (left_ne_zero_of_mul_eq_one hab) (left_ne_zero_of_mul_eq_one hab'))
    exact hx (by beta_reduce; rw [h12, map_zero, zero_mul])
  have h11 := (LinearMap.toSpanSingleton A Z v).toAddMonoidHom.map_finsum h10
  refine Eq.trans ?_ h11.symm
  rw [hF, ← finsum_eq_sum_of_support_subset F fun p hp => ?_, ← finsum_mem_univ]
  · refine Eq.trans (finsum_mem_inter_support_eq' F _ _ fun p hp => ?_) ((finsum_mem_range hi).trans
      (finsum_congr h9))
    exact iff_of_true trivial (h7 p hp)
  · by_contra h
    refine hp ?_
    change _ • _ = (0 : Z)
    rw [hS p h, map_zero, zero_smul]

end StatementNotions.GenusOne
