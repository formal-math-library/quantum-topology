/-
The entries of the R-matrix with one leg in the quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily

/-!
# The entries of the R-matrix with one leg in the quantum group

The sums in the matrices of `R` and of `R₂₁` on an object are finite, so the entries of `R₂₁ R` are
finite sums.

* `StatementNotions.GenusOne.HalfRMatrix.entriesOf_matrix_mem`: where the entries lie.
* `StatementNotions.GenusOne.HalfRMatrix.exists_index`: the dual bases in the degrees of one word.
* `StatementNotions.GenusOne.HalfRMatrix.exists_entriesOf_matrix_eq`: an entry with one term.
-/

open TensorProduct
open QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.GenusOne

section Sums

variable {E U α β : Type*} [Ring E] [Algebra ℂ E] [Ring U] [Algebra ℂ U] {a : α → E} {b : α → U}
  {a' : β → E} {b' : β → U}

/-- A sum of tensors with finitely many left factors is finite. -/
theorem finsum_tmul (ha : (Function.support a).Finite) :
    ∑ᶠ p, a p ⊗ₜ[ℂ] b p = ∑ p ∈ ha.toFinset, a p ⊗ₜ[ℂ] b p :=
  finsum_eq_sum_of_support_subset _ fun p hp => by
    rw [Set.Finite.coe_toFinset]
    intro h
    refine hp ?_
    change a p ⊗ₜ[ℂ] b p = 0
    rw [h, zero_tmul]

/-- The entries of the product of two finite sums. -/
theorem entriesOf_finsum_mul_finsum (ha : (Function.support a).Finite)
    (ha' : (Function.support a').Finite) (ξ : Module.Dual ℂ E) :
    entriesOf ((∑ᶠ p, a p ⊗ₜ[ℂ] b p) * ∑ᶠ p, a' p ⊗ₜ[ℂ] b' p) ξ =
      ∑ p ∈ ha.toFinset ×ˢ ha'.toFinset, ξ (a p.1 * a' p.2) • (b p.1 * b' p.2) := by
  rw [finsum_tmul ha, finsum_tmul ha', Finset.sum_mul_sum, ← Finset.sum_product', map_sum,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, entriesOf_tmul]

end Sums

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The divided powers of `E_i` raise the weights. -/
theorem E_mem_weight (V : FreeLusztigRep G ℂ q) (i : I) (r : ℕ) (x : Λ) (v : V.obj.V)
    (hv : v ∈ V.obj.weight x) : V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q
      (RestrictedUq.E _ ℂ q i r)) v ∈ V.obj.weight (x + (1 : ℤ) • r • G.root i) := by
  rw [RestrictedUq.ofRootLattice_E, one_smul]
  exact V.obj.E_mem i r x v hv

/-- The divided powers of `F_i` lower the weights. -/
theorem F_mem_weight (V : FreeLusztigRep G ℂ q) (i : I) (r : ℕ) (x : Λ) (v : V.obj.V)
    (hv : v ∈ V.obj.weight x) : V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q
      (RestrictedUq.F _ ℂ q i r)) v ∈ V.obj.weight (x + (-1 : ℤ) • r • G.root i) := by
  rw [RestrictedUq.ofRootLattice_F, neg_one_smul, ← sub_eq_add_neg]
  exact V.obj.F_mem i r x v hv

namespace HalfRMatrix

variable (P : HalfRMatrix G q) (V : FreeLusztigRep G ℂ q)

/-- The basis in the divided powers of the `E_i` raises the weights. -/
theorem raise_mem_weight (n : P.ι) {x : Λ} {u : V.obj.V} (hu : u ∈ V.obj.weight x) :
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise n)) u ∈
      V.obj.weight (x + Finsupp.linearCombination ℕ G.root (P.deg n)) := by
  simpa using rho_mem_weight P.span_raise (E_mem_weight V) n hu

/-- The basis in the divided powers of the `F_i` lowers the weights. -/
theorem lower_mem_weight (n : P.ι) {x : Λ} {u : V.obj.V} (hu : u ∈ V.obj.weight x) :
    V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n)) u ∈
      V.obj.weight (x - Finsupp.linearCombination ℕ G.root (P.deg n)) := by
  simpa [sub_eq_add_neg] using rho_mem_weight P.span_lower (F_mem_weight V) n hu

/-- The operators in an entry of `R₂₁ R`. -/
def entryOperator (m : P.ι) (x : Λ) (n : P.ι) (y : Λ) : Module.End ℂ V.obj.V :=
  (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) * V.obj.proj x) *
    (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n)) * V.obj.proj y)

/-- **The entries of `R₂₁ R`** are finite sums. -/
theorem exists_entriesOf_matrix : ∃ S : Finset ((P.ι × Λ) × P.ι × Λ),
    (∀ p ∉ S, P.entryOperator V p.1.1 p.1.2 p.2.1 p.2.2 = 0) ∧
    ∀ ξ : Module.Dual ℂ (Module.End ℂ V.obj.V), entriesOf (P.matrix V) ξ =
      ∑ p ∈ S, ξ (P.entryOperator V p.1.1 p.1.2 p.2.1 p.2.2) •
        (P.f p.1.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.1.2) *
          (P.e p.2.1 * Uq.latticeSpecialization.K ℂ G.weightDatum q (-p.2.2))) := by
  have h1 := finite_setOf_rho_mul_proj_ne_zero P.span_raise (V := V.obj) (E_mem_weight V)
    one_ne_zero P.finite_deg
  have h2 := finite_setOf_rho_mul_proj_ne_zero P.span_lower (V := V.obj) (F_mem_weight V)
    (neg_ne_zero.2 one_ne_zero) P.finite_deg
  refine ⟨h1.toFinset ×ˢ h2.toFinset, fun p hp => ?_, fun ξ => entriesOf_finsum_mul_finsum h1 h2 ξ⟩
  rw [Finset.mem_product, not_and_or] at hp
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
  rcases hp with hp | hp
  · exact (congrArg (· * _) hp).trans (zero_mul _)
  · exact (congrArg (_ * ·) hp).trans (mul_zero _)

variable {P V}

/-- An entry of `R₂₁ R` lies where its terms lie. -/
theorem entriesOf_matrix_mem {ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)}
    {S : Submodule ℂ (Uq.latticeSpecialization ℂ G.weightDatum q)}
    (h : ∀ m x n y, P.entryOperator V m x n y ≠ 0 →
      P.f m * Uq.latticeSpecialization.K ℂ G.weightDatum q (-x) *
        (P.e n * Uq.latticeSpecialization.K ℂ G.weightDatum q (-y)) ∈ S) :
    entriesOf (P.matrix V) ξ ∈ S := by
  obtain ⟨T, -, hT⟩ := P.exists_entriesOf_matrix V
  rw [hT]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : P.entryOperator V p.1.1 p.1.2 p.2.1 p.2.2 = 0
  · rw [hp, map_zero, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (h _ _ _ _ hp)

/-- An entry of `R₂₁ R` with one term. -/
theorem entriesOf_matrix_eq {ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)} {m₀ n₀ : P.ι} {x₀ y₀ : Λ}
    (h : ∀ m x n y, ξ (P.entryOperator V m x n y) ≠ 0 → m = m₀ ∧ x = x₀ ∧ n = n₀ ∧ y = y₀) :
    entriesOf (P.matrix V) ξ = ξ (P.entryOperator V m₀ x₀ n₀ y₀) •
      (P.f m₀ * Uq.latticeSpecialization.K ℂ G.weightDatum q (-x₀) *
        (P.e n₀ * Uq.latticeSpecialization.K ℂ G.weightDatum q (-y₀))) := by
  obtain ⟨T, hT0, hT⟩ := P.exists_entriesOf_matrix V
  rw [hT]
  refine Finset.sum_eq_single ((m₀, x₀), n₀, y₀) (fun p _ hp => ?_) fun hp => ?_
  · have h0 : ξ (P.entryOperator V p.1.1 p.1.2 p.2.1 p.2.2) = 0 := by
      by_contra h0
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h _ _ _ _ h0
      exact hp rfl
    rw [h0, zero_smul]
  · rw [hT0 _ hp, map_zero, zero_smul]

variable (P) in
/-- **Degrees with one word** have one index, at which the bases have multiples of this word. -/
theorem exists_index {w₀ : List I} (hw₀ : ∀ w : List I, (w.map fun i => Finsupp.single i 1).sum =
      (w₀.map fun i => Finsupp.single i 1).sum → w = w₀)
    (h0 : (w₀.map fun i => RestrictedUq.F (RootDatum.rootLattice G.cartan) ℂ q i 1).prod ≠ 0) :
    ∃ n₀, (∀ n, P.deg n = (w₀.map fun i => Finsupp.single i 1).sum ↔ n = n₀) ∧
      (∃ a : ℂ, a ≠ 0 ∧
        P.e n₀ = a • (w₀.map (Uq.latticeSpecialization.E ℂ G.weightDatum q)).prod) ∧
      (∃ a : ℂ, a ≠ 0 ∧
        P.f n₀ = a • (w₀.map (Uq.latticeSpecialization.F ℂ G.weightDatum q)).prod) ∧
      (∃ b : ℂ, (w₀.map fun i => RestrictedUq.E _ ℂ q i 1).prod = b • P.raise n₀) ∧
      ∃ b : ℂ, (w₀.map fun i => RestrictedUq.F _ ℂ q i 1).prod = b • P.lower n₀ := by
  set ν : I →₀ ℕ := (w₀.map fun i => Finsupp.single i 1).sum with hν
  -- multiples of the word
  have he : ∀ n, P.deg n = ν → ∃ a : ℂ, a ≠ 0 ∧
      P.e n = a • (w₀.map (Uq.latticeSpecialization.E ℂ G.weightDatum q)).prod := by
    intro n hn
    have h1 : P.e n ∈ Submodule.span ℂ (P.e '' {m | P.deg m = ν}) :=
      Submodule.subset_span ⟨n, hn, rfl⟩
    rw [P.span_e] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (Submodule.span_mono (t := {_}) (by
      rintro _ ⟨w, hw, rfl⟩
      rw [hw₀ w hw]
      rfl) h1)
    refine ⟨a, ?_, ha.symm⟩
    rintro rfl
    refine P.linearIndependent.ne_zero (n, 0, n) ?_
    change _ * P.e n = 0
    rw [← ha, zero_smul, mul_zero]
  have hf : ∀ n, P.deg n = ν → ∃ a : ℂ, a ≠ 0 ∧
      P.f n = a • (w₀.map (Uq.latticeSpecialization.F ℂ G.weightDatum q)).prod := by
    intro n hn
    have h1 : P.f n ∈ Submodule.span ℂ (P.f '' {m | P.deg m = ν}) :=
      Submodule.subset_span ⟨n, hn, rfl⟩
    rw [P.span_f] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (Submodule.span_mono (t := {_}) (by
      rintro _ ⟨w, hw, rfl⟩
      rw [hw₀ w hw]
      rfl) h1)
    refine ⟨a, ?_, ha.symm⟩
    rintro rfl
    refine P.linearIndependent.ne_zero (n, 0, n) ?_
    change P.f n * _ * _ = 0
    rw [← ha, zero_smul, zero_mul, zero_mul]
  -- the words in the divided powers
  have hE : (w₀.map fun i => RestrictedUq.E _ ℂ q i 1).prod ∈
      Submodule.span ℂ (P.raise '' {n | P.deg n = ν}) := by
    rw [P.span_raise]
    refine Submodule.subset_span ⟨w₀.map fun i => (i, 1), ?_, ?_⟩
    · rw [List.map_map]; rfl
    · rw [List.map_map]; rfl
  have hF : (w₀.map fun i => RestrictedUq.F _ ℂ q i 1).prod ∈
      Submodule.span ℂ (P.lower '' {n | P.deg n = ν}) := by
    rw [P.span_lower]
    refine Submodule.subset_span ⟨w₀.map fun i => (i, 1), ?_, ?_⟩
    · rw [List.map_map]; rfl
    · rw [List.map_map]; rfl
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, P.deg n₀ = ν := by
    by_contra! h
    have h1 : {n | P.deg n = ν} = ∅ := Set.eq_empty_of_forall_notMem h
    rw [h1, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hF
    exact h0 hF
  have huniq : ∀ n, P.deg n = ν ↔ n = n₀ := by
    refine fun n => ⟨fun hn => ?_, fun h => h ▸ hn₀⟩
    obtain ⟨a, ha, hna⟩ := he n hn
    obtain ⟨b, hb, hnb⟩ := he n₀ hn₀
    have h1 := P.linearIndependent.eq_of_smul_apply_eq_smul_apply b a (n, 0, n) (n, 0, n₀) hb (by
      change b • (_ * P.e n) = a • (_ * P.e n₀)
      rw [hna, hnb, mul_smul_comm, mul_smul_comm, smul_comm])
    exact (Prod.mk.inj (Prod.mk.inj h1).2).2
  have hset : {n | P.deg n = ν} = {n₀} := Set.ext huniq
  rw [hset, Set.image_singleton] at hE hF
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hE
  obtain ⟨b', hb'⟩ := Submodule.mem_span_singleton.1 hF
  exact ⟨n₀, huniq, he n₀ hn₀, hf n₀ hn₀, ⟨b, hb.symm⟩, b', hb'.symm⟩

/-- The indices of an operator in an entry that moves a vector of weight `t` to one on which a
functional of weight `s` does not vanish. -/
theorem entryOperator_ne_zero {t s : Λ} {u : V.obj.V} (hu : u ∈ V.obj.weight t)
    {c : Module.Dual ℂ V.obj.V} (hc : ∀ z, z ≠ s → ∀ w ∈ V.obj.weight z, c w = 0) {m n : P.ι}
    {x z : Λ} (h : c (P.entryOperator V m x n z u) ≠ 0) :
    z = t ∧ x = t - Finsupp.linearCombination ℕ G.root (P.deg n) ∧
      s = x + Finsupp.linearCombination ℕ G.root (P.deg m) ∧ V.obj.weight x ≠ ⊥ := by
  change c (V.obj.ρ _ (V.obj.proj x (V.obj.ρ _ (V.obj.proj z u)))) ≠ 0 at h
  obtain rfl : z = t := by
    by_contra hz
    exact h (by rw [V.obj.proj_of_mem_of_ne hu (Ne.symm hz)]; simp)
  rw [V.obj.proj_of_mem hu] at h
  have h1 := P.lower_mem_weight V n hu
  obtain rfl : x = z - Finsupp.linearCombination ℕ G.root (P.deg n) := by
    by_contra hx
    exact h (by rw [V.obj.proj_of_mem_of_ne h1 (Ne.symm hx)]; simp)
  rw [V.obj.proj_of_mem h1] at h
  refine ⟨rfl, rfl, ?_, fun h0 => ?_⟩
  · by_contra hs
    exact h (hc _ (Ne.symm hs) _ (P.raise_mem_weight V m h1))
  · rw [h0, Submodule.mem_bot] at h1
    exact h (by rw [h1]; simp)

/-- **An entry of `R₂₁ R` with one term.** -/
theorem exists_entriesOf_matrix_eq {t s : Λ} {u : V.obj.V} (hu : u ∈ V.obj.weight t)
    {c : Module.Dual ℂ V.obj.V} (hc : ∀ z, z ≠ s → ∀ w ∈ V.obj.weight z, c w = 0) {w₁ w₂ : List I}
    (hw₁ : ∀ w : List I, (w.map fun i => Finsupp.single i 1).sum =
      (w₁.map fun i => Finsupp.single i 1).sum → w = w₁)
    (hw₂ : ∀ w : List I, (w.map fun i => Finsupp.single i 1).sum =
      (w₂.map fun i => Finsupp.single i 1).sum → w = w₂)
    (h₁ : (w₁.map fun i => RestrictedUq.F (RootDatum.rootLattice G.cartan) ℂ q i 1).prod ≠ 0)
    (h₂ : (w₂.map fun i => RestrictedUq.F (RootDatum.rootLattice G.cartan) ℂ q i 1).prod ≠ 0)
    (hdeg : ∀ μ ν : I →₀ ℕ, V.obj.weight (t - Finsupp.linearCombination ℕ G.root ν) ≠ ⊥ →
      s = t - Finsupp.linearCombination ℕ G.root ν + Finsupp.linearCombination ℕ G.root μ →
      μ = (w₁.map fun i => Finsupp.single i 1).sum ∧ ν = (w₂.map fun i => Finsupp.single i 1).sum)
    (h : c (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q
      (w₁.map fun i => RestrictedUq.E _ ℂ q i 1).prod) (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q
        (w₂.map fun i => RestrictedUq.F _ ℂ q i 1).prod) u)) ≠ 0) :
    ∃ (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) (a : ℂ), a ≠ 0 ∧ entriesOf (P.matrix V) ξ =
      a • ((w₁.map (Uq.latticeSpecialization.F ℂ G.weightDatum q)).prod *
        Uq.latticeSpecialization.K ℂ G.weightDatum q (-(t - Finsupp.linearCombination ℕ G.root
          (w₂.map fun i => Finsupp.single i 1).sum)) *
        ((w₂.map (Uq.latticeSpecialization.E ℂ G.weightDatum q)).prod *
          Uq.latticeSpecialization.K ℂ G.weightDatum q (-t))) := by
  obtain ⟨m₀, hm₀, -, ⟨a, ha, hfa⟩, ⟨b, hb⟩, -⟩ := P.exists_index hw₁ h₁
  obtain ⟨n₀, hn₀, ⟨a', ha', hea⟩, -, -, b', hb'⟩ := P.exists_index hw₂ h₂
  let ξ : Module.Dual ℂ (Module.End ℂ V.obj.V) := c ∘ₗ LinearMap.applyₗ (R := ℂ) u
  have hn : P.deg n₀ = (w₂.map fun i => Finsupp.single i 1).sum := (hn₀ n₀).2 rfl
  have h1 := P.lower_mem_weight V n₀ hu
  have h2 : ξ (P.entryOperator V m₀ (t - Finsupp.linearCombination ℕ G.root (P.deg n₀)) n₀ t) =
      c (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m₀))
        (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower n₀)) u)) := by
    change c (V.obj.ρ _ (V.obj.proj _ (V.obj.ρ _ (V.obj.proj t u)))) = _
    rw [V.obj.proj_of_mem hu, V.obj.proj_of_mem h1]
  have h3 := entriesOf_matrix_eq (P := P) (V := V) (ξ := ξ) (m₀ := m₀) (n₀ := n₀)
    (x₀ := t - Finsupp.linearCombination ℕ G.root (P.deg n₀)) (y₀ := t) fun m x n z h0 => by
      obtain ⟨rfl, rfl, hs, hbot⟩ := entryOperator_ne_zero hu hc h0
      obtain ⟨h4, h5⟩ := hdeg _ _ hbot hs
      have h6 : n = n₀ := (hn₀ n).1 h5
      exact ⟨(hm₀ m).1 h4, by rw [h6], h6, rfl⟩
  refine ⟨ξ, ξ (P.entryOperator V m₀ (t - Finsupp.linearCombination ℕ G.root (P.deg n₀)) n₀ t) *
    a * a', ?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero ?_ ha) ha'
    rw [h2]
    rw [hb, hb'] at h
    simp only [map_smul, LinearMap.smul_apply] at h
    exact fun h0 => h (by rw [h0, smul_zero, smul_zero])
  · rw [h3, hfa, hea, hn]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring

end HalfRMatrix

end StatementNotions.GenusOne
