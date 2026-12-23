import Canon.Quantum.TopologicalOrder
import Canon.Lemmas.Quantum.LocalOpOnApply
import Canon.Lemmas.Quantum.StarIsoSum
import Canon.Lemmas.Quantum.StarTermsTetrahedron
import Canon.Lemmas.Quantum.StarWeightedSchema
import Canon.Lemmas.Quantum.StringHamiltonian

/-!
# A vertex code: a Hamiltonian schema with an error detecting ground space

The schema puts one qubit on each vertex. The term of a vertex `v` is `-X_v - Z_v`, where `X_v`
and `Z_v` are the products of the Pauli operators `σˣ` and `σᶻ` over the vertices of the closed
star of `v`. On the boundary of the tetrahedron every closed star contains the four vertices,
the Hamiltonian is `-4 (XXXX + ZZZZ)`, and its ground space is the space of the states fixed by
`XXXX` and `ZZZZ`: the code with four qubits that detects every error on one qubit. This ground
space satisfies the error correction axiom on each single qubit and fails it on the four qubits
together, so it is no line.

## Main results

* `Quantum.isTQO1_singleton_of_fixed`: a space of states fixed by an `x`-string and a `z`-string
  through a qubit satisfies the error correction axiom on that qubit.
* `Quantum.not_isTQO1_of_fixed`: the space of the states fixed by the `x`-string and the
  `z`-string of all qubits fails the axiom on every region with two qubits, when a third qubit
  exists.
* `Quantum.vertexCodeSchema`: the schema, with `Quantum.vertexCodeSchema_hamiltonian`.
* `Quantum.siteDisk_one_zero`: with the qubits on the vertices, the disk of radius `0` about a
  vertex is that vertex.
* `Quantum.mem_groundSpace_vertexCodeSchema_simplexBoundary`: the ground space on the boundary
  of the tetrahedron.
-/

namespace Quantum

section Strings

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Detection of errors on one qubit. Let `G` be a space of states of a register of qubits that
are fixed by the `x`-string of a bit pattern `a` and by the `z`-string of a bit pattern `b`,
both through the qubit `i₀`. Then `G` satisfies the error correction axiom on `i₀`: an operator
on that qubit compresses to half its trace on `G`. -/
theorem isTQO1_singleton_of_fixed (G : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    (a b : ι → ZMod 2) (i₀ : ι) (ha : a i₀ = 1) (hb : b i₀ = 1)
    (hG : ∀ ψ ∈ G, pauliXString a ψ = ψ ∧ pauliZString b ψ = ψ) :
    IsTQO1 (L := fun _ : ι => ZMod 2) G {i₀} := by
  intro M
  refine ⟨(M (fun _ => 0) (fun _ => 0) + M (fun _ => 1) (fun _ => 1)) / 2,
    fun ψ hψ φ hφ => ?_⟩
  have hψX := (pauliXString_apply_eq_self_iff a ψ).1 (hG ψ hψ).1
  have hψZ := (pauliZString_apply_eq_self_iff b ψ).1 (hG ψ hψ).2
  have hφX := (pauliXString_apply_eq_self_iff a φ).1 (hG φ hφ).1
  have hφZ := (pauliZString_apply_eq_self_iff b φ).1 (hG φ hφ).2
  have hres : ∀ w : ι → ZMod 2, (fun i : ({i₀} : Finset ι) => w i) = fun _ => w i₀ :=
    fun w => funext fun i => by rw [Finset.mem_singleton.1 i.2]
  -- the operator acts diagonally between states of the space
  have hdiag : ∀ y : ι → ZMod 2,
      inner ℂ (ψ.ofLp y) ((localOpOn (L := fun _ : ι => ZMod 2) {i₀} M φ).ofLp y) =
        M (fun _ => y i₀) (fun _ => y i₀) * inner ℂ (ψ.ofLp y) (φ.ofLp y) := by
    intro y
    by_cases hy : b ⬝ᵥ y = 0
    · rw [localOpOn_apply, Finset.sum_eq_single y]
      · rw [if_pos fun _ _ => rfl, hres, ← smul_eq_mul, inner_smul_right]
      · intro x _ hxy
        by_cases hag : ∀ i, i ∉ ({i₀} : Finset ι) → y i = x i
        · have hx : b ⬝ᵥ x ≠ 0 := by
            have hsub : x - y = Pi.single i₀ (x i₀ - y i₀) := by
              funext i
              by_cases hi : i = i₀
              · subst hi
                simp
              · rw [Pi.single_eq_of_ne hi, Pi.sub_apply,
                  hag i (fun h => hi (Finset.mem_singleton.1 h)), sub_self]
            have hd : b ⬝ᵥ x - b ⬝ᵥ y = x i₀ - y i₀ := by
              rw [← dotProduct_sub, hsub, dotProduct_single, hb, one_mul]
            intro h0
            rw [h0, hy, sub_zero] at hd
            refine hxy (funext fun i => ?_)
            by_cases hi : i = i₀
            · rw [hi]
              exact (sub_eq_zero.1 hd.symm)
            · exact (hag i fun h => hi (Finset.mem_singleton.1 h)).symm
          rw [hφZ x hx, mul_zero]
        · rw [if_neg hag, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [hψZ y hy, inner_zero_left, inner_zero_left, mul_zero]
  -- the two values of the qubit carry the same weight
  have hsum : ∑ y : ι → ZMod 2, M (fun _ => y i₀) (fun _ => y i₀) *
      inner ℂ (ψ.ofLp y) (φ.ofLp y) = ∑ y : ι → ZMod 2,
        M (fun _ => y i₀ + 1) (fun _ => y i₀ + 1) * inner ℂ (ψ.ofLp y) (φ.ofLp y) := by
    refine (Fintype.sum_equiv (Equiv.addRight a) _ _ fun y => ?_).symm
    rw [Equiv.coe_addRight, hψX, hφX]
    beta_reduce
    rw [Pi.add_apply, ha]
  have hF : ∀ (F : ZMod 2 → ℂ) (t : ZMod 2), F t + F (t + 1) = F 0 + F 1 := by
    intro F t
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl
    · rw [zero_add]
    · rw [(by decide : (1 : ZMod 2) + 1 = 0), add_comm]
  have hpair : ∀ t : ZMod 2, M (fun _ => t) (fun _ => t) + M (fun _ => t + 1) (fun _ => t + 1) =
      M (fun _ => 0) (fun _ => 0) + M (fun _ => 1) (fun _ => 1) :=
    fun t => hF (fun t => M (fun _ => t) (fun _ => t)) t
  have htwo : 2 * ∑ y : ι → ZMod 2, M (fun _ => y i₀) (fun _ => y i₀) *
      inner ℂ (ψ.ofLp y) (φ.ofLp y) = (M (fun _ => 0) (fun _ => 0) + M (fun _ => 1) (fun _ => 1)) *
        ∑ y : ι → ZMod 2, inner ℂ (ψ.ofLp y) (φ.ofLp y) := by
    rw [two_mul]
    nth_rewrite 2 [hsum]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [← add_mul, hpair]
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_congr rfl fun y _ => hdiag y]
  linear_combination (1 / 2 : ℂ) * htwo

/-- A space of dimension at least two, told apart on two qubits. Let the register have an even
number of qubits, among them three distinct qubits `i₀`, `i₁`, `i₂`, and let `G` contain every
state fixed by the `x`-string and by the `z`-string of all the qubits. Then `G` fails the error
correction axiom on every region that contains `i₀` and `i₁`: the product of the two operators
`σᶻ` at `i₀` and `i₁` carries the sum of the basis states of the bit strings with an even number
of ones, a state of `G`, to a state of `G` orthogonal to it. -/
theorem not_isTQO1_of_fixed (S : Finset ι) (G : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    (hcard : (fun _ : ι => (1 : ZMod 2)) ⬝ᵥ (fun _ => 1) = 0)
    (hG : ∀ ψ : EuclideanSpace ℂ (ι → ZMod 2), pauliXString (fun _ => 1) ψ = ψ →
      pauliZString (fun _ => 1) ψ = ψ → ψ ∈ G)
    (i₀ i₁ i₂ : ι) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (h0 : i₀ ∈ S)
    (h1 : i₁ ∈ S) : ¬ IsTQO1 (L := fun _ : ι => ZMod 2) G S := by
  set p : ι → ZMod 2 := fun _ => 1 with hp
  set b : ι → ZMod 2 := Pi.single i₀ 1 + Pi.single i₁ 1 with hb
  set c : ι → ZMod 2 := Pi.single i₀ 1 + Pi.single i₂ 1 with hc
  set ψ : EuclideanSpace ℂ (ι → ZMod 2) :=
    WithLp.toLp 2 fun x : ι → ZMod 2 => if p ⬝ᵥ x = 0 then (1 : ℂ) else 0 with hψ
  have hpb : p ⬝ᵥ b = 0 := by
    rw [hb, dotProduct_add, dotProduct_single, dotProduct_single]
    decide
  have hpc : p ⬝ᵥ c = 0 := by
    rw [hc, dotProduct_add, dotProduct_single, dotProduct_single]
    decide
  have hbc : b ⬝ᵥ c = 1 := by
    rw [hb, hc, dotProduct_add, dotProduct_single, dotProduct_single, Pi.add_apply, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02.symm,
      Pi.single_eq_of_ne h12.symm]
    decide
  have hbS : ∀ i, i ∉ S → b i = 0 := fun i hi => by
    rw [hb, Pi.add_apply, Pi.single_eq_of_ne fun h : i = i₀ => hi (h ▸ h0),
      Pi.single_eq_of_ne fun h : i = i₁ => hi (h ▸ h1), add_zero]
  have hψ0 : ψ ≠ 0 := fun h => by
    have h1 := congrArg (fun φ : EuclideanSpace ℂ (ι → ZMod 2) => φ.ofLp 0) h
    simp [hψ] at h1
  have hψX : pauliXString p ψ = ψ := by
    rw [pauliXString_apply_eq_self_iff]
    intro x
    change (if p ⬝ᵥ (x + p) = 0 then (1 : ℂ) else 0) = if p ⬝ᵥ x = 0 then (1 : ℂ) else 0
    rw [dotProduct_add, hcard, add_zero]
  have hψZ : pauliZString p ψ = ψ := by
    rw [pauliZString_apply_eq_self_iff]
    intro x hx
    exact if_neg hx
  have hZX : pauliXString p (pauliZString b ψ) = pauliZString b ψ := by
    have h := DFunLike.congr_fun (commute_pauliXString_pauliZString hpb).eq ψ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hψX] at h
    exact h
  have hZZ : pauliZString p (pauliZString b ψ) = pauliZString b ψ := by
    have h := DFunLike.congr_fun (commute_pauliZString p b).eq ψ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hψZ] at h
    exact h
  have horth : inner ℂ ψ (pauliZString b ψ) = 0 := by
    have hsum : ∑ x : ι → ZMod 2,
        (if p ⬝ᵥ x = 0 then (if b ⬝ᵥ x = 0 then (1 : ℂ) else -1) else 0) = 0 := by
      have h := Fintype.sum_equiv (Equiv.addRight c)
        (fun x : ι → ZMod 2 => if p ⬝ᵥ x = 0 then (if b ⬝ᵥ x = 0 then (1 : ℂ) else -1) else 0)
        (fun x : ι → ZMod 2 =>
          -(if p ⬝ᵥ x = 0 then (if b ⬝ᵥ x = 0 then (1 : ℂ) else -1) else 0)) (fun x => by
          have hx : b ⬝ᵥ (x + c) = b ⬝ᵥ x + 1 := by rw [dotProduct_add, hbc]
          have hx' : p ⬝ᵥ (x + c) = p ⬝ᵥ x := by rw [dotProduct_add, hpc, add_zero]
          rw [Equiv.coe_addRight, hx, hx']
          rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (b ⬝ᵥ x) with h | h <;>
            by_cases hpx : p ⬝ᵥ x = 0 <;>
            simp [h, hpx, (by decide : (1 : ZMod 2) + 1 = 0)])
      rw [Finset.sum_neg_distrib] at h
      linear_combination (1 / 2 : ℂ) * h
    rw [PiLp.inner_apply, ← hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pauliZString_apply]
    by_cases hpx : p ⬝ᵥ x = 0 <;> simp [hψ, hpx]
  obtain ⟨M, hM⟩ := exists_matrix_forall_exists_inner_ne S G b hbS ψ (hG ψ hψX hψZ) hψ0
    (hG _ hZX hZZ) horth
  intro h
  obtain ⟨z, hz⟩ := h M
  obtain ⟨ψ', hψ', φ', hφ', hne⟩ := hM z
  exact hne (hz ψ' hψ' φ' hφ')

end Strings

/-- A sum of terms `(0 - A s) + (0 - B s)`, each a real combination of the identity and one
operator, is minus the sum of the `A s` minus the sum of the `B s`. -/
theorem sum_neg_one_smul_add_neg_one_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {σ : Type*} [Fintype σ] (A B : σ → E →L[ℂ] E) :
    ∑ s, (((0 : ℝ) • (1 : E →L[ℂ] E) + (-1 : ℝ) • A s) +
        ((0 : ℝ) • (1 : E →L[ℂ] E) + (-1 : ℝ) • B s)) =
      -((1 : ℝ) • ∑ s, A s) - (1 : ℝ) • ∑ s, B s := by
  simp only [zero_smul, zero_add, neg_smul, one_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  abel

section Schema

variable {n m : ℕ}

open Classical in
/-- The term of the set `s` of vertices of `K` in the vertex code, a matrix on the qubits of
the vertices in the closed star of `s`: for a vertex it is `-X - Z`, with the products `X` of
the `σˣ` and `Z` of the `σᶻ` over all these qubits; every other set has the term `0`. -/
noncomputable def vertexCodeTerm (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)) :
    Matrix (starSites {1} K s → ZMod 2) (starSites {1} K s → ZMod 2) ℂ :=
  if s ∈ K.faces ∧ s.card = 1 then
    (Matrix.toEuclideanCLM (n := starSites {1} K s → ZMod 2) (𝕜 := ℂ)).symm
        ((0 : ℝ) • 1 + (-1 : ℝ) • pauliXString fun _ => 1) +
      (Matrix.toEuclideanCLM (n := starSites {1} K s → ZMod 2) (𝕜 := ℂ)).symm
        ((0 : ℝ) • 1 + (-1 : ℝ) • pauliZString fun _ => 1)
  else 0

/-- The terms of the vertex code are Hermitian. -/
theorem isHermitian_vertexCodeTerm (K : AbstractSimplicialComplex (Fin n))
    (s : Finset (Fin n)) : (vertexCodeTerm K s).IsHermitian := by
  unfold vertexCodeTerm
  split_ifs
  · exact (SiteString.isHermitian_toEuclideanCLM_symm
      (SiteString.isSelfAdjoint_smul_one_add_smul 0 (-1) (star_pauliXString _))).add
      (SiteString.isHermitian_toEuclideanCLM_symm
        (SiteString.isSelfAdjoint_smul_one_add_smul 0 (-1) (star_pauliZString _)))
  · exact Matrix.isHermitian_zero

/-- A set of vertices that is not a vertex of the complex has the term `0`. -/
theorem vertexCodeTerm_of_not (K : AbstractSimplicialComplex (Fin n)) {s : Finset (Fin n)}
    (hs : ¬(s ∈ K.faces ∧ s.card = 1)) : vertexCodeTerm K s = 0 :=
  if_neg hs

/-- The terms of the vertex code are carried to each other by the isomorphisms of closed
stars. -/
theorem vertexCodeTerm_apply_eq_of_isStarIso {K : AbstractSimplicialComplex (Fin n)}
    {K' : AbstractSimplicialComplex (Fin m)} {s : Finset (Fin n)} {f : Fin n → Fin m}
    (hf : IsStarIso K K' s f) (x y : starSites {1} K s → ZMod 2)
    (x' y' : starSites {1} K' (s.image f) → ZMod 2)
    (h : ∀ (t : starSites {1} K s) (t' : starSites {1} K' (s.image f)),
      ((t' : sites {1} K') : Finset (Fin m)) = ((t : sites {1} K) : Finset (Fin n)).image f →
        x' t' = x t ∧ y' t' = y t) :
    vertexCodeTerm K' (s.image f) x' y' = vertexCodeTerm K s x y := by
  classical
  by_cases hs : s ∈ K.faces ∧ s.card = 1
  · have hss : s ∪ s ∈ K.faces := by rw [Finset.union_self]; exact hs.1
    have hcard : (s.image f).card = s.card :=
      Finset.card_image_of_injOn (hf.injOn_of_union_mem hss)
    have hs' : s.image f ∈ K'.faces ∧ (s.image f).card = 1 :=
      ⟨hf.image_mem_faces_iff.mpr hs.1, hcard.trans hs.2⟩
    have hxy : x' = y' ↔ x = y := hf.config_eq_iff (d := 2) h
    have hxyp : x' = y' + (fun _ => (1 : ZMod 2)) ↔ x = y + fun _ => (1 : ZMod 2) :=
      hf.config_eq_iff (d := 2) fun t t' htt' => ⟨(h t t' htt').1, by
        rw [Pi.add_apply, Pi.add_apply, (h t t' htt').2]⟩
    have hdot : (fun _ : starSites {1} K' (s.image f) => (1 : ZMod 2)) ⬝ᵥ x' =
        (fun _ : starSites {1} K s => (1 : ZMod 2)) ⬝ᵥ x :=
      hf.sum_starSites _ _ fun t t' htt' => by rw [(h t t' htt').1]
    unfold vertexCodeTerm
    rw [if_pos hs, if_pos hs', Matrix.add_apply, Matrix.add_apply,
      SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliXString_apply,
      SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliXString_apply,
      SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliZString_apply,
      SiteString.toEuclideanCLM_symm_smul_one_add_smul_pauliZString_apply]
    simp only [hxy, hxyp, hdot]
  · have hs' : ¬(s.image f ∈ K'.faces ∧ (s.image f).card = 1) := fun h' => by
      have hsf : s ∈ K.faces := hf.image_mem_faces_iff.mp h'.1
      have hss : s ∪ s ∈ K.faces := by rw [Finset.union_self]; exact hsf
      exact hs ⟨hsf, (Finset.card_image_of_injOn (hf.injOn_of_union_mem hss)).symm.trans h'.2⟩
    rw [vertexCodeTerm_of_not K' hs', vertexCodeTerm_of_not K hs]
    rfl

/-- The vertex code: the Hamiltonian schema with one qubit on each vertex and the term
`-X_v - Z_v` at each vertex `v`, where `X_v` and `Z_v` are the products of the Pauli operators
`σˣ` and `σᶻ` over the vertices of the closed star of `v`. -/
noncomputable def vertexCodeSchema : HamiltonianSchema 2 {1} :=
  HamiltonianSchema.ofRule (fun K s => vertexCodeTerm K s)
    (fun K s => isHermitian_vertexCodeTerm K s)
    (fun K _ hs => vertexCodeTerm_of_not K fun h => hs h.1)
    fun _ _ _ _ _ _ hf x y x' y' h => vertexCodeTerm_apply_eq_of_isStarIso hf x y x' y' h

open Classical in
/-- The Hamiltonian of the vertex code on a triangulation `K` of a closed surface: minus the sum
over the vertices `v`
of the `x`-string and of the `z`-string of the vertices in the closed star of `v`. -/
theorem vertexCodeSchema_hamiltonian {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) :
    vertexCodeSchema.hamiltonian K =
      -((1 : ℝ) • ∑ v : Fin n, pauliXString fun t : sites {1} K =>
          if (t : Finset (Fin n)) ∪ {v} ∈ K.faces then (1 : ZMod 2) else 0) -
        (1 : ℝ) • ∑ v : Fin n, pauliZString fun t : sites {1} K =>
          if (t : Finset (Fin n)) ∪ {v} ∈ K.faces then (1 : ZMod 2) else 0 := by
  classical
  have hv : ∀ v : Fin n, localOpOn (L := fun _ : sites {1} K => ZMod 2) (starSites {1} K {v})
      (vertexCodeTerm K {v}) =
        ((0 : ℝ) • 1 + (-1 : ℝ) • pauliXString fun t : sites {1} K =>
          if (t : Finset (Fin n)) ∪ {v} ∈ K.faces then (1 : ZMod 2) else 0) +
        ((0 : ℝ) • 1 + (-1 : ℝ) • pauliZString fun t : sites {1} K =>
          if (t : Finset (Fin n)) ∪ {v} ∈ K.faces then (1 : ZMod 2) else 0) := by
    intro v
    have hres : (fun _ : starSites {1} K {v} => (1 : ZMod 2)) = fun t : starSites {1} K {v} =>
        if ((t : sites {1} K) : Finset (Fin n)) ∪ {v} ∈ K.faces then (1 : ZMod 2) else 0 :=
      funext fun t => (if_pos (mem_starSites.1 t.2)).symm
    have hout : ∀ t : sites {1} K, t ∉ starSites {1} K {v} →
        (if (t : Finset (Fin n)) ∪ {v} ∈ K.faces then (1 : ZMod 2) else 0) = 0 :=
      fun t ht => if_neg fun h => ht (mem_starSites.2 h)
    rw [vertexCodeTerm, if_pos ⟨K.singleton_mem v, Finset.card_singleton v⟩, hres,
      SiteString.localOpOn_add, SiteString.localOpOn_symm_smul_one_add_smul,
      SiteString.localOpOn_symm_smul_one_add_smul,
      SiteString.localOpOn_symm_pauliXString (starSites {1} K {v}) _ hout,
      SiteString.localOpOn_symm_pauliZString (starSites {1} K {v}) _ hout]
  refine (HamiltonianSchema.ofRule_hamiltonian hK).trans ?_
  change ∑ s : Finset (Fin n), localOpOn (L := fun _ : sites {1} K => ZMod 2)
    (starSites {1} K s) (vertexCodeTerm K s) = _
  have h3 : ∑ f : sites {3} K, localOpOn (L := fun _ : sites {1} K => ZMod 2)
      (starSites {1} K f) (vertexCodeTerm K f) = 0 :=
    Finset.sum_eq_zero fun f _ => by
      rw [vertexCodeTerm_of_not K fun h => by
        have h3 : (f : Finset (Fin n)).card = 3 := (mem_sites.1 f.2).2
        omega, localOpOn_zero]
  rw [sum_eq_sum_singleton_add_sum_sites_three K _ fun s hs => by
    rw [vertexCodeTerm_of_not K fun h => hs ⟨h.1, Or.inl h.2⟩, localOpOn_zero], h3, add_zero]
  simp only [hv]
  exact sum_neg_one_smul_add_neg_one_smul _ _

/-- With the qubits on the vertices, the disk of radius `0` about a vertex is that vertex. -/
theorem siteDisk_one_zero (K : AbstractSimplicialComplex (Fin n)) (v : Fin n) :
    siteDisk {1} K v 0 =
      {⟨{v}, mem_sites.2 ⟨K.singleton_mem v, Finset.card_singleton v⟩⟩} := by
  ext t
  rw [Finset.mem_singleton, mem_siteDisk]
  constructor
  · intro ht
    have h1 : (t : Finset (Fin n)).card = 1 := (mem_sites.1 t.2).2
    have hsub : (t : Finset (Fin n)) ⊆ {v} := fun x hx => by
      have h0 := ht x hx
      rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at h0
      exact Finset.mem_singleton.2 h0.symm
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [h1, Finset.card_singleton]))
  · rintro rfl x hx
    rw [Finset.mem_singleton.1 hx, SimpleGraph.edist_self]
    exact zero_le

end Schema

section Tetrahedron

open AbstractSimplicialComplex

/-- On the boundary of the tetrahedron the closed star of a vertex contains every vertex. -/
theorem union_singleton_mem_faces_simplexBoundary (t : sites {1} (simplexBoundaryB 2))
    (v : Fin 4) : (t : Finset (Fin 4)) ∪ {v} ∈ (simplexBoundaryB 2).faces := by
  have h1 : (t : Finset (Fin 4)).card = 1 := (mem_sites.1 t.2).2
  refine mem_faces_simplexBoundary.2 ⟨⟨v, Finset.mem_union_right _ (Finset.mem_singleton_self v)⟩,
    fun h => ?_⟩
  have h4 := congrArg Finset.card h
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have h2 := Finset.card_union_le (t : Finset (Fin 4)) {v}
  rw [h1, Finset.card_singleton] at h2
  omega

/-- The boundary of the tetrahedron has an even number of vertices: the bit pattern of all its
vertices meets itself evenly. -/
theorem dotProduct_one_one_sites_simplexBoundary :
    (fun _ : sites {1} (simplexBoundaryB 2) => (1 : ZMod 2)) ⬝ᵥ (fun _ => 1) = 0 := by
  simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_sites_one, nsmul_eq_mul]
  decide

/-- On the boundary of the tetrahedron the ground states of the vertex code are the states fixed
by `X` and by `Z`, the products of the `σˣ` and of the `σᶻ` over the four vertices: every closed
star contains the four vertices, and the Hamiltonian is `-4 (X + Z)`. -/
theorem mem_groundSpace_vertexCodeSchema_simplexBoundary
    (ψ : EuclideanSpace ℂ (sites {1} (simplexBoundaryB 2) → ZMod 2)) :
    ψ ∈ groundSpace (vertexCodeSchema.hamiltonian (simplexBoundaryB 2)) ↔
      pauliXString (fun _ => 1) ψ = ψ ∧ pauliZString (fun _ => 1) ψ = ψ := by
  classical
  have hone : ∀ v : Fin 4, (fun t : sites {1} (simplexBoundaryB 2) =>
      if (t : Finset (Fin 4)) ∪ {v} ∈ (simplexBoundaryB 2).faces then (1 : ZMod 2) else 0) =
        fun _ => 1 :=
    fun v => funext fun t => if_pos (union_singleton_mem_faces_simplexBoundary t v)
  have h := coe_groundSpace_stringHamiltonian 1 1 one_pos one_pos
    (fun _ : Fin 4 => fun _ : sites {1} (simplexBoundaryB 2) => (1 : ZMod 2))
    (fun _ : Fin 4 => fun _ : sites {1} (simplexBoundaryB 2) => (1 : ZMod 2))
    fun _ _ => dotProduct_one_one_sites_simplexBoundary
  rw [vertexCodeSchema_hamiltonian isSurfaceComplex_simplexBoundary]
  simp only [hone]
  have h' := Set.ext_iff.1 h ψ
  exact h'.trans ⟨fun hψ => ⟨hψ.1 0, hψ.2 0⟩, fun hψ => ⟨fun _ => hψ.1, fun _ => hψ.2⟩⟩

/-- On the boundary of the tetrahedron, with the qubits on the vertices, the closed star of a
vertex contains every site: the region of a vertex with its nearest neighbours is the whole
register. -/
theorem starNeighbourhood_siteDisk_one_simplexBoundary (v : Fin 4) :
    starNeighbourhood (siteDisk {1} (simplexBoundaryB 2) v 0) = Finset.univ := by
  refine Finset.eq_univ_of_forall fun t => ?_
  rw [siteDisk_one_zero, starNeighbourhood, Finset.singleton_biUnion]
  exact mem_starSites.2 (union_singleton_mem_faces_simplexBoundary t v)

/-- On the boundary of the tetrahedron the ground space of the vertex code satisfies the error
correction axiom on the region of radius `0` about a vertex, the qubit of that vertex. -/
theorem isTQO1_vertexCodeSchema_simplexBoundary (v : Fin 4) :
    IsTQO1 (groundSpace (vertexCodeSchema.hamiltonian (simplexBoundaryB 2)))
      (siteDisk {1} (simplexBoundaryB 2) v 0) := by
  rw [siteDisk_one_zero]
  exact isTQO1_singleton_of_fixed _ (fun _ => 1) (fun _ => 1) _ rfl rfl fun ψ hψ =>
    (mem_groundSpace_vertexCodeSchema_simplexBoundary ψ).1 hψ

/-- On the boundary of the tetrahedron the ground space of the vertex code fails the error
correction axiom on the region of radius `r ≥ 1` about a vertex, the four qubits: it has
dimension at least two, and the product of the operators `σᶻ` at two vertices tells two ground
states apart. -/
theorem not_isTQO1_vertexCodeSchema_simplexBoundary (v : Fin 4) {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsTQO1 (groundSpace (vertexCodeSchema.hamiltonian (simplexBoundaryB 2)))
      (siteDisk {1} (simplexBoundaryB 2) v r) := by
  have hsite : ∀ w : Fin 4, ({w} : Finset (Fin 4)) ∈ sites {1} (simplexBoundaryB 2) := fun w =>
    mem_sites.2 ⟨(simplexBoundaryB 2).singleton_mem w, Finset.card_singleton w⟩
  have hne : ∀ {w w' : Fin 4}, w ≠ w' →
      (⟨{w}, hsite w⟩ : sites {1} (simplexBoundaryB 2)) ≠ ⟨{w'}, hsite w'⟩ := fun h h' =>
    h (Finset.singleton_injective (congrArg Subtype.val h'))
  rw [siteDisk_simplexBoundary {1} v hr]
  exact not_isTQO1_of_fixed Finset.univ _ dotProduct_one_one_sites_simplexBoundary
    (fun ψ hX hZ => (mem_groundSpace_vertexCodeSchema_simplexBoundary ψ).2 ⟨hX, hZ⟩)
    ⟨{0}, hsite 0⟩ ⟨{1}, hsite 1⟩ ⟨{2}, hsite 2⟩ (hne (by decide)) (hne (by decide))
    (hne (by decide)) (Finset.mem_univ _) (Finset.mem_univ _)

end Tetrahedron

end Quantum
