import Canon.Lemmas.VonNeumann.TracialAF.Extension
import Canon.Lemmas.VonNeumann.TracialAF.Sector
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-!
# Extension of matrix-valued homomorphisms to the von Neumann algebra

Let `D` be the data of a Gelfand–Naimark–Segal construction of a tracial state and `B` a
`*`-subalgebra of its algebra lying in the union of an increasing sequence of finite-dimensional
`*`-subalgebras. A *sector* of `B` is a homomorphism `σ` of `B` into the `J × J` matrices over
`B`, for a finite index type `J`, that respects adjoints but not necessarily the unit. If it
multiplies the traces by a constant, `∑ j, tr (σ b j j) = c * tr b`, then it extends to the von
Neumann algebra `N` of `B`: a map `Φ` of `N` into the matrices over `N` with the same algebraic
properties, continuous for the norms at the trace vector.

The proof follows `TracialData.exists_extension_tendsto` entry by entry: the entries of `σ` are
Lipschitz for the norms at the trace vector, and they are contractive for the operator norms
because a homomorphism of a finite-dimensional C*-algebra into a C*-algebra of matrices is
contractive; the balls of the operator norm of `N` are complete for the norm at the trace vector.

## Main statement

* `TracialData.exists_sectorExtension`: the extension of a trace-scaling sector.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder
open Filter Topology VonNeumannAlgebra

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}
variable {J : Type} [Fintype J]

section Sector

variable (B : StarSubalgebra ℂ D.alg) (σ : B →⋆ₙₐ[ℂ] Matrix J J D.alg) (c : ℝ)

/-- A trace-scaling sector scales the sum of the squared norms of the vectors of the entries. -/
private theorem sum_norm_vec_entry_sq (hc : ∀ b : B, ∑ j, D.tr (σ b j j) = c * D.tr b) (b : B) :
    ∑ j, ∑ k, ‖D.vec (σ b j k)‖ ^ 2 = c * ‖D.vec (b : D.alg)‖ ^ 2 := by
  have h1 : ∀ k, σ (star b * b) k k = ∑ j, star (σ b j k) * σ b j k := fun k => by
    rw [map_mul, map_star, Matrix.mul_apply]
    simp only [Matrix.star_apply]
  have h2 := hc (star b * b)
  simp only [h1, map_sum] at h2
  have h3 := congrArg Complex.re h2
  rw [Complex.re_sum] at h3
  simp only [Complex.re_sum, Complex.re_ofReal_mul] at h3
  rw [Finset.sum_comm]
  simp only [norm_vec_sq]
  exact h3

/-- The entries of a trace-scaling sector are Lipschitz for the norms of the vectors. -/
private theorem norm_vec_entry_sub_le (hc : ∀ b : B, ∑ j, D.tr (σ b j j) = c * D.tr b)
    (b b' : B) (j k : J) :
    ‖D.vec (σ b j k) - D.vec (σ b' j k)‖ ≤
      Real.sqrt |c| * ‖D.vec (b : D.alg) - D.vec (b' : D.alg)‖ := by
  have h := sum_norm_vec_entry_sq B σ c hc (b - b')
  have e1 : D.vec (σ (b - b') j k) = D.vec (σ b j k) - D.vec (σ b' j k) := by
    rw [map_sub, Matrix.sub_apply, vec_sub]
  have e2 : D.vec ((b - b' : B) : D.alg) = D.vec (b : D.alg) - D.vec (b' : D.alg) :=
    vec_sub _ _
  have h1 : ‖D.vec (σ (b - b') j k)‖ ^ 2 ≤ ∑ j, ∑ k, ‖D.vec (σ (b - b') j k)‖ ^ 2 :=
    (Finset.single_le_sum (f := fun k => ‖D.vec (σ (b - b') j k)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, ‖D.vec (σ (b - b') j k)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  rw [h, e1, e2] at h1
  have h2 : ‖D.vec (σ b j k) - D.vec (σ b' j k)‖ ^ 2 ≤
      (Real.sqrt |c| * ‖D.vec (b : D.alg) - D.vec (b' : D.alg)‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg c)]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- The entries of a trace-scaling sector pass to the images under the representation. -/
private theorem rep_entry_eq_of_rep_eq (hc : ∀ b : B, ∑ j, D.tr (σ b j j) = c * D.tr b)
    {b b' : B} (h : D.rep b = D.rep b') (j k : J) : D.rep (σ b j k) = D.rep (σ b' j k) := by
  refine D.eq_of_apply_Ω_eq (D.rep_mem_vnAlg _) (D.rep_mem_vnAlg _) ?_
  have h0 : D.vec (b : D.alg) = D.vec (b' : D.alg) := by rw [← D.rep_Ω, ← D.rep_Ω, h]
  have h1 := norm_vec_entry_sub_le B σ c hc b b' j k
  rw [h0, sub_self, norm_zero, mul_zero] at h1
  rw [rep_Ω, rep_Ω]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

end Sector

/-- A map of a finite-dimensional `*`-subalgebra of operators into square matrices of operators
that respects sums, scalar multiples, products and adjoints has entries of norm at most the norm
of the operator. -/
private theorem norm_entry_le_of_map {K : Type*} {K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] (A : StarSubalgebra ℂ (K →L[ℂ] K)) [FiniteDimensional ℂ A]
    (f : A → Matrix J J (K' →L[ℂ] K')) (hzero : f 0 = 0)
    (hadd : ∀ y y', f (y + y') = f y + f y') (hsmul : ∀ (z : ℂ) y, f (z • y) = z • f y)
    (hmul : ∀ y y', f (y * y') = f y * f y') (hstar : ∀ y, f (star y) = star (f y)) (a : A)
    (j k : J) : ‖f a j k‖ ≤ ‖(a : K →L[ℂ] K)‖ := by
  have : IsClosed (A : Set (K →L[ℂ] K)) :=
    Submodule.closed_of_finiteDimensional A.toSubalgebra.toSubmodule
  let ψ : A →⋆ₙₐ[ℂ] CStarMatrix J J (K' →L[ℂ] K') :=
    { toFun := fun y => CStarMatrix.ofMatrixStarAlgEquiv (f y)
      map_smul' := fun z y => by rw [hsmul, map_smul]; rfl
      map_zero' := by rw [hzero, map_zero]
      map_add' := fun y y' => by rw [hadd, map_add]
      map_mul' := fun y y' => by rw [hmul, map_mul]
      map_star' := fun y => by rw [hstar, map_star] }
  exact (CStarMatrix.norm_entry_le_norm (M := ψ a) (i := j) (j := k)).trans
    (NonUnitalStarAlgHom.norm_apply_le ψ a)

section Sector

variable (B : StarSubalgebra ℂ D.alg) (σ : B →⋆ₙₐ[ℂ] Matrix J J D.alg) (c : ℝ)

/-- The entries of a trace-scaling sector are contractive, for the operator norms of the
representation, on the elements whose operators lie in a finite-dimensional `*`-algebra of
operators of the representation. -/
private theorem norm_rep_entry_le_of_mem (hc : ∀ b : B, ∑ j, D.tr (σ b j j) = c * D.tr b)
    (A : StarSubalgebra ℂ (D.Space →L[ℂ] D.Space)) [FiniteDimensional ℂ A]
    (hA : ∀ y ∈ A, ∃ b' : B, D.rep b' = y) {b : B} (hb : D.rep b ∈ A) (j k : J) :
    ‖D.rep (σ b j k)‖ ≤ ‖D.rep b‖ := by
  have hW : ∀ {b₁ b₂ : B}, D.rep b₁ = D.rep b₂ → ∀ j k, D.rep (σ b₁ j k) = D.rep (σ b₂ j k) :=
    fun h => rep_entry_eq_of_rep_eq B σ c hc h
  choose s hs using fun y : A => hA y y.2
  have h := norm_entry_le_of_map A (fun y => Matrix.of fun j k => D.rep (σ (s y) j k))
    ?_ ?_ ?_ ?_ ?_ ⟨D.rep b, hb⟩ j k
  · have h2 : D.rep (σ (s ⟨D.rep b, hb⟩) j k) = D.rep (σ b j k) := hW (hs _) j k
    exact h2 ▸ h
  · refine Matrix.ext fun j k => ?_
    have e2 : D.rep (s 0) = D.rep ((0 : B) : D.alg) := (hs 0).trans (map_zero D.repHom).symm
    have h3 : σ (0 : B) j k = 0 := by rw [map_zero]; rfl
    have h1 : D.rep (σ (s 0) j k) = 0 := by
      rw [hW e2 j k, h3]
      exact map_zero D.repHom
    exact h1
  · intro y y'
    refine Matrix.ext fun j k => ?_
    have e2 : D.rep (s (y + y')) = D.rep ((s y + s y' : B) : D.alg) :=
      (hs _).trans ((congrArg₂ (· + ·) (hs y) (hs y')).symm.trans (D.rep_add _ _).symm)
    have h3 : σ (s y + s y') j k = σ (s y) j k + σ (s y') j k := by rw [map_add]; rfl
    have h1 : D.rep (σ (s (y + y')) j k) = D.rep (σ (s y) j k) + D.rep (σ (s y') j k) := by
      rw [hW e2 j k, h3]
      exact D.rep_add _ _
    exact h1
  · intro z y
    refine Matrix.ext fun j k => ?_
    have e2 : D.rep (s (z • y)) = D.rep ((z • s y : B) : D.alg) :=
      (hs _).trans ((congrArg (z • ·) (hs y)).symm.trans (D.rep_smul _ _).symm)
    have h3 : σ (z • s y) j k = z • σ (s y) j k := by rw [map_smul]; rfl
    have h1 : D.rep (σ (s (z • y)) j k) = z • D.rep (σ (s y) j k) := by
      rw [hW e2 j k, h3]
      exact D.rep_smul _ _
    exact h1
  · intro y y'
    refine Matrix.ext fun j k => ?_
    have e2 : D.rep (s (y * y')) = D.rep ((s y * s y' : B) : D.alg) :=
      (hs _).trans ((congrArg₂ (· * ·) (hs y) (hs y')).symm.trans (D.rep_mul _ _).symm)
    have h3 : σ (s y * s y') j k = ∑ l, σ (s y) j l * σ (s y') l k := by rw [map_mul]; rfl
    have h1 : D.rep (σ (s (y * y')) j k) = ∑ l, D.rep (σ (s y) j l) * D.rep (σ (s y') l k) := by
      rw [hW e2 j k, h3, rep_sum]
      exact Finset.sum_congr rfl fun l _ => D.rep_mul _ _
    exact h1
  · intro y
    refine Matrix.ext fun j k => ?_
    have e2 : D.rep (s (star y)) = D.rep ((star (s y) : B) : D.alg) :=
      (hs _).trans ((congrArg star (hs y)).symm.trans (D.rep_star _).symm)
    have h3 : σ (star (s y)) j k = star (σ (s y) k j) := by rw [map_star]; rfl
    have h1 : D.rep (σ (s (star y)) j k) = star (D.rep (σ (s y) k j)) :=
      (hW e2 j k).trans ((congrArg D.rep h3).trans (D.rep_star _))
    exact h1

/-- **The entries of a trace-scaling sector of a locally finite-dimensional algebra are
contractive** for the operator norms of the representation. -/
private theorem norm_rep_entry_le (G : ℕ → StarSubalgebra ℂ D.alg)
    (hfin : ∀ n, FiniteDimensional ℂ (G n)) (hB : ∀ b ∈ B, ∃ n, b ∈ G n)
    (hc : ∀ b : B, ∑ j, D.tr (σ b j j) = c * D.tr b) (b : B) (j k : J) :
    ‖D.rep (σ b j k)‖ ≤ ‖D.rep b‖ := by
  obtain ⟨n, hn⟩ := hB b b.2
  have := hfin n
  have hfd := finiteDimensional_map_inf (D := D) B (G n)
  refine norm_rep_entry_le_of_mem B σ c hc ((B ⊓ G n).map D.repHom) (fun y hy => ?_)
    (StarSubalgebra.mem_map.mpr ⟨b, ⟨b.2, hn⟩, rfl⟩) j k
  obtain ⟨a, ha, h⟩ := StarSubalgebra.mem_map.mp hy
  exact ⟨⟨a, ha.1⟩, h⟩

/-- Two sequences of `B` whose vectors have the same limit have entries of `σ` with the same
limits. -/
private theorem tendsto_vec_entry_of_tendsto (hc : ∀ b : B, ∑ j, D.tr (σ b j j) = c * D.tr b)
    {b b' : ℕ → B} {ξ : D.Space} (h : Tendsto (fun n => D.vec (b n)) atTop (𝓝 ξ))
    (h' : Tendsto (fun n => D.vec (b' n)) atTop (𝓝 ξ)) (j k : J) {η : D.Space}
    (hη : Tendsto (fun n => D.vec (σ (b n) j k)) atTop (𝓝 η)) :
    Tendsto (fun n => D.vec (σ (b' n) j k)) atTop (𝓝 η) := by
  have h4 : Tendsto (fun n => D.vec (σ (b' n) j k) - D.vec (σ (b n) j k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h5 : Tendsto (fun n => Real.sqrt |c| * ‖D.vec (b' n) - D.vec (b n)‖) atTop (𝓝 0) := by
      simpa using ((h'.sub h).norm).const_mul (Real.sqrt |c|)
    exact squeeze_zero (fun n => norm_nonneg _)
      (fun n => norm_vec_entry_sub_le B σ c hc (b' n) (b n) j k) h5
  have h6 := h4.add hη
  rw [zero_add] at h6
  exact h6.congr fun n => by abel

end Sector

/-- **Extension of a trace-scaling sector to the von Neumann algebra.** Let the `*`-subalgebra `B`
of the algebra of `D` lie in the union of an increasing sequence `G` of finite-dimensional
`*`-subalgebras, and let `σ` be a homomorphism of `B` into the `J × J` matrices over `B`,
respecting adjoints but not necessarily the unit, that multiplies the traces by the constant `c`:
`∑ j, tr (σ b j j) = c * tr b`. Then there is a map `Φ` of operators into matrices of operators
that extends `σ` continuously at the trace vector (`TracialData.IsSectorExtension`), sends the
operator of every `b` in `B` to the matrix of operators of `σ b` and, on the von Neumann algebra
of `B`, respects adjoints, products, sums and scalar multiples and multiplies the traces by
`c`. -/
theorem exists_sectorExtension (B : StarSubalgebra ℂ D.alg) (G : ℕ → StarSubalgebra ℂ D.alg)
    (hG : Monotone G) (hfin : ∀ n, FiniteDimensional ℂ (G n)) (hB : ∀ b ∈ B, ∃ n, b ∈ G n)
    (σ : B →⋆ₙₐ[ℂ] Matrix J J D.alg) (hσ : ∀ b j k, σ b j k ∈ B) (c : ℝ)
    (hc : ∀ b : B, ∑ j, D.tr (σ b j j) = c * D.tr b) :
    ∃ Φ : (D.Space →L[ℂ] D.Space) → Matrix J J (D.Space →L[ℂ] D.Space),
      IsSectorExtension B σ Φ ∧ (∀ b : B, ∀ j k, Φ (D.rep b) j k = D.rep (σ b j k)) ∧
      (∀ x ∈ D.subAlg B, Φ (star x) = star (Φ x) ∧
        ∑ j, ⟪D.Ω, Φ x j j D.Ω⟫_ℂ = c * ⟪D.Ω, x D.Ω⟫_ℂ) ∧
      (∀ x ∈ D.subAlg B, ∀ y ∈ D.subAlg B, Φ (x * y) = Φ x * Φ y ∧ Φ (x + y) = Φ x + Φ y) ∧
      ∀ (z : ℂ), ∀ x ∈ D.subAlg B, Φ (z • x) = z • Φ x := by
  have hcontr : ∀ (b : B) (j k : J), ‖D.rep (σ b j k)‖ ≤ ‖D.rep b‖ :=
    norm_rep_entry_le B σ c G hfin hB hc
  have hle : D.subAlg B ≤ D.vnAlg := subAlg_le_vnAlg B
  -- bounded approximating sequences
  have happrox : ∀ x ∈ D.subAlg B, ∃ b : ℕ → B, (∀ n, ‖D.rep (b n)‖ ≤ ‖x‖) ∧
      Tendsto (fun n => D.vec (b n)) atTop (𝓝 (x D.Ω)) := fun x hx => by
    obtain ⟨a, haB, hnorm, hlim⟩ := exists_seq_tendsto_of_mem_subAlg B G hG hfin hB hx
    exact ⟨fun n => ⟨a n, haB n⟩, hnorm, hlim⟩
  -- the values of the extension
  have hex : ∀ x : D.Space →L[ℂ] D.Space, x ∈ D.subAlg B →
      ∃ Y : Matrix J J (D.Space →L[ℂ] D.Space), (∀ j k, Y j k ∈ D.subAlg B) ∧
        ∀ b : ℕ → B, Tendsto (fun n => D.vec (b n)) atTop (𝓝 (x D.Ω)) →
          ∀ j k, Tendsto (fun n => D.vec (σ (b n) j k)) atTop (𝓝 (Y j k D.Ω)) := fun x hx => by
    obtain ⟨b₀, hnorm, hlim⟩ := happrox x hx
    have hz : ∀ j k, ∃ z ∈ D.subAlg B,
        Tendsto (fun n => D.vec (σ (b₀ n) j k)) atTop (𝓝 (z D.Ω)) := fun j k => by
      have hcau : CauchySeq fun n => D.rep (σ (b₀ n) j k) D.Ω := by
        refine cauchySeq_of_norm_sub_le hlim.cauchySeq (Real.sqrt |c|) fun m n => ?_
        rw [rep_Ω, rep_Ω]
        exact norm_vec_entry_sub_le B σ c hc (b₀ m) (b₀ n) j k
      obtain ⟨z, hz, -, hzlim⟩ := exists_mem_subAlg_tendsto B
        (y := fun n => D.rep (σ (b₀ n) j k)) (C := ‖x‖)
        (fun n => rep_mem_subAlg (hσ (b₀ n) j k))
        (fun n => (hcontr (b₀ n) j k).trans (hnorm n)) hcau
      refine ⟨z, hz, hzlim.congr fun n => ?_⟩
      rw [rep_Ω]
    choose Y hYmem hYlim using hz
    exact ⟨Matrix.of Y, hYmem, fun b hb j k =>
      tendsto_vec_entry_of_tendsto B σ c hc hlim hb j k (hYlim j k)⟩
  choose! Φ hΦmem hΦlim using hex
  have hΦV : ∀ x ∈ D.subAlg B, ∀ j k, Φ x j k ∈ D.vnAlg := fun x hx j k => hle (hΦmem x hx j k)
  -- an operator of the von Neumann algebra is determined by a limit of vectors
  have huniq : ∀ {x : D.Space →L[ℂ] D.Space} (hx : x ∈ D.subAlg B) {b : ℕ → B} (j k : J)
      {y : D.Space →L[ℂ] D.Space}, y ∈ D.vnAlg →
      Tendsto (fun n => D.vec (b n)) atTop (𝓝 (x D.Ω)) →
      Tendsto (fun n => D.vec (σ (b n) j k)) atTop (𝓝 (y D.Ω)) → Φ x j k = y := by
    intro x hx b j k y hy hb hlim
    exact D.eq_of_apply_Ω_eq (hΦV _ hx j k) hy
      (tendsto_nhds_unique (hΦlim _ hx _ hb j k) hlim)
  refine ⟨Φ, ⟨hΦmem, hΦlim⟩, fun b j k => ?_, fun x hx => ⟨?_, ?_⟩,
    fun x hx y hy => ⟨?_, ?_⟩, fun z x hx => ?_⟩
  · -- the operators of `B`
    refine huniq (rep_mem_subAlg b.2) (b := fun _ => b) j k (D.rep_mem_vnAlg _) ?_ ?_
    · rw [rep_Ω]
      exact tendsto_const_nhds
    · rw [rep_Ω]
      exact tendsto_const_nhds
  · -- adjoints
    obtain ⟨b, -, hb⟩ := happrox x hx
    refine Matrix.ext fun j k => ?_
    have h1 : Tendsto (fun n => D.vec ((star (b n) : B) : D.alg)) atTop (𝓝 (star x D.Ω)) :=
      tendsto_vec_star D (hle hx) hb
    have h2 : Tendsto (fun n => D.vec (star (σ (b n) k j))) atTop
        (𝓝 (star (Φ x k j) D.Ω)) :=
      tendsto_vec_star D (hΦV x hx k j) (hΦlim x hx b hb k j)
    have h3 : ∀ n, σ (star (b n)) j k = star (σ (b n) k j) := fun n => by rw [map_star]; rfl
    refine huniq (star_mem hx) (b := fun n => star (b n)) j k (star_mem (hΦV x hx k j)) h1 ?_
    simp only [h3]
    exact h2
  · -- traces
    obtain ⟨b, -, hb⟩ := happrox x hx
    have hΩ : ∀ a : D.alg, ⟪D.Ω, D.vec a⟫_ℂ = D.tr a := fun a => by
      rw [← rep_Ω, inner_Ω_rep]
    have h3 : Tendsto (fun n => ∑ j, ⟪D.Ω, D.vec (σ (b n) j j)⟫_ℂ) atTop
        (𝓝 (∑ j, ⟪D.Ω, Φ x j j D.Ω⟫_ℂ)) :=
      tendsto_finsetSum _ fun j _ =>
        (tendsto_const_nhds (x := D.Ω)).inner (hΦlim x hx b hb j j)
    have h4 : Tendsto (fun n => (c : ℂ) * ⟪D.Ω, D.vec (b n)⟫_ℂ) atTop
        (𝓝 (c * ⟪D.Ω, x D.Ω⟫_ℂ)) := ((tendsto_const_nhds (x := D.Ω)).inner hb).const_mul _
    refine tendsto_nhds_unique h3 (h4.congr fun n => ?_)
    simp only [hΩ]
    exact (hc (b n)).symm
  · -- products
    obtain ⟨b, hbn, hb⟩ := happrox x hx
    obtain ⟨b', -, hb'⟩ := happrox y hy
    refine Matrix.ext fun j k => ?_
    have h1 : Tendsto (fun n => D.vec ((b n * b' n : B) : D.alg)) atTop (𝓝 ((x * y) D.Ω)) :=
      tendsto_vec_mul D (hle hx) (hle hy) hbn hb hb'
    have h3 : ∀ n, σ (b n * b' n) j k = ∑ l, σ (b n) j l * σ (b' n) l k := fun n => by
      rw [map_mul]; rfl
    have h2 : Tendsto (fun n => D.vec (∑ l, σ (b n) j l * σ (b' n) l k)) atTop
        (𝓝 ((∑ l, Φ x j l * Φ y l k) D.Ω)) := by
      simp only [vec_sum, sum_apply]
      exact tendsto_finsetSum _ fun l _ =>
        tendsto_vec_mul D (hΦV x hx j l) (hΦV y hy l k)
          (fun n => (hcontr (b n) j l).trans (hbn n)) (hΦlim x hx b hb j l)
          (hΦlim y hy b' hb' l k)
    refine huniq (mul_mem hx hy) (b := fun n => b n * b' n) j k
      (sum_mem fun l _ => mul_mem (hΦV x hx j l) (hΦV y hy l k)) h1 ?_
    simp only [h3]
    exact h2
  · -- sums
    obtain ⟨b, -, hb⟩ := happrox x hx
    obtain ⟨b', -, hb'⟩ := happrox y hy
    refine Matrix.ext fun j k => ?_
    have h1 : Tendsto (fun n => D.vec ((b n + b' n : B) : D.alg)) atTop (𝓝 ((x + y) D.Ω)) := by
      have e : (fun n => D.vec ((b n + b' n : B) : D.alg)) =
          fun n => D.vec (b n) + D.vec (b' n) := funext fun n => D.vec_add _ _
      rw [e, add_apply]
      exact hb.add hb'
    have h3 : ∀ n, D.vec (σ (b n + b' n) j k) = D.vec (σ (b n) j k) + D.vec (σ (b' n) j k) :=
      fun n => by
        have h4 : σ (b n + b' n) j k = σ (b n) j k + σ (b' n) j k := by rw [map_add]; rfl
        rw [h4]
        exact D.vec_add _ _
    refine huniq (add_mem hx hy) (b := fun n => b n + b' n) j k
      (add_mem (hΦV x hx j k) (hΦV y hy j k)) h1 ?_
    simp only [h3]
    exact (hΦlim x hx b hb j k).add (hΦlim y hy b' hb' j k)
  · -- scalar multiples
    obtain ⟨b, -, hb⟩ := happrox x hx
    refine Matrix.ext fun j k => ?_
    have hzx : z • x ∈ D.subAlg B := (D.subAlg B).toStarSubalgebra.smul_mem hx z
    have h1 : Tendsto (fun n => D.vec ((z • b n : B) : D.alg)) atTop (𝓝 ((z • x) D.Ω)) := by
      have e : (fun n => D.vec ((z • b n : B) : D.alg)) = fun n => z • D.vec (b n) :=
        funext fun n => D.vec_smul _ _
      rw [e, smul_apply]
      exact hb.const_smul z
    have h3 : ∀ n, D.vec (σ (z • b n) j k) = z • D.vec (σ (b n) j k) := fun n => by
      have h4 : σ (z • b n) j k = z • σ (b n) j k := by rw [map_smul]; rfl
      rw [h4]
      exact D.vec_smul _ _
    refine huniq hzx (b := fun n => z • b n) j k
      (D.vnAlg.toStarSubalgebra.smul_mem (hΦV x hx j k) z) h1 ?_
    simp only [h3]
    exact (hΦlim x hx b hb j k).const_smul z

end TracialData
