/-
The torsion of a complex of matrices under a homomorphism of fields.
-/
import Canon.Lemmas.Torsion.Contraction

/-!
# The torsion commutes with homomorphisms of fields

A homomorphism of fields `σ : F → F'` carries a sequence of matrices `M n` over `F` with
`M n * M (n + 1) = 0` to such a sequence over `F'`.  If the complex of the matrices `M n` is
acyclic, so is the complex of their images, and its torsion in the standard bases is the image
under `σ` of the torsion (`Torsion.acyclicTorsion_matrixComplex_map`).  For the complex
conjugation this says that conjugate complexes have conjugate torsions.

The proof carries auxiliary sequences `b_i` of the complex over `F` to the complex over `F'`,
entry by entry: the determinants of the sequences `∂(b_{i+1}) b_i` in the standard bases are
carried to their images under `σ` (`Torsion.bracket_matrixBasis_map`), which do not vanish.
Conversely an `F`-linear left inverse of `σ` carries preimages of cycles back to `F`, so the
complex over `F` is acyclic when its image is, and the formula for the torsion holds without the
hypothesis of acyclicity (`Torsion.acyclicTorsion_matrixComplex_map'`).
-/

universe u v

namespace Torsion

/-- The determinant, in a standard basis, of the images under a homomorphism of fields of a
sequence of vectors is the image of the determinant of the sequence. -/
theorem bracket_matrixBasis_map {F : Type u} {F' : Type v} [Field F] [Field F'] (σ : F →+* F')
    {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
    {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (i : ℕ) {q : ℕ} (v : Fin q → ι i → F) :
    bracket (matrixBasis (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM) e i)
        (fun j => σ ∘ v j) =
      σ (bracket (matrixBasis M hM e i) v) := by
  classical
  unfold bracket
  split_ifs with h
  · subst h
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    rfl
  · exact (map_zero σ).symm

/-- **The torsion commutes with homomorphisms of fields.**  For a homomorphism of fields
`σ : F → F'` and an acyclic complex of matrices `M n` over `F` that vanishes above degree `m`,
the complex of the matrices `(M n).map σ` is acyclic, and its torsion in the standard bases, in
any order, is the image under `σ` of the torsion of the complex of the `M n`. -/
theorem acyclicTorsion_matrixComplex_map {F : Type u} {F' : Type v} [Field F] [Field F']
    (σ : F →+* F')
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
    {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (m : ℕ) (hm : ∀ i, m < i → N i = 0)
    (hC : (matrixComplex M hM).Acyclic) :
    (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM)).Acyclic ∧
      acyclicTorsion (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM))
          (matrixBasis _ _ e) =
        σ (acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e)) := by
  have : ∀ i, Module.Finite F ((matrixComplex M hM).X i) := fun i =>
    Module.Finite.of_basis (matrixBasis M hM e i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting (matrixComplex M hM)
    (emptyHomologyBasis (matrixComplex M hM) hC)
  -- the auxiliary sequences of the image complex
  let b' : ∀ i, Fin (r i) →
      (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM)).X i :=
    fun i j => (σ ∘ (b i j : ι i → F) : ι i → F')
  let z' : ∀ i, Fin 0 →
      (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM)).cycles i :=
    fun _ j => j.elim0
  have hjux : ∀ i, juxtaposed (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM))
      b' z' (i + 1) i =
      fun j => (σ ∘ (juxtaposed (matrixComplex M hM) b z (i + 1) i j : ι i → F) : ι i → F') := by
    intro i
    rw [juxtaposed_eq_append, juxtaposed_eq_append]
    funext x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) x
    · rw [Fin.append_left, Fin.append_left]
      refine (matrixComplex_d_apply _ _ i _).trans ?_
      have h2 : boundarySeq (matrixComplex M hM) b (i + 1) i j = (M i).mulVec (b (i + 1) j) :=
        matrixComplex_d_apply M hM i _
      rw [h2]
      funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum,
        map_mul]
      rfl
    · rw [Fin.append_right, Fin.append_right]
  have hbr : ∀ i, bracket (matrixBasis (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM) e i)
      (juxtaposed (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM)) b' z'
        (i + 1) i) =
      σ (bracket (matrixBasis M hM e i) (juxtaposed (matrixComplex M hM) b z (i + 1) i)) := by
    intro i
    rw [hjux]
    exact bracket_matrixBasis_map σ M hM e i _
  have hne : ∀ i, bracket (matrixBasis (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM) e i)
      (juxtaposed (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM)) b' z'
        (i + 1) i) ≠ 0 := by
    intro i
    rw [hbr]
    exact (map_ne_zero σ).2 (hs.bracket_ne_zero (matrixBasis M hM e) i)
  -- the image complex is acyclic: its homology is spanned by the empty family
  have hac : (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM)).Acyclic := by
    apply acyclic_of_subsingleton_homology
    intro i
    have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero
      (matrixBasis (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM) e i) _ (hne i)
    have hspan := span_homologyπ_of_adapted (b := b') (z := z') hs.1
      (fun i => (hbasis i).1) (fun i => (hbasis i).2) i
    have hbot : Submodule.span F' (Set.range fun j : Fin 0 =>
        ((matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM)).homologyπ i).hom
          (z' i j)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot] at hspan
    exact ⟨fun x y => by
      have hx := hspan (Submodule.mem_top : x ∈ ⊤)
      have hy := hspan (Submodule.mem_top : y ∈ ⊤)
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]⟩
  refine ⟨hac, ?_⟩
  have hs' : IsSplitting (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM))
      (emptyHomologyBasis _ hac) b' z' :=
    isSplitting_of_bracket_ne_zero
      (matrixBasis (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM) e) _ b' z' hs.1 hne
  rw [acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hac),
    acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC), torsion_eq_prod hs' _ m hm,
    torsion_eq_prod hs _ m hm, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hbr, map_zpow₀]

/-- If the image of a complex of matrices under a homomorphism of fields is acyclic, then so is
the complex. -/
theorem acyclic_matrixComplex_of_map {F : Type u} {F' : Type v} [Field F] [Field F']
    (σ : F →+* F') {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
    (hC : (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM)).Acyclic) :
    (matrixComplex M hM).Acyclic := by
  let _ : Algebra F F' := σ.toAlgebra
  obtain ⟨r, hr⟩ := (Algebra.linearMap F F').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 σ.injective)
  have hr' : ∀ a b, r (σ a * b) = a * r b := fun a b => by
    rw [← RingHom.algebraMap_toAlgebra σ, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hr1 : ∀ a, r (σ a) = a := fun a => LinearMap.congr_fun hr a
  -- a preimage over `F'` of the image of a vector gives a preimage of the vector
  have hback : ∀ i (x : ι i → F) (w : ι (i + 1) → F'), ((M i).map σ).mulVec w = σ ∘ x →
      (M i).mulVec (r ∘ w) = x := by
    intro i x w hw
    funext a
    have h := congrArg r (congrFun hw a)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum, hr',
      hr1] at h
    exact h
  have hsub := subsingleton_homology_of_acyclic _ hC
  apply acyclic_of_subsingleton_homology
  intro i
  have hzero : ∀ ξ : (matrixComplex M hM).homology i, ξ = 0 := by
    intro ξ
    obtain ⟨y, rfl⟩ := homologyπ_surjective (matrixComplex M hM) i ξ
    rw [homologyπ_eq_zero_iff]
    set x : ι i → F := ((matrixComplex M hM).iCycles i).hom y with hx
    have hcycle : ∃ z, ((matrixComplex (fun n => (M n).map σ)
        (map_mul_map_eq_zero σ hM)).iCycles i).hom z = σ ∘ x := by
      cases i with
      | zero => exact exists_cycle_zero _ _
      | succ j =>
        refine exists_cycle_of_d_eq_zero _ j _ ?_
        have h0 : (M j).mulVec x = 0 :=
          (matrixComplex_d_apply M hM j x).symm.trans (d_iCycles_apply _ (j + 1) j y)
        refine (matrixComplex_d_apply _ _ j _).trans ?_
        funext a
        exact (RingHom.map_mulVec σ (M j) x a).symm.trans
          ((congrArg σ (congrFun h0 a)).trans (map_zero σ))
    obtain ⟨z, hz⟩ := hcycle
    obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff _ i z).1 ((hsub i).elim _ _)
    exact ⟨r ∘ w, (matrixComplex_d_apply M hM i _).trans
      (hback i x w ((matrixComplex_d_apply _ _ i w).symm.trans (hw.trans hz)))⟩
  exact ⟨fun ξ η => (hzero ξ).trans (hzero η).symm⟩

/-- **The torsion commutes with homomorphisms of fields**, for every complex of matrices: both
torsions vanish when the complex is not acyclic. -/
theorem acyclicTorsion_matrixComplex_map' {F : Type u} {F' : Type v} [Field F] [Field F']
    (σ : F →+* F') {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
    {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    acyclicTorsion (matrixComplex (fun n => (M n).map σ) (map_mul_map_eq_zero σ hM))
        (matrixBasis _ _ e) =
      σ (acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e)) := by
  by_cases hC : (matrixComplex M hM).Acyclic
  · exact (acyclicTorsion_matrixComplex_map σ M hM e m hm hC).2
  · rw [acyclicTorsion_of_not_acyclic _ hC, map_zero,
      acyclicTorsion_of_not_acyclic _ fun h => hC (acyclic_matrixComplex_of_map σ M hM h)]

end Torsion
