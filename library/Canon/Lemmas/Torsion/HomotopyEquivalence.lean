/-
The torsion with based homology along a chain map with acyclic mapping cone.
-/
import Canon.Lemmas.Torsion.MappingCone
import Canon.Lemmas.Torsion.Expansion

/-!
# The torsion with based homology along a chain map with acyclic cone

Let `φ : C' → C` be a chain map of complexes of matrices over a field whose mapping cone is
acyclic. Then `φ` is bijective on the homology, and for bases `h'` of the homology of `C'` and
their images `h` in the homology of `C`

`τ(C, h) = ± τ(cone φ) τ(C', h')`.

For acyclic complexes this is `Torsion.exists_acyclicTorsion_coneMatrix_eq`.

* `Torsion.matrixChainMap`: the chain map given by matrices that commute with the differentials.
* `Torsion.bijective_homologyMap_of_acyclic_cone`: it is bijective on the homology if its cone
  is acyclic.
* `Torsion.exists_torsion_eq_acyclicTorsion_coneMatrix_mul`: the formula.
-/

open CategoryTheory

namespace Torsion

universe u v

/-- Scaling a middle block of `q` vectors by `ε` multiplies the determinant by `ε ^ q`. -/
theorem bracket_append_smul_append {F : Type u} [Field F] {V : Type v} [AddCommGroup V]
    [Module F V] {n p q r : ℕ} (c : Module.Basis (Fin n) F V) (x : Fin p → V) (y : Fin q → V)
    (z : Fin r → V) (ε : F) :
    bracket c (Fin.append (Fin.append x fun j => ε • y j) z) =
      ε ^ q * bracket c (Fin.append (Fin.append x y) z) := by
  unfold bracket
  by_cases h : n = p + q + r
  · subst h
    rw [dif_pos rfl, dif_pos rfl]
    have hfun : Fin.append (Fin.append x fun j => ε • y j) z = fun i =>
        Fin.append (Fin.append (fun _ : Fin p => (1 : F)) fun _ : Fin q => ε)
          (fun _ : Fin r => (1 : F)) i • Fin.append (Fin.append x y) z i := by
      funext i
      induction i using Fin.addCases with
      | left i => induction i using Fin.addCases <;> simp
      | right i => simp
    simp only [Fin.cast_refl, Function.comp_id]
    rw [hfun, AlternatingMap.map_smul_univ, Fin.prod_univ_add, Fin.prod_univ_add]
    simp
  · rw [dif_neg h, dif_neg h, mul_zero]

/-- Determinants in the standard bases of a space of juxtaposed coordinates, for four blocks of
vectors of which the first and the third lie in the first summand. -/
theorem bracket_basisFun_four_blocks {F : Type u} [Field F] {a b : ℕ}
    (A' B' : List (Fin a → F)) (L₁ L₂ : List (Fin (a + b) → F))
    (hlen : A'.length + B'.length = a) :
    bracket ((Pi.basisFun F (Fin (a + b))).reindex (Equiv.refl _))
        (A'.map (appendLeft a b) ++ (L₁ ++ (B'.map (appendLeft a b) ++ L₂))).get =
      (-1) ^ (L₁.length * B'.length) *
        (bracket ((Pi.basisFun F (Fin a)).reindex (Equiv.refl _)) (A' ++ B').get *
          bracket ((Pi.basisFun F (Fin b)).reindex (Equiv.refl _))
            (L₁.map (LinearMap.funLeft F F (Fin.natAdd a)) ++
              L₂.map (LinearMap.funLeft F F (Fin.natAdd a))).get) := by
  have hgv : ∀ (x : Fin a → F) (y : Fin b → F),
      LinearMap.funLeft F F (Fin.natAdd a) (Fin.append x y) = y :=
    fun x y => funext fun j => Fin.append_right x y j
  refine bracket_four_blocks_of_exact _ _ (fun x y h => (append_eq_append_iff.1 h).1)
    (fun y => ⟨Fin.append 0 y, hgv 0 y⟩) ?_ _ _ _ (fun j => Pi.single (Fin.natAdd a j) 1)
    (fun j => ?_) ?_ A' B' L₁ L₂ hlen
  · ext v
    obtain ⟨x₁, x₂, rfl⟩ := exists_eq_append (a := a) (b := b) v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, hgv, appendLeft_apply, append_eq_append_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨x₁, rfl, h.symm⟩⟩
  · rw [← append_zero_single, hgv]
    simp
  · have hseq : Fin.append
          (fun j => appendLeft a b ((Pi.basisFun F (Fin a)).reindex (Equiv.refl _) j))
          (fun j => Pi.single (Fin.natAdd a j) (1 : F)) =
        ⇑((Pi.basisFun F (Fin (a + b))).reindex (Equiv.refl _)) := by
      funext p
      induction p using Fin.addCases with
      | left j => simp [appendLeft_apply, append_single_zero]
      | right j => simp
    rw [hseq]
    unfold bracket
    rw [dif_pos rfl]
    exact Module.Basis.det_self _

variable {F : Type u} [Field F] {N N' : ℕ → ℕ}
  (A : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) F) (hA : ∀ i, A i * A (i + 1) = 0)
  (A' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) F) (hA' : ∀ i, A' i * A' (i + 1) = 0)
  (φ : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) F) (hφ : ∀ i, A i * φ (i + 1) = φ i * A' i)

/-- The chain map of complexes of matrices given by matrices that commute with the
differentials. -/
noncomputable def matrixChainMap : matrixComplex A' hA' ⟶ matrixComplex A hA :=
  matrixComplexHom A' hA' A hA (fun i => (φ i).mulVecLin) fun i x => by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hφ i]

/-- The chain map given by matrices multiplies by them. -/
theorem matrixChainMap_f_apply (i : ℕ) (x : Fin (N' i) → F) :
    ((matrixChainMap A hA A' hA' φ hφ).f i).hom x = (φ i).mulVec x :=
  rfl

/-- The coordinates of a cycle of a complex of matrices. -/
noncomputable def cycleVec (i : ℕ) : (matrixComplex A' hA').cycles i →ₗ[F] (Fin (N' i) → F) :=
  ((matrixComplex A' hA').iCycles i).hom

/-- The coordinates of a cycle are killed by the matrix of the shift. -/
theorem shiftMatrix_mulVec_cycleVec (i : ℕ) (y : (matrixComplex A' hA').cycles i) :
    (shiftMatrix A' i).mulVec (cycleVec A' hA' i y) = 0 := by
  cases i with
  | zero => exact funext fun j => j.elim0
  | succ i =>
    exact (matrixComplex_d_apply A' hA' i _).symm.trans
      (d_iCycles_apply (matrixComplex A' hA') (i + 1) i y)

/-- A vector killed by the matrix of the shift is the vector of coordinates of a cycle. -/
theorem exists_cycleVec_eq (i : ℕ) (x : Fin (N' i) → F)
    (hx : (shiftMatrix A' i).mulVec x = 0) : ∃ y, cycleVec A' hA' i y = x := by
  cases i with
  | zero => exact exists_cycle_zero (matrixComplex A' hA') x
  | succ i =>
    exact exists_cycle_of_d_eq_zero (matrixComplex A' hA') i x
      ((matrixComplex_d_apply A' hA' i x).trans hx)

/-- The class of a cycle vanishes exactly when its coordinates are a boundary. -/
theorem homologyπ_eq_zero_iff_cycleVec (i : ℕ) (y : (matrixComplex A' hA').cycles i) :
    ((matrixComplex A' hA').homologyπ i).hom y = 0 ↔
      ∃ w, (A' i).mulVec w = cycleVec A' hA' i y := by
  rw [homologyπ_eq_zero_iff]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, (matrixComplex_d_apply A' hA' i w).symm.trans hw⟩,
    fun ⟨w, hw⟩ => ⟨w, (matrixComplex_d_apply A' hA' i w).trans hw⟩⟩

/-- The coordinates of the image of a cycle. -/
theorem cycleVec_cyclesMap (i : ℕ) (y : (matrixComplex A' hA').cycles i) :
    cycleVec A hA i
        ((HomologicalComplex.cyclesMap (matrixChainMap A hA A' hA' φ hφ) i).hom y) =
      (φ i).mulVec (cycleVec A' hA' i y) :=
  iCycles_cyclesMap_apply (matrixChainMap A hA A' hA' φ hφ) i y

/-- **A chain map with acyclic cone is bijective on the homology.** -/
theorem bijective_homologyMap_of_acyclic_cone
    (hcone : (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)).Acyclic)
    (i : ℕ) : Function.Bijective
      (HomologicalComplex.homologyMap (matrixChainMap A hA A' hA' φ hφ) i).hom := by
  rw [acyclic_matrixComplex_iff_forall_exists] at hcone
  obtain ⟨c0, c1⟩ := hcone
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨y, rfl⟩ := homologyπ_surjective (matrixComplex A' hA') i ξ
    rw [← homologyπ_cyclesMap_apply, homologyπ_eq_zero_iff_cycleVec] at hξ
    obtain ⟨w, hw⟩ := hξ
    rw [cycleVec_cyclesMap] at hw
    have hv : (coneMatrix A A' φ i).mulVec
        (Fin.append (-((-1 : F) ^ i • w)) (cycleVec A' hA' i y)) = 0 := by
      rw [coneMatrix_mulVec_append, shiftMatrix_mulVec_cycleVec, Matrix.mulVec_neg,
        Matrix.mulVec_smul, hw, neg_add_cancel, append_zero_zero]
    obtain ⟨u, hu⟩ := c1 i _ hv
    obtain ⟨s, t, rfl⟩ := exists_eq_append u
    rw [coneMatrix_mulVec_append, append_eq_append_iff] at hu
    exact (homologyπ_eq_zero_iff_cycleVec A' hA' i y).2 ⟨t, hu.2⟩
  · obtain ⟨x, rfl⟩ := homologyπ_surjective (matrixComplex A hA) i ξ
    have hxy : ∃ y w, (A i).mulVec w + (φ i).mulVec (cycleVec A' hA' i y) = cycleVec A hA i x := by
      cases i with
      | zero =>
        obtain ⟨u, hu⟩ := c0 (Fin.append (cycleVec A hA 0 x) fun j => j.elim0)
        obtain ⟨w, t, rfl⟩ := exists_eq_append u
        rw [coneMatrix_mulVec_append, append_eq_append_iff, pow_zero, one_smul] at hu
        obtain ⟨y, hy⟩ := exists_cycleVec_eq A' hA' 0 t (funext fun j => j.elim0)
        exact ⟨y, w, by rw [hy]; exact hu.1⟩
      | succ i =>
        have hv : (coneMatrix A A' φ i).mulVec (Fin.append (cycleVec A hA (i + 1) x) 0) = 0 := by
          rw [coneMatrix_mulVec_append, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero,
            add_zero, show (A i).mulVec (cycleVec A hA (i + 1) x) = 0 from
              shiftMatrix_mulVec_cycleVec A hA (i + 1) x, append_zero_zero]
        obtain ⟨u, hu⟩ := c1 i _ hv
        obtain ⟨w, t, rfl⟩ := exists_eq_append u
        rw [coneMatrix_mulVec_append, append_eq_append_iff] at hu
        obtain ⟨y, hy⟩ := exists_cycleVec_eq A' hA' (i + 1) ((-1 : F) ^ (i + 1) • t)
          (by rw [Matrix.mulVec_smul, hu.2, smul_zero])
        exact ⟨y, w, by rw [hy, Matrix.mulVec_smul]; exact hu.1⟩
    obtain ⟨y, w, hyw⟩ := hxy
    refine ⟨((matrixComplex A' hA').homologyπ i).hom y, ?_⟩
    rw [← homologyπ_cyclesMap_apply, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff_cycleVec,
      map_sub, cycleVec_cyclesMap, ← hyw]
    exact ⟨-w, by rw [Matrix.mulVec_neg]; abel⟩

/-- The second coordinates of the auxiliary vectors of a cone: in degree `i + 1` the cycles of
degree `i` and the auxiliary vectors of degree `i` of the source. -/
noncomputable def coneAuxSnd {k r' : ℕ → ℕ} (b' : ∀ i, Fin (r' i) → Fin (N' i) → F)
    (z' : ∀ i, Fin (k i) → (matrixComplex A' hA').cycles i) :
    ∀ i, Fin (shiftRank (fun i => k i + r' i) i) → Fin (shiftRank N' i) → F
  | 0 => Fin.elim0
  | i + 1 => Fin.append (fun j => cycleVec A' hA' i (z' i j)) (b' i)

/-- The auxiliary vectors of a cone made from auxiliary choices of its target and its source. -/
noncomputable def coneAux {k r r' : ℕ → ℕ} (b : ∀ i, Fin (r i) → Fin (N i) → F)
    (b' : ∀ i, Fin (r' i) → Fin (N' i) → F)
    (z' : ∀ i, Fin (k i) → (matrixComplex A' hA').cycles i) (i : ℕ) :
    Fin (r i + shiftRank (fun i => k i + r' i) i) → Fin (N i + shiftRank N' i) → F :=
  Fin.append (fun j => Fin.append (b i j) 0)
    (fun j => Fin.append 0 (coneAuxSnd A' hA' b' z' i j))

/-- The determinant of the auxiliary vectors of a cone in one degree: up to the sign, the
product of those of the target in this degree and of the source in the degree below. -/
theorem exists_bracket_juxtaposed_coneAux {k r r' : ℕ → ℕ} (hr' : r' 0 = 0)
    (b : ∀ i, Fin (r i) → Fin (N i) → F)
    (b' : ∀ i, Fin (r' i) → Fin (N' i) → F)
    (z' : ∀ i, Fin (k i) → (matrixComplex A' hA').cycles i)
    (e : ∀ i, Fin 0 →
        (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)).cycles i)
    (hn : ∀ i, N i = r (i + 1) + k i + r i) (i : ℕ) :
    ∃ ν : ℕ,
      bracket (matrixBasis (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)
          (fun _ => Equiv.refl _) i)
        (juxtaposed (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
          (coneAux A' hA' b b' z') e (i + 1) i) =
      (-1) ^ ν * (bracket (matrixBasis A hA (fun _ => Equiv.refl _) i)
          (juxtaposed (matrixComplex A hA) b (fun i j =>
            (HomologicalComplex.cyclesMap (matrixChainMap A hA A' hA' φ hφ) i).hom (z' i j))
            (i + 1) i) *
        match i with
        | 0 => 1
        | l + 1 => bracket (matrixBasis A' hA' (fun _ => Equiv.refl _) l)
            (juxtaposed (matrixComplex A' hA') b' z' (l + 1) l)) := by
  set ε : F := (-1) ^ i
  let f : (Fin (N i) → F) →ₗ[F] (Fin (N i + shiftRank N' i) → F) := appendLeft (N i) _
  let g : (Fin (N i + shiftRank N' i) → F) →ₗ[F] (Fin (shiftRank N' i) → F) :=
    LinearMap.funLeft F F (Fin.natAdd (N i))
  have hgv : ∀ x y, g (Fin.append x y) = y := fun x y => funext fun j => Fin.append_right x y j
  let Db : List (Fin (N i) → F) := List.ofFn fun j => (A i).mulVec (b (i + 1) j)
  let Z : List (Fin (N i) → F) :=
    List.ofFn fun j => ε • (φ i).mulVec (cycleVec A' hA' i (z' i j))
  let L₁ : List (Fin (N i + shiftRank N' i) → F) := List.ofFn fun j =>
    Fin.append (ε • (φ i).mulVec (b' i j)) ((shiftMatrix A' i).mulVec (b' i j))
  let L₂ : List (Fin (N i + shiftRank N' i) → F) :=
    List.ofFn fun j => Fin.append 0 (coneAuxSnd A' hA' b' z' i j)
  have hJ : List.ofFn (juxtaposed (matrixComplex (coneMatrix A A' φ)
      (coneMatrix_mul A A' φ hA hA' hφ)) (coneAux A' hA' b b' z') e (i + 1) i) =
      (Db ++ Z).map f ++ (L₁ ++ ((List.ofFn (b i)).map f ++ L₂)) := by
    have hbd : boundarySeq (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
        (coneAux A' hA' b b' z') (i + 1) i =
        Fin.append (fun j => f ((A i).mulVec (b (i + 1) j)))
          (Fin.append
            (fun j => f (ε • (φ i).mulVec (cycleVec A' hA' i (z' i j))))
            (fun j => Fin.append (ε • (φ i).mulVec (b' i j))
              ((shiftMatrix A' i).mulVec (b' i j)))) := by
      funext j
      refine (matrixComplex_d_apply _ _ i _).trans ?_
      induction j using Fin.addCases with
      | left j =>
        simp only [coneAux, Fin.append_left]
        rw [coneMatrix_mulVec_append, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, add_zero]
        rfl
      | right j =>
        simp only [coneAux, Fin.append_right]
        rw [coneMatrix_mulVec_append, Matrix.mulVec_zero, zero_add]
        change Fin.append (ε • (φ i).mulVec
            (Fin.append (fun j => cycleVec A' hA' i (z' i j)) (b' i) j))
          ((shiftMatrix A' i).mulVec
            (Fin.append (fun j => cycleVec A' hA' i (z' i j)) (b' i) j)) = _
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.append_left, f, appendLeft_apply]
          exact congrArg _ (shiftMatrix_mulVec_cycleVec A' hA' i _)
        | right j => simp only [Fin.append_right]
    have hju : juxtaposed (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
          (coneAux A' hA' b b' z') e (i + 1) i =
        Fin.append (Fin.append
          (Fin.append (fun j => f ((A i).mulVec (b (i + 1) j)))
            (Fin.append (fun j => f (ε • (φ i).mulVec (cycleVec A' hA' i (z' i j))))
              (fun j => Fin.append (ε • (φ i).mulVec (b' i j))
                ((shiftMatrix A' i).mulVec (b' i j)))))
          (Fin.elim0 : Fin 0 → Fin (N i + shiftRank N' i) → F)) (coneAux A' hA' b b' z' i) := by
      unfold juxtaposed
      rw [hbd]
      congr 2
      exact funext fun j => j.elim0
    rw [hju]
    simp only [coneAux]
    repeat erw [List.ofFn_fin_append]
    erw [List.ofFn_zero, List.append_nil]
    simp [Db, Z, L₁, L₂, f, List.map_ofFn, Function.comp_def, appendLeft_apply]
    rfl
  have hlen : (Db ++ Z).length + (List.ofFn (b i)).length = N i := by simp [Db, Z, hn i]
  refine ⟨L₁.length * (List.ofFn (b i)).length + i * k i, ?_⟩
  refine (bracket_eq_bracket_ofFn _ _).trans ((congrArg (fun L => bracket _ L.get) hJ).trans
    ((bracket_basisFun_four_blocks (Db ++ Z) (List.ofFn (b i)) L₁ L₂ hlen).trans ?_))
  rw [pow_add, mul_assoc]
  congr 1
  rw [← mul_assoc]
  congr 1
  · have hl : (Db ++ Z) ++ List.ofFn (b i) = List.ofFn (Fin.append (Fin.append
        (fun j => (A i).mulVec (b (i + 1) j))
        (fun j => ε • (φ i).mulVec (cycleVec A' hA' i (z' i j)))) (b i)) := by
      simp [List.ofFn_fin_append, Db, Z]
    have hju : juxtaposed (matrixComplex A hA) b (fun i j =>
          (HomologicalComplex.cyclesMap (matrixChainMap A hA A' hA' φ hφ) i).hom (z' i j))
          (i + 1) i =
        Fin.append (Fin.append (fun j => (A i).mulVec (b (i + 1) j))
          (fun j => (φ i).mulVec (cycleVec A' hA' i (z' i j)))) (b i) := by
      unfold juxtaposed
      congr 2
      · exact funext fun j => matrixComplex_d_apply A hA i _
      · funext j
        exact cycleVec_cyclesMap A hA A' hA' φ hφ i (z' i j)
    rw [hl, ← bracket_eq_bracket_ofFn, hju, bracket_append_smul_append, ← pow_mul]
    rfl
  · cases i with
    | zero =>
      have h1 : L₁.map g ++ L₂.map g = [] :=
        List.eq_nil_of_length_eq_zero (by simp [L₁, L₂, shiftRank, hr'])
      rw [h1]
      unfold bracket
      rw [dif_pos (by simp [shiftRank]), Module.Basis.det_apply]
      exact Matrix.det_isEmpty
    | succ l =>
      have h1 : L₁.map g ++ L₂.map g =
          List.ofFn (juxtaposed (matrixComplex A' hA') b' z' (l + 1) l) := by
        have h2 : boundarySeq (matrixComplex A' hA') b' (l + 1) l =
            fun j => (A' l).mulVec (b' (l + 1) j) :=
          funext fun j => matrixComplex_d_apply A' hA' l _
        unfold juxtaposed
        rw [h2]
        simp [L₁, L₂, List.map_ofFn, Function.comp_def, hgv, coneAuxSnd, shiftMatrix,
          List.ofFn_fin_append]
        repeat erw [List.ofFn_fin_append]
        simp [cycleVec]
        rfl
      rw [h1]
      exact (bracket_eq_bracket_ofFn _ _).symm

/-- **The torsion along a chain map with acyclic cone.**  Let `φ : C' → C` be a chain map of
complexes of matrices over a field that vanish above degree `m`, with acyclic mapping cone. It
carries a basis `h'` of the homology of `C'` to a basis `h` of the homology of `C`, and
`τ(C, h) = ± τ(cone φ) τ(C', h')`. -/
theorem exists_torsion_eq_acyclicTorsion_coneMatrix_mul
    (hcone : (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)).Acyclic)
    {k : ℕ → ℕ} (h' : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex A' hA').homology i))
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) :
    ∃ h : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex A hA).homology i),
      (∀ i j, h i j =
        (HomologicalComplex.homologyMap (matrixChainMap A hA A' hA' φ hφ) i).hom (h' i j)) ∧
      ∃ ν : ℕ, torsion (matrixComplex A hA) (matrixBasis A hA fun _ => Equiv.refl _) h =
        (-1) ^ ν * (acyclicTorsion
            (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
            (matrixBasis _ _ fun _ => Equiv.refl _) *
          torsion (matrixComplex A' hA') (matrixBasis A' hA' fun _ => Equiv.refl _) h') := by
  have hbij := bijective_homologyMap_of_acyclic_cone A hA A' hA' φ hφ hcone
  let h : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex A hA).homology i) := fun i =>
    (h' i).map (LinearEquiv.ofBijective _ (hbij i))
  refine ⟨h, fun i j => rfl, ?_⟩
  have : ∀ i, Module.Finite F ((matrixComplex A hA).X i) := fun i =>
    Module.Finite.of_basis (matrixBasis A hA (fun _ => Equiv.refl _) i)
  have : ∀ i, Module.Finite F ((matrixComplex A' hA').X i) := fun i =>
    Module.Finite.of_basis (matrixBasis A' hA' (fun _ => Equiv.refl _) i)
  obtain ⟨r, b, z₀, hs₀⟩ := exists_isSplitting (matrixComplex A hA) h
  obtain ⟨r', b', z', hs'⟩ := exists_isSplitting (matrixComplex A' hA') h'
  let z : ∀ i, Fin (k i) → (matrixComplex A hA).cycles i := fun i j =>
    (HomologicalComplex.cyclesMap (matrixChainMap A hA A' hA' φ hφ) i).hom (z' i j)
  have hs : IsSplitting (matrixComplex A hA) h b z :=
    ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, fun i j => by
      rw [homologyπ_cyclesMap_apply, hs'.2.2.2 i j]
      rfl⟩
  have hn : ∀ i, N i = r (i + 1) + k i + r i :=
    hs.card_eq (matrixBasis A hA fun _ => Equiv.refl _)
  choose ν hν using exists_bracket_juxtaposed_coneAux A hA A' hA' φ hφ hs'.1 b b' z'
    (fun i => Fin.elim0) hn
  have hne : ∀ i, bracket (matrixBasis (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)
      (fun _ => Equiv.refl _) i) (juxtaposed (matrixComplex (coneMatrix A A' φ)
        (coneMatrix_mul A A' φ hA hA' hφ)) (coneAux A' hA' b b' z')
        (fun i => Fin.elim0) (i + 1) i) ≠ 0 := by
    intro i
    rw [hν i]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (mul_ne_zero (hs.bracket_ne_zero _ i) ?_)
    cases i with
    | zero => exact one_ne_zero
    | succ l => exact hs'.bracket_ne_zero _ l
  have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero _ _ (hne i)
  have hsc : IsSplitting (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
      (emptyHomologyBasis _ hcone) (r := fun i => r i + shiftRank (fun i => k i + r' i) i)
      (coneAux A' hA' b b' z') (fun i => Fin.elim0) :=
    ⟨by simp [shiftRank, hs.1],
      linearIndependent_boundary_of_adapted
        (C := matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
        (b := coneAux A' hA' b b' z') (z := fun i => Fin.elim0) fun i => (hbasis i).1,
      range_d_le_span_of_adapted
        (C := matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
        (b := coneAux A' hA' b b' z') (z := fun i => Fin.elim0) fun i => (hbasis i).2,
      fun i j => j.elim0⟩
  have hmc : ∀ i, m + 1 < i → N i + shiftRank N' i = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have h1 := hm (i + 1) (by omega)
      have h2 := hm' i (by omega)
      show N (i + 1) + N' i = 0
      omega
  refine ⟨∑ i ∈ Finset.range (m + 1 + 1), ν i, ?_⟩
  rw [acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hcone), torsion_eq_prod hsc _ (m + 1) hmc,
    torsion_eq_prod hs _ (m + 1) (fun i hi => hm i (by omega)), torsion_eq_prod hs' _ m hm']
  simp only [hν, mul_zpow, neg_one_pow_zpow_neg_one_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsnd : (∏ i ∈ Finset.range (m + 1 + 1), (match i with
        | 0 => (1 : F)
        | l + 1 => bracket (matrixBasis A' hA' (fun _ => Equiv.refl _) l)
            (juxtaposed (matrixComplex A' hA') b' z' (l + 1) l)) ^ ((-1 : ℤ) ^ (i + 1))) =
      (∏ l ∈ Finset.range (m + 1), bracket (matrixBasis A' hA' (fun _ => Equiv.refl _) l)
        (juxtaposed (matrixComplex A' hA') b' z' (l + 1) l) ^ ((-1 : ℤ) ^ (l + 1)))⁻¹ := by
    rw [Finset.prod_range_succ', one_zpow, mul_one, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [pow_succ (-1 : ℤ) (l + 1), mul_neg_one, zpow_neg]
  rw [hsnd]
  have hT : ∏ l ∈ Finset.range (m + 1), bracket (matrixBasis A' hA' (fun _ => Equiv.refl _) l)
      (juxtaposed (matrixComplex A' hA') b' z' (l + 1) l) ^ ((-1 : ℤ) ^ (l + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hs'.bracket_ne_zero _ l)
  generalize ∏ l ∈ Finset.range (m + 1), bracket (matrixBasis A' hA' (fun _ => Equiv.refl _) l)
      (juxtaposed (matrixComplex A' hA') b' z' (l + 1) l) ^ ((-1 : ℤ) ^ (l + 1)) = T at hT ⊢
  have hsq : ((-1 : F) ^ ∑ i ∈ Finset.range (m + 1 + 1), ν i) *
      (-1 : F) ^ ∑ i ∈ Finset.range (m + 1 + 1), ν i = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [mul_assoc ((-1 : F) ^ _) _ T, mul_assoc _ T⁻¹ T, inv_mul_cancel₀ hT, mul_one, ← mul_assoc,
    hsq, one_mul]

/-- **The torsion under an isomorphism of based complexes**: a chain map that carries the bases
of the chain spaces to the bases of the chain spaces carries every basis of the homology to a
basis of the homology with the same torsion. -/
theorem exists_torsion_eq_of_map_basis {C C' : ChainComplex (ModuleCat.{v} F) ℕ} (f : C ⟶ C')
    {n k : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (c' : ∀ i, Module.Basis (Fin (n i)) F (C'.X i)) (hf : ∀ i j, (f.f i).hom (c i j) = c' i j)
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    ∃ h' : ∀ i, Module.Basis (Fin (k i)) F (C'.homology i),
      (∀ i j, h' i j = (HomologicalComplex.homologyMap f i).hom (h i j)) ∧
        torsion C' c' h' = torsion C c h := by
  let s : ∀ i, Fin 0 → C'.X i := fun i => Fin.elim0
  have hdet : ∀ i, bracket (c' i) (expansionSeq f c s i) = 1 := by
    intro i
    have hseq : expansionSeq f c s i ∘ Fin.cast (by simp : n i = n i + (0 + 0)) = c' i := by
      funext j
      have hj : Fin.cast (by simp : n i = n i + (0 + 0)) j = Fin.castAdd (0 + 0) j := Fin.ext rfl
      simp only [Function.comp_apply, hj, expansionSeq, Fin.append_left, hf]
    unfold bracket
    rw [dif_pos (by simp), hseq]
    exact Module.Basis.det_self _
  have hne : ∀ i, bracket (c' i) (expansionSeq f c s i) ≠ 0 := fun i => by
    rw [hdet i]; exact one_ne_zero
  obtain ⟨h', hh⟩ := exists_basis_homologyMap_of_expansion f c c' s rfl hne h
  obtain ⟨r, -, -, hτ⟩ := torsion_eq_mul_of_expansion f c c' s rfl (fun _ => 1)
    (fun _ => one_ne_zero) hdet h h' hh m hm
  refine ⟨h', hh, ?_⟩
  simpa using hτ

end Torsion
