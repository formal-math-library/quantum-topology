/-
The torsion with bases of the homology, through cones.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Composition

/-!
# Torsion with based homology and cones

A based complex with based homology has, up to sign, the torsion of the cone of the map from a
complex with zero differentials given by cycles representing the basis of the homology
(`exists_matTorsion_cycleCone_eq`).  Hence a chain map that carries one basis of the homology to
another, up to signs, changes the torsion by the torsion of its cone, up to sign
(`exists_torsion_eq_matTorsion_coneMat_mul`).
-/

open Matrix CategoryTheory

namespace SpineCalculus.Torsion

open _root_.Torsion (matrixComplex matrixBasis shiftRank bracket juxtaposed boundarySeq
  IsSplitting)

variable {F : Type} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

/-- The order of the standard basis of the shift of complexes of coordinate spaces `F ^ (k n)`. -/
def shiftOrder (k : ℕ → ℕ) : ∀ n, shiftIdx (fun n => Fin (k n)) n ≃ Fin (shiftRank k n)
  | 0 => Equiv.equivOfIsEmpty Empty (Fin 0)
  | n + 1 => Equiv.refl (Fin (k n))

section CycleCone

variable {M : ∀ n, Matrix (ι n) (ι (n + 1)) F} {hM : ∀ n, M n * M (n + 1) = 0} {k : ℕ → ℕ}

/-- The matrices whose columns are the cycles `(-1)^n z`. -/
noncomputable def cycleMat (z : ∀ n, Fin (k n) → (matrixComplex M hM).cycles n) (n : ℕ) :
    Matrix (ι n) (Fin (k n)) F :=
  (-1 : F) ^ n • Matrix.of fun p q =>
    (((matrixComplex M hM).iCycles n).hom (z n q) : ι n → F) p

omit [∀ n, DecidableEq (ι n)] in
/-- The cone of the map given by cycles is a complex. -/
theorem cycleCone_mul_eq_zero (z : ∀ n, Fin (k n) → (matrixComplex M hM).cycles n) (n : ℕ) :
    coneMat M (fun _ => 0) (cycleMat z) n * coneMat M (fun _ => 0) (cycleMat z) (n + 1) = 0 := by
  refine coneMat_mul_eq_zero M _ _ hM
    (fun i => Matrix.zero_mul (0 : Matrix (Fin (k (i + 1))) (Fin (k (i + 1 + 1))) F))
        (fun i => ?_) n
  rw [Matrix.mul_zero, cycleMat, Matrix.mul_smul]
  refine smul_eq_zero_of_right _ ?_
  ext p q
  rw [mul_apply]
  exact congrFun ((_root_.Torsion.matrixComplex_d_apply M hM i _).symm.trans
    (_root_.Torsion.d_iCycles_apply (matrixComplex M hM) (i + 1) i (z (i + 1) q))) p

omit [∀ n, DecidableEq (ι n)] in
/-- The differential of the cone of the cycles on a vector of the target. -/
theorem cycleCone_mulVec_inl (z : ∀ n, Fin (k n) → (matrixComplex M hM).cycles n) (n : ℕ)
    (x : ι (n + 1) → F) :
    coneMat M (fun _ => 0) (cycleMat z) n *ᵥ
        blockInl F (ι (n + 1)) (shiftIdx (fun n => Fin (k n)) (n + 1)) x =
      blockInl F (ι n) (shiftIdx (fun n => Fin (k n)) n) (M n *ᵥ x) := by
  unfold coneMat
  rw [blockInl_apply, blockInl_apply, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    mulVec_zero, mulVec_zero, zero_mulVec, add_zero, add_zero]

/-- The differential of the cone of the cycles on a basis vector of the source. -/
theorem cycleCone_mulVec_inr (z : ∀ n, Fin (k n) → (matrixComplex M hM).cycles n) (n : ℕ)
    (q : Fin (k n)) :
    coneMat M (fun _ => 0) (cycleMat z) n *ᵥ
        (Pi.single (Sum.inr q) (1 : F) : ι (n + 1) ⊕ Fin (k n) → F) =
      blockInl F (ι n) (shiftIdx (fun n => Fin (k n)) n)
        (((matrixComplex M hM).iCycles n).hom (z n q)) := by
  refine (mulVec_single_one _ _).trans ?_
  have hsq : (-1 : F) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  cases n with
  | zero =>
    funext p
    rcases p with p | p
    · show ((-1 : F) ^ 0 • cycleMat z 0) p q = _
      simp [cycleMat]
      rfl
    · exact (p : Empty).elim
  | succ n =>
    funext p
    rcases p with p | p
    · show ((-1 : F) ^ (n + 1) • ((-1 : F) ^ (n + 1) • Matrix.of fun p q =>
        (((matrixComplex M hM).iCycles (n + 1)).hom (z (n + 1) q) : ι (n + 1) → F) p)) p q = _
      rw [smul_smul, hsq, one_smul]
      rfl
    · rfl

/-- **Based homology as a cone.**  Up to sign, the torsion of a based complex with based
homology is that of the cone of the cycles representing the basis of the homology. -/
theorem exists_matTorsion_cycleCone_eq {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n))
    (h : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M hM).homology i))
    (z : ∀ i, Fin (k i) → (matrixComplex M hM).cycles i)
    (hz : ∀ i j, ((matrixComplex M hM).homologyπ i).hom (z i j) = h i j) {m : ℕ}
    (hι : ∀ i, m < i → IsEmpty (ι i)) :
    ∃ s : ℤˣ, matTorsion (coneMat M (fun _ => 0) (cycleMat z)) =
      ((s : ℤ) : F) * _root_.Torsion.torsion (matrixComplex M hM) (matrixBasis M hM e) h := by
  have hN : ∀ i, m < i → N i = 0 := fun i hi => by
    rw [← Fintype.card_fin (N i), ← Fintype.card_congr (e i)]
    exact card_eq_zero_of_isEmpty hι i hi
  have hfin : ∀ i, Module.Finite F ((matrixComplex M hM).X i) := fun i =>
    Module.Finite.of_basis (matrixBasis M hM e i)
  obtain ⟨r, b, z₀, hs₀⟩ := _root_.Torsion.exists_isSplitting (matrixComplex M hM) h
  have hs : IsSplitting (matrixComplex M hM) h b z := ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, hz⟩
  have hk : ∀ i, m < i → k i = 0 := fun i hi => by
    have h1 := hN i hi
    have h2 := hs.card_eq (matrixBasis M hM e) i
    omega
  have hK : ∀ i, m < i → IsEmpty (Fin (k i)) := fun i hi => by
    rw [hk i hi]
    infer_instance
  let E : ∀ n, ι n ⊕ shiftIdx (fun n => Fin (k n)) n ≃ Fin (N n + shiftRank k n) := fun n =>
    (Equiv.sumCongr (e n) (shiftOrder k n)).trans finSumFinEquiv
  obtain ⟨s, hsE⟩ := exists_acyclicTorsion_eq_mul_matTorsion (F := F) E
    (isEmpty_sum_shiftIdx hι hK)
  refine ⟨s, ?_⟩
  -- the auxiliary choices of the cone
  let Cz := matrixComplex (coneMat M (fun _ => 0) (cycleMat z)) (cycleCone_mul_eq_zero z)
  let c := matrixBasis (coneMat M (fun _ => 0) (cycleMat z)) (cycleCone_mul_eq_zero z) E
  let ez : ∀ n, Fin (shiftRank k n) → Cz.X n := fun n q =>
    (Pi.single (Sum.inr ((shiftOrder k n).symm q)) (1 : F) :
      ι n ⊕ shiftIdx (fun n => Fin (k n)) n → F)
  let inl : ∀ n, (matrixComplex M hM).X n →ₗ[F] Cz.X n := fun n =>
    blockInl F (ι n) (shiftIdx (fun n => Fin (k n)) n)
  let b' : ∀ n, Fin (r n + shiftRank k n) → Cz.X n := fun n =>
    Fin.append (fun j => inl n (b n j)) (ez n)
  have hbd : ∀ i, boundarySeq Cz b' (i + 1) i =
      Fin.append (fun j => inl i (boundarySeq (matrixComplex M hM) b (i + 1) i j))
        (fun q => inl i (((matrixComplex M hM).iCycles i).hom (z i q))) := by
    intro i
    funext p
    refine (_root_.Torsion.matrixComplex_d_apply _ (cycleCone_mul_eq_zero z) i _).trans ?_
    induction p using Fin.addCases with
    | left j =>
      refine Eq.trans ?_ (Fin.append_left _ _ j).symm
      exact (congrArg (coneMat M (fun _ => 0) (cycleMat z) i *ᵥ ·)
        (Fin.append_left _ _ j)).trans ((cycleCone_mulVec_inl z i _).trans (congrArg (inl i)
        (_root_.Torsion.matrixComplex_d_apply M hM i (b (i + 1) j)).symm))
    | right q =>
      refine Eq.trans ?_ (Fin.append_right _ _ q).symm
      exact (congrArg (coneMat M (fun _ => 0) (cycleMat z) i *ᵥ ·)
        (Fin.append_right _ _ q)).trans (cycleCone_mulVec_inr z i q)
  have hbr : ∀ i, bracket (c i) (juxtaposed Cz b' (fun _ j => j.elim0) (i + 1) i) =
      bracket (matrixBasis M hM e i) (juxtaposed (matrixComplex M hM) b z (i + 1) i) := by
    intro i
    rw [_root_.Torsion.juxtaposed_eq_append, hbd,
      _root_.Torsion.bracket_eq_bracket_ofFn (c i)]
    have hlist : List.ofFn (Fin.append (Fin.append
          (fun j => inl i (boundarySeq (matrixComplex M hM) b (i + 1) i j))
          (fun q => inl i (((matrixComplex M hM).iCycles i).hom (z i q)))) (b' i)) =
        (List.ofFn (juxtaposed (matrixComplex M hM) b z (i + 1) i)).map
          (inl i) ++ List.ofFn (ez i) := by
      unfold _root_.Torsion.juxtaposed
      simp only [b', List.ofFn_fin_append, List.map_append, List.map_ofFn, List.append_assoc]
      rfl
    have hone : bracket (c i) (Fin.append
        (fun j => inl i (matrixBasis M hM e i j))
        (ez i)) = 1 := by
      rw [show (Fin.append (fun j => inl i (matrixBasis M hM e i j)) (ez i)) = ⇑(c i) from funext
          fun p => ?_]
      · unfold _root_.Torsion.bracket
        rw [dif_pos rfl]
        exact Module.Basis.det_self _
      · refine Eq.trans ?_ (_root_.Torsion.matrixBasis_apply _ (cycleCone_mul_eq_zero z) E i p).symm
        induction p using Fin.addCases with
        | left j =>
          rw [Fin.append_left]
          refine (congrArg (inl i)
            (_root_.Torsion.matrixBasis_apply M hM e i j)).trans ?_
          refine (blockInl_apply _).trans ?_
          rw [show (E i).symm (Fin.castAdd _ j) = Sum.inl ((e i).symm j) by
            simp [E]]
          funext q
          cases q <;> simp [Pi.single_apply]
        | right j =>
          rw [Fin.append_right,
            show (E i).symm (Fin.natAdd _ j) = Sum.inr ((shiftOrder k i).symm j) by simp [E]]
    rw [hlist]
    refine (_root_.Torsion.bracket_map_append _ (matrixBasis M hM e i) (c i) (ez i)
      (by rw [hone]; exact one_ne_zero) _).trans ?_
    rw [hone, mul_one, ← _root_.Torsion.bracket_eq_bracket_ofFn]
  have hne : ∀ i, bracket (c i) (juxtaposed Cz b' (fun _ j => j.elim0) (i + 1) i) ≠ 0 :=
    fun i => by
      rw [hbr]
      exact hs.bracket_ne_zero _ i
  have hbasis := fun i => _root_.Torsion.linearIndependent_and_span_of_bracket_ne_zero (c i) _
    (hne i)
  have hb0 : r 0 + shiftRank k 0 = 0 := by
    show r 0 + 0 = 0
    rw [hs.1]
  have hac : Cz.Acyclic := by
    refine _root_.Torsion.acyclic_of_subsingleton_homology (C := Cz) fun i => ?_
    have hspan := _root_.Torsion.span_homologyπ_of_adapted (r := fun n => r n + shiftRank k n)
      (b := b') (z := fun _ (j : Fin 0) => j.elim0) hb0 (fun i => (hbasis i).1)
      (fun i => (hbasis i).2) i
    rw [Set.range_eq_empty, Submodule.span_empty] at hspan
    exact ⟨fun x y => ((Submodule.mem_bot F).1 (hspan (Submodule.mem_top : x ∈ ⊤))).trans
      ((Submodule.mem_bot F).1 (hspan (Submodule.mem_top : y ∈ ⊤))).symm⟩
  have hsC : IsSplitting Cz (_root_.Torsion.emptyHomologyBasis Cz hac)
      (r := fun n => r n + shiftRank k n) b' (fun _ j => j.elim0) :=
    _root_.Torsion.isSplitting_of_bracket_ne_zero c _ b' _ hb0 hne
  have hkey : _root_.Torsion.acyclicTorsion Cz c =
      _root_.Torsion.torsion (matrixComplex M hM) (matrixBasis M hM e) h := by
    rw [_root_.Torsion.acyclicTorsion_eq_torsion c (_root_.Torsion.emptyHomologyBasis Cz hac),
      _root_.Torsion.torsion_eq_prod hsC c (m + 1) (fun i hi => ?_),
      _root_.Torsion.torsion_eq_prod hs (matrixBasis M hM e) (m + 1) fun i hi => hN i (by omega)]
    · exact Finset.prod_congr rfl fun i _ => by rw [hbr]
    · cases i with
      | zero => omega
      | succ i =>
        show N (i + 1) + k i = 0
        rw [hN _ (by omega), hk i (by omega)]
  rw [← hkey]
  exact eq_intUnit_cast_mul (hsE _ (cycleCone_mul_eq_zero z))

end CycleCone

/-- **Change of the torsion under a chain map.**  A chain map between based complexes that
carries a basis of the homology to another, up to signs, has acyclic cone, and the torsions in
the two bases differ by the torsion of the cone, up to sign. -/
theorem exists_torsion_eq_matTorsion_coneMat_mul {ι' : ℕ → Type} [∀ n, Fintype (ι' n)]
    [∀ n, DecidableEq (ι' n)] {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    {hM : ∀ n, M n * M (n + 1) = 0} {M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F}
    {hM' : ∀ n, M' n * M' (n + 1) = 0} {N N' : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n))
    (e' : ∀ n, ι' n ≃ Fin (N' n)) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M hM).homology i))
    (h' : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M' hM').homology i))
    (f : ∀ n, Matrix (ι' n) (ι n) F) (hf : ∀ n, M' n * f (n + 1) = f n * M n)
    (hh : ∀ i j, ∃ (y : (matrixComplex M hM).cycles i) (y' : (matrixComplex M' hM').cycles i)
      (ε : ℤˣ), ((matrixComplex M' hM').iCycles i).hom y' =
          f i *ᵥ (((matrixComplex M hM).iCycles i).hom y : ι i → F) ∧
        ((matrixComplex M hM).homologyπ i).hom y = h i j ∧
        ((matrixComplex M' hM').homologyπ i).hom y' = ((ε : ℤ) : F) • h' i j)
    {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    matTorsion (coneMat M' M f) ≠ 0 ∧ ∃ s : ℤˣ,
      _root_.Torsion.torsion (matrixComplex M' hM') (matrixBasis M' hM' e') h' =
        ((s : ℤ) : F) * (matTorsion (coneMat M' M f) *
          _root_.Torsion.torsion (matrixComplex M hM) (matrixBasis M hM e) h) := by
  choose y y' ε hy hy1 hy2 using hh
  have hN : ∀ i, m < i → N i = 0 := fun i hi => by
    rw [← Fintype.card_fin (N i), ← Fintype.card_congr (e i)]
    exact card_eq_zero_of_isEmpty hι i hi
  have hN' : ∀ i, m < i → N' i = 0 := fun i hi => by
    rw [← Fintype.card_fin (N' i), ← Fintype.card_congr (e' i)]
    exact card_eq_zero_of_isEmpty hι' i hi
  let h'' : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M' hM').homology i) := fun i =>
    (h' i).unitsSMul fun j => Units.mk0 _ (intUnit_cast_ne_zero (F := F) (ε i j))
  have hsign := _root_.Torsion.torsion_homology_basis_change (matrixComplex M' hM')
    (matrixBasis M' hM' e') h' h'' m hN'
  obtain ⟨a, ha⟩ := exists_matTorsion_cycleCone_eq e h y hy1 hι
  obtain ⟨a', ha'⟩ := exists_matTorsion_cycleCone_eq e' h'' y' (fun i j => by
    rw [hy2, Module.Basis.unitsSMul_apply]
    rfl) hι'
  have hne : matTorsion (coneMat M (fun _ => 0) (cycleMat y)) ≠ 0 := by
    rw [ha]
    exact mul_ne_zero (intUnit_cast_ne_zero a)
      (_root_.Torsion.torsion_ne_zero _ _ _ m hN)
  have hne' : matTorsion (coneMat M' (fun _ => 0) (cycleMat y')) ≠ 0 := by
    rw [ha']
    exact mul_ne_zero (intUnit_cast_ne_zero a')
      (_root_.Torsion.torsion_ne_zero _ _ _ m hN')
  have hk : ∀ i, m < i → IsEmpty (Fin (k i)) := fun i hi => by
    rw [_root_.Torsion.card_homology_eq_zero (matrixBasis M hM e) h (hN i hi)]
    infer_instance
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_mul (F := F) hk hι hι'
  have hcomp : (fun n => f n * cycleMat y n) = cycleMat y' := by
    funext n
    rw [cycleMat, cycleMat, Matrix.mul_smul]
    congr 1
    ext p q
    rw [mul_apply]
    exact (congrFun (hy n q) p).symm
  have hprod := hs (fun _ => 0) M M' (cycleMat y) f (fun _ => Matrix.zero_mul _) hM hM'
    (fun i => by
      rw [Matrix.mul_zero, cycleMat, Matrix.mul_smul]
      refine smul_eq_zero_of_right _ ?_
      ext p q
      rw [mul_apply]
      exact congrFun ((_root_.Torsion.matrixComplex_d_apply M hM i _).symm.trans
        (_root_.Torsion.d_iCycles_apply (matrixComplex M hM) (i + 1) i (y (i + 1) q))) p)
    hf hne
  rw [hcomp] at hprod
  refine ⟨fun h0 => hne' (by rw [hprod, h0, zero_mul, mul_zero]), ?_⟩
  rw [ha', hsign, ha] at hprod
  have hdet : ∀ i, (h' i).det (h'' i) = (((∏ j, ε i j : ℤˣ) : ℤ) : F) := fun i => by
    have hfun : (h'' i : Fin (k i) → (matrixComplex M' hM').homology i) =
        fun j => ((ε i j : ℤ) : F) • h' i j := funext fun j => by
      rw [Module.Basis.unitsSMul_apply]
      rfl
    rw [hfun, AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one,
      Units.coe_prod, Int.cast_prod]
  have hprodsign : (∏ i ∈ Finset.range (m + 1), (h' i).det (h'' i) ^ ((-1 : ℤ) ^ (i + 1))) =
      (((∏ i ∈ Finset.range (m + 1), ∏ j, ε i j : ℤˣ) : ℤ) : F) := by
    rw [Units.coe_prod, Int.cast_prod]
    exact Finset.prod_congr rfl fun i _ => by
      rw [hdet, _root_.Torsion.intUnits_cast_zpow_neg_one_pow]
  rw [hprodsign] at hprod
  refine ⟨(∏ i ∈ Finset.range (m + 1), ∏ j, ε i j) * a' * s * a, ?_⟩
  rw [eq_intUnit_cast_mul (eq_intUnit_cast_mul hprod.symm).symm]
  simp only [intUnit_cast_mul]
  ring

end SpineCalculus.Torsion
