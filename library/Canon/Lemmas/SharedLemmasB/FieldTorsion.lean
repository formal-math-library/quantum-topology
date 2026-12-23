import Canon.Algebra.Homology.AcyclicTorsion
import Canon.Lemmas.KTheory.BaseChangeTwoTerm
import Canon.Lemmas.Torsion.Unique
import Canon.Torsion.Acyclic
import Canon.Torsion.SignRefined

/-!
# The Reidemeister torsion over a field and the sign-refined torsion

The library has two torsions of a based chain complex.  `BasedChainComplex.IsReidemeisterTorsion`
takes the determinant of the class in the reduced `K₁` of a chain isomorphism between simple
complexes; `Torsion.signRefinedTorsion` is Turaev's alternating product of determinants over a
field, with its sign.  Here they are compared for a based complex `C` over a ring `S`, in the
degrees `0, …, m`, and a homomorphism `f` from `S` to a field: `C` has a Reidemeister torsion
exactly when `C ⊗_S F` is acyclic, and it is then the inverse of the sign-refined torsion of
`C ⊗_S F`, up to sign (`SharedLemmasB.FieldTorsion.isReidemeisterTorsion_iff`).

A splitting `b` of `C ⊗_S F` gives the chain isomorphism from a simple complex that sends the
standard bases to `b_i` and `∂ b_{i+1}`.
-/

universe u v w

open CategoryTheory AlgebraicKTheory BasedModule BasedChainComplex

noncomputable section

namespace SharedLemmasB.FieldTorsion

section Determinant

variable {R : Type u} [CommRing R]

/-- The determinant of the class of a linear equivalence is that of its matrix, for every
numbering of the first basis. -/
theorem det_reducedClass {ι : Type} [Fintype ι] {N : ℕ} {X Y : Type v} [AddCommGroup X]
    [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y] (b : Module.Basis ι Rᵐᵒᵖ X)
    (b' : Module.Basis (Fin N) Rᵐᵒᵖ Y) (e : X ≃ₗ[Rᵐᵒᵖ] Y) (σ : ι ≃ Fin N) (u : Rˣ)
    (hu : (u : R) = (Matrix.of fun i j =>
      MulOpposite.unop (b'.repr (e (b (σ.symm j))) i)).det) :
    ReducedK₁.det R (reducedClass b b' e) = QuotientGroup.mk u := by
  let A : Matrix (Fin N) (Fin N) R :=
    Matrix.of fun i j => MulOpposite.unop (b'.repr (e (b (σ.symm j))) i)
  let V : GL (Fin N) R := Matrix.GeneralLinearGroup.mk'' A (hu ▸ u.isUnit)
  rw [reducedClass_eq_mk_k1Class b b' e σ (Equiv.refl _) rfl, k1Class_eq_mk_of _ _ _ _ V]
  · exact congrArg QuotientGroup.mk (Units.ext hu.symm)
  · ext i j
    simp only [toMatrix, Module.Basis.reindex_apply, Matrix.of_apply, LinearEquiv.coe_coe]
    simp only [Module.Basis.repr_reindex_apply]
    rfl

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The determinant on `K̄₁` of a product is the product of the determinants. -/
theorem det_prod (s : Finset ℕ) (x : ℕ → ReducedK₁ R) :
    ReducedK₁.det R (∏ i ∈ s, x i) = ∏ i ∈ s, ReducedK₁.det R (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact map_one _
  | insert a s h ih => rw [Finset.prod_insert h, Finset.prod_insert h, ← ih]; exact map_mul _ _ _

end Determinant

section SimpleIso

variable {R : Type u} [Ring R] {C : BasedChainComplex R} {k : ℤ → ℕ}

/-- Linear equivalences from the modules of a simple complex to those of `C` that commute with
the differentials, as a chain isomorphism. -/
def simpleIso (hk : (Function.support k).Finite)
    (e : ∀ m, ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ] C.complex.X m)
    (he : ∀ m x y, (C.complex.d (m + 1) m).hom (e (m + 1) (x, y)) = e m (0, x)) :
    (simple (R := R) k hk).complex ≅ C.complex :=
  HomologicalComplex.Hom.isoOfComponents (fun m => (e m).toModuleIso) fun i j hij => by
    obtain rfl : i = j + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (he j x.1 x.2).trans
      (congrArg (fun z => e j z) (simple_d_apply (R := R) k hk j x.1 x.2)).symm

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- Linear equivalences from the modules of a simple complex to those of `C` that commute with
the differentials compute the torsion of `C`: the alternating product of their classes. -/
theorem isTorsion_of_equiv (hk : (Function.support k).Finite)
    (e : ∀ m, ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ] C.complex.X m)
    (he : ∀ m x y, (C.complex.d (m + 1) m).hom (e (m + 1) (x, y)) = e m (0, x))
    (hr : ∀ m, k m + k (m + 1) = C.rank m) :
    C.IsTorsion (∏ᶠ m : ℤ, reducedClass ((Pi.basisFun Rᵐᵒᵖ (Fin (k m))).prod
      (Pi.basisFun Rᵐᵒᵖ (Fin (k (m + 1))))) (C.basis m) (e m) ^ ((m.negOnePow : ℤˣ) : ℤ)) := by
  refine ⟨SimpleStabilization.ofIso k hk (simpleIso hk e he) hr,
    (SimpleStabilization.isoTorsion_ofIso k hk (simpleIso hk e he) hr).trans
      ((isoTorsion_eq_finprod (simpleIso hk e he) hr).trans ?_)⟩
  refine finprod_congr fun m => congrArg (· ^ ((m.negOnePow : ℤˣ) : ℤ)) ?_
  have h := reducedClass_reindex ((Pi.basisFun Rᵐᵒᵖ (Fin (k m))).prod
    (Pi.basisFun Rᵐᵒᵖ (Fin (k (m + 1))))) (C.basis m) (e m) finSumFinEquiv (Equiv.refl _)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hr m])
  rw [Module.Basis.reindex_refl] at h
  exact h

end SimpleIso

section Coordinates

variable {F : Type u} [CommRing F] {V : Type v} [AddCommGroup V] [Module F V] {p q N : ℕ}

/-- For a basis `B` of `V` in two blocks and a basis `c`: the linear equivalence
`(x, y) ↦ ∑ xⱼ Bⱼ + ∑ yⱼ Bⱼ` in the coordinates of `c`, over the opposite ring. -/
def coordinateEquiv (B : Module.Basis (Fin p ⊕ Fin q) F V) (c : Module.Basis (Fin N) F V) :
    ((Fin p → Fᵐᵒᵖ) × (Fin q → Fᵐᵒᵖ)) ≃ₗ[Fᵐᵒᵖ] (Fin N → Fᵐᵒᵖ) where
  toFun z i := MulOpposite.op (c.equivFun (B.equivFun.symm
    (Sum.elim (fun j => (z.1 j).unop) fun j => (z.2 j).unop)) i)
  invFun x := (fun j => MulOpposite.op (B.equivFun (c.equivFun.symm fun i => (x i).unop) (.inl j)),
    fun j => MulOpposite.op (B.equivFun (c.equivFun.symm fun i => (x i).unop) (.inr j)))
  map_add' x y := by
    have h : (Sum.elim (fun j => ((x + y).1 j).unop) fun j => ((x + y).2 j).unop) =
        (Sum.elim (fun j => (x.1 j).unop) fun j => (x.2 j).unop) +
          Sum.elim (fun j => (y.1 j).unop) fun j => (y.2 j).unop := by
      ext (j | j) <;> simp
    funext i
    simp only [h, map_add, Pi.add_apply, MulOpposite.op_add]
  map_smul' a x := by
    have h : (Sum.elim (fun j => ((a • x).1 j).unop) fun j => ((a • x).2 j).unop) =
        a.unop • (Sum.elim (fun j => (x.1 j).unop) fun j => (x.2 j).unop) := by
      ext (j | j) <;> simp [mul_comm]
    funext i
    simp only [h, map_smul, Pi.smul_apply, smul_eq_mul, MulOpposite.op_mul, RingHom.id_apply,
      MulOpposite.op_unop]
    rw [mul_comm]
  left_inv x := by
    have h : ∀ y : Fin N → F, (fun i => (MulOpposite.op (y i)).unop) = y := fun y => rfl
    simp only [h, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    rfl
  right_inv x := by
    funext i
    have h : ∀ y : Fin p ⊕ Fin q → F, (Sum.elim (fun j => (MulOpposite.op (y (.inl j))).unop)
        fun j => (MulOpposite.op (y (.inr j))).unop) = y := fun y => by ext (j | j) <;> rfl
    simp only [h, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    rfl

/-- The value of `coordinateEquiv` at a pair of columns. -/
theorem coordinateEquiv_apply (B : Module.Basis (Fin p ⊕ Fin q) F V)
    (c : Module.Basis (Fin N) F V) (z : (Fin p → Fᵐᵒᵖ) × (Fin q → Fᵐᵒᵖ)) (i : Fin N) :
    coordinateEquiv B c z i = MulOpposite.op (c.repr (∑ j, (z.1 j).unop • B (.inl j) +
      ∑ j, (z.2 j).unop • B (.inr j)) i) := by
  have h : B.equivFun.symm (Sum.elim (fun j => (z.1 j).unop) fun j => (z.2 j).unop) =
      ∑ j, (z.1 j).unop • B (.inl j) + ∑ j, (z.2 j).unop • B (.inr j) := by
    rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
    rfl
  exact congrArg (fun v => MulOpposite.op (c.repr v i)) h

/-- `coordinateEquiv` sends the standard basis to the coordinates of `B`. -/
theorem coordinateEquiv_basis (B : Module.Basis (Fin p ⊕ Fin q) F V)
    (c : Module.Basis (Fin N) F V) (j : Fin p ⊕ Fin q) (i : Fin N) :
    coordinateEquiv B c (((Pi.basisFun Fᵐᵒᵖ (Fin p)).prod (Pi.basisFun Fᵐᵒᵖ (Fin q))) j) i =
      MulOpposite.op (c.repr (B j) i) := by
  have h : B.equivFun.symm (Sum.elim (fun l => ((((Pi.basisFun Fᵐᵒᵖ (Fin p)).prod
      (Pi.basisFun Fᵐᵒᵖ (Fin q))) j).1 l).unop) fun l => ((((Pi.basisFun Fᵐᵒᵖ (Fin p)).prod
      (Pi.basisFun Fᵐᵒᵖ (Fin q))) j).2 l).unop) = B j := by
    rw [LinearEquiv.symm_apply_eq]
    funext l
    rw [Module.Basis.equivFun_self]
    rcases j with j | j <;> rcases l with l | l <;>
      simp [Module.Basis.prod_apply, Pi.single_apply, eq_comm]
    all_goals split_ifs <;> rfl
  exact congrArg (fun v => MulOpposite.op (c.repr v i)) h

end Coordinates

section Splitting

open _root_.Torsion

variable {S : Type w} [Ring S] {F : Type u} [Field F] (f : S →+* F) (C : BasedChainComplex S)
  {D : ChainComplex (ModuleCat.{v} F) ℕ} (c : ∀ i : ℕ, Module.Basis (Fin (C.rank i)) F (D.X i))
  {h : ∀ i, Module.Basis (Fin 0) F (D.homology i)} {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → D.X i}
  {z : ∀ i, Fin 0 → D.cycles i}

/-- `D` is `C ⊗_S F` with its bases `c`: the matrices of the differentials of `D` are the images
under `f` of those of `C`. -/
def SameDifferentials : Prop :=
  ∀ (i : ℕ) (x : Fin (C.rank ((i + 1 : ℕ) : ℤ))) (y : Fin (C.rank (i : ℤ))),
    (c i).repr ((D.d (i + 1) i).hom (c (i + 1) x)) y =
      f ((C.basis i).repr ((C.complex.d ((i + 1 : ℕ) : ℤ) i).hom (C.basis ((i + 1 : ℕ) : ℤ) x))
        y).unop

/-- The two blocks of the sequence `∂(b_{i+1}) b_i` in the other order. -/
def blockOrder (p q : ℕ) : Fin (q + 0 + p) ≃ Fin p ⊕ Fin q :=
  finSumFinEquiv.symm.trans (Equiv.sumComm (Fin (q + 0)) (Fin p))

/-- The basis of `D_i` that consists of the vectors `b_i` and `∂ b_{i+1}`. -/
def splitBasis (hs : IsSplitting D h b z) (i : ℕ) :
    Module.Basis (Fin (r i) ⊕ Fin (r (i + 1))) F (D.X i) :=
  (hs.basis i).reindex (blockOrder (r i) (r (i + 1)))

/-- The first vectors of the basis of a splitting. -/
theorem splitBasis_inl (hs : IsSplitting D h b z) (i : ℕ) (j : Fin (r i)) :
    splitBasis hs i (.inl j) = b i j := by
  rw [splitBasis, Module.Basis.reindex_apply, hs.coe_basis]
  exact juxtaposed_chain D b z i j

/-- The last vectors of the basis of a splitting. -/
theorem splitBasis_inr (hs : IsSplitting D h b z) (i : ℕ) (j : Fin (r (i + 1))) :
    splitBasis hs i (.inr j) = (D.d (i + 1) i).hom (b (i + 1) j) := by
  rw [splitBasis, Module.Basis.reindex_apply, hs.coe_basis]
  exact juxtaposed_boundary D b z i j

/-- The ranks `r` in the degrees `0, 1, …`, and `0` in negative degrees. -/
def intRank (r : ℕ → ℕ) : ℤ → ℕ
  | .ofNat i => r i
  | .negSucc _ => 0

/-- The extended ranks have finite support if `r` vanishes above a degree. -/
theorem intRank_finite {m : ℕ} (hr : ∀ i, m < i → r i = 0) :
    (Function.support (intRank r)).Finite := by
  refine ((Finset.range (m + 1)).image Nat.cast : Finset ℤ).finite_toSet.subset fun n hn => ?_
  match n, hn with
  | .ofNat i, hn =>
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, rfl⟩)
    by_contra hi
    exact hn (hr i (by omega))
  | .negSucc i, hn => exact absurd rfl hn

/-- The extended ranks vanish in the degrees up to `0`, if `r 0 = 0`. -/
theorem intRank_negSucc_add_one (h0 : r 0 = 0) (i : ℕ) : intRank r (.negSucc i + 1) = 0 := by
  cases i with
  | zero => exact h0
  | succ i => rfl

/-- The linear equivalences from a simple complex to `C ⊗_S F` given by a splitting of `D`. -/
def degreeEquiv (hs : IsSplitting D h b z) (hneg : ∀ n : ℤ, n < 0 → C.rank n = 0) : ∀ m : ℤ,
    ((Fin (intRank r m) → Fᵐᵒᵖ) × (Fin (intRank r (m + 1)) → Fᵐᵒᵖ)) ≃ₗ[Fᵐᵒᵖ]
      (Fin (C.rank m) → Fᵐᵒᵖ)
  | .ofNat i => coordinateEquiv (splitBasis hs i) (c i)
  | .negSucc i =>
    haveI : IsEmpty (Fin (intRank r (.negSucc i))) := Fin.isEmpty'
    haveI : IsEmpty (Fin (intRank r (.negSucc i + 1))) := by
      rw [intRank_negSucc_add_one hs.1]; infer_instance
    haveI : IsEmpty (Fin (C.rank (.negSucc i))) := by
      rw [hneg _ (Int.negSucc_lt_zero i)]; infer_instance
    LinearEquiv.ofSubsingleton _ _

variable {f C c}

/-- The differential of `C ⊗_S F` in the coordinates of `D`. -/
theorem d_coordinates (hd : SameDifferentials f C c) (i : ℕ) (w : D.X (i + 1)) :
    ((C.baseChange f).complex.d ((i : ℤ) + 1) i).hom
      (fun j => MulOpposite.op ((c (i + 1)).repr w j)) =
        fun j => MulOpposite.op ((c i).repr ((D.d (i + 1) i).hom w) j) := by
  funext j
  refine (baseChange_d_apply f C i (fun j => MulOpposite.op ((c (i + 1)).repr w j)) j).trans ?_
  have h1 : (c i).repr ((D.d (i + 1) i).hom w) j =
      ∑ x, (c (i + 1)).repr w x * (c i).repr ((D.d (i + 1) i).hom (c (i + 1) x)) j := by
    conv_lhs => rw [← (c (i + 1)).sum_repr w]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  rw [h1, Finset.op_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hd i x j, mul_comm, MulOpposite.op_mul]
  rfl

/-- The linear equivalences given by a splitting commute with the differentials. -/
theorem d_degreeEquiv (hd : SameDifferentials f C c) (hs : IsSplitting D h b z)
    (hneg : ∀ n : ℤ, n < 0 → C.rank n = 0) (m : ℤ) (x : Fin (intRank r (m + 1)) → Fᵐᵒᵖ)
    (y : Fin (intRank r (m + 1 + 1)) → Fᵐᵒᵖ) :
    ((C.baseChange f).complex.d (m + 1) m).hom (degreeEquiv C c hs hneg (m + 1) (x, y)) =
      degreeEquiv C c hs hneg m (0, x) := by
  match m, x, y with
  | .ofNat i, x, y =>
    have h1 : degreeEquiv C c hs hneg (.ofNat i + 1) (x, y) = fun j =>
        MulOpposite.op ((c (i + 1)).repr (∑ j, (x j).unop • b (i + 1) j +
          ∑ j, (y j).unop • (D.d (i + 1 + 1) (i + 1)).hom (b (i + 1 + 1) j)) j) := by
      funext l
      refine (coordinateEquiv_apply (splitBasis hs (i + 1)) (c (i + 1)) (x, y) l).trans ?_
      simp only [splitBasis_inl, splitBasis_inr]
      rfl
    rw [h1]
    refine (d_coordinates hd i _).trans (funext fun l => ?_)
    refine Eq.trans ?_ (coordinateEquiv_apply (splitBasis hs i) (c i) (0, x) l).symm
    have hdd : ∀ v, (D.d (i + 1) i).hom ((D.d (i + 1 + 1) (i + 1)).hom v) = 0 := fun v => by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, D.d_comp_d, ModuleCat.hom_zero,
        LinearMap.zero_apply]
    simp only [splitBasis_inl, splitBasis_inr, map_add, map_sum, map_smul, hdd, smul_zero,
      Finset.sum_const_zero, add_zero, Pi.zero_apply, MulOpposite.unop_zero, zero_smul, zero_add]
    rfl
  | .negSucc i, x, y =>
    have : IsEmpty (Fin (C.rank (.negSucc i))) := by
      rw [hneg _ (Int.negSucc_lt_zero i)]; infer_instance
    exact Subsingleton.elim (α := Fin (C.rank (.negSucc i)) → Fᵐᵒᵖ) _ _

/-- The simple complex of a splitting has the ranks of `C`. -/
theorem intRank_add (hs : IsSplitting D h b z)
    (c : ∀ i : ℕ, Module.Basis (Fin (C.rank i)) F (D.X i))
    (hneg : ∀ n : ℤ, n < 0 → C.rank n = 0) (m : ℤ) :
    intRank r m + intRank r (m + 1) = C.rank m := by
  match m with
  | .ofNat i =>
    have h1 := hs.card_eq (n := fun i : ℕ => C.rank (i : ℤ)) c i
    exact ((Nat.add_comm _ _).trans h1.symm : r i + r (i + 1) = C.rank (i : ℤ))
  | .negSucc i =>
    rw [intRank_negSucc_add_one hs.1, hneg _ (Int.negSucc_lt_zero i)]
    rfl

/-- The determinant of the linear equivalence in the degree `i` is `[∂(b_{i+1}) b_i / c_i]`. -/
theorem det_degreeEquiv (hs : IsSplitting D h b z) (hneg : ∀ n : ℤ, n < 0 → C.rank n = 0) (i : ℕ)
    (u : Fˣ) (hu : (u : F) = bracket (c i) (juxtaposed D b z (i + 1) i)) :
    ReducedK₁.det F (reducedClass ((Pi.basisFun Fᵐᵒᵖ (Fin (intRank r i))).prod
      (Pi.basisFun Fᵐᵒᵖ (Fin (intRank r (i + 1))))) ((C.baseChange f).basis i)
        (degreeEquiv C c hs hneg i)) = QuotientGroup.mk u := by
  have hc := hs.card_eq (n := fun i : ℕ => C.rank (i : ℤ)) c i
  refine det_reducedClass _ _ _ ((blockOrder (r i) (r (i + 1))).symm.trans (finCongr hc.symm)) u ?_
  rw [hu, hs.bracket_eq (n := fun i : ℕ => C.rank (i : ℤ)) c i, Module.Basis.det_apply]
  refine congrArg Matrix.det (Matrix.ext fun x y => ?_)
  have h1 : splitBasis hs i (blockOrder (r i) (r (i + 1)) (Fin.cast hc y)) =
      juxtaposed D b z (i + 1) i (Fin.cast hc y) := by
    rw [splitBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply, hs.coe_basis]
  refine (congrArg (fun v => (c i).repr v x) h1.symm).trans ?_
  exact congrArg MulOpposite.unop (coordinateEquiv_basis (splitBasis hs i) (c i)
    (blockOrder (r i) (r (i + 1)) (Fin.cast hc y)) x).symm

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- A splitting of `D` computes the Reidemeister torsion of `C`: it is the inverse of the
alternating product of the splitting. -/
theorem isReidemeisterTorsion_of_splitting (hd : SameDifferentials f C c)
    (hs : IsSplitting D h b z) (hneg : ∀ n : ℤ, n < 0 → C.rank n = 0) {m : ℕ}
    (hm : ∀ i : ℕ, m < i → C.rank i = 0) (u : Fˣ) (hu : (u : F) = torsionOf D c b z m) :
    C.IsReidemeisterTorsion f (QuotientGroup.mk u⁻¹) := by
  have hr : ∀ i, m < i → r i = 0 := fun i hi => by
    have h1 := intRank_add hs c hneg i
    rw [hm i hi] at h1
    exact (Nat.add_eq_zero_iff.1 h1).1
  refine ⟨_, isTorsion_of_equiv (C := C.baseChange f) (intRank_finite hr)
    (degreeEquiv C c hs hneg) (d_degreeEquiv hd hs hneg) (intRank_add hs c hneg), ?_⟩
  have hne : ∀ i, bracket (c i) (juxtaposed D b z (i + 1) i) ≠ 0 := fun i => by
    rw [hs.bracket_eq (n := fun i : ℕ => C.rank (i : ℤ)) c i]
    have h1 := (c i).isUnit_det ((hs.basis i).reindex
      (finCongr (hs.card_eq (n := fun i : ℕ => C.rank (i : ℤ)) c i).symm))
    rw [Module.Basis.coe_reindex, hs.coe_basis] at h1
    exact h1.ne_zero
  let v : ℕ → Fˣ := fun i => Units.mk0 _ (hne i)
  have hu' : u⁻¹ = ∏ i ∈ Finset.range (m + 1), v i ^ (((i : ℤ).negOnePow : ℤˣ) : ℤ) := by
    rw [inv_eq_iff_eq_inv, ← Finset.prod_inv_distrib]
    refine Units.ext (hu.trans ?_)
    rw [torsionOf, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_neg, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    refine congrArg (_ ^ ·) ?_
    rw [pow_succ, mul_neg_one, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  have hone : ∀ n : ℤ, C.rank n = 0 → reducedClass ((Pi.basisFun Fᵐᵒᵖ (Fin (intRank r n))).prod
      (Pi.basisFun Fᵐᵒᵖ (Fin (intRank r (n + 1))))) ((C.baseChange f).basis n)
        (degreeEquiv C c hs hneg n) ^ ((n.negOnePow : ℤˣ) : ℤ) = 1 := fun n hn => by
    have h1 := (intRank_add hs c hneg n).trans hn
    have : IsEmpty (Fin (intRank r n)) := by
      rw [(Nat.add_eq_zero_iff.1 h1).1]; infer_instance
    have : IsEmpty (Fin (intRank r (n + 1))) := by
      rw [(Nat.add_eq_zero_iff.1 h1).2]; infer_instance
    have : IsEmpty (Fin ((C.baseChange f).rank n)) := by
      rw [show (C.baseChange f).rank n = 0 from hn]; infer_instance
    exact (congrArg (· ^ ((n.negOnePow : ℤˣ) : ℤ)) (reducedClass_of_isEmpty _ _ _)).trans
      (one_zpow _)
  rw [finprod_eq_prod_of_mulSupport_subset (s := (Finset.range (m + 1)).map Nat.castEmbedding),
    Finset.prod_map, det_prod, hu']
  · refine Eq.trans ?_ (QuotientGroup.mk_prod (Subgroup.zpowers (-1 : Fˣ)) _).symm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, QuotientGroup.mk_zpow]
    exact congrArg (· ^ (((i : ℤ).negOnePow : ℤˣ) : ℤ)) (det_degreeEquiv hs hneg i (v i) rfl)
  · intro n hn
    match n, hn with
    | .ofNat i, hn =>
      refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨i, Finset.mem_range.2 ?_, rfl⟩)
      by_contra hi
      exact hn (hone _ (hm i (by omega)))
    | .negSucc i, hn => exact absurd (hone _ (hneg _ (Int.negSucc_lt_zero i))) hn

/-- If `C ⊗_S F` is acyclic, so is `D`. -/
theorem acyclic_of_baseChange (hd : SameDifferentials f C c)
    (hneg : ∀ n : ℤ, n < 0 → C.rank n = 0) (hA : (C.baseChange f).complex.Acyclic) :
    D.Acyclic := by
  have hlift : ∀ (i : ℕ) (x : D.X i) (w : (C.baseChange f).complex.X ((i : ℤ) + 1)),
      ((C.baseChange f).complex.d ((i : ℤ) + 1) i).hom w =
        (fun j => MulOpposite.op ((c i).repr x j) : Fin (C.rank i) → Fᵐᵒᵖ) →
      ∃ y, (D.d (i + 1) i).hom y = x := fun i x w hw => by
    let w' : Fin (C.rank ((i + 1 : ℕ) : ℤ)) → Fᵐᵒᵖ := w
    refine ⟨(c (i + 1)).equivFun.symm fun j => (w' j).unop, (c i).repr.injective ?_⟩
    have h1 := d_coordinates hd i ((c (i + 1)).equivFun.symm fun j => (w' j).unop)
    have h2 : (fun j => MulOpposite.op ((c (i + 1)).repr
        ((c (i + 1)).equivFun.symm fun j => (w' j).unop) j)) = w' := funext fun j =>
      congrArg MulOpposite.op (congrFun ((c (i + 1)).equivFun.apply_symm_apply
        fun j => (w' j).unop) j)
    have h3 := (congrArg (fun v => ((C.baseChange f).complex.d ((i : ℤ) + 1) i).hom v) h2).symm
    exact Finsupp.ext fun j => MulOpposite.op_injective
      (congrFun (h1.symm.trans (h3.symm.trans hw)) j)
  intro i
  cases i with
  | zero =>
    rw [D.exactAt_iff' 1 0 0 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro x _
    have h1 := hA 0
    rw [(C.baseChange f).complex.exactAt_iff' 1 0 (-1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at h1
    have : IsEmpty (Fin (C.rank (-1))) := by
      rw [hneg (-1) (by norm_num)]; infer_instance
    obtain ⟨w, hw⟩ := h1 (fun j => MulOpposite.op ((c 0).repr x j))
      (Subsingleton.elim (α := Fin (C.rank (-1)) → Fᵐᵒᵖ) _ _)
    exact hlift 0 x w hw
  | succ i =>
    rw [D.exactAt_iff' (i + 1 + 1) (i + 1) i (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro x hx
    have h1 := hA (i + 1 : ℕ)
    rw [(C.baseChange f).complex.exactAt_iff' (i + 1 + 1) (i + 1 : ℕ) i (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at h1
    obtain ⟨w, hw⟩ := h1 (fun j => MulOpposite.op ((c (i + 1)).repr x j))
      ((d_coordinates hd i x).trans (funext fun j => by
        show MulOpposite.op ((c i).repr ((D.d (i + 1) i).hom x) j) = 0
        rw [show (D.d (i + 1) i).hom x = 0 from hx, map_zero]
        rfl))
    exact hlift (i + 1) x w hw

/-- **The two torsions over a field.**  Let `C` be a based chain complex over `S` in the degrees
`0, …, m`, and let `D` be `C ⊗_S F` for a ring homomorphism `f` from `S` to the field `F`, as a
complex of vector spaces with bases.  Then `C` has the Reidemeister torsion `Δ` with respect to
`f` exactly when the homology of `D` vanishes and `Δ` is, up to sign, the inverse of the
sign-refined torsion of `D`. -/
theorem isReidemeisterTorsion_iff (hd : SameDifferentials f C c)
    (hneg : ∀ n : ℤ, n < 0 → C.rank n = 0) {m : ℕ} (hm : ∀ i : ℕ, m < i → C.rank i = 0)
    (Δ : Fˣ ⧸ Subgroup.zpowers (-1 : Fˣ)) :
    C.IsReidemeisterTorsion f Δ ↔
      ∃ (h : ∀ i, Module.Basis (Fin 0) F (D.homology i)) (u : Fˣ),
        (u : F) = signRefinedTorsion m D c h ∧ Δ = QuotientGroup.mk u⁻¹ := by
  have key (h : ∀ i, Module.Basis (Fin 0) F (D.homology i)) : ∃ u : Fˣ,
      (u : F) = signRefinedTorsion m D c h ∧
        C.IsReidemeisterTorsion f (QuotientGroup.mk u⁻¹) := by
    have : ∀ i, Module.Finite F (D.X i) := fun i => Module.Finite.of_basis (c i)
    obtain ⟨r, b, z, hs⟩ := exists_isSplitting D h
    have ht := torsion_eq_torsionOf hs c m hm
    let t : Fˣ := Units.mk0 _ (torsion_ne_zero D c h m hm)
    let ε : Fˣ := (-1) ^ signRefinedTorsion.exponent m (fun i : ℕ => C.rank i) fun _ => 0
    refine ⟨ε * t, ?_, ?_⟩
    · rw [signRefinedTorsion, if_pos hm]
      simp [ε, t]
    · have h1 := isReidemeisterTorsion_of_splitting hd hs hneg hm t ht
      have h2 : (QuotientGroup.mk t⁻¹ : Fˣ ⧸ Subgroup.zpowers (-1 : Fˣ)) =
          QuotientGroup.mk (ε * t)⁻¹ := by
        refine QuotientGroup.eq.2 (Subgroup.mem_zpowers_iff.2
          ⟨-(signRefinedTorsion.exponent m (fun i : ℕ => C.rank i) fun _ => 0 : ℕ), ?_⟩)
        rw [zpow_neg, zpow_natCast, mul_inv_rev, inv_inv, mul_inv_cancel_left]
      rwa [h2] at h1
  constructor
  · rintro ⟨τ, ⟨s, rfl⟩, rfl⟩
    have hD := acyclic_of_baseChange hd hneg s.acyclic
    obtain ⟨u, hu, τ', ⟨s', rfl⟩, hs'⟩ := key (emptyHomologyBasis D hD)
    exact ⟨_, u, hu, by rw [isoTorsion_eq_of_simpleStabilization _ s s', hs']⟩
  · rintro ⟨h, u, hu, rfl⟩
    obtain ⟨u', hu', hC⟩ := key h
    rwa [Units.ext (hu.trans hu'.symm)]

end Splitting

end SharedLemmasB.FieldTorsion
