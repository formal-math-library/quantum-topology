/-
Root vectors of diagonal braidings of finite Cartan type.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.PositiveParts
import Canon.Lemmas.Links3.Proofs.Nichols.Multidegree
import Canon.Published3.Nichols.RootVector

/-!
# The root vectors of a braiding of finite Cartan type

The proofs on pointed Hopf algebras choose root vectors in the free algebra.  They are root vectors
in the official sense, and so are their values at the generators of any algebra.  The same is true
of the powers of the root vectors that the proofs show to be normal.

## Main results

* `Published3.Links.RootVector.isRootVector_rootVec`
* `Published3.Links.RootVector.isRootPower_rootPower`
-/

namespace Published3.Links.RootVector

open GarsideBaxter.FiniteGeneration.Pointed (CartanTypeDatum PositiveDatum baseBraiding freePiece
  scaleHom_wordProd toSpec twist_twist twist_one_matrix twist_ι_mul wordProd wordProd_cons)

open GarsideBaxter.FiniteGeneration _root_.QuantumGroup

variable {k ι : Type*} [Field k]

/-- The twisted evaluation is the evaluation after the twist of the free algebra. -/
theorem twist_eq {B : Type*} [Ring B] [Algebra k B] (σ : ι → ι → kˣ) (e : ι → B)
    (p : FreeAlgebra k ι) :
    Nichols.twist σ e p = FreeAlgebra.lift k e (Pointed.twist (fun i j => (σ i j : k)) p) := by
  have hw (w : List ι) : Pointed.twist (fun i j => (σ i j : k)) (wordProd w) =
      (Nichols.wordTwist σ w : k) • wordProd w := by
    induction w with
    | nil => simp [Nichols.wordTwist]
    | cons i w ih =>
      rw [wordProd_cons, twist_ι_mul, ih, map_smul, scaleHom_wordProd, mul_smul_comm,
        mul_smul_comm, smul_smul, Nichols.wordTwist, Units.val_mul, mul_comm, ← Units.coeHom_apply,
        ← Units.coeHom_apply, map_list_prod, List.map_map]
      rfl
  have h (w : FreeMonoid ι) : FreeAlgebra.basisFreeMonoid k ι w = wordProd w.toList := by
    rw [wordProd, ← FreeMonoid.lift_apply]
    simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
      MonoidAlgebra.lift_single]
  refine LinearMap.congr_fun (f := Nichols.twist σ e)
    (g := (FreeAlgebra.lift k e).toLinearMap ∘ₗ Pointed.twist fun i j => (σ i j : k))
    ((FreeAlgebra.basisFreeMonoid k ι).ext fun w => ?_) p
  rw [Nichols.twist, Module.Basis.constr_basis, LinearMap.comp_apply, h, hw, map_smul,
    AlgHom.toLinearMap_apply, wordProd, map_list_prod, List.map_map]
  congr 3
  funext i
  simp

variable [DecidableEq ι]

/-- The homogeneous parts of the free algebra. -/
theorem freePiece_eq (ν : ι →₀ ℤ) :
    freePiece k ν = Nichols.multidegreePart k (FreeAlgebra.ι k) ν := by
  rw [freePiece, Nichols.multidegreePart]
  refine congrArg _ (Set.ext fun a => exists_congr fun w => and_congr ?_ Iff.rfl)
  rw [Set.mem_ofPred_eq, NullQuotient.wordDegree_eq, DFunLike.coe_fn_eq]

variable [Fintype ι]

/-- The chosen polynomial has the value `E_β` in the quantized enveloping algebra given by
generators and relations. -/
theorem lift_baseRootVector (P : PositiveDatum k ι) (r : Fin P.w.length) :
    FreeAlgebra.lift k (Uq.E k P.ζ (RootDatum.rootLattice P.C)) (P.baseRootVector r) =
      Uq.posRootVector k P.ζ P.C P.w r := by
  have hnum (i j : ι) (hj : j ≠ i) (t : ℕ) (h0 : 0 < t) (ht : t ≤ (-P.C.cartan i j).toNat) :
      (P.ζ ^ P.C.d i) ^ (2 * t) ≠ 1 := by
    refine Uq.pow_d_two_mul_ne_one P.odd P.coprime P.primitive i h0 ?_
    have h1 := Uq.serreExp_le_of_coprime P.finite P.one_lt P.odd P.coprime hj.symm
    have h2 := P.C.cartan_nonpos i j hj.symm
    rw [CartanDatum.serreExp] at h1
    omega
  have hbij : Function.Bijective (Uq.specHom P.isGoodValue) := by
    apply Uq.specHom_bijective
    all_goals first
      | exact P.finite
      | exact P.isGoodValue
      | exact hnum
      | exact P.one_lt
      | exact P.odd
      | exact P.coprime
      | exact P.primitive
      | exact P.isolated
      | exact fun i => Uq.exists_braidEnd P.finite P.one_lt P.odd P.coprime P.primitive
          P.isolated i
      | exact fun i => (Uq.exists_braidEnd P.finite P.one_lt P.odd P.coprime P.primitive
          P.isolated i).imp fun _ h => h.1
      | exact fun i => (Uq.exists_braidEnd P.finite P.one_lt P.odd P.coprime P.primitive
          P.isolated i).1
      | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ _ _ _ _ => ⟨_, rfl⟩⟩
      | exact ⟨_, rfl⟩
      | exact fun _ => ⟨_, rfl⟩
      | exact fun _ _ _ _ _ => ⟨_, rfl⟩
  refine hbij.1 ?_
  have e : (Uq.specHom P.isGoodValue).comp
      (FreeAlgebra.lift k (Uq.E k P.ζ (RootDatum.rootLattice P.C))) = toSpec P.C P.ζ :=
    FreeAlgebra.hom_ext (funext fun j => by simp [Uq.specHom_E])
  rw [← AlgHom.comp_apply, e, P.toSpec_baseRootVector, Uq.posRootVector, map_rootVectorE]
  simp only [Uq.specHom_E, Uq.specHom_F, Uq.specHom_K]
  rfl

variable {q : ι → ι → kˣ} (T : CartanTypeDatum fun i j => (q i j : k)) (r : Fin T.w.length)
  {A : Type*} [Ring A] [Algebra k A] (x : ι → A)

/-- **The root vectors** of the proofs are official ones, in every algebra with generators. -/
theorem isRootVector_rootVec :
    Nichols.IsRootVector q T.C (T.ζ (T.w.get r)) T.w r x (FreeAlgebra.lift k x (T.rootVec r)) := by
  set P := T.positiveDatum (T.w.get r)
  have hβ (i : ι) : (T.rootDeg r i : ℤ) = T.C.wordRoot T.w r i := P.cast_rootDegree r i
  refine ⟨T.rootVec r, ?_, rfl, fun i j => (Units.mk0 _ (P.gamma_ne_zero i j))⁻¹, 1,
    fun i hi j _ => ?_, ?_⟩
  · rw [← freePiece_eq, ← funext hβ]
    exact T.rootVec_mem r
  · have hi' : T.rootDeg r i ≠ 0 := fun h =>
      Finsupp.mem_support_iff.1 hi (by rw [← hβ, h, Nat.cast_zero])
    have hq : P.q i j = q i j := if_pos (Or.inl (T.component_eq_of_rootDeg_ne_zero hi'))
    refine mul_inv_eq_mul_inv_iff_mul_eq_mul.2 (Units.ext ?_)
    exact (P.q_mul_gamma i j).symm.trans (congrArg (· * P.gamma i j) hq)
  · rw [twist_eq, one_smul, ← lift_baseRootVector P r]
    refine congrArg _ ((twist_twist _ _ _).trans ?_)
    refine (congrArg (Pointed.twist · (P.baseRootVector r)) ?_).trans (twist_one_matrix _)
    exact funext₂ fun i j => inv_mul_cancel₀ (P.gamma_ne_zero i j)

/-- **The powers of the root vectors** of the proofs are official ones. -/
theorem isRootPower_rootPower :
    Nichols.IsRootPower q T.C (T.ζ (T.w.get r)) T.w r x (FreeAlgebra.lift k x (T.rootPower r)) :=
  ⟨_, isRootVector_rootVec T r x, by
    rw [CartanTypeDatum.rootPower, CartanTypeDatum.rootOrder, orderOf_units, map_pow]⟩

end Published3.Links.RootVector
