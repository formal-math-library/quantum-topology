/-
The product twisted local system of `GL₃(ℝ)` and the coordinate on its quotient by `U`.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.Points
import Canon.Lemmas.AlgebraicGroup.GLThree.Split
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.RootSystem.GL3ReducedWords
import Canon.Lemmas.Surface.TwistedLocalSystem
import Canon.Lemmas.Topology.LocalSystem
import Canon.Skein.Teichmuller.Higher.Positive
import Canon.Surface.TwistedLocalSystem

/-!
# The product twisted local system of `GL₃(ℝ)`

For `GL₃(ℝ)` with its standard pinning `s_G = e`, so the product `T'S × GL₃(ℝ)` is a twisted
local system on every surface `S`.  The subgroup `U` of the pinning consists of matrices of
determinant `1`, and a point of the product has a coordinate in `GL₃(ℝ) / U`.

* `Surface.ProductGLThree.isSG_one`: `s_G = e`.
* `Surface.ProductGLThree.system`: the product.
* `Surface.ProductGLThree.coord`: the coordinate of a point of its quotient by `U`.
* `Surface.ProductGLThree.det_eq_one_of_mem_U`, `Surface.ProductGLThree.scaling_notMem_U`: `U` is
  a proper subgroup.
-/

noncomputable section

open Module Manifold HopfAlgebra HopfAlgebra.GLThree HopfAlgebra.SplitReductiveGroup
  RootPairingExamples

namespace Surface.ProductGLThree

/-- The group `GL₃(ℝ)`. -/
abbrev Grp : Type := Points ℝ (GL3 ℝ) ℝ

/-- Its subgroup `U` for the standard pinning. -/
abbrev U : Subgroup Grp := HigherTeichmuller.upperUnipotent (gl3Pinning (k := ℝ))

/-- The lower unitriangular one-parameter subgroups. -/
abbrev lower : (gl3Pinning (k := ℝ)).base.support → (GL3 ℝ →ₐ[ℝ] Polynomial ℝ) :=
  fun i => rootHomGL3 ℝ (gl3.reflectionPerm i i)

/-- For `GL₃(ℝ)` the element `s_G` is `e`. -/
theorem isSG_one : (gl3Pinning (k := ℝ)).IsSG lower 1 := by
  let a : (gl3Pinning (k := ℝ)).base.support := ⟨0, by decide⟩
  let b : (gl3Pinning (k := ℝ)).base.support := ⟨1, by decide⟩
  refine ⟨fun i => ⟨isRootHom_neg_gl3 i, matched_gl3 i⟩,
    ⟨[a, b, a], (gl3_isReducedWordOfLongest_iff _).2 (Or.inl rfl)⟩, fun w hw => ?_⟩
  have ha : toMatrix ((gl3Pinning (k := ℝ)).simpleReflectionLift lower a) =
      !![0, 1, 0; -1, 0, 0; 0, 0, 1] := toMatrix_lift_alpha
  have hb : toMatrix ((gl3Pinning (k := ℝ)).simpleReflectionLift lower b) =
      !![1, 0, 0; 0, 0, 1; 0, -1, 0] := toMatrix_lift_beta
  have inj : Function.Injective fun i : (gl3Pinning (k := ℝ)).base.support => (i.1 : Fin 6) :=
    Subtype.val_injective
  refine toMatrix_injective ?_
  rw [map_pow, map_one]
  rcases (gl3_isReducedWordOfLongest_iff _).1 hw with h | h
  · obtain rfl : w = [a, b, a] := List.map_injective_iff.mpr inj (h.trans rfl)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
      ha, hb, ← mul_assoc]
    rw [lift_aba_eq_lift_bab.1, lift_longest_sq]
  · obtain rfl : w = [b, a, b] := List.map_injective_iff.mpr inj (h.trans rfl)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
      ha, hb, ← mul_assoc]
    rw [lift_aba_eq_lift_bab.2, lift_longest_sq]

/-- `U` consists of matrices of determinant `1`. -/
theorem det_eq_one_of_mem_U {g : Grp} (hg : g ∈ U) : (toMatrix g).det = 1 := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, -, v, hv, t, rfl⟩ := hg
    obtain ⟨c, hc, hcd⟩ := Polynomial.isUnit_iff.1 ((IsUnit.of_mul_eq_one _ det_mul_dinv).map v)
    have hdet : ∀ {R : Type} [CommRing R] [Algebra ℝ R] (r : R),
        (toMatrix (rootPoint v r)).det = algebraMap ℝ R c := fun {R} _ _ r => by
      have : (toMatrix (rootPoint v r)).det = Polynomial.aeval r (v (det3 (x (k := ℝ)))) := by
        refine (det3_eq_det fun i j => Polynomial.aeval r (v (x i j))).symm.trans ?_
        simp only [det3, map_sub, map_add, map_mul]
      rw [this, ← hcd, Polynomial.aeval_C]
    have hadd := ((hdet _).symm.trans (congrArg (fun g => (toMatrix g).det) hv.2.1)).trans
      ((congrArg Matrix.det (map_mul toMatrix _ _)).trans ((Matrix.det_mul _ _).trans
        (congrArg₂ (· * ·) (hdet _) (hdet _))))
    have h1 : c = c * c := MvPolynomial.C_injective (Fin 2) ℝ (hadd.trans (map_mul _ c c).symm)
    rw [hdet, (mul_eq_left₀ hc.ne_zero).1 h1.symm]
    simp
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, Matrix.det_mul, ha, hb, one_mul]
  | inv a _ ha =>
    have h := congrArg Matrix.det ((map_mul toMatrix a a⁻¹).symm.trans
      (by rw [mul_inv_cancel, map_one]))
    simpa [Matrix.det_mul, ha] using h

/-- The point `diag(2, 1, 1)`. -/
def scaling : Grp :=
  torusPoint (torusGL3 ℝ : GL3 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
    (cocharacterPoint (LinearMap.fst ℤ ℤ (ℤ × ℤ)) (Units.mk0 (2 : ℝ) two_ne_zero))

/-- The matrix `diag(2, 1, 1)` is outside `U`. -/
theorem scaling_notMem_U : scaling ∉ U := fun h => by
  have := det_eq_one_of_mem_U h
  rw [scaling, toMatrix_torusPoint, Matrix.det_diagonal] at this
  simp only [Fin.prod_univ_three, show GLThree.e 0 = (1, 0, 0) from rfl,
    show GLThree.e 1 = (0, 1, 0) from rfl, show GLThree.e 2 = (0, 0, 1) from rfl] at this
  norm_num [cocharacterPoint] at this

attribute [local instance] IsQuotientCoveringMap.prodRightMulAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) (S : Type*) [TopologicalSpace S]
  [ChartedSpace M S] [IsManifold I 1 S]

/-- The product `T'S × GL₃(ℝ)`, as a principal bundle with discrete group. -/
def bundle : FiniteGauge.PrincipalBundleB Grp (PuncturedTangentBundle I S) :=
  letI : TopologicalSpace Grp := ⊥
  { TotalSpace := PuncturedTangentBundle I S × Grp
    proj := Prod.fst
    isQuotientCoveringMap :=
      IsQuotientCoveringMap.fst_prodRightMulAction (PuncturedTangentBundle I S) Grp }

/-- The product is a twisted local system, as `s_G = e`. -/
def system : TwistedLocalSystem (gl3Pinning (k := ℝ)) lower I S where
  toLocalSystem := Topology.LocalSystem.ofPrincipalBundleB (bundle I S)
  monodromy_fibreCircle := ⟨1, isSG_one, fun v e h Γ hΓ => by
    rw [MulOpposite.op_one, one_smul]
    refine Topology.LocalSystem.eq_of_section (Topology.LocalSystem.ofPrincipalBundleB (bundle I S))
      (σ := fun x => ((x, 1) : PuncturedTangentBundle I S × Grp)) ?_ (fun _ => rfl) Γ
      ((hΓ 1).trans ((Path.target _).trans ((hΓ 0).trans (Path.source _)).symm))
    let _ : TopologicalSpace Grp := ⊥
    exact continuous_id.prodMk continuous_const⟩

/-- The point `(v, g) · U` of the quotient of the product by `U`. -/
def point (v : PuncturedTangentBundle I S) (g : Grp) :
    MulAction.orbitRel.Quotient U.op (system I S).TotalSpace :=
  Quotient.mk _ ((v, g) : PuncturedTangentBundle I S × Grp)

variable {I S}

/-- The coordinate in `G/U` of a point of the quotient of the product by `U`. -/
def coord : MulAction.orbitRel.Quotient U.op (system I S).TotalSpace → Grp ⧸ U :=
  Quotient.lift (fun e : PuncturedTangentBundle I S × Grp => (QuotientGroup.mk e.2 : Grp ⧸ U))
    fun a b h => by
      obtain ⟨⟨u, hu⟩, rfl⟩ := h
      exact QuotientGroup.eq.2 (by
        change (b.2 * u.unop)⁻¹ * b.2 ∈ U
        simpa using U.inv_mem hu)

/-- The coordinate is continuous, `G/U` being discrete. -/
theorem continuous_coord :
    letI : TopologicalSpace (Grp ⧸ U) := ⊥; Continuous (coord (I := I) (S := S)) := by
  let _ : TopologicalSpace (Grp ⧸ U) := ⊥
  let _ : TopologicalSpace Grp := ⊥
  have : DiscreteTopology Grp := ⟨rfl⟩
  exact continuous_quot_lift _ (continuous_of_discreteTopology.comp continuous_snd)

end Surface.ProductGLThree

end
