import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameRows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocusClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.RightAction

/-!
# The torsor in the family and its fibres

At a point `s` of the line the twisted graph of a polynomial loop `y` of level `N` and an arc `η`
is the relation of `y` between the windows of `(t - s) ^ (2 a)` and `t ^ (2 N) (t - s) ^ (2 a)`,
after the jet of `η` at `s`.  The torsor of the family is the closure of these points.  If it has
no other closed points, its fibre at a rational point is the closure of the twisted graphs there;
at `s = 0` it is the locus of loop graphs.

## Main definitions

* `LanglandsSatake.twistedGraph`, `LanglandsSatake.IsTwistedLoopGraph`: the twisted graphs.
* `LanglandsSatake.familyTorsor`: the closure of their points in the family.

## Main results

* `LanglandsSatake.orth_twistedGraph`: the rows of a twisted graph.
* `LanglandsSatake.preimage_familyTorsor`: the fibres.
* `LanglandsSatake.preimage_familyTorsor_zero`: the fibre at the origin.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial Matrix

open LanglandsStatement.MatrixRealisation (subspacePoint)

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a L N : ℕ)

section Graph

variable (j : Fin ρ.count)

/-- The pairs of classes `(P, w)` of a twisted graph: `w` is `B` times the class of `P` after the
jet of `η` at `s`, modulo `t ^ (2 N) (t - s) ^ (2 a)`. -/
def twistedGraph (s : k) (B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X])
    (η : ArcGroup k H k) : Submodule k (ρ.Slots j a ⊕ ρ.Slots j L → k) :=
  (frameGraph ((X - Polynomial.C s) ^ (2 * a)) (X ^ (2 * N)) (2 * a) (2 * L) B).comap
    ((LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm.toLinearMap ∘ₗ
      ((LinearMap.funLeft k k ULift.up ∘ₗ
          (translatedJet ρ a j s
            ((ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a)))).vecMulLinear ∘ₗ
          LinearMap.funLeft k k Sum.inl).prod
        (LinearMap.funLeft k k fun q => Sum.inr ⟨q⟩)))

variable {a L N j}

theorem mem_twistedGraph_iff {s : k} {B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X]}
    {η : ArcGroup k H k} {x : ρ.Slots j a ⊕ ρ.Slots j L → k} :
    x ∈ twistedGraph ρ a L N j s B η ↔
      Sum.elim (fun q => ((x ∘ Sum.inl) ᵥ*
          translatedJet ρ a j s ((ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a)))) ⟨q⟩)
        (fun q => x (Sum.inr ⟨q⟩)) ∈
        frameGraph ((X - Polynomial.C s) ^ (2 * a)) (X ^ (2 * N)) (2 * a) (2 * L) B := by
  rw [twistedGraph, Submodule.mem_comap]
  refine iff_of_eq (congrArg (· ∈ _) (funext fun q => ?_))
  rcases q with q | q <;> rfl

/-- A scaled frame determines its polynomials. -/
theorem scaledFrame_injective {n : ℕ} :
    Function.Injective (scaledFrame (k := k) (n := n) N) := fun B B' h =>
  Matrix.ext fun b c => Polynomial.ext fun i => by
    have := congrArg (fun r : LaurentSeries k => r.coeff (-(N : ℤ) + i)) (congrFun₂ h b c)
    simpa [scaledFrame, scaledSeries_coeff] using this

/-- **The graph of an arc is that of the matrix of its jet.** -/
theorem elim_mem_graphWindow_arc_iff {η : ArcGroup k H k} {v u : ρ.Slots j a → k} :
    Sum.elim v u ∈ graphWindow ρ a (a + 0) (ArcGroup.toLoopGroup k H k η) j ↔
      u = v ᵥ* (ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a)) := by
  classical
  set C := (ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a))
  rw [← orth_orth (graphWindow ρ a (a + 0) (ArcGroup.toLoopGroup k H k η) j), mem_orth,
    orth_graphWindow_arc]
  constructor
  · refine fun h => dotProduct_eq _ _ fun e => ?_
    have := h (Sum.elim (-(C *ᵥ e)) e) (by
      simp [LinearMap.mem_ker, Matrix.fromCols_mulVec, C])
    rw [sumElim_dotProduct_sumElim, dotProduct_neg, neg_add_eq_zero, dotProduct_mulVec] at this
    exact this.symm
  · rintro rfl w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, Matrix.one_mulVec] at hw
    rw [← Sum.elim_comp_inl_inr w, sumElim_dotProduct_sumElim, ← dotProduct_mulVec,
      ← dotProduct_add, hw, dotProduct_zero]

/-- **At the origin a twisted graph is the graph of `y η`.** -/
theorem twistedGraph_zero {y : LoopGroup k H k} (hy : y ∈ polynomialLoops k H)
    (hyN : ρ.IsBounded N y) {B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X]}
    (hB : scaledFrame N B = ρ.matrix y j) (η : ArcGroup k H k) :
    twistedGraph ρ a (a + N) N j 0 B η =
      graphWindow ρ a (a + N) (y * ArcGroup.toLoopGroup k H k η) j := by
  obtain ⟨B₀, B', hB₀, hB', hBB⟩ := exists_scaledFrame_eq ρ hy hyN j
  obtain rfl := scaledFrame_injective (hB.trans hB₀.symm)
  ext x
  rw [mem_twistedGraph_iff, translatedJet_zero, map_zero, sub_zero, frameGraph_pow_X hBB, hB']
  refine (elim_mem_graphWindow_iff ρ (M := a) (L := a + N) rfl hyN j
    (v := (x ∘ Sum.inl) ᵥ* (ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a)))
    (w := x ∘ Sum.inr)).symm.trans ?_
  conv_rhs => rw [← Sum.elim_comp_inl_inr x, ← exists_graphWindow_comp_iff ρ (L := a) rfl rfl
    (isBounded_toLoopGroup η) hyN]
  constructor
  · exact fun h => ⟨_, (elim_mem_graphWindow_arc_iff ρ).2 rfl, h⟩
  · rintro ⟨u, hu, h⟩
    rwa [(elim_mem_graphWindow_arc_iff ρ).1 hu] at h

/-- The kernel of a matrix is cut out by the span of its rows. -/
theorem ker_mulVecLin_eq_orth_range {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P : Matrix ι κ k) : LinearMap.ker P.mulVecLin = orth (LinearMap.range P.vecMulLinear) := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_orth]
  refine ⟨fun h w ⟨x, hx⟩ => ?_, fun h => dotProduct_eq_zero _ fun x => ?_⟩
  · rw [← hx, Matrix.vecMulLinear_apply, dotProduct_comm, ← dotProduct_mulVec, h, dotProduct_zero]
  · rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    exact h _ ⟨x, rfl⟩

/-- **The rows of a twisted graph**: with rows `M` of the lattice of `B` it is the span of
`[T(-s), C T(-s) X; 0, Y]`. -/
theorem orth_twistedGraph {s : k} {B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X]}
    {d : ℕ} {M : Matrix (Fin d) (Fin (ρ.size j) × Fin (2 * N)) k}
    {D : Matrix (Fin (ρ.size j) × Fin (2 * N)) (Fin d) k} (hD : M * D = 1)
    (hM : LinearMap.range M.vecMulLinear = frameWindow ((X ^ N : k[X]) ^ 2) (2 * N) B)
    (η : ArcGroup k H k) :
    orth (twistedGraph ρ a (N + a) N j s B η) = LinearMap.ker (Matrix.fromBlocks
      (slotTranslation ρ a (-s) j)
      ((ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a)) * (slotTranslation ρ a (-s) j *
        (sliceRows (monic_X_pow N) (monic_rootPolynomial s a) N a B M D).submatrix
          Equiv.ulift Equiv.ulift))
      0 ((sliceUpper (monic_X_pow N) (rootPolynomial s a) N a M D).submatrix id
        (Equiv.ulift : ρ.Slots j (N + a) ≃ _))).mulVecLin := by
  classical
  have hf := monic_rootPolynomial s a
  have hfa := natDegree_rootPolynomial s a
  have hh : (X ^ N : k[X]).Monic := monic_X_pow N
  have hF : (rootPolynomial s a ^ 2).natDegree = 2 * a := by rw [hf.natDegree_pow, hfa]
  have hK : ((X ^ N : k[X]) ^ 2).natDegree = 2 * N := by rw [hh.natDegree_pow, natDegree_X_pow]
  have hrange := range_frameRows (hf.pow 2) hF (hh.pow 2) hK (p := 2 * (N + a))
    (by rw [(hh.pow 2).natDegree_mul (hf.pow 2), hF, hK, Nat.mul_add]) hM
  rw [ker_mulVecLin_eq_orth_range]
  refine congrArg orth (Submodule.ext fun x => ?_)
  set C := (ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a))
  set T := slotTranslation ρ a (-s) j
  set T' := slotTranslation ρ a s j
  have hT'T : T' * T = 1 := slotTranslation_mul_neg ρ a s j
  have hTT' : T * T' = 1 := mul_eq_one_comm.1 hT'T
  set Z := sliceRows (monic_X_pow N) (monic_rootPolynomial s a) N a B M D
  set Y := sliceUpper (monic_X_pow N) (rootPolynomial s a) N a M D
  have hZ : frameRowsTop (rootPolynomial s a ^ 2) ((X ^ N : k[X]) ^ 2) (2 * a) (2 * (N + a)) B =
      Z := by
    rw [frameRowsTop, ← mul_pow]
    exact (sliceRows_eq_of_range hh (natDegree_X_pow N) hf hfa hD hM).symm
  have hY : frameRowsBottom (rootPolynomial s a ^ 2) ((X ^ N : k[X]) ^ 2) (2 * N) (2 * (N + a)) M =
      Y := (sliceUpper_eq_of_range hh (natDegree_X_pow N) hf hfa hD hM).symm
  rw [mem_twistedGraph_iff, show (X - Polynomial.C s) ^ (2 * a) = rootPolynomial s a ^ 2 from
      pow_mul' _ 2 a, pow_mul' (X : k[X]) 2 N, ← hrange, frameRows, hZ, hY, translatedJet]
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply]
  have down : ∀ (v : ρ.Slots j a → k) (c : Fin d → k) (q : ρ.Slots j (N + a)),
      (v ᵥ* Z.submatrix Equiv.ulift Equiv.ulift + c ᵥ* Y.submatrix id Equiv.ulift :
        ρ.Slots j (N + a) → k) q =
        ((fun p => v ⟨p⟩) ᵥ* Z + c ᵥ* Y) q.down := fun v c q => by
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id]
    refine congrArg (· + _) ?_
    exact Fintype.sum_equiv Equiv.ulift _ _ fun p => rfl
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, c, rfl⟩ : ∃ u c, z = Sum.elim u c := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
    rw [Matrix.vecMul_fromBlocks, Matrix.vecMul_one, Matrix.vecMul_zero, add_zero,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_eq_iff] at hz
    obtain ⟨rfl, h2⟩ := hz
    refine ⟨Sum.elim ((x ∘ Sum.inl) ᵥ* T') c, ?_⟩
    rw [Matrix.vecMul_fromBlocks, Matrix.vecMul_zero, add_zero, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Matrix.vecMul_vecMul, hT'T, Matrix.vecMul_one,
      ← Sum.elim_comp_inl_inr x, Sum.elim_eq_iff]
    refine ⟨rfl, funext fun q => ?_⟩
    rw [Matrix.vecMul_vecMul, show T' * (C * (T * Z.submatrix Equiv.ulift Equiv.ulift)) =
      T' * C * T * Z.submatrix Equiv.ulift Equiv.ulift by simp only [Matrix.mul_assoc],
      ← Matrix.vecMul_vecMul, down]
    exact congrFun h2 q.down
  · rintro ⟨z, rfl⟩
    obtain ⟨v, c, rfl⟩ : ∃ v c, z = Sum.elim v c := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
    rw [Matrix.vecMul_fromBlocks, Matrix.vecMul_zero, add_zero, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Sum.elim_comp_inl]
    refine ⟨Sum.elim (fun p => ((v ᵥ* T) ᵥ* (T' * C * T)) ⟨p⟩) c, ?_⟩
    rw [Matrix.vecMul_fromBlocks, Matrix.vecMul_one, Matrix.vecMul_zero, add_zero,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    refine congrArg (Sum.elim _) (funext fun q => ?_)
    rw [Sum.elim_inr, show C * (T * Z.submatrix Equiv.ulift Equiv.ulift) =
      T * (T' * C * T) * Z.submatrix Equiv.ulift Equiv.ulift by
        simp only [← Matrix.mul_assoc, hTT', Matrix.one_mul],
      ← Matrix.vecMul_vecMul v (T * (T' * C * T)), down, Matrix.vecMul_vecMul v T]

end Graph

/-- A point of the graph ambient is the **twisted graph** at `s` of a polynomial loop of level
`N` and an arc. -/
def IsTwistedLoopGraph (s : k) (x : baseOver k k ⟶ graphAmbient ρ a L) : Prop :=
  ∃ y ∈ polynomialLoops k H, ρ.IsBounded N y ∧ ∃ η : ArcGroup k H k, ∀ j,
    ∃ B, scaledFrame N B = ρ.matrix y j ∧
      IsPointOf (x ≫ graphProj ρ a L j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j L)).left
        (orth (twistedGraph ρ a L N j s B η))

variable {R : Type u} [CommRing R] [Algebra k R] (s : R)

/-- The points of the twisted graphs in the family. -/
def twistedPoints : Set (graphAmbient ρ a L ⨯ baseOver k R).left :=
  {o | ∃ (φ : R →ₐ[k] k) (x : baseOver k k ⟶ graphAmbient ρ a L),
    IsTwistedLoopGraph ρ a L N (φ s) x ∧
      (prod.lift x (baseMap k φ)).left (IsLocalRing.closedPoint k) = o}

/-- **The torsor of the family**: the closure of the twisted graphs. -/
def familyTorsor : TopologicalSpace.Closeds (graphAmbient ρ a L ⨯ baseOver k R).left :=
  ⟨closure (twistedPoints ρ a L N s), isClosed_closure⟩

variable {ρ a L N s} (φ : R →ₐ[k] k)

omit [HopfAlgebra k H] in
theorem toBaseOver_baseOver : toBaseOver (baseOver k k) = 𝟙 _ :=
  Over.OverMorphism.ext (by simp [toBaseOver, baseOver])

omit [HopfAlgebra k H] in
/-- A point followed by the inclusion of a fibre. -/
theorem comp_rationalSlice {X : Over (Spec (CommRingCat.of k))} (x : baseOver k k ⟶ X) :
    x ≫ rationalSlice φ X = prod.lift x (baseMap k φ) := by
  rw [rationalSlice, prod.comp_lift, Category.comp_id, ← Category.assoc, comp_toBaseOver,
    toBaseOver_baseOver, Category.id_comp]

/-- The twisted graphs of the fibre at a rational point. -/
theorem preimage_twistedPoints :
    (rationalSlice φ (graphAmbient ρ a L)).left ⁻¹' twistedPoints ρ a L N s =
      {o | ∃ x : baseOver k k ⟶ graphAmbient ρ a L,
        IsTwistedLoopGraph ρ a L N (φ s) x ∧ x.left (IsLocalRing.closedPoint k) = o} := by
  ext o
  constructor
  · rintro ⟨φ', x, hx, he⟩
    have h1 := congrArg (prod.fst : graphAmbient ρ a L ⨯ baseOver k R ⟶ _).left he
    have h2 := congrArg (prod.snd : graphAmbient ρ a L ⨯ baseOver k R ⟶ _).left he
    change (prod.lift x (baseMap k φ') ≫ prod.fst).left (IsLocalRing.closedPoint k) =
      (rationalSlice φ (graphAmbient ρ a L) ≫ prod.fst).left o at h1
    change (prod.lift x (baseMap k φ') ≫ prod.snd).left (IsLocalRing.closedPoint k) =
      (rationalSlice φ (graphAmbient ρ a L) ≫ prod.snd).left o at h2
    rw [prod.lift_fst, rationalSlice, prod.lift_fst] at h1
    rw [prod.lift_snd, rationalSlice, prod.lift_snd] at h2
    obtain rfl : φ' = φ := algHom_eq_of_closedPoint _ _ (h2.trans
      (congrArg (baseMap k φ).left (Subsingleton.elim (α := PrimeSpectrum k) _ _)))
    exact ⟨x, hx, h1⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ, x, hx, by rw [← comp_rationalSlice]; rfl⟩

/-- **The fibre of the torsor at a rational point**, if its closed points are twisted graphs. -/
theorem preimage_familyTorsor
    (hclosed : (familyTorsor ρ a L N s : Set (graphAmbient ρ a L ⨯ baseOver k R).left) ∩
      closedPoints _ ⊆ twistedPoints ρ a L N s) :
    (rationalSlice φ (graphAmbient ρ a L)).left ⁻¹' (familyTorsor ρ a L N s : Set _) =
      closure {o | ∃ x : baseOver k k ⟶ graphAmbient ρ a L,
        IsTwistedLoopGraph ρ a L N (φ s) x ∧ x.left (IsLocalRing.closedPoint k) = o} := by
  rw [← preimage_twistedPoints]
  set i := (rationalSlice φ (graphAmbient ρ a L)).left
  refine subset_antisymm ?_ (i.continuous.closure_preimage_subset _)
  have := smooth_graphAmbient ρ a L
  have : JacobsonSpace (graphAmbient ρ a L).left :=
    LocallyOfFiniteType.jacobsonSpace (graphAmbient ρ a L).hom
  have : IsClosedImmersion i := isClosedImmersion_rationalSlice φ _
  have hT : IsClosed (i ⁻¹' (familyTorsor ρ a L N s : Set _)) :=
    (familyTorsor ρ a L N s).isClosed.preimage i.continuous
  rw [← JacobsonSpace.closure_inter_closedPoints hT]
  refine closure_mono ?_
  rintro z ⟨hz, hzc⟩
  exact hclosed ⟨hz, by
    simpa [closedPoints] using i.isClosedEmbedding.isClosedMap _ hzc⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X₀ : Type u}
  [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀]

/-- **At the origin the twisted graphs are the graphs of the loops of level `N`.** -/
theorem isTwistedLoopGraph_zero_iff (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X₀) (x : baseOver k k ⟶ graphAmbient ρ a (a + N)) :
    IsTwistedLoopGraph ρ a (a + N) N 0 x ↔
      ∃ (g : LoopGroup k H k) (hg : ρ.IsBounded N g), x = graphPoint ρ a N g hg := by
  constructor
  · rintro ⟨y, hy, hyN, η, hx⟩
    have hz : ρ.IsBounded N (y * ArcGroup.toLoopGroup k H k η) := by
      simpa using hyN.arc_mul_mul_arc 1 η
    refine ⟨_, hz, ?_⟩
    have h := eq_graphPoint_of_factor ρ (M := a) (L := a + N) (P := N) rfl hz x fun j => ?_
    · rwa [eqToHom_refl, Category.comp_id] at h
    obtain ⟨B, hB, hp⟩ := hx j
    rw [twistedGraph_zero ρ hy hyN hB] at hp
    exact Over.OverMorphism.ext (hp.unique (isPointOf_subspacePoint _ _))
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨y, hy, η, rfl⟩ := exists_polynomialLoop_mul_arc hG P g
    have hyN : ρ.IsBounded N y := by
      have := hg.arc_mul_mul_arc 1 η⁻¹
      simpa using this
    refine ⟨y, hy, hyN, η, fun j => ?_⟩
    obtain ⟨B, _, hB, -, -⟩ := exists_scaledFrame_eq ρ hy hyN j
    refine ⟨B, hB, ?_⟩
    rw [twistedGraph_zero ρ hy hyN hB]
    exact isPointOf_left_of_eq (graphPoint_factor ρ _ hg j)

/-- **The fibre of the torsor at the origin is the locus of loop graphs.** -/
theorem preimage_familyTorsor_zero (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X₀) (h0 : φ s = 0)
    (hclosed : (familyTorsor ρ a (a + N) N s : Set (graphAmbient ρ a (a + N) ⨯ baseOver k R).left) ∩
      closedPoints _ ⊆ twistedPoints ρ a (a + N) N s) :
    (rationalSlice φ (graphAmbient ρ a (a + N))).left ⁻¹'
        (familyTorsor ρ a (a + N) N s : Set _) = loopGraphLocus ρ a N := by
  rw [preimage_familyTorsor φ hclosed, h0, loopGraphLocus]
  refine congrArg closure (Set.ext fun o => ⟨?_, ?_⟩)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (isTwistedLoopGraph_zero_iff hG P x).1 hx
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨_, (isTwistedLoopGraph_zero_iff hG P _).2 ⟨g, hg, rfl⟩, rfl⟩

end SatakePackage.LanglandsSatake

end
