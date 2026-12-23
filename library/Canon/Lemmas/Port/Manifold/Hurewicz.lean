import Canon.Lemmas.Port.Notions.Manifold.FirstHomology
import Canon.Lemmas.Port.Notions.Manifold.SingularChain
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The Hurewicz isomorphism in degree one

For a path-connected space the abelianised fundamental group is the first singular homology
group. A path gives a class in the chains modulo boundaries, additively in concatenation; a
singular 1-simplex gives a loop after joining its ends to the base point by chosen paths.
-/

noncomputable section

open CategoryTheory Limits Simplicial
open scoped unitInterval

namespace Port.Hurewicz

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The morphism out of the integers with a given value at `1`. -/
def elementHom {M : ModuleCat.{0} ℤ} (m : M) : ModuleCat.of ℤ ℤ ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M m)

lemma elementHom_one {M : ModuleCat.{0} ℤ} (m : M) : (elementHom m).hom (1 : ℤ) = m :=
  LinearMap.toSpanSingleton_apply_one ℤ M m

/-- A map of the standard simplex as a simplex of the singular simplicial set. -/
def simplex {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm f

/-- The chain of a single simplex. -/
def chain {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) : (singularChainComplex X).X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) (simplex f)).hom
    (1 : ℤ)

/-- The map of standard simplices onto the face opposite the vertex `i`. -/
def face {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

lemma d_chain {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    ((singularChainComplex X).d (n + 1) n).hom (chain f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • chain (f.comp (face i)) := by
  have h := congrArg (fun g => g.hom (1 : ℤ))
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := ModuleCat.of ℤ ℤ) (simplex f))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul] at h
  exact h

/-- A chain modulo boundaries. -/
def class' (f : C(stdSimplex ℝ (Fin 2), X)) : (singularChainComplex X).opcycles 1 :=
  ((singularChainComplex X).pOpcycles 1).hom (chain f)

lemma class'_relation (f : C(stdSimplex ℝ (Fin 3), X)) :
    class' (f.comp (face 1)) = class' (f.comp (face 0)) + class' (f.comp (face 2)) := by
  have h := congrArg (fun g => g.hom (chain f)) ((singularChainComplex X).d_pOpcycles 2 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  rw [show (singularChainComplex X).d 2 1 = (singularChainComplex X).d (1 + 1) 1 from rfl,
      d_chain, map_sum,
    Fin.sum_univ_three, map_zsmul, map_zsmul, map_zsmul] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
    even_two.neg_one_pow] at h
  show ((singularChainComplex X).pOpcycles 1).hom (chain (f.comp (face 1))) =
    ((singularChainComplex X).pOpcycles 1).hom (chain (f.comp (face 0))) +
      ((singularChainComplex X).pOpcycles 1).hom (chain (f.comp (face 2)))
  linear_combination (norm := abel) -h

/-- A path as a map of the standard 1-simplex: the point with barycentric coordinates `(1 - t, t)`
goes to `p t`, so the vertex `0` goes to the start and the vertex `1` to the end. -/
def pathSimplex {a b : X} (p : Path a b) : C(stdSimplex ℝ (Fin 2), X) :=
  p.toContinuousMap.comp
    ⟨fun s => (⟨s.1 1, mem_Icc_of_mem_stdSimplex s.2 1⟩ : I),
      ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).subtype_mk _⟩

/-- The class of a path in the chains modulo boundaries. -/
def pathClass {a b : X} (p : Path a b) : (singularChainComplex X).opcycles 1 :=
  class' (pathSimplex p)

/-- The affine map of the triangle into the unit interval with the given values at vertices. -/
def triangle (v : Fin 3 → I) : C(stdSimplex ℝ (Fin 3), I) where
  toFun s := ⟨∑ i, s.1 i * (v i : ℝ),
    Finset.sum_nonneg fun i _ => mul_nonneg (s.2.1 i) (v i).2.1, by
      calc ∑ i, s.1 i * (v i : ℝ) ≤ ∑ i, s.1 i := Finset.sum_le_sum fun i _ =>
            mul_le_of_le_one_right (s.2.1 i) (v i).2.2
        _ = 1 := s.2.2⟩
  continuous_toFun := (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const).subtype_mk _

lemma triangle_face (v : Fin 3 → I) (i : Fin 3) (s : stdSimplex ℝ (Fin 2)) :
    (triangle v (face i s) : ℝ) =
      (1 - stdSimplexHomeomorphUnitInterval s : ℝ) * v (i.succAbove 0) +
        (stdSimplexHomeomorphUnitInterval s : ℝ) * v (i.succAbove 1) := by
  have ht : (stdSimplexHomeomorphUnitInterval s : ℝ) = s.1 1 := rfl
  have h0 : (1 : ℝ) - s.1 1 = s.1 0 := by
    have := s.2.2
    rw [Fin.sum_univ_two] at this
    linarith
  show ∑ k, (FunOnFinite.linearMap ℝ ℝ i.succAbove s.1) k * (v k : ℝ) = _
  rw [ht, h0]
  calc ∑ k, (FunOnFinite.linearMap ℝ ℝ i.succAbove s.1) k * (v k : ℝ)
      = ∑ k, ∑ j ∈ Finset.univ.filter (fun j => i.succAbove j = k),
          s.1 j * (v (i.succAbove j) : ℝ) := Finset.sum_congr rfl fun k _ => by
        rw [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
    _ = ∑ j, s.1 j * (v (i.succAbove j) : ℝ) :=
        Finset.sum_fiberwise _ _ fun j => s.1 j * (v (i.succAbove j) : ℝ)
    _ = _ := Fin.sum_univ_two _

lemma pathClass_refl (a : X) : pathClass (Path.refl a) = 0 := by
  have h := class'_relation (X := X) (ContinuousMap.const _ a)
  have e : ∀ i : Fin 3, (ContinuousMap.const _ a).comp (face i) = pathSimplex (Path.refl a) :=
    fun _ => rfl
  rw [e, e, e] at h
  exact left_eq_add.1 h

/-- A triangle whose edges are two paths and their concatenation. -/
lemma exists_triangle_trans {a b c : X} (p : Path a b) (q : Path b c) :
    ∃ f : C(stdSimplex ℝ (Fin 3), X), f.comp (face 1) = pathSimplex (p.trans q) ∧
      f.comp (face 0) = pathSimplex q ∧ f.comp (face 2) = pathSimplex p := by
  set v : Fin 3 → I := ![0, ⟨1 / 2, by norm_num⟩, 1] with hv
  refine ⟨(p.trans q).toContinuousMap.comp (triangle v), ?_⟩
  have e1 : ((p.trans q).toContinuousMap.comp (triangle v)).comp (face 1) =
      pathSimplex (p.trans q) := by
    ext s
    refine congrArg (p.trans q) (Subtype.ext ?_)
    rw [triangle_face]
    simp [hv, Fin.succAbove]
  have e0 : ((p.trans q).toContinuousMap.comp (triangle v)).comp (face 0) = pathSimplex q := by
    ext s
    show (p.trans q) _ = q (stdSimplexHomeomorphUnitInterval s)
    set t := stdSimplexHomeomorphUnitInterval s with ht
    have hu : (triangle v (face 0 s) : ℝ) = (1 - t) * (1 / 2) + t := by
      rw [triangle_face]; simp [hv, ht]
    rw [← Path.extend_extends' (p.trans q) (triangle v (face 0 s)), hu,
      Path.extend_trans_of_half_le p q (by nlinarith [t.2.1, t.2.2]),
      show 2 * ((1 - (t : ℝ)) * (1 / 2) + t) - 1 = t by ring, Path.extend_extends' q t]
  have e2 : ((p.trans q).toContinuousMap.comp (triangle v)).comp (face 2) = pathSimplex p := by
    ext s
    show (p.trans q) _ = p (stdSimplexHomeomorphUnitInterval s)
    set t := stdSimplexHomeomorphUnitInterval s with ht
    have hu : (triangle v (face 2 s) : ℝ) = t * (1 / 2) := by
      rw [triangle_face]; simp [hv, ht, Fin.succAbove]
    rw [← Path.extend_extends' (p.trans q) (triangle v (face 2 s)), hu,
      Path.extend_trans_of_le_half p q (by nlinarith [t.2.1, t.2.2]),
      show 2 * ((t : ℝ) * (1 / 2)) = t by ring, Path.extend_extends' p t]
  exact ⟨e1, e0, e2⟩

lemma pathClass_trans {a b c : X} (p : Path a b) (q : Path b c) :
    pathClass (p.trans q) = pathClass p + pathClass q := by
  obtain ⟨f, e1, e0, e2⟩ := exists_triangle_trans p q
  have h := class'_relation f
  rw [e0, e1, e2] at h
  rw [pathClass, h, pathClass, pathClass, add_comm]

/-- Two triangles with a common edge between homotopic paths and constant paths. -/
lemma exists_triangles_homotopic {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    ∃ f g : C(stdSimplex ℝ (Fin 3), X), f.comp (face 0) = pathSimplex (Path.refl b) ∧
      f.comp (face 2) = pathSimplex p ∧ g.comp (face 0) = pathSimplex q ∧
      g.comp (face 2) = pathSimplex (Path.refl a) ∧ f.comp (face 1) = g.comp (face 1) := by
  obtain ⟨H⟩ := h
  let w : Fin 3 → I := ![0, 1, 1]
  let z : Fin 3 → I := ![0, 0, 1]
  refine ⟨H.toContinuousMap.comp ((triangle z).prodMk (triangle w)),
    H.toContinuousMap.comp ((triangle w).prodMk (triangle z)), ?_⟩
  have hzero : ∀ i : Fin 3, ∀ v : Fin 3 → I, v (i.succAbove 0) = 0 → v (i.succAbove 1) = 0 →
      ∀ s, triangle v (face i s) = 0 := fun i v h0 h1 s =>
    Subtype.ext (by rw [triangle_face, h0, h1]; simp)
  have hone : ∀ i : Fin 3, ∀ v : Fin 3 → I, v (i.succAbove 0) = 1 → v (i.succAbove 1) = 1 →
      ∀ s, triangle v (face i s) = 1 := fun i v h0 h1 s =>
    Subtype.ext (by rw [triangle_face, h0, h1]; simp)
  have hid : ∀ i : Fin 3, ∀ v : Fin 3 → I, v (i.succAbove 0) = 0 → v (i.succAbove 1) = 1 →
      ∀ s, triangle v (face i s) = stdSimplexHomeomorphUnitInterval s := fun i v h0 h1 s =>
    Subtype.ext (by rw [triangle_face, h0, h1]; simp)
  have eA0 : (H.toContinuousMap.comp ((triangle z).prodMk (triangle w))).comp (face 0) =
      pathSimplex (Path.refl b) := by
    ext s
    show H (triangle z (face 0 s), triangle w (face 0 s)) = b
    rw [hone 0 w (by simp [w]) (by simp [w]) s]
    exact H.target _
  have eA2 : (H.toContinuousMap.comp ((triangle z).prodMk (triangle w))).comp (face 2) =
      pathSimplex p := by
    ext s
    show H (triangle z (face 2 s), triangle w (face 2 s)) = _
    rw [hzero 2 z (by simp [z, Fin.succAbove]) (by simp [z, Fin.succAbove]) s,
      hid 2 w (by simp [w, Fin.succAbove]) (by simp [w, Fin.succAbove]) s]
    exact H.apply_zero _
  have eB0 : (H.toContinuousMap.comp ((triangle w).prodMk (triangle z))).comp (face 0) =
      pathSimplex q := by
    ext s
    show H (triangle w (face 0 s), triangle z (face 0 s)) = _
    rw [hone 0 w (by simp [w]) (by simp [w]) s, hid 0 z (by simp [z]) (by simp [z]) s]
    exact H.apply_one _
  have eB2 : (H.toContinuousMap.comp ((triangle w).prodMk (triangle z))).comp (face 2) =
      pathSimplex (Path.refl a) := by
    ext s
    show H (triangle w (face 2 s), triangle z (face 2 s)) = a
    rw [hzero 2 z (by simp [z, Fin.succAbove]) (by simp [z, Fin.succAbove]) s]
    exact H.source _
  have ediag : (H.toContinuousMap.comp ((triangle z).prodMk (triangle w))).comp (face 1) =
      (H.toContinuousMap.comp ((triangle w).prodMk (triangle z))).comp (face 1) := by
    ext s
    show H (triangle z (face 1 s), triangle w (face 1 s)) =
      H (triangle w (face 1 s), triangle z (face 1 s))
    rw [hid 1 z (by simp [z, Fin.succAbove]) (by simp [z, Fin.succAbove]) s,
      hid 1 w (by simp [w, Fin.succAbove]) (by simp [w, Fin.succAbove]) s]
  exact ⟨eA0, eA2, eB0, eB2, ediag⟩

lemma pathClass_homotopic {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    pathClass p = pathClass q := by
  obtain ⟨f, g, eA0, eA2, eB0, eB2, ediag⟩ := exists_triangles_homotopic h
  have hA := class'_relation f
  have hB := class'_relation g
  rw [ediag, eA0, eA2] at hA
  rw [eB0, eB2] at hB
  have ha : class' (pathSimplex (Path.refl a)) = 0 := pathClass_refl a
  have hb : class' (pathSimplex (Path.refl b)) = 0 := pathClass_refl b
  rw [hb, zero_add] at hA
  rw [ha, add_zero] at hB
  exact hA.symm.trans hB

lemma pathClass_symm {a b : X} (p : Path a b) : pathClass p.symm = -pathClass p := by
  rw [eq_neg_iff_add_eq_zero, ← pathClass_trans,
    pathClass_homotopic (Path.Homotopic.symm_trans p), pathClass_refl]

/-- The class of a homotopy class of paths. -/
def quotientClass {a b : X} (γ : Path.Homotopic.Quotient a b) : (singularChainComplex X).opcycles
    1 :=
  Quotient.liftOn γ pathClass fun _ _ h => pathClass_homotopic h

lemma quotientClass_trans {a b c : X} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b c) :
    quotientClass (γ.trans δ) = quotientClass γ + quotientClass δ :=
  Quotient.inductionOn₂ γ δ fun p q => pathClass_trans p q

lemma quotientClass_symm {a b : X} (γ : Path.Homotopic.Quotient a b) :
    quotientClass γ.symm = -quotientClass γ :=
  Quotient.inductionOn γ fun p => pathClass_symm p

variable (x₀ : X)

/-- The homomorphism from the abelianised fundamental group to chains modulo boundaries. -/
def toOpcycles : AbelianizedFundamentalGroup X x₀ →+ (singularChainComplex X).opcycles 1 :=
  MonoidHom.toAdditiveLeft (Abelianization.lift
    { toFun := fun γ => Multiplicative.ofAdd (quotientClass γ)
      map_one' := congrArg Multiplicative.ofAdd (pathClass_refl x₀)
      map_mul' := fun γ δ => by
        show Multiplicative.ofAdd (quotientClass (δ.trans γ)) = _
        rw [quotientClass_trans, add_comm]
        rfl })

lemma toOpcycles_abelianizedClass (γ : FundamentalGroup X x₀) :
    toOpcycles x₀ (abelianizedClass γ) = quotientClass γ := rfl

/-- The same homomorphism, as a morphism of modules. -/
def toOpcyclesHom : ModuleCat.of ℤ (AbelianizedFundamentalGroup X x₀) ⟶ (singularChainComplex X).opcycles 1 :=
  ModuleCat.ofHom
    { toFun := toOpcycles x₀
      map_add' := map_add _
      map_smul' := fun n a => (map_zsmul (toOpcycles x₀) n a).trans
        (int_smul_eq_zsmul _ n (toOpcycles x₀ a)).symm }

/-- The chain of a single point. -/
def pointChain (x : X) : (singularChainComplex X).X 0 := chain (ContinuousMap.const _ x)

lemma fromOpcycles_class' (f : C(stdSimplex ℝ (Fin 2), X)) :
    ((singularChainComplex X).fromOpcycles 1 0).hom (class' f) =
      pointChain (f (stdSimplex.vertex 1)) - pointChain (f (stdSimplex.vertex 0)) := by
  have h := congrArg (fun g => g.hom (chain f)) ((singularChainComplex X).p_fromOpcycles 1 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [class', h, show (singularChainComplex X).d 1 0 = (singularChainComplex X).d (0 + 1) 0 from
      rfl, d_chain,
    Fin.sum_univ_two]
  have e : ∀ i : Fin 2, f.comp (face i) =
      ContinuousMap.const _ (f (stdSimplex.vertex (i.succAbove 0))) := fun i => by
    ext s
    show f (face i s) = f (stdSimplex.vertex (i.succAbove 0))
    obtain rfl : s = stdSimplex.vertex 0 :=
      @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _
    exact congrArg f (stdSimplex.map_vertex _ _)
  rw [e, e, show ((0 : Fin 2).succAbove (0 : Fin 1)) = 1 from rfl,
    show ((1 : Fin 2).succAbove (0 : Fin 1)) = 0 from rfl, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_smul, neg_one_zsmul, ← sub_eq_add_neg]
  rfl

lemma fromOpcycles_quotientClass {a b : X} (γ : Path.Homotopic.Quotient a b) :
    ((singularChainComplex X).fromOpcycles 1 0).hom (quotientClass γ) = pointChain b - pointChain
        a := by
  induction γ using Quotient.inductionOn with | _ p
  show ((singularChainComplex X).fromOpcycles 1 0).hom (class' (pathSimplex p)) = _
  rw [fromOpcycles_class']
  have e1 : pathSimplex p (stdSimplex.vertex 1) = b := by simp [pathSimplex, stdSimplex.vertex]
  have e0 : pathSimplex p (stdSimplex.vertex 0) = a := by simp [pathSimplex, stdSimplex.vertex]
  rw [e1, e0]

/-- The Hurewicz homomorphism as a morphism to singular homology. -/
def toHomology : ModuleCat.of ℤ (AbelianizedFundamentalGroup X x₀) ⟶ (singularChainComplex X).homology 1 :=
  ((singularChainComplex X).homologyIsKernel 1 0 (ComplexShape.next_eq' _ rfl)).lift
    (KernelFork.ofι (toOpcyclesHom x₀) <| by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun a => ?_
      obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective a.toMul
      obtain rfl : abelianizedClass γ = a := congrArg Additive.ofMul hγ
      show ((singularChainComplex X).fromOpcycles 1 0).hom (quotientClass γ) = 0
      rw [fromOpcycles_quotientClass, sub_self])

lemma toHomology_ι :
    toHomology x₀ ≫ (singularChainComplex X).homologyι 1 = toOpcyclesHom x₀ :=
  Fork.IsLimit.lift_ι _

variable [PathConnectedSpace X]

/-- The class of a path after joining its ends to the base point by chosen paths. -/
def closeUp {a b : X} (γ : Path.Homotopic.Quotient a b) : AbelianizedFundamentalGroup X x₀ :=
  abelianizedClass (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ a)).trans
      (γ.trans (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ b)).symm)))

omit [PathConnectedSpace X] in
lemma abelianizedClass_mul {x : X} (γ δ : FundamentalGroup X x) :
    abelianizedClass (γ * δ) = abelianizedClass γ + abelianizedClass δ := by
  show Additive.ofMul (Abelianization.of (γ * δ)) = _
  rw [map_mul]
  rfl

lemma closeUp_trans {a b c : X} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b c) :
    closeUp x₀ (γ.trans δ) = closeUp x₀ γ + closeUp x₀ δ := by
  rw [add_comm, closeUp, closeUp, closeUp, ← abelianizedClass_mul, FundamentalGroup.mul_def]
  congr 1
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ b)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

lemma closeUp_loop (γ : Path.Homotopic.Quotient x₀ x₀) :
    closeUp x₀ γ = abelianizedClass (FundamentalGroup.fromPath γ) := by
  set g : FundamentalGroup X x₀ :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x₀))
  show abelianizedClass (g⁻¹ * FundamentalGroup.fromPath γ * g) = _
  show Additive.ofMul (Abelianization.of (g⁻¹ * FundamentalGroup.fromPath γ * g)) = _
  rw [map_mul Abelianization.of, map_mul Abelianization.of, map_inv Abelianization.of,
    mul_comm, mul_inv_cancel_left]
  rfl

/-- The path along a map of the unit interval, closed up. -/
def closeUpMap (f : C(I, X)) : AbelianizedFundamentalGroup X x₀ :=
  closeUp x₀ (Path.Homotopic.Quotient.mk (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)))

lemma closeUpMap_path {a b : X} (p : Path a b) :
    closeUpMap x₀ p.toContinuousMap = closeUp x₀ (Path.Homotopic.Quotient.mk p) := by
  obtain ⟨f, ha, hb⟩ := p
  subst ha hb
  rfl

lemma closeUp_eq_of_simplyConnected {T : Type*} [TopologicalSpace T] [SimplyConnectedSpace T]
    (g : C(T, X)) {a b c : T} (u : Path a b) (v : Path b c) (w : Path a c) :
    closeUp x₀ (Path.Homotopic.Quotient.mk (w.map g.continuous)) =
      closeUp x₀ (Path.Homotopic.Quotient.mk (u.map g.continuous)) +
        closeUp x₀ (Path.Homotopic.Quotient.mk (v.map g.continuous)) := by
  rw [← closeUp_trans, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
  exact congrArg _ (Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic w (u.trans v)).map g))

/-- The loop class attached to a singular 1-simplex. -/
def simplexLoop (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : AbelianizedFundamentalGroup X x₀ :=
  closeUpMap x₀ (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌) x).comp
    (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2))))

/-- The homomorphism from 1-chains to the abelianised fundamental group. -/
def fromChains : (singularChainComplex X).X 1 ⟶ ModuleCat.of ℤ (AbelianizedFundamentalGroup X x₀) :=
  Sigma.desc fun x => elementHom (simplexLoop x₀ x)

lemma fromChains_chain (f : C(stdSimplex ℝ (Fin 2), X)) :
    (fromChains x₀).hom (chain f) = closeUpMap x₀
      (f.comp (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2)))) := by
  have e : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) (simplex f) ≫
      fromChains x₀ =
      elementHom (simplexLoop x₀ (simplex f)) :=
    Sigma.ι_desc _ _
  have h := (congrArg (fun g => g.hom (1 : ℤ)) e).trans (elementHom_one _)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans ?_
  rw [simplexLoop, simplex, Equiv.apply_symm_apply]

/-- The edge of the triangle opposite the vertex `i`, as a path. -/
def edge (i : Fin 3) :
    Path (stdSimplex.vertex (S := ℝ) (i.succAbove 0)) (stdSimplex.vertex (i.succAbove 1)) where
  toFun t := face i (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := by fun_prop
  source' := by
    rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]
    exact stdSimplex.map_vertex _ _
  target' := by
    rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]
    exact stdSimplex.map_vertex _ _

instance : SimplyConnectedSpace (stdSimplex ℝ (Fin 3)) :=
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) := (convex_stdSimplex ℝ (Fin 3)).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ 0⟩
  inferInstance

lemma fromChains_chain_face (f : C(stdSimplex ℝ (Fin 3), X)) (i : Fin 3) :
    (fromChains x₀).hom (chain (f.comp (face i))) =
      closeUp x₀ (Path.Homotopic.Quotient.mk ((edge i).map f.continuous)) := by
  rw [fromChains_chain, ← closeUpMap_path]
  rfl

lemma d_fromChains : (singularChainComplex X).d 2 1 ≫ fromChains x₀ = 0 := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  obtain ⟨f, rfl⟩ : ∃ f : C(stdSimplex ℝ (Fin 3), X), simplex f = x :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋2⦌)).symm.surjective x
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  show (fromChains x₀).hom (((singularChainComplex X).d (1 + 1) 1).hom (chain f)) = 0
  rw [d_chain, map_sum, Fin.sum_univ_three]
  simp only [map_zsmul, Fin.val_zero,
    Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul, even_two.neg_one_pow]
  have h := closeUp_eq_of_simplyConnected x₀ f (edge 2) (edge 0) (edge 1)
  rw [fromChains_chain_face x₀ f 0, fromChains_chain_face x₀ f 1, fromChains_chain_face x₀ f 2]
  have key : ∀ a b c : AbelianizedFundamentalGroup X x₀, c = b + a → a + -c + b = 0 :=
    fun a b c hc => by
    subst hc; abel
  exact key _ _ _ h

/-- The inverse Hurewicz map, on chains modulo boundaries. -/
def fromOpcyclesHom : (singularChainComplex X).opcycles 1 ⟶ ModuleCat.of ℤ (AbelianizedFundamentalGroup X x₀) :=
  (singularChainComplex X).descOpcycles (fromChains x₀) 2 (ComplexShape.prev_eq' _ rfl)
      (d_fromChains x₀)

lemma fromOpcyclesHom_class' (f : C(stdSimplex ℝ (Fin 2), X)) :
    (fromOpcyclesHom x₀).hom (class' f) = (fromChains x₀).hom (chain f) :=
  congrArg (fun g => g.hom (chain f)) ((singularChainComplex X).p_descOpcycles (fromChains x₀) 2
    (ComplexShape.prev_eq' _ rfl) (d_fromChains x₀))

lemma fromOpcyclesHom_toOpcycles (a : AbelianizedFundamentalGroup X x₀) :
    (fromOpcyclesHom x₀).hom (toOpcycles x₀ a) = a := by
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass γ = a := congrArg Additive.ofMul hγ
  induction γ using Quotient.inductionOn with | _ p
  show (fromOpcyclesHom x₀).hom (class' (pathSimplex p)) = _
  rw [fromOpcyclesHom_class', fromChains_chain]
  have e : (pathSimplex p).comp (stdSimplexHomeomorphUnitInterval.symm : C(I, _)) =
      p.toContinuousMap := by ext t; simp [pathSimplex]
  rw [e, closeUpMap_path, closeUp_loop]
  rfl

/-- The class of the chosen path from the base point to a point. -/
def baseChain : (singularChainComplex X).X 0 ⟶ (singularChainComplex X).opcycles 1 :=
  Sigma.desc fun x => elementHom
    (pathClass (PathConnectedSpace.somePath x₀
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌) x (stdSimplex.vertex 0))))

lemma baseChain_pointChain (x : X) :
    (baseChain x₀).hom (pointChain x) = pathClass (PathConnectedSpace.somePath x₀ x) := by
  have e : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      (simplex (ContinuousMap.const _ x)) ≫ baseChain x₀ = _ := Sigma.ι_desc _ _
  have h := (congrArg (fun g => g.hom (1 : ℤ)) e).trans (elementHom_one _)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine h.trans ?_
  simp only [simplex]
  rw [Equiv.apply_symm_apply]
  rfl

lemma toOpcycles_fromOpcyclesHom :
    fromOpcyclesHom x₀ ≫ toOpcyclesHom x₀ +
      (singularChainComplex X).fromOpcycles 1 0 ≫ baseChain x₀ = 𝟙 _ := by
  rw [← cancel_epi ((singularChainComplex X).pOpcycles 1)]
  refine SSet.chainComplex_hom_ext fun x => ?_
  obtain ⟨f, rfl⟩ : ∃ f : C(stdSimplex ℝ (Fin 2), X), simplex f = x :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌)).symm.surjective x
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  show toOpcycles x₀ ((fromOpcyclesHom x₀).hom (class' f)) +
    (baseChain x₀).hom (((singularChainComplex X).fromOpcycles 1 0).hom (class' f)) = class' f
  rw [fromOpcyclesHom_class', fromChains_chain, fromOpcycles_class', map_sub,
    baseChain_pointChain, baseChain_pointChain, closeUpMap]
  set p : Path (f (stdSimplex.vertex 0)) (f (stdSimplex.vertex 1)) :=
    ⟨f.comp (stdSimplexHomeomorphUnitInterval.symm : C(I, _)),
      congrArg f (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2
        stdSimplexHomeomorphUnitInterval_zero.symm),
      congrArg f (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2
        stdSimplexHomeomorphUnitInterval_one.symm)⟩
  have hp : closeUpMap x₀ (f.comp (stdSimplexHomeomorphUnitInterval.symm : C(I, _))) =
      closeUp x₀ (Path.Homotopic.Quotient.mk p) := closeUpMap_path x₀ p
  rw [closeUpMap] at hp
  rw [hp, closeUp, toOpcycles_abelianizedClass]
  show quotientClass (Path.Homotopic.Quotient.trans _ _) + _ = _
  rw [quotientClass_trans, quotientClass_trans, quotientClass_symm]
  have hf : quotientClass (Path.Homotopic.Quotient.mk p) = class' f := by
    show class' (pathSimplex p) = _
    congr 1
    exact ContinuousMap.ext fun s =>
      congrArg f (stdSimplexHomeomorphUnitInterval.symm_apply_apply s)
  rw [hf]
  show pathClass _ + (_ + -pathClass _) + _ = _
  abel

/-- The Hurewicz isomorphism in degree one. -/
def hurewiczIso : ModuleCat.of ℤ
    (AbelianizedFundamentalGroup X x₀) ≅ (singularChainComplex X).homology 1 where
  hom := toHomology x₀
  inv := (singularChainComplex X).homologyι 1 ≫ fromOpcyclesHom x₀
  hom_inv_id := by
    rw [← Category.assoc, toHomology_ι]
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fromOpcyclesHom_toOpcycles x₀)
  inv_hom_id := by
    rw [← cancel_mono ((singularChainComplex X).homologyι 1), Category.assoc, toHomology_ι,
        Category.id_comp,
      Category.assoc]
    have h := congrArg ((singularChainComplex X).homologyι 1 ≫ ·) (toOpcycles_fromOpcyclesHom x₀)
    simpa using h

omit [PathConnectedSpace X] in
lemma chainComplexMap_chain {n : ℕ} (f : C(X, Y)) (g : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)).f n).hom
      (chain g) = chain (f.comp g) :=
  congrArg (fun φ => φ.hom (1 : ℤ))
    (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
      (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of ℤ ℤ) (simplex g))

omit [PathConnectedSpace X] in
/-- The Hurewicz map commutes with the homomorphisms induced by a continuous map. -/
lemma toHomology_naturality (f : C(X, Y)) (a : AbelianizedFundamentalGroup X x₀) :
    singularHomologyMap 1 f ((toHomology x₀).hom a) =
      (toHomology (f x₀)).hom (AbelianizedFundamentalGroup.map f x₀ a) := by
  apply (ModuleCat.mono_iff_injective ((singularChainComplex Y).homologyι 1)).1 inferInstance
  let φ : singularChainComplex X ⟶ singularChainComplex Y :=
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)
  have h := congrArg (fun g => g.hom ((toHomology x₀).hom a))
    (HomologicalComplex.homologyι_naturality φ 1)
  have hX := congrArg (fun g => g.hom a) (toHomology_ι x₀)
  have hY := congrArg (fun g => g.hom (AbelianizedFundamentalGroup.map f x₀ a))
    (toHomology_ι (f x₀))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h hX hY
  refine h.trans ?_
  erw [hX, hY]
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass γ = a := congrArg Additive.ofMul hγ
  induction γ using Quotient.inductionOn with | _ p
  have hp := congrArg (fun g => g.hom (chain (pathSimplex p)))
    (HomologicalComplex.p_opcyclesMap φ 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hp
  exact hp.trans (congrArg ((singularChainComplex Y).pOpcycles 1).hom
    (chainComplexMap_chain f (pathSimplex p)))

end Port.Hurewicz
