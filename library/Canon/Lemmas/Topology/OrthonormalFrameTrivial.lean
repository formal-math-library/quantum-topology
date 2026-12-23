import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.VectorBundle.Riemannian
import Canon.Topology.OrthonormalFrameBundle.Action
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Trivialisations of the bundle of orthonormal frames

For the trivial bundle over `B` with fibre `ℝⁿ` the bundle of orthonormal frames is
homeomorphic to `B × O(n)`, with the orthogonal group acting by left multiplication on the
second factor.

For a Riemannian vector bundle of rank `n` (a vector bundle with a continuously varying inner
product on the fibres) the Gram–Schmidt process turns the frame of a local trivialisation
into a continuous family of orthonormal frames, and such a family trivialises the frame
bundle over its domain, equivariantly. Hence the bundle of orthonormal frames is a principal
bundle for the orthogonal group: `Bundle.OrthonormalFrameB.isPrincipalBundle_proj`.
The coordinates of a vector in a frame over the same point, its inner products with the
vectors of the frame, depend continuously on the vector and the frame.

Replacing the first vector of a continuous family of frames by a nearby unit vector and
applying the Gram–Schmidt process gives local continuous sections of the map sending a frame
of a bundle of rank `n + 1` to its first vector:
`Bundle.OrthonormalFrameB.exists_continuousOn_frame_basis_zero`.
-/

open Bundle InnerProductSpace

namespace Bundle.OrthonormalFrameB

variable (B : Type*) [TopologicalSpace B] (n : ℕ)

/-- A constant section of a trivial bundle, along a continuous map to the base, is
continuous. -/
theorem continuous_trivial_mk {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
    {f : Y → B} (hf : Continuous f) (v : F) :
    Continuous (fun y => (⟨f y, v⟩ : TotalSpace F (Bundle.Trivial B F))) :=
  (Bundle.Trivial.isInducing_toProd B F).continuous_iff.mpr (hf.prodMk continuous_const)

/-- The frame bundle of the trivial bundle with fibre `ℝⁿ` is the product of the base with the
orthogonal group: a frame `(x, b)` corresponds to `(x, g)`, where the rows of the orthogonal
matrix `g` are the vectors of `b`. -/
noncomputable def trivialHomeomorph :
    OrthonormalFrameB n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) ≃ₜ
      B × Matrix.orthogonalGroup (Fin n) ℝ where
  toFun p := (p.proj, frameMatrix (EuclideanSpace.basisFun (Fin n) ℝ) p.basis)
  invFun q := ⟨q.1, rotateBasis q.2 (EuclideanSpace.basisFun (Fin n) ℝ)⟩
  left_inv p := by
    obtain ⟨x, b⟩ := p
    change (⟨x, rotateBasis (frameMatrix _ b) _⟩ : OrthonormalFrameB n _) = ⟨x, b⟩
    rw [rotateBasis_frameMatrix]
  right_inv q := by
    obtain ⟨x, g⟩ := q
    change (x, frameMatrix _ (rotateBasis g _)) = (x, g)
    rw [frameMatrix_rotateBasis]
  continuous_toFun := by
    refine Continuous.prodMk continuous_proj (Continuous.subtype_mk ?_ _)
    refine continuous_matrix (fun j i => ?_)
    exact Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n))
      (E := Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))
      (b := fun p : OrthonormalFrameB n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) =>
        p.proj)
      (v := fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) (w := fun p => p.basis j)
      (continuous_trivial_mk B continuous_proj _) (continuous_basis_apply j)
  continuous_invFun := by
    refine isInducing_toProd.continuous_iff.mpr ?_
    refine Continuous.prodMk continuous_fst (continuous_pi fun j => ?_)
    have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n))
      (E := Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))
      (Y := B × Matrix.orthogonalGroup (Fin n) ℝ)
      (Finset.univ : Finset (Fin n)) (f := fun q => q.1) continuous_fst
      (c := fun i q => (q.2 : Matrix (Fin n) (Fin n) ℝ) j i)
      (v := fun i _ => EuclideanSpace.basisFun (Fin n) ℝ i)
      (fun i _ => ?_) (fun i _ => continuous_trivial_mk B continuous_fst _)
    · exact h.congr (fun q => congrArg (TotalSpace.mk _) (rotateBasis_apply _ _ _).symm)
    · have hval : Continuous (fun g : Matrix.orthogonalGroup (Fin n) ℝ =>
          (g : Matrix (Fin n) (Fin n) ℝ)) := continuous_subtype_val
      exact (continuous_apply i).comp ((continuous_apply j).comp (hval.comp continuous_snd))

variable {B n}

/-- The first component of `trivialHomeomorph` is the base point. -/
theorem trivialHomeomorph_fst
    (p : OrthonormalFrameB n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) :
    (trivialHomeomorph B n p).1 = p.proj := rfl

/-- The rows of the matrix of a frame of the trivial bundle are the vectors of the frame. -/
theorem trivialHomeomorph_snd_apply
    (p : OrthonormalFrameB n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) (j i : Fin n) :
    ((trivialHomeomorph B n p).2 : Matrix (Fin n) (Fin n) ℝ) j i =
      (p.basis j : EuclideanSpace ℝ (Fin n)) i := by
  change inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (p.basis j) = _
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp

/-- Under `trivialHomeomorph` the orthogonal group acts by left multiplication on the
second factor. -/
theorem trivialHomeomorph_smul (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : OrthonormalFrameB n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))) :
    trivialHomeomorph B n (g • p) = (p.proj, g * (trivialHomeomorph B n p).2) := by
  change (p.proj, frameMatrix _ (rotateBasis g p.basis)) = (p.proj, g * frameMatrix _ p.basis)
  rw [frameMatrix_rotateBasis_right]

end Bundle.OrthonormalFrameB

namespace Bundle

section GramSchmidt

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The recursion of the Gram–Schmidt process over the reals, with explicit coefficients. -/
theorem gramSchmidt_eq_sub_sum (f : Fin n → V) (i : Fin n) :
    gramSchmidt ℝ f i = f i - ∑ j ∈ Finset.Iio i,
      (inner ℝ (gramSchmidt ℝ f j) (f i) /
        inner ℝ (gramSchmidt ℝ f j) (gramSchmidt ℝ f j)) • gramSchmidt ℝ f j := by
  rw [gramSchmidt_def]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Submodule.starProjection_singleton, real_inner_self_eq_norm_sq]
  simp

/-- The normalised Gram–Schmidt vectors over the reals, with explicit coefficients. -/
theorem gramSchmidtNormed_eq_smul (f : Fin n → V) (i : Fin n) :
    gramSchmidtNormed ℝ f i =
      (Real.sqrt (inner ℝ (gramSchmidt ℝ f i) (gramSchmidt ℝ f i)))⁻¹ • gramSchmidt ℝ f i := by
  rw [gramSchmidtNormed, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  simp

end GramSchmidt

section UpdateZero

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Replacing the first vector of an orthonormal basis by a vector that is not orthogonal to
it gives a linearly independent family. -/
theorem linearIndependent_update_zero (b : OrthonormalBasis (Fin (n + 1)) ℝ V) {u : V}
    (hu : inner ℝ (b 0) u ≠ 0) : LinearIndependent ℝ (Function.update (⇑b) 0 u) := by
  have hfd : FiniteDimensional ℝ V := Module.Finite.of_basis b.toBasis
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · set W := Submodule.span ℝ (Set.range (Function.update (⇑b) 0 u)) with hW
    have hmem : ∀ i, i ≠ 0 → b i ∈ W := fun i hi =>
      Submodule.subset_span ⟨i, Function.update_of_ne hi _ _⟩
    have hu_mem : u ∈ W := Submodule.subset_span ⟨0, Function.update_self _ _ _⟩
    have h0 : b 0 ∈ W := by
      have hsum := b.sum_repr' u
      rw [Fin.sum_univ_succ] at hsum
      have h1 : inner ℝ (b 0) u • b 0 ∈ W := by
        rw [eq_sub_of_add_eq hsum]
        exact W.sub_mem hu_mem
          (W.sum_mem fun i _ => W.smul_mem _ (hmem _ (Fin.succ_ne_zero i)))
      exact (W.smul_mem_iff hu).mp h1
    rw [← b.toBasis.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [OrthonormalBasis.coe_toBasis]
    by_cases hi : i = 0
    · rw [hi]
      exact h0
    · exact hmem i hi
  · rw [Module.finrank_eq_card_basis b.toBasis]

variable [FiniteDimensional ℝ V] (h : Module.finrank ℝ V = Fintype.card (Fin (n + 1)))

/-- The Gram–Schmidt basis of an orthonormal basis with its first vector replaced by a unit
vector not orthogonal to it has this unit vector as its first vector. -/
theorem gramSchmidtOrthonormalBasis_update_zero_apply_zero
    (b : OrthonormalBasis (Fin (n + 1)) ℝ V) {u : V} (hu : inner ℝ (b 0) u ≠ 0)
    (hnorm : ‖u‖ = 1) :
    gramSchmidtOrthonormalBasis h (Function.update (⇑b) 0 u) 0 = u := by
  have hli := linearIndependent_update_zero b hu
  have h0 : gramSchmidtNormed ℝ (Function.update (⇑b) 0 u) 0 ≠ 0 := fun h0 => by
    have h1 := gramSchmidtNormed_unit_length (𝕜 := ℝ) 0 hli
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  rw [gramSchmidtOrthonormalBasis_apply h h0, gramSchmidtNormed, ← bot_eq_zero (α := Fin (n + 1)),
    gramSchmidt_bot, bot_eq_zero (α := Fin (n + 1)), Function.update_self, hnorm]
  simp

/-- The Gram–Schmidt basis of an orthonormal basis, with its first vector replaced by itself,
is the basis. -/
theorem gramSchmidtOrthonormalBasis_update_zero_self (b : OrthonormalBasis (Fin (n + 1)) ℝ V) :
    gramSchmidtOrthonormalBasis h (Function.update (⇑b) 0 (b 0)) = b := by
  rw [Function.update_eq_self]
  refine DFunLike.ext _ _ fun i => ?_
  have hne : b i ≠ 0 := fun h0 => by
    have h1 := b.orthonormal.1 i
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  rw [gramSchmidtOrthonormalBasis_apply_of_orthogonal h (fun i j hij => b.orthonormal.2 hij) hne,
    b.orthonormal.1 i]
  simp

end UpdateZero

section Riemannian

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]

/-- The Gram–Schmidt process applied fibrewise to a continuous family of linearly independent
tuples of vectors of a Riemannian vector bundle, over a map to the base, gives a continuous
family. -/
theorem continuous_gramSchmidt {M : Type*} [TopologicalSpace M] {b : M → B}
    (f : ∀ m, Fin n → E (b m))
    (hf : ∀ i, Continuous (fun m => (⟨b m, f m i⟩ : TotalSpace F E)))
    (hli : ∀ m, LinearIndependent ℝ (f m)) (i : Fin n) :
    Continuous (fun m => (⟨b m, gramSchmidt ℝ (f m) i⟩ : TotalSpace F E)) := by
  have hb : Continuous b := (FiberBundle.continuous_proj F E).comp (hf i)
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hsum : Continuous (fun m => (⟨b m, ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ (f m) j) (f m i) /
          inner ℝ (gramSchmidt ℝ (f m) j) (gramSchmidt ℝ (f m) j)) •
            gramSchmidt ℝ (f m) j⟩ : TotalSpace F E)) := by
      refine continuous_totalSpace_sum_smul (F := F) (E := E) (Finset.Iio i) hb
        (c := fun j m => inner ℝ (gramSchmidt ℝ (f m) j) (f m i) /
          inner ℝ (gramSchmidt ℝ (f m) j) (gramSchmidt ℝ (f m) j))
        (v := fun j m => gramSchmidt ℝ (f m) j) (fun j hj => ?_)
        (fun j hj => ih j (Finset.mem_Iio.mp hj))
      have hj' := ih j (Finset.mem_Iio.mp hj)
      refine Continuous.div (Continuous.inner_bundle (F := F) (E := E) hj' (hf i))
        (Continuous.inner_bundle (F := F) (E := E) hj' hj') (fun m => ?_)
      exact inner_self_ne_zero.mpr (gramSchmidt_ne_zero j (hli m))
    have hdiff := continuous_totalSpace_sum_smul (F := F) (E := E)
      (Finset.univ : Finset Bool) hb
      (c := fun b _ => if b then 1 else -1)
      (v := fun c m => if c then f m i else ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ (f m) j) (f m i) /
          inner ℝ (gramSchmidt ℝ (f m) j) (gramSchmidt ℝ (f m) j)) • gramSchmidt ℝ (f m) j)
      (fun b _ => continuous_const) (fun b _ => by cases b; exacts [hsum, hf i])
    refine hdiff.congr (fun m => ?_)
    rw [gramSchmidt_eq_sub_sum]
    simp [sub_eq_add_neg]

/-- The normalised Gram–Schmidt process applied fibrewise to a continuous family of linearly
independent tuples of vectors of a Riemannian vector bundle, over a map to the base, gives a
continuous family. -/
theorem continuous_gramSchmidtNormed {M : Type*} [TopologicalSpace M] {b : M → B}
    (f : ∀ m, Fin n → E (b m))
    (hf : ∀ i, Continuous (fun m => (⟨b m, f m i⟩ : TotalSpace F E)))
    (hli : ∀ m, LinearIndependent ℝ (f m)) (i : Fin n) :
    Continuous (fun m => (⟨b m, gramSchmidtNormed ℝ (f m) i⟩ : TotalSpace F E)) := by
  have hb : Continuous b := (FiberBundle.continuous_proj F E).comp (hf i)
  have hgs := continuous_gramSchmidt (F := F) f hf hli i
  have hc : Continuous (fun m =>
      (Real.sqrt (inner ℝ (gramSchmidt ℝ (f m) i) (gramSchmidt ℝ (f m) i)))⁻¹) := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp
      (Continuous.inner_bundle (F := F) (E := E) hgs hgs)) (fun m => ?_)
    rw [Real.sqrt_ne_zero']
    exact real_inner_self_pos.mpr (gramSchmidt_ne_zero i (hli m))
  have h := continuous_totalSpace_sum_smul (F := F) (E := E) ({i} : Finset (Fin n)) hb
    (c := fun _ m => (Real.sqrt (inner ℝ (gramSchmidt ℝ (f m) i) (gramSchmidt ℝ (f m) i)))⁻¹)
    (v := fun _ m => gramSchmidt ℝ (f m) i) (fun _ _ => hc) (fun _ _ => hgs)
  refine h.congr (fun m => ?_)
  rw [gramSchmidtNormed_eq_smul]
  exact congrArg (TotalSpace.mk (b m)) (Finset.sum_singleton (fun _ : Fin n =>
    (Real.sqrt (inner ℝ (gramSchmidt ℝ (f m) i) (gramSchmidt ℝ (f m) i)))⁻¹ •
      gramSchmidt ℝ (f m) i) i)

end Riemannian

namespace OrthonormalFrameB

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- Every point of the base of a Riemannian vector bundle of rank `n` has an open neighbourhood
with a continuous family of orthonormal frames: apply the Gram–Schmidt process to the frame of
a local trivialisation. -/
theorem exists_continuousOn_frames (x₀ : B) : ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧
    ∃ S : ∀ x, OrthonormalBasis (Fin n) ℝ (E x), ∀ i, ContinuousOn
      (fun x => (⟨x, S x i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) U := by
  have hfd : ∀ x, FiniteDimensional ℝ (E x) := fun x =>
    ((trivializationAt (EuclideanSpace ℝ (Fin n)) E x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n))
        E x)).symm.toLinearEquiv.finiteDimensional
  have hrank : ∀ x, Module.finrank ℝ (E x) = Fintype.card (Fin n) := fun x => by
    rw [LinearEquiv.finrank_eq
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) E x).continuousLinearEquivAt ℝ x
        (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n)) E x)).toLinearEquiv]
    simp
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) E x₀ with he
  let f : ∀ x, Fin n → E x := fun x i => e.symm x (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hf : ∀ i, ContinuousOn
      (fun x => (⟨x, f x i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) e.baseSet := fun i =>
    e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨hx, Set.mem_univ _⟩)
  have hli : ∀ x ∈ e.baseSet, LinearIndependent ℝ (f x) := fun x hx =>
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map'
      (e.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  refine ⟨e.baseSet, e.open_baseSet, mem_baseSet_trivializationAt _ _ _,
    fun x => gramSchmidtOrthonormalBasis (hrank x) (f x), fun i => ?_⟩
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine (continuous_gramSchmidtNormed (F := EuclideanSpace ℝ (Fin n)) (E := E)
    (b := fun m : ↥e.baseSet => m.1) (fun m => f m.1)
    (fun i => continuousOn_iff_continuous_domRestrict.mp (hf i)) (fun m => hli m.1 m.2) i).congr
    (fun ⟨x, hx⟩ => ?_)
  change (⟨x, gramSchmidtNormed ℝ (f x) i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
    ⟨x, gramSchmidtOrthonormalBasis (hrank x) (f x) i⟩
  rw [gramSchmidtOrthonormalBasis_apply]
  intro h0
  have h1 := gramSchmidtNormed_unit_length i (hli x hx)
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- A family of orthonormal frames of the fibres that is continuous over an open set `U` gives
a local trivialisation of the frame bundle over `U`: a frame `(x, b)` goes to `x` and the
orthogonal matrix carrying the chosen frame at `x` to `b`. -/
noncomputable def trivializationOfFrames (U : Set B) (hU : IsOpen U)
    (S : ∀ x, OrthonormalBasis (Fin n) ℝ (E x))
    (hS : ∀ i, ContinuousOn
      (fun x => (⟨x, S x i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) U) :
    Trivialization (Matrix.orthogonalGroup (Fin n) ℝ)
      (proj : OrthonormalFrameB n E → B) where
  toFun p := (p.proj, frameMatrix (S p.proj) p.basis)
  invFun q := ⟨q.1, rotateBasis q.2 (S q.1)⟩
  source := proj ⁻¹' U
  target := U ×ˢ Set.univ
  map_source' p hp := ⟨hp, Set.mem_univ _⟩
  map_target' q hq := hq.1
  left_inv' p _ := by
    obtain ⟨x, b⟩ := p
    change (⟨x, rotateBasis (frameMatrix (S x) b) (S x)⟩ : OrthonormalFrameB n E) = ⟨x, b⟩
    rw [rotateBasis_frameMatrix]
  right_inv' q _ := by
    obtain ⟨x, g⟩ := q
    change (x, frameMatrix (S x) (rotateBasis g (S x))) = (x, g)
    rw [frameMatrix_rotateBasis]
  open_source := hU.preimage continuous_proj
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    refine ContinuousOn.prodMk continuous_proj.continuousOn ?_
    refine (Topology.IsInducing.subtypeVal).continuousOn_iff.mpr ?_
    refine continuousOn_pi.mpr (fun j => continuousOn_pi.mpr (fun i => ?_))
    exact ContinuousOn.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun p : OrthonormalFrameB n E => p.proj)
      (v := fun p => S p.proj i) (w := fun p => p.basis j)
      ((hS i).comp continuous_proj.continuousOn (fun p hp => hp))
      (continuous_basis_apply j).continuousOn
  continuousOn_invFun := by
    refine isInducing_toProd.continuousOn_iff.mpr ?_
    refine ContinuousOn.prodMk continuousOn_fst (continuousOn_pi.mpr (fun j => ?_))
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (Y := ↥(U ×ˢ (Set.univ : Set (Matrix.orthogonalGroup (Fin n) ℝ))))
      (Finset.univ : Finset (Fin n)) (f := fun q => q.1.1)
      (continuous_fst.comp continuous_subtype_val)
      (c := fun i q => (q.1.2 : Matrix (Fin n) (Fin n) ℝ) j i)
      (v := fun i q => S q.1.1 i)
      (fun i _ => ?_)
      (fun i _ => (hS i).comp_continuous (continuous_fst.comp continuous_subtype_val)
        (fun q => q.2.1))
    · exact h.congr (fun q => congrArg (TotalSpace.mk _) (rotateBasis_apply _ _ _).symm)
    · have hval : Continuous (fun g : Matrix.orthogonalGroup (Fin n) ℝ =>
          (g : Matrix (Fin n) (Fin n) ℝ)) := continuous_subtype_val
      exact (continuous_apply i).comp ((continuous_apply j).comp
        (hval.comp (continuous_snd.comp continuous_subtype_val)))
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The trivialisation given by a continuous family of frames carries the action of the
orthogonal group to left multiplication on the second factor. -/
theorem trivializationOfFrames_smul (U : Set B) (hU : IsOpen U)
    (S : ∀ x, OrthonormalBasis (Fin n) ℝ (E x))
    (hS : ∀ i, ContinuousOn
      (fun x => (⟨x, S x i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) U)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    trivializationOfFrames U hU S hS (g • p) =
      ((trivializationOfFrames U hU S hS p).1, g * (trivializationOfFrames U hU S hS p).2) := by
  change (p.proj, frameMatrix (S p.proj) (rotateBasis g p.basis)) =
    (p.proj, g * frameMatrix (S p.proj) p.basis)
  rw [frameMatrix_rotateBasis_right]

/-- The bundle of orthonormal frames of a Riemannian vector bundle of rank `n`, with the action
of the orthogonal group on frames, is a principal bundle over the base. -/
theorem isPrincipalBundle_proj :
    IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ)
      (proj : OrthonormalFrameB n E → B) := by
  refine IsPrincipalBundle.of_leftChart fun x₀ => ?_
  obtain ⟨U, hU, hx₀, S, hS⟩ := exists_continuousOn_frames (n := n) (E := E) x₀
  exact ⟨trivializationOfFrames U hU S hS, hx₀, fun p hp g =>
    ⟨hp, trivializationOfFrames_smul U hU S hS g p⟩⟩

omit [TopologicalSpace B] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- A vector of the total space is the combination of the vectors of a frame over the same
point whose coefficients are its inner products with them. -/
theorem mk_sum_inner_smul_basis (f : OrthonormalFrameB n E)
    (v : TotalSpace (EuclideanSpace ℝ (Fin n)) E) (h : f.proj = v.proj) :
    (⟨f.proj, ∑ i, inner ℝ (cast (congrArg E h) (f.basis i)) v.2 • f.basis i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) = v := by
  obtain ⟨x, w⟩ := v
  change f.proj = x at h
  subst h
  exact congrArg (TotalSpace.mk f.proj) (f.basis.sum_repr' w)

/-- The inner product of a vector of a frame with a vector of the total space over the same
point depends continuously on the two. -/
theorem continuous_inner_basis {M : Type*} [TopologicalSpace M]
    {f : M → OrthonormalFrameB n E} {v : M → TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hf : Continuous f) (hv : Continuous v) (hfv : ∀ m, (f m).proj = (v m).proj) (i : Fin n) :
    Continuous (fun m => inner ℝ (cast (congrArg E (hfv m)) ((f m).basis i)) (v m).2) := by
  have h2 : ∀ (x y : B) (h : x = y) (u : E x),
      (⟨y, cast (congrArg E h) u⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨x, u⟩ := by
    intro x y h u
    subst h
    rfl
  have h1 : Continuous (fun m => (⟨(v m).proj, cast (congrArg E (hfv m)) ((f m).basis i)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) := by
    refine ((continuous_basis_apply i).comp hf).congr (fun m => ?_)
    exact (h2 _ _ (hfv m) _).symm
  exact Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
    (b := fun m => (v m).proj) (v := fun m => cast (congrArg E (hfv m)) ((f m).basis i))
    (w := fun m => (v m).2) h1 hv

end OrthonormalFrameB

namespace OrthonormalFrameB

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1))) E]

/-- Local sections of the first vector: around the first vector of a frame of a Riemannian
vector bundle of rank `n + 1` there is an open set of vectors and a continuous family of frames
on it, passing through the given frame, whose first vector is the given vector whenever this
is a unit vector. -/
theorem exists_continuousOn_frame_basis_zero (p₀ : OrthonormalFrameB (n + 1) E) :
    ∃ O : Set (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E), IsOpen O ∧
      (⟨p₀.proj, p₀.basis 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) ∈ O ∧
      ∃ σ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E → OrthonormalFrameB (n + 1) E,
        ContinuousOn σ O ∧ σ ⟨p₀.proj, p₀.basis 0⟩ = p₀ ∧
        ∀ v ∈ O, ‖v.2‖ = 1 →
          (⟨(σ v).proj, (σ v).basis 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) = v := by
  obtain ⟨x₀, b₀⟩ := p₀
  obtain ⟨U, hU, hx₀, S₀, hS₀⟩ := exists_continuousOn_frames (n := n + 1) (E := E) x₀
  let S : ∀ x, OrthonormalBasis (Fin (n + 1)) ℝ (E x) := fun x =>
    rotateBasis (frameMatrix (S₀ x₀) b₀) (S₀ x)
  have hSx₀ : S x₀ = b₀ := rotateBasis_frameMatrix _ _
  have hS : ∀ i, ContinuousOn
      (fun x => (⟨x, S x i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) U := fun i =>
    (continuousOn_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin (n + 1))) (E := E)
      (Finset.univ : Finset (Fin (n + 1))) (U := U)
      (c := fun j _ => (frameMatrix (S₀ x₀) b₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j)
      (v := fun j x => S₀ x j) (fun j _ => continuousOn_const) (fun j _ => hS₀ j)).congr
        (fun x _ => congrArg (TotalSpace.mk x) (rotateBasis_apply _ _ _))
  have hfd : ∀ x, FiniteDimensional ℝ (E x) := fun x => Module.Finite.of_basis (S x).toBasis
  have hrank : ∀ x, Module.finrank ℝ (E x) = Fintype.card (Fin (n + 1)) := fun x =>
    Module.finrank_eq_card_basis (S x).toBasis
  have hproj : Continuous (TotalSpace.proj :
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E → B) :=
    FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n + 1))) E
  have hc : ContinuousOn (fun v : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E =>
      inner ℝ (S v.proj 0) v.2) (TotalSpace.proj ⁻¹' U) :=
    ContinuousOn.inner_bundle (F := EuclideanSpace ℝ (Fin (n + 1))) (E := E)
      (b := fun v : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E => v.proj)
      (v := fun v => S v.proj 0) (w := fun v => v.2)
      ((hS 0).comp hproj.continuousOn (fun v hv => hv)) continuousOn_id
  set O : Set (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) :=
    TotalSpace.proj ⁻¹' U ∩ (fun v : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E =>
      inner ℝ (S v.proj 0) v.2) ⁻¹' {0}ᶜ with hO
  have hli : ∀ v ∈ O, LinearIndependent ℝ (Function.update (⇑(S v.proj)) 0 v.2) := fun v hv =>
    linearIndependent_update_zero _ hv.2
  refine ⟨O, hc.isOpen_inter_preimage (hU.preimage hproj) isOpen_compl_singleton, ⟨hx₀, ?_⟩,
    fun v => ⟨v.proj, gramSchmidtOrthonormalBasis (hrank v.proj)
      (Function.update (⇑(S v.proj)) 0 v.2)⟩, ?_, ?_, ?_⟩
  · change inner ℝ (S x₀ 0) (b₀ 0) ≠ 0
    rw [hSx₀, real_inner_self_eq_norm_sq, b₀.orthonormal.1 0]
    norm_num
  · refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine isInducing_toProd.continuous_iff.mpr ?_
    refine Continuous.prodMk (hproj.comp continuous_subtype_val) (continuous_pi fun i => ?_)
    refine (continuous_gramSchmidtNormed (F := EuclideanSpace ℝ (Fin (n + 1))) (E := E)
      (b := fun m : ↥O => m.1.proj)
      (fun m => Function.update (⇑(S m.1.proj)) 0 m.1.2) (fun j => ?_)
      (fun m => hli m.1 m.2) i).congr (fun m => ?_)
    · by_cases hj : j = 0
      · subst hj
        simp only [Function.update_self]
        exact continuous_subtype_val
      · simp only [Function.update_of_ne hj]
        exact (hS j).comp_continuous (hproj.comp continuous_subtype_val) (fun m => m.2.1)
    · change (⟨m.1.proj, gramSchmidtNormed ℝ (Function.update (⇑(S m.1.proj)) 0 m.1.2) i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) =
          ⟨m.1.proj, gramSchmidtOrthonormalBasis (hrank m.1.proj)
            (Function.update (⇑(S m.1.proj)) 0 m.1.2) i⟩
      rw [gramSchmidtOrthonormalBasis_apply]
      intro h0
      have h1 := gramSchmidtNormed_unit_length (𝕜 := ℝ) i (hli m.1 m.2)
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
  · change (⟨x₀, gramSchmidtOrthonormalBasis (hrank x₀)
      (Function.update (⇑(S x₀)) 0 (b₀ 0))⟩ : OrthonormalFrameB (n + 1) E) = ⟨x₀, b₀⟩
    rw [hSx₀, gramSchmidtOrthonormalBasis_update_zero_self]
  · rintro ⟨x, u⟩ ⟨-, hu⟩ hnorm
    change (⟨x, gramSchmidtOrthonormalBasis (hrank x) (Function.update (⇑(S x)) 0 u) 0⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) = ⟨x, u⟩
    rw [gramSchmidtOrthonormalBasis_update_zero_apply_zero (hrank x) (S x) hu hnorm]

end OrthonormalFrameB

end Bundle
