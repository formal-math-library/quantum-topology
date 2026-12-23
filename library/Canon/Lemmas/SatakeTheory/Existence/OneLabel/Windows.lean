import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.LanglandsSatake.Exact.AmbientBaseChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscBand
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LatticePoint

/-!
# Windows of loops over algebras

A loop of level `N` over an algebra gives in each representation a lattice between `t⁻ᴺ Λ₀` and
`tᴺ Λ₀`, whose image in the quotient is a direct summand, so it gives a point of the lattice
ambient.  A change of the coordinate and an arc on the left move the point by invertible matrices;
an arc on the right keeps it.

## Main definitions and results

* `SatakeTheory.OneLabel.HasLevel`: the level of a loop.
* `SatakeTheory.OneLabel.windowKernel`: the equations of the window.
* `SatakeTheory.OneLabel.discMatrix`: the matrix of a change of the coordinate and an arc.
* `SatakeTheory.OneLabel.windowKernel_mul_loops_mul`: the effect on windows.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

section Kernel

variable {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {A B : Matrix ι ι R}

theorem mulVec_sub_mem_ker (h : A * B * A = A) (v : ι → R) :
    v - (B * A) *ᵥ v ∈ LinearMap.ker A.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, h, sub_self]

/-- A matrix with a generalised inverse has a kernel with projective quotient. -/
theorem projective_quotient_ker (h : A * B * A = A) :
    Module.Projective R ((ι → R) ⧸ LinearMap.ker A.mulVecLin) := by
  refine Module.Projective.of_split ((LinearMap.ker A.mulVecLin).liftQ (B * A).mulVecLin ?_)
    (LinearMap.ker A.mulVecLin).mkQ ?_
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp _ _
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun v => Eq.symm ?_)
    exact (Submodule.Quotient.eq _).2 (mulVec_sub_mem_ker h v)

/-- The kernel of a matrix with a generalised inverse commutes with maps of rings. -/
theorem extendSubmodule_ker_of_mul_mul (h : A * B * A = A) (S : Type u) [CommRing S]
    [Algebra R S] : extendSubmodule S (LinearMap.ker A.mulVecLin) =
      LinearMap.ker (A.map (algebraMap R S)).mulVecLin := by
  classical
  have key (E : Matrix ι ι R) (v : ι → R) :
      E.map (algebraMap R S) *ᵥ vectorMap S v = vectorMap S (E *ᵥ v) :=
    funext fun i => (RingHom.map_mulVec (algebraMap R S) E v i).symm
  apply le_antisymm
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, key,
      show A *ᵥ v = 0 from hv, map_zero]
  · intro v hv
    have hsingle (i : ι) : (Pi.single i 1 : ι → S) = vectorMap S (Pi.single i (1 : R)) :=
      funext fun j => by simp [Pi.single_apply, apply_ite (algebraMap R S)]
    have e : v = ∑ i, v i • vectorMap S (Pi.single i 1 - (B * A) *ᵥ Pi.single i 1) := by
      simp only [map_sub, ← key, ← hsingle, smul_sub, Finset.sum_sub_distrib, ← Matrix.mulVec_smul,
        ← Matrix.mulVec_sum, ← pi_eq_sum_univ']
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, show A.map (algebraMap R S) *ᵥ v = 0 from hv,
        Matrix.mulVec_zero, sub_zero]
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _
      (vectorMap_mem_extendSubmodule (mulVec_sub_mem_ker h _))

end Kernel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

section Matrix

variable {R : Type u} [CommRing R] [Algebra k R] (x y : HopfAlgebra.Points k H R)
  (j : Fin ρ.count)

theorem matrix_mul : ρ.matrix (x * y) j = ρ.matrix x j * ρ.matrix y j :=
  HopfAlgebra.map_comatrix_convMul (ρ.isComatrix j) x.val y.val

theorem matrix_one : ρ.matrix (1 : HopfAlgebra.Points k H R) j = 1 :=
  HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)

theorem matrix_mul_inv : ρ.matrix x j * ρ.matrix x⁻¹ j = 1 := by
  rw [← matrix_mul, mul_inv_cancel, matrix_one]

theorem matrix_inv_mul : ρ.matrix x⁻¹ j * ρ.matrix x j = 1 := by
  rw [← matrix_mul, inv_mul_cancel, matrix_one]

end Matrix

variable (N : ℕ)

section Level

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The entries of the matrices of a loop have no terms of degree below `-N`. -/
def HasPoleOrder (g : LoopGroup k H R) : Prop :=
  ∀ j a b, ∀ i < -(N : ℤ), (ρ.matrix g j a b).coeff i = 0

/-- A loop has level `N` when neither its matrices nor those of its inverse have terms of degree
below `-N`. -/
def HasLevel (g : LoopGroup k H R) : Prop :=
  HasPoleOrder ρ N g ∧ HasPoleOrder ρ N g⁻¹

/-- The images in the band of the vectors `tⁱ ρ(g) e_b`, as rows. -/
def windowMatrix (g : LoopGroup k H R) (j : Fin ρ.count) :
    Matrix (ρ.Slots j N) (ρ.Slots j N) R :=
  bandMatrix (2 * N) 0 (-N) (ρ.matrix g j *ᵥ ·)

/-- The equations of the window of a loop. -/
def windowKernel (g : LoopGroup k H R) (j : Fin ρ.count) : Submodule R (ρ.Slots j N → R) :=
  LinearMap.ker (windowMatrix ρ N g j).mulVecLin

variable {ρ N} {g : LoopGroup k H R}

theorem HasPoleOrder.isFiltered (hg : HasPoleOrder ρ N g) (j : Fin ρ.count) :
    IsFiltered (RingHom.id R) (-N) (ρ.matrix g j *ᵥ ·) :=
  isFiltered_mulVec (hg j)

theorem HasLevel.windowMatrix_mul_mul (hg : HasLevel ρ N g) (j : Fin ρ.count) :
    windowMatrix ρ N g j * bandMatrix (2 * N) (-N) 0 (ρ.matrix g⁻¹ j *ᵥ ·) * windowMatrix ρ N g j =
      windowMatrix ρ N g j :=
  bandMatrix_mul_mul (hg.1 j) (hg.2 j) (matrix_mul_inv ρ g j) (matrix_inv_mul ρ g j)

theorem HasLevel.projective (hg : HasLevel ρ N g) (j : Fin ρ.count) :
    Module.Projective R ((ρ.Slots j N → R) ⧸ windowKernel ρ N g j) :=
  projective_quotient_ker (hg.windowMatrix_mul_mul j)

end Level

section Disc

variable {R S T : CommAlgCat.{u} k} (c : DiscChange R S) (a : ArcGroup k H S) (d : DiscChange S T)
  (b : ArcGroup k H T) (j : Fin ρ.count)

/-- The effect on Laurent vectors of a change of the coordinate and an arc. -/
def discMap (v : Fin (ρ.size j) → (R : Type u)⸨X⸩) : Fin (ρ.size j) → (S : Type u)⸨X⸩ :=
  ρ.matrix (ArcGroup.toLoopGroup k H S a) j *ᵥ fun i => c.laurent (v i)

theorem discMap_loops (g : LoopGroup k H R) (v : Fin (ρ.size j) → (R : Type u)⸨X⸩) :
    discMap ρ c a j (ρ.matrix g j *ᵥ v) =
      ρ.matrix (ArcGroup.toLoopGroup k H S a * c.loops H g) j *ᵥ fun i => c.laurent (v i) := by
  rw [matrix_mul, ← Matrix.mulVec_mulVec]
  exact congrArg (ρ.matrix _ j *ᵥ ·) (funext fun i =>
    RingHom.map_mulVec (c.laurent : (R : Type u)⸨X⸩ →+* (S : Type u)⸨X⸩) (ρ.matrix g j) v i)

theorem discMap_discMap (v : Fin (ρ.size j) → (R : Type u)⸨X⸩) :
    discMap ρ d b j (discMap ρ c a j v) = discMap ρ (c.comp d) (b * d.arcs H a) j v := by
  refine (discMap_loops ρ d b j (ArcGroup.toLoopGroup k H S a) _).trans ?_
  rw [DiscChange.loops_toLoopGroup, ← map_mul]
  rfl

theorem coeff_matrix_toLoopGroup (i i' : Fin (ρ.size j)) {l : ℤ} (hl : l < 0) :
    (ρ.matrix (ArcGroup.toLoopGroup k H S a) j i i').coeff l = 0 :=
  (PowerSeries.coeff_coe _ l).trans (if_pos hl)

theorem isFiltered_discMap : IsFiltered c.base.hom.toRingHom 0 (discMap ρ c a j) :=
  (isFiltered_mulVec fun i i' _ hl => coeff_matrix_toLoopGroup ρ a j i i' hl).comp
    (c.isFiltered (ρ.size j))

/-- The matrix of a change of the coordinate and an arc. -/
def discMatrix : Matrix (ρ.Slots j N) (ρ.Slots j N) S :=
  bandMatrix (2 * N) (-N) (-N) (discMap ρ c a j)

/-- The matrices of composites are products. -/
theorem discMatrix_comp : discMatrix ρ N (c.comp d) (b * d.arcs H a) j =
    (discMatrix ρ N c a j).map d.base.hom * discMatrix ρ N d b j := by
  rw [discMatrix, ← funext (discMap_discMap ρ c a d b j)]
  exact (isFiltered_discMap ρ d b j).bandMatrix_comp (isFiltered_discMap ρ c a j)
    (add_zero _).symm (add_zero _).symm

theorem isUnit_det_bandMatrix_discMap (L : ℕ) (m : ℤ) :
    IsUnit (bandMatrix L m m (discMap ρ c a j)).det := by
  have h := (isFiltered_discMap ρ (DiscChange.id S) a j).bandMatrix_comp (L := L)
    (c.isFiltered (ρ.size j)) (m := m) (add_zero _).symm (add_zero _).symm
  have h' := (isFiltered_discMap ρ (DiscChange.id S) a⁻¹ j).bandMatrix_comp (L := L)
    (isFiltered_discMap ρ (DiscChange.id S) a j) (m := m) (add_zero _).symm (add_zero _).symm
  rw [show discMap ρ (DiscChange.id S) a⁻¹ j ∘ discMap ρ (DiscChange.id S) a j = id from
    funext fun v => by
      refine (discMap_discMap ρ _ a _ a⁻¹ j v).trans ?_
      rw [show (DiscChange.id S).arcs H a = a from rfl, inv_mul_cancel, discMap, map_one,
        matrix_one, Matrix.one_mulVec]
      rfl, bandMatrix_id] at h'
  rw [show discMap ρ c a j = discMap ρ (DiscChange.id S) a j ∘ fun v i => c.laurent (v i) from rfl,
    h, Matrix.det_mul]
  exact (c.isUnit_det_bandMatrix _ L m).mul (Matrix.isUnit_det_of_right_inverse h'.symm)

variable {ρ N}

theorem HasPoleOrder.mul_loops_mul {g : LoopGroup k H R} (hg : HasPoleOrder ρ N g)
    (a' : ArcGroup k H S) : HasPoleOrder ρ N
      (ArcGroup.toLoopGroup k H S a * c.loops H g * ArcGroup.toLoopGroup k H S a') :=
  fun j i i' l hl => by
    rw [matrix_mul, matrix_mul]
    refine coeff_matrix_mul_eq_zero (m := -N) (m' := 0) (fun p q l hl => ?_)
      (fun _ _ _ => coeff_matrix_toLoopGroup ρ a' j _ _) i i' (by omega)
    exact coeff_matrix_mul_eq_zero (m := 0) (m' := -N)
      (fun _ _ _ => coeff_matrix_toLoopGroup ρ a j _ _)
      (fun p q => c.coeff_laurent_eq_zero (hg j p q)) p q (by omega)

theorem HasLevel.mul_loops_mul {g : LoopGroup k H R} (hg : HasLevel ρ N g) (a' : ArcGroup k H S) :
    HasLevel ρ N
      (ArcGroup.toLoopGroup k H S a * c.loops H g * ArcGroup.toLoopGroup k H S a') := by
  refine ⟨hg.1.mul_loops_mul c a a', ?_⟩
  convert hg.2.mul_loops_mul c a'⁻¹ a⁻¹ using 1
  simp only [map_inv]
  group

/-- **Changes of the coordinate and arcs move windows by matrices.** -/
theorem HasLevel.windowKernel_mul_loops_mul {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (a' : ArcGroup k H S) :
    windowKernel ρ N
        (ArcGroup.toLoopGroup k H S a * c.loops H g * ArcGroup.toLoopGroup k H S a') j =
      (LinearMap.ker ((windowMatrix ρ N g j).map c.base.hom).mulVecLin).comap
        (discMatrix ρ N c a j).mulVecLin := by
  set g' := ArcGroup.toLoopGroup k H S a * c.loops H g * ArcGroup.toLoopGroup k H S a' with hg'
  have e : discMap ρ c a j ∘ (ρ.matrix g j *ᵥ ·) = (ρ.matrix g' j *ᵥ ·) ∘ discMap ρ c a'⁻¹ j :=
    funext fun v => by
      refine (discMap_loops ρ c a j g v).trans ?_
      rw [Function.comp_apply, discMap, Matrix.mulVec_mulVec, ← matrix_mul, hg', map_inv,
        mul_inv_cancel_right]
  have h := (isFiltered_discMap ρ c a j).bandMatrix_comp (L := 2 * N) (hg.1.isFiltered j)
    (zero_add _).symm (add_zero _).symm
  have h' := ((hg.1.mul_loops_mul c a a').isFiltered j).bandMatrix_comp (L := 2 * N)
    (isFiltered_discMap ρ c a'⁻¹ j) (add_zero _).symm (zero_add _).symm
  rw [e] at h
  have hu := isUnit_det_bandMatrix_discMap ρ c a'⁻¹ j (2 * N) 0
  ext v
  have hv := congrArg (· *ᵥ v) (h.symm.trans h')
  simp only [← Matrix.mulVec_mulVec] at hv
  rw [Submodule.mem_comap]
  refine ⟨fun h0 => hv.trans ?_, fun h0 => ?_⟩
  · rw [show bandMatrix (2 * N) 0 (-N) (ρ.matrix g' j *ᵥ ·) *ᵥ v = 0 from h0, Matrix.mulVec_zero]
  · exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hu)
      ((hv.symm.trans h0).trans (Matrix.mulVec_zero _).symm)

end Disc

section Point

variable {ρ N} {R : Type u} [CommRing R] [Algebra k R] {g : LoopGroup k H R}

/-- The point of a loop in the lattice ambient. -/
def windowPoint (hg : HasLevel ρ N g) : Spec (.of R) ⟶ (ρ.latticeAmbient N k).left :=
  (exists_isLatticePoint (K := k) hg.projective).choose

theorem isLatticePoint_windowPoint (hg : HasLevel ρ N g) :
    IsLatticePoint (windowKernel ρ N g) (windowPoint hg) :=
  (exists_isLatticePoint (K := k) hg.projective).choose_spec

theorem windowPoint_hom (hg : HasLevel ρ N g) : windowPoint hg ≫ (ρ.latticeAmbient N k).hom =
    Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
  (isLatticePoint_windowPoint hg).hom hg.projective

variable {K : Type u} [CommRing K] [Algebra k K] [Algebra K R] [IsScalarTower k K R]

/-- A point of the ambient over an algebra is that of a family if its projection is. -/
theorem isLatticePoint_of_projection {W : ∀ j, Submodule R (ρ.Slots j N → R)}
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j))
    {x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left}
    (hx : x ≫ (ρ.latticeAmbient N K).hom = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (h : IsLatticePoint W (x ≫ (ρ.ambientProjection N K).left)) : IsLatticePoint W x := by
  obtain ⟨y, hy⟩ := exists_isLatticePoint (K := K) hW
  have e := hy.ambientMap (φ := algebraMap k K) (C := fun _ => 1) (fun _ => ⟨1, one_mul 1⟩)
    (IsScalarTower.algebraMap_eq k K R).symm hW
  simp only [Matrix.map_one _ (map_zero (algebraMap K R)) (map_one _), Matrix.mulVecLin_one,
    Submodule.comap_id] at e
  rwa [(LanglandsSatake.isPullback_ambientProjection ρ N K).hom_ext (h.unique hW e)
    (hx.trans (hy.hom hW).symm)]

end Point

/-- **Changes of the coordinate and arcs move the points of loops by matrices.** -/
theorem windowPoint_mul_loops_mul {ρ : MatrixRealisation k H} {N : ℕ} {R S : CommAlgCat.{u} k}
    (c : DiscChange R S) (a a' : ArcGroup k H S) {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    {K : Type u} [CommRing K] [Algebra k K] [Algebra K S] [IsScalarTower k K S]
    {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K} (hC : ∀ j, ∃ D, C j * D = 1)
    (hCS : ∀ j, (C j).map (algebraMap K S) = discMatrix ρ N c a j)
    {x : Spec (.of S) ⟶ (ρ.latticeAmbient N K).left}
    (hx : x ≫ (ρ.latticeAmbient N K).hom = Spec.map (CommRingCat.ofHom (algebraMap K S)))
    (hx' : x ≫ (ρ.ambientProjection N K).left =
      Spec.map (CommRingCat.ofHom c.base.hom.toRingHom) ≫ windowPoint hg) :
    x ≫ ρ.ambientMap N (algebraMap k K) C hC = windowPoint (hg.mul_loops_mul c a a') := by
  let _ : Algebra R S := c.base.hom.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r =>
    (c.base.hom.commutes r).symm
  have hW (j) :
      Module.Projective S ((ρ.Slots j N → S) ⧸ extendSubmodule S (windowKernel ρ N g j)) :=
    @projective_quotient_extendSubmodule _ _ _ _ (windowKernel ρ N g j) (hg.projective j) S _ _
  have h := (isLatticePoint_windowPoint hg).map S
  rw [show algebraMap R S = c.base.hom.toRingHom from rfl, ← hx'] at h
  have h' := (isLatticePoint_of_projection hW hx h).ambientMap (φ := algebraMap k K) hC
    (IsScalarTower.algebraMap_eq k K S).symm hW
  refine IsLatticePoint.unique (hg.mul_loops_mul c a a').projective ?_
    (isLatticePoint_windowPoint _)
  convert h' using 2 with j
  rw [hg.windowKernel_mul_loops_mul, hCS, windowKernel,
    extendSubmodule_ker_of_mul_mul (hg.windowMatrix_mul_mul j)]
  rfl

end SatakeTheory.OneLabel
