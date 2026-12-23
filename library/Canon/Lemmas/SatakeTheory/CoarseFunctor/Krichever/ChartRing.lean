import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.TorsorOrder
import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.InvariantTheory.Comodule.Integral

/-!
# The functions of a system of sections

Let a torsor under an affine group `Spec H` on a curve be known only through the sections of its
associated bundles, expanded at one point: for every representation a space of vectors with entries
in a ring `K`, kept by maps of representations and by products.  The coordinates of these vectors
are functions on the trivial torsor over `K`.  They form an algebra with an action of the group,
whose invariants are the sections of the trivial bundle, and this algebra determines all sections.

## Main definitions

* `SatakeTheory.CoarseFunctor.SectionSystem`: sections of the bundles of all representations.
* `SatakeTheory.CoarseFunctor.SectionSystem.functions`: the algebra of their coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.SectionSystem.isStable_functions`: translation keeps the functions.
* `SatakeTheory.CoarseFunctor.SectionSystem.mem_sections_iff`: the functions determine the sections.
* `SatakeTheory.CoarseFunctor.SectionSystem.tmul_one_mem_iff`: the functions on the base.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra RightComodule

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type v} [CommRing K]
  [Algebra k K]

/-- The coordinate of a vector with entries in `K` along a functional, as a function on the trivial
torsor: `v ⊗ x` has the coordinate `x ⊗ S (ξ(v₀) v₁)`. -/
def coordinate {V : FDComod.{u, u} k H} (ξ : V →ₗ[k] k) : V ⊗[k] K →ₗ[k] K ⊗[k] H :=
  (TensorProduct.comm k H K).toLinearMap ∘ₗ (antipode k ∘ₗ FDComod.coeffMap V ξ).rTensor K

theorem coordinate_tmul {V : FDComod.{u, u} k H} (ξ : V →ₗ[k] k) (v : V) (x : K) :
    coordinate ξ (v ⊗ₜ x) = x ⊗ₜ antipode k (FDComod.coeffMap V ξ v) :=
  rfl

/-- The coordinate of a function on the base. -/
theorem coordinate_unit (ξ : (𝟙_ (FDComod.{u, u} k H) : FDComod.{u, u} k H) →ₗ[k] k)
    (hξ : ξ (1 : k) = 1) (x : K) : coordinate ξ ((1 : k) ⊗ₜ x) = x ⊗ₜ 1 := by
  have h : FDComod.coeffMap (𝟙_ (FDComod.{u, u} k H)) ξ (1 : k) = 1 := by
    refine (congrArg (fun t => TensorProduct.lid k H (ξ.rTensor H t))
      (FDComod.unitObj_coact_apply (1 : k))).trans ?_
    rw [LinearMap.rTensor_tmul, lid_tmul, hξ, one_smul]
  refine (coordinate_tmul _ _ _).trans ?_
  rw [h, antipode_one]

/-- Coefficients of a tensor product. -/
theorem coeffMap_tensor {V W : FDComod.{u, u} k H} (ξ : V →ₗ[k] k) (η : W →ₗ[k] k) (v : V) (w : W) :
    FDComod.coeffMap (V ⊗ W) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η) (v ⊗ₜ w) =
      FDComod.coeffMap V ξ v * FDComod.coeffMap W η w := by
  let ζ := LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η
  have key : ∀ (s : V ⊗[k] H) (t : W ⊗[k] H),
      TensorProduct.lid k H (ζ.rTensor H (FDComod.mulTensor k V W H (s ⊗ₜ t))) =
        TensorProduct.lid k H (ξ.rTensor H s) * TensorProduct.lid k H (η.rTensor H t) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy, add_mul]
    | tmul v a =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy, mul_add]
      | tmul w b => simp [ζ, mul_smul, smul_comm (ξ v)]
  exact (congrArg (fun t => TensorProduct.lid k H (ζ.rTensor H t))
    (FDComod.tensorCoact_tmul V W v w)).trans (key _ _)

/-- Coordinates of a product. -/
theorem coordinate_mul {V W : FDComod.{u, u} k H} (ξ : V →ₗ[k] k) (η : W →ₗ[k] k) (x : V ⊗[k] K)
    (y : W ⊗[k] K) : coordinate ξ x * coordinate η y =
      coordinate (V := V ⊗ W) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η)
        (FDComod.mulTensor k V W K (x ⊗ₜ y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_tmul, map_add, add_mul, hx, hx']
  | tmul v a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [tmul_add, map_add, mul_add, hy, hy']
    | tmul w b =>
      rw [FDComod.mulTensor_tmul]
      refine Eq.trans ?_ (coordinate_tmul _ _ _).symm
      rw [coeffMap_tensor, antipode_mul_distrib, coordinate_tmul, coordinate_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]

/-- **Sections of the bundles of all representations** of `Spec H`, as vectors with entries in `K`.
They are kept by maps of representations and by products. -/
structure SectionSystem (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] (K : Type v)
    [CommRing K] [Algebra k K] where
  /-- The sections of the bundle of a representation. -/
  sections (V : FDComod.{u, u} k H) : Submodule k (V ⊗[k] K)
  map_mem {V W : FDComod.{u, u} k H} (f : V ⟶ W) {x : V ⊗[k] K} (hx : x ∈ sections V) :
    (FDComod.Hom.toLinearMap f).rTensor K x ∈ sections W
  mul_mem {V W : FDComod.{u, u} k H} {x : V ⊗[k] K} {y : W ⊗[k] K} (hx : x ∈ sections V)
    (hy : y ∈ sections W) : FDComod.mulTensor k V W K (x ⊗ₜ y) ∈ sections (V ⊗ W)
  one_mem : (1 : k) ⊗ₜ (1 : K) ∈ sections (𝟙_ (FDComod.{u, u} k H))

/-- Coordinates along a basis are those of the matrix of coefficients. -/
theorem coordinate_coord {n : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin n) k V) (i : Fin n)
    (x : V ⊗[k] K) : coordinate (b.coord i) x =
      colCoord k (FDComod.coeff V b) (fun j => FDComod.coordTensor b K j x) i := by
  have h : ∀ j, FDComod.coeffMap V (b.coord i) (b j) = FDComod.coeff V b i j := fun j => rfl
  conv_lhs => rw [← FDComod.sum_basis_tmul_coordTensor b x, map_sum]
  simp only [coordinate_tmul, h, colCoord, Matrix.mulVec, dotProduct, groupMatrixInv,
    Matrix.of_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- A coordinate is a combination of those along a basis. -/
theorem coordinate_eq_sum {n : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin n) k V)
    (ξ : V →ₗ[k] k) (x : V ⊗[k] K) : coordinate ξ x = ∑ i, ξ (b i) • coordinate (b.coord i) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy]
  | tmul v a =>
    have h : FDComod.coeffMap V ξ v = ∑ i, ξ (b i) • FDComod.coeffMap V (b.coord i) v := by
      simp only [FDComod.coeffMap_apply]
      induction V.coact v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy]
      | tmul w y =>
        simp only [LinearMap.rTensor_tmul, lid_tmul, smul_smul, ← Finset.sum_smul]
        conv_lhs => rw [← b.sum_repr w, map_sum]
        simp [mul_comm]
    simp only [coordinate_tmul, h, map_sum, map_smul, tmul_sum, tmul_smul]

namespace SectionSystem

variable (L : SectionSystem k H K)

/-- The coordinates of the sections. -/
def coordinates : Submonoid (K ⊗[k] H) where
  carrier := {z | ∃ (V : FDComod.{u, u} k H) (ξ : V →ₗ[k] k),
    ∃ x ∈ L.sections V, coordinate ξ x = z}
  one_mem' := ⟨𝟙_ _, LinearMap.id, _, L.one_mem, coordinate_unit _ rfl 1⟩
  mul_mem' := by
    rintro _ _ ⟨V, ξ, x, hx, rfl⟩ ⟨W, η, y, hy, rfl⟩
    exact ⟨V ⊗ W, _, _, L.mul_mem hx hy, (coordinate_mul ξ η x y).symm⟩

/-- **The functions of the system**: sums of coordinates of sections. -/
def functions : Subalgebra k (K ⊗[k] H) :=
  Algebra.adjoin k L.coordinates

theorem toSubmodule_functions : Subalgebra.toSubmodule L.functions =
    Submodule.span k (L.coordinates : Set (K ⊗[k] H)) := by
  rw [functions, Algebra.adjoin_eq_span, Submonoid.closure_eq]

variable {L}

theorem coordinate_mem {V : FDComod.{u, u} k H} (ξ : V →ₗ[k] k) {x : V ⊗[k] K}
    (hx : x ∈ L.sections V) : coordinate ξ x ∈ L.functions :=
  Algebra.subset_adjoin ⟨V, ξ, x, hx, rfl⟩

/-- A linear map of the entries that keeps the sections keeps the functions. -/
theorem rTensor_mem {D : K →ₗ[k] K} (hD : ∀ (V : FDComod.{u, u} k H), ∀ x ∈ L.sections V,
    D.lTensor V x ∈ L.sections V) {z : K ⊗[k] H} (hz : z ∈ L.functions) :
    D.rTensor H z ∈ L.functions := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_functions] at hz
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx a
  | mem z hz =>
    obtain ⟨V, ξ, x, hx, rfl⟩ := hz
    have h : ∀ x : V ⊗[k] K, D.rTensor H (coordinate ξ x) = coordinate ξ (D.lTensor V x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v a => rfl
    rw [h]
    exact coordinate_mem ξ (hD V x hx)

variable (L)

/-- Translation keeps the functions. -/
theorem isStable_functions :
    (cofree k H K).IsStable (Subalgebra.toSubmodule L.functions) := by
  intro z hz
  rw [toSubmodule_functions] at hz
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem z hz =>
    obtain ⟨V, ξ, x, hx, rfl⟩ := hz
    let b := Module.finBasis k V
    rw [coordinate_eq_sum b, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, coordinate_coord, cofree_coact_colCoord (FDComod.isComatrix_coeff V b)]
    refine Submodule.smul_mem _ _ (sum_mem fun l _ => ?_)
    rw [← coordinate_coord]
    exact ⟨⟨_, coordinate_mem (b.coord l) hx⟩ ⊗ₜ _, rfl⟩

end SectionSystem

section Average

variable {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
include hμ

/-- Averaged products of two matrices of coefficients. -/
theorem sum_integral_smul {m n : ℕ} {c : Fin n → Fin n → H} {d : Fin m → Fin m → H}
    (hc : FDComod.IsComatrix (k := k) c) (hd : FDComod.IsComatrix (k := k) d) (p i : Fin n)
    (s q : Fin m) : ∑ l, μ (c l i * antipode k (d s q)) • c p l =
      ∑ r, μ (c p i * antipode k (d s r)) • d r q := by
  have h : ∀ r, μ (c p i * antipode k (d s r)) • (1 : H) =
      ∑ q', ∑ l, μ (c l i * antipode k (d s q')) • (c p l * antipode k (d q' r)) := fun r => by
    rw [← hμ.contract, Bialgebra.comul_mul, hc.1,
      Hopf.comul_antipode_eq_sum Finset.univ (fun l => d s l) (fun l => d l r) (hd.1 s r),
      Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  have h' : ∀ r, μ (c p i * antipode k (d s r)) • d r q =
      ∑ q', ∑ l, μ (c l i * antipode k (d s q')) • (c p l * (antipode k (d q' r) * d r q)) :=
    fun r => by
      conv_lhs => rw [← one_mul (d r q), ← smul_mul_assoc, h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_mul_assoc, mul_assoc]
  simp only [h']
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Fin n)),
    ← Finset.smul_sum, ← Finset.mul_sum, hd.sum_antipode_mul]
  simp

/-- Averages of the functions of the system against a representation are sections. -/
theorem SectionSystem.sum_legContract_mem (L : SectionSystem k H K) {n : ℕ} {V : FDComod.{u, u} k H}
    (b : Module.Basis (Fin n) k V) (i : Fin n) {z : K ⊗[k] H} (hz : z ∈ L.functions) :
    ∑ p, b p ⊗ₜ legContract μ (z * groupMatrix k K (FDComod.coeff V b) p i) ∈ L.sections V := by
  rw [← Subalgebra.mem_toSubmodule, L.toSubmodule_functions] at hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [add_mul, map_add, tmul_add, Finset.sum_add_distrib]
    exact add_mem hx hy
  | smul a x _ hx =>
    simp only [smul_mul_assoc, map_smul, tmul_smul, ← Finset.smul_sum]
    exact Submodule.smul_mem _ _ hx
  | mem z hz =>
    obtain ⟨U, η, y, hy, rfl⟩ := hz
    let b' := Module.finBasis k U
    suffices h : ∀ s, ∑ p, b p ⊗ₜ legContract μ (coordinate (b'.coord s) y *
        groupMatrix k K (FDComod.coeff V b) p i) ∈ L.sections V by
      simp only [coordinate_eq_sum b' η, Finset.sum_mul, map_sum, tmul_sum]
      rw [Finset.sum_comm]
      refine sum_mem fun s _ => ?_
      simp only [smul_mul_assoc, map_smul, tmul_smul, ← Finset.smul_sum]
      exact Submodule.smul_mem _ _ (h s)
    intro s
    -- the average is the image under a map of representations
    let g : U →ₗ[k] V := b'.constr k fun q =>
      ∑ p, μ (FDComod.coeff V b p i * antipode k (FDComod.coeff U b' s q)) • b p
    have hg : ∀ q, g (b' q) =
        ∑ p, μ (FDComod.coeff V b p i * antipode k (FDComod.coeff U b' s q)) • b p :=
      b'.constr_basis k _
    have hcomm : V.coact ∘ₗ g = g.rTensor H ∘ₗ U.coact := b'.ext fun q => by
      have h₁ : V.coact (g (b' q)) = ∑ m, b m ⊗ₜ ∑ p, μ (FDComod.coeff V b p i *
          antipode k (FDComod.coeff U b' s q)) • FDComod.coeff V b m p := by
        simp only [hg, map_sum, map_smul, FDComod.coact_basis, tmul_sum, tmul_smul, Finset.smul_sum]
        exact Finset.sum_comm
      have h₂ : g.rTensor H (U.coact (b' q)) = ∑ m, b m ⊗ₜ ∑ r, μ (FDComod.coeff V b m i *
          antipode k (FDComod.coeff U b' s r)) • FDComod.coeff U b' r q := by
        simp only [FDComod.coact_basis, map_sum, LinearMap.rTensor_tmul, hg, sum_tmul, tmul_sum,
          smul_tmul]
        exact Finset.sum_comm
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      simp only [sum_integral_smul hμ (FDComod.isComatrix_coeff V b)
        (FDComod.isComatrix_coeff U b')]
    have h := L.map_mem (FDComod.ofHom g hcomm) hy
    rw [FDComod.toLinearMap_ofHom, ← FDComod.sum_basis_tmul_coordTensor b' y, map_sum] at h
    refine (congrArg (· ∈ L.sections V) ?_).mp h
    have hz : ∀ p, legContract μ (coordinate (b'.coord s) y *
        groupMatrix k K (FDComod.coeff V b) p i) = ∑ q, μ (FDComod.coeff V b p i *
          antipode k (FDComod.coeff U b' s q)) • FDComod.coordTensor b' K q y := fun p => by
      rw [coordinate_coord, colCoord, Matrix.mulVec, dotProduct, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [groupMatrixInv, groupMatrix, mul_comm]
    simp only [LinearMap.rTensor_tmul, hg, hz, sum_tmul, tmul_sum, smul_tmul]
    exact Finset.sum_comm

/-- **Sections are the vectors whose coordinates are functions of the system.** -/
theorem SectionSystem.mem_sections_iff (L : SectionSystem k H K) {n : ℕ} {V : FDComod.{u, u} k H}
    (b : Module.Basis (Fin n) k V) {x : V ⊗[k] K} :
    x ∈ L.sections V ↔ ∀ i, coordinate (b.coord i) x ∈ L.functions := by
  refine ⟨fun hx i => coordinate_mem _ hx, fun hx => ?_⟩
  have h := sum_mem fun i (_ : i ∈ Finset.univ) => L.sum_legContract_mem hμ b i (hx i)
  refine (congrArg (· ∈ L.sections V) ?_).mp h
  rw [Finset.sum_comm]
  conv_rhs => rw [← FDComod.sum_basis_tmul_coordTensor b x]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← tmul_sum, ← map_sum]
  have h := congrFun (Matrix.mulVec_mulVec (fun j => FDComod.coordTensor b K j x ⊗ₜ[k] (1 : H))
    (groupMatrix k K (FDComod.coeff V b)) (groupMatrixInv k K (FDComod.coeff V b))) p
  rw [groupMatrix_mul_inv (FDComod.isComatrix_coeff V b), Matrix.one_mulVec] at h
  have h' : ∑ i, coordinate (b.coord i) x * groupMatrix k K (FDComod.coeff V b) p i =
      FDComod.coordTensor b K p x ⊗ₜ 1 := by
    rw [← h, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [coordinate_coord, mul_comm]; rfl
  rw [h', legContract_tmul, hμ.map_one, one_smul]

/-- **Functions of the base**: those of the system are the sections of the trivial bundle. -/
theorem SectionSystem.tmul_one_mem_iff (L : SectionSystem k H K) {z : K} :
    z ⊗ₜ 1 ∈ L.functions ↔ (1 : k) ⊗ₜ z ∈ L.sections (𝟙_ (FDComod.{u, u} k H)) := by
  let b : Module.Basis (Fin 1) k (𝟙_ (FDComod.{u, u} k H) : FDComod.{u, u} k H) :=
    Module.Basis.singleton (Fin 1) k
  have h : ∀ i, coordinate (V := 𝟙_ (FDComod.{u, u} k H)) (b.coord i) ((1 : k) ⊗ₜ z) = z ⊗ₜ 1 :=
    fun i => coordinate_unit _ (Module.Basis.singleton_repr (Fin 1) k 1 i) z
  refine Iff.trans ?_ (L.mem_sections_iff hμ b).symm
  simp only [h]
  exact ⟨fun h _ => h, fun h => h 0⟩

variable {n : ℕ} {V W : FDComod.{u, u} k H} (b : Module.Basis (Fin n) k V)

omit hμ in
/-- The sections of the bundle of a representation as columns, in a basis. -/
def SectionSystem.columns (L : SectionSystem k H K) : Submodule k (Fin n → K) :=
  (L.sections V).comap (∑ i, TensorProduct.mk k V K (b i) ∘ₗ LinearMap.proj i)

/-- Columns are sections if their coordinates are functions of the system. -/
theorem SectionSystem.mem_columns_iff (L : SectionSystem k H K) {v : Fin n → K} :
    v ∈ L.columns b ↔ ∀ i, colCoord k (FDComod.coeff V b) v i ∈ L.functions := by
  have h : (∑ i, TensorProduct.mk k V K (b i) ∘ₗ LinearMap.proj i) v = ∑ i, b i ⊗ₜ v i := by
    rw [LinearMap.sum_apply]
    rfl
  have h' : (fun j => FDComod.coordTensor b K j (∑ i, b i ⊗ₜ v i)) = v := funext fun j => by
    simp [FDComod.coordTensor_basis_tmul]
  rw [columns, Submodule.mem_comap, h, L.mem_sections_iff hμ b]
  simp only [coordinate_coord, h']

end Average

end SatakeTheory.CoarseFunctor
