import Canon.Lemmas.MatrixFactorization.Splitting
import Canon.Lemmas.Homology.Pieces

/-!
# The homology of a split complex of modules

For a split cochain complex of modules the matrix of the differential is an endomorphism
`Splitting.total` of the product of the summands, and the complex is isomorphic to the complex
that this endomorphism cuts out of the submodules `Splitting.piece k` of the elements
concentrated in the summands of degree `k` (`Splitting.isoOfPieces`). Hence its homology in
degree `i` is the module of the elements of `Splitting.piece i` killed by the matrix, modulo the
images of the elements of `Splitting.piece (i - 1)` (`Splitting.homologyEquiv`).
-/

open CategoryTheory

universe v u

namespace MatrixFactorization

namespace Splitting

variable {R : Type u} [Ring R] {X : CochainComplex (ModuleCat.{v} R) ℤ} {T : Type} [Fintype T]
  (S : Splitting X T)

/-- The matrix of the differential of a split complex of modules, as an endomorphism of the
product of the summands. -/
noncomputable def total : (∀ t, S.obj t) →ₗ[R] (∀ t, S.obj t) :=
  LinearMap.pi fun t' => ∑ t, (S.mat t t').hom ∘ₗ LinearMap.proj t

/-- The coordinates of the image of an element under the matrix of the differential. -/
theorem total_apply (x : ∀ t, S.obj t) (t' : T) :
    S.total x t' = ∑ t, (S.mat t t').hom (x t) := by
  simp [total]

/-- The elements of the product of the summands that are concentrated in the summands of
degree `k`. -/
def piece (k : ℤ) : Submodule R (∀ t, S.obj t) where
  carrier := {x | ∀ t, S.deg t ≠ k → x t = 0}
  add_mem' := by
    intro x y hx hy t ht
    rw [Pi.add_apply, hx t ht, hy t ht, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro r x hx t ht
    rw [Pi.smul_apply, hx t ht, smul_zero]

/-- The matrix of the differential raises the degree by one. -/
theorem total_mem_piece (k : ℤ) (x : ∀ t, S.obj t) (hx : x ∈ S.piece k) :
    S.total x ∈ S.piece (k + 1) := by
  intro t' ht'
  rw [total_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : S.deg t = k
  · rw [S.mat_eq_zero (by omega)]
    rfl
  · rw [hx t ht, map_zero]

/-- The matrix of the differential squares to zero. -/
theorem total_total (x : ∀ t, S.obj t) : S.total (S.total x) = 0 := by
  funext t''
  rw [total_apply]
  simp only [total_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h := congrArg (fun f : S.obj t ⟶ S.obj t'' => f.hom (x t)) (S.mat_comp_mat t t'')
  simpa using h

/-- The term of degree `k` of a split complex of modules is the module of the elements of the
product of the summands concentrated in degree `k`. -/
noncomputable def pieceEquiv (k : ℤ) : X.X k ≃ₗ[R] S.piece k where
  toFun x := ⟨fun t => (S.π k t).hom x, fun t ht => by
    show (S.π k t).hom x = 0
    rw [S.π_eq_zero k t (Ne.symm ht)]
    rfl⟩
  map_add' x y := Subtype.ext (funext fun t => map_add _ x y)
  map_smul' r x := Subtype.ext (funext fun t => map_smul _ r x)
  invFun y := ∑ t, (S.ι k t).hom (y.1 t)
  left_inv x := by
    have h := congrArg (fun f : X.X k ⟶ X.X k => f.hom x) (S.sum_π_ι k)
    simpa using h
  right_inv y := by
    refine Subtype.ext (funext fun t' => ?_)
    show (S.π k t').hom (∑ t, (S.ι k t).hom (y.1 t)) = y.1 t'
    rw [map_sum, Finset.sum_eq_single t']
    · by_cases hk : k = S.deg t'
      · have h := congrArg (fun f : S.obj t' ⟶ S.obj t' => f.hom (y.1 t')) (S.ι_π_self' hk)
        simpa using h
      · rw [S.π_eq_zero k t' hk, y.2 t' (Ne.symm hk)]
        rfl
    · intro t _ ht
      have h := congrArg (fun f : S.obj t ⟶ S.obj t' => f.hom (y.1 t)) (S.ι_π_of_ne k t t' ht)
      simpa using h
    · intro h
      exact absurd (Finset.mem_univ t') h

/-- A split complex of modules is isomorphic to the complex that the matrix of its differential
cuts out of the product of its summands. -/
noncomputable def isoOfPieces :
    X ≅ ModuleComplex.ofPieces S.total S.piece S.total_mem_piece
      (fun _ x _ => S.total_total x) :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (S.pieceEquiv k).toModuleIso) (by
    intro i j hij
    have hij' : i + 1 = j := hij
    subst hij'
    ext x
    refine Subtype.ext (funext fun t' => ?_)
    have h1 : ((ModuleComplex.ofPieces S.total S.piece S.total_mem_piece
        (fun _ x _ => S.total_total x)).d i (i + 1)).hom (S.pieceEquiv i x)
          = ⟨S.total (S.pieceEquiv i x).1, S.total_mem_piece i _ (S.pieceEquiv i x).2⟩ :=
      Subtype.ext (ModuleComplex.ofPieces_d_apply S.total S.piece S.total_mem_piece
        (fun _ x _ => S.total_total x) rfl (S.pieceEquiv i x))
    show (((ModuleComplex.ofPieces S.total S.piece S.total_mem_piece
        (fun _ x _ => S.total_total x)).d i (i + 1)).hom (S.pieceEquiv i x)).1 t'
      = (S.π (i + 1) t').hom ((X.d i (i + 1)).hom x)
    rw [h1]
    show S.total (S.pieceEquiv i x).1 t' = _
    rw [total_apply]
    symm
    have h := congrArg (fun f : X.X i ⟶ S.obj t' => f.hom x) (S.d_π i t')
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply] at h
    exact h)

/-- The homology in degree `i` of a split complex of modules: the elements of the product of the
summands that are concentrated in degree `i` and killed by the matrix of the differential, modulo
the images of the elements concentrated in degree `i - 1`. -/
noncomputable def homologyEquiv (i : ℤ) :
    X.homology i ≃ₗ[R]
      (↥(LinearMap.ker S.total ⊓ S.piece i) ⧸
        ((S.piece (i - 1)).map S.total).comap (LinearMap.ker S.total ⊓ S.piece i).subtype) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) i).mapIso
      S.isoOfPieces).toLinearEquiv.trans
    (ModuleComplex.ofPiecesHomologyEquiv S.total S.piece S.total_mem_piece
      (fun _ x _ => S.total_total x) i)

end Splitting

end MatrixFactorization
