import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.MatrixFactorization.Equivariant.Push
import Canon.OblomkovRozansky.Space

/-!
# The convolution of Oblomkov and Rozansky

The projections `π₁₂, π₂₃, π₁₃ : 𝒳_3 → 𝒳_2` forget one of the three copies of `G × 𝔫`.  Two
factorizations of the potential of `𝒳_2` pull back along `π₁₂` and `π₂₃`, their tensor product is
a factorization of the potential pulled back along `π₁₃`, and the derived quotient by the middle
copy of `B`, pushed forward along `π₁₃`, is their convolution.

## Main definitions

* `OblomkovRozansky.forgetCopy n ℓ k`: the projection `𝒳_(ℓ+1) → 𝒳_ℓ` that forgets the copy `k`.
* `OblomkovRozansky.convolutionObj`: the convolution of two factorizations.
* `OblomkovRozansky.convolution n`: the convolution on the homotopy categories.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- The points of one copy of `G × 𝔫`: the points of `𝒳_1` with vanishing matrix in `𝔤`. -/
def flagFibre (n : ℕ) : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 1) (ConfigPoint n 1) where
  carrier := {z | z.X = 0}
  smul_mem' s z (hz : z.X = 0) := by
    show (s • z).X = 0
    simp [smul_X, hz]

/-- Restriction of functions on `𝒳_1` to one copy of `G × 𝔫`. -/
def restrictFlag (n : ℕ) : (ConfigPoint n 1 → ℂ) →ₐ[ℂ] (flagFibre n → ℂ) :=
  AlgHom.mk' { toFun := fun a p => a p.1, map_one' := rfl, map_mul' := fun _ _ => rfl,
               map_zero' := rfl, map_add' := fun _ _ => rfl } fun _ _ => rfl

theorem restrictFlag_smul {a : ConfigPoint n 1 → ℂ} (k : Fin (ℓ + 1))
    (ha : a ∈ configRing n 1) :
    (fun p : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) × flagFibre n =>
      a (restrictHom (GL (Fin n) ℂ) n (innerCopy k) p.1 • p.2.1)) ∈
      prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n (ℓ + 1))
        ((configRing n 1).map (restrictFlag n)) := by
  suffices ∀ f ∈ prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n 1) (configRing n 1),
      (fun p : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) × flagFibre n =>
        f (restrictHom (GL (Fin n) ℂ) n (innerCopy k) p.1, p.2.1)) ∈
        prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n (ℓ + 1))
          ((configRing n 1).map (restrictFlag n)) from this _ (configRing_smul ha)
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact fst_mem_prodRing (mem_equivGroupRing_comp_restrictHom (innerCopy k) hc)
    · exact snd_mem_prodRing (b := restrictFlag n c) ⟨c, hc, rfl⟩
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- One copy of `G × 𝔫` is an affine variety. -/
theorem isCoordinateRing_restrictFlag :
    IsCoordinateRing ((configRing n 1).map (restrictFlag n)) :=
  isCoordinateRing_configRing.restrict Subtype.val_injective (fun _ => Iff.rfl) fun z h =>
    ⟨⟨z, Matrix.ext fun i j => h _ (X_mem_configRing i j) fun y => congrFun (congrFun y.2 i) j⟩, rfl⟩

/-- The fibre `G × 𝔫` of the projection that forgets the copy `k`, with the action through that
copy of the Borel subgroup. -/
def copyFibre (n ℓ : ℕ) (k : Fin (ℓ + 1)) :
    BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n (ℓ + 1) where
  Point := flagFibre n
  action := MulAction.compHom (flagFibre n) (restrictHom (GL (Fin n) ℂ) n (innerCopy k))
  ring := (configRing n 1).map (restrictFlag n)
  variety := isCoordinateRing_restrictFlag
  regular_inv _ := regularFunctions_inv_mem
  regular_smul := by
    rintro a ⟨b, hb, rfl⟩
    exact restrictFlag_smul k hb

/-- A point of `𝒳_(ℓ+1)` as a point of `𝒳_ℓ` and one of the copy `k`. -/
def splitCopy (k : Fin (ℓ + 1)) : ConfigPoint n (ℓ + 1) ≃ ConfigPoint n ℓ × flagFibre n where
  toFun z := (⟨z.X, fun j => z.g (k.succAbove j), fun j => z.Y (k.succAbove j),
      fun j => z.Y_strict _⟩,
    ⟨⟨0, fun _ => z.g k, fun _ => z.Y k, fun _ => z.Y_strict k⟩, rfl⟩)
  invFun p := ⟨p.1.X, Fin.insertNth k (p.2.1.g 0) p.1.g, Fin.insertNth k (p.2.1.Y 0) p.1.Y,
    fun j => by
      cases j using Fin.succAboveCases k with
      | x => simpa using p.2.1.Y_strict 0
      | p j => simpa using p.1.Y_strict j⟩
  left_inv z := by
    refine ConfigPoint.ext rfl ?_ ?_ <;>
    · funext j
      cases j using Fin.succAboveCases k with
      | x => simp
      | p j => simp
  right_inv p := by
    refine Prod.ext (ConfigPoint.ext rfl ?_ ?_)
      (Subtype.ext (ConfigPoint.ext p.2.2.symm ?_ ?_))
    · funext j; simp
    · funext j; simp
    · funext j; rw [Subsingleton.elim j 0]; simp
    · funext j; rw [Subsingleton.elim j 0]; simp

theorem splitCopy_symm_mem {a : ConfigPoint n (ℓ + 1) → ℂ} (k : Fin (ℓ + 1))
    (ha : a ∈ configRing n (ℓ + 1)) :
    (fun p => a ((splitCopy k).symm p)) ∈
      prodRing (configRing n ℓ) ((configRing n 1).map (restrictFlag n)) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨⟨i, j⟩, rfl⟩ | ⟨⟨c, i, j⟩, rfl⟩) | ⟨c, rfl⟩) | ⟨⟨c, i, j⟩, rfl⟩
    · exact fst_mem_prodRing (X_mem_configRing i j)
    all_goals
      cases c using Fin.succAboveCases k with
      | x =>
        simp only [splitCopy, Equiv.coe_fn_symm_mk, Fin.insertNth_apply_same]
        first
          | exact snd_mem_prodRing (b := restrictFlag n fun z => (z.g 0).val i j)
              (Subalgebra.mem_map.2 ⟨_, g_mem_configRing 0 i j, rfl⟩)
          | exact snd_mem_prodRing (b := restrictFlag n fun z => ((z.g 0).val.det)⁻¹)
              (Subalgebra.mem_map.2 ⟨_, detInv_mem_configRing 0, rfl⟩)
          | exact snd_mem_prodRing (b := restrictFlag n fun z => z.Y 0 i j)
              (Subalgebra.mem_map.2 ⟨_, Y_mem_configRing 0 i j, rfl⟩)
      | p c =>
        simp only [splitCopy, Equiv.coe_fn_symm_mk, Fin.insertNth_apply_succAbove]
        first
          | exact fst_mem_prodRing (g_mem_configRing c i j)
          | exact fst_mem_prodRing (detInv_mem_configRing c)
          | exact fst_mem_prodRing (Y_mem_configRing c i j)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem splitCopy_mem {f : ConfigPoint n ℓ × flagFibre n → ℂ} (k : Fin (ℓ + 1))
    (hf : f ∈ prodRing (configRing n ℓ) ((configRing n 1).map (restrictFlag n))) :
    (fun z => f (splitCopy k z)) ∈ configRing n (ℓ + 1) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    · induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨c, rfl⟩) | ⟨q, rfl⟩
        · exact X_mem_configRing q.1 q.2
        · exact g_mem_configRing (k.succAbove q.1) q.2.1 q.2.2
        · exact detInv_mem_configRing (k.succAbove c)
        · exact Y_mem_configRing (k.succAbove q.1) q.2.1 q.2.2
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    · induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨c, rfl⟩) | ⟨q, rfl⟩
        · exact Subalgebra.zero_mem _
        · exact g_mem_configRing k q.2.1 q.2.2
        · exact detInv_mem_configRing k
        · exact Y_mem_configRing k q.2.1 q.2.2
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The projection `𝒳_(ℓ+1) → 𝒳_ℓ` that forgets the copy `k` of `G × 𝔫`.

See more: oblomkov-rozansky-knot-homology-sheaves p.47, the projections `π₁₂, π₂₃, π₁₃` for `ℓ = 2` -/
def forgetCopy (n ℓ : ℕ) (k : Fin (ℓ + 1)) :
    (configurationSpace n (ℓ + 1)).Projection (configurationSpace n ℓ) where
  copy := k
  fibre := copyFibre n ℓ k
  equiv := splitCopy k
  equiv_smul h z := by
    refine Prod.ext rfl (Subtype.ext (ConfigPoint.ext ?_ ?_ ?_))
    · show (0 : Matrix (Fin n) (Fin n) ℂ) =
        (_ : ℂ) • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _)
      simp
    all_goals rfl
  ring_iff a := ⟨splitCopy_symm_mem k, fun h => by
    have h' := splitCopy_mem k h
    exact (funext fun w => congrArg a ((splitCopy k).symm_apply_apply w) :
      (fun w => a ((splitCopy k).symm (splitCopy k w))) = a) ▸ h'⟩

/-- The projection `π₁₂ : 𝒳_3 → 𝒳_2`. -/
abbrev proj12 (n : ℕ) :
    BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2) :=
  (forgetCopy n 2 2).toMorphism

/-- The projection `π₂₃ : 𝒳_3 → 𝒳_2`. -/
abbrev proj23 (n : ℕ) :
    BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2) :=
  (forgetCopy n 2 0).toMorphism

/-- The projection `π₁₃ : 𝒳_3 → 𝒳_2`, which forgets the middle copy. -/
abbrev proj13 (n : ℕ) :
    (configurationSpace n 3).Projection (configurationSpace n 2) :=
  forgetCopy n 2 1

/-- The potentials pulled back along `π₁₂` and `π₂₃` add up to the one pulled back along `π₁₃`. -/
theorem potential_proj_add (n : ℕ) (z : (configurationSpace n 3).Point) :
    potential n ((proj12 n).toFun z) + potential n ((proj23 n).toFun z) =
      potential n ((proj13 n).toMorphism.toFun z) := by
  let A : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun k => (z.g k).val * z.Y k * ((z.g k)⁻¹).val
  show Matrix.trace (z.X * (A 0 - A 1)) + Matrix.trace (z.X * (A 1 - A 2)) =
    Matrix.trace (z.X * (A 0 - A 2))
  rw [← Matrix.trace_add, ← mul_add, sub_add_sub_cancel]

variable (X Y : MixedFactorization (configurationSpace n 2) (potential n))

/-- The tensor product of the pullbacks along `π₁₂` and `π₂₃`, a factorization of the potential
pulled back along `π₁₃`. -/
def convolutionKernel : MixedFactorization (configurationSpace n 3)
    fun z => potential n ((proj13 n).toMorphism.toFun z) :=
  EquivariantFactorization.ofPotentialEqObj (potential_proj_add n)
    (EquivariantFactorization.tensorObj ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj Y))

/-- The convolution of two factorizations of the potential of `𝒳_2`: the derived quotient of the
tensor product of their pullbacks by the middle copy of `B`, pushed forward along `π₁₃`.

See more: oblomkov-rozansky-knot-homology-sheaves p.47, the displayed definition of `⋆`
Convention: both factors are mixed factorizations for `G × B² × T_sc`, with representations of any dimension, as that of `⋆` may be infinite; if each has only the corrections `∂_l` and `∂_r` of the source, those of `⋆` are the ones displayed there (proved). -/
def convolutionObj : MixedFactorization (configurationSpace n 2) (potential n) :=
  (proj13 n).pushObj (convolutionKernel X Y)

/-- The total operator of a convolution is that of the tensor product of the pullbacks, on forms
on `𝒳_3` invariant under the torus of the middle copy. -/
theorem flatten_total_convolution
    {m : Finset (Root n 2) → (configurationSpace n 2).Point →
      (proj13 n).fibreModule (convolutionKernel X Y).rep}
    (hm : m ∈ (configurationSpace n 2).cochains
      ((proj13 n).fibreModule (convolutionKernel X Y).rep)) :
    (proj13 n).flattenFibre (convolutionKernel X Y).rep ((convolutionObj X Y).total m) =
      (convolutionKernel X Y).total ((proj13 n).flattenFibre (convolutionKernel X Y).rep m) :=
  (proj13 n).flatten_total (convolutionKernel X Y) hm

/-- The convolution on the homotopy category of factorizations of the potential of `𝒳_2`.

See more: oblomkov-rozansky-knot-homology-sheaves p.47, the displayed definition of `⋆`
Convention: on all mixed factorizations, with representations of any dimension, as for `convolutionObj`; the unit of `⋆` has corrections that mix the copies of `𝔫` if `n = 3` (proved). -/
def convolution (n : ℕ) :
    LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) ×
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) :=
  (proj12 n).pullbackHomotopy.prod (proj23 n).pullbackHomotopy ⋙
    EquivariantHomotopyCategory.tensor _ _ _ ⋙
    EquivariantHomotopyCategory.ofPotentialEq (potential_proj_add n) ⋙
    (proj13 n).pushHomotopy

theorem convolution_obj :
    (convolution n).obj ((CategoryTheory.Quotient.functor _).obj X,
        (CategoryTheory.Quotient.functor _).obj Y) =
      (CategoryTheory.Quotient.functor _).obj (convolutionObj X Y) :=
  rfl

end OblomkovRozansky
