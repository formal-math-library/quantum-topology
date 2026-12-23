/-
The algebra of a loop in the moduli algebra of GL_N is the reflection equation algebra.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.CoendExists
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.GeneralLinear
import Canon.Lemmas.QuantumGroup.ReflectionCoend.Bijective
import Canon.Lemmas.QuantumGroup.ReflectionCoend.CoendMatrices
import Canon.Lemmas.QuantumGroup.ReflectionCoend.InverseFamily
import Canon.Lemmas.QuantumGroup.ReflectionCoend.VectorLoop
import Canon.Lemmas.StatementNotions.TwistedTrace.FibreExists

/-!
# The algebra of a loop of a surface, for `GL_N`

The entries of the matrices of a loop `a i` or `b i` span a subalgebra of the moduli algebra.  At a
root of unity of odd order the matrix of the inverse loop on the vector representation of `GL_N`
makes it the reflection equation algebra.

* `QuantumGroup.ReflectionCoend.exists_algHom_loopEntries`: the isomorphism.
-/

open CategoryTheory MonoidalCategory TensorProduct ChainFactorization FurtherNotions.ModuliAlgebra
open ChainFactorization.ModuliGenerators (positiveLoops)
open FurtherTheory.CharacterVariety QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open ShortProofs ShortProofs.CharacterVariety.Model StatementNotions.TwistedTrace
open ShortProofs.CharacterVariety.Vacuum (loopEntries)

noncomputable section

namespace QuantumGroup.ReflectionCoend

section Inverse

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {R : RFamily G ℂ q} {B : Type*} [Ring B] [Algebra ℂ B]
  {X Y : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- The entries of the inverses of the matrices of a loop family lie in every subalgebra that
contains the entries of the matrices. -/
theorem entriesOf_inverse_mem (hR : IsRMatrixFamily R) (hX : IsLoopFamily R X)
    (hXY : ∀ V, X V * Y V = 1) {S : Subalgebra ℂ B} (hS : ∀ V ξ, entriesOf (X V) ξ ∈ S)
    (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (Y V) ξ ∈ S := by
  have hfin : ∀ V : FreeLusztigRep G ℂ q, Module.Finite ℂ V.obj.V := fun V => V.property.1
  choose Z hZ using fun V => exists_map_val_eq S (hS V)
  have hZX : IsLoopFamily R Z := isLoopFamily_of_map (F := S.val) Subtype.val_injective
    (by simpa only [hZ] using hX)
  obtain ⟨u, hu⟩ := hZX.isUnit hR (V := V)
  have h : Algebra.TensorProduct.map (AlgHom.id ℂ _) S.val u⁻¹.1 = Y V := by
    refine left_inv_eq_right_inv ?_ (hXY V)
    rw [← hZ V, ← map_mul, ← hu, u.inv_mul, map_one]
  rw [← h, entriesOf_map]
  exact (entriesOf u⁻¹.1 ξ).2

/-- The entries of the matrices of a loop family are a subalgebra. -/
theorem iSup_entrySpan_eq_top (hR : IsRMatrixFamily R) (hX : IsLoopFamily R X)
    (h : Algebra.adjoin ℂ {x | ∃ V ξ, entriesOf (X V) ξ = x} = ⊤) :
    ⨆ V, entrySpan (X V) = ⊤ := by
  let M : Submodule ℂ B := ⨆ V, entrySpan (X V)
  have hM : ∀ V ξ, entriesOf (X V) ξ ∈ M := fun V ξ =>
    le_iSup (fun V => entrySpan (X V)) V ⟨ξ, rfl⟩
  have h1 : (1 : B) ∈ M := by
    have h := hM (𝟙_ _) (unitFunctional G q)
    rwa [show entriesOf (X (𝟙_ _)) (unitFunctional G q) = 1 from
      entriesOf_unitFunctional hX.unit] at h
  have h2 : M * M ≤ M := by
    simp only [M, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
    exact fun V W => (entrySpan_tensorObj hR hX W V).ge.trans
      (le_iSup (fun V => entrySpan (X V)) (W ⊗ V))
  refine eq_top_iff.2 fun x _ => ?_
  have hle : Algebra.adjoin ℂ {x | ∃ V ξ, entriesOf (X V) ξ = x} ≤
      M.toSubalgebra h1 fun x y hx hy => h2 (Submodule.mul_mem_mul hx hy) :=
    Algebra.adjoin_le (by rintro _ ⟨V, ξ, rfl⟩; exact hM V ξ)
  exact hle (h ▸ Algebra.mem_top)

end Inverse

/-- The entries in a basis of the image of a matrix are the images of the entries. -/
theorem map_entryMatrix {ι M B B' : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M]
    [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B'] (b : Module.Basis ι ℂ M) (F : B →ₐ[ℂ] B')
    (m : Module.End ℂ M ⊗[ℂ] B) : (FurtherNotions.ModuliAlgebra.entryMatrix b m).map F =
      FurtherNotions.ModuliAlgebra.entryMatrix b (Algebra.TensorProduct.map (AlgHom.id ℂ _) F m) := by
  ext i j
  induction m with
  | zero => simp
  | tmul f a => simp [entryMatrix_tmul]
  | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy

variable {N g : ℕ} {q : ℂˣ}

/-- **The algebra of a loop is the reflection equation algebra**, at a root of unity of odd order:
the matrix of the inverse loop on the vector representation gives the isomorphism. -/
theorem exists_algHom_loopEntries (hG : (gl N).IsFrobeniusOrder q) {l : SurfaceLoop g}
    (hl : l ∈ positiveLoops g) :
    ∃ p : ReflectionAlgebra q N →ₐ[ℂ] moduliAlgebra (glData N q) g,
      Function.Injective p ∧ Subalgebra.toSubmodule p.range = loopEntries (glData N q) g l ∧
        (reflGen q N).map p = FurtherNotions.ModuliAlgebra.entryMatrix (revBasis N q)
          (loopMatrix (glData N q) g l.inv (glVector N q)) := by
  let D := glData N q
  let S := loopSubalgebra D g l
  have hfin : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.Finite ℂ V.obj.V := fun V => V.property.1
  have hR := isRMatrixFamily_rFamily D
  have hR' := hR.isRMatrixFamily_crossing false
  choose X hX using fun V => exists_map_val_eq S (T := loopMatrix D g l V)
    fun ξ => Algebra.subset_adjoin ⟨V, ξ, rfl⟩
  have hXl : IsLoopFamily (rFamily D) X := isLoopFamily_of_map (F := S.val) Subtype.val_injective
    (by simpa only [hX] using isLoopFamily_loopMatrix hl)
  choose u hu using fun V => hXl.isUnit hR (V := V)
  let Y : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] S := fun V => (u V)⁻¹.1
  have hXY : ∀ V, X V * Y V = 1 := fun V => hu V ▸ (u V).mul_inv
  have hYX : ∀ V, Y V * X V = 1 := fun V => hu V ▸ (u V).inv_mul
  have hY : IsLoopFamily (crossing (rFamily D) false) Y := isLoopFamily_inverse hR hXl hXY hYX
  have hval : ∀ V ξ, (entriesOf (X V) ξ : moduliAlgebra D g) = entriesOf (loopMatrix D g l V) ξ :=
    fun V ξ => by rw [← hX V, entriesOf_map]; rfl
  -- the entries of the inverses span the algebra of the loop
  have hgen : Algebra.adjoin ℂ {x | ∃ V ξ, entriesOf (Y V) ξ = x} = ⊤ := by
    refine eq_top_iff.2 (Algebra.adjoin_adjoin_coe_preimage.ge.trans (Algebra.adjoin_le ?_))
    rintro x ⟨V, ξ, hx⟩
    rw [← Subtype.ext ((hval V ξ).trans hx)]
    exact entriesOf_inverse_mem hR' hY hYX
      (S := Algebra.adjoin ℂ {x | ∃ V ξ, entriesOf (Y V) ξ = x})
      (fun V ξ => Algebra.subset_adjoin ⟨V, ξ, rfl⟩) V ξ
  -- the functionals, by the coend algebra of the reversed braiding
  have hfun : ∀ z : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.End ℂ V.obj.V,
      (∀ ⦃V W : FreeLusztigRep (gl N) ℂ q⦄ (f : V ⟶ W), f.hom.1 ∘ₗ z V = z W ∘ₗ f.hom.1) →
        ∃ χ : Module.Dual ℂ S, ∀ V ξ, χ (entriesOf (Y V) ξ) = ξ (z V) := fun z hz => by
    let _ : BraidedCategory (LocallyFiniteLusztigRep (gl N) ℂ q) := reversed D
    obtain ⟨A⟩ := nonempty_coendAlgebra (gl N) q
    let _ := monCoend A
    have hA := isLoopFamily_coend A (braidLin_reversed D)
    choose v hv using fun V => hA.isUnit hR' (V := V)
    have hZ := isLoopFamily_inverse hR' hA (Y := fun V => (v V)⁻¹.1)
      (fun V => hv V ▸ (v V).mul_inv) fun V => hv V ▸ (v V).inv_mul
    rw [crossing_crossing] at hZ
    obtain ⟨φ, hφ⟩ := exists_algHom_of_isLoopFamily hl hZ
    obtain ⟨χ, hχ⟩ := exists_functional_coend A D z hz
    refine ⟨χ ∘ₗ φ.toLinearMap, fun V ξ => (congrArg χ ?_).trans (hχ V ξ)⟩
    let F := Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) φ
    have h1 : F (X V) = (v V)⁻¹.1 := eq_of_entriesOf fun ξ => by
      rw [entriesOf_map, ← hφ]
      exact congrArg φ (Subtype.ext (hval V ξ))
    have h2 : F (Y V) = loopMat (𝟙 A.X) V := left_inv_eq_right_inv (by rw [← map_mul, hYX, map_one])
      (h1 ▸ hv V ▸ (v V).inv_mul)
    exact (entriesOf_map φ (Y V) ξ).symm.trans (congrArg (entriesOf · ξ) h2)
  obtain ⟨p, hp⟩ := exists_vectorLoop hR' isGlFamily_crossing hY
  have hb := bijective_of_isLoopFamily hG hY (iSup_entrySpan_eq_top hR' hY hgen) hp hfun
  refine ⟨S.val.comp p, Subtype.val_injective.comp hb.1, ?_, ?_⟩
  · rw [AlgHom.range_comp, (AlgHom.range_eq_top p).2 hb.2, Algebra.map_top, Subalgebra.range_val]
    exact toSubmodule_loopSubalgebra hl
  · have h : Algebra.TensorProduct.map (AlgHom.id ℂ _) S.val (Y (glVector N q)) =
        loopMatrix D g l.inv (glVector N q) := left_inv_eq_right_inv
      (by rw [← hX, ← map_mul, hYX, map_one]) (loopMatrix_mul_loopMatrix_inv l _)
    rw [← h, ← map_entryMatrix, ← hp]
    rfl

end QuantumGroup.ReflectionCoend
