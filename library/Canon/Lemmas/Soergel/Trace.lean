import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Canon.Soergel.Tensor
import Canon.Lemmas.Soergel.KoszulReindex
import Canon.Lemmas.Soergel.KoszulQuotient
import Canon.Lemmas.Soergel.FinsuppRegular
import Canon.Lemmas.Soergel.RightFree

/-!
# The trace property of triply graded homology

For two complexes `M`, `N` of graded bimodules over the polynomial ring `R` in `n` variables
that are free as right modules, the triply graded homology of `M ⊗_R N` is isomorphic to that
of `N ⊗_R M` (`Soergel.BimoduleComplex.tripleHomology_tensor_comm`).

The proof passes through the tensor product over the ground ring, seen as a complex of
bimodules over the polynomial ring in `n + n` variables (`Soergel.BimoduleComplex.boxtimes`):

* the operators `theta` of its last `n` variables are the relations of the tensor product over
  `R`, and they form a regular sequence when `M` is free as a right module, so that the triply
  graded homology of `boxtimes M N` is that of `M ⊗_R N` (`tripleHomology_boxtimes`);
* the symmetry `m ⊗ m' ↦ (-1)^(b b') m' ⊗ m` with the Koszul sign (`signedSwap`) exchanges the
  two blocks of variables of `boxtimes M N` and `boxtimes N M` up to sign and commutes with the
  differentials (`tripleHomology_boxtimes_comm`).
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### The tensor product over the ground ring as a complex of bimodules in `n + n` variables -/

/-- Two linear maps on the tensor product of the underlying modules of two complexes of graded
bimodules that agree on the pure tensors of homogeneous elements are equal. -/
theorem tensor_ext_of_piece {X : Type*} [AddCommGroup X] [Module k X]
    (M N : BimoduleComplex k n) {f g : M.carrier ⊗[k] N.carrier →ₗ[k] X}
    (h : ∀ (a b a' b' : ℤ) (m : M.carrier) (m' : N.carrier), m ∈ M.piece a b →
      m' ∈ N.piece a' b' → f (m ⊗ₜ[k] m') = g (m ⊗ₜ[k] m')) : f = g := by
  refine TensorProduct.ext ?_
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
  rintro ⟨a, b⟩ m hm
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => N.piece p.1 p.2) N.isInternal ?_
  rintro ⟨a', b'⟩ m' hm'
  exact h a b a' b' m m' hm hm'

/-- A pure tensor of homogeneous elements lies in the piece of the total bidegree. -/
theorem tmul_mem_tensorPiece (M N : BimoduleComplex k n) {a b a' b' : ℤ} {m : M.carrier}
    {m' : N.carrier} (hm : m ∈ M.piece a b) (hm' : m' ∈ N.piece a' b') :
    m ⊗ₜ[k] m' ∈ Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
      (fun p : ℤ × ℤ => N.piece p.1 p.2) (a + a', b + b') := by
  refine Submodule.subset_span ⟨(a, b), m, m', hm, ?_, rfl⟩
  have : ((a + a', b + b') : ℤ × ℤ) - (a, b) = (a', b') := by ext <;> simp
  rw [this]
  exact hm'

/-- A linear map that sends the pure tensors of homogeneous elements of total bidegree `c` into
a submodule sends the whole piece of bidegree `c` into it. -/
theorem map_tensorPiece_le {X : Type*} [AddCommGroup X] [Module k X]
    (M N : BimoduleComplex k n) (f : M.carrier ⊗[k] N.carrier →ₗ[k] X) (c : ℤ × ℤ)
    (S : Submodule k X)
    (h : ∀ (a b a' b' : ℤ) (m : M.carrier) (m' : N.carrier), m ∈ M.piece a b →
      m' ∈ N.piece a' b' → (a + a', b + b') = c → f (m ⊗ₜ[k] m') ∈ S) :
    ∀ t ∈ Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
      (fun p : ℤ × ℤ => N.piece p.1 p.2) c, f t ∈ S := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, m, m', hm, hm', rfl⟩ := ht
    refine h p.1 p.2 (c - p).1 (c - p).2 m m' hm hm' ?_
    ext <;> simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The tensor product over the ground ring of two complexes of graded bimodules over the
polynomial ring in `n` variables, as a complex of graded bimodules over the polynomial ring in
`n + n` variables.  The first `n` variables act on the left through the left action on the
first factor and on the right through the right action on the second factor; the last `n`
variables act on the left through the right action on the first factor and on the right
through the left action on the second factor.  So the operators `theta` of the last `n`
variables are the relations that are divided out in the tensor product over the polynomial
ring, and those of the first `n` variables induce the operators `theta` of that tensor
product. -/
def boxtimes (M N : BimoduleComplex k n) : BimoduleComplex k (n + n) where
  carrier := M.carrier ⊗[k] N.carrier
  xl := Fin.addCases (fun q => TensorProduct.map (M.xl q) LinearMap.id)
    (fun q => TensorProduct.map (M.xr q) LinearMap.id)
  xr := Fin.addCases (fun q => TensorProduct.map LinearMap.id (N.xr q))
    (fun q => TensorProduct.map LinearMap.id (N.xl q))
  xl_comm i j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;>
      refine TensorProduct.ext' fun m m' => ?_ <;>
      simp [M.xl_comm_apply, M.xr_comm_apply, M.xl_xr_comm_apply]
  xr_comm i j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;>
      refine TensorProduct.ext' fun m m' => ?_ <;>
      simp [N.xl_comm_apply, N.xr_comm_apply, N.xl_xr_comm_apply]
  xl_xr_comm i j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;>
      refine TensorProduct.ext' fun m m' => ?_ <;>
      simp
  piece a b := Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
    (fun p : ℤ × ℤ => N.piece p.1 p.2) (a, b)
  isInternal := Internal.isInternal_tensorPiece _ _ M.isInternal N.isInternal
  xl_mem i a b t ht := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left]
      refine map_tensorPiece_le M N _ (a, b) _ ?_ t ht
      intro a₁ b₁ a₂ b₂ m m' hm hm' hc
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      have := tmul_mem_tensorPiece M N (M.xl_mem i _ _ m hm) hm'
      have hc' : (a₁ + 2 + a₂, b₁ + b₂) = (a + 2, b) := by
        rw [Prod.mk.injEq] at hc ⊢; constructor <;> omega
      rwa [hc'] at this
    · rw [Fin.addCases_right]
      refine map_tensorPiece_le M N _ (a, b) _ ?_ t ht
      intro a₁ b₁ a₂ b₂ m m' hm hm' hc
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      have := tmul_mem_tensorPiece M N (M.xr_mem i _ _ m hm) hm'
      have hc' : (a₁ + 2 + a₂, b₁ + b₂) = (a + 2, b) := by
        rw [Prod.mk.injEq] at hc ⊢; constructor <;> omega
      rwa [hc'] at this
  xr_mem i a b t ht := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left]
      refine map_tensorPiece_le M N _ (a, b) _ ?_ t ht
      intro a₁ b₁ a₂ b₂ m m' hm hm' hc
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      have := tmul_mem_tensorPiece M N hm (N.xr_mem i _ _ m' hm')
      have hc' : (a₁ + (a₂ + 2), b₁ + b₂) = (a + 2, b) := by
        rw [Prod.mk.injEq] at hc ⊢; constructor <;> omega
      rwa [hc'] at this
    · rw [Fin.addCases_right]
      refine map_tensorPiece_le M N _ (a, b) _ ?_ t ht
      intro a₁ b₁ a₂ b₂ m m' hm hm' hc
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      have := tmul_mem_tensorPiece M N hm (N.xl_mem i _ _ m' hm')
      have hc' : (a₁ + (a₂ + 2), b₁ + b₂) = (a + 2, b) := by
        rw [Prod.mk.injEq] at hc ⊢; constructor <;> omega
      rwa [hc'] at this
  d := tensorD M N
  d_xl i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left]
      refine TensorProduct.ext' fun m m' => ?_
      have h := LinearMap.congr_fun (M.sign_comp_xl i) m
      simp only [LinearMap.coe_comp, Function.comp_apply] at h
      simp [tensorD, M.d_xl_apply, h]
    · rw [Fin.addCases_right]
      refine TensorProduct.ext' fun m m' => ?_
      have h := LinearMap.congr_fun (M.sign_comp_xr i) m
      simp only [LinearMap.coe_comp, Function.comp_apply] at h
      simp [tensorD, M.d_xr_apply, h]
  d_xr i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.addCases_left]
      refine TensorProduct.ext' fun m m' => ?_
      simp [tensorD, N.d_xr_apply]
    · rw [Fin.addCases_right]
      refine TensorProduct.ext' fun m m' => ?_
      simp [tensorD, N.d_xl_apply]
  d_mem a b t ht := by
    refine map_tensorPiece_le M N _ (a, b) _ ?_ t ht
    intro a₁ b₁ a₂ b₂ m m' hm hm' hc
    rw [tensorD, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply]
    refine add_mem ?_ ?_
    · have := tmul_mem_tensorPiece M N (M.d_mem _ _ m hm) hm'
      have hc' : (a₁ + a₂, b₁ + 1 + b₂) = (a, b + 1) := by
        rw [Prod.mk.injEq] at hc ⊢; constructor <;> omega
      rwa [hc'] at this
    · have := tmul_mem_tensorPiece M N (M.sign_mem hm) (N.d_mem _ _ m' hm')
      have hc' : (a₁ + a₂, b₁ + (b₂ + 1)) = (a, b + 1) := by
        rw [Prod.mk.injEq] at hc ⊢; constructor <;> omega
      rwa [hc'] at this
  d_comp_d := tensorD_comp_tensorD M N

/-! ### The relations of the tensor product over the polynomial ring -/

/-- The operator `m ⊗ m' ↦ m x_q ⊗ m' - m ⊗ x_q m'` on the tensor product over the ground ring:
its image is divided out in the tensor product over the polynomial ring. -/
def innerTheta (M N : BimoduleComplex k n) (q : Fin n) :
    M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier :=
  TensorProduct.map (M.xr q) LinearMap.id - TensorProduct.map LinearMap.id (N.xl q)

/-- The operator `m ⊗ m' ↦ x_q m ⊗ m' - m ⊗ m' x_q` on the tensor product over the ground ring:
it induces the operator `theta` of the tensor product over the polynomial ring. -/
def outerTheta (M N : BimoduleComplex k n) (q : Fin n) :
    M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier :=
  TensorProduct.map (M.xl q) LinearMap.id - TensorProduct.map LinearMap.id (N.xr q)

theorem boxtimes_theta_castAdd (M N : BimoduleComplex k n) (q : Fin n) :
    (boxtimes M N).theta (Fin.castAdd n q) = outerTheta M N q := by
  have h1 : (boxtimes M N).xl (Fin.castAdd n q) = TensorProduct.map (M.xl q) LinearMap.id :=
    Fin.addCases_left
      (motive := fun _ => M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier)
      (left := fun q => TensorProduct.map (M.xl q) LinearMap.id)
      (right := fun q => TensorProduct.map (M.xr q) LinearMap.id) q
  have h2 : (boxtimes M N).xr (Fin.castAdd n q) = TensorProduct.map LinearMap.id (N.xr q) :=
    Fin.addCases_left
      (motive := fun _ => M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier)
      (left := fun q => TensorProduct.map LinearMap.id (N.xr q))
      (right := fun q => TensorProduct.map LinearMap.id (N.xl q)) q
  rw [theta, h1, h2]
  rfl

theorem boxtimes_theta_natAdd (M N : BimoduleComplex k n) (q : Fin n) :
    (boxtimes M N).theta (Fin.natAdd n q) = innerTheta M N q := by
  have h1 : (boxtimes M N).xl (Fin.natAdd n q) = TensorProduct.map (M.xr q) LinearMap.id :=
    Fin.addCases_right
      (motive := fun _ => M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier)
      (left := fun q => TensorProduct.map (M.xl q) LinearMap.id)
      (right := fun q => TensorProduct.map (M.xr q) LinearMap.id) q
  have h2 : (boxtimes M N).xr (Fin.natAdd n q) = TensorProduct.map LinearMap.id (N.xl q) :=
    Fin.addCases_right
      (motive := fun _ => M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier)
      (left := fun q => TensorProduct.map LinearMap.id (N.xr q))
      (right := fun q => TensorProduct.map LinearMap.id (N.xl q)) q
  rw [theta, h1, h2]
  rfl

theorem innerTheta_tmul (M N : BimoduleComplex k n) (q : Fin n) (m : M.carrier)
    (m' : N.carrier) :
    innerTheta M N q (m ⊗ₜ[k] m') = M.xr q m ⊗ₜ[k] m' - m ⊗ₜ[k] N.xl q m' := by
  simp [innerTheta]

theorem outerTheta_tmul (M N : BimoduleComplex k n) (q : Fin n) (m : M.carrier)
    (m' : N.carrier) :
    outerTheta M N q (m ⊗ₜ[k] m') = M.xl q m ⊗ₜ[k] m' - m ⊗ₜ[k] N.xr q m' := by
  simp [outerTheta]

/-- The relations of the tensor product over the polynomial ring are the images of the
operators `innerTheta`. -/
theorem tensorKer_eq_iSup_range_innerTheta (M N : BimoduleComplex k n) :
    tensorKer M N = ⨆ s : Fin n, LinearMap.range (innerTheta M N s) := by
  apply le_antisymm
  · rw [tensorKer, Submodule.span_le]
    rintro _ ⟨i, m, m', rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨m ⊗ₜ[k] m', innerTheta_tmul M N i m m'⟩
  · refine iSup_le fun s => ?_
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m m' =>
      rw [innerTheta_tmul]
      exact Submodule.subset_span ⟨s, m, m', rfl⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

section Transport

variable {W N' : Type} [AddCommGroup W] [Module k W] [AddCommGroup N'] [Module k N']
  {ι : Type} [DecidableEq ι]

/-- Moving a change of the index through the isomorphism `(ι →₀ W) ⊗ N' = ι →₀ W ⊗ N'`. -/
theorem finsuppLeft_lmapDomain_tmul (f : ι → ι) (p : ι →₀ W) (m' : N') :
    TensorProduct.finsuppLeft k k W N' ι (Finsupp.lmapDomain W k f p ⊗ₜ[k] m') =
      Finsupp.lmapDomain (W ⊗[k] N') k f
        (TensorProduct.finsuppLeft k k W N' ι (p ⊗ₜ[k] m')) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | single a w =>
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      TensorProduct.finsuppLeft_apply_tmul]

/-- Moving an endomorphism of the second factor through the isomorphism
`(ι →₀ W) ⊗ N' = ι →₀ W ⊗ N'`. -/
theorem finsuppLeft_tmul_apply_map (g : N' →ₗ[k] N') (p : ι →₀ W) (m' : N') :
    TensorProduct.finsuppLeft k k W N' ι (p ⊗ₜ[k] g m') =
      Finsupp.mapRange.linearMap (LinearMap.lTensor W g)
        (TensorProduct.finsuppLeft k k W N' ι (p ⊗ₜ[k] m')) := by
  ext β
  simp [TensorProduct.finsuppLeft_apply_tmul_apply]

end Transport

/-- The operators `innerTheta` form a regular sequence when `M` is free as a right module. -/
theorem innerTheta_regular (M N : BimoduleComplex k n) (hM : M.RightFree) (j : Fin n)
    (g : M.carrier ⊗[k] N.carrier)
    (hg : innerTheta M N j g ∈ ⨆ s ∈ Finset.Ioi j, LinearMap.range (innerTheta M N s)) :
    g ∈ ⨆ s ∈ Finset.Ioi j, LinearMap.range (innerTheta M N s) := by
  obtain ⟨W, _, _, e, he⟩ := hM
  let Φ : M.carrier ⊗[k] N.carrier ≃ₗ[k] ((Fin n →₀ ℕ) →₀ (W ⊗[k] N.carrier)) :=
    (TensorProduct.congr e (LinearEquiv.refl k N.carrier)).trans
      (TensorProduct.finsuppLeft k k W N.carrier (Fin n →₀ ℕ))
  let A : Fin n → (W ⊗[k] N.carrier) →ₗ[k] (W ⊗[k] N.carrier) :=
    fun s => LinearMap.lTensor W (N.xl s)
  have hA : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i := by
    intro i j
    simp only [A]
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, N.xl_comm]
  have hΦ : ∀ s, Φ.toLinearMap ∘ₗ innerTheta M N s = shiftSub A s ∘ₗ Φ.toLinearMap := by
    intro s
    refine TensorProduct.ext' fun m m' => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, innerTheta_tmul,
      map_sub, Φ, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      shiftSub, he, A, LinearMap.sub_apply]
    rw [finsuppLeft_lmapDomain_tmul, finsuppLeft_tmul_apply_map]
  have hmap : ∀ s, (LinearMap.range (innerTheta M N s)).map Φ.toLinearMap =
      LinearMap.range (shiftSub A s) := by
    intro s
    rw [← LinearMap.range_comp, hΦ, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hsup : (⨆ s ∈ Finset.Ioi j, LinearMap.range (innerTheta M N s)).map Φ.toLinearMap =
      ⨆ s ∈ Finset.Ioi j, LinearMap.range (shiftSub A s) := by
    simp only [Submodule.map_iSup, hmap]
  have h1 : shiftSub A j (Φ g) ∈ ⨆ s ∈ Finset.Ioi j, LinearMap.range (shiftSub A s) := by
    rw [← hsup]
    have h2 := LinearMap.congr_fun (hΦ j) g
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h2
    rw [← h2]
    exact Submodule.mem_map_of_mem (f := Φ.toLinearMap) hg
  have h3 := mem_iSup_range_shiftSub A hA (Finset.Ioi j) j (by simp) (Φ g) h1
  rw [← hsup] at h3
  obtain ⟨g', hg', hgg'⟩ := h3
  have : g' = g := Φ.injective hgg'
  rw [← this]
  exact hg'

/-- For a complex `M` that is free as a right module, the triply graded homology of
`boxtimes M N` is that of the tensor product of `M` and `N` over the polynomial ring. -/
theorem tripleHomology_boxtimes (M N : BimoduleComplex k n) (hM : M.RightFree) (i p b : ℤ) :
    Nonempty (tripleHomology (boxtimes M N) i p b ≃ₗ[k] tripleHomology (M.tensor N) i p b) := by
  refine tripleHomology_equiv_of_regular (boxtimes M N) (M.tensor N) (tensorKer M N).mkQ
    (Submodule.mkQ_surjective (tensorKer M N)) ?_ ?_ ?_ ?_ ?_ i p b
  · simp only [boxtimes_theta_natAdd]
    exact (Submodule.ker_mkQ (tensorKer M N)).trans (tensorKer_eq_iSup_range_innerTheta M N)
  · intro q x
    rw [boxtimes_theta_castAdd]
    rfl
  · intro x
    rfl
  · intro a b
    exact (tensorPiece_eq_map M N a b).symm
  · intro j g hg
    simp only [boxtimes_theta_natAdd] at hg ⊢
    exact innerTheta_regular M N hM j g hg

/-! ### The symmetry with the Koszul sign -/

/-- The projection of a complex of graded bimodules onto its part of even homological degree. -/
def evenPart (M : BimoduleComplex k n) : M.carrier →ₗ[k] M.carrier :=
  Internal.scale (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (fun p => if Even p.2 then 1 else 0)

/-- The projection of a complex of graded bimodules onto its part of odd homological degree. -/
def oddPart (M : BimoduleComplex k n) : M.carrier →ₗ[k] M.carrier :=
  Internal.scale (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (fun p => if Even p.2 then 0 else 1)

theorem evenPart_of_mem (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) : M.evenPart m = (if Even b then (1 : k) else 0) • m :=
  Internal.scale_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal _ (i := (a, b)) hm

theorem oddPart_of_mem (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) : M.oddPart m = (if Even b then (0 : k) else 1) • m :=
  Internal.scale_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal _ (i := (a, b)) hm

/-- The Koszul sign `(-1)^(b b')` as an element of the ground ring. -/
def koszulUnit (k : Type) [CommRing k] (b b' : ℤ) : k :=
  (((b * b').negOnePow : ℤ) : k)

theorem koszulUnit_mul_self (b b' : ℤ) : koszulUnit k b b' * koszulUnit k b b' = 1 := by
  rw [koszulUnit, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem koszulUnit_comm (b b' : ℤ) : koszulUnit k b b' = koszulUnit k b' b := by
  rw [koszulUnit, koszulUnit, mul_comm]

theorem koszulUnit_succ_left (b b' : ℤ) :
    koszulUnit k (b + 1) b' = koszulUnit k b b' * ((b'.negOnePow : ℤ) : k) := by
  rw [koszulUnit, koszulUnit, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 3
  ring

theorem koszulUnit_succ_right (b b' : ℤ) :
    koszulUnit k b (b' + 1) = koszulUnit k b b' * ((b.negOnePow : ℤ) : k) := by
  rw [koszulUnit_comm, koszulUnit_succ_left, koszulUnit_comm]

theorem negOnePow_mul_self_cast (b : ℤ) :
    ((b.negOnePow : ℤ) : k) * ((b.negOnePow : ℤ) : k) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The endomorphism `m ⊗ m' ↦ (-1)^(b b') m ⊗ m'` of the tensor product over the ground ring,
for `m` and `m'` of homological degrees `b` and `b'`. -/
def koszulTwist (M N : BimoduleComplex k n) :
    M.carrier ⊗[k] N.carrier →ₗ[k] M.carrier ⊗[k] N.carrier :=
  TensorProduct.map M.evenPart LinearMap.id + TensorProduct.map M.oddPart N.sign

theorem koszulTwist_tmul (M N : BimoduleComplex k n) {a b a' b' : ℤ} {m : M.carrier}
    {m' : N.carrier} (hm : m ∈ M.piece a b) (hm' : m' ∈ N.piece a' b') :
    koszulTwist M N (m ⊗ₜ[k] m') = koszulUnit k b b' • (m ⊗ₜ[k] m') := by
  rw [koszulTwist, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    M.evenPart_of_mem hm, M.oddPart_of_mem hm, N.sign_of_mem hm', LinearMap.id_apply, koszulUnit]
  by_cases h : Even b
  · rw [if_pos h, if_pos h, Int.negOnePow_even _ (h.mul_right b')]
    simp
  · rw [if_neg h, if_neg h]
    have hb : Odd b := Int.not_even_iff_odd.mp h
    obtain ⟨c, rfl⟩ := hb
    have : ((2 * c + 1) * b').negOnePow = b'.negOnePow := by
      rw [show (2 * c + 1) * b' = 2 * (c * b') + b' by ring, Int.negOnePow_add,
        Int.negOnePow_two_mul, one_mul]
    rw [this]
    simp [TensorProduct.smul_tmul']

theorem koszulTwist_comp_koszulTwist (M N : BimoduleComplex k n) :
    koszulTwist M N ∘ₗ koszulTwist M N = LinearMap.id := by
  refine tensor_ext_of_piece M N ?_
  intro a b a' b' m m' hm hm'
  rw [LinearMap.comp_apply, koszulTwist_tmul M N hm hm', map_smul, koszulTwist_tmul M N hm hm',
    smul_smul, koszulUnit_mul_self, one_smul, LinearMap.id_apply]

/-- The symmetry of the tensor product over the ground ring with the Koszul sign:
`m ⊗ m' ↦ (-1)^(b b') m' ⊗ m` for `m` and `m'` of homological degrees `b` and `b'`. -/
def signedSwap (M N : BimoduleComplex k n) :
    M.carrier ⊗[k] N.carrier ≃ₗ[k] N.carrier ⊗[k] M.carrier :=
  (LinearEquiv.ofLinearMap (koszulTwist M N) (koszulTwist M N) (koszulTwist_comp_koszulTwist M N)
    (koszulTwist_comp_koszulTwist M N) :
      M.carrier ⊗[k] N.carrier ≃ₗ[k] M.carrier ⊗[k] N.carrier).trans
    (TensorProduct.comm k M.carrier N.carrier)

theorem signedSwap_tmul (M N : BimoduleComplex k n) {a b a' b' : ℤ} {m : M.carrier}
    {m' : N.carrier} (hm : m ∈ M.piece a b) (hm' : m' ∈ N.piece a' b') :
    signedSwap M N (m ⊗ₜ[k] m') = koszulUnit k b b' • (m' ⊗ₜ[k] m) := by
  rw [signedSwap, LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap,
    koszulTwist_tmul M N hm hm', map_smul, TensorProduct.comm_tmul]

theorem signedSwap_comp_innerTheta (M N : BimoduleComplex k n) (q : Fin n) :
    (signedSwap M N).toLinearMap ∘ₗ innerTheta M N q =
      -(outerTheta N M q ∘ₗ (signedSwap M N).toLinearMap) := by
  refine tensor_ext_of_piece M N ?_
  intro a b a' b' m m' hm hm'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.neg_apply,
    innerTheta_tmul, map_sub, signedSwap_tmul M N (M.xr_mem q _ _ m hm) hm',
    signedSwap_tmul M N hm (N.xl_mem q _ _ m' hm'), signedSwap_tmul M N hm hm', map_smul,
    outerTheta_tmul, smul_sub]
  abel

theorem signedSwap_comp_outerTheta (M N : BimoduleComplex k n) (q : Fin n) :
    (signedSwap M N).toLinearMap ∘ₗ outerTheta M N q =
      -(innerTheta N M q ∘ₗ (signedSwap M N).toLinearMap) := by
  refine tensor_ext_of_piece M N ?_
  intro a b a' b' m m' hm hm'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.neg_apply,
    outerTheta_tmul, map_sub, signedSwap_tmul M N (M.xl_mem q _ _ m hm) hm',
    signedSwap_tmul M N hm (N.xr_mem q _ _ m' hm'), signedSwap_tmul M N hm hm', map_smul,
    innerTheta_tmul, smul_sub]
  abel

theorem signedSwap_comp_tensorD (M N : BimoduleComplex k n) :
    (signedSwap M N).toLinearMap ∘ₗ tensorD M N =
      tensorD N M ∘ₗ (signedSwap M N).toLinearMap := by
  refine tensor_ext_of_piece M N ?_
  intro a b a' b' m m' hm hm'
  have e1 : tensorD M N (m ⊗ₜ[k] m') =
      M.d m ⊗ₜ[k] m' + ((b.negOnePow : ℤ) : k) • (m ⊗ₜ[k] N.d m') := by
    rw [tensorD, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, M.sign_of_mem hm, ← TensorProduct.smul_tmul']
  have e2 : tensorD N M (m' ⊗ₜ[k] m) =
      N.d m' ⊗ₜ[k] m + ((b'.negOnePow : ℤ) : k) • (m' ⊗ₜ[k] M.d m) := by
    rw [tensorD, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, N.sign_of_mem hm', ← TensorProduct.smul_tmul']
  have h1 : ((b.negOnePow : ℤ) : k) * (koszulUnit k b b' * ((b.negOnePow : ℤ) : k)) =
      koszulUnit k b b' := by
    rw [mul_comm (koszulUnit k b b'), ← mul_assoc, negOnePow_mul_self_cast, one_mul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e1, map_add, map_smul,
    signedSwap_tmul M N (M.d_mem _ _ m hm) hm', signedSwap_tmul M N hm (N.d_mem _ _ m' hm'),
    signedSwap_tmul M N hm hm', map_smul, e2, smul_add, smul_smul, smul_smul,
    koszulUnit_succ_left, koszulUnit_succ_right, h1, add_comm]

theorem signedSwap_map_tensorPiece (M N : BimoduleComplex k n) (c : ℤ × ℤ) :
    (Internal.tensorPiece (fun p : ℤ × ℤ => M.piece p.1 p.2)
        (fun p : ℤ × ℤ => N.piece p.1 p.2) c).map (signedSwap M N).toLinearMap =
      Internal.tensorPiece (fun p : ℤ × ℤ => N.piece p.1 p.2)
        (fun p : ℤ × ℤ => M.piece p.1 p.2) c := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro t ht
    rw [Submodule.mem_comap]
    refine map_tensorPiece_le M N _ c _ ?_ t ht
    intro a b a' b' m m' hm hm' hc
    rw [LinearEquiv.coe_coe, signedSwap_tmul M N hm hm']
    refine Submodule.smul_mem _ _ ?_
    have := tmul_mem_tensorPiece N M hm' hm
    rwa [add_comm a' a, add_comm b' b, hc] at this
  · rw [Internal.tensorPiece, Submodule.span_le]
    rintro _ ⟨p, m', m, hm', hm, rfl⟩
    refine ⟨koszulUnit k (c - p).2 p.2 • (m ⊗ₜ[k] m'), ?_, ?_⟩
    · refine Submodule.smul_mem _ _ ?_
      have := tmul_mem_tensorPiece M N hm hm'
      have hc : ((c - p).1 + p.1, (c - p).2 + p.2) = c := by ext <;> simp
      rwa [hc] at this
    · rw [LinearEquiv.coe_coe, map_smul, signedSwap_tmul M N hm hm', smul_smul,
        koszulUnit_mul_self, one_smul]

/-- Exchanging the factors of `boxtimes` does not change the triply graded homology. -/
theorem tripleHomology_boxtimes_comm (M N : BimoduleComplex k n) (i p b : ℤ) :
    Nonempty (tripleHomology (boxtimes M N) i p b ≃ₗ[k] tripleHomology (boxtimes N M) i p b) := by
  refine tripleHomology_equiv_of_blockSwap (P := boxtimes M N) (Q := boxtimes N M)
    (signedSwap M N) ?_ ?_ ?_ ?_ i p b
  · intro q x
    rw [boxtimes_theta_natAdd, boxtimes_theta_castAdd]
    exact LinearMap.congr_fun (signedSwap_comp_innerTheta M N q) x
  · intro q x
    rw [boxtimes_theta_natAdd, boxtimes_theta_castAdd]
    exact LinearMap.congr_fun (signedSwap_comp_outerTheta M N q) x
  · intro x
    exact LinearMap.congr_fun (signedSwap_comp_tensorD M N) x
  · intro a b
    exact signedSwap_map_tensorPiece M N (a, b)

/-- The trace property of triply graded homology: for complexes of graded bimodules that are
free as right modules, the triply graded homology of the tensor product over the polynomial
ring does not depend on the order of the factors. -/
theorem tripleHomology_tensor_comm (M N : BimoduleComplex k n) (hM : M.RightFree)
    (hN : N.RightFree) (i p b : ℤ) :
    Nonempty (tripleHomology (M.tensor N) i p b ≃ₗ[k] tripleHomology (N.tensor M) i p b) := by
  obtain ⟨e₁⟩ := tripleHomology_boxtimes M N hM i p b
  obtain ⟨e₂⟩ := tripleHomology_boxtimes_comm M N i p b
  obtain ⟨e₃⟩ := tripleHomology_boxtimes N M hN i p b
  exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

end BimoduleComplex

end Soergel
