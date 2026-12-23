import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplexTranspose
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagDuality
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplexExactness

/-!
# The flags ending at the faces

Let the faces of a simplicial complex be twisted by units and let `D` be a complex on the flags
that end in a set `p` of faces, listed from the last face, the face losing the last one carrying
the unit. The flags ending at a simplex have the homology of the simplex relative to its boundary,
so `D` is a block transfer of the complex of the faces in `p`: it is its barycentric subdivision,
with the same torsion up to one sign.

## Main results

* `Canon.BasedChainComplex.IsBlockTransfer.reindex`: renumbering the source of a block transfer.
* `Canon.BasedChainComplex.exists_sign_torsion_eq_of_flags_by_last`
-/

noncomputable section

open Matrix Finset

namespace Canon.BasedChainComplex

universe w

variable {A : Type*} [CommRing A]

/-- A block transfer stays one when the basis of its source is renumbered. -/
theorem IsBlockTransfer.reindex {C C' D : BasedChainComplex A}
    {N : ∀ k, Matrix (Fin (D.rank k)) (Fin (D.rank (k + 1))) ℤ}
    {g : ∀ i, Matrix (Fin (D.rank i)) (Fin (C.rank i)) ℤ} {β : Type*}
    {blk : ∀ k, Fin (D.rank k) → β} {own : ∀ i, Fin (C.rank i) → β} {level : β → ℕ}
    (hT : IsBlockTransfer N g blk own level) (π : ∀ i, Fin (C'.rank i) ≃ Fin (C.rank i))
    (hd : ∀ i k j, C'.differential i k j = C.differential i (π i k) (π (i + 1) j)) :
    IsBlockTransfer N (fun i => (g i).submatrix id (π i)) blk (fun i a => own i (π i a)) level := by
  have hmul : ∀ k (c : Fin (C.rank k) → ℤ),
      (g k).submatrix id (π k) *ᵥ (fun a => c (π k a)) = g k *ᵥ c := fun k c =>
    funext fun l => (π k).sum_comp fun a => g k l a * c a
  have hsub : ∀ k (c : Fin (C'.rank k) → ℤ),
      (g k).submatrix id (π k) *ᵥ c = g k *ᵥ fun a => c ((π k).symm a) := fun k c => by
    rw [← hmul k fun a => c ((π k).symm a)]
    simp
  refine
    { differential_eq := hT.differential_eq
      eq_of_local := hT.eq_of_local
      local_mul := hT.local_mul
      inBlock_col := fun i a => hT.inBlock_col i (π i a)
      local_col := fun i a => hT.local_col i (π (i + 1) a)
      comm := fun i => ?_
      independent := fun k s c w hc hw e => ?_
      span_zero := fun s v hv => ?_
      span_succ := fun k s v hv hv' => ?_ }
  · ext l j
    have h := congr_fun₂ (hT.comm i) l (π (i + 1) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, hd] at h ⊢
    rw [h]
    exact ((π i).sum_comp fun a => ((g i l a : ℤ) : A) * C.differential i a (π (i + 1) j)).symm
  · have h := hT.independent k s (fun a => c ((π k).symm a)) w
      (fun a ha => by simpa using hc _ ha) hw ((hsub k c).symm.trans e)
    exact funext fun a => by simpa using congrFun h (π k a)
  · obtain ⟨c, w, hc, hw, hv⟩ := hT.span_zero s v hv
    exact ⟨fun a => c (π 0 a), w, fun a ha => hc _ ha, hw, by rw [hmul, hv]⟩
  · obtain ⟨c, w, hc, hw, hv⟩ := hT.span_succ k s v hv hv'
    exact ⟨fun a => c (π (k + 1) a), w, fun a ha => hc _ ha, hw, by rw [hmul, hv]⟩

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι] {face : ι → Finset V}
  {deg : ι → ℕ} {d : ι → ι → ℤ} {u : ι → ι → Aˣ} {p : ι → Prop} [Fintype (Subtype p)]
  {D : BasedChainComplex A} {flag : ∀ k, Fin (D.rank k) → Fin (k + 1) → ι}

/-- **Subdivision relative to a set of faces.** A complex on the flags of the faces of a simplicial
complex that end in `p`, listed from the last face, is acyclic with the complex of the faces in
`p` in every extension of scalars to a field, and their torsions differ by one sign. -/
theorem exists_sign_torsion_eq_of_flags_by_last [CharZero A] {m : ℕ}
    (hinj : Function.Injective face) (hcard : ∀ s, (face s).card = deg s + 1)
    (hdown : ∀ s T, T ⊆ face s → T.Nonempty → ∃ q, face q = T) (hm : ∀ s, deg s ≤ m)
    (hfacet : ∀ r s, d r s ≠ 0 → face r ⊆ face s ∧ deg s = deg r + 1)
    (hunit : ∀ r s, face r ⊆ face s → deg s = deg r + 1 → d r s * d r s = 1)
    (hmul : ∀ r s, ∑ t, d r t * d t s = 0)
    (haug : ∀ s, ∑ r, d r s * (if deg r = 0 then 1 else 0) = 0)
    (hd : IsSquareZero (fun s : Subtype p => deg s) fun r s => (twist d u r s : A))
    (hdiff : ∀ k l x, D.differential k l x =
      flagBoundary (fun s r => (u r s : A)) k (Finsupp.single (flag (k + 1) x) 1) (flag k l))
    (hflag : ∀ k, Function.Injective (flag k)) (hfirst : ∀ k l, p (flag k l 0))
    (hchain : ∀ k l, IsFlagFor (fun r s => face s ⊂ face r) (flag k l))
    (hmem : ∀ k (f : Fin (k + 1) → ι), p (f 0) → IsFlagFor (fun r s => face s ⊂ face r) f →
      f ∈ Set.range (flag k)) :
    ∃ ε : ℤˣ, ∀ (F : Type w) [Field F] (ψ : A →+* F),
      ((D.baseChange ψ).IsAcyclic ↔ ((ofFaces _ _ hd).baseChange ψ).IsAcyclic) ∧
      ∀ (hD : (D.baseChange ψ).IsAcyclic) (hC : ((ofFaces _ _ hd).baseChange ψ).IsAcyclic),
        hD.torsion = ((ε : ℤ) : F) * hC.torsion := by
  -- read downwards, the faces in `p` are the source of the duality of the flags
  have hd' : IsSquareZero (fun s : Subtype p => m - deg s.1)
      fun r s => (twist (fun r s => d s r) (fun r s => u s r) r.1 s.1 : A) := by
    exact hd.transpose (fun s => hm s.1) (RingHom.id A)
  have hF : IsFlagDual (fun s => m - deg s) p m (RingHom.id A) flag (fun r s => d s r)
      (fun s => if deg s = 0 then 1 else 0) fun r s => u s r :=
    IsFlagDual.of_isExactAbove
      (isExactAbove_subfaces hinj hcard hdown hm hfacet hunit hmul haug) hdiff hflag hfirst
      hchain hmem
  let C' := (ofFaces _ _ hd').dual (RingHom.id A) m
  have hdeg : ∀ i (x : Fin (C'.rank i)), deg (dualFace hd' (RingHom.id A) i x).1 = i :=
    fun i x => by
    have := deg_dualFace (deg := fun s => m - deg s) (d := fun r s => d s r)
      (u := fun r s => u s r) (hd := hd') x
    have := hm (dualFace hd' (RingHom.id A) i x).1
    omega
  have hbij : ∀ i, Function.Bijective fun x : Fin (C'.rank i) =>
      (faceEquiv (fun s : Subtype p => deg s.1) i).symm
        ⟨dualFace hd' (RingHom.id A) i x, hdeg i x⟩ := fun i => by
    refine ⟨fun a b h => dualFace_injective (deg := fun s => m - deg s) (d := fun r s => d s r)
      (u := fun r s => u s r) (hd := hd') i
      (congrArg Subtype.val ((faceEquiv _ i).symm.injective h)), fun a => ?_⟩
    set t := faceEquiv (fun s : Subtype p => deg s.1) i a
    obtain ⟨x, hx⟩ := exists_dualFace_eq (deg := fun s => m - deg s) (d := fun r s => d s r)
      (u := fun r s => u s r) (hd := hd')
      (τ := RingHom.id A) (m := m) (i := i)
      (s := t.1) (by have := t.2; have := hm t.1.1; omega)
    exact ⟨x, (faceEquiv _ i).symm_apply_eq.2 (Subtype.ext hx)⟩
  let π := fun i => (Equiv.ofBijective _ (hbij i)).symm
  refine ((hF.isBlockTransfer (hd := hd')).reindex (C' := ofFaces _ _ hd) π
    fun i k j => ?_).exists_sign_torsion_eq
  suffices ∀ (x : Fin (C'.rank i)) (y : Fin (C'.rank (i + 1))),
      (ofFaces _ _ hd).differential i (Equiv.ofBijective _ (hbij i) x)
        (Equiv.ofBijective _ (hbij (i + 1)) y) = C'.differential i x y from
    Eq.trans (congr_arg₂ _ (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm)
      (this _ _)
  intro x y
  have hi : i + 1 ≤ m := le_of_rank_dual (deg := fun s => m - deg s) (d := fun r s => d s r)
      (u := fun r s => u s r) (hd := hd') y
  refine (congr_arg₂ (fun a b => (twist d u a.1.1 b.1.1 : A))
    ((faceEquiv (fun s : Subtype p => deg s.1) i).apply_symm_apply _)
    ((faceEquiv (fun s : Subtype p => deg s.1) (i + 1)).apply_symm_apply _)).trans ?_
  simp only [C']
  rw [(ofFaces _ _ hd').dual_differential (RingHom.id A) (m - (i + 1)) i (by omega)]
  simp only [submatrix_apply, transpose_apply, map_apply, RingHom.id_apply, ofFaces_differential]
  rw [dualFace_apply (deg := fun s => m - deg s) (d := fun r s => d s r)
      (u := fun r s => u s r) (hd := hd')
      (show m - (i + 1) + 1 + i = m by omega),
    dualFace_apply (deg := fun s => m - deg s) (d := fun r s => d s r)
      (u := fun r s => u s r) (hd := hd')
      (show m - (i + 1) + (i + 1) = m by omega)]
  rfl

end Canon.BasedChainComplex
