import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.MainEquivalence.HighestParts.Coefficients
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Faithful highest parts

Let `M` be the Levi subgroup of a dominant one-parameter group of a reductive group. Among the
highest parts of representations of the group there is a faithful representation of `M`, whose
determinant is a power of a given character.

## Main results

* `FDComod.exists_isComatrix_det_eq_pow`: the matrix.
* `MainEquivalence.HighestPart.exists_faithful`: the representation.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod
open scoped TensorProduct

namespace FDComod

/-- A comodule that is isomorphic to that of a matrix has a basis with this matrix. -/
theorem exists_basis_coeff_eq {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
    {M : FDComod k A} {d : ℕ} {c : Fin d → Fin d → A} {hc : IsComatrix (k := k) c}
    (e : M ≅ ofMatrix c hc) :
    ∃ b : Module.Basis (Fin d) k M, coeff M b = c := by
  let f : M ≃ₗ[k] (Fin d → k) := .ofBijective (Hom.toLinearMap e.hom)
    ((isIso_iff_bijective_toLinearMap e.hom).1 inferInstance)
  let b := Module.Basis.ofEquivFun f
  have hb (i) : Hom.toLinearMap e.hom (b i) = Pi.single i (1 : k) := by
    have h : b i = f.symm (Pi.single i 1) := by simp [b]
    rw [h]
    exact f.apply_symm_apply _
  have key (x : Fin d → A) (i : Fin d) : coordTensor (M := ofMatrix c hc) (Pi.basisFun k (Fin d)) A
      i (∑ l, Pi.single l (1 : k) ⊗ₜ[k] x l) = x i := by
    simp_rw [← Pi.basisFun_apply]
    rw [map_sum]
    simp_rw [coordTensor_basis_tmul (M := ofMatrix c hc)]
    simp
  refine ⟨b, funext₂ fun i j => ?_⟩
  have h := Hom.comm_apply e.hom (b j)
  rw [hb, ofMatrix_coact_single, coact_basis M b, map_sum] at h
  simp only [LinearMap.rTensor_tmul, hb] at h
  exact (key _ i).symm.trans ((congrArg _ h.symm).trans (key _ i))

/-- Let a subalgebra contain all functions on a group up to powers of a character. Then it contains
the coefficients of a faithful representation whose determinant is a power of the character. -/
theorem exists_isComatrix_det_eq_pow {k L : Type u} [Field k] [CommRing L]
    [HopfAlgebra k L] [Algebra.FiniteType k L] {S : Subalgebra k L} {g : L}
    (hg : IsGroupLikeElem k g) (hgS : g ∈ S) (hS : ∀ h : L, ∃ n : ℕ, h * g ^ n ∈ S) :
    ∃ (d n : ℕ) (c : Fin d → Fin d → L), IsComatrix (k := k) c ∧ (∀ p q, c p q ∈ S) ∧
      (Matrix.of c).det = g ^ n ∧ Algebra.adjoin k (insert (antipode k (g ^ n))
        (Set.range fun p : Fin d × Fin d => c p.1 p.2)) = ⊤ := by
  obtain ⟨m, c₀, hc₀, htop⟩ := exists_comatrix_adjoin_eq_top k L
  let c₁ (p q : Fin m) : L := antipode k (c₀ q p)
  have hc₁ : IsComatrix (k := k) c₁ := hc₀.transpose_antipode
  have hdet : (Matrix.of c₀).det * (Matrix.of c₁).det = 1 := by
    have h : Matrix.of c₀ * (Matrix.of c₁).transpose = 1 := Matrix.ext fun i j => by
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hc₀.sum_mul_antipode i j
    rw [← (Matrix.of c₁).det_transpose, ← Matrix.det_mul, h, Matrix.det_one]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p q, c₀ p q * g ^ N ∈ S ∧ c₁ p q * g ^ N ∈ S := by
    choose f hf using hS
    obtain ⟨N, hN⟩ := Finite.exists_le fun x : Fin m × Fin m => f (c₀ x.1 x.2) + f (c₁ x.1 x.2)
    have h (x : L) (hx : f x ≤ N) : x * g ^ N ∈ S := by
      have h1 := mul_mem (hf x) (pow_mem hgS (N - f x))
      rwa [mul_assoc, ← pow_add, Nat.add_sub_cancel' hx] at h1
    exact ⟨N, fun p q => ⟨h _ ((Nat.le_add_right _ _).trans (hN (p, q))),
      h _ ((Nat.le_add_left _ _).trans (hN (p, q)))⟩⟩
  let e := Fintype.equivFin (Fin m ⊕ Fin m ⊕ Unit)
  let M : Matrix (Fin m ⊕ Fin m ⊕ Unit) (Fin m ⊕ Fin m ⊕ Unit) L :=
    .fromBlocks (.of fun p q => c₀ p q * g ^ N) 0 0
      (.fromBlocks (.of fun p q => c₁ p q * g ^ N) 0 0 (.of fun _ _ => g))
  let c (i j) : L := M (e.symm i) (e.symm j)
  have hce (i j) : c (e i) (e j) = M i j := by simp only [c, Equiv.symm_apply_apply]
  let n := N * m + N * m + 1
  have h₀ := hc₀.mul_right (hg.pow (n := N))
  have h₁ := hc₁.mul_right (hg.pow (n := N))
  have hM (c : Fin m → Fin m → L) :
      (Matrix.of fun p q => c p q * g ^ N).det = (Matrix.of c).det * g ^ (N * m) := by
    have h : (Matrix.of fun p q => c p q * g ^ N) = g ^ N • Matrix.of c :=
      Matrix.ext fun p q => mul_comm _ _
    rw [h, Matrix.det_smul, Fintype.card_fin, pow_mul, mul_comm]
  refine ⟨_, n, c, ⟨fun i j => ?_, fun i j => ?_⟩, fun i j => ?_, ?_, ?_⟩
  · rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [c, Equiv.symm_apply_apply]
    rcases e.symm i with p | p | p <;> rcases e.symm j with q | q | q <;>
      simp [M, h₀.1, h₁.1, hg.comul_eq_tmul_self]
  · simp only [c, ← e.symm.injective.eq_iff (a := i) (b := j)]
    rcases e.symm i with p | p | p <;> rcases e.symm j with q | q | q <;>
      simp [M, h₀.2, h₁.2, hg.counit_eq_one]
  · simp only [c]
    rcases e.symm i with p | p | p <;> rcases e.symm j with q | q | q <;>
      simp [M, hN, hgS]
  · have h : Matrix.of c = M.submatrix e.symm e.symm := rfl
    rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, hM, hM, Matrix.det_unique (n := Unit), Matrix.of_apply]
    linear_combination g ^ n * hdet
  · let A := Algebra.adjoin k (insert (antipode k (g ^ n))
      (Set.range fun p : Fin _ × Fin _ => c p.1 p.2))
    have hA (i j) : M i j ∈ A := Algebra.subset_adjoin (.inr ⟨(e i, e j), hce i j⟩)
    have hgA : g ∈ A := hA (.inr (.inr ())) (.inr (.inr ()))
    have hiA : antipode k (g ^ n) * g ^ (N * m + N * m) ∈ A :=
      mul_mem (Algebra.subset_adjoin (.inl rfl)) (pow_mem hgA _)
    have hgi : g * (antipode k (g ^ n) * g ^ (N * m + N * m)) = 1 :=
      Eq.trans (by ring) (hg.pow (n := n)).antipode_mul_cancel
    refine top_le_iff.1 (htop.ge.trans (Algebra.adjoin_le ?_))
    rintro _ ⟨⟨p, q⟩, rfl⟩
    have h := mul_mem (hA (.inl p) (.inl q)) (pow_mem hiA N)
    have h1 : M (.inl p) (.inl q) = c₀ p q * g ^ N := rfl
    rwa [h1, mul_assoc, ← mul_pow, hgi, one_pow, mul_one] at h

end FDComod

namespace MainEquivalence.HighestPart

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A}
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X}
  (hH : IsReductive k H) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))

include hH hD

/-- **A Levi subgroup has a faithful representation which is a highest part** and whose determinant
is a power of a character, if each irreducible representation is a highest part up to powers of this
character. -/
theorem exists_faithful {g : L} (hg : IsGroupLikeElem k g)
    (hg₀ : ∃ (V : _) (f : characterObj g hg ⟶ D.functor.obj V),
      Function.Injective (Hom.toLinearMap f))
    (hg' : ∀ U : FDComod k L, Simple U → ∃ (n : ℕ) (V : _)
      (f : MonoidalCategoryStruct.tensorObj U (characterObj (g ^ n) hg.pow) ⟶ D.functor.obj V),
        Function.Injective (Hom.toLinearMap f)) :
    ∃ (V : _) (d n : ℕ) (b : Module.Basis (Fin d) k (D.functor.obj V)),
      (Matrix.of (coeff (D.functor.obj V) b)).det = g ^ n ∧ Algebra.adjoin k
        (insert (antipode k (g ^ n)) (Set.range fun p : Fin d × Fin d => coeff _ b p.1 p.2)) =
          ⊤ := by
  have := hD.finiteType
  have := hD.connectedSpace
  have := full hH hD D
  have hs (M : FDComod k L) : IsActSemisimple M := (hD.isReductive hH).isActSemisimple M
  obtain ⟨S, _, _, i, F, _, e, hi, -, hr, -, _⟩ :=
    exists_full_essSurj_corestrict D.functor hs (exists_fac D)
  obtain ⟨V, f, hf⟩ := hg₀
  have hgS : g ∈ coeffAlgebra D.functor := Submodule.mem_iSup_of_mem V
    (SatakeCategory.coeffSpan_le_of_injective f hf (mem_coeffSpan_characterObj hg))
  obtain ⟨d, n, c, hc, hcS, hdet, htop⟩ := exists_isComatrix_det_eq_pow hg hgS
    (exists_mul_pow_mem_coeffAlgebra D.functor hs hg hgS hg')
  obtain ⟨b₀, hb₀⟩ := exists_basis_coeff_eq (Iso.refl (ofMatrix c hc))
  choose c' hc' using fun p q => hr.ge (hcS p q)
  obtain ⟨N, ⟨e'⟩⟩ := exists_corestrictObj_iso hi (ofMatrix c hc) b₀ c' fun p q =>
    (hc' p q).trans (congrFun₂ hb₀ p q).symm
  obtain ⟨b, hb⟩ := exists_basis_coeff_eq ((e.app (F.objPreimage N)).symm ≪≫
    (corestrict i.toCoalgHom).mapIso (F.objObjPreimageIso N) ≪≫ e')
  exact ⟨_, d, n, b, hb ▸ hdet, hb ▸ htop⟩

end MainEquivalence.HighestPart

end
