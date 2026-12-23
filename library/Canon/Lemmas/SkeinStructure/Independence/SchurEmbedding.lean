/-
The symmetric functions in the skein of the solid torus, given the closure of braids.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.Annulus.SchurValues
import Canon.Lemmas.Homfly.Annulus.TuraevClosure
import Canon.Lemmas.Homfly.SchurClosure
import Canon.Lemmas.Homfly.TorusPlethysm.Basis
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.SkeinStructure.Interface.IdempotentClosure
import Canon.Lemmas.SkeinStructure.SolidTorus.Generation
import Canon.Lemmas.SymmetricFunction.SchurBasis

/-!
# The symmetric functions and `C⁺`

Let `τ n` be the closure of braids on the Hecke algebras with values in the skein of the solid
torus, and `L` a linear map to the skein of the annulus which takes closed braids to closed
braids.  Sending `h_k` to the closed idempotent of one row gives a homomorphism from the
symmetric functions which takes `s_μ` to `Q_μ`; followed by `L` it is the embedding of the
symmetric functions of Turaev's theorem, so it is injective, and its image is `C⁺`.

## Main results

* `SkeinStructure.apply_mem_of_trace`: traces are determined by their values on these elements.
* `SkeinStructure.map_schur_injective`: the embedding in the skein of the annulus.
* `SkeinStructure.exists_schurEmbedding`: the embedding in the skein of the solid torus.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus SymmetricFunction MvPolynomial Braid HeckeAlgebraB.ContentRep

variable {K : Type} [Field K] {v s : Kˣ}

/-- Linear maps on the skein algebras of braids which are traces take values in any submodule
which contains their values at the elements of Aiston and Morton. -/
theorem apply_mem_of_trace [CharZero K] {C : Type*} [AddCommGroup C] [Module K C]
    (hst : Transcendental ℤ (s : K))
    (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] C)
    (htr : ∀ n u w, τ n (u * w) = τ n (w * u)) (S : Submodule K C)
    (hS : ∀ μ : YoungDiagram, τ μ.cells.card
      (braidSkeinClass ((1⁻¹ : Kˣ) : K) _ _ (aistonMortonSum 1 s μ)) ∈ S)
    (n : ℕ) (u : SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n) : τ n u ∈ S := by
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hst
  obtain ⟨y, rfl⟩ := (heckeToSkein (1 : Kˣ) s rfl n).surjective u
  set φ := fun m => (τ m).comp (heckeToSkein (1 : Kˣ) s rfl m).toLinearMap
  have hφ : ∀ m a b, φ m (a * b) = φ m (b * a) := fun m a b => by
    show τ m (heckeToSkein (1 : Kˣ) s rfl m (a * b)) = τ m (heckeToSkein (1 : Kˣ) s rfl m (b * a))
    rw [map_mul (heckeToSkein (1 : Kˣ) s rfl m), map_mul (heckeToSkein (1 : Kˣ) s rfl m), htr]
  have hdiag : ∀ (ν : YoungDiagram) (m : ℕ), ν.cells.card = m →
      ∀ P : YoungDiagram.Std m, P.shape = ν → φ m (matUnit ht P P) ∈ S := by
    rintro ν m rfl P hP
    obtain ⟨-, α, -, hα⟩ := exists_smul_mul_self 1 s rfl hst ν
    obtain ⟨P', q, hP', hq, hφq⟩ := exists_normalised_heckeElt (C := C) (x := (1 : Kˣ)) s rfl hst
      ht ν rfl (α := α) (by rwa [aistonMortonAt_self])
    rw [TorusPlethysm.map_matUnit_self_congr ht _ (hφ _) (hP.trans hP'.symm), ← hφq _ (hφ _)]
    show τ _ (heckeToSkein (1 : Kˣ) s rfl _ q) ∈ S
    rw [hq, map_smul, aistonMortonAt_self]
    exact S.smul_mem _ (hS ν)
  show φ n y ∈ S
  rw [eq_sum_matUnit ht y]
  simp only [map_sum, map_smul]
  refine sum_mem fun U _ => sum_mem fun V _ => S.smul_mem _ ?_
  by_cases h : U.shape = V.shape
  · rcases eq_or_ne U V with rfl | hV
    · exact hdiag _ n U.card_shape U rfl
    · have e1 := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := V) rfl h
      have e2 := matUnit_mul_matUnit ht (U := U) (V := V) (V' := U) (W := U) h rfl
      rw [if_pos rfl] at e1
      rw [if_neg hV.symm] at e2
      rw [← e1, hφ, e2, map_zero]
      exact S.zero_mem
  · rw [matUnit_of_shape_ne ht h, map_zero]
    exact S.zero_mem

section

variable [CharZero K] (hst : Transcendental ℤ (s : K)) {k : Subfield K} (hsk : (s : K) ∈ k)
  (hvk : Transcendental k (v : K))
  {f : MvPolynomial ℕ K →ₗ[K] ClosedSkein Annulus.region 1 v ((s : K) - ↑s⁻¹)}
  (hmul : ∀ p q, f (p * q) = Annulus.mul 1 v _ (f p) (f q))
  (hf1 : f 1 = ClosedSkein.mk 1 v _ (ClosedLink.empty Annulus.region))
  (hX : ∀ (j : ℕ) (ν : YoungDiagram) (α : K),
    (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) →
    braidSkeinClass ((1⁻¹ : Kˣ) : K) _ ν.cells.card (aistonMortonSum 1 s ν) *
        braidSkeinClass ((1⁻¹ : Kˣ) : K) _ ν.cells.card (aistonMortonSum 1 s ν) =
      α • braidSkeinClass ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) ν.cells.card
        (aistonMortonSum 1 s ν) →
    f (X j) = α⁻¹ • Annulus.closure 1 v _ _
      (braidSkeinClass ((1⁻¹ : Kˣ) : K) _ ν.cells.card (aistonMortonSum 1 s ν)))

include hst hsk hvk hmul hf1 hX in
/-- In the skein of the annulus over a field in which `v` is transcendental over a field
containing `s`, the symmetric functions embed, with all closed braids in the image. -/
theorem map_schur_injective :
    Function.Injective f ∧
      LinearMap.range f = ⨆ n, Annulus.closureSpan 1 v ((s : K) - ↑s⁻¹) n := by
  classical
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hst
  have h : ParamMap (RingHom.id K) 1 v ((s : K) - ↑s⁻¹) 1 v ((s : K) - ↑s⁻¹) := ⟨rfl, rfl, rfl⟩
  have hmap : ∀ a, ClosedSkein.map (F := Annulus.region) h a = a := fun a => by
    induction a using ClosedSkein.induction_mk with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add, ha, hb]
    | smul r L => rw [LinearMap.map_smulₛₗ, ClosedSkein.map_mk, RingHom.id_apply]
  have hz : IsUnit ((s : K) - ↑s⁻¹) := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    refine hst
      ⟨Polynomial.X ^ 2 - 1, (Polynomial.monic_X_pow_sub_C (1 : ℤ) two_ne_zero).ne_zero, ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
    rw [sub_eq_zero] at h0 ⊢
    rw [pow_two]
    nth_rewrite 2 [h0]
    exact s.mul_inv
  have hQ : ∀ (μ : YoungDiagram) (α : K),
      braidSkeinClass ((1⁻¹ : Kˣ) : K) _ μ.cells.card (aistonMortonSum 1 s μ) *
          braidSkeinClass ((1⁻¹ : Kˣ) : K) _ μ.cells.card (aistonMortonSum 1 s μ) =
        α • braidSkeinClass ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) μ.cells.card
          (aistonMortonSum 1 s μ) →
      f (schur K μ) = α⁻¹ • Annulus.closure 1 v _ _
        (braidSkeinClass ((1⁻¹ : Kˣ) : K) _ μ.cells.card (aistonMortonSum 1 s μ)) := fun μ α hα =>
    Annulus.map_jacobiTrudi v hst rfl hmul hf1 hX μ hα _ le_rfl
  have hspan : ∀ μ : YoungDiagram,
      f (schur K μ) ∈ Annulus.closureSpan 1 v ((s : K) - ↑s⁻¹) μ.cells.card := fun μ => by
    obtain ⟨-, α, -, hα⟩ := exists_smul_mul_self 1 s rfl hst μ
    rw [hQ μ α hα, ← Annulus.range_closure]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  obtain ⟨g, -, -, hg, hgrange, hgf⟩ := TorusPlethysm.exists_algebraMap_schur h
    Function.injective_id
    (fun g hmul hg1 hgX => Annulus.polynomialMap_closure_injective hmul hg1 hgX hz
      (φ := RingHom.id K) Function.injective_id (x' := 1) (v' := v) (s' := s) rfl rfl
      (by rw [RingHom.id_apply, Units.val_inv_eq_inv_val]) hvk hst k.one_mem hsk)
    rfl rfl hst ht hspan fun μ α hα => by rw [hmap, hQ μ α hα]
  rw [← LinearMap.ext_on (span_range_schur K) (f := g) (g := f)
    (by rintro _ ⟨μ, rfl⟩; exact hgf μ)]
  exact ⟨hg, hgrange⟩

end

variable (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s)
  (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    τ n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
  (htr : ∀ (n : ℕ) (α β : BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) =
        τ p (SkeinAlgebra.ofBraid _ _ β) * windingClosure v s ((m - p : ℕ) + 1 : ℕ))
  (L : AnnulusAlgebra v s →ₗ[K] ClosedSkein Annulus.region 1 v ((s : K) - ↑s⁻¹))
  (hL : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)), L (closure _ _ _ w) =
    Annulus.braidClosure 1 v _ (BraidGroup.mk n (FreeGroup.mk w)))

include hτ hL in
/-- The closure in the solid torus followed by `L` is the closure in the annulus. -/
theorem apply_closureMap (n : ℕ) (u : SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n) :
    L (τ n u) = Annulus.closure (1 : Kˣ) v ((s : K) - ↑s⁻¹) n u := by
  have h : L.comp (τ n) = Annulus.closure (1 : Kˣ) v ((s : K) - ↑s⁻¹) n :=
    SkeinAlgebra.linearMap_ext (1 : Kˣ) ((s : K) - ↑s⁻¹) fun β => by
      obtain ⟨w, hw⟩ := AnnulusLoop.exists_word β
      rw [LinearMap.comp_apply, ← hw, hτ, hL, Annulus.closure_ofBraid]
  exact LinearMap.congr_fun h u

include hτ htr hblock hL in
/-- **The symmetric functions in the skein of the solid torus.** -/
theorem exists_schurEmbedding [CharZero K] (hst : Transcendental ℤ (s : K)) {k : Subfield K}
    (hsk : (s : K) ∈ k) (hvk : Transcendental k (v : K)) :
    ∃ ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s, Function.Injective ι ∧
      ι.range = positiveSubalgebra v s ∧ ∀ μ, IsIdempotentClosure v s μ (ι (schur K μ)) := by
  classical
  set z : K := (s : K) - ↑s⁻¹ with hz
  have hτ0 : τ 0 1 = 1 := by
    have h := hτ 0 []
    rwa [← FreeGroup.one_eq_mk, map_one, map_one, closure_nil_zero_strands] at h
  have hassoc := fun p q r : AnnulusAlgebra v s => mul_assoc p q r
  obtain ⟨f, hmul, hf1, hX⟩ := exists_map_complete (x := (1 : Kˣ)) s hassoc
    (μC := FramedSkeinAlgebra.mul Skein.annulusOrientation _ _ _)
    (FramedSkeinAlgebra.mul_comm_annulus _ _ _) one_mul τ hst hz
  set ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s := AlgHom.ofLinearMap f hf1 hmul
  have hclass : ∀ (μ : YoungDiagram),
      aistonMortonElement (1 : Kˣ) s μ = braidSkeinClass _ _ _ (aistonMortonSum 1 s μ) :=
    fun μ => by
    rw [aistonMortonElement, mkAlgHom_eq_skeinClass]
    rfl
  have hQ : ∀ (μ : YoungDiagram) (α : K),
      aistonMortonElement (1 : Kˣ) s μ * aistonMortonElement (1 : Kˣ) s μ =
        α • aistonMortonElement (1 : Kˣ) s μ →
      ι (schur K μ) = α⁻¹ • τ _ (aistonMortonElement (1 : Kˣ) s μ) := fun μ α hα => by
    rw [hclass] at hα ⊢
    exact apply_jacobiTrudi_eq s hassoc (FramedSkeinAlgebra.mul_comm_annulus _ _ _) one_mul τ hτ0
      htr (a := fun j => windingClosure v s ((j + 1 : ℕ) : ℤ)) hblock hst hz hmul hf1 hX μ hα _
      le_rfl
  -- followed by `L` it is the embedding in the skein of the annulus
  obtain ⟨g, hgmul, hg1, hgX⟩ := Annulus.exists_map_row v (x := (1 : Kˣ)) hst hz
  obtain ⟨hginj, hgrange⟩ := map_schur_injective hst hsk hvk hgmul hg1 hgX
  have hLι : ∀ P, L (ι P) = g P := fun P =>
    LinearMap.congr_fun (LinearMap.ext_on (span_range_schur K)
      (f := L.comp ι.toLinearMap) (g := g) (by
        rintro _ ⟨μ, rfl⟩
        obtain ⟨-, α, -, hα⟩ := exists_smul_mul_self 1 s hz hst μ
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hQ μ α (by rw [hclass]; exact hα),
          map_smul, apply_closureMap τ hτ L hL, hclass]
        exact (Annulus.map_jacobiTrudi v hst hz hgmul hg1 hgX μ hα _ le_rfl).symm)) P
  have hinj : Function.Injective ι := fun p q hpq => hginj (by rw [← hLι, hpq, hLι])
  have hid : ∀ μ, IsIdempotentClosure v s μ (ι (schur K μ)) := fun μ => by
    obtain ⟨-, α, hα0, hα⟩ := exists_smul_mul_self 1 s hz hst μ
    rw [← hclass] at hα
    let word : BraidGroup μ.cells.card → List (Fin (μ.cells.card - 1) × Bool) :=
      fun β => (AnnulusLoop.exists_word β).choose
    have hword : ∀ β, BraidGroup.mk _ (FreeGroup.mk (word β)) = β :=
      fun β => (AnnulusLoop.exists_word β).choose_spec
    refine isIdempotentClosure_of α ((aistonMortonSum (1 : Kˣ) s μ).coeff.mapDomain word) hα0 hα
      ?_ ?_
    · rw [Finsupp.sum_mapDomain_index (by intro; exact zero_smul _ _)
      (by intros; exact add_smul _ _ _)]
      simp only [hword]
      rw [hclass]
      conv_lhs => rw [← (aistonMortonSum (1 : Kˣ) s μ).sum_coeff_single]
      rw [map_finsuppSum]
      exact Finsupp.sum_congr fun β _ => braidSkeinClass_single _ _ _ _
    · rw [Finsupp.sum_mapDomain_index (by intro; exact zero_smul _ _)
      (by intros; exact add_smul _ _ _),
        hQ μ α hα, smul_inv_smul₀ hα0, hclass]
      conv_lhs => rw [← (aistonMortonSum (1 : Kˣ) s μ).sum_coeff_single]
      rw [map_finsuppSum, map_finsuppSum]
      exact Finsupp.sum_congr fun β _ => by
        rw [braidSkeinClass_single, map_smul, ← hτ, hword]
  refine ⟨ι, hinj, ?_, hid⟩
  · have hpos : ∀ n u, τ n u ∈ positiveSubalgebra v s := fun n u => by
      set S := Subalgebra.toSubmodule (positiveSubalgebra v s)
      have h : S.mkQ.comp (τ n) = 0 :=
        SkeinAlgebra.linearMap_ext (1 : Kˣ) ((s : K) - ↑s⁻¹) fun β => by
          obtain ⟨w, hw⟩ := AnnulusLoop.exists_word β
          refine (Submodule.Quotient.mk_eq_zero S).2 ?_
          rw [← hw, hτ]
          exact Algebra.subset_adjoin ⟨n, w, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun h u)
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨P, rfl⟩
      suffices h : Submodule.span K (Set.range (schur K)) ≤
          (Subalgebra.toSubmodule (positiveSubalgebra v s)).comap ι.toLinearMap by
        exact h (span_range_schur K ▸ Submodule.mem_top)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨μ, rfl⟩
      obtain ⟨-, α, -, hα⟩ := exists_smul_mul_self 1 s hz hst μ
      show ι (schur K μ) ∈ positiveSubalgebra v s
      rw [hQ μ α (by rw [hclass]; exact hα)]
      exact Subalgebra.smul_mem _ (hpos _ _) _
    · rintro _ ⟨n, w, rfl⟩
      rw [← hτ n w, SetLike.mem_coe, ← Subalgebra.mem_toSubmodule]
      refine apply_mem_of_trace hst τ (apply_mul_comm τ htr) _ (fun μ => ?_) n _
      obtain ⟨-, α, hα0, hα⟩ := exists_smul_mul_self 1 s hz hst μ
      refine ⟨α • schur K μ, ?_⟩
      show ι (α • schur K μ) = _
      rw [map_smul, hQ μ α (by rw [hclass]; exact hα), smul_inv_smul₀ hα0, hclass]

end SkeinStructure
