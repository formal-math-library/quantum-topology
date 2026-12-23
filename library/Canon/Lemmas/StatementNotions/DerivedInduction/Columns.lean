/-
Maps of bicomplexes that are deformation retracts on the columns.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Retraction
import Canon.Lemmas.StatementNotions.DerivedInduction.Total
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Bicomplexes with equivalent columns

Let each column of a bicomplex `K` be a deformation retract of the same column of `K'`, by a map
`K ⟶ K'` of bicomplexes.  Then the total complex of `K` is a deformation retract of that of `K'`.
The retractions of the columns need not be compatible with the horizontal differentials.

## Main results

* `StatementNotions.DerivedInduction.exists_retraction_mapTot`.
-/

open CategoryTheory FurtherProofs.BlobAction

universe u

noncomputable section

namespace StatementNotions.DerivedInduction

variable {R : Type u} [CommRing R]

/-- A homotopy on elements. -/
theorem homotopy_apply {B M : ChainComplex (ModuleCat.{u} R) ℕ} {f g : B ⟶ M} (h : Homotopy f g)
    (s : ℕ) (y : B.X s) : (f.f s).hom y = (h.hom (s - 1) s).hom ((B.d s (s - 1)).hom y) +
      (M.d (s + 1) s).hom ((h.hom s (s + 1)).hom y) + (g.f s).hom y := by
  have e := congr(ModuleCat.Hom.hom $(h.comm s) y)
  rcases s with _ | s
  · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at e
    rw [e, B.shape 0 (0 - 1) (by simp)]
    simp
  · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at e
    exact e

/-- A deformation retraction has a homotopy that vanishes on the retract. -/
theorem exists_homotopy_eq_zero {B M : ChainComplex (ModuleCat.{u} R) ℕ} {i : B ⟶ M} {r : M ⟶ B}
    (hr : i ≫ r = 𝟙 B) (h : Homotopy (r ≫ i) (𝟙 M)) :
    ∃ H : ∀ s t, M.X s →ₗ[R] M.X t, (∀ s t b, H s t (i.f s b) = 0) ∧
      ∀ s y, (M.d (s + 1) s).hom (H s (s + 1) y) + H (s - 1) s ((M.d s (s - 1)).hom y) +
        i.f s (r.f s y) = y := by
  have hri : ∀ s b, r.f s (i.f s b) = b := fun s b =>
    congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $hr s) b)
  have hd : ∀ s t y, (M.d s t).hom (i.f s (r.f s y)) = i.f t (r.f t ((M.d s t).hom y)) :=
    fun s t y => congr(ModuleCat.Hom.hom $((r ≫ i).comm s t) y)
  let H : ∀ s t, M.X s →ₗ[R] M.X t := fun s t =>
    (h.hom s t).hom ∘ₗ (((r ≫ i).f s).hom - LinearMap.id)
  have hH : ∀ s t y, H s t y = (h.hom s t).hom (i.f s (r.f s y) - y) := fun _ _ _ => rfl
  refine ⟨H, fun s t b => ?_, fun s y => ?_⟩
  · rw [hH, hri, sub_self, map_zero]
  · have e := homotopy_apply h s (i.f s (r.f s y) - y)
    rw [map_sub (M.d s (s - 1)).hom, hd, ← hH, ← hH] at e
    have e' : ((r ≫ i).f s).hom (i.f s (r.f s y) - y) = 0 := by
      show i.f s (r.f s (i.f s (r.f s y) - y)) = 0
      rw [map_sub, hri, sub_self, map_zero]
    rw [e'] at e
    rw [add_comm ((M.d (s + 1) s).hom _), ← sub_eq_zero, add_sub_assoc]
    exact e.symm

variable {K K' : ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ} (f : K ⟶ K')

/-- **Equivalent columns**: if the columns of `K` are deformation retracts of those of `K'`, then so
is the total complex. -/
theorem exists_retraction_mapTot (h : ∀ q, ∃ r : K'.X q ⟶ K.X q, f.f q ≫ r = 𝟙 _ ∧
    Nonempty (Homotopy (r ≫ f.f q) (𝟙 _))) :
    ∃ r : tot K' ⟶ tot K, mapTot f ≫ r = 𝟙 _ ∧ Nonempty (Homotopy (r ≫ mapTot f) (𝟙 _)) := by
  choose r hr h using h
  choose H hH₀ hH using fun q => exists_homotopy_eq_zero (hr q) (h q).some
  let p : ∀ n, (tot K').X n →ₗ[R] (tot K).X n := fun n =>
    totLift fun q s => part K q s n ∘ₗ ((r q).f s).hom
  let S : ∀ n, (tot K').X n →ₗ[R] (tot K').X (n + 1) := fun n =>
    totLift fun q s => (-1 : R) ^ q • (part K' q (s + 1) (n + 1) ∘ₗ H q s (s + 1))
  let N : ∀ n, (tot K').X n →ₗ[R] (tot K').X n := fun n => totLift fun q s =>
    (-1 : R) ^ q • (part K' (q - 1) (s + 1) n ∘ₗ (((K'.d q (q - 1)).f (s + 1)).hom ∘ₗ H q s (s + 1) -
      H (q - 1) s (s + 1) ∘ₗ ((K'.d q (q - 1)).f s).hom))
  have hN : ∀ n k q s, q < k → q + s = n → ∀ y, (N n ^ k) (part K' q s n y) = 0 := by
    intro n k
    induction k with
    | zero => omega
    | succ k ih =>
      intro q s hq hn y
      rw [pow_succ, Module.End.mul_apply, totLift_part _ hn, LinearMap.smul_apply, map_smul,
        LinearMap.comp_apply]
      rcases q with _ | q
      · rw [part_eq_zero K' (show 0 - 1 + (s + 1) ≠ n by omega), LinearMap.zero_apply, map_zero,
          smul_zero]
      · exact (congrArg _ (ih q (s + 1) (by omega) (by omega) _)).trans (smul_zero _)
  let φ : ∀ n, (tot K').X n ≃ₗ[R] (tot K').X n := fun n => LinearEquiv.ofBijective (1 + N n)
    ((Module.End.isUnit_iff _).1 (IsNilpotent.isUnit_one_add ⟨n + 1, tot_ext fun q s h y =>
      hN n (n + 1) q s (by omega) h y⟩))
  have hS : ∀ n, S n ∘ₗ ((mapTot f).f n).hom = 0 := fun n => tot_ext fun q s hq y => by
    rw [LinearMap.comp_apply, mapTot_part, totLift_part _ hq, LinearMap.smul_apply,
      LinearMap.comp_apply]
    exact ((congrArg (fun z => (-1 : R) ^ q • part K' q (s + 1) (n + 1) z) (hH₀ q s (s + 1) y)).trans
      (by rw [map_zero, smul_zero]; rfl))
  have key : ∀ n q s (hq : q + s = n) (y : (K'.X q).X s), φ n (part K' q s n y) =
      ((tot K').d (n + 1) n).hom (S n (part K' q s n y)) +
        (-1 : R) ^ (q + 1) • part K' (q - 1) (s + 1) n (H (q - 1) s (s + 1)
          (((K'.d q (q - 1)).f s).hom y)) +
        part K' q s n (H q (s - 1) s (((K'.X q).d s (s - 1)).hom y)) +
        (mapTot f).f n (p n (part K' q s n y)) := fun n q s hq y => by
    have hd := d_part (K := K') (show q + (s + 1) = n + 1 by omega) (H q s (s + 1) y)
    have hp : (mapTot f).f n (p n (part K' q s n y)) = part K' q s n ((f.f q).f s ((r q).f s y)) :=
      (congrArg ((mapTot f).f n).hom (totLift_part _ hq y)).trans (mapTot_part f q s n _)
    have h₁ := congrArg (part K' q s n) (hH q s y)
    rw [map_add, map_add] at h₁
    rw [hp]
    show part K' q s n y + N n (part K' q s n y) = _
    rw [totLift_part _ hq, totLift_part _ hq, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.comp_apply, LinearMap.comp_apply]
    refine .trans ?_ (congrArg (fun z => (-1 : R) ^ q • z + _ + _ + _) hd).symm
    rw [LinearMap.sub_apply, map_sub, smul_sub, smul_add, smul_smul, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_smul, pow_succ, mul_neg_one, neg_smul]
    nth_rw 1 [← h₁]
    show _ = _ + part K' q s n (((K'.X q).d (s + 1) s).hom (H q s (s + 1) y)) + _ + _ + _
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    show _ + (_ - _) = (-1 : R) ^ q • part K' (q - 1) (s + 1) n _ + _ + _ + _ + _
    abel
  have hd₀ : ∀ q (y : (K'.X q).X 0), ((K'.X q).d 0 (0 - 1)).hom y = 0 := fun q y => by
    rw [(K'.X q).shape 0 (0 - 1) (by simp)]
    rfl
  have hK₀ : ∀ s (y : (K'.X 0).X s), ((K'.d 0 (0 - 1)).f s).hom y = 0 := fun s y => by
    rw [K'.shape 0 (0 - 1) (by simp)]
    rfl
  refine exists_retraction_of_bijective (mapTot f) p (fun n b => ?_) S
    (fun n b => congr($(hS n) b)) φ (fun x => ?_) fun n x => ?_
  · suffices e : p n ∘ₗ ((mapTot f).f n).hom = LinearMap.id from congr($e b)
    refine tot_ext fun q s hq y => ?_
    rw [LinearMap.comp_apply, mapTot_part, totLift_part _ hq]
    exact congr(part K q s n (ModuleCat.Hom.hom (HomologicalComplex.Hom.f $(hr q) s) y))
  · suffices e : (φ 0).toLinearMap = ((tot K').d 1 0).hom ∘ₗ S 0 + ((mapTot f).f 0).hom ∘ₗ p 0 from
      congr($e x)
    refine tot_ext fun q s hq y => ?_
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ s = 0 := by omega
    refine (key 0 0 0 rfl y).trans ?_
    rw [hd₀, hK₀]
    simp
  · suffices e : (φ (n + 1)).toLinearMap = ((tot K').d (n + 2) (n + 1)).hom ∘ₗ S (n + 1) +
        S n ∘ₗ ((tot K').d (n + 1) n).hom + ((mapTot f).f (n + 1)).hom ∘ₗ p (n + 1) from congr($e x)
    refine tot_ext fun q s hq y => ?_
    refine (key (n + 1) q s hq y).trans ?_
    have hD := congrArg (S n) (d_part (K := K') hq y)
    rw [map_add, map_smul] at hD
    refine .trans ?_ (congrArg (fun z => _ + z + _) hD).symm
    rw [← add_assoc]
    congr 3
    · rcases q with _ | q
      · rw [hK₀]
        simp
      · refine .trans ?_ (totLift_part _ (show q + 1 - 1 + s = n by omega) _).symm
        rw [LinearMap.smul_apply, pow_succ, pow_succ, mul_assoc, neg_mul_neg, one_mul, mul_one]
        rfl
    · rcases s with _ | s
      · rw [hd₀]
        simp
      · refine .trans ?_ (congrArg (fun z => (-1 : R) ^ q • z)
          (totLift_part _ (show q + (s + 1 - 1) = n by omega) _).symm)
        rw [LinearMap.smul_apply, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
        rfl

end StatementNotions.DerivedInduction
