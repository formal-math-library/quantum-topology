/-
Bicomplexes with contractible rows.
-/
import Canon.Lemmas.StatementNotions.DerivedInduction.Columns

/-!
# Bicomplexes with contractible rows

A bicomplex whose rows are resolutions of a complex `M`, with contractions that are compatible with
the vertical differentials, has a total complex equivalent to `M`.

## Main results

* `StatementNotions.DerivedInduction.exists_retraction_column`: the equivalence.
* `StatementNotions.DerivedInduction.homotopy_row`: horizontal boundaries are homotopic to zero.
-/

open CategoryTheory FurtherProofs.BlobAction

universe u

noncomputable section

namespace StatementNotions.DerivedInduction

variable {R : Type u} [CommRing R] (K : ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ)

/-- The inclusion of the first column. -/
def column : K.X 0 ⟶ tot K :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (part K 0 n n)) fun n => by
    ext y
    refine (d_part (zero_add (n + 1)) y).trans ?_
    rw [K.shape 0 (0 - 1) (by simp), pow_zero, one_smul]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

theorem column_mapTot {K' : ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ} (f : K ⟶ K') :
    column K ≫ mapTot f = f.f 0 ≫ column K' := by
  ext n y
  exact mapTot_part f 0 n n y

variable {M : ChainComplex (ModuleCat.{u} R) ℕ}

/-- In the total complex, the horizontal boundary of a map to the second column is homotopic to
zero. -/
theorem homotopy_row (g : M ⟶ K.X 1) : Nonempty (Homotopy (g ≫ K.d 1 0 ≫ column K) 0) := by
  have key : ∀ n y, ((tot K).d (n + 1) n).hom (part K 1 n (n + 1) (g.f n y)) =
      part K 0 n n (((K.d 1 0).f n).hom (g.f n y)) -
        part K 1 (n - 1) n (g.f (n - 1) ((M.d n (n - 1)).hom y)) := fun n y => by
    refine (d_part (show 1 + n = n + 1 by omega) _).trans ?_
    rw [pow_one, neg_one_smul, ← sub_eq_add_neg]
    exact congrArg (fun z => part K 0 n n (((K.d 1 0).f n).hom (g.f n y)) - part K 1 (n - 1) n z)
      congr(ModuleCat.Hom.hom $(g.comm n (n - 1)) y)
  let H : ∀ p q, M.X p ⟶ (tot K).X q := fun p q => ModuleCat.ofHom (part K 1 p q ∘ₗ (g.f p).hom)
  have hH : ∀ p q y, (H p q).hom y = part K 1 p q (g.f p y) := fun _ _ _ => rfl
  refine ⟨⟨H, fun p q h => ?_, fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)⟩⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    rw [hH, part_eq_zero K (show 1 + p ≠ q from fun e => h (by simp [← e, add_comm]))]
    rfl
  · have e := key n y
    have e' : ((g ≫ K.d 1 0 ≫ column K).f n).hom y = part K 0 n n (((K.d 1 0).f n).hom (g.f n y)) :=
      rfl
    rw [e', sub_eq_iff_eq_add.1 e.symm]
    rcases n with _ | n
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, M.shape 0 (0 - 1) (by simp),
        zero_add]
      simp [hH]
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      refine (add_comm _ _).trans ?_
      simp [hH]

variable {K}

/-- **Contractible rows**: if the rows of a bicomplex are resolutions of `M` with contractions, then
`M` is a deformation retract of the total complex. -/
theorem exists_retraction_column {e : M ⟶ K.X 0} {ε : K.X 0 ⟶ M} {c : ∀ q, K.X q ⟶ K.X (q + 1)}
    (he : e ≫ ε = 𝟙 M) (hec : e ≫ c 0 = 0) (hc₀ : c 0 ≫ K.d 1 0 + ε ≫ e = 𝟙 _)
    (hc : ∀ q, c (q + 1) ≫ K.d (q + 2) (q + 1) + K.d (q + 1) q ≫ c q = 𝟙 _) :
    ∃ r : tot K ⟶ M, (e ≫ column K) ≫ r = 𝟙 M ∧ Nonempty (Homotopy (r ≫ e ≫ column K) (𝟙 _)) := by
  let p : ∀ n, (tot K).X n →ₗ[R] M.X n := fun n => totLift fun q s => match q with
    | 0 => if h : s = n then (eqToHom (congrArg M.X h)).hom ∘ₗ (ε.f s).hom else 0
    | _ + 1 => 0
  let S : ∀ n, (tot K).X n →ₗ[R] (tot K).X (n + 1) := fun n =>
    totLift fun q s => part K (q + 1) s (n + 1) ∘ₗ ((c q).f s).hom
  have hp₀ : ∀ n y, p n (part K 0 n n y) = ε.f n y := fun n y => by
    refine (totLift_part _ (zero_add n) y).trans ?_
    simp
  have hp₁ : ∀ n q s (h : q + 1 + s = n) y, p n (part K (q + 1) s n y) = 0 := fun n q s h y =>
    totLift_part _ h y
  -- the two sides of the contraction on one part
  have hD : ∀ n q s (h : q + s = n) y, ((tot K).d (n + 1) n).hom (S n (part K q s n y)) =
      part K q s n (((K.d (q + 1) q).f s).hom ((c q).f s y)) +
        (-1 : R) ^ (q + 1) • part K (q + 1) (s - 1) n
          ((c q).f (s - 1) (((K.X q).d s (s - 1)).hom y)) := fun n q s h y => by
    refine (congrArg _ (totLift_part _ h y)).trans
      ((d_part (show q + 1 + s = n + 1 by omega) _).trans (congrArg (_ + ·) ?_))
    exact congr((-1 : R) ^ (q + 1) • part K (q + 1) (s - 1) n
      (ModuleCat.Hom.hom $((c q).comm s (s - 1)) y))
  have hrow₀ : ∀ s y, ((K.d 1 0).f s).hom ((c 0).f s y) + e.f s (ε.f s y) = y := fun s y =>
    congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $hc₀ s) y)
  have hrow : ∀ q s y, ((K.d (q + 2) (q + 1)).f s).hom ((c (q + 1)).f s y) +
      (c q).f s (((K.d (q + 1) q).f s).hom y) = y := fun q s y =>
    congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $(hc q) s) y)
  refine exists_retraction_of_bijective (e ≫ column K) p (fun n b => ?_) S (fun n b => ?_)
    (fun n => .refl R _) (fun x => ?_) fun n x => ?_
  · exact (hp₀ n _).trans congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $he n) b)
  · refine (totLift_part _ (zero_add n) (e.f n b)).trans ?_
    exact congr(part K 1 n (n + 1) (ModuleCat.Hom.hom (HomologicalComplex.Hom.f $hec n) b)).trans
      (map_zero _)
  · suffices h : LinearMap.id = ((tot K).d 1 0).hom ∘ₗ S 0 + ((e ≫ column K).f 0).hom ∘ₗ p 0 from
      congr($h x)
    refine tot_ext fun q s hq y => ?_
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ s = 0 := by omega
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hp₀]
    refine .trans ?_ (congrArg (· + _) (hD 0 0 0 rfl y)).symm
    rw [part_eq_zero K (show 0 + 1 + (0 - 1) ≠ 0 by omega), LinearMap.zero_apply, smul_zero, add_zero]
    exact (congrArg (part K 0 0 0) (hrow₀ 0 y).symm).trans (map_add _ _ _)
  · suffices h : LinearMap.id = ((tot K).d (n + 2) (n + 1)).hom ∘ₗ S (n + 1) +
        S n ∘ₗ ((tot K).d (n + 1) n).hom + ((e ≫ column K).f (n + 1)).hom ∘ₗ p (n + 1) from
      congr($h x)
    refine tot_ext fun q s hq y => ?_
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    have hV : S n ((-1 : R) ^ q • part K q (s - 1) n (((K.X q).d s (s - 1)).hom y)) =
        -((-1 : R) ^ (q + 1) • part K (q + 1) (s - 1) (n + 1)
          ((c q).f (s - 1) (((K.X q).d s (s - 1)).hom y))) := by
      rw [map_smul, pow_succ, mul_neg_one, neg_smul, neg_neg]
      rcases s with _ | s
      · rw [(K.X q).shape 0 (0 - 1) (by simp)]
        simp
      · exact congrArg (fun z => (-1 : R) ^ q • z) (totLift_part _ (show q + s = n by omega) _)
    refine .trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hD (n + 1) q s hq y)
      ((congrArg (S n) (d_part hq y)).trans ((map_add _ _ _).trans (congrArg (_ + ·) hV)))) rfl).symm
    rcases q with _ | q
    · obtain rfl : s = n + 1 := by omega
      have h₀ : S n (part K (0 - 1) (n + 1) (n + 1 - 1) (((K.d 0 (0 - 1)).f (n + 1)).hom y)) = 0 := by
        rw [K.shape 0 (0 - 1) (by simp)]
        exact (congrArg (S n) (map_zero _)).trans (map_zero _)
      have h := congrArg (part K 0 (n + 1) (n + 1)) (hrow₀ (n + 1) y)
      rw [map_add] at h
      rw [hp₀, h₀, add_add_add_comm, add_neg_cancel, add_zero, add_zero]
      exact h.symm
    · have h₀ : S n (part K (q + 1 - 1) s (n + 1 - 1) (((K.d (q + 1) (q + 1 - 1)).f s).hom y)) =
          part K (q + 1) s (n + 1) ((c q).f s (((K.d (q + 1) q).f s).hom y)) :=
        totLift_part _ (show q + s = n by omega) _
      have h := congrArg (part K (q + 1) s (n + 1)) (hrow q s y)
      rw [map_add] at h
      rw [hp₁ _ _ _ hq, h₀, map_zero, add_zero, add_add_add_comm, add_neg_cancel, add_zero]
      exact h.symm

end StatementNotions.DerivedInduction
