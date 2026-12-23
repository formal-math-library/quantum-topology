import Canon.Lemmas.Subfactor.EvenBimodSimple
import Canon.Lemmas.Subfactor.EvenRank
import Canon.Lemmas.TensorCat.FPdimUnique

/-!
# The rank of an even bimodule is its Frobenius–Perron dimension

Let `N` be a subalgebra of a complex algebra `M` with a trace, a map `E : M → N` that preserves
it and a finite dual basis of index `r`, as in `Subfactor.exists_rank_isEvenBimodule`. When the
even bimodules of `N` in `M` form a fusion category, the right rank over `N` of an even bimodule
is its Frobenius–Perron dimension (`Subfactor.rightRank_eq_FPdim`): the rank is additive on
direct sums, non-negative and multiplied by `r` under the tensor product with `M` on the right,
the tensor powers of `M` contain every simple even bimodule, and such a function is the
Frobenius–Perron dimension up to its value `1` on the unit bimodule
(`TensorCat.FrobeniusPerron.eq_mul_FPdim_of_map_biprod`).

## Main results

* `Subfactor.EvenBimod.exists_hom_iterate_ne_zero`: every simple even bimodule has a non-zero map
  into a tensor power of `M`.
* `Subfactor.rightRank_eq_FPdim`: the rank is the Frobenius–Perron dimension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The tensor powers of the bimodule `M` in the category of the even bimodules are its tensor
powers as bimodules. -/
theorem EvenBimod.iterate_tensor_obj (n : ℕ) :
    ((fun Y : EvenBimod N => (⟨inclusionBimodule N, isEvenBimodule_inclusionBimodule N⟩ :
        EvenBimod N) ⊗ Y)^[n] (𝟙_ (EvenBimod N))).obj =
      (fun Y : BimodCatB ℂ ↥N => inclusionBimodule N ⊗ Y)^[n] (𝟙_ (BimodCatB ℂ ↥N)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- Every simple even bimodule has a non-zero map into a tensor power of the bimodule `M`: it is
a retract of a finite direct sum of these powers. -/
theorem EvenBimod.exists_hom_iterate_ne_zero (S : EvenBimod N) (hS : Simple S) :
    ∃ (n : ℕ) (f : S ⟶ (fun Y : EvenBimod N =>
      (⟨inclusionBimodule N, isEvenBimodule_inclusionBimodule N⟩ : EvenBimod N) ⊗ Y)^[n]
        (𝟙_ (EvenBimod N))), f ≠ 0 := by
  obtain ⟨ι, hι, a, ⟨R⟩⟩ := summandOfPowers_of_isEvenBimodule N S.property
  have hex : ∃ i, R.i ≫ biproduct.π _ i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : R.i = 0 := biproduct.hom_ext _ _ fun i => by rw [hcon i, zero_comp]
    have h1 : 𝟙 S.obj = 0 := by rw [← R.retract, h0, zero_comp]
    exact id_nonzero S ((EvenBimod.hom_eq_zero_iff (𝟙 S)).mp h1)
  obtain ⟨i, hi⟩ := hex
  refine ⟨a i, ObjectProperty.homMk
    ((R.i ≫ biproduct.π _ i) ≫ eqToHom (EvenBimod.iterate_tensor_obj (N := N) (a i)).symm),
    fun h => hi ?_⟩
  have h3 : (R.i ≫ biproduct.π _ i) ≫
      eqToHom (EvenBimod.iterate_tensor_obj (N := N) (a i)).symm = 0 :=
    (EvenBimod.hom_eq_zero_iff _).mpr h
  have h4 := congrArg (fun f => f ≫ eqToHom (EvenBimod.iterate_tensor_obj (N := N) (a i))) h3
  simpa using h4

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  {r : ℝ} (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
  (htr1 : tr 1 = 1)
  (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (TensorPowerSucc.traceRestrict N tr)
    (TensorPowerSucc N k))
  (hfus : TensorCat.IsFusion ℂ (EvenBimod N))

include hEN hEr hb hbr htr htrE htr1 hX hfus in
/-- **The rank is the Frobenius–Perron dimension.** When the even bimodules of `N` in `M` form a
fusion category, the right rank over `N` of an even bimodule is its Frobenius–Perron
dimension. -/
theorem rightRank_eq_FPdim (X : EvenBimod N) :
    rightRank (TensorPowerSucc.traceRestrict N tr) X.obj = TensorCat.FPdim X := by
  have := hfus
  have hτ : ∀ a b : ↥N, TensorPowerSucc.traceRestrict N tr (a * b) =
      TensorPowerSucc.traceRestrict N tr (b * a) := fun a b => htr _ _
  have hrk : ∀ Z : EvenBimod N, ∃ c : ℝ,
      HasRightRank (A := ↥N) N le_rfl (TensorPowerSucc.traceRestrict N tr) Z.obj.toModuleCat c ∧
        0 ≤ c := fun Z => by
    obtain ⟨c, hc, hc0, -⟩ := Z.property.exists_hasRightRank hX
    exact ⟨c, hc, hc0⟩
  have key := TensorCat.FrobeniusPerron.eq_mul_FPdim_of_map_biprod ℂ (C := EvenBimod N)
    (⟨inclusionBimodule N, isEvenBimodule_inclusionBimodule N⟩ : EvenBimod N)
    EvenBimod.exists_hom_iterate_ne_zero
    (fun Z => rightRank (TensorPowerSucc.traceRestrict N tr) Z.obj)
    (fun A B ⟨e⟩ => by
      obtain ⟨c, hc, -⟩ := hrk A
      have h := HasRightRank.of_split (fun _ : Unit => e.hom.hom) (fun _ : Unit => e.inv.hom)
        (fun _ => congrArg (fun f : A ⟶ A => f.hom) e.hom_inv_id)
        (by
          rw [Fintype.sum_unique]
          exact congrArg (fun f : B ⟶ B => f.hom) e.inv_hom_id) (fun _ => hc)
      rw [Fintype.sum_unique] at h
      rw [rightRank_eq hτ hc, rightRank_eq hτ h])
    (fun A B c hc => by
      obtain ⟨a, ha, -⟩ := hrk A
      obtain ⟨a', ha', -⟩ := hrk B
      have h := HasRightRank.of_split (τ := TensorPowerSucc.traceRestrict N tr)
        (S := fun t : Bool => cond t A.obj B.obj) (X := c.pt.obj)
        (fun t => Bool.rec (motive := fun t => (cond t A.obj B.obj ⟶ c.pt.obj))
          c.inr.hom c.inl.hom t)
        (fun t => Bool.rec (motive := fun t => (c.pt.obj ⟶ cond t A.obj B.obj))
          c.snd.hom c.fst.hom t)
        (fun t => by
          cases t
          · exact congrArg (fun f : B ⟶ B => f.hom) c.inr_snd
          · exact congrArg (fun f : A ⟶ A => f.hom) c.inl_fst)
        (by
          rw [Fintype.sum_bool]
          exact congrArg (fun f : c.pt ⟶ c.pt => f.hom) (IsBilimit.binary_total hc))
        (ρ := fun t => cond t (a : ℂ) (a' : ℂ)) (fun t => by cases t <;> assumption)
      rw [Fintype.sum_bool] at h
      rw [rightRank_eq hτ ha, rightRank_eq hτ ha', rightRank_eq hτ h]
      simp)
    (fun Z _ => by
      obtain ⟨c, hc, hc0⟩ := hrk Z
      rw [rightRank_eq hτ hc, Complex.ofReal_re]
      exact hc0)
    (lam := r)
    (fun Z => by
      obtain ⟨c, hc, -⟩ := hrk Z
      have h := HasRightRank.tensor_inclusionBimodule hEN hEr b bs hb hbr tr htr htrE Z.obj hc
      have e1 : rightRank (TensorPowerSucc.traceRestrict N tr)
          (Z ⊗ (⟨inclusionBimodule N, isEvenBimodule_inclusionBimodule N⟩ : EvenBimod N)).obj =
          ((r : ℂ) * c).re := rightRank_eq hτ h
      rw [e1, rightRank_eq hτ hc]
      simp)
    X
  have hone : rightRank (TensorPowerSucc.traceRestrict N tr) (𝟙_ (EvenBimod N)).obj = 1 := by
    have e1 : rightRank (TensorPowerSucc.traceRestrict N tr) (𝟙_ (EvenBimod N)).obj = _ :=
      rightRank_eq hτ (hasRightRank_unit _)
    rw [e1]
    show (tr ((1 : ↥N) : M)).re = 1
    rw [OneMemClass.coe_one, htr1, Complex.one_re]
  rw [key, hone, one_mul]

end Subfactor
