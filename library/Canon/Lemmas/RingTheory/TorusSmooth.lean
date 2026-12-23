/-
Algebras that are smooth over a torus.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Smooth.Basic

/-!
# Smoothness over a torus

An algebra over a field of characteristic zero that is smooth over a torus is smooth over a second
one, if powers of the coordinates of the second are coordinates of the first, up to constants.  For
a map modulo an ideal of square zero is lifted on the coordinates of the first torus, where the
values on a subgroup can be prescribed, and roots near one are unique.

## Main results

* `Algebra.FormallySmooth.of_pow_eq`: smoothness over a second torus.
-/

open AddMonoidAlgebra

namespace Algebra.FormallySmooth

/-- A map modulo an ideal of square zero lifts with given values on the ring below. -/
theorem exists_ringHom_lift {R A D : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [FormallySmooth R A] [CommRing D] {J : Ideal D} (hJ : J ^ 2 = ⊥) (φ : R →+* D)
    (f : A →+* D ⧸ J) (h : f.comp (algebraMap R A) = (Ideal.Quotient.mk J).comp φ) :
    ∃ g : A →+* D, g.comp (algebraMap R A) = φ ∧ (Ideal.Quotient.mk J).comp g = f := by
  let := φ.toAlgebra
  obtain ⟨g, hg⟩ := FormallySmooth.comp_surjective R A J hJ
    { f with commutes' := fun r => DFunLike.congr_fun h r }
  exact ⟨g, g.comp_algebraMap, RingHom.ext fun a => DFunLike.congr_fun hg a⟩

/-- **An algebra that is smooth over a torus** is smooth over a second torus, if powers of the
coordinates of the second are coordinates of the first, up to constants. -/
theorem of_pow_eq {k T Λ X : Type*} [Field k] [CharZero k] [CommRing T] [Nontrivial T]
    [Algebra k T] [AddCommGroup Λ] [AddCommGroup X] [Module.Free ℤ X] [Algebra k[X] T]
    [IsScalarTower k k[X] T] [FormallySmooth k[X] T] [Algebra k[Λ] T] [IsScalarTower k k[Λ] T]
    (e : Λ →+ X) (he : Function.Injective e) (c : Λ → k) {l : ℕ} (hl : l ≠ 0)
    (h : ∀ μ, algebraMap k[Λ] T (.single μ 1) ^ l = c μ • algebraMap k[X] T (.single (e μ) 1)) :
    FormallySmooth k[Λ] T := by
  refine .of_comp_surjective fun D _ _ J hJ f => ?_
  let := Algebra.compHom D (algebraMap k k[Λ])
  have : IsScalarTower k k[Λ] D := .of_algebraMap_eq fun _ => rfl
  have hJ2 {i j : D} (hi : i ∈ J) (hj : j ∈ J) : i * j = 0 := by
    have h1 := Ideal.mul_mem_mul hi hj
    rwa [← pow_two, hJ, Ideal.mem_bot] at h1
  -- the constants are multiplicative
  have hu (μ ν : Λ) : algebraMap k[Λ] T (.single (μ + ν) 1) =
      algebraMap k[Λ] T (.single μ 1) * algebraMap k[Λ] T (.single ν 1) := by
    rw [← map_mul, single_mul_single, one_mul]
  have ht (x y : X) : algebraMap k[X] T (.single (x + y) 1) =
      algebraMap k[X] T (.single x 1) * algebraMap k[X] T (.single y 1) := by
    rw [← map_mul, single_mul_single, one_mul]
  have hc (μ : Λ) : algebraMap k T (c μ) = algebraMap k[Λ] T (.single μ 1) ^ l *
      algebraMap k[X] T (.single (-e μ) 1) := by
    rw [h, smul_mul_assoc, ← ht, add_neg_cancel, ← one_def, map_one, algebraMap_eq_smul_one]
  let C : Multiplicative Λ →* k :=
    { toFun μ := c μ.toAdd
      map_one' := (algebraMap k T).injective (by
        rw [hc, toAdd_one, map_zero, neg_zero, ← one_def, ← one_def]
        simp)
      map_mul' μ ν := (algebraMap k T).injective (by
        rw [map_mul (algebraMap k T), hc, hc, hc, toAdd_mul, hu, map_add, neg_add, ht, mul_pow]
        ring) }
  -- the units near one
  let σ : J →+ Additive Dˣ := AddMonoidHom.mk' (fun j => .ofMul ⟨1 + j, 1 - j,
    by linear_combination -hJ2 j.2 j.2, by linear_combination -hJ2 j.2 j.2⟩) fun i j =>
      congrArg Additive.ofMul (Units.ext (by
        show (1 : D) + (i + j) = (1 + i) * (1 + j)
        linear_combination -hJ2 i.2 j.2))
  have hσ : Function.Injective σ := fun i j hij => Subtype.ext <|
    add_left_cancel (congrArg (fun u => ((Additive.toMul u : Dˣ) : D)) hij : (1 : D) + i = 1 + j)
  -- a lift of the coordinates of the first torus
  let π : Additive Dˣ →+ Additive (D ⧸ J)ˣ :=
    MonoidHom.toAdditive (Units.map (Ideal.Quotient.mk J : D →* D ⧸ J))
  have hπ : Function.Surjective π := fun u => by
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (u.toMul : D ⧸ J)
    have h1 : IsUnit d := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hJ⟩).1 (hd ▸ u.toMul.isUnit)
    exact ⟨.ofMul h1.unit, congrArg Additive.ofMul (Units.ext hd)⟩
  have hπσ (u : Additive Dˣ) (hu : π u = 0) : ∃ j, σ j = u := by
    have h1 : Ideal.Quotient.mk J (u.toMul : D) = Ideal.Quotient.mk J 1 :=
      congrArg (fun v => ((Additive.toMul v : (D ⧸ J)ˣ) : D ⧸ J)) hu
    exact ⟨⟨_, Ideal.Quotient.eq.1 h1⟩, congrArg Additive.ofMul (Units.ext (add_sub_cancel _ _))⟩
  have hπσ' (j : J) : π (σ j) = 0 := congrArg Additive.ofMul <| Units.ext <| by
    show Ideal.Quotient.mk J (1 + j) = 1
    rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.2 j.2, add_zero]
  let t : Multiplicative X →* T := (algebraMap k[X] T : _ →* T).comp (of k X)
  let ψ : Multiplicative Λ →* D := (algebraMap k[Λ] D : _ →* D).comp (of k Λ)
  obtain ⟨t₀, ht₀⟩ := Module.projective_lifting_property π.toIntLinearMap
    (MonoidHom.toAdditiveRight ((f : T →* D ⧸ J).comp t).toHomUnits).toIntLinearMap hπ
  let δ₀ : Λ →+ Additive Dˣ := l • MonoidHom.toAdditiveRight ψ.toHomUnits -
    (MonoidHom.toAdditiveRight ((algebraMap k D : k →* D).comp C).toHomUnits +
      t₀.toAddMonoidHom.comp e)
  have hfk (a : k) : f (algebraMap k T a) = Ideal.Quotient.mk J (algebraMap k D a) := by
    rw [IsScalarTower.algebraMap_apply k k[Λ] T]
    exact f.commutes _
  have hδ₀ (μ : Λ) : π (δ₀ μ) = 0 := by
    have h1 : π (t₀ (e μ)) = _ := DFunLike.congr_fun ht₀ (e μ)
    have h2 : Ideal.Quotient.mk J (algebraMap k[Λ] D (.single μ 1)) ^ l =
        Ideal.Quotient.mk J (algebraMap k D (c μ)) * f (algebraMap k[X] T (.single (e μ) 1)) := by
      rw [← hfk, ← map_mul, ← smul_def, ← h, map_pow, f.commutes]
      rfl
    show π (l • _ - (_ + t₀ (e μ))) = 0
    rw [map_sub, sub_eq_zero, map_nsmul, map_add, h1]
    exact congrArg Additive.ofMul (Units.ext ((Units.val_pow_eq_pow_val _ _).trans h2))
  choose δ hδ using fun μ => hπσ _ (hδ₀ μ)
  let : DivisibleBy J ℤ :=
    { div j n := (n : k)⁻¹ • j
      div_zero := by simp
      div_cancel {n} j hn := by
        rw [← Int.cast_smul_eq_zsmul k, smul_inv_smul₀ (Int.cast_ne_zero.2 hn)] }
  obtain ⟨δ', hδ'⟩ := (Module.Baer.of_divisible J).extension_property_addMonoidHom e he
    (AddMonoidHom.mk' δ fun μ ν => hσ (by rw [map_add, hδ, hδ, hδ, map_add]))
  -- with the right powers on the second torus
  let t' : X →+ Additive Dˣ := t₀.toAddMonoidHom + σ.comp δ'
  have ht' (μ : Λ) : algebraMap k[Λ] D (.single μ 1) ^ l =
      algebraMap k D (c μ) * ((t' (e μ)).toMul : D) := by
    have h1 : σ (δ' (e μ)) = δ₀ μ := (congrArg σ (DFunLike.congr_fun hδ' μ)).trans (hδ μ)
    have h2 : l • MonoidHom.toAdditiveRight ψ.toHomUnits μ =
        MonoidHom.toAdditiveRight ((algebraMap k D : k →* D).comp C).toHomUnits μ + t' (e μ) := by
      show _ = _ + (t₀ (e μ) + σ (δ' (e μ)))
      rw [h1]
      show _ = _ + (t₀ (e μ) + (l • _ - (_ + t₀ (e μ))))
      abel
    exact (Units.val_pow_eq_pow_val _ _).symm.trans
      (congrArg (fun v => ((Additive.toMul v : Dˣ) : D)) h2)
  let φ := AddMonoidAlgebra.lift k D X ((Units.coeHom D).comp (MonoidHom.toAdditiveRight.symm t'))
  have hφ (x : X) : φ (.single x 1) = ((t' x).toMul : D) := by simp [φ]
  have hfφ : (f : T →+* D ⧸ J).comp (algebraMap k[X] T) = (Ideal.Quotient.mk J).comp φ := by
    refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) fun x => ?_
    · have h1 : algebraMap k[X] T (algebraMap k k[X] a) = algebraMap k T a :=
        (IsScalarTower.algebraMap_apply k k[X] T a).symm
      exact (congrArg f h1).trans ((hfk a).trans (congrArg _ (φ.commutes a).symm))
    · have h1 : π (t' x) = _ := (map_add π _ _).trans
        ((congrArg₂ (· + ·) (DFunLike.congr_fun ht₀ x) (hπσ' (δ' x))).trans (add_zero _))
      exact (congrArg (fun v => ((Additive.toMul v : (D ⧸ J)ˣ) : D ⧸ J)) h1).symm.trans
        (congrArg _ (hφ x).symm)
  obtain ⟨g, hg, hgf⟩ := exists_ringHom_lift hJ _ _ hfφ
  have hgk (a : k) : g (algebraMap k T a) = algebraMap k D a := by
    rw [IsScalarTower.algebraMap_apply k k[X] T]
    exact (DFunLike.congr_fun hg _).trans (φ.commutes a)
  -- the roots near one are unique
  have hpow {j : D} (hj : j ∈ J) (n : ℕ) : (1 + j) ^ n = 1 + n * j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      push_cast
      linear_combination (n : D) * hJ2 hj hj
  have hgu (μ : Λ) : g (algebraMap k[Λ] T (.single μ 1)) = algebraMap k[Λ] D (.single μ 1) := by
    have h1 : algebraMap k[Λ] D (.single μ 1) * algebraMap k[Λ] D (.single (-μ) 1) = 1 := by
      rw [← map_mul, single_mul_single, add_neg_cancel, one_mul, ← one_def, map_one]
    have h2 : g (algebraMap k[Λ] T (.single μ 1)) ^ l = algebraMap k[Λ] D (.single μ 1) ^ l := by
      rw [ht', ← map_pow, h, smul_def, map_mul, hgk, ← hφ]
      exact congrArg _ (DFunLike.congr_fun hg _)
    have h3 : g (algebraMap k[Λ] T (.single μ 1)) - algebraMap k[Λ] D (.single μ 1) ∈ J :=
      Ideal.Quotient.eq.1 ((DFunLike.congr_fun hgf _).trans (f.commutes _))
    have h4 := J.mul_mem_right (algebraMap k[Λ] D (.single (-μ) 1)) h3
    have h5 := hpow h4 l
    rw [sub_mul, h1, add_sub_cancel, mul_pow, h2, ← mul_pow, h1, one_pow, left_eq_add,
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k] at h5
    have h6 := (smul_eq_zero.1 h5).resolve_left (Nat.cast_ne_zero.2 hl)
    linear_combination algebraMap k[Λ] D (.single μ 1) * h6 -
      g (algebraMap k[Λ] T (.single μ 1)) * h1
  have hgΛ : g.comp (algebraMap k[Λ] T) = algebraMap k[Λ] D := by
    refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) hgu
    have h1 : algebraMap k[Λ] T (algebraMap k k[Λ] a) = algebraMap k T a :=
      (IsScalarTower.algebraMap_apply k k[Λ] T a).symm
    exact (congrArg g h1).trans (hgk a)
  exact ⟨{ g with commutes' := DFunLike.congr_fun hgΛ },
    AlgHom.ext fun x => DFunLike.congr_fun hgf x⟩

end Algebra.FormallySmooth
