/-
Reduction modulo two of the complexes given by integral matrices.
-/
import Canon.Lemmas.MonopoleFloer.ModTwo.UniversalCoefficients
import Canon.MonopoleFloer.IntegralHomology

/-!
# Integral matrices modulo two

An integral matrix with finite rows whose square vanishes has a homology, which determines the one
of its reduction modulo two.  The matrices of the monopole complexes are reduced entry by entry, and
a signed count reduces to the number of its members, as every sign is odd.

## Main results

* `MonopoleFloer.nonempty_matrixHomology_modTwo`: the homology of the reduced matrix.
* `MonopoleFloer.map_checkMatrix`, `MonopoleFloer.map_hatMatrix`,
  `MonopoleFloer.map_checkMapMatrix`: the matrices over another ring.
* `MonopoleFloer.intCast_signedCount`: signed counts.
-/

open Set

noncomputable section

namespace MonopoleFloer

section Homology

variable {G : Type*} {k : G → G → ℤ}

/-- A change of coefficients commutes with the endomorphism of a matrix with finite rows. -/
theorem mapRange_matrixEndomorphism {R : Type*} [CommRing R] (hk : ∀ x, {y | k x y ≠ 0}.Finite)
    (v : G →₀ ℤ) :
    Finsupp.mapRange.addMonoidHom (Int.castAddHom R) (matrixEndomorphism k v) =
      matrixEndomorphism (fun x y => (k x y : R))
        (Finsupp.mapRange.addMonoidHom (Int.castAddHom R) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x a =>
    rw [Finsupp.mapRange.addMonoidHom_apply _ (Finsupp.single x a), Finsupp.mapRange_single,
      matrixEndomorphism, matrixEndomorphism, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_zsmul, AddMonoidHom.map_finsum]
    · simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, Int.coe_castAddHom]
      exact (Int.cast_smul_eq_zsmul R a _).symm
    · exact (hk x).subset fun y hy h => hy (Finsupp.single_eq_zero.2 h)

/-- A product of matrices with finite rows that vanishes does so modulo two. -/
theorem matrixEndomorphism_comp_self_modTwo (hk : ∀ x, {y | k x y ≠ 0}.Finite)
    (h : matrixEndomorphism k ∘ₗ matrixEndomorphism k = 0) :
    matrixEndomorphism (fun x y => (k x y : ZMod 2)) ∘ₗ
      matrixEndomorphism (fun x y => (k x y : ZMod 2)) = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := Finsupp.mapRange_surjective _ (map_zero (Int.castAddHom (ZMod 2)))
    (ZMod.intCast_surjective (n := 2)) v
  have h' := congrArg (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)))
    (LinearMap.congr_fun h v)
  rwa [LinearMap.comp_apply, mapRange_matrixEndomorphism hk, mapRange_matrixEndomorphism hk] at h'

/-- Endomorphisms of matrices with finite rows that commute do so modulo two. -/
theorem commute_matrixEndomorphism_modTwo {v : G → G → ℤ} (hk : ∀ x, {y | k x y ≠ 0}.Finite)
    (hv : ∀ x, {y | v x y ≠ 0}.Finite)
    (h : Commute (matrixEndomorphism v) (matrixEndomorphism k)) :
    Commute (matrixEndomorphism fun x y => (v x y : ZMod 2))
      (matrixEndomorphism fun x y => (k x y : ZMod 2)) := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨w, rfl⟩ := Finsupp.mapRange_surjective _ (map_zero (Int.castAddHom (ZMod 2)))
    (ZMod.intCast_surjective (n := 2)) w
  have h' := congrArg (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)))
    (LinearMap.congr_fun h.eq w)
  rwa [Module.End.mul_apply, Module.End.mul_apply, mapRange_matrixEndomorphism hv,
    mapRange_matrixEndomorphism hk, mapRange_matrixEndomorphism hk,
    mapRange_matrixEndomorphism hv] at h'

/-- **The homology of a matrix determines that of its reduction modulo two.** -/
theorem nonempty_matrixHomology_modTwo (hk : ∀ x, {y | k x y ≠ 0}.Finite)
    (hd : ∀ v, matrixEndomorphism k (matrixEndomorphism k v) = 0) :
    Nonempty (matrixHomology (fun x y => (k x y : ZMod 2)) ≃+ ModTwo (matrixHomology k)) := by
  refine nonempty_addEquiv_modTwo (r := Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)))
    (Finsupp.mapRange_surjective _ (map_zero _) (ZMod.intCast_surjective (n := 2))) (fun v hv => ?_)
    (fun v hv => Finsupp.ext fun x => ?_) hd (mapRange_matrixEndomorphism hk)
  · refine ⟨v.mapRange (fun a => a / 2) (by simp), Finsupp.ext fun x => ?_⟩
    have h : ((v x : ℤ) : ZMod 2) = 0 := DFunLike.congr_fun hv x
    simpa using Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h)
  · have h := DFunLike.congr_fun hv x
    simpa using h

end Homology

section Entries

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {A : Type*} {O S U : Set A}
  {n nb m mb : A → A → R} {n' nb' m' mb' : A → A → R'}

/-- The entries of the “to” differential over another ring. -/
theorem map_checkMatrix (hn : ∀ x ∈ O ∪ U, ∀ y ∈ O ∪ S, f (n x y) = n' x y)
    (hb : ∀ x ∈ S, ∀ y ∈ S ∪ U, f (nb x y) = nb' x y) (x y : ↥(O ∪ S))
    (h : {c ∈ U | nb x c * n c y ≠ 0}.Finite) :
    f (checkMatrix O S U n nb x y) = checkMatrix O S U n' nb' x y := by
  rw [checkMatrix, checkMatrix]
  split_ifs with hO hS
  · exact hn x (.inl hO) y y.2
  all_goals
    have hx := x.2.resolve_left hO
    refine (map_sub f _ _).trans (congrArg₂ _ ?_ ((f.toAddMonoidHom.map_finsum_mem' h).trans
      (finsum_mem_congr rfl fun c hc => (map_mul f _ _).trans
        (congrArg₂ _ (hb x hx c (.inr hc)) (hn c (.inr hc) y y.2)))))
  · exact hb x hx y (.inl hS)
  · exact map_zero f

/-- The entries of the “from” differential over another ring. -/
theorem map_hatMatrix (hn : ∀ x ∈ O ∪ U, ∀ y ∈ O ∪ S, f (n x y) = n' x y)
    (hb : ∀ x ∈ S ∪ U, ∀ y ∈ U, f (nb x y) = nb' x y) (x y : ↥(O ∪ U))
    (h : {c ∈ S | n x c * nb c y ≠ 0}.Finite) :
    f (hatMatrix O S U n nb x y) = hatMatrix O S U n' nb' x y := by
  rw [hatMatrix, hatMatrix]
  split_ifs with hO hU
  · exact hn x x.2 y (.inl hO)
  all_goals
    have hy := y.2.resolve_left hO
    refine (map_sub f _ _).trans (congrArg₂ _ ((map_neg f _).trans (congrArg Neg.neg ?_))
      ((f.toAddMonoidHom.map_finsum_mem' h).trans (finsum_mem_congr rfl fun c hc =>
        (map_mul f _ _).trans (congrArg₂ _ (hn x x.2 c (.inr hc)) (hb c (.inl hc) y hy)))))
  · exact hb x (.inr hU) y hy
  · exact map_zero f

/-- The entries of the map `U` over another ring. -/
theorem map_checkMapMatrix (hn : ∀ x ∈ O ∪ U, ∀ y ∈ O ∪ S, f (n x y) = n' x y)
    (hb : ∀ x ∈ S, ∀ y ∈ S ∪ U, f (nb x y) = nb' x y)
    (hm : ∀ x ∈ O ∪ U, ∀ y ∈ O ∪ S, f (m x y) = m' x y)
    (hmb : ∀ x ∈ S, ∀ y ∈ S ∪ U, f (mb x y) = mb' x y) (x y : ↥(O ∪ S))
    (h : {c ∈ U | nb x c * m c y + mb x c * n c y ≠ 0}.Finite) :
    f (checkMapMatrix O S U n nb m mb x y) = checkMapMatrix O S U n' nb' m' mb' x y := by
  rw [checkMapMatrix, checkMapMatrix]
  split_ifs with hO hS
  · exact hm x (.inl hO) y y.2
  all_goals
    have hx := x.2.resolve_left hO
    refine (map_sub f _ _).trans (congrArg₂ _ ?_ ((f.toAddMonoidHom.map_finsum_mem' h).trans
      (finsum_mem_congr rfl fun c hc => (map_add f _ _).trans (congrArg₂ _
        ((map_mul f _ _).trans (congrArg₂ _ (hb x hx c (.inr hc)) (hm c (.inr hc) y y.2)))
        ((map_mul f _ _).trans (congrArg₂ _ (hmb x hx c (.inr hc)) (hn c (.inr hc) y y.2)))))))
  · exact hmb x hx y (.inl hS)
  · exact map_zero f

end Entries

/-- A signed count in which every member has exactly one sign, a unit, reduces to the number of the
members. -/
theorem intCast_signedCount {α : Type*} {S : Set α} {R : α → ℤ → Prop}
    (h : ∀ P ∈ S, ∃! σ, R P σ) (hR : ∀ P ∈ S, ∀ σ, R P σ → IsUnit σ) :
    (signedCount S R : ZMod 2) = parity S := by
  classical
  rw [signedCount, parity]
  split_ifs with hS
  · have h1 : ∀ P ∈ S, (Int.castAddHom (ZMod 2)) (if h : ∃! σ, R P σ then h.choose else 0) = 1 := by
      intro P hP
      rw [dif_pos (h P hP)]
      rcases Int.isUnit_iff.1 (hR P hP _ (h P hP).choose_spec.1) with h2 | h2 <;> rw [h2] <;> rfl
    refine (AddMonoidHom.map_finsum_mem _ _ hS).trans ((finsum_mem_congr rfl h1).trans ?_)
    rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, nsmul_one,
      Set.ncard_eq_toFinset_card _ hS]
  · rw [Set.Infinite.ncard hS]
    rfl

end MonopoleFloer
