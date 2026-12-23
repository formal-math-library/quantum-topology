/-
Twisted actions are dg modules over the dot-sliding algebra.
-/
import Canon.Lemmas.Soergel.DotSlidingAlgebra.Basic
import Canon.Soergel.TwistedAction

/-!
# Modules over the dot-sliding algebra

The relations of `Soergel.IsTwistedAction` hold for elements of an algebra exactly when they are the
values of the generators of the dg algebra `𝒜_w` of Gorsky, Hogancamp and Mellit under a
homomorphism compatible with the differentials.  So a `Soergel.TwistedAction` on a complex of graded
bimodules is the same as a structure of a dg module over `𝒜_w` on it.

## Main results

* `Soergel.DotSliding.isTwistedAction_iff`
* `Soergel.DotSliding.exists_equiv_modules`
-/

open MvPolynomial ExteriorAlgebra

noncomputable section

namespace Soergel.DotSliding

variable {k ι A : Type*} [CommRing k] {N : ℕ∞} [DecidableEq ι] [Fintype ι] [Ring A] [Algebra k A]

/-- **Modules over the dot-sliding algebra.**  Elements of a `k`-algebra `A` satisfy the relations
of `Soergel.IsTwistedAction` exactly when they are the values of the generators of the algebra
`𝒜_w`, for `w = σ⁻¹`, under a homomorphism to `A` that takes the differential of `𝒜_w` to the
graded commutator with `d`. -/
theorem isTwistedAction_iff {σ : Equiv.Perm ι} {x y ξ : ι → A} {d : A} {u : ℕ → A} :
    IsTwistedAction σ x y d ξ u (fun _ => ⊤) N ↔
      d * d = 0 ∧ u 0 = 0 ∧ (∀ l : ℕ, N < l → u l = 0) ∧ ∃ ρ : DotAlgebra k ι N →ₐ[k] A,
        (∀ i, ρ (left i) = x i) ∧ (∀ i, ρ (right i) = y i) ∧ (∀ i, ρ (odd i) = ξ i) ∧
        (∀ l : Index N, ρ (higher l) = u l) ∧
        ∀ a, d * ρ a - ρ (CliffordAlgebra.involute a) * d = ρ (differential σ a) := by
  constructor
  · intro h
    refine ⟨h.d_d, h.u_zero, h.u_eq_zero, ?_⟩
    obtain ⟨f, hfx, hfy, hfu⟩ := exists_coeff_algHom (k := k) (u := fun l : Index N => u l)
      h.x_x h.y_y h.x_y (fun i l => h.x_u i l) (fun i l => h.y_u i l) (fun l m => h.u_u l m)
      h.map_symmetric
    obtain ⟨ρ, hρ, hρo⟩ := ExteriorAlgebra.exists_algHom f ξ
      (fun s i => commute_of_generators (fun j => by rw [hfx]; exact h.x_ξ j i)
        (fun j => by rw [hfy]; exact h.y_ξ j i) (fun l => by rw [hfu]; exact h.u_ξ l i) s)
      h.ξ_sq h.ξ_ξ
    have hl (i) : ρ (left i) = x i := (hρ _).trans (hfx i)
    have hr (i) : ρ (right i) = y i := (hρ _).trans (hfy i)
    have hu (l : Index N) : ρ (higher l) = u l := (hρ _).trans (hfu l)
    have ho (i) : ρ (odd i) = ξ i := hρo i
    refine ⟨ρ, hl, hr, ho, hu, fun a => ?_⟩
    induction a using induction with
    | hl i =>
      rw [left, involute_coeff, ← left, hl, differential_left, map_zero, ← (h.x_d i).eq, sub_self]
    | hr i =>
      rw [right, involute_coeff, ← right, hr, differential_right, map_zero, ← (h.y_d i).eq,
        sub_self]
    | ho i =>
      rw [involute_odd, map_neg, ho, differential_odd, map_sub, hl, hr, neg_mul, sub_neg_eq_add,
        h.d_ξ]
    | hu l =>
      rw [higher, involute_coeff, ← higher, hu, differential_higher, map_sum, h.d_u l l.2.2]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ho, map_hTwo, hl, hr]
    | hk c =>
      have h1 : CliffordAlgebra.involute (algebraMap k (DotAlgebra k ι N) c) =
          algebraMap k _ c := by
        rw [IsScalarTower.algebraMap_apply k (Coeff k ι N), involute_coeff]
      rw [h1, ρ.commutes, differential_algebraMap, map_zero, Algebra.commutes, sub_self]
    | hadd a b ha hb =>
      rw [map_add, map_add, map_add, map_add, map_add, ← ha, ← hb]
      noncomm_ring
    | hmul a b ha hb =>
      rw [differential_mul, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, ← ha, ← hb]
      noncomm_ring
  · rintro ⟨hdd, hu0, huN, ρ, hl, hr, ho, hu, hd⟩
    have hcoeff (s : Coeff k ι N) (a : DotAlgebra k ι N) :
        Commute (ρ (algebraMap _ _ s)) (ρ a) := (Algebra.commute_algebraMap_left s a).map ρ
    have hlc (i) (a) : Commute (x i) (ρ a) := hl i ▸ hcoeff _ a
    have hrc (i) (a) : Commute (y i) (ρ a) := hr i ▸ hcoeff _ a
    have hu' (l : ℕ) : u l = 0 ∨ ∃ m : Index N, (m : ℕ) = l ∧ ρ (higher m) = u l := by
      by_cases h0 : l = 0
      · exact .inl (h0 ▸ hu0)
      · by_cases hN : (l : ℕ∞) ≤ N
        · exact .inr ⟨⟨l, h0, hN⟩, rfl, hu ⟨l, h0, hN⟩⟩
        · exact .inl (huN l (not_le.1 hN))
    have huc (l : ℕ) (a) : Commute (u l) (ρ a) := by
      obtain h | ⟨m, -, h⟩ := hu' l
      · rw [h]
        exact Commute.zero_left _
      · rw [← h]
        exact hcoeff _ a
    have hcd (s : Coeff k ι N) : d * ρ (algebraMap _ _ s) - ρ (algebraMap _ _ s) * d =
        ρ (differential σ (algebraMap _ _ s)) := by
      have := hd (algebraMap _ _ s)
      rwa [involute_coeff] at this
    exact
      { x_x := fun i j => hl j ▸ hlc i _
        y_y := fun i j => hr j ▸ hrc i _
        x_y := fun i j => hr j ▸ hlc i _
        map_symmetric := fun φ ψ hφ hψ p hp => by
          have h1 : φ = ρ.toRingHom.comp ((algebraMap (Coeff k ι N) _).comp
              (C.comp (Base.inl.toRingHom.comp (MvPolynomial.map (Int.castRingHom k))))) :=
            ringHom_eq_of_X fun i => by
              rw [hφ, ← hl]
              simp [left]
          have h2 : ψ = ρ.toRingHom.comp ((algebraMap (Coeff k ι N) _).comp
              (C.comp (Base.inr.toRingHom.comp (MvPolynomial.map (Int.castRingHom k))))) :=
            ringHom_eq_of_X fun i => by
              rw [hψ, ← hr]
              simp [right]
          have h3 : (p.map (Int.castRingHom k)).IsSymmetric := hp.map _
          rw [h1, h2]
          exact congrArg (fun b => ρ (algebraMap (Coeff k ι N) _ (C b))) (Base.inl_eq_inr h3)
        x_d := fun i => by
          have := hcd (C (Base.inl (X i)))
          rw [← left, differential_left, map_zero, hl, sub_eq_zero] at this
          exact this.symm
        y_d := fun i => by
          have := hcd (C (Base.inr (X i)))
          rw [← right, differential_right, map_zero, hr, sub_eq_zero] at this
          exact this.symm
        x_ξ := fun i j => ho j ▸ hlc i _
        y_ξ := fun i j => ho j ▸ hrc i _
        x_u := fun i l => by
          rw [← hl]
          exact (huc l _).symm
        y_u := fun i l => by
          rw [← hr]
          exact (huc l _).symm
        u_u := fun l m => by
          obtain h | ⟨m', -, h⟩ := hu' m
          · rw [h]
            exact Commute.zero_right _
          · rw [← h]
            exact huc l _
        u_ξ := fun l i => ho i ▸ huc l _
        d_d := hdd
        ξ_sq := fun i => by rw [← ho, ← map_mul, odd, gen_mul_self, map_zero]
        ξ_ξ := fun i j => by rw [← ho, ← ho, ← map_mul, ← map_mul, odd, odd, gen_mul_gen, map_neg]
        d_ξ := fun i => by
          have := hd (odd i)
          rwa [involute_odd, map_neg, ho, differential_odd, map_sub, hl, hr, neg_mul,
            sub_neg_eq_add] at this
        u_zero := hu0
        u_eq_zero := huN
        x_deg := fun _ => trivial
        y_deg := fun _ => trivial
        d_deg := trivial
        ξ_deg := fun _ => trivial
        u_deg := fun _ => trivial
        d_u := fun l hl' => by
          by_cases h0 : l = 0
          · simp [h0, hu0]
          · have := hcd (X ⟨l, h0, hl'⟩)
            rw [← higher, differential_higher, hu, map_sum] at this
            rw [this]
            exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ho, map_hTwo, hl, hr] }

/-- The products of generators of internal degree `p` and homological degree `q`: the variables
have degree `(2, 0)`, the `ξ i` have degree `(2, 1)` and `u l` has degree `(2 l, 2)`. -/
inductive IsMonomial : ℤ → ℤ → DotAlgebra k ι N → Prop
  | one : IsMonomial 0 0 1
  | left_mul {p q a} (i : ι) : IsMonomial p q a → IsMonomial (2 + p) q (left i * a)
  | right_mul {p q a} (i : ι) : IsMonomial p q a → IsMonomial (2 + p) q (right i * a)
  | odd_mul {p q a} (i : ι) : IsMonomial p q a → IsMonomial (2 + p) (1 + q) (odd i * a)
  | higher_mul {p q a} (l : Index N) : IsMonomial p q a →
      IsMonomial (2 * (l : ℕ) + p) (2 + q) (higher l * a)

variable (k ι N) in
/-- The part of the dot-sliding algebra of internal degree `p` and homological degree `q`. -/
def piece (p q : ℤ) : Submodule k (DotAlgebra k ι N) := Submodule.span k {a | IsMonomial p q a}

variable {k : Type} [CommRing k] {n : ℕ}

/-- A structure of a dg module over `𝒜_w`, for `w = σ⁻¹`, on a complex of graded bimodules: a
homomorphism from the algebra to the endomorphisms that extends the actions of the variables,
respects the degrees and satisfies the Leibniz rule for the differentials. The differential of the
complex raises the homological degree, so that the degrees of `𝒜_w` count down. -/
structure IsDGModule (M : BimoduleComplex k n) (σ : Equiv.Perm (Fin n))
    (ρ : DotAlgebra k (Fin n) N →ₐ[k] Module.End k M.carrier) : Prop where
  left (i : Fin n) : ρ (left i) = M.xl i
  right (i : Fin n) : ρ (right i) = M.xr i
  degree (p q : ℤ) (a) : a ∈ piece k (Fin n) N p q → M.HasBidegree (ρ a) p (-q)
  leibniz (a) (m : M.carrier) :
    M.d (ρ a m) = ρ (differential σ a) m + ρ (CliffordAlgebra.involute a) (M.d m)

theorem eq_of_operators {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    {S T : TwistedAction M σ N} (hξ : S.ξ = T.ξ) (hu : S.u = T.u) : S = T := by
  cases S
  cases T
  obtain rfl : _ = _ := hξ
  obtain rfl : _ = _ := hu
  rfl

/-- **Twisted actions are dg modules.**  A twisted action on a complex of graded bimodules is the
same as a structure of a dg module over the algebra `𝒜_w` of Gorsky, Hogancamp and Mellit; the
operators of the action are those of the generators. -/
theorem exists_equiv_modules (M : BimoduleComplex k n) (σ : Equiv.Perm (Fin n)) (N : ℕ∞) :
    ∃ e : TwistedAction M σ N ≃
        {ρ : DotAlgebra k (Fin n) N →ₐ[k] Module.End k M.carrier // IsDGModule M σ ρ},
      ∀ T, (∀ i, (e T).1 (odd i) = T.ξ i) ∧ ∀ l : Index N, (e T).1 (higher l) = T.u l := by
  have hodd (i : Fin n) : odd i ∈ piece k (Fin n) N 2 1 := by
    have := IsMonomial.odd_mul (k := k) (N := N) i .one
    rw [mul_one] at this
    exact Submodule.subset_span this
  have hhigher (l : Index N) : higher l ∈ piece k (Fin n) N (2 * (l : ℕ)) 2 := by
    have := IsMonomial.higher_mul (k := k) (ι := Fin n) l .one
    rw [mul_one] at this
    exact Submodule.subset_span this
  let v (ρ : DotAlgebra k (Fin n) N →ₐ[k] Module.End k M.carrier) (l : ℕ) :
      Module.End k M.carrier := if h : l ≠ 0 ∧ (l : ℕ∞) ≤ N then ρ (higher ⟨l, h⟩) else 0
  have hv (ρ) (l : Index N) : v ρ l = ρ (higher l) := dif_pos l.2
  let g (ρ : {ρ : DotAlgebra k (Fin n) N →ₐ[k] Module.End k M.carrier // IsDGModule M σ ρ}) :
      TwistedAction M σ N :=
    { ξ := fun i => ρ.1 (odd i)
      u := v ρ.1
      isTwistedAction := isTwistedAction_iff.2 ⟨M.d_comp_d, dif_neg fun h => h.1 rfl,
        fun l hl => dif_neg fun h => h.2.not_gt hl, ρ.1, ρ.2.left, ρ.2.right, fun _ => rfl,
        fun l => (hv _ l).symm, fun a => LinearMap.ext fun m => by
          rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ρ.2.leibniz,
            add_sub_cancel_right]⟩
      hasBidegree_ξ := fun i => ρ.2.degree _ _ _ (hodd i)
      hasBidegree_u := fun l => by
        by_cases h : l ≠ 0 ∧ (l : ℕ∞) ≤ N
        · rw [hv ρ.1 ⟨l, h⟩]
          exact ρ.2.degree _ _ _ (hhigher ⟨l, h⟩)
        · rw [show v ρ.1 l = 0 from dif_neg h]
          exact BimoduleComplex.hasBidegree_zero }
  have hg : Function.Bijective g := by
    constructor
    · intro ρ τ h
      have hξ (i) : ρ.1 (odd i) = τ.1 (odd i) := congrArg (fun T => T.ξ i) h
      have hu (l : Index N) : ρ.1 (higher l) = τ.1 (higher l) := by
        rw [← hv, ← hv]
        exact congrArg (fun T => T.u l) h
      refine Subtype.ext (AlgHom.ext fun a => ?_)
      induction a using induction with
      | hl i => rw [ρ.2.left, τ.2.left]
      | hr i => rw [ρ.2.right, τ.2.right]
      | ho i => exact hξ i
      | hu l => exact hu l
      | hk c => rw [AlgHom.commutes, AlgHom.commutes]
      | hadd a b ha hb => rw [map_add, map_add, ha, hb]
      | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
    · intro T
      obtain ⟨-, hu0, huN, ρ, hl, hr, ho, hu, hd⟩ :=
        (isTwistedAction_iff (k := k)).1 T.isTwistedAction
      have hmon {p q : ℤ} {a} (ha : IsMonomial (k := k) (ι := Fin n) (N := N) p q a) :
          M.HasBidegree (ρ a) p (-q) := by
        induction ha with
        | one => exact (map_one ρ).symm ▸ BimoduleComplex.hasBidegree_one
        | left_mul i _ ih =>
          rw [map_mul, hl]
          exact ((BimoduleComplex.hasBidegree_xl i).mul ih).of_eq rfl (zero_add _)
        | right_mul i _ ih =>
          rw [map_mul, hr]
          exact ((BimoduleComplex.hasBidegree_xr i).mul ih).of_eq rfl (zero_add _)
        | odd_mul i _ ih =>
          rw [map_mul, ho]
          exact ((T.hasBidegree_ξ i).mul ih).of_eq rfl (neg_add _ _).symm
        | higher_mul l _ ih =>
          rw [map_mul, hu]
          exact ((T.hasBidegree_u l).mul ih).of_eq rfl (neg_add _ _).symm
      refine ⟨⟨ρ, hl, hr, fun p q a ha => ?_, fun a m => ?_⟩, ?_⟩
      · induction ha using Submodule.span_induction with
        | mem a ha => exact hmon ha
        | zero => exact (map_zero ρ).symm ▸ BimoduleComplex.hasBidegree_zero
        | add a b _ _ ha hb => exact (map_add ρ a b).symm ▸ ha.add hb
        | smul c a _ ha =>
          rw [map_smul]
          exact fun r s m hm => Submodule.smul_mem _ c (ha r s m hm)
      · have := LinearMap.congr_fun (hd a) m
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
          sub_eq_iff_eq_add] at this
        exact this
      · refine eq_of_operators (funext ho) (funext fun l => ?_)
        by_cases h : l ≠ 0 ∧ (l : ℕ∞) ≤ N
        · exact (hv ρ ⟨l, h⟩).trans (hu ⟨l, h⟩)
        · refine (dif_neg h).trans (Eq.symm ?_)
          by_cases h0 : l = 0
          · rw [h0, hu0]
          · exact huN l (not_le.1 fun hN => h ⟨h0, hN⟩)
  refine ⟨(Equiv.ofBijective g hg).symm, fun T => ?_⟩
  obtain ⟨ρ, rfl⟩ := hg.2 T
  have h : (Equiv.ofBijective g hg).symm (g ρ) = ρ := Equiv.ofBijective_symm_apply_apply g hg ρ
  rw [h]
  exact ⟨fun _ => rfl, fun l => (hv _ l).symm⟩

end Soergel.DotSliding

end
