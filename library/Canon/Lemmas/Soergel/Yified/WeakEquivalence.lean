import Canon.Lemmas.Soergel.Yified.ActionUniqueness
import Mathlib.Data.Finset.Sigma

/-!
# Weak equivalences of twisted actions

Modules over the twisted dot-sliding algebra up to weak equivalence embed fully faithfully into
curved complexes by the extended y-ification: an odd variable `ν l` is adjoined for every higher
homotopy and the differential becomes `d + ∑ i, y i ξ i + ∑ l, ν l F l`, with the tautological
operators `F l` (Gorsky, Hogancamp and Mellit). A morphism is thus a family of maps indexed by the
finite sets of indices `l`, one for each product of the `ν l`, and it is a weak equivalence when
its constant term is a homotopy equivalence of complexes of bimodules.

Between models of one braid there are no obstructions: every homotopy equivalence of the
complexes is the constant term of a weak equivalence of any two twisted actions on them.

## Main definitions

* `Soergel.TwistedAction.WeaklyEquivalent`: weak equivalence of twisted actions.

## Main results

* `Soergel.TwistedAction.weaklyEquivalent_of_htpyData`.
* `Soergel.weaklyEquivalent_rouquierAction_of_mk_eq`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

/-- The sign of moving the odd variable of index `l` to its place among those of `S`. -/
def koszulSign (k : Type) [CommRing k] (l : ℕ) (S : Finset ℕ) : k :=
  (-1) ^ (S.filter (· < l)).card

theorem koszulSign_swap {k : Type} [CommRing k] {S : Finset ℕ} {l m : ℕ} (hl : l ∈ S) (hm : m ∈ S)
    (h : l ≠ m) :
    koszulSign k l S * koszulSign k m (S.erase l) =
      -(koszulSign k m S * koszulSign k l (S.erase m)) := by
  wlog hlm : l < m generalizing l m with H
  · rw [H hm hl h.symm (by omega), neg_neg]
  have h1 : (S.erase m).filter (· < l) = S.filter (· < l) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp [Nat.not_lt.mpr hlm.le]
  have h2 : ((S.erase l).filter (· < m)).card + 1 = (S.filter (· < m)).card := by
    rw [Finset.filter_erase, Finset.card_erase_add_one]
    exact Finset.mem_filter.mpr ⟨hl, hlm⟩
  simp only [koszulSign, h1, ← h2, pow_succ]
  ring

/-- A symmetric family summed with the signs of two odd variables vanishes. -/
theorem sum_koszulSign_eq_zero {k : Type} [CommRing k] {V : Type} [AddCommGroup V] [Module k V]
    (S : Finset ℕ) (g : ℕ → ℕ → V) (hg : ∀ l m, g l m = g m l) :
    ∑ l ∈ S, koszulSign k l S •
      ∑ m ∈ S.erase l, koszulSign k m (S.erase l) • g l m = 0 := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨l, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    dsimp only
    rw [hg m l, koszulSign_swap hx.1 hx.2.2 hx.2.1.symm, neg_smul, neg_add_cancel]
  · rintro ⟨l, m⟩ hx - h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hx.2.1 (congrArg Sigma.fst h)
  · rintro ⟨l, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, hx.2.1.symm, hx.1⟩
  · rintro ⟨l, m⟩ _
    rfl

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The commutator of a map of y-ified modules with a tautological operator. -/
def tautologicalCommutator (T : TwistedAction M σ) (T' : TwistedAction N σ) (l : ℕ) :
    (MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier) →ₗ[k]
      MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier where
  toFun f := T'.tautological l ∘ₗ f - f ∘ₗ T.tautological l
  map_add' f g := LinearMap.ext fun t => by
    simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  map_smul' c f := LinearMap.ext fun t => by
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      RingHom.id_apply, smul_sub]

/-- The part at the product of the `ν l`, `l ∈ S`, of the equation saying that the family `Φ`
commutes with the differentials of the extended y-ifications. -/
def extendedDefect (T : TwistedAction M σ) (T' : TwistedAction N σ)
    (Φ : Finset ℕ → YPair ∅ (Fin n) M N) (S : Finset ℕ) :
    MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier :=
  (-1 : k) ^ S.card • ((T'.strictLift ∅ id).1 ∘ₗ (Φ S).1) - (Φ S).1 ∘ₗ (T.strictLift ∅ id).1 +
    ∑ l ∈ S, koszulSign k l S • tautologicalCommutator T T' l (Φ (S.erase l)).1

/-- Two twisted actions are **weakly equivalent** when some morphism of their extended
y-ifications `d + ∑ i, y i ξ i + ∑ l, ν l F l`, a family of maps linear over the variables `y`,
`x` and `x'` with one member for every product of the odd `ν l`, has as its constant term a
homotopy equivalence of complexes of bimodules. -/
def WeaklyEquivalent (T : TwistedAction M σ) (T' : TwistedAction N σ) : Prop :=
  ∃ (e : HtpyData M N) (Φ : Finset ℕ → YPair ∅ (Fin n) M N),
    (∀ S : Finset ℕ, Φ S ∈ yMaps ∅ (Fin n) M N (2 * ∑ l ∈ S, (l : ℤ)) (-3 * (S.card : ℤ)) 0) ∧
      (∀ S, extendedDefect T T' Φ S = 0) ∧ yCoeff 0 (Φ ∅).1 = e.f

theorem tautologicalCommutator_comm (T : TwistedAction M σ) (T' : TwistedAction N σ) (l m : ℕ)
    (f : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier) :
    tautologicalCommutator T T' l (tautologicalCommutator T T' m f) =
      tautologicalCommutator T T' m (tautologicalCommutator T T' l f) := by
  refine LinearMap.ext fun t => ?_
  have h := fun s => LinearMap.congr_fun (T'.commute_tautological l m).eq s
  have h' := fun s => LinearMap.congr_fun (T.commute_tautological l m).eq s
  simp only [Module.End.mul_apply] at h h'
  simp only [tautologicalCommutator, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub, h, h']
  abel

/-- The differentials commute past a tautological commutator. -/
theorem strictLift_comp_commutator (T : TwistedAction M σ) (T' : TwistedAction N σ) (l : ℕ)
    (f : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier) :
    (T'.strictLift ∅ id).1 ∘ₗ tautologicalCommutator T T' l f =
        tautologicalCommutator T T' l ((T'.strictLift ∅ id).1 ∘ₗ f) ∧
      tautologicalCommutator T T' l f ∘ₗ (T.strictLift ∅ id).1 =
        tautologicalCommutator T T' l (f ∘ₗ (T.strictLift ∅ id).1) := by
  have h' := fun s => LinearMap.congr_fun (T'.commute_tautological_D l).eq s
  have h := fun s => LinearMap.congr_fun (T.commute_tautological_D l).eq s
  simp only [Module.End.mul_apply] at h h'
  constructor <;>
  · refine LinearMap.ext fun t => ?_
    simp only [tautologicalCommutator, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sub]
    first
      | exact congrArg (· - _) (h' (f t)).symm
      | exact congrArg (_ - ·) (congrArg f (h t))

/-- The commutator of a map of pairs with a tautological operator is again one. -/
theorem exists_pair_tautologicalCommutator (T : TwistedAction M σ) (T' : TwistedAction N σ)
    {Φ : YPair ∅ (Fin n) M N} {p q : ℤ} (hΦ : Φ ∈ yMaps ∅ (Fin n) M N p q 0) (l : ℕ) :
    ∃ Ψ ∈ yMaps ∅ (Fin n) M N (p + 2 * l) (q - 2) 0,
      Ψ.1 = tautologicalCommutator T T' l Φ.1 := by
  refine ⟨_, add_mem (sum_mem fun i _ => ?_) (sub_mem ?_ ?_), tautological_defect T T' hΦ l⟩
  · have hh : N.HasBidegree (tautologicalCoeff N σ l i).1 (2 * (l : ℤ) - 2) 0 := by
      rw [coe_tautologicalCoeff]
      exact hasBidegree_hTwo (hasBidegree_xl i) (hasBidegree_xr (σ i)) l
    have := yMaps_comp (yScalar_mem (S := ∅) (ι := Fin n) hh) (yDeriv_mem i hΦ)
    convert this using 2 <;> ring
  · have := yMaps_comp (yScalar_mem (S := ∅) (ι := Fin n)
      (f := ⟨T'.u l, T'.u_mem_biCentralizer l⟩) (T'.hasBidegree_u l)) hΦ
    convert this using 2
    ring
  · have := yMaps_comp hΦ (yScalar_mem (S := ∅) (ι := Fin n)
      (f := ⟨T.u l, T.u_mem_biCentralizer l⟩) (T.hasBidegree_u l))
    convert this using 2 <;> ring

/-- The member at `S` of a morphism of extended y-ifications exists when the smaller ones do. -/
theorem exists_extendedStep (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hMN : NegHomTrivial M N) (T : TwistedAction M σ) (T' : TwistedAction N σ)
    (P : Finset ℕ → YPair ∅ (Fin n) M N) {S : Finset ℕ} (hS : S.Nonempty)
    (hmem : ∀ R, R ⊂ S → P R ∈ yMaps ∅ (Fin n) M N (2 * ∑ l ∈ R, (l : ℤ)) (-3 * (R.card : ℤ)) 0)
    (heq : ∀ R, R ⊂ S → extendedDefect T T' P R = 0) :
    ∃ x ∈ yMaps ∅ (Fin n) M N (2 * ∑ l ∈ S, (l : ℤ)) (-3 * (S.card : ℤ)) 0,
      (-1 : k) ^ S.card • ((T'.strictLift ∅ id).1 ∘ₗ x.1) - x.1 ∘ₗ (T.strictLift ∅ id).1 +
        ∑ l ∈ S, koszulSign k l S • tautologicalCommutator T T' l (P (S.erase l)).1 = 0 := by
  set c := S.card with hc
  have hcpos : 0 < c := hS.card_pos
  set a : k := (-1) ^ c with ha
  have haa : a * a = 1 := by rw [ha, ← mul_pow]; simp
  set E := (T'.strictLift ∅ id).1
  set D := (T.strictLift ∅ id).1
  choose! Q hQ hQ1 using fun l (hl : l ∈ S) => exists_pair_tautologicalCommutator T T'
    (hmem _ (Finset.erase_ssubset hl)) l
  set Ψ := ∑ l ∈ S, koszulSign k l S • Q l with hΨ
  have hΨ1 : Ψ.1 = ∑ l ∈ S, koszulSign k l S •
      tautologicalCommutator T T' l (P (S.erase l)).1 := by
    rw [hΨ, Prod.fst_sum]
    exact Finset.sum_congr rfl fun l hl => by rw [Prod.smul_fst, hQ1 l hl]
  have hΨmem : Ψ ∈ yMaps ∅ (Fin n) M N (2 * ∑ l ∈ S, (l : ℤ)) (1 - 3 * (c : ℤ)) 0 := by
    refine sum_mem fun l hl => Submodule.smul_mem _ _ ?_
    convert hQ l hl using 2
    · rw [← Finset.add_sum_erase S _ hl]
      ring
    · rw [Finset.card_erase_of_mem hl, ← hc]
      push_cast [Nat.cast_sub (show 1 ≤ c by omega)]
      ring
  have hsmall : ∀ l ∈ S, E ∘ₗ (P (S.erase l)).1 =
      (-a) • ((P (S.erase l)).1 ∘ₗ D - ∑ m ∈ S.erase l, koszulSign k m (S.erase l) •
        tautologicalCommutator T T' m (P ((S.erase l).erase m)).1) := by
    intro l hl
    have h := heq _ (Finset.erase_ssubset hl)
    have he : (-1 : k) ^ (S.erase l).card = -a := by
      rw [ha, hc, ← Finset.card_erase_add_one hl, pow_succ]
      simp
    rw [extendedDefect, he] at h
    have h' : (-a) • (E ∘ₗ (P (S.erase l)).1) = (P (S.erase l)).1 ∘ₗ D -
        ∑ m ∈ S.erase l, koszulSign k m (S.erase l) •
          tautologicalCommutator T T' m (P ((S.erase l).erase m)).1 := by
      rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
      abel
    rw [← h', smul_smul, neg_mul_neg, haa, one_smul]
  have hclosed : E ∘ₗ Ψ.1 = (-a) • (Ψ.1 ∘ₗ D) := by
    rw [hΨ1]
    refine Eq.trans (b := ∑ l ∈ S, koszulSign k l S • tautologicalCommutator T T' l
      ((-a) • ((P (S.erase l)).1 ∘ₗ D - ∑ m ∈ S.erase l, koszulSign k m (S.erase l) •
        tautologicalCommutator T T' m (P ((S.erase l).erase m)).1))) ?_ ?_
    · refine LinearMap.ext fun t => ?_
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
      refine Finset.sum_congr rfl fun l hl => congrArg (koszulSign k l S • ·) ?_
      rw [← LinearMap.smul_apply, ← map_smul, ← hsmall l hl, ← (strictLift_comp_commutator T T' l _).1]
      rfl
    · have hzero := sum_koszulSign_eq_zero (k := k) S (fun l m =>
        tautologicalCommutator T T' l (tautologicalCommutator T T' m
          (P ((S.erase l).erase m)).1))
        (fun l m => by rw [Finset.erase_right_comm, tautologicalCommutator_comm])
      simp only [map_smul, map_sub, map_sum, smul_sub, Finset.sum_sub_distrib, smul_comm _ (-a),
        ← Finset.smul_sum]
      rw [hzero, smul_zero, sub_zero]
      refine congrArg ((-a) • ·) (LinearMap.ext fun t => ?_)
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← (strictLift_comp_commutator T T' l _).2]
      rfl
  have hq : ((((1 : ℤ) - 3 * (c : ℤ)).negOnePow : ℤ) : k) = -a := by
    rw [show (1 : ℤ) - 3 * (c : ℤ) = 1 + c + 2 * (-2 * (c : ℤ)) by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one, Int.negOnePow_add, Int.negOnePow_one, neg_mul, one_mul,
      Units.val_neg, Int.cast_neg, Int.cast_negOnePow_natCast, ha]
  obtain ⟨H, hH, hHx⟩ := exists_null hM hN hMN (T.isYLift_strictLift ∅ id)
    (T'.isYLift_strictLift ∅ id) (Submodule.smul_mem _ (-a) hΨmem) (by push_cast; omega)
    (by rw [Prod.smul_fst, LinearMap.comp_smul, hclosed, LinearMap.smul_comp, hq])
  refine ⟨H, ?_, ?_⟩
  · convert hH using 2
    ring
  · have h1 : (-a) • Ψ.1 = E ∘ₗ H.1 + (-a) • (H.1 ∘ₗ D) := by
      have h := congrArg Prod.fst hHx
      rwa [yBoundary_fst, Prod.smul_fst, hq] at h
    have h2 := congrArg (a • ·) h1
    simp only [smul_add, smul_smul, mul_neg, haa, neg_smul, one_smul] at h2
    rw [← hΨ1]
    rw [sub_eq_add_neg, ← h2, neg_add_cancel]

/-- A homotopy equivalence between models of one braid is the constant term of a weak
equivalence of any twisted actions on them. -/
theorem weaklyEquivalent_of_htpyData (T : TwistedAction M σ) (T' : TwistedAction N σ)
    {β : Braid.BraidGroup n} (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hβM : HtpyEquiv (rouquierBraid k n β) M) (hβN : HtpyEquiv (rouquierBraid k n β) N)
    (e : HtpyData M N) : WeaklyEquivalent T T' := by
  classical
  have hMN := negHomTrivial_of_htpyEquiv β hβM hβN
  obtain ⟨F, hF, hF0, hFD⟩ := exists_yLiftMap hM hN hMN (T.isYLift_strictLift ∅ id)
    (T'.isYLift_strictLift ∅ id) e.hf e.f_d
  have hstep : ∀ (S : Finset ℕ) (P : Finset ℕ → YPair ∅ (Fin n) M N),
      ∃ x : YPair ∅ (Fin n) M N, S.Nonempty →
        (∀ R, R ⊂ S → P R ∈ yMaps ∅ (Fin n) M N (2 * ∑ l ∈ R, (l : ℤ))
          (-3 * (R.card : ℤ)) 0) → (∀ R, R ⊂ S → extendedDefect T T' P R = 0) →
        x ∈ yMaps ∅ (Fin n) M N (2 * ∑ l ∈ S, (l : ℤ)) (-3 * (S.card : ℤ)) 0 ∧
          (-1 : k) ^ S.card • ((T'.strictLift ∅ id).1 ∘ₗ x.1) -
              x.1 ∘ₗ (T.strictLift ∅ id).1 +
            ∑ l ∈ S, koszulSign k l S • tautologicalCommutator T T' l (P (S.erase l)).1 = 0 := by
    intro S P
    by_cases h : S.Nonempty ∧
        (∀ R, R ⊂ S → P R ∈ yMaps ∅ (Fin n) M N (2 * ∑ l ∈ R, (l : ℤ))
          (-3 * (R.card : ℤ)) 0) ∧ ∀ R, R ⊂ S → extendedDefect T T' P R = 0
    · obtain ⟨x, hx⟩ := exists_extendedStep hM hN hMN T T' P h.1 h.2.1 h.2.2
      exact ⟨x, fun _ _ _ => hx⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose next hnext using hstep
  let Φ : Finset ℕ → YPair ∅ (Fin n) M N := Finset.strongInduction fun S ih =>
    if S = ∅ then F else next S fun R => if h : R ⊂ S then ih R h else 0
  have hval : ∀ S, Φ S = if S = ∅ then F else next S fun R => if R ⊂ S then Φ R else 0 :=
    fun S => Finset.strongInduction_eq _ S
  suffices h : ∀ S : Finset ℕ, Φ S ∈ yMaps ∅ (Fin n) M N (2 * ∑ l ∈ S, (l : ℤ)) (-3 * (S.card : ℤ)) 0 ∧
      extendedDefect T T' Φ S = 0 from
    ⟨e, Φ, fun S => (h S).1, fun S => (h S).2, by rw [hval ∅, if_pos rfl]; exact hF0⟩
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S = ∅
    · subst hS
      rw [hval, if_pos rfl]
      refine ⟨by simpa using hF, ?_⟩
      rw [extendedDefect, hval, if_pos rfl]
      simp only [Finset.card_empty, pow_zero, one_smul, Finset.sum_empty, add_zero, sub_eq_zero]
      exact congrArg Prod.fst hFD
    · set P : Finset ℕ → YPair ∅ (Fin n) M N := fun R => if R ⊂ S then Φ R else 0 with hP
      have hPR : ∀ R, R ⊂ S → P R = Φ R := fun R hR => if_pos hR
      have hx := hnext S P (Finset.nonempty_iff_ne_empty.mpr hS)
        (fun R hR => by rw [hPR R hR]; exact (ih R hR).1)
        (fun R hR => by
          refine Eq.trans ?_ (ih R hR).2
          rw [extendedDefect, extendedDefect, hPR R hR]
          refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => ?_)
          rw [hPR _ ((Finset.erase_subset l R).trans_ssubset hR)])
      have hΦ : Φ S = next S P := (hval S).trans (if_neg hS)
      refine ⟨hΦ ▸ hx.1, ?_⟩
      rw [extendedDefect, hΦ]
      refine Eq.trans ?_ hx.2
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun l hl => ?_)
      rw [hPR _ (Finset.erase_ssubset hl)]

/-- A weak equivalence commutes with every tautological operator up to a homotopy. -/
theorem WeaklyEquivalent.exists_tautological_homotopy {T : TwistedAction M σ}
    {T' : TwistedAction N σ} (h : WeaklyEquivalent T T') :
    ∃ (e : HtpyData M N) (F : YPair ∅ (Fin n) M N), F ∈ yMaps ∅ (Fin n) M N 0 0 0 ∧
      yCoeff 0 F.1 = e.f ∧ (T'.strictLift ∅ id).1 ∘ₗ F.1 = F.1 ∘ₗ (T.strictLift ∅ id).1 ∧
      ∀ l : ℕ, ∃ H ∈ yMaps ∅ (Fin n) M N (2 * l) (-3) 0,
        T'.tautological l ∘ₗ F.1 - F.1 ∘ₗ T.tautological l =
          (T'.strictLift ∅ id).1 ∘ₗ H.1 + H.1 ∘ₗ (T.strictLift ∅ id).1 := by
  obtain ⟨e, Φ, hmem, hdef, hΦ⟩ := h
  refine ⟨e, Φ ∅, by simpa using hmem ∅, hΦ, ?_, fun l => ⟨Φ {l}, by simpa using hmem {l}, ?_⟩⟩
  · simpa [extendedDefect, sub_eq_zero] using hdef ∅
  · have := hdef {l}
    simp only [extendedDefect, Finset.card_singleton, pow_one, Finset.sum_singleton, koszulSign,
      Finset.filter_singleton, lt_irrefl, if_false, Finset.card_empty, pow_zero, one_smul,
      Finset.erase_singleton] at this
    rw [← sub_eq_zero, ← this]
    simp only [tautologicalCommutator, LinearMap.coe_mk, AddHom.coe_mk]
    module

end TwistedAction

open BimoduleComplex

/-- Words of one braid have weakly equivalent actions: the action of the second word may be
replaced by any twisted action on its complex. -/
theorem weaklyEquivalent_rouquierAction_of_mk_eq {k : Type} [CommRing k] {n : ℕ}
    {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    (T : TwistedAction (rouquierEH k n w')
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹) :
    (rouquierAction k n w).WeaklyEquivalent T := by
  obtain ⟨e⟩ := rouquierEH_htpyEquiv_of_mk_eq k n w w' h
  exact (rouquierAction k n w).weaklyEquivalent_of_htpyData T (isHomBounded_rouquierEH w)
    (isHomBounded_rouquierEH w') (htpyEquiv_rouquierBraid_of_mk_eq h)
    (htpyEquiv_rouquierBraid_mk k n w') e

end Soergel
