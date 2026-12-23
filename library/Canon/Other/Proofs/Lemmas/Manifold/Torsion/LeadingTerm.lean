import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Expansion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyOrders

/-!
# The leading term of the torsion at a simple zero

A based complex over a ring has homology at a point where the
parameter `T` vanishes, which is paired in adjacent degrees by dividing boundaries by `T`. Its
torsion at a point where `T` and the lifted determinants do not vanish is then a power of `T` times
a quotient whose value at the first point is the torsion there, up to a sign that depends only on
the ranks.
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

variable {A E K : Type*} [CommRing A] [Field E] [Field K] {D : BasedChainComplex A}
  {ι : A →+* K} {ev : A →+* E} {T : A}

/-- Chains over the domain that give adapted lifts at the point and pair the classes there. -/
structure BocksteinLifts (D : BasedChainComplex A) (ev : A →+* E) (T : A)
    (hb : (D.baseChange ev).HomologyBasis) where
  /-- The number of pairs of classes with the lower one in each degree. -/
  count : ℕ → ℕ
  betti_eq : ∀ i, (D.baseChange ev).betti i = count i + pairTops count i
  /-- Adapted lifts at the point. -/
  value : (D.baseChange ev).AdaptedLifts hb
  /-- Chains giving the lifts at the point. -/
  lift : ∀ i, Fin ((D.baseChange ev).boundaryRank i) → D.Chains (i + 1)
  lift_value : ∀ i j, value.lift i j = ev ∘ lift i j
  /-- The upper chains of the pairs. -/
  upper : ∀ i, Fin (count i) → D.Chains (i + 1)
  /-- The lower chains of the pairs. -/
  lower : ∀ i, Fin (count i) → D.Chains i
  d_upper : ∀ i j, D.d i (upper i j) = T • lower i j
  lower_value : ∀ i j, ((value.cycle i (Fin.cast (betti_eq i).symm (Fin.castAdd _ j)) :
    (D.baseChange ev).cycles i) : (D.baseChange ev).Chains i) = ev ∘ lower i j
  upper_value : ∀ i j, ((value.cycle (i + 1) (Fin.cast (betti_eq (i + 1)).symm
    (Fin.natAdd _ (j : Fin (pairTops count (i + 1))))) :
      (D.baseChange ev).cycles (i + 1)) : (D.baseChange ev).Chains (i + 1)) = ev ∘ upper i j

namespace BocksteinLifts

variable {hb : (D.baseChange ev).HomologyBasis} (S : BocksteinLifts D ev T hb)

/-- The lifts below a degree over the domain. -/
def prevLift : ∀ i, Fin ((D.baseChange ev).prevRank i) → D.Chains i
  | 0 => Fin.elim0
  | i + 1 => S.lift i

/-- The upper chains in a degree. -/
def prevUpper : ∀ i, Fin (pairTops S.count i) → D.Chains i
  | 0 => Fin.elim0
  | i + 1 => S.upper i

theorem prevLift_value : ∀ i j, S.value.prevLift i j = ev ∘ S.prevLift i j
  | 0, j => j.elim0
  | i + 1, j => S.lift_value i j

theorem prevUpper_value : ∀ i j, ((S.value.cycle i (Fin.cast (S.betti_eq i).symm
    (Fin.natAdd _ j)) : (D.baseChange ev).cycles i) : (D.baseChange ev).Chains i) =
      ev ∘ S.prevUpper i j
  | 0, j => j.elim0
  | i + 1, j => S.upper_value i j

/-- The adapted basis at the point, lifted to the domain. -/
def domainMatrix (i : ℕ) : Matrix (Fin (D.rank i)) (Fin (D.rank i)) A :=
  Matrix.of fun k => Sum.elim
    (Sum.elim (fun j => D.d i (S.lift i j))
      fun j => Fin.append (S.lower i) (S.prevUpper i) (Fin.cast (S.betti_eq i) j))
    (S.prevLift i) ((D.baseChange ev).blockEquiv i k)

theorem map_det_domainMatrix (i : ℕ) :
    ev (S.domainMatrix i).det = (S.value.matrix i).det := by
  rw [RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun k l => ?_)
  show ev (S.domainMatrix i k l) = S.value.vec i ((D.baseChange ev).blockEquiv i k) l
  simp only [domainMatrix, Matrix.of_apply, AdaptedLifts.vec]
  rcases (D.baseChange ev).blockEquiv i k with (j | j) | j
  · simp only [Sum.elim_inl]
    erw [S.lift_value, D.d_baseChange]
    rfl
  · obtain ⟨j, rfl⟩ := (finCongr (S.betti_eq i)).symm.surjective j
    induction j using Fin.addCases with
    | left j => simp [S.lower_value]
    | right j => simp [S.prevUpper_value]
  · simp [S.prevLift_value]

theorem boundaryRank_baseChange (hac : (D.baseChange ι).IsAcyclic) (i : ℕ) :
    (D.baseChange ι).boundaryRank i = (D.baseChange ev).boundaryRank i + S.count i := by
  induction i with
  | zero =>
    have h := (D.baseChange ι).rank_eq 0
    have h' := (D.baseChange ev).rank_eq 0
    change D.rank 0 = _ at h
    change D.rank 0 = _ at h'
    simp only [prevRank, betti_eq_zero hac, S.betti_eq, pairTops] at h h'
    omega
  | succ i ih =>
    have h := (D.baseChange ι).rank_eq (i + 1)
    have h' := (D.baseChange ev).rank_eq (i + 1)
    change D.rank (i + 1) = _ at h
    change D.rank (i + 1) = _ at h'
    simp only [prevRank, betti_eq_zero hac, S.betti_eq, pairTops] at h h'
    omega

theorem prevRank_baseChange (hac : (D.baseChange ι).IsAcyclic) : ∀ i,
    (D.baseChange ι).prevRank i = (D.baseChange ev).prevRank i + pairTops S.count i
  | 0 => rfl
  | i + 1 => S.boundaryRank_baseChange hac i

/-- Where `T` and the determinants of the lifted bases do not vanish, the complex over the field is
acyclic. -/
theorem isAcyclic_baseChange (hW : ∀ i, ι (S.domainMatrix i).det ≠ 0) (hT : ι T ≠ 0) :
    (D.baseChange ι).IsAcyclic := by
  let f (i : ℕ) : Fin ((D.baseChange ev).boundaryRank i) ⊕ Fin (S.count i) →
      (D.baseChange ι).Chains i :=
    Sum.elim (fun j => ι ∘ D.d i (S.lift i j)) fun j => ι ∘ S.lower i j
  have hr : ∀ i, (D.baseChange ev).boundaryRank i + S.count i ≤
      (D.baseChange ι).boundaryRank i := by
    intro i
    let k : Fin ((D.baseChange ev).boundaryRank i) ⊕ Fin (S.count i) → Fin (D.rank i) :=
      fun x => ((D.baseChange ev).blockEquiv i).symm (.inl (Sum.map id
        (fun j => Fin.cast (S.betti_eq i).symm (Fin.castAdd _ j)) x))
    have hk : Function.Injective k := ((D.baseChange ev).blockEquiv i).symm.injective.comp
      (Sum.inl_injective.comp (Function.injective_id.sumMap
        ((Fin.cast_injective _).comp (Fin.castAdd_injective _ _))))
    have hdet : ((S.domainMatrix i).map ι).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hW i
    have hli : LinearIndependent K (f i) := by
      have h := (Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 hdet))).comp k hk
      have e : ((S.domainMatrix i).map ι).row ∘ k = f i := funext fun x => funext fun l => ?_
      · rwa [e] at h
      show ι (Sum.elim (Sum.elim (fun j => D.d i (S.lift i j))
        fun j => Fin.append (S.lower i) (S.prevUpper i) (Fin.cast (S.betti_eq i) j)) (S.prevLift i)
          ((D.baseChange ev).blockEquiv i (k x)) l) = _
      simp only [k]
      erw [Equiv.apply_symm_apply]
      rcases x with j | j
      · rfl
      · simp [f]
        rfl
    have hsub : Submodule.span K (Set.range (f i)) ≤ (D.baseChange ι).boundaries i := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j | j, rfl⟩
      · exact ⟨ι ∘ S.lift i j, D.d_baseChange ι i _⟩
      · let v : (D.baseChange ι).Chains (i + 1) := ι ∘ S.upper i j
        refine ⟨(ι T)⁻¹ • v, ?_⟩
        rw [map_smul]
        erw [D.d_baseChange ι i (S.upper i j), S.d_upper]
        refine funext fun l => ?_
        show (ι T)⁻¹ * ι (T * S.lower i j l) = ι (S.lower i j l)
        rw [map_mul, inv_mul_cancel_left₀ hT]
    have h := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    exact h
  have hp : ∀ i, (D.baseChange ev).prevRank i + pairTops S.count i ≤
      (D.baseChange ι).prevRank i
    | 0 => le_rfl
    | i + 1 => hr i
  intro i
  have h : D.rank i = _ := (D.baseChange ι).rank_eq i
  have h' : D.rank i = _ := (D.baseChange ev).rank_eq i
  have := hr i
  have := hp i
  have := S.betti_eq i
  exact Module.finrank_zero_iff.1 (show (D.baseChange ι).betti i = 0 by omega)

/-- The torsion over the field in terms of the lifted bases at the point. -/
theorem torsion_eq (hW : ∀ i, ι (S.domainMatrix i).det ≠ 0) (hac : (D.baseChange ι).IsAcyclic)
    (hT : ι T ≠ 0) :
    hac.torsion = (-1) ^ (∑ i ∈ range (D.length + 1),
        (D.baseChange ev).prevRank i * pairTops S.count i) *
      ∏ i ∈ range (D.length + 1),
        (ι T ^ S.count i * ι (S.domainMatrix i).det) ^ ((-1 : ℤ) ^ (i + 1)) := by
  have hr := S.boundaryRank_baseChange hac
  let lift : ∀ i, Fin ((D.baseChange ι).boundaryRank i) → (D.baseChange ι).Chains (i + 1) :=
    fun i j => ι ∘ Fin.append (S.lift i) (S.upper i) (Fin.cast (hr i) j)
  have hd : ∀ i (x : D.Chains (i + 1)), (D.baseChange ι).d i (ι ∘ x) = ι ∘ D.d i x :=
    fun i x => D.d_baseChange ι i x
  have hem : ∀ i, IsEmpty (Fin ((D.baseChange ι).betti i)) := fun i => by
    rw [betti_eq_zero hac i]; infer_instance
  let prev : ∀ i, Fin ((D.baseChange ι).prevRank i) → (D.baseChange ι).Chains i := fun i =>
    match i with
    | 0 => Fin.elim0
    | i + 1 => lift i
  have hprev : ∀ i j, prev i (Fin.cast (S.prevRank_baseChange hac i).symm j) =
      ι ∘ Fin.append (S.prevLift i) (S.prevUpper i) j
    | 0, j => j.elim0
    | _ + 1, _ => rfl
  let N : ∀ i, Matrix (Fin (D.rank i)) (Fin (D.rank i)) K := fun i => Matrix.of fun k =>
    Sum.elim (Sum.elim (fun j => (D.baseChange ι).d i (lift i j)) fun j => (hem i).elim j) (prev i)
      ((D.baseChange ι).blockEquiv i k)
  have hdet : ∀ i, (N i).det = (-1) ^ ((D.baseChange ev).prevRank i * pairTops S.count i) *
      (ι T ^ S.count i * ι (S.domainMatrix i).det) := by
    intro i
    have h : D.rank i = _ := (D.baseChange ι).rank_eq i
    have h' : D.rank i = _ := (D.baseChange ev).rank_eq i
    have hp := S.prevRank_baseChange hac i
    have hb0 := betti_eq_zero hac i
    have hb1 := S.betti_eq i
    let r := (D.baseChange ev).boundaryRank i + S.count i
    let s := (D.baseChange ev).prevRank i
    let t := pairTops S.count i
    have hN' : r + (s + t) = D.rank i := by simp only [r, s, t]; omega
    let flip : Equiv.Perm (Fin (s + t)) := finAddFlip.trans (finCongr (Nat.add_comm t s))
    let e : Fin r ⊕ Fin (s + t) ≃ Fin (D.rank i) := finSumFinEquiv.trans (finCongr hN')
    let σ : Equiv.Perm (Fin (D.rank i)) := e.permCongr (Equiv.Perm.sumCongr 1 flip)
    have hσ : ∀ k : Fin (D.rank i), (k : ℕ) < r ∧ (σ k : ℕ) = k ∨
        r ≤ k ∧ (k : ℕ) < r + s ∧ (σ k : ℕ) = k + t ∨
        r + s ≤ k ∧ (σ k : ℕ) + s = k := fun k => by
      obtain ⟨k, rfl⟩ := e.surjective k
      simp only [σ, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rcases k with k | k
      · exact .inl ⟨by simp [e], by simp [e]⟩
      · obtain ⟨k, hk⟩ := k
        rcases lt_or_ge k s with hks | hks
        · refine .inr (.inl ⟨by simp [e], by simp [e]; omega, ?_⟩)
          simp [e, flip, finAddFlip_apply_mk_left hks]
          omega
        · refine .inr (.inr ⟨by simp [e]; omega, ?_⟩)
          simp [e, flip, finAddFlip_apply_mk_right hks hk]
          omega
    have hsign : Equiv.Perm.sign σ = (-1) ^ (s * t) := by
      simp only [σ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul]
      exact sign_finAddFlip s t
    let cv : (Fin ((D.baseChange ev).boundaryRank i) ⊕ Fin ((D.baseChange ev).betti i)) ⊕
        Fin ((D.baseChange ev).prevRank i) → K :=
      Sum.elim (Sum.elim (fun _ => 1) fun j => Fin.append (fun _ : Fin (S.count i) => ι T)
        (fun _ => 1) (Fin.cast hb1 j)) (fun _ => 1)
    let dv : (Fin ((D.baseChange ev).boundaryRank i) ⊕ Fin ((D.baseChange ev).betti i)) ⊕
        Fin ((D.baseChange ev).prevRank i) → D.Chains i :=
      Sum.elim (Sum.elim (fun j => D.d i (S.lift i j))
        fun j => Fin.append (S.lower i) (S.prevUpper i) (Fin.cast hb1 j)) (S.prevLift i)
    let eι : Fin (D.rank i) ≃ (Fin ((D.baseChange ι).boundaryRank i) ⊕
        Fin ((D.baseChange ι).betti i)) ⊕ Fin ((D.baseChange ι).prevRank i) :=
      (D.baseChange ι).blockEquiv i
    let ee : Fin (D.rank i) ≃ (Fin ((D.baseChange ev).boundaryRank i) ⊕
        Fin ((D.baseChange ev).betti i)) ⊕ Fin ((D.baseChange ev).prevRank i) :=
      (D.baseChange ev).blockEquiv i
    let c : Fin (D.rank i) → K := fun k => cv (ee k)
    have hc : ∏ k, c k = ι T ^ S.count i := by
      rw [ee.prod_comp cv]
      simp only [cv, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [Fintype.prod_equiv (finCongr hb1) (fun j => Fin.append (fun _ : Fin (S.count i) => ι T)
        (fun _ => (1 : K)) (Fin.cast hb1 j)) _ fun _ => rfl]
      simp [Fin.prod_univ_add]
    have hpos : ∀ x y, (let u := (((D.baseChange ι).blockEquiv i).symm x : ℕ)
        let v := (((D.baseChange ev).blockEquiv i).symm y : ℕ)
        u < r ∧ v = u ∨ r ≤ u ∧ u < r + s ∧ v = u + t ∨ r + s ≤ u ∧ v + s = u) →
          ee (σ (eι.symm x)) = y := by
      intro x y hxy
      refine (Equiv.eq_symm_apply ee).1 (Fin.ext ?_)
      have hv := hσ (eι.symm x)
      dsimp only at hxy
      have hu : (eι.symm x : ℕ) = (((D.baseChange ι).blockEquiv i).symm x : ℕ) := rfl
      change (σ (eι.symm x) : ℕ) = (((D.baseChange ev).blockEquiv i).symm y : ℕ)
      omega
    have key : ∀ x l, Sum.elim (Sum.elim (fun j => (D.baseChange ι).d i (lift i j))
        fun j => (hem i).elim j) (prev i) x l =
          cv (ee (σ (eι.symm x))) * ι (dv (ee (σ (eι.symm x))) l) := by
      intro x l
      rcases x with (j | j) | j
      · obtain ⟨j, rfl⟩ := (finCongr (hr i)).symm.surjective j
        induction j using Fin.addCases with
        | left j =>
          have e : ee (σ (eι.symm (.inl (.inl (Fin.cast (hr i).symm (Fin.castAdd _ j)))))) =
              .inl (.inl j) := by
            exact hpos _ _ (by simp only [r, s, t, val_blockEquiv_symm, Sum.elim_inl,
              Fin.val_cast, Fin.val_castAdd, and_true]; omega)
          rw [finCongr_symm, finCongr_apply, e]
          simp only [Sum.elim_inl, lift, cv, dv, Fin.cast_cast, Fin.cast_eq_self, one_mul]
          erw [hd, Fin.append_left]
          rfl
        | right j =>
          have e : ee (σ (eι.symm (.inl (.inl (Fin.cast (hr i).symm (Fin.natAdd _ j)))))) =
              .inl (.inr (Fin.cast hb1.symm (Fin.castAdd _ j))) := by
            exact hpos _ _ (by simp only [r, s, t, val_blockEquiv_symm, Sum.elim_inl, Sum.elim_inr,
              Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, and_true]; omega)
          rw [finCongr_symm, finCongr_apply, e]
          simp only [Sum.elim_inl, Sum.elim_inr, lift, cv, dv, Fin.cast_cast, Fin.cast_eq_self,
            Fin.append_left]
          erw [hd, Fin.append_right, S.d_upper]
          exact map_mul ι _ _
      · exact (hem i).elim j
      · obtain ⟨j, rfl⟩ := (finCongr hp).symm.surjective j
        simp only [Sum.elim_inr, finCongr_symm, finCongr_apply, hprev]
        induction j using Fin.addCases with
        | left j =>
          have e : ee (σ (eι.symm (.inr (Fin.cast hp.symm (Fin.castAdd _ j))))) = .inr j := by
            exact hpos _ _ (by simp only [r, s, t, val_blockEquiv_symm, Sum.elim_inr,
              Fin.val_cast, Fin.val_castAdd]; omega)
          rw [e]
          simp only [cv, dv, Sum.elim_inr, one_mul]
          erw [Fin.append_left]
          rfl
        | right j =>
          have e : ee (σ (eι.symm (.inr (Fin.cast hp.symm (Fin.natAdd _ j))))) =
              .inl (.inr (Fin.cast hb1.symm (Fin.natAdd _ j))) := by
            exact hpos _ _ (by simp only [r, s, t, val_blockEquiv_symm, Sum.elim_inl, Sum.elim_inr,
              Fin.val_cast, Fin.val_natAdd]; omega)
          rw [e]
          simp only [cv, dv, Sum.elim_inl, Sum.elim_inr, Fin.cast_cast, Fin.cast_eq_self,
            Fin.append_right, one_mul]
          rfl
    have hN : N i = (diagonal c * (S.domainMatrix i).map ι).submatrix σ id := by
      refine Matrix.ext fun k l => ?_
      rw [submatrix_apply, diagonal_mul, map_apply]
      have h := key (eι k) l
      rw [Equiv.symm_apply_apply] at h
      exact h
    rw [hN, det_permute, det_mul, det_diagonal, hc, hsign, RingHom.map_det]
    push_cast
    rfl
  have hne : ∀ i, (N i).det ≠ 0 := fun i => by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (mul_ne_zero (pow_ne_zero _ hT) (hW i))
  have hspan : ∀ i, Submodule.span K (Set.range fun j => (D.baseChange ι).d i (lift i j)) =
      (D.baseChange ι).boundaries i := by
    intro i
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩; exact LinearMap.mem_range_self _ _)) ?_
    have hli : LinearIndependent K (N i).row := Matrix.linearIndependent_rows_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hne i)))
    have hli' : LinearIndependent K fun j => (D.baseChange ι).d i (lift i j) := by
      have h := hli.comp (fun j => ((D.baseChange ι).blockEquiv i).symm (.inl (.inl j)))
        (((D.baseChange ι).blockEquiv i).symm.injective.comp
          (Sum.inl_injective.comp Sum.inl_injective))
      have e : (fun j => (D.baseChange ι).d i (lift i j)) = (N i).row ∘
          fun j => ((D.baseChange ι).blockEquiv i).symm (.inl (.inl j)) := funext fun j => by
        funext l
        show _ = Sum.elim (Sum.elim (fun j => (D.baseChange ι).d i (lift i j))
          fun j => (hem i).elim j) (prev i) ((D.baseChange ι).blockEquiv i
          (((D.baseChange ι).blockEquiv i).symm (.inl (.inl j)))) l
        rw [Equiv.apply_symm_apply]
        rfl
      rw [e]
      exact h
    rw [finrank_span_eq_card hli', Fintype.card_fin]
    rfl
  let Aι : (D.baseChange ι).AdaptedLifts hac.homologyBasis :=
    ⟨fun i j => (hem i).elim j, fun i j => (hem i).elim j, lift, hspan⟩
  have hsq : ∀ a i : ℕ, ((-1 : K) ^ a) ^ ((-1 : ℤ) ^ i) = (-1) ^ a := fun a i => by
    rcases neg_one_pow_eq_or ℤ i with h | h <;> rcases neg_one_pow_eq_or K a with h' | h' <;>
      simp [h, h']
  rw [IsAcyclic.torsion, ← Aι.value_eq_torsion, AdaptedLifts.value, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : Aι.matrix i = N i := by
    refine Matrix.ext fun k l => ?_
    show Aι.vec i ((D.baseChange ι).blockEquiv i k) l = Sum.elim (Sum.elim
      (fun j => (D.baseChange ι).d i (lift i j)) fun j => (hem i).elim j) (prev i)
        ((D.baseChange ι).blockEquiv i k) l
    generalize (D.baseChange ι).blockEquiv i k = x
    rcases x with (j | j) | j
    · rfl
    · exact (hem i).elim j
    · rcases i with _ | i
      · exact j.elim0
      · rfl
  erw [this, hdet, mul_zpow, hsq]

/-- Over the field at the point the sign correction and the sign of the pairs leave the parity of
the number of pairs. -/
theorem neg_one_pow_signExponent_mul :
    (-1 : K) ^ (∑ i ∈ range (D.length + 1), (D.baseChange ev).prevRank i * pairTops S.count i) *
        (-1) ^ (D.baseChange ev).signExponent =
      (-1) ^ ∑ i ∈ range (D.length + 1), S.count i := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := Finset.sum _ S.count)]
  congr 1
  rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
  have h2 : (2 : ZMod 2) = 0 := rfl
  let g (n : ℕ) : ZMod 2 := ∑ j ∈ range n, (D.rank j : ZMod 2)
  let o (n : ℕ) : ZMod 2 := (pairTops S.count n : ZMod 2)
  have hb : ∀ n, ∑ j ∈ range n, ((D.baseChange ev).betti j : ZMod 2) = o n := by
    intro n
    induction n with
    | zero => simp [o]
    | succ n ih =>
      rw [sum_range_succ, ih, S.betti_eq, Nat.cast_add]
      change o n + ((S.count n : ZMod 2) + o n) = (S.count n : ZMod 2)
      linear_combination o n * h2
  have hr : ∀ n, ((D.baseChange ev).prevRank n : ZMod 2) * o n = (o n + g n) * o n := by
    intro n
    cases n with
    | zero => simp [o]
    | succ n =>
      obtain ⟨c, hc⟩ := even_boundaryRank_add (D.baseChange ev) n
      have hc' := congrArg (Nat.cast (R := ZMod 2)) hc
      push_cast at hc'
      rw [hb] at hc'
      change ((D.baseChange ev).boundaryRank n : ZMod 2) + o (n + 1) + g (n + 1) = _ at hc'
      change ((D.baseChange ev).boundaryRank n : ZMod 2) * o (n + 1) = _
      linear_combination o (n + 1) * hc' +
        o (n + 1) * ((c : ZMod 2) - o (n + 1) - g (n + 1)) * h2
  have htel : ∀ n, ∑ i ∈ range n, (((D.baseChange ev).prevRank i : ZMod 2) * o i +
      g (i + 1) * o (i + 1) + (S.count i : ZMod 2)) = g n * o n + o n := by
    intro n
    induction n with
    | zero => simp [o, g]
    | succ n ih =>
      rw [sum_range_succ, ih, hr, show o (n + 1) = (S.count n : ZMod 2) from rfl]
      have hsq : o n * o n = o n := (show ∀ x : ZMod 2, x * x = x by decide) (o n)
      linear_combination (g n * o n + o n) * h2 + hsq
  have htop : g (D.length + 1) * o (D.length + 1) + o (D.length + 1) = 0 := by
    have h := (D.baseChange ev).rank_eq (D.length + 1)
    rw [(D.baseChange ev).rank_eq_zero (D.length + 1) (Nat.lt_succ_self _),
      S.betti_eq (D.length + 1)] at h
    have : S.count D.length = 0 := by simp only [pairTops] at h; omega
    simp [o, this]
  have h := (htel (D.length + 1)).trans htop
  simp only [sum_add_distrib] at h
  simp only [signExponent, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, hb]
  change ∑ i ∈ range (D.length + 1), _ + ∑ i ∈ range (D.length + 1), g (i + 1) * o (i + 1) = _
  clear h2
  grind

/-- The leading term: the torsion over the field is a signed power of `T` times a quotient of
determinants. -/
theorem torsion_eq_leadingTerm (hW : ∀ i, ι (S.domainMatrix i).det ≠ 0)
    (hac : (D.baseChange ι).IsAcyclic) (hT : ι T ≠ 0) :
    hac.torsion = (-1) ^ (∑ i ∈ range (D.length + 1), S.count i) *
      ((∏ i ∈ range (D.length + 1), (ι T ^ S.count i) ^ ((-1 : ℤ) ^ (i + 1))) *
        ((-1) ^ (D.baseChange ev).signExponent *
          ∏ i ∈ range (D.length + 1), ι (S.domainMatrix i).det ^ ((-1 : ℤ) ^ (i + 1)))) := by
  rw [S.torsion_eq hW hac hT, ← S.neg_one_pow_signExponent_mul (K := K)]
  have h1 : ((-1 : K) ^ (D.baseChange ev).signExponent) *
      (-1) ^ (D.baseChange ev).signExponent = 1 := by rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  simp only [mul_zpow, prod_mul_distrib]
  linear_combination (-((-1 : K) ^ (∑ i ∈ range (D.length + 1),
      (D.baseChange ev).prevRank i * pairTops S.count i) *
    ((∏ i ∈ range (D.length + 1), (ι T ^ S.count i) ^ ((-1 : ℤ) ^ (i + 1))) *
      ∏ i ∈ range (D.length + 1), ι (S.domainMatrix i).det ^ ((-1 : ℤ) ^ (i + 1))))) * h1

/-- The quotient of the leading term is the sign-refined torsion at the point. -/
theorem signRefinedTorsion_eq :
    (D.baseChange ev).signRefinedTorsion hb = (-1) ^ (D.baseChange ev).signExponent *
      ∏ i ∈ range (D.length + 1), ev (S.domainMatrix i).det ^ ((-1 : ℤ) ^ (i + 1)) := by
  rw [signRefinedTorsion, ← S.value.value_eq_torsion, AdaptedLifts.value]
  simp only [S.map_det_domainMatrix]
  rfl

end BocksteinLifts

end Canon.BasedChainComplex
