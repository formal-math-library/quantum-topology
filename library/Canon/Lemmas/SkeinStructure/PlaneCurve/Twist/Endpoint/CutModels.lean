/-
Models of an operator with an invariant subspace.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.CutBundle
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.JordanBasis
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceTorus

/-!
# Models of an operator with an invariant subspace

Jordan bases below and above an invariant subspace give a model: an operator on the coordinates
that keeps the first ones, is an eigenvalue plus the shift along strings of coordinates, and
carries a frame to the subspace.  The torus of the strings shows that the flags with a cut of the
model have the Euler characteristic of those of its shift.

## Main definitions

* `SkeinStructure.PlaneCurve.coordPiece`: the first coordinates.
* `SkeinStructure.PlaneCurve.IsTypeModel`: a nilpotent operator with given types at the first
  coordinates.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_fibreFlags_add_diagonal`.
* `SkeinStructure.PlaneCurve.exists_cutModel`.
-/

open Set Module Matrix
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The vectors supported on the first `p` coordinates. -/
def coordPiece (n p : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ (k : Fin n) (_ : p ≤ (k : ℕ)), LinearMap.ker (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ)

/-- A vector is in the first `p` coordinates when the later ones are `0`. -/
theorem mem_coordPiece {n p : ℕ} {v : Fin n → ℂ} :
    v ∈ coordPiece n p ↔ ∀ k : Fin n, p ≤ (k : ℕ) → v k = 0 := by
  simp [coordPiece]

/-- A nilpotent operator with the types `x` and `y` at the first `p` coordinates. -/
def IsTypeModel {n : ℕ} (p : ℕ) (N : End ℂ (Fin n → ℂ)) (x y : MvPolynomial ℕ ℤ) : Prop :=
  IsNilpotent N ∧ finrank ℂ (coordPiece n p) = p ∧
    ∃ h : coordPiece n p ≤ (coordPiece n p).comap N,
      blockProd (fun k => complete ℤ k) (N.restrict h) = x ∧
        blockProd (fun k => complete ℤ k) ((coordPiece n p).mapQ (coordPiece n p) N h) = y

section Torus

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **Adding scalars on the weight spaces of a torus.** The invariant flags with a cut of an
operator commuting with a torus, with scalars added on the weight spaces, have the Euler
characteristic of those of the operator. -/
theorem subspaceChi_fibreFlags_add_diagonal (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (N : End ℂ (ι → ℂ)) (U₀ : Submodule ℂ (ι → ℂ)) (c : ι → ℂ) (w : ι → ℤ)
    (hc : ∀ i j, w i = w j → c i = c j)
    (hN : ∀ (t : ℂ) (v : ι → ℂ), N (coordScale w t v) = coordScale w t (N v))
    (hU : ∀ (t : ℂ), ∀ v ∈ U₀, coordScale w t v ∈ U₀) :
    subspaceChi (fibreFlags false d r (N + LinearMap.pi fun i => c i • LinearMap.proj i) U₀) =
      subspaceChi (fibreFlags false d r N U₀) := by
  set D : End ℂ (ι → ℂ) := LinearMap.pi fun i => c i • LinearMap.proj i
  let W : Fin (m + 1) × ι → ℤ := fun z => w z.2
  have hinv : ∀ M : End ℂ (ι → ℂ), (∀ t v, M (coordScale w t v) = coordScale w t (M v)) →
      ∀ t : ℂ, t ≠ 0 → ∀ P ∈ fibreFlags false d r M U₀,
        P.map (coordScale W t) ∈ fibreFlags false d r M U₀ := fun M hM t ht P hP => by
    let g : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ :=
      LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (Units.mk0 _ (zpow_ne_zero (w i) ht))
    have hg : ∀ v, g v = coordScale w t v := fun v => rfl
    have hframe : IsCutFrame M U₀ M U₀ g := by
      refine ⟨le_antisymm ?_ fun v hv => ⟨coordScale w t⁻¹ v, hU _ v hv, funext fun i => ?_⟩,
        fun v _ => by rw [hg, hg, hM], fun v => by rw [hg, hg, hM, sub_self]; exact zero_mem _⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact hg v ▸ hU t v hv
      · show g (coordScale w t⁻¹ v) i = v i
        simp [hg, coordScale_apply, zpow_ne_zero _ ht]
    rw [fibreFlags_eq_image hframe]
    refine ⟨P, hP, congrArg (Submodule.map · P) (LinearMap.ext fun v => funext fun z => ?_)⟩
    rfl
  have hD : ∀ t v, (N + D) (coordScale w t v) = coordScale w t ((N + D) v) := fun t v => by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hN]
    congr 1
    funext i
    simp [D, coordScale_apply, mul_left_comm]
  refine ((subspaceChi_eq_fixed W (isConstructible_fibreFlags false d r _ U₀)
    fun t ht => hinv _ hD t ht).trans (congrArg subspaceChi ?_)).trans
    (subspaceChi_eq_fixed W (isConstructible_fibreFlags false d r _ U₀)
      fun t ht => hinv _ hN t ht).symm
  -- a fixed member is stable under the scalars
  have key : ∀ F : Fin (m + 1) → Submodule ℂ (ι → ℂ),
      (∀ t : ℂ, t ≠ 0 → (tupleSubspace F).map (coordScale W t) = tupleSubspace F) →
        ∀ i, ∀ v ∈ F i, D v ∈ F i := fun F hF i v hv => by
    have hfix : ∀ t : ℂ, t ≠ 0 → (F i).map (coordScale w t) = F i := fun t ht => by
      have h := congrArg (flagMember i) (hF t ht)
      rw [flagMember_tupleSubspace, flagMember, ← Submodule.map_comp,
        show LinearMap.funLeft ℂ ℂ (Prod.mk i) ∘ₗ coordScale W t =
          coordScale w t ∘ₗ LinearMap.funLeft ℂ ℂ (Prod.mk i) from rfl, Submodule.map_comp] at h
      rwa [show (tupleSubspace F).map (LinearMap.funLeft ℂ ℂ (Prod.mk i)) = F i from
        flagMember_tupleSubspace F i] at h
    set P := toMatrix (subspaceCoord (F i))
    have hP := (map_coordScale_eq_self_iff w (F i)).1 hfix
    refine (toMatrix_subspaceCoord_mulVec_eq_self_iff _ _).1 (funext fun a => ?_)
    conv_rhs => rw [show D v a = c a * v a from rfl,
      ← congrFun ((toMatrix_subspaceCoord_mulVec_eq_self_iff _ v).2 hv) a]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    show P a b * (c b * v b) = c a * (P a b * v b)
    by_cases hab : w a = w b
    · rw [hc a b hab]
      ring
    · simp [P, hP a b hab]
  ext P
  constructor
  · rintro ⟨⟨⟨F, rfl, h1, h2, h3, h4, h5⟩, hr⟩, hfix⟩
    refine ⟨⟨⟨F, rfl, h1, h2, h3, fun i => ?_, h5⟩, hr⟩, hfix⟩
    rintro _ ⟨v, hv, rfl⟩
    simpa using Submodule.sub_mem _ (h4 i ⟨v, hv, rfl⟩) (key F hfix i v hv)
  · rintro ⟨⟨⟨F, rfl, h1, h2, h3, h4, h5⟩, hr⟩, hfix⟩
    refine ⟨⟨⟨F, rfl, h1, h2, h3, fun i => ?_, h5⟩, hr⟩, hfix⟩
    rintro _ ⟨v, hv, rfl⟩
    exact Submodule.add_mem _ (h4 i ⟨v, hv, rfl⟩) (key F hfix i v hv)

end Torus

/-- An eigenvalue below or above an invariant subspace is an eigenvalue. -/
theorem hasEigenvalue_of_restrict_or_mapQ {n : ℕ} {a : End ℂ (Fin n → ℂ)}
    {U : Submodule ℂ (Fin n → ℂ)} (h : U ≤ U.comap a) {c : ℂ}
    (hc : End.HasEigenvalue (a.restrict h) c ∨ End.HasEigenvalue (U.mapQ U a h) c) :
    a.HasEigenvalue c := by
  rcases hc with hc | hc
  · obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    refine End.hasEigenvalue_of_hasEigenvector (x := (v : Fin n → ℂ))
      ⟨End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul), fun h0 => hv.2 ?_⟩
    exact Subtype.ext h0
  · obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    by_contra hn
    have hinj : Function.Injective (a - c • 1 : End ℂ (Fin n → ℂ)) := by
      rw [← LinearMap.ker_eq_bot, ← End.eigenspace_def]
      exact not_ne_iff.1 fun h => hn (End.hasEigenvalue_iff.2 h)
    have hsurj : Function.Surjective (U.mapQ U a h - c • 1 : End ℂ ((Fin n → ℂ) ⧸ U)) := fun w => by
      obtain ⟨u, rfl⟩ := U.mkQ_surjective w
      obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hinj u
      exact ⟨U.mkQ x, by simp [← hx]⟩
    refine hv.2 ((LinearMap.injective_iff_surjective.2 hsurj) ?_)
    simp [hv.apply_eq_smul]

/-- An operator that sends each vector of a basis to `0` or to one of lower rank is nilpotent. -/
theorem isNilpotent_of_next {n : ℕ} {κ : Type} [Fintype κ] (B : Basis κ ℂ (Fin n → ℂ))
    {N : End ℂ (Fin n → ℂ)} (next : κ → Option κ) (rest : κ → ℕ) (hpos : ∀ q, 0 < rest q)
    (hN : ∀ q, N (B q) = (next q).elim 0 B) (hrest : ∀ q q', next q = some q' → rest q' < rest q) :
    IsNilpotent N := by
  refine ⟨Finset.univ.sup rest, B.ext fun q => ?_⟩
  suffices ∀ j q, rest q ≤ j → (N ^ j) (B q) = 0 from this _ q (Finset.le_sup (Finset.mem_univ q))
  intro j
  induction j with
  | zero => exact fun q h => absurd (hpos q) (by omega)
  | succ j ih =>
    intro q h
    rw [pow_succ, End.mul_apply, hN]
    cases hq : next q with
    | none => simp
    | some q' => exact ih q' (by have := hrest q q' hq; omega)

/-- Bases of a subspace and of the quotient number the coordinates, the subspace's first, and give
an equivalence carrying the first coordinates to the subspace. -/
theorem exists_adaptedEquiv {n : ℕ} {U : Submodule ℂ (Fin n → ℂ)} {κ κ' : Type} [Fintype κ]
    [Fintype κ'] (b : Basis κ ℂ U) (b' : Basis κ' ℂ ((Fin n → ℂ) ⧸ U)) :
    ∃ (e : κ ⊕ κ' ≃ Fin n) (g : (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ),
      (coordPiece n (finrank ℂ U)).map g.toLinearMap = U ∧
      (∀ q, Pi.single (e (.inl q)) 1 ∈ coordPiece n (finrank ℂ U)) ∧
      (∀ q, g (Pi.single (e (.inl q)) 1) = (b q : Fin n → ℂ)) ∧
      ∀ q, U.mkQ (g (Pi.single (e (.inr q)) 1)) = b' q := by
  classical
  set p := finrank ℂ U
  have hcard : Fintype.card κ = p := (finrank_eq_card_basis b).symm
  have hcard' : Fintype.card κ' + p = n := by
    rw [← finrank_eq_card_basis b', U.finrank_quotient_add_finrank, finrank_fin_fun]
  let e : κ ⊕ κ' ≃ Fin n :=
    ((Fintype.equivFinOfCardEq hcard).sumCongr (Fintype.equivFin _)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let B := (Pi.basisFun ℂ (Fin n)).reindex e.symm
  let g := B.equiv (b.sumQuot b') (Equiv.refl _)
  have hg : ∀ q, g (Pi.single (e q) 1) = b.sumQuot b' q := fun q => by
    rw [show Pi.single (e q) 1 = B q by simp [B]]
    exact B.equiv_apply q (b.sumQuot b') _
  have hpiece : ∀ q, Pi.single (e (.inl q)) 1 ∈ coordPiece n p :=
    fun q => mem_coordPiece.2 fun k hk => by
      rw [Pi.single_apply, if_neg]
      rintro rfl
      have := ((Fintype.equivFinOfCardEq hcard) q).2
      simp [e] at hk
      omega
  have hgl : ∀ q, g (Pi.single (e (.inl q)) 1) = (b q : Fin n → ℂ) := fun q => by
    rw [hg, Basis.sumQuot_inl]
  refine ⟨e, g, le_antisymm ?_ fun u hu => ?_, hpiece, hgl, fun q => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [← B.sum_repr v, map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul, LinearEquiv.coe_coe, show B q = Pi.single (e q) 1 by simp [B]]
    rcases q with q | q
    · exact U.smul_mem _ (hgl q ▸ (b q).2)
    · convert U.zero_mem
      rw [Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm,
        mem_coordPiece.1 hv _ (by simp [e]), zero_smul]
  · refine ⟨∑ q, b.repr ⟨u, hu⟩ q • Pi.single (e (.inl q)) (1 : ℂ), sum_mem fun q _ =>
      Submodule.smul_mem _ _ (hpiece q), ?_⟩
    simp only [map_sum, map_smul, LinearEquiv.coe_coe, hgl]
    simpa [-Basis.sum_repr] using congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
  · rw [hg, Submodule.mkQ_apply, Basis.sumQuot_inr]

/-- A shift of coordinates with scalars added has entries `0`, `1` and the scalars. -/
theorem toMatrix'_shift_apply_mem {n : ℕ} {κ : Type} (e : κ ≃ Fin n) (next : κ → Option κ)
    (hne : ∀ q q', next q = some q' → q' ≠ q) {M : End ℂ (Fin n → ℂ)} {c : κ → ℂ}
    (hM : ∀ q, M (Pi.single (e q) 1) =
      (next q).elim 0 (fun q' => Pi.single (e q') 1) + c q • Pi.single (e q) 1)
    (S : Finset ℂ) (hc : ∀ q, c q ∈ S) (i j : Fin n) :
    LinearMap.toMatrix' M i j ∈ ({0, 1} ∪ S : Finset ℂ) := by
  classical
  obtain ⟨q, rfl⟩ := e.surjective j
  rw [LinearMap.toMatrix'_apply, hM]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  cases hq : next q with
  | none => by_cases hi : i = e q <;> simp [hi, hc q]
  | some q' =>
    have hne' : e q' ≠ e q := fun h => hne q q' hq (e.injective h)
    by_cases hi : i = e q
    · simp [hi, hne'.symm, hc q]
    · by_cases hi' : i = e q' <;> simp [hi, hi', hne']

/-- **Models.** An invariant subspace has a frame from an operator with entries `0`, `1` and the
eigenvalues, whose invariant flags with a cut have the Euler characteristic of those of a
nilpotent operator of the same types; the same holds for strict flags of nilpotent operators. -/
theorem exists_cutModel (strict : Bool) {m : ℕ} (d : Fin (m + 1) → ℕ) (r : Fin (m + 1)) {n : ℕ}
    {a : End ℂ (Fin n → ℂ)} (hs : strict = false ∨ IsNilpotent a)
    {U : Submodule ℂ (Fin n → ℂ)} (hU : U ≤ U.comap a) :
    ∃ M N : End ℂ (Fin n → ℂ),
      (∀ i j, LinearMap.toMatrix' M i j ∈ ({0, 1} ∪ eigenvalueSet a : Finset ℂ)) ∧
      IsTypeModel (finrank ℂ U) N (blockProd (fun k => complete ℤ k) (a.restrict hU))
        (blockProd (fun k => complete ℤ k) (U.mapQ U a hU)) ∧
      (∃ g, IsCutFrame a U M (coordPiece n (finrank ℂ U)) g) ∧
      subspaceChi (fibreFlags strict d r M (coordPiece n (finrank ℂ U))) =
        subspaceChi (fibreFlags strict d r N (coordPiece n (finrank ℂ U))) := by
  classical
  obtain ⟨s, L, cb, b, hL, hcb, hb⟩ := exists_jordanBasis (a.restrict hU : End ℂ U)
  obtain ⟨s', L', cb', b', hL', hcb', hb'⟩ :=
    exists_jordanBasis (U.mapQ U a hU : End ℂ ((Fin n → ℂ) ⧸ U))
  obtain ⟨e, g, hmap, hpiece', hgl', hgr'⟩ := exists_adaptedEquiv b b'
  set p := finrank ℂ U
  let B := (Pi.basisFun ℂ (Fin n)).reindex e.symm
  have hB : ∀ q, B q = Pi.single (e q) 1 := fun q => by simp [B]
  have hpiece : ∀ q, B (.inl q) ∈ coordPiece n p := fun q => hB _ ▸ hpiece' q
  have hgl : ∀ q, g (B (.inl q)) = (b q : Fin n → ℂ) := fun q => hB _ ▸ hgl' q
  have hgr : ∀ q, U.mkQ (g (B (.inr q))) = b' q := fun q => hB _ ▸ hgr' q
  let next : (Σ i, Fin (L i)) ⊕ (Σ i, Fin (L' i)) → Option ((Σ i, Fin (L i)) ⊕ Σ i, Fin (L' i)) :=
    Sum.elim
      (fun q => if h : (q.2 : ℕ) + 1 < L q.1 then some (.inl ⟨q.1, ⟨q.2 + 1, h⟩⟩) else none)
      (fun q => if h : (q.2 : ℕ) + 1 < L' q.1 then some (.inr ⟨q.1, ⟨q.2 + 1, h⟩⟩) else none)
  let w₀ : (Σ i, Fin (L i)) ⊕ (Σ i, Fin (L' i)) → ℤ :=
    Sum.elim (fun q => (q.1 : ℕ)) (fun q => (s + q.1 : ℕ))
  let c₀ : (Σ i, Fin (L i)) ⊕ (Σ i, Fin (L' i)) → ℂ :=
    Sum.elim (fun q => cb q.1) (fun q => cb' q.1)
  let rest : (Σ i, Fin (L i)) ⊕ (Σ i, Fin (L' i)) → ℕ :=
    Sum.elim (fun q => L q.1 - q.2) (fun q => L' q.1 - q.2)
  have hnext : ∀ q q', next q = some q' → w₀ q' = w₀ q ∧ rest q' < rest q ∧ q' ≠ q := by
    rintro (⟨i, t⟩ | ⟨i, t⟩) q' h <;> simp only [next, Sum.elim_inl, Sum.elim_inr] at h <;>
      split_ifs at h <;> cases h <;> refine ⟨rfl, ?_, ?_⟩ <;>
      simp [rest, Fin.ext_iff] <;> omega
  let N : End ℂ (Fin n → ℂ) := B.constr ℂ fun q => (next q).elim 0 B
  let cd : Fin n → ℂ := fun k => c₀ (e.symm k)
  let w : Fin n → ℤ := fun k => w₀ (e.symm k)
  set D : End ℂ (Fin n → ℂ) := LinearMap.pi fun i => cd i • LinearMap.proj i
  have hNB : ∀ q, N (B q) = (next q).elim 0 B := fun q => B.constr_basis ℂ _ q
  have hDB : ∀ q, D (B q) = c₀ q • B q := fun q => funext fun k => by
    rw [hB]
    by_cases h : k = e q <;> simp [D, cd, h]
  have hfin : finrank ℂ (coordPiece n p) = p :=
    (g.finrank_map_eq (coordPiece n p)).symm.trans (by rw [hmap])
  -- the bases below and above
  let eU : coordPiece n p ≃ₗ[ℂ] U := (g.submoduleMap _).trans (LinearEquiv.ofEq _ _ hmap)
  let eQ : ((Fin n → ℂ) ⧸ coordPiece n p) ≃ₗ[ℂ] (Fin n → ℂ) ⧸ U :=
    Submodule.Quotient.equiv _ _ g hmap
  let b₁ := b.map eU.symm
  let b₂ := b'.map eQ.symm
  have hb₁ : ∀ q, (b₁ q : Fin n → ℂ) = B (.inl q) := fun q => by
    have h : b₁ q = ⟨B (.inl q), hpiece q⟩ := eU.injective (Subtype.ext (by
      rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
      exact (hgl q).symm))
    rw [h]
  have hb₂ : ∀ q, b₂ q = (coordPiece n p).mkQ (B (.inr q)) := fun q => eQ.injective (by
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact (hgr q).symm)
  have hspan : ∀ (f : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) (P : Submodule ℂ (Fin n → ℂ)),
      (∀ q, f (B (.inl q)) ∈ P) → ∀ v ∈ coordPiece n p, f v ∈ P := fun f P hf v hv => by
    rw [show v = ∑ q, b₁.repr ⟨v, hv⟩ q • B (.inl q) by
      simpa [-Basis.sum_repr, hb₁] using (congrArg Subtype.val (b₁.sum_repr ⟨v, hv⟩)).symm, map_sum]
    exact sum_mem fun q _ => by rw [map_smul]; exact P.smul_mem _ (hf q)
  have hN : coordPiece n p ≤ (coordPiece n p).comap N := hspan N _ fun q => by
    rw [hNB]
    simp only [next, Sum.elim_inl]
    split_ifs
    exacts [hpiece _, zero_mem _]
  have hNnil : IsNilpotent N := by
    refine isNilpotent_of_next B next rest (fun q => ?_) hNB fun q q' h => (hnext q q' h).2.1
    rcases q with ⟨i, t⟩ | ⟨i, t⟩ <;> simp [rest, t.2]
  refine ⟨N + D, N, fun i j => ?_, ⟨hNnil, hfin, hN, ?_, ?_⟩, ⟨g, hmap, fun v hv => ?_, ?_⟩, ?_⟩
  · have hmem : ∀ q, c₀ q ∈ eigenvalueSet a := by
      rintro (q | q) <;> refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots
        a.charpoly_monic.ne_zero).2 ((End.hasEigenvalue_iff_isRoot_charpoly a _).1
          (hasEigenvalue_of_restrict_or_mapQ hU ?_)))
      exacts [.inl (hcb q.1), .inr (hcb' q.1)]
    refine toMatrix'_shift_apply_mem e next (fun q q' h => (hnext q q' h).2.2) (c := c₀)
      (fun q => ?_) _ hmem i j
    rw [← hB, LinearMap.add_apply, hNB, hDB]
    cases next q <;> simp [hB]
  · rw [blockProd_jordanBasis _ hL b hb, blockProd_stringBasis _ hL b₁ fun q => Subtype.ext ?_]
    rw [LinearMap.coe_restrict_apply, hb₁, hNB]
    simp only [next, Sum.elim_inl]
    split_ifs <;> simp [hb₁]
  · rw [blockProd_jordanBasis _ hL' b' hb', blockProd_stringBasis _ hL' b₂ fun q => ?_]
    rw [hb₂, Submodule.mkQ_apply, Submodule.mapQ_apply, hNB]
    simp only [next, Sum.elim_inr]
    split_ifs <;> simp [hb₂]
  · have h := hspan (a ∘ₗ g.toLinearMap - g.toLinearMap ∘ₗ (N + D)) ⊥ (fun q => ?_) v hv
    · simpa [sub_eq_zero] using h
    have h' := congrArg Subtype.val (hb q)
    rw [LinearMap.coe_restrict_apply] at h'
    simp only [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.add_apply, hgl, h', hNB, hDB, next, Sum.elim_inl, map_add, map_smul, c₀]
    split_ifs <;> simp [hgl, add_comm]
  · suffices h : U.mkQ ∘ₗ a ∘ₗ g.toLinearMap = U.mkQ ∘ₗ g.toLinearMap ∘ₗ (N + D) from
      fun v => (Submodule.Quotient.eq U).1 (LinearMap.congr_fun h v)
    refine B.ext fun q => ?_
    rcases q with q | q
    · have h' := congrArg Subtype.val (hb q)
      rw [LinearMap.coe_restrict_apply] at h'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply, hgl, h', hNB,
        hDB, next, Sum.elim_inl, map_add, map_smul, c₀]
      split_ifs <;> simp [hgl, add_comm]
    · have h' : U.mkQ (a (g (B (.inr q)))) = U.mapQ U a hU (U.mkQ (g (B (.inr q)))) := rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply, h', hgr, hb',
        hNB, hDB, next, Sum.elim_inr, map_add, map_smul, c₀]
      split_ifs <;> simp only [Option.elim, map_zero, hgr] <;> abel
  · rcases hs with rfl | hnil
    · refine subspaceChi_fibreFlags_add_diagonal d r N _ cd w (fun i j h => ?_) (fun t => ?_)
        fun t v hv => mem_coordPiece.2 fun k hk => by
          simp [coordScale_apply, mem_coordPiece.1 hv k hk]
      · revert h
        simp only [cd, w]
        rcases e.symm i with ⟨i₁, t₁⟩ | ⟨i₁, t₁⟩ <;> rcases e.symm j with ⟨j₁, t₂⟩ | ⟨j₁, t₂⟩ <;>
          simp only [w₀, c₀, Sum.elim_inl, Sum.elim_inr] <;> intro h <;>
          first
            | (congr 1; ext; omega)
            | (exfalso; omega)
      · suffices h : N ∘ₗ coordScale w t = coordScale w t ∘ₗ N from LinearMap.congr_fun h
        have hsc : ∀ q, coordScale w t (B q) = t ^ w₀ q • B q := fun q => funext fun k => by
          rw [hB, coordScale_apply]
          by_cases h : k = e q <;> simp [w, h]
        refine B.ext fun q => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hsc, map_smul, hNB]
        cases hq : next q with
        | none => simp
        | some q' => simp [hsc, (hnext q q' hq).1]
    · have h0 : ∀ q, c₀ q = 0 := fun q => by
        refine (End.HasEigenvalue.isNilpotent_of_isNilpotent hnil
          (hasEigenvalue_of_restrict_or_mapQ hU ?_)).eq_zero
        rcases q with q | q
        exacts [.inl (hcb q.1), .inr (hcb' q.1)]
      rw [show D = 0 from LinearMap.ext fun v => funext fun k => by simp [D, cd, h0], add_zero]

end SkeinStructure.PlaneCurve

end
