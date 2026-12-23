import Canon.Other.Proofs.Lemmas.Analysis.EquivariantZeroCount.Frame
import Canon.Other.Proofs.Lemmas.Analysis.ZeroDegree.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Counting orbits of zeros of an equivariant map

An atlas of slices for an action cuts an equivariant map down to square maps of coordinate
spaces. So on an invariant set with compact closure whose frontier has no zeros, the orbits of
regular zeros are finitely many and can be counted with signs. A homotopy which changes the map
only where one slice serves keeps the count, by the degree on that slice; along a partition of
unity such steps join the ends of any homotopy without zeros on the frontier, provided the maps
between have regular zeros.

## Main definitions

* `Canon.OrbitAtlas`
* `Canon.OrbitAction.orbitCount`

## Main results

* `Canon.OrbitAtlas.orbitCount_eq_of_homotopy`
* `Canon.OrbitAtlas.orbitCount_eq_of_forall_regular`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff

namespace Canon

variable {K : Type*} [Group K] {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq γ] {α : Type*}

namespace OrbitAction

variable (A : OrbitAction K ι κ γ)

/-- Two points are related when they lie in one orbit. -/
def orbitRel : Setoid (ι → ℝ) where
  r z z' := ∃ k, A.act k *ᵥ z = z'
  iseqv :=
    { refl := fun z => ⟨1, by rw [map_one, one_mulVec]⟩
      symm := fun {z z'} ⟨k, hk⟩ => ⟨k⁻¹, by rw [← hk, act_mulVec_inv]⟩
      trans := fun {z z' z''} ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l * k, by rw [← act_mulVec_act, hk, hl]⟩ }

/-- The orbit of a point. -/
def orbitClass (z : ι → ℝ) : Quotient A.orbitRel := Quotient.mk A.orbitRel z

/-- The orbits of the zeros in a set. -/
def zeroOrbits (F : (ι → ℝ) → κ → ℝ) (Ω : Set (ι → ℝ)) : Set (Quotient A.orbitRel) :=
  A.orbitClass '' (Ω ∩ F ⁻¹' {0})

/-- The number of orbits of zeros in a set, with their signs. -/
def orbitCount (F : (ι → ℝ) → κ → ℝ) (Ω : Set (ι → ℝ)) : ℤ :=
  ∑ᶠ q ∈ A.zeroOrbits F Ω, A.zeroSign F q.out

theorem orbitClass_eq_iff {z z' : ι → ℝ} :
    A.orbitClass z = A.orbitClass z' ↔ ∃ k, A.act k *ᵥ z = z' :=
  Quotient.eq (r := A.orbitRel)

theorem orbitClass_act (k : K) (z : ι → ℝ) : A.orbitClass (A.act k *ᵥ z) = A.orbitClass z :=
  (A.orbitClass_eq_iff.2 ⟨k, rfl⟩).symm

/-- An equivariant map which is twice differentiable, has no zero on the frontier and only regular
zeros in the set. -/
structure IsRegularOn (D Ω : Set (ι → ℝ)) (F : (ι → ℝ) → κ → ℝ) : Prop where
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ 2 F D
  /-- It commutes with the action. -/
  commutes : A.Commutes F D
  /-- It has no zero on the frontier. -/
  mem_of_zero : ∀ z ∈ closure Ω, F z = 0 → z ∈ Ω
  /-- Its zeros are regular. -/
  regular : ∀ z ∈ Ω, F z = 0 → (A.completedMatrix F z).det ≠ 0

end OrbitAction

/-- Slices for an action on an open invariant set `D`: invariant weights, whose positive sets cover
`D`, and for each weight the coordinates which vanish on its slice and an open set cutting out one
point of each orbit among their common zeros, the orbit being positive in these coordinates. -/
structure OrbitAtlas (A : OrbitAction K ι κ γ) (α : Type*) (D : Set (ι → ℝ)) where
  /-- The domain is open. -/
  isOpen_domain : IsOpen D
  /-- The domain is invariant. -/
  act_mem : ∀ k, ∀ z ∈ D, A.act k *ᵥ z ∈ D
  /-- The weights. -/
  weight : α → (ι → ℝ) → ℝ
  /-- The weights are smooth. -/
  contDiffOn_weight : ∀ a, ContDiffOn ℝ ∞ (weight a) D
  /-- The weights are invariant. -/
  weight_act : ∀ a k, ∀ z ∈ D, weight a (A.act k *ᵥ z) = weight a z
  /-- The weights are nonnegative. -/
  weight_nonneg : ∀ a, ∀ z ∈ D, 0 ≤ weight a z
  /-- Some weight is positive. -/
  exists_weight_pos : ∀ z ∈ D, ∃ a, 0 < weight a z
  /-- The coordinates of a slice, followed by those which vanish on it. -/
  coord : α → κ ⊕ γ ≃ ι
  /-- The side of the vanishing coordinates on which a slice lies. -/
  side : α → Set (ι → ℝ)
  /-- The sides are open. -/
  isOpen_side : ∀ a, IsOpen (side a)
  /-- A slice is closed where its weight is positive. -/
  mem_side : ∀ a, ∀ z ∈ D, 0 < weight a z → (∀ l, z (coord a (Sum.inr l)) = 0) →
    z ∈ closure (side a) → z ∈ side a
  /-- Every orbit with positive weight meets the slice. -/
  exists_mem_side : ∀ a, ∀ z ∈ D, 0 < weight a z →
    ∃ k, A.act k *ᵥ z ∈ side a ∧ ∀ l, (A.act k *ᵥ z) (coord a (Sum.inr l)) = 0
  /-- It meets it once. -/
  act_eq_self : ∀ a k, ∀ z ∈ D, 0 < weight a z → z ∈ side a → A.act k *ᵥ z ∈ side a →
    (∀ l, z (coord a (Sum.inr l)) = 0) → (∀ l, (A.act k *ᵥ z) (coord a (Sum.inr l)) = 0) →
    A.act k *ᵥ z = z
  /-- The orbit is positive in the vanishing coordinates. -/
  det_orbit_pos : ∀ a, ∀ z ∈ D, 0 < weight a z → z ∈ side a →
    (∀ l, z (coord a (Sum.inr l)) = 0) →
    0 < ((A.orbit z).submatrix (coord a ∘ Sum.inr) id).det

namespace OrbitAtlas

variable {A : OrbitAction K ι κ γ} {D Ω : Set (ι → ℝ)} (B : OrbitAtlas A α D)

/-- The point of a slice with given coordinates. -/
def sliceInsert (a : α) : (κ → ℝ) →L[ℝ] (ι → ℝ) :=
  (mulVecLin ((1 : Matrix ι ι ℝ).submatrix id (B.coord a ∘ Sum.inl))).toContinuousLinearMap

theorem sliceInsert_apply (a : α) (w : κ → ℝ) (i : κ ⊕ γ) :
    B.sliceInsert a w (B.coord a i) = Sum.elim w 0 i := by
  cases i <;> simp [sliceInsert, mulVec, dotProduct, Matrix.one_apply]

theorem sliceInsert_restrict (a : α) {z : ι → ℝ} (hz : ∀ l, z (B.coord a (Sum.inr l)) = 0) :
    B.sliceInsert a (z ∘ B.coord a ∘ Sum.inl) = z := by
  funext i
  obtain ⟨j, rfl⟩ := (B.coord a).surjective i
  rw [sliceInsert_apply]
  cases j <;> simp [hz]

theorem restrict_sliceInsert (a : α) (w : κ → ℝ) :
    B.sliceInsert a w ∘ B.coord a ∘ Sum.inl = w :=
  funext fun i => B.sliceInsert_apply a w (Sum.inl i)

theorem sliceInsert_inr (a : α) (w : κ → ℝ) (l : γ) :
    B.sliceInsert a w (B.coord a (Sum.inr l)) = 0 :=
  B.sliceInsert_apply a w (Sum.inr l)

/-- The coordinates of the part of a slice in a set. -/
def sliceDomain (Ω : Set (ι → ℝ)) (a : α) : Set (κ → ℝ) :=
  B.sliceInsert a ⁻¹' (Ω ∩ (D ∩ B.weight a ⁻¹' Ioi 0) ∩ B.side a)

theorem isOpen_sliceDomain (hΩ : IsOpen Ω) (a : α) : IsOpen (B.sliceDomain Ω a) :=
  ((hΩ.inter ((B.contDiffOn_weight a).continuousOn.isOpen_inter_preimage B.isOpen_domain
    isOpen_Ioi)).inter (B.isOpen_side a)).preimage (B.sliceInsert a).continuous

theorem contDiffOn_slice {F : (ι → ℝ) → κ → ℝ} (hF : ContDiffOn ℝ 2 F D) (a : α) :
    ContDiffOn ℝ 2 (F ∘ B.sliceInsert a) (B.sliceDomain Ω a) :=
  hF.comp (B.sliceInsert a).contDiff.contDiffOn fun _ hw => hw.1.2.1

/-- At a zero on a slice the determinant of the differential in its coordinates has the sign of the
zero, up to the order of the coordinates. -/
theorem zeroSign_sliceInsert {F : (ι → ℝ) → κ → ℝ} (hF : ContDiffOn ℝ 2 F D)
    (hc : A.Commutes F D) (a : α) {w : κ → ℝ} (hw : w ∈ B.sliceDomain Ω a)
    (h0 : F (B.sliceInsert a w) = 0) :
    A.zeroSign F (B.sliceInsert a w) = (Equiv.Perm.sign ((B.coord a).symm.trans A.frame) : ℤ) *
      SignType.sign (fderiv ℝ (F ∘ B.sliceInsert a) w).det := by
  set z := B.sliceInsert a w with hzdef
  obtain ⟨⟨-, hzD, hzW⟩, hzS⟩ := hw
  have hd : DifferentiableAt ℝ F z :=
    (hF.differentiableOn (by simp)).differentiableAt (B.isOpen_domain.mem_nhds hzD)
  have hdet : (fderiv ℝ (F ∘ B.sliceInsert a) w).det =
      ((jacobianMatrix F z).submatrix id (B.coord a ∘ Sum.inl)).det := by
    rw [(hd.hasFDerivAt.comp w (B.sliceInsert a).hasFDerivAt).fderiv]
    refine ((LinearMap.det_toMatrix' _).symm.trans ?_)
    congr 1
    show LinearMap.toMatrix' ((fderiv ℝ F z).toLinearMap ∘ₗ
      (mulVecLin ((1 : Matrix ι ι ℝ).submatrix id (B.coord a ∘ Sum.inl)))) = _
    rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
    ext r c
    simp [jacobianMatrix, Matrix.mul_apply, Matrix.one_apply]
  set e := B.coord a
  set π : Equiv.Perm ι := e.symm.trans A.frame with hπ
  set Y := fromRows (jacobianMatrix F z) (A.orbit z)ᵀ with hY
  have hperm : (A.completedMatrix F z).det =
      (Equiv.Perm.sign π : ℤ) * (Y.submatrix id e).det := by
    have h1 : A.completedMatrix F z =
        ((Y.submatrix id e).submatrix A.frame.symm A.frame.symm).submatrix
        id π := by
      ext r c
      simp [OrbitAction.completedMatrix, Y, π]
    rw [h1, Matrix.det_permute', det_submatrix_equiv_self]
  rw [OrbitAction.zeroSign, hperm, sign_mul, hdet,
    ← OrbitAction.sign_det_slice e (A.jacobian_mul_orbit hc hzD h0 hd)
      (B.det_orbit_pos a z hzD hzW hzS fun l => B.sliceInsert_inr a w l)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, hY, hzdef]

/-- A slice meets each orbit once. -/
theorem injOn_orbitClass (a : α) :
    InjOn (fun w => A.orbitClass (B.sliceInsert a w)) (B.sliceDomain Ω a) := fun w hw v hv he => by
  obtain ⟨k, hk⟩ := A.orbitClass_eq_iff.1 he
  have := B.act_eq_self a k _ hw.1.2.1 hw.1.2.2 hw.2 (hk ▸ hv.2)
    (fun l => B.sliceInsert_inr a w l) (hk ▸ fun l => B.sliceInsert_inr a v l)
  rw [← B.restrict_sliceInsert a w, ← B.restrict_sliceInsert a v, ← hk, this]

variable {F : (ι → ℝ) → κ → ℝ} (hF : A.IsRegularOn D Ω F)

include hF in
/-- On a slice the zeros are regular. -/
theorem det_fderiv_slice_ne_zero (a : α) {w : κ → ℝ} (hw : w ∈ B.sliceDomain Ω a)
    (h0 : F (B.sliceInsert a w) = 0) : (fderiv ℝ (F ∘ B.sliceInsert a) w).det ≠ 0 := fun h => by
  have h1 := B.zeroSign_sliceInsert hF.contDiffOn hF.commutes a hw h0
  rw [h, sign_zero, SignType.coe_zero, mul_zero, OrbitAction.zeroSign] at h1
  have h2 := hF.regular _ hw.1.1 h0
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · simp [sign_neg h3] at h1
  · simp [sign_pos h3] at h1

variable [Fintype α] (hΩo : IsOpen Ω) (hΩi : ∀ k, ∀ z ∈ Ω, A.act k *ᵥ z ∈ Ω)
  (hΩc : IsCompact (closure Ω)) (hΩD : closure Ω ⊆ D)

include B hΩc hΩD in
/-- Some weight is bounded below on the closure. -/
theorem exists_forall_le_weight :
    ∃ δ > 0, ∀ z ∈ closure Ω, ∃ a, δ ≤ B.weight a z := by
  have hs : ContinuousOn (fun z => ∑ a, B.weight a z) (closure Ω) :=
    continuousOn_finsetSum _ fun a _ => (B.contDiffOn_weight a).continuousOn.mono hΩD
  obtain ⟨m, hm, hle⟩ := hΩc.exists_forall_le' (a := 0) hs fun z hz => by
    obtain ⟨a, ha⟩ := B.exists_weight_pos z (hΩD hz)
    exact lt_of_lt_of_le ha (Finset.single_le_sum (f := fun b => B.weight b z)
      (fun b _ => B.weight_nonneg b z (hΩD hz)) (Finset.mem_univ a))
  refine ⟨m / (Fintype.card α + 1), by positivity, fun z hz => ?_⟩
  obtain ⟨a₀, -⟩ := B.exists_weight_pos z (hΩD hz)
  by_contra! h
  have h1 : ∑ a, B.weight a z ≤ ∑ _a : α, m / (Fintype.card α + 1) :=
    Finset.sum_le_sum fun a _ => (h a).le
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 := hle z hz
  have h3 : (Fintype.card α : ℝ) * (m / (Fintype.card α + 1)) < m := by
    rw [mul_div, div_lt_iff₀ (by positivity)]
    linarith
  linarith

omit [Fintype α] in
include B hΩc hΩD in
/-- The part of a slice in the closure where its weight is bounded below is compact, for the zeros
of a family of maps. -/
theorem isCompact_slice_zeros {H : ℝ → (ι → ℝ) → κ → ℝ} {T : Set ℝ} (hT : IsCompact T)
    (hH : ContinuousOn (uncurry H) (T ×ˢ D)) (a : α) {δ : ℝ} (hδ : 0 < δ)
    (hfr : ∀ t ∈ T, ∀ z ∈ closure Ω, H t z = 0 → z ∈ Ω) :
    IsCompact {p : ℝ × (κ → ℝ) | p.1 ∈ T ∧ p.2 ∈ B.sliceDomain Ω a ∧
      δ ≤ B.weight a (B.sliceInsert a p.2) ∧ H p.1 (B.sliceInsert a p.2) = 0} := by
  let S : Set (ℝ × (ι → ℝ)) := {p | p ∈ T ×ˢ closure Ω ∧ δ ≤ B.weight a p.2 ∧
    H p.1 p.2 = 0 ∧ p.2 ∈ closure (B.side a) ∧ ∀ l, p.2 (B.coord a (Sum.inr l)) = 0}
  have hTC := hT.prod hΩc
  have hwc : ContinuousOn (fun p : ℝ × (ι → ℝ) => B.weight a p.2) (T ×ˢ closure Ω) :=
    (B.contDiffOn_weight a).continuousOn.comp continuousOn_snd fun p hp => hΩD hp.2
  have hHc : ContinuousOn (uncurry H) (T ×ˢ closure Ω) :=
    hH.mono (prod_mono_right hΩD)
  have hS : IsCompact S := by
    have e : S = ((T ×ˢ closure Ω ∩ (fun p : ℝ × (ι → ℝ) => B.weight a p.2) ⁻¹' Ici δ) ∩
        (T ×ˢ closure Ω ∩ uncurry H ⁻¹' {0})) ∩
        (Prod.snd ⁻¹' (closure (B.side a) ∩ {z | ∀ l, z (B.coord a (Sum.inr l)) = 0})) := by
      ext p
      exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.1, h.2.2.1⟩, h.2.2.2⟩,
        fun h => ⟨h.1.1.1, h.1.1.2, h.1.2.2, h.2⟩⟩
    rw [e]
    refine hTC.of_isClosed_subset
      (((hwc.preimage_isClosed_of_isClosed hTC.isClosed isClosed_Ici).inter
        (hHc.preimage_isClosed_of_isClosed hTC.isClosed isClosed_singleton)).inter
        ((isClosed_closure.inter ?_).preimage continuous_snd)) fun p hp => hp.1.1.1
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_eq (continuous_apply _) continuous_const
  convert hS.image (continuous_fst.prodMk
    ((continuous_pi fun i => continuous_apply (B.coord a (Sum.inl i))).comp continuous_snd))
    using 1
  ext ⟨t, w⟩
  constructor
  · rintro ⟨ht, hw, hwδ, h0⟩
    exact ⟨(t, B.sliceInsert a w), ⟨⟨ht, subset_closure hw.1.1⟩, hwδ, h0, subset_closure hw.2,
      fun l => B.sliceInsert_inr a w l⟩, Prod.ext rfl (B.restrict_sliceInsert a w)⟩
  · rintro ⟨⟨s, z⟩, ⟨⟨hs, hz⟩, hzδ, h0, hcl, hl⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have e : B.sliceInsert a (fun i => z (B.coord a (Sum.inl i))) = z :=
      B.sliceInsert_restrict a hl
    refine ⟨hs, ?_, by simpa [e] using hzδ, by simpa [e] using h0⟩
    simp only [sliceDomain, mem_preimage, Function.comp_apply, e]
    exact ⟨⟨hfr s hs z hz h0, hΩD hz, hδ.trans_le hzδ⟩,
      B.mem_side a z (hΩD hz) (hδ.trans_le hzδ) hl hcl⟩

omit [Fintype α] in
include B hΩi hΩD in
/-- An orbit of zeros with positive weight is met by the slice. -/
theorem exists_sliceInsert {a : α} (hc : A.Commutes F D) {z : ι → ℝ} (hz : z ∈ Ω)
    (h0 : F z = 0) (hw : 0 < B.weight a z) :
    ∃ w ∈ B.sliceDomain Ω a, F (B.sliceInsert a w) = 0 ∧
      A.orbitClass (B.sliceInsert a w) = A.orbitClass z := by
  have hzD := hΩD (subset_closure hz)
  obtain ⟨k, hk, hl⟩ := B.exists_mem_side a z hzD hw
  refine ⟨(A.act k *ᵥ z) ∘ B.coord a ∘ Sum.inl, ?_, ?_, ?_⟩
  · simp only [sliceDomain, mem_preimage, B.sliceInsert_restrict a hl]
    exact ⟨⟨hΩi k z hz, B.act_mem k z hzD,
      show 0 < B.weight a _ by rwa [B.weight_act a k z hzD]⟩, hk⟩
  · rw [B.sliceInsert_restrict a hl, hc k z hzD, h0, mulVec_zero]
  · rw [B.sliceInsert_restrict a hl, A.orbitClass_act]

include B hF hΩo hΩi hΩc hΩD in
/-- Regular zeros form finitely many orbits. -/
theorem finite_zeroOrbits : (A.zeroOrbits F Ω).Finite := by
  obtain ⟨δ, hδ, hδw⟩ := B.exists_forall_le_weight hΩc hΩD
  have hfin : ∀ a, {w | w ∈ B.sliceDomain Ω a ∧ δ ≤ B.weight a (B.sliceInsert a w) ∧
      F (B.sliceInsert a w) = 0}.Finite := fun a => by
    have hK := (B.isCompact_slice_zeros hΩc hΩD (H := fun _ => F)
      (isCompact_singleton (x := (0 : ℝ)))
      (hF.contDiffOn.continuousOn.comp continuousOn_snd fun p hp => hp.2) a hδ
      fun t _ => hF.mem_of_zero).image continuous_snd
    refine (finite_inter_preimage_of_regular (F := F ∘ B.sliceInsert a) (y := 0)
      (B.isOpen_sliceDomain hΩo a) (B.contDiffOn_slice hF.contDiffOn a) hK
      (fun w ⟨p, hp, hpw⟩ => hpw ▸ hp.2.1)
      fun w ⟨p, hp, hpw⟩ h => B.det_fderiv_slice_ne_zero hF a (hpw ▸ hp.2.1) h).subset ?_
    exact fun w hw => ⟨⟨(0, w), ⟨rfl, hw⟩, rfl⟩, hw.2.2⟩
  refine ((finite_iUnion fun a =>
    (hfin a).image fun w => A.orbitClass (B.sliceInsert a w))).subset ?_
  rintro q ⟨z, ⟨hz, h0⟩, rfl⟩
  obtain ⟨a, ha⟩ := hδw z (subset_closure hz)
  obtain ⟨w, hw, hw0, he⟩ := B.exists_sliceInsert hΩi hΩD hF.commutes hz h0 (hδ.trans_le ha)
  refine mem_iUnion.2 ⟨a, w, ⟨hw, ?_, hw0⟩, he⟩
  obtain ⟨k, hk⟩ := A.orbitClass_eq_iff.1 he.symm
  rwa [← hk, B.weight_act a k z (hΩD (subset_closure hz))]

omit [Fintype α] in
include B hF hΩD in
/-- The sign of the representative is the sign of every point of the orbit. -/
theorem zeroSign_out {z : ι → ℝ} (hz : z ∈ Ω) :
    A.zeroSign F (A.orbitClass z).out = A.zeroSign F z := by
  obtain ⟨k, hk⟩ := A.orbitClass_eq_iff.1
    (show A.orbitClass z = A.orbitClass (A.orbitClass z).out from (Quotient.out_eq _).symm)
  rw [← hk]
  exact A.zeroSign_act B.isOpen_domain B.act_mem hF.commutes
    (hF.contDiffOn.differentiableOn (by simp)) k (hΩD (subset_closure hz))

include B hF hΩo hΩi hΩc hΩD in
/-- The orbits in one slice count as the degree on the slice, up to the order of coordinates. -/
theorem sum_zeroSign_slice (a : α) :
    ∑ᶠ q ∈ A.zeroOrbits F (Ω ∩ B.weight a ⁻¹' Ioi 0), A.zeroSign F q.out =
      (Equiv.Perm.sign ((B.coord a).symm.trans A.frame) : ℤ) *
        zeroDegree (F ∘ B.sliceInsert a) (B.sliceDomain Ω a) := by
  set Z := B.sliceDomain Ω a ∩ (F ∘ B.sliceInsert a) ⁻¹' {0} with hZ
  have hbij : BijOn (fun w => A.orbitClass (B.sliceInsert a w)) Z
      (A.zeroOrbits F (Ω ∩ B.weight a ⁻¹' Ioi 0)) := by
    refine ⟨fun w hw => ⟨_, ⟨⟨hw.1.1.1, hw.1.1.2.2⟩, hw.2⟩, rfl⟩,
      (B.injOn_orbitClass a).mono inter_subset_left, ?_⟩
    · rintro q ⟨z, ⟨⟨hz, hzw⟩, h0⟩, rfl⟩
      obtain ⟨w, hw, hw0, he⟩ := B.exists_sliceInsert hΩi hΩD hF.commutes hz h0 hzw
      exact ⟨w, ⟨hw, hw0⟩, he⟩
  have hfin : Z.Finite := hbij.finite_iff_finite.2 ((B.finite_zeroOrbits hF hΩo hΩi hΩc hΩD).subset
    (image_mono (inter_subset_inter_left _ inter_subset_left)))
  rw [← finsum_mem_eq_of_bijOn _ hbij (f := fun w =>
      (Equiv.Perm.sign ((B.coord a).symm.trans A.frame) : ℤ) *
        SignType.sign (fderiv ℝ (F ∘ B.sliceInsert a) w).det) (fun w hw => by
      rw [B.zeroSign_out hF hΩD hw.1.1.1,
        B.zeroSign_sliceInsert hF.contDiffOn hF.commutes a hw.1 hw.2]),
    zeroDegree_eq_finsum (B.isOpen_sliceDomain hΩo a) (B.contDiffOn_slice hF.contDiffOn a)
      hfin.isCompact fun w hw h => B.det_fderiv_slice_ne_zero hF a hw h, ← hZ,
    mul_finsum_mem]

include B hΩo hΩi hΩc hΩD in
/-- A homotopy that changes the map only where one weight is bounded below keeps the count. -/
theorem orbitCount_eq_of_homotopy {H : ℝ → (ι → ℝ) → κ → ℝ}
    (hH : ContDiffOn ℝ 2 (uncurry H) (univ ×ˢ D))
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closure Ω, H t z = 0 → z ∈ Ω)
    (h₀ : A.IsRegularOn D Ω (H 0)) (h₁ : A.IsRegularOn D Ω (H 1)) (a : α) {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ t, ∀ z ∈ D, B.weight a z < δ → H t z = H 0 z) :
    A.orbitCount (H 0) Ω = A.orbitCount (H 1) Ω := by
  set U := B.sliceDomain Ω a
  set W := B.weight a ⁻¹' Ioi 0
  have hHs : ∀ t : ℝ, ContDiffOn ℝ 2 (H t) D := fun t =>
    hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨trivial, hx⟩
  have hHU : ContDiffOn ℝ 2 (uncurry fun t w => H t (B.sliceInsert a w)) (univ ×ˢ U) :=
    hH.comp (contDiff_fst.prodMk ((B.sliceInsert a).contDiff.comp contDiff_snd)).contDiffOn
      fun p hp => ⟨trivial, hp.2.1.2.1⟩
  have hcpt : IsCompact {p : ℝ × (κ → ℝ) | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ U ∧
      H p.1 (B.sliceInsert a p.2) = 0} := by
    have hfin : {w | w ∈ U ∧ B.weight a (B.sliceInsert a w) < δ ∧
        H 0 (B.sliceInsert a w) = 0}.Finite := by
      refine Finite.of_finite_image (f := fun w => A.orbitClass (B.sliceInsert a w))
        ((B.finite_zeroOrbits h₀ hΩo hΩi hΩc hΩD).subset ?_)
        ((B.injOn_orbitClass a).mono fun w hw => hw.1)
      rintro _ ⟨w, ⟨hw, -, h0⟩, rfl⟩
      exact ⟨_, ⟨hw.1.1, h0⟩, rfl⟩
    convert (B.isCompact_slice_zeros hΩc hΩD isCompact_Icc
      (hH.continuousOn.mono (prod_mono_left (subset_univ _))) a hδ hfr).union
      (isCompact_Icc.prod hfin.isCompact) using 1
    ext ⟨t, w⟩
    constructor
    · rintro ⟨ht, hw, h0⟩
      rcases lt_or_ge (B.weight a (B.sliceInsert a w)) δ with h | h
      · exact .inr ⟨ht, hw, h, by rw [← hconst t _ hw.1.2.1 h]; exact h0⟩
      · exact .inl ⟨ht, hw, h, h0⟩
    · rintro (⟨ht, hw, -, h0⟩ | ⟨ht, hw, h, h0⟩)
      · exact ⟨ht, hw, h0⟩
      · exact ⟨ht, hw, by rw [hconst t _ hw.1.2.1 h]; exact h0⟩
  have hdeg : zeroDegree (H 0 ∘ B.sliceInsert a) U = zeroDegree (H 1 ∘ B.sliceInsert a) U :=
    zeroDegree_eq_of_homotopy_of_prod isOpen_univ (subset_univ _) (B.isOpen_sliceDomain hΩo a)
      hHU hcpt
  have hin : ∑ᶠ q ∈ A.zeroOrbits (H 0) (Ω ∩ W), A.zeroSign (H 0) q.out =
      ∑ᶠ q ∈ A.zeroOrbits (H 1) (Ω ∩ W), A.zeroSign (H 1) q.out := by
    rw [B.sum_zeroSign_slice h₀ hΩo hΩi hΩc hΩD, B.sum_zeroSign_slice h₁ hΩo hΩi hΩc hΩD, hdeg]
  have hsplit : ∀ {F : (ι → ℝ) → κ → ℝ}, A.IsRegularOn D Ω F → A.orbitCount F Ω =
      ∑ᶠ q ∈ A.zeroOrbits F (Ω ∩ W), A.zeroSign F q.out +
        ∑ᶠ q ∈ A.zeroOrbits F (Ω \ W), A.zeroSign F q.out := fun {F} hF => by
    have hsub : ∀ {V}, V ⊆ Ω → (A.zeroOrbits F V).Finite := fun hV =>
      (B.finite_zeroOrbits hF hΩo hΩi hΩc hΩD).subset
        (image_mono (inter_subset_inter_left _ hV))
    rw [OrbitAction.orbitCount, ← finsum_mem_union ?_ (hsub inter_subset_left) (hsub sdiff_subset),
      OrbitAction.zeroOrbits, OrbitAction.zeroOrbits, OrbitAction.zeroOrbits, ← image_union,
      ← union_inter_distrib_right, inter_union_sdiff]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, ⟨⟨hz, hzW⟩, -⟩, rfl⟩ ⟨z', ⟨⟨-, hzW'⟩, -⟩, he⟩
    obtain ⟨k, rfl⟩ := A.orbitClass_eq_iff.1 he.symm
    exact hzW' (by simpa [W, B.weight_act a k z (hΩD (subset_closure hz))] using hzW)
  rw [hsplit h₀, hsplit h₁, hin]
  congr 1
  have heq : ∀ z ∈ Ω \ W, H 1 =ᶠ[𝓝 z] H 0 := fun z hz => by
    have hzD := hΩD (subset_closure hz.1)
    have hwz : B.weight a z < δ := lt_of_le_of_lt (not_lt.1 hz.2) hδ
    filter_upwards [((B.contDiffOn_weight a).continuousOn.isOpen_inter_preimage B.isOpen_domain
      isOpen_Iio).mem_nhds (⟨hzD, hwz⟩ : z ∈ D ∩ B.weight a ⁻¹' Iio δ)] with x hx
    exact hconst 1 x hx.1 hx.2
  have horb : A.zeroOrbits (H 1) (Ω \ W) = A.zeroOrbits (H 0) (Ω \ W) := by
    refine congrArg (A.orbitClass '' ·) (Set.ext fun z => and_congr_right fun hz => ?_)
    simp [(heq z hz).eq_of_nhds]
  rw [horb]
  refine (finsum_mem_congr rfl fun q hq => ?_).symm
  obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hq
  rw [B.zeroSign_out h₁ hΩD hz.1, B.zeroSign_out h₀ hΩD hz.1, OrbitAction.zeroSign,
    OrbitAction.zeroSign, A.completedMatrix_congr (heq z hz)]

include B hΩc hΩD in
/-- Invariant functions bounded away from the zeros of their weights that add up to one on the
closure. -/
theorem exists_partition :
    ∃ (χ : α → (ι → ℝ) → ℝ) (δ : ℝ), 0 < δ ∧ (∀ a, ContDiffOn ℝ ∞ (χ a) D) ∧
      (∀ a k, ∀ z ∈ D, χ a (A.act k *ᵥ z) = χ a z) ∧
      (∀ a, ∀ z ∈ D, B.weight a z < δ → χ a z = 0) ∧
      (∀ (s : Finset α), ∀ z ∈ D, ∑ a ∈ s, χ a z ∈ Icc (0 : ℝ) 1) ∧
      ∀ z ∈ closure Ω, ∑ a, χ a z = 1 := by
  obtain ⟨δ, hδ, hδw⟩ := B.exists_forall_le_weight hΩc hΩD
  let φ : α → (ι → ℝ) → ℝ := fun a z => Real.smoothTransition (2 * B.weight a z / δ - 1)
  let den : (ι → ℝ) → ℝ := fun z => ∑ a, φ a z + (1 - Real.smoothTransition (∑ a, φ a z))
  have hφ : ∀ a z, 0 ≤ φ a z := fun a z => Real.smoothTransition.nonneg _
  have hden : ∀ z, 0 < den z ∧ ∑ a, φ a z ≤ den z := fun z => by
    have h1 := Real.smoothTransition.le_one (∑ a, φ a z)
    have h0 : 0 ≤ ∑ a, φ a z := Finset.sum_nonneg fun a _ => hφ a z
    refine ⟨?_, by simp only [den]; linarith⟩
    rcases h0.lt_or_eq with h | h
    · simp only [den]; linarith
    · simp [den, ← h, Real.smoothTransition.zero]
  have hφs : ∀ a, ContDiffOn ℝ ∞ (φ a) D := fun a =>
    Real.smoothTransition.contDiff.comp_contDiffOn
      (((contDiffOn_const.mul (B.contDiffOn_weight a)).div_const δ).sub contDiffOn_const)
  refine ⟨fun a z => φ a z / den z, δ / 2, half_pos hδ, fun a => (hφs a).div ?_
    fun z _ => (hden z).1.ne', fun a k z hz => ?_, fun a z _ hlt => ?_, fun s z _ => ?_,
    fun z hz => ?_⟩
  · exact (ContDiffOn.sum fun b _ => hφs b).add (contDiffOn_const.sub
      (Real.smoothTransition.contDiff.comp_contDiffOn (ContDiffOn.sum fun b _ => hφs b)))
  · simp only [φ, den, B.weight_act _ k z hz]
  · have : φ a z = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hδ]; linarith)
    simp [this]
  · rw [← Finset.sum_div, mem_Icc, div_le_one (hden z).1]
    exact ⟨div_nonneg (Finset.sum_nonneg fun a _ => hφ a z) (hden z).1.le,
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun a _ _ => hφ a z).trans
        (hden z).2⟩
  · obtain ⟨a, ha⟩ := hδw z hz
    have h1 : 1 ≤ ∑ a, φ a z := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun b => φ b z) (fun b _ => hφ b z)
        (Finset.mem_univ a))
      refine (Real.smoothTransition.one_of_one_le ?_).ge
      rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith
    rw [← Finset.sum_div, div_eq_one_iff_eq (hden z).1.ne']
    simp [den, Real.smoothTransition.one_of_one_le h1]

include B hΩo hΩi hΩc hΩD in
/-- The ends of a homotopy without zeros on the frontier have the same count, when the maps at
times given by sums of a partition have regular zeros. -/
theorem orbitCount_eq_of_forall_regular {H : ℝ → (ι → ℝ) → κ → ℝ}
    (hH : ContDiffOn ℝ 2 (uncurry H) (univ ×ˢ D)) (hc : ∀ t, A.Commutes (H t) D)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closure Ω, H t z = 0 → z ∈ Ω)
    {χ : α → (ι → ℝ) → ℝ} {δ : ℝ} (hδ : 0 < δ) (hχ : ∀ a, ContDiffOn ℝ ∞ (χ a) D)
    (hχi : ∀ a k, ∀ z ∈ D, χ a (A.act k *ᵥ z) = χ a z)
    (hχ0 : ∀ a, ∀ z ∈ D, B.weight a z < δ → χ a z = 0)
    (hχI : ∀ (s : Finset α), ∀ z ∈ D, ∑ a ∈ s, χ a z ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ z ∈ closure Ω, ∑ a, χ a z = 1)
    (hreg : ∀ (s : Finset α), ∀ z ∈ Ω, H (∑ a ∈ s, χ a z) z = 0 →
      (A.completedMatrix (fun x => H (∑ a ∈ s, χ a x) x) z).det ≠ 0) :
    A.orbitCount (H 0) Ω = A.orbitCount (H 1) Ω := by
  classical
  let G : Finset α → (ι → ℝ) → κ → ℝ := fun s x => H (∑ a ∈ s, χ a x) x
  have hχ2 : ∀ s : Finset α, ContDiffOn ℝ 2 (fun x => ∑ a ∈ s, χ a x) D := fun s =>
    ContDiffOn.sum fun a _ => (hχ a).of_le (WithTop.coe_le_coe.2 le_top)
  have hGc : ∀ s, A.Commutes (G s) D := fun s k z hz => by
    simp only [G, hχi _ k z hz, hc _ k z hz]
  have hGr : ∀ s, A.IsRegularOn D Ω (G s) := fun s =>
    ⟨hH.comp ((hχ2 s).prodMk contDiffOn_id) fun x hx => ⟨trivial, hx⟩, hGc s,
      fun z hz h0 => hfr _ (hχI s z (hΩD hz)) z hz h0, hreg s⟩
  have hstep : ∀ s : Finset α, A.orbitCount (G s) Ω = A.orbitCount (G ∅) Ω := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert b s hb ih =>
      rw [← ih]
      let H' : ℝ → (ι → ℝ) → κ → ℝ := fun t x => H (∑ a ∈ s, χ a x + t * χ b x) x
      have e0 : H' 0 = G s := funext fun x => by simp [H', G]
      have e1 : H' 1 = G (insert b s) := funext fun x => by
        simp [H', G, Finset.sum_insert hb, add_comm]
      rw [← e0, ← e1]
      refine (B.orbitCount_eq_of_homotopy hΩo hΩi hΩc hΩD (H := H') ?_ (fun t ht z hz h0 => ?_)
        (e0 ▸ hGr s) (e1 ▸ hGr _) b hδ fun t z hz hlt => ?_).symm
      · exact hH.comp ((((hχ2 s).comp contDiffOn_snd fun p hp => hp.2).add
          (contDiffOn_fst.mul (((hχ b).of_le (WithTop.coe_le_coe.2 le_top)).comp contDiffOn_snd
            fun p hp => hp.2))).prodMk contDiffOn_snd) fun p hp => ⟨trivial, hp.2⟩
      · refine hfr _ ?_ z hz h0
        have h1 := hχI s z (hΩD hz)
        have h2 := hχI (insert b s) z (hΩD hz)
        have h3 := hχI {b} z (hΩD hz)
        rw [Finset.sum_insert hb] at h2
        rw [Finset.sum_singleton] at h3
        exact ⟨add_nonneg h1.1 (mul_nonneg ht.1 h3.1),
          by have := mul_le_of_le_one_left h3.1 ht.2; linarith [h2.2]⟩
      · simp [H', hχ0 b z hz hlt]
  have e0 : G ∅ = H 0 := funext fun x => by simp [G]
  rw [← e0, ← hstep Finset.univ]
  have heq : ∀ z ∈ Ω, G Finset.univ =ᶠ[𝓝 z] H 1 := fun z hz =>
    eventuallyEq_of_mem (hΩo.mem_nhds hz) fun x hx => by
      simp only [G, hχ1 x (subset_closure hx)]
  rw [OrbitAction.orbitCount, OrbitAction.orbitCount,
    show A.zeroOrbits (G Finset.univ) Ω = A.zeroOrbits (H 1) Ω from
      congrArg (A.orbitClass '' ·) (Set.ext fun z => and_congr_right fun hz => by
        simp [(heq z hz).eq_of_nhds])]
  refine finsum_mem_congr rfl fun q hq => ?_
  obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hq
  obtain ⟨k, hk⟩ := A.orbitClass_eq_iff.1
    (show A.orbitClass z = A.orbitClass (A.orbitClass z).out from (Quotient.out_eq _).symm)
  rw [OrbitAction.zeroSign, OrbitAction.zeroSign, ← hk,
    A.completedMatrix_congr (heq _ (hΩi k z hz))]

end OrbitAtlas

end Canon

end
