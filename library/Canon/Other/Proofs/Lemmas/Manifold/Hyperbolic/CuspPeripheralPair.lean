import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TorusLift
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation

/-!
# The peripheral pair of a collared cusp

Let the interior of a compact space with one collared boundary torus be the quotient of hyperbolic
space by a group with one cusp, at infinity: two points of height above one in an orbit differ by
a translation, and outside the images of the high horoballs the quotient is compact. Then the high
horoballs give neighbourhoods of the torus, the torus has a peripheral pair of translations that
generate all the translations of the group, and any two peripheral pairs are conjugate.

## Main results

* `Canon.IsOneCuspGroup.cuspRegion_mem_nhdsSet`
* `Canon.IsOneCuspGroup.exists_isPeripheralPair`
* `Canon.IsOneCuspGroup.exists_conj_of_isPeripheralPair`
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups unitInterval

namespace Canon

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The element is a horizontal translation. -/
def IsTranslation (γ : Γ) : Prop := ∃ w : ℂ, ∀ q : UpperHalfSpace3, γ • q = translationMatrix w • q

/-- `Γ` acts freely and properly discontinuously and has a single cusp, at infinity: points of
height above one in an orbit differ by translations, translates are no higher than a point or its
inverse height, and the rest of the quotient is compact. -/
structure IsOneCuspGroup (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) : Prop where
  isUniformizingGroup : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
  isTranslation : ∀ (γ : Γ) (p : UpperHalfSpace3),
    1 < p.height → 1 < (γ • p).height → IsTranslation γ
  height_smul_le : ∀ (γ : Γ) (p : UpperHalfSpace3), (γ • p).height ≤ max p.height p.height⁻¹
  exists_isCompact : ∀ H : ℝ, ∃ K : Set UpperHalfSpace3, IsCompact K ∧
    ∀ p : UpperHalfSpace3, ∃ γ : Γ, γ • p ∈ K ∨ H < (γ • p).height

namespace IsTranslation

/-- Translations keep heights. -/
theorem height_smul {γ : Γ} (hγ : IsTranslation γ) (p : UpperHalfSpace3) :
    (γ • p).height = p.height := by
  obtain ⟨w, hw⟩ := hγ
  rw [hw, translationMatrix_smul_height]

/-- Translations commute. -/
theorem mul_comm (hΓ : IsOneCuspGroup Γ) {γ δ : Γ} (hγ : IsTranslation γ) (hδ : IsTranslation δ) :
    γ * δ = δ * γ := by
  obtain ⟨w, hw⟩ := hγ
  obtain ⟨w', hw'⟩ := hδ
  refine hΓ.isUniformizingGroup.eq_of_smul_eq (p := (default : UpperHalfSpace3)) ?_
  rw [mul_smul, mul_smul, hw', hw, hw', hw]
  ext1 <;> simp [add_right_comm]

end IsTranslation

variable {M : Type*} [TopologicalSpace M] {e : Unit → Torus → M}
  {c : C(Torus × Ici (0 : ℝ), M)} {U : Set M}
  {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

/-- The projection to the orbit space. -/
private abbrev orbit (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) :
    UpperHalfSpace3 → MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
  Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)

private theorem orbit_smul (γ : Γ) (p : UpperHalfSpace3) : orbit Γ (γ • p) = orbit Γ p :=
  Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)

namespace CuspCollar

variable (hc : IsOpenEmbedding c) (hc0 : ∀ z, c (z, ⟨0, self_mem_Ici⟩) = e () z)
  (hU : U = (range (e ()))ᶜ)

include hc hc0 hU in
/-- Points of the collar off the torus are in the interior. -/
theorem collar_mem (z : Torus) (t : Ici (0 : ℝ)) (ht : 0 < (t : ℝ)) : c (z, t) ∈ U := by
  rw [hU]
  rintro ⟨z', hz'⟩
  rw [← hc0] at hz'
  have h := congrArg (fun x : Torus × Ici (0 : ℝ) => (x.2 : ℝ)) (hc.injective hz')
  exact ht.ne h

variable [T2Space M]

include hc hc0 hU in
/-- A push off the torus, continuous in its depth. -/
theorem exists_push : ∃ P : C(I × M, M), (∀ x, P (0, x) = x) ∧
    (∀ (u : I) x, 0 < (u : ℝ) ∨ x ∈ U → P (u, x) ∈ U) ∧
    ∀ (u : I) z t, P (u, c (z, t)) = c (z, ⟨max (t : ℝ) u, mem_Ici.2 (le_max_of_le_left t.2)⟩) := by
  let g : I → Torus × Ici (0 : ℝ) → M := fun u q =>
    c (q.1, ⟨max (q.2 : ℝ) u, mem_Ici.2 (le_max_of_le_left q.2.2)⟩)
  let F : I × M → M := fun x => Function.extend c (g x.1) id x.2
  have hFc : ∀ (u : I) q, F (u, c q) = g u q := fun u q => hc.injective.extend_apply _ _ q
  have hFfix : ∀ (u : I) x, x ∉ c '' {q | (q.2 : ℝ) < 2} → F (u, x) = x := fun u x hx => by
    by_cases h : ∃ q, c q = x
    · obtain ⟨q, rfl⟩ := h
      have h2 : (2 : ℝ) ≤ q.2 := not_lt.1 fun h => hx ⟨q, h, rfl⟩
      rw [hFc]
      exact congrArg c (Prod.ext rfl (Subtype.ext (max_eq_left (by linarith [u.2.2]))))
    · exact Function.extend_apply' _ _ _ h
  let Z : Set (Torus × Ici (0 : ℝ)) := {q | (q.2 : ℝ) ≤ 2}
  have hZ : IsCompact Z := by
    let k : Torus × Icc (0 : ℝ) 2 → Torus × Ici (0 : ℝ) := fun q => (q.1, ⟨q.2, q.2.2.1⟩)
    refine (congrArg IsCompact ?_).mp (isCompact_range (f := k) (by fun_prop))
    ext q
    exact ⟨fun ⟨r, hr⟩ => hr ▸ r.2.2.2, fun hq => ⟨(q.1, ⟨q.2, q.2.2, hq⟩), rfl⟩⟩
  have hFcont : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set (I × M)) =
      univ ×ˢ (c '' Z) ∪ univ ×ˢ (c '' {q | (q.2 : ℝ) < 2})ᶜ from
      (eq_univ_of_forall fun x => by
        by_cases h : x.2 ∈ c '' {q | (q.2 : ℝ) < 2}
        · exact Or.inl ⟨mem_univ _, image_mono
            (show {q : Torus × Ici (0 : ℝ) | (q.2 : ℝ) < 2} ⊆ Z from
              fun q (hq : (q.2 : ℝ) < 2) => hq.le) h⟩
        · exact Or.inr ⟨mem_univ _, h⟩).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod (hZ.image c.continuous).isClosed)
      (isClosed_univ.prod
        (hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl)
    · intro x hx
      obtain ⟨-, q, -, hq⟩ := hx
      have hinv : IsOpenEmbedding (Prod.map id c : I × (Torus × Ici (0 : ℝ)) → I × M) :=
        IsOpenEmbedding.id.prodMap hc
      have hg : Continuous fun p : I × (Torus × Ici (0 : ℝ)) => g p.1 p.2 :=
        c.continuous.comp (by fun_prop)
      have hcg : ContinuousAt (F ∘ Prod.map id c) (x.1, q) := by
        rw [show F ∘ Prod.map id c = fun p : I × (Torus × Ici (0 : ℝ)) => g p.1 p.2 from
          funext fun p => hFc p.1 p.2]
        exact hg.continuousAt
      rw [hinv.continuousAt_iff, show Prod.map id c (x.1, q) = x from Prod.ext rfl hq] at hcg
      exact hcg.continuousWithinAt
    · exact continuous_snd.continuousOn.congr fun x hx => hFfix x.1 x.2 hx.2
  refine ⟨⟨F, hFcont⟩, fun x => ?_, fun u x hx => ?_, fun u z t => hFc u (z, t)⟩
  · by_cases h : ∃ q, c q = x
    · obtain ⟨q, rfl⟩ := h
      show F (0, c q) = c q
      rw [hFc]
      exact congrArg c (Prod.ext rfl (Subtype.ext (max_eq_left q.2.2)))
    · show F (0, x) = x
      exact Function.extend_apply' _ _ _ h
  · show F (u, x) ∈ U
    by_cases h : ∃ q, c q = x
    · obtain ⟨q, rfl⟩ := h
      rw [hFc]
      refine collar_mem hc hc0 hU _ _ ?_
      rcases hx with hu | hq
      · exact lt_max_of_lt_right hu
      · refine lt_max_of_lt_left ((mem_Ici.1 q.2.2).lt_of_ne fun h0 => ?_)
        refine (Set.ext_iff.1 hU _).1 hq ⟨q.1, ?_⟩
        rw [← hc0]
        exact congrArg c (Prod.ext rfl (Subtype.ext h0))
    · have hFx : F (u, x) = x := Function.extend_apply' _ _ _ h
      rw [hFx, hU]
      rintro ⟨z, rfl⟩
      exact h ⟨_, hc0 z⟩

/-- The torus at depth one in the collar, seen in the orbit space. -/
def torus (hmem : ∀ z, c (z, ⟨1, mem_Ici.2 zero_le_one⟩) ∈ U) :
    C(Torus, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
  (φ : C(U, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).comp
    ⟨fun z => ⟨c (z, ⟨1, mem_Ici.2 zero_le_one⟩), hmem z⟩,
      (c.continuous.comp (by fun_prop)).subtype_mk _⟩

include hc hc0 hU in
/-- The periods of a peripheral pair are periods of the torus at depth one. -/
theorem exists_isTorusLift
    (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3))
    {m l : Γ} (hp : IsPeripheralPair e φ () m l)
    (hmem : ∀ z, c (z, ⟨1, mem_Ici.2 zero_le_one⟩) ∈ U) :
    ∃ w, IsTorusLift (torus (φ := φ) hmem) w m l := by
  obtain ⟨P, hP0, hPU, hPc⟩ := exists_push hc hc0 hU
  obtain ⟨H, w, hH, hw, hHw⟩ := hp
  have hH1 : ∀ z : Torus, H (z, 1) ∈ U := fun z => by
    obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
    rw [show Gaussian.torusExp v = (Circle.exp (2 * Real.pi * v.1), Circle.exp (2 * Real.pi * v.2))
      from rfl, hHw]
    exact (φ.symm _).2
  let F : C(I × Torus, U) := ⟨fun x => ⟨P (x.1, H (x.2, unitInterval.symm x.1)), hPU _ _ (by
      rcases eq_or_ne x.1 0 with h | h
      · exact Or.inr (by simpa [h] using hH1 x.2)
      · exact Or.inl (unitInterval.pos_iff_ne_zero.2 h))⟩,
    (P.continuous.comp (continuous_fst.prodMk (H.continuous.comp
      (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))))).subtype_mk _⟩
  let f : C(Torus, U) := ⟨fun z => ⟨H (z, 1), hH1 z⟩, by fun_prop⟩
  refine IsTorusLift.exists_of_homotopic (w := w) hΓ
    (f := (φ : C(U, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).comp f)
    ⟨{ toFun := fun x => φ (F x)
       continuous_toFun := φ.continuous.comp F.continuous
       map_zero_left := fun z => congrArg φ (Subtype.ext ((hP0 _).trans (by simp; rfl)))
       map_one_left := fun z => congrArg φ (Subtype.ext (by
         show P (1, H (z, unitInterval.symm 1)) = c (z, _)
         rw [unitInterval.symm_one, hH, ← hc0, hPc]
         exact congrArg c (Prod.ext rfl (Subtype.ext (by simp))))) }⟩
    ⟨hw, fun v => ?_⟩
  show _ = φ ⟨H (Gaussian.torusExp v, 1), _⟩
  rw [show (⟨H (Gaussian.torusExp v, 1), hH1 _⟩ : U) = φ.symm (orbit Γ (w v)) from
    Subtype.ext (hHw v.1 v.2), φ.apply_symm_apply]

end CuspCollar

namespace IsOneCuspGroup

open CuspCollar

variable (hΓ : IsOneCuspGroup Γ)

include hΓ

private theorem isCoveringMap : IsCoveringMap (orbit Γ) := by
  have := hΓ.isUniformizingGroup.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.isUniformizingGroup.eq_one_of_smul_eq
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)
    (E := UpperHalfSpace3)).isCoveringMap

/-- A connected family of points each of which has a high translate stays high if it once is. -/
theorem forall_one_lt_height {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {w : Y → UpperHalfSpace3} (hw : Continuous w)
    (hhigh : ∀ y, ∃ γ : Γ, 1 < (γ • w y).height) {y₀ : Y} (h₀ : 1 < (w y₀).height) (y : Y) :
    1 < (w y).height := by
  set A := {y | 1 < (w y).height}
  set B := ⋃ γ ∈ {γ : Γ | ¬IsTranslation γ}, {y | 1 < (γ • w y).height}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_height.comp hw)
  have hB : IsOpen B := isOpen_biUnion fun γ _ =>
    isOpen_lt continuous_const (continuous_height.comp (hw.const_smul γ))
  have hdisj : ∀ z ∈ A, z ∉ B := fun z hz hzB => by
    obtain ⟨γ, hγ, hzγ⟩ := mem_iUnion₂.1 hzB
    exact hγ (hΓ.isTranslation γ _ hz hzγ)
  have hcover : ∀ z, z ∈ A ∨ z ∈ B := fun z => by
    obtain ⟨γ, hγ⟩ := hhigh z
    by_cases ht : IsTranslation γ
    · rw [ht.height_smul] at hγ
      exact Or.inl hγ
    · exact Or.inr (mem_iUnion₂.2 ⟨γ, ht, hγ⟩)
  have hclopen : IsClopen A := ⟨⟨by
    convert hB using 1
    ext z
    exact ⟨fun h => (hcover z).resolve_left h, fun h hz => hdisj z hz h⟩⟩, hA⟩
  exact (hclopen.eq_univ ⟨y₀, h₀⟩).ge (mem_univ y)

variable [T2Space M] [CompactSpace M] (hc : IsOpenEmbedding c)
  (hc0 : ∀ z, c (z, ⟨0, self_mem_Ici⟩) = e () z) (hU : U = (range (e ()))ᶜ)

omit [CompactSpace M] in
include hU in
/-- The image of every high horoball is, with the torus, a neighbourhood of the torus. -/
theorem cuspRegion_mem_nhdsSet (H : ℝ) :
    cuspRegion e φ (fun _ => {p | H < p.height}) () ∈ 𝓝ˢ (range (e ())) := by
  obtain ⟨K, hK, hKp⟩ := hΓ.exists_isCompact H
  set A : Set M := Subtype.val '' (φ ⁻¹' (orbit Γ '' K))
  have hA : IsClosed A :=
    ((φ.isCompact_preimage.2 (hK.image continuous_quotient_mk')).image
      continuous_subtype_val).isClosed
  refine Filter.mem_of_superset (hA.isOpen_compl.mem_nhdsSet.2 fun x hx hxA => ?_) fun x hx => ?_
  · obtain ⟨y, -, rfl⟩ := hxA
    exact ((Set.ext_iff.1 hU y).1 y.2) hx
  · by_cases hxU : x ∈ U
    · obtain ⟨p, hp⟩ := Quotient.mk_surjective (φ ⟨x, hxU⟩)
      obtain ⟨γ, hγ | hγ⟩ := hKp p
      · exact absurd ⟨⟨x, hxU⟩, ⟨_, hγ, (orbit_smul γ p).trans hp⟩, rfl⟩ hx
      · exact Or.inr ⟨⟨x, hxU⟩, ⟨γ • p, hγ, (orbit_smul γ p).trans hp⟩, rfl⟩
    · rw [hU, notMem_compl_iff] at hxU
      exact Or.inl hxU

omit [CompactSpace M] in
include hc hc0 hU in
/-- Shallow points of the collar have lifts as high as wished. -/
theorem exists_depth (H : ℝ) : ∃ η : ℝ, 0 < η ∧ ∀ (z : Torus) (t : Ici (0 : ℝ))
    (ht : 0 < (t : ℝ)), (t : ℝ) ≤ η → ∃ p : UpperHalfSpace3,
      H < p.height ∧ orbit Γ p = φ ⟨c (z, t), collar_mem hc hc0 hU z t ht⟩ := by
  obtain ⟨W, hWo, hWe, hW⟩ := mem_nhdsSet_iff_exists.1 (hΓ.cuspRegion_mem_nhdsSet (φ := φ) hU H)
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set Torus))
    (isCompact_singleton : IsCompact {(⟨0, self_mem_Ici⟩ : Ici (0 : ℝ))})
    (hWo.preimage c.continuous) (by
      rintro ⟨z, t⟩ ⟨-, rfl⟩
      exact hWe ⟨z, (hc0 z).symm⟩)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv ⟨0, self_mem_Ici⟩ (h0v rfl)
  refine ⟨η / 2, half_pos hη, fun z t ht htη => ?_⟩
  have ht' : t ∈ v := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact lt_of_le_of_lt htη (half_lt_self hη))
  rcases hW (huv ⟨hu (mem_univ z), ht'⟩ : c (z, t) ∈ W) with h | ⟨y, ⟨p, hp, hpy⟩, hy⟩
  · exact absurd h (by have := collar_mem hc hc0 hU z t ht; rwa [hU] at this)
  · refine ⟨p, hp, hpy.trans ?_⟩
    congr 1
    exact Subtype.ext hy

include hc hc0 hU in
/-- The torus has a peripheral pair of translations, which generate the translations. -/
theorem exists_isPeripheralPair : ∃ m l : Γ, IsPeripheralPair e φ () m l ∧ IsTranslation m ∧
    IsTranslation l ∧ ∀ γ : Γ, IsTranslation γ → ∃ a b : ℤ, γ = m ^ a * l ^ b := by
  obtain ⟨η, hη, hdeep⟩ := hΓ.exists_depth (φ := φ) hc hc0 hU 1
  let τ : ℝ → Ici (0 : ℝ) := fun x => ⟨η * min 1 (Real.exp x), mem_Ici.2 (by positivity)⟩
  have hτc : Continuous τ := by fun_prop
  have hτ : ∀ x, 0 < (τ x : ℝ) ∧ (τ x : ℝ) ≤ η := fun x =>
    ⟨mul_pos hη (lt_min one_pos (Real.exp_pos x)), mul_le_of_le_one_right hη.le (min_le_left _ _)⟩
  let G : C((ℝ × ℝ) × ℝ, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun x => φ ⟨c (Gaussian.torusExp x.1, τ x.2), collar_mem hc hc0 hU _ _ (hτ x.2).1⟩,
      φ.continuous.comp ((c.continuous.comp
        ((Gaussian.isOpenQuotientMap_torusExp.continuous.comp continuous_fst).prodMk
          (hτc.comp continuous_snd))).subtype_mk _)⟩
  have : SimplyConnectedSpace ((ℝ × ℝ) × ℝ) := by
    have : ContractibleSpace ((ℝ × ℝ) × ℝ) := RealTopologicalVectorSpace.contractibleSpace
    infer_instance
  have hcov := hΓ.isCoveringMap
  obtain ⟨p₀, hp₀, hp₀G⟩ := hdeep (Gaussian.torusExp 0) (τ 0) (hτ 0).1 (hτ 0).2
  obtain ⟨W, ⟨hW0, hW⟩, -⟩ := hcov.existsUnique_continuousMap_lifts G (0, 0) p₀ hp₀G
  have hW' : ∀ x, orbit Γ (W x) = G x := congrFun hW
  have hWhigh : ∀ x, 1 < (W x).height := fun x => by
    refine hΓ.forall_one_lt_height W.continuous (fun y => ?_) (y₀ := (0, 0))
      (by rwa [hW0]) x
    obtain ⟨p, hp, hpG⟩ := hdeep (Gaussian.torusExp y.1) (τ y.2) (hτ y.2).1 (hτ y.2).2
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' (hpG.trans (hW' y).symm))
    exact ⟨γ, by rw [show γ • W y = p from hγ]; exact hp⟩
  -- periods
  have hperiod : ∀ d : ℝ × ℝ, (∀ v, Gaussian.torusExp (v + d) = Gaussian.torusExp v) →
      ∃ γ : Γ, IsTranslation γ ∧ ∀ x, W (x.1 + d, x.2) = γ • W x := fun d hd => by
    have hG : ∀ x : (ℝ × ℝ) × ℝ, G (x.1 + d, x.2) = G x := fun x => by
      show φ ⟨c (Gaussian.torusExp (x.1 + d), τ x.2), _⟩ = φ ⟨c (Gaussian.torusExp x.1, τ x.2), _⟩
      simp only [hd]
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact' (((hW' _).trans (hG (0, 0))).trans (hW' (0, 0)).symm))
    have hall : ∀ x, W (x.1 + d, x.2) = γ • W x :=
      congrFun (hcov.eq_of_comp_eq (g₁ := fun x => W (x.1 + d, x.2)) (g₂ := fun x => γ • W x)
        (by fun_prop) (W.continuous.const_smul γ) (funext fun x => by
          simp only [Function.comp_apply]
          exact ((hW' _).trans (hG x)).trans ((orbit_smul γ _).trans (hW' x)).symm) (0, 0) hγ.symm)
    exact ⟨γ, hΓ.isTranslation γ (W (0, 0)) (hWhigh _) (hall (0, 0) ▸ hWhigh _), hall⟩
  obtain ⟨l, hlT, hl⟩ := hperiod (1, 0) fun ⟨s, t⟩ => by simpa using (torusExp_add_one s t).1
  obtain ⟨m, hmT, hm⟩ := hperiod (0, 1) fun ⟨s, t⟩ => by simpa using (torusExp_add_one s t).2
  have hτ0 : (τ 0 : ℝ) = η := by simp [τ]
  refine ⟨m, l, ⟨⟨fun x => c (x.1, ⟨η * x.2, mem_Ici.2 (mul_nonneg hη.le x.2.2.1)⟩),
    c.continuous.comp (by fun_prop)⟩, ⟨fun v => W (v, 0), by fun_prop⟩, fun z => ?_,
    fun s t => ⟨?_, ?_⟩, fun s t => ?_⟩, hmT, hlT, fun γ hγ => ?_⟩
  · show c (z, _) = e () z
    rw [← hc0]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
  · simpa using hl ((s, t), 0)
  · simpa using hm ((s, t), 0)
  · show c (_, _) = φ.symm (orbit Γ (W ((s, t), 0)))
    rw [hW']
    show c (_, _) = (φ.symm (φ _)).1
    rw [φ.symm_apply_apply]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [hτ0])))
  -- every translation is a product of the periods
  have hpow : ∀ (a b : ℤ) (x : (ℝ × ℝ) × ℝ),
      W (x.1 + ((b : ℝ), (a : ℝ)), x.2) = (m ^ a * l ^ b) • W x := by
    have haux : ∀ (γ : Γ) (d : ℝ × ℝ), (∀ x, W (x.1 + d, x.2) = γ • W x) →
        ∀ (n : ℤ) x, W (x.1 + (n : ℝ) • d, x.2) = γ ^ n • W x := fun γ d hd n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        intro x
        have h := hd (x.1 + ((k : ℤ) : ℝ) • d, x.2)
        rw [ih, ← mul_smul, ← zpow_one_add] at h
        rw [add_comm (k : ℤ) 1, ← h]
        congr 2
        push_cast
        rw [add_smul, one_smul]
        abel
      | pred k ih =>
        intro x
        have h := hd (x.1 + ((-k - 1 : ℤ) : ℝ) • d, x.2)
        have he : x.1 + ((-k - 1 : ℤ) : ℝ) • d + d = x.1 + ((-k : ℤ) : ℝ) • d := by
          push_cast
          rw [sub_smul, one_smul]
          abel
        simp only [he, ih] at h
        rw [eq_inv_smul_iff.2 h.symm, ← mul_smul, ← zpow_neg_one, ← zpow_add]
        congr 2
        ring
    intro a b x
    have h1 := haux m (0, 1) hm a (x.1 + (b : ℝ) • (1, 0), x.2)
    rw [haux l (1, 0) hl b x, ← mul_smul] at h1
    rw [← h1]
    congr 2
    simp [add_assoc]
  -- the orbits that leave the shallow collar stay below some height
  set Z : Set M := (c '' {q | (q.2 : ℝ) < η})ᶜ
  have hZ : IsCompact Z :=
    (hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl.isCompact
  have hZU : Z ⊆ U := fun x hx => by
    rw [hU]
    rintro ⟨z, rfl⟩
    exact hx ⟨(z, ⟨0, self_mem_Ici⟩), hη, hc0 z⟩
  set A := φ '' (Subtype.val ⁻¹' Z)
  have hA : IsCompact A := ((Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff
    (by rwa [Subtype.range_coe])).2 hZ).image φ.continuous
  obtain ⟨L, hL, hAL⟩ : ∃ L : Set UpperHalfSpace3, IsCompact L ∧ A ⊆ orbit Γ '' L := by
    obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun x => orbit Γ '' Metric.ball x 1)
      (fun x => isOpenMap_quotient_mk'_mul _ Metric.isOpen_ball) fun y _ => by
        induction y using Quotient.inductionOn' with
        | h x => exact mem_iUnion.2 ⟨x, x, Metric.mem_ball_self one_pos, rfl⟩
    refine ⟨⋃ x ∈ t, Metric.closedBall x 1, t.isCompact_biUnion fun x _ => isCompact_closedBall x 1,
      fun y hy => ?_⟩
    obtain ⟨x, hxt, q, hq, rfl⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨q, mem_iUnion₂.2 ⟨x, hxt, Metric.ball_subset_closedBall hq⟩, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, ∀ q ∈ L, max q.height q.height⁻¹ ≤ H :=
    (hL.image (f := fun q : UpperHalfSpace3 => max q.height q.height⁻¹)
      (continuous_height.max (continuous_height.inv₀ fun q => q.height_pos.ne'))).bddAbove.imp
      fun H hH q hq => hH ⟨q, hq, rfl⟩
  obtain ⟨w, hw⟩ := hγ
  set top := max H 1 + 1
  let Q : ℝ → UpperHalfSpace3 := fun s => translationMatrix (s • w) • ⟨0, top, by positivity⟩
  have hQ : Continuous Q := by
    have : Q = fun s => (⟨s • w, top, by positivity⟩ : UpperHalfSpace3) := funext fun s => by
      ext1 <;> simp [Q]
    rw [this]
    exact continuous_mk (by fun_prop) continuous_const _
  have hQh : ∀ s, H < (Q s).height ∧ 1 < (Q s).height := fun s => by
    simp only [Q, translationMatrix_smul_height, top]
    constructor <;> linarith [le_max_left H 1, le_max_right H 1]
  have hmem : ∀ s, ∃ y : Torus × Ici (0 : ℝ), ∃ hy : 0 < (y.2 : ℝ), (y.2 : ℝ) < η ∧
      orbit Γ (Q s) = φ ⟨c y, collar_mem hc hc0 hU y.1 y.2 hy⟩ := fun s => by
    by_cases hs : ((φ.symm (orbit Γ (Q s))) : M) ∈ Z
    · obtain ⟨q, hq, hqe⟩ := hAL (⟨_, hs, φ.apply_symm_apply _⟩ : orbit Γ (Q s) ∈ A)
      obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' hqe.symm)
      have : (Q s).height ≤ H :=
        (show δ • q = Q s from hδ) ▸ (hΓ.height_smul_le δ q).trans (hH q hq)
      linarith [(hQh s).1]
    · obtain ⟨y, hy, hye⟩ := not_not.1 (show ¬((φ.symm (orbit Γ (Q s))) : M) ∉ c '' _ from hs)
      have hpos : 0 < (y.2 : ℝ) := by
        refine (mem_Ici.1 y.2.2).lt_of_ne fun h0 => ?_
        refine ((Set.ext_iff.1 hU _).1 (φ.symm (orbit Γ (Q s))).2) ⟨y.1, ?_⟩
        rw [← hye, ← hc0]
        exact congrArg c (Prod.ext rfl (Subtype.ext h0))
      refine ⟨y, hpos, hy, ?_⟩
      rw [show (⟨c y, _⟩ : U) = φ.symm (orbit Γ (Q s)) from Subtype.ext hye, φ.apply_symm_apply]
  choose y hy0 hyη hyQ using hmem
  have hyc : Continuous y := by
    refine hc.isEmbedding.continuous_iff.2 ?_
    have : (fun s => c (y s)) = fun s => (φ.symm (orbit Γ (Q s)) : M) := funext fun s => by
      rw [hyQ, φ.symm_apply_apply]
    show Continuous fun s => c (y s)
    rw [this]
    exact continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_quotient_mk'.comp hQ))
  have hlift : ∀ f : ℝ → Circle, Continuous f →
      ∃ a : ℝ → ℝ, Continuous a ∧ ∀ s, Circle.exp (2 * Real.pi * a s) = f s := fun f hf => by
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = f 0 := ⟨_, Circle.exp_arg _⟩
    obtain ⟨A', ⟨-, hA'⟩, -⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ 0 θ hθ
    refine ⟨fun s => A' s / (2 * Real.pi), by fun_prop, fun s => ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    exact congrFun hA' s
  obtain ⟨a₁, ha₁c, ha₁⟩ := hlift (fun s => (y s).1.1) (by fun_prop)
  obtain ⟨a₂, ha₂c, ha₂⟩ := hlift (fun s => (y s).1.2) (by fun_prop)
  let x : ℝ → ℝ := fun s => Real.log ((y s).2 / η)
  have hxc : Continuous x :=
    (((continuous_subtype_val.comp (continuous_snd.comp hyc))).div_const η).log
      fun s => (div_pos (hy0 s) hη).ne'
  let V : ℝ → (ℝ × ℝ) × ℝ := fun s => ((a₁ s, a₂ s), x s)
  have hV : ∀ s, orbit Γ (W (V s)) = orbit Γ (Q s) := fun s => by
    rw [hW', hyQ]
    show φ ⟨c (Gaussian.torusExp (a₁ s, a₂ s), τ (x s)), _⟩ = _
    congr 2
    refine congrArg c (Prod.ext (Prod.ext (ha₁ s) (ha₂ s)) (Subtype.ext ?_))
    show η * min 1 (Real.exp (Real.log _)) = _
    rw [Real.exp_log (div_pos (hy0 s) hη), min_eq_right ((div_le_one hη).2 (hyη s).le)]
    field_simp
  obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' (hV 0))
  have hδT : IsTranslation δ :=
    hΓ.isTranslation δ (Q 0) (hQh 0).2 ((show δ • Q 0 = W (V 0) from hδ) ▸ hWhigh _)
  have hVQ : ∀ s, W (V s) = δ • Q s :=
    congrFun (hcov.eq_of_comp_eq (g₁ := fun s => W (V s)) (g₂ := fun s => δ • Q s)
      (W.continuous.comp ((ha₁c.prodMk ha₂c).prodMk hxc)) (hQ.const_smul δ)
      (funext fun s => (hV s).trans (orbit_smul δ _).symm) 0 hδ.symm)
  have hQ1 : Q 1 = γ • Q 0 := by
    simp only [Q, hw]
    ext1 <;> simp
  have hy1 : y 1 = y 0 := hc.injective (congrArg Subtype.val (φ.injective
    ((hyQ 1).symm.trans ((hQ1 ▸ orbit_smul γ (Q 0)).trans (hyQ 0)))))
  have hint : ∀ a : ℝ → ℝ, Circle.exp (2 * Real.pi * a 1) = Circle.exp (2 * Real.pi * a 0) →
      ∃ n : ℤ, a 1 = a 0 + n := fun a h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    exact ⟨n, mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity) (by rw [hn]; ring)⟩
  obtain ⟨b, hb⟩ := hint a₁ (by rw [ha₁, ha₁, hy1])
  obtain ⟨a, ha⟩ := hint a₂ (by rw [ha₂, ha₂, hy1])
  refine ⟨a, b, ?_⟩
  have hV1 : V 1 = ((V 0).1 + ((b : ℝ), (a : ℝ)), (V 0).2) := by
    simp [V, x, hb, ha, hy1]
  have h : (δ * γ) • Q 0 = ((m ^ a * l ^ b) * δ) • Q 0 := by
    rw [mul_smul, ← hQ1, ← hVQ, hV1, hpow, hVQ]
    simp only [mul_smul]
  have h' := hΓ.isUniformizingGroup.eq_of_smul_eq h
  have hcomm : m ^ a * l ^ b * δ = δ * (m ^ a * l ^ b) :=
    ((Commute.zpow_left (hmT.mul_comm hΓ hδT) a).mul_left
      (Commute.zpow_left (hlT.mul_comm hΓ hδT) b)).eq
  rw [hcomm] at h'
  exact mul_left_cancel h'

omit [CompactSpace M] in
include hc hc0 hU in
/-- Any two peripheral pairs are conjugate. -/
theorem exists_conj_of_isPeripheralPair {m l m' l' : Γ} (hp : IsPeripheralPair e φ () m l)
    (hp' : IsPeripheralPair e φ () m' l') :
    ∃ γ : Γ, m' = γ * m * γ⁻¹ ∧ l' = γ * l * γ⁻¹ := by
  have hmem : ∀ z, c (z, ⟨1, mem_Ici.2 zero_le_one⟩) ∈ U := fun z =>
    collar_mem hc hc0 hU z _ one_pos
  obtain ⟨w, hw⟩ := exists_isTorusLift hc hc0 hU hΓ.isUniformizingGroup hp hmem
  obtain ⟨w', hw'⟩ := exists_isTorusLift hc hc0 hU hΓ.isUniformizingGroup hp' hmem
  exact hw.exists_conj hΓ.isUniformizingGroup hw'

end IsOneCuspGroup

end Canon

end
