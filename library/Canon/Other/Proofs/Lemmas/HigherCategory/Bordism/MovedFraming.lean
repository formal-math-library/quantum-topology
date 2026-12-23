import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Framings of moved families

The derivative of a move carries the vertical tangent spaces of a family isomorphically onto those
of the moved family, so framings move along.
-/

open CategoryTheory Set Filter
open scoped Topology

namespace Canon.Bordism

variable {n l : ℕ} {k : Fin n → ℕ} {I J : IntervalGrid k l} {M : Set (Point n l)}

/-- A set that is a family of `D`-submanifolds in some `ℝ^N × ℝ^n` has vertical tangent spaces of
dimension `D`. -/
theorem finrank_verticalTangent_of_isFibrewiseSubmanifold {D N : ℕ}
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) (hfam : IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M))
    {p : Point n l} (hp : p ∈ M) : Module.finrank ℝ (verticalTangent M p) = D ∧
      Module.Finite ℝ (verticalTangent M p) := by
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
  let L : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] Ambient n :=
    (ContinuousLinearMap.pi fun j ↦ if h : j < N then
      (ContinuousLinearMap.proj ⟨j, h⟩).comp (ContinuousLinearMap.fst ℝ _ _) else 0).prod
        (ContinuousLinearMap.snd ℝ _ _)
  let R : Ambient n →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.pi fun j : Fin N ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) (j : ℕ)).comp
        (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).prod (ContinuousLinearMap.snd ℝ _ _)
  have hL : ∀ v, (inclPoint N (v, q.2)).1 = L v := fun v ↦ by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases h : j < N <;> simp [inclPoint, L, h]
  have hR : ∀ v, R (L v) = v := fun v ↦ by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [R, L]
  have hfib : fibre M (inclPoint N q).2 = L '' {v | (v, q.2) ∈ inclPoint N ⁻¹' M} := by
    refine subset_antisymm (fun e he ↦ ?_) (image_subset_iff.2 fun v hv ↦ ?_)
    · have he' : (e, q.2) ∈ M := he
      obtain ⟨⟨v, s⟩, hq⟩ := exists_inclPoint (hN _ he')
      obtain rfl : s = q.2 := congrArg (fun x : Point n l ↦ x.2) hq
      exact ⟨v, show inclPoint N (v, q.2) ∈ M from hq ▸ he',
        (hL v).symm.trans (congrArg Prod.fst hq)⟩
    · show (L v, q.2) ∈ M
      rw [← hL]
      exact hv
  have hpq : (inclPoint N q).1 = L q.1 := hL q.1
  have hd := hfam.finrank_span_tangentConeAt (p := q) hp
  have heq : verticalTangent M (inclPoint N q) = (Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q.2) ∈ inclPoint N ⁻¹' M} q.1)).map L.toLinearMap := by
    rw [verticalTangent, hfib, hpq, tangentConeAt_image L R hR, Submodule.map_span]
    rfl
  rw [heq]
  refine ⟨?_, inferInstance⟩
  rw [← (Submodule.equivMapOfInjective L.toLinearMap
    (Function.LeftInverse.injective hR) _).finrank_eq]
  exact hd

/-- The vertical tangent spaces of a family of bordisms have dimension `n`. -/
theorem IsBordismFamily.finrank_verticalTangent (hM : IsBordismFamily I M) {p : Point n l}
    (hp : p ∈ M) : Module.finrank ℝ (verticalTangent M p) = n ∧
      Module.Finite ℝ (verticalTangent M p) :=
  let ⟨_, hN, hfam⟩ := hM.exists_chart
  finrank_verticalTangent_of_isFibrewiseSubmanifold hN hfam hp

namespace AmbientMove

variable (F : AmbientMove n l)

/-- The derivative of a move along the ambient space. -/
noncomputable def tangentMap (p : Point n l) : Ambient n →ₗ[ℝ] Ambient n where
  toFun v := (shiftMix (F.mix p.2) 0 v.1,
    fun i ↦ deriv (fun r ↦ F.time i (r, p.2)) (p.1.2 i) * v.2 i)
  map_add' v v' := Prod.ext (funext fun j ↦ by cases j <;> simp [shiftMix] <;> ring)
    (funext fun i ↦ by simp; ring)
  map_smul' c v := Prod.ext (funext fun j ↦ by cases j <;> simp [shiftMix] <;> ring)
    (funext fun i ↦ by simp; ring)

theorem tangentMap_injective (p : Point n l) : Function.Injective (F.tangentMap p) := fun _ _ h ↦
  Prod.ext (shiftMix_injective _ _ (congrArg Prod.fst h)) (funext fun i ↦
    mul_left_cancel₀ (F.deriv_time_pos i _ _).ne' (congrFun (congrArg Prod.snd h) i))

theorem continuous_tangentMap :
    Continuous fun q : Point n l × Ambient n ↦ F.tangentMap q.1 q.2 := by
  have hs : Continuous fun q : Point n l × Ambient n ↦ q.1.2 := continuous_snd.comp continuous_fst
  have hb : Continuous fun q : Point n l × Ambient n ↦ (F.mix q.1.2 : ℝ) :=
    continuous_subtype_val.comp (F.mix.continuous.comp hs)
  have hv : ∀ j, Continuous fun q : Point n l × Ambient n ↦ q.2.1 j := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  refine (continuous_pi fun j ↦ ?_).prodMk (continuous_pi fun i ↦ ?_)
  · cases j with
    | zero => exact ((continuous_const.sub hb).mul (hv 0)).add continuous_const
    | succ j => exact ((continuous_const.sub hb).mul (hv (j + 1))).add (hb.mul (hv j))
  · have h1 := ((F.smooth_time i).fibreDeriv isOpen_univ).continuousOn
    have hd : Continuous fun x : ℝ × TopologicalSimplex l ↦
        deriv (fun r ↦ F.time i (r, x.2)) x.1 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp (continuousOn_univ.1 h1)).congr
        fun x ↦ rfl
    exact (hd.comp ((((continuous_apply i).comp
      (continuous_snd.comp (continuous_fst.comp continuous_fst)))).prodMk hs)).mul
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

variable {F}

/-- The moved family has the moved tangent spaces. -/
theorem MapsGrid.map_verticalTangent (h : F.MapsGrid I J) (hM : IsBordismFamily I M)
    {p : Point n l} (hp : p ∈ M) :
    (verticalTangent M p).map (F.tangentMap p) = verticalTangent (F.apply '' M) (F.apply p) := by
  obtain ⟨hd', hfin⟩ := (h.isBordismFamily hM).finrank_verticalTangent (mem_image_of_mem _ hp)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · exact Submodule.map_le_iff_le_comap.2
      (Submodule.span_le.2 fun v hv ↦ Submodule.subset_span (mapsTo_tangent hv))
  · rw [← (Submodule.equivMapOfInjective _ (F.tangentMap_injective p) _).finrank_eq,
      (hM.finrank_verticalTangent hp).1, hd']

/-- The inverse of a move is continuous on a moved family. -/
theorem MapsGrid.continuous_of_comp (h : F.MapsGrid I J) (hM : IsBordismFamily I M)
    {g : F.apply '' M → Point n l} (hg : ∀ y, g y ∈ M ∧ F.apply (g y) = y.1) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  have hy : timeParam y.1 ∈ J.box := (h.isBordismFamily hM).mem_box _ y.2
  obtain ⟨K, hK, hKJ, hKc⟩ := local_compact_nhds (J.isOpen_box.mem_nhds hy)
  let K' : Set (Point n l) := F.apply '' M ∩ timeParam ⁻¹' K
  have hK' : IsCompact K' := (h.isBordismFamily hM).proper K hKc hKJ
  let K₁ : Set (Point n l) := M ∩ F.apply ⁻¹' K'
  have hK₁ : IsCompact K₁ := by
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i s, |(I i).lo 0 s| ≤ R ∧ |(I i).hi (Fin.last _) s| ≤ R :=
      I.exists_abs_le
    let K₀ := {q : (Fin n → ℝ) × TopologicalSimplex l |
      F.timeMap q ∈ K ∧ ∀ i, q.1 i ∈ Icc ((I i).lo 0 q.2) ((I i).hi (Fin.last _) q.2)}
    have hK₀ := AmbientMove.isCompact_timePreimage (F := F) hKc (R := R) hR
    convert hM.proper K₀ hK₀ (fun q hq ↦ (h.mem_box_iff q).1 (hKJ hq.1)) using 1
    ext p
    constructor
    · exact fun hp ↦ ⟨hp.1, hp.2.2, fun i ↦ Ioo_subset_Icc_self (hM.mem_box p hp.1 i)⟩
    · exact fun hp ↦ ⟨hp.1, mem_image_of_mem _ hp.1, hp.2.1⟩
  have hmem : Subtype.val ⁻¹' (timeParam ⁻¹' K) ∈ 𝓝 y :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (continuous_timeParam.continuousAt.preimage_mem_nhds hK)
  refine ContinuousOn.continuousAt ?_ hmem
  refine continuousOn_iff_isClosed.2 fun C hC ↦ ⟨Subtype.val ⁻¹' (F.apply '' (K₁ ∩ C)),
    ((hK₁.inter_right hC).image F.continuous_apply').isClosed.preimage continuous_subtype_val, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzK⟩
    refine ⟨⟨g z, ⟨⟨(hg z).1, ?_⟩, hz⟩, (hg z).2⟩, hzK⟩
    rw [mem_preimage, (hg z).2]
    exact ⟨z.2, hzK⟩
  · rintro ⟨⟨p, ⟨-, hpC⟩, hpz⟩, hzK⟩
    refine ⟨?_, hzK⟩
    have : g z = p := F.apply_injective ((hg z).2.trans hpz.symm)
    show g z ∈ C
    rw [this]
    exact hpC

end AmbientMove

variable {a : SimplexCategory}

/-- A framing of a moved family with vectors the moved vectors. -/
theorem AmbientMove.MapsGrid.exists_framing {k : Fin n → ℕ} {I J : IntervalGrid k a.len}
    {M : Set (Point n a.len)} {F : AmbientMove n a.len} (h : F.MapsGrid I J)
    (hM : IsBordismFamily I M) (φ : Framing M) :
    ∃ ψ : Framing (F.apply '' M), ∀ p (hp : p ∈ M),
      ψ.vec ⟨F.apply p, mem_image_of_mem _ hp⟩ = fun i ↦ F.tangentMap p (φ.vec ⟨p, hp⟩ i) := by
  choose g hgM hgF using fun y : F.apply '' M ↦ y.2
  have hg : Continuous g := h.continuous_of_comp hM fun y ↦ ⟨hgM y, hgF y⟩
  have hinv : ∀ p (hp : p ∈ M), g ⟨F.apply p, mem_image_of_mem _ hp⟩ = p := fun p hp ↦
    F.apply_injective (hgF _)
  refine ⟨{
    vec := fun y i ↦ F.tangentMap (g y) (φ.vec ⟨g y, hgM y⟩ i)
    continuous_vec := continuous_pi fun i ↦ F.continuous_tangentMap.comp
      (hg.prodMk ((continuous_apply i).comp (φ.continuous_vec.comp (hg.subtype_mk _))))
    linearIndependent := fun y ↦ (φ.linearIndependent _).map'
      (F.tangentMap (g y)) (LinearMap.ker_eq_bot.2 (F.tangentMap_injective _))
    span_eq := fun y ↦ by
      conv_rhs => rw [← hgF y, ← h.map_verticalTangent hM (hgM y), ← φ.span_eq ⟨g y, hgM y⟩,
        Submodule.map_span, ← range_comp]
      rfl }, fun p hp ↦ ?_⟩
  funext i
  show F.tangentMap (g _) (φ.vec ⟨g _, _⟩ i) = _
  simp only [hinv p hp]

end Canon.Bordism
