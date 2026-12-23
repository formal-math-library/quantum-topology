import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.WindowIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tangent
import Canon.Other.Proofs.Knot.Diagram.PicturePiece
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner

/-!
# Columns of surfaces that rest outside a part of the plane

Where during an interval of time the slices of a surface are the points of one link in general
position outside a closed set of the plane, they are in general position there, and a larger round
disc whose rim the link crosses cleanly is a column.

## Main results

* `LinkCobordism.isGenericOver_of_resting`;
* `LinkCobordism.isColumn_of_resting`;
* `LinkCobordism.IsColumn.radialSpeed_ne_zero`: slices cross the rim of a column transversally.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {L : Link} {K : Set (ℝ × ℝ)} {a b τ : ℝ}

/-- At a point of a resting slice the surface is regular, and its horizontal tangent vectors are
multiples of the velocity of the link. -/
theorem regular_of_resting (hab : a < b) (hK : IsClosed K)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ K → ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    (hτ : τ ∈ Icc a b) {i : Fin L.numComponents} {s : ℝ} (hs : L.shadow i s ∉ K) :
    ¬ T.IsCriticalPoint (L.curve i s, τ) ∧
      ∀ v ∈ tangentSpan T.carrier (L.curve i s, τ), v.2 = 0 →
        ∃ k : ℝ, v = k • ((deriv (L.curve i) s, 0) : SpaceTime) := by
  have hu : ((deriv (L.curve i) s, 0) : SpaceTime) ∈ tangentSpan T.carrier (L.curve i s, τ) := by
    refine mem_tangentSpan_of_eventually (γ := fun u => ((L.curve i u, τ) : SpaceTime))
      (((L.smooth i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s τ)) ?_
    have hc : ContinuousAt (L.shadow i) s :=
      ((contDiff_euclidean.1 (L.smooth i) 0).continuous.prodMk
        (contDiff_euclidean.1 (L.smooth i) 1).continuous).continuousAt
    filter_upwards [hc.eventually (hK.isOpen_compl.mem_nhds hs)] with u hu
    exact (hrest τ hτ _ hu).2 (mem_iUnion.2 ⟨i, u, rfl⟩)
  have hw : ((0, 1) : SpaceTime) ∈ tangentSpan T.carrier (L.curve i s, τ) := by
    refine mem_tangentSpan_of_hasDerivWithinAt (A := Icc a b)
      (γ := fun t => ((L.curve i s, t) : SpaceTime))
      ((hasDerivAt_const τ (L.curve i s)).prodMk (hasDerivAt_id τ)).hasDerivWithinAt
      (uniqueDiffOn_Icc hab τ hτ).accPt
      fun t ht => (hrest t ht _ hs).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hp : ((L.curve i s, τ) : SpaceTime) ∈ T.carrier :=
    (hrest τ hτ _ hs).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
  refine ⟨fun hc => one_ne_zero (hc.2 _ hw), fun v hv hv2 => ?_⟩
  obtain ⟨v₀, v₁, hli, hspan, -⟩ := T.exists_curves hp
  have hli' : LinearIndependent ℝ ![((0, 1) : SpaceTime), (deriv (L.curve i) s, 0)] := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
      zero_add, add_zero, Prod.mk_eq_zero, smul_eq_zero] at hxy
    exact ⟨hxy.2, hxy.1.resolve_right (L.deriv_ne_zero i s)⟩
  have hle : Submodule.span ℝ ({(0, 1), (deriv (L.curve i) s, 0)} : Set SpaceTime) =
      tangentSpan T.carrier (L.curve i s, τ) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) (le_of_eq ?_)
    · rintro x (rfl | rfl)
      exacts [hw, hu]
    · rw [hspan, ← Matrix.range_cons_cons_empty, ← Matrix.range_cons_cons_empty,
        finrank_span_eq_card hli, finrank_span_eq_card hli']
  rw [← hle, Submodule.mem_span_pair] at hv
  obtain ⟨x, y, rfl⟩ := hv
  obtain rfl : x = 0 := by simpa using hv2
  exact ⟨y, by simp⟩

/-- Outside the set a resting surface has the general position of the link. -/
theorem isGenericOver_of_resting (hab : a < b) (hK : IsClosed K)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ K → ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    (hL : L.IsGeneric) (hτ : τ ∈ Icc a b) : T.IsGenericOver τ Kᶜ := by
  have hpt : ∀ p ∈ T.carrier, p.2 = τ → shadowPoint p ∉ K →
      ∃ i s, p = ((L.curve i s, τ) : SpaceTime) ∧ L.shadow i s ∉ K := fun p hp hpt hpK => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hrest τ hτ p.1 hpK).1 (hpt ▸ hp))
    exact ⟨i, s, Prod.ext hs.symm hpt, by rw [Link.shadow, hs]; exact hpK⟩
  have hds : ∀ i s (k : ℝ), shadowPoint (k • ((deriv (L.curve i) s, 0) : SpaceTime)) =
      k • deriv (L.shadow i) s := fun i s k => by
    have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
    have h : HasDerivAt (L.shadow i)
        (deriv (L.curve i) s 0, deriv (L.curve i) s 1) s :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)
    rw [h.deriv]
    simp [shadowPoint]
  have hsame : ∀ p q : Fin L.numComponents × ℝ, SameParam p q →
      ((L.curve p.1 p.2, τ) : SpaceTime) = (L.curve q.1 q.2, τ) := fun p q h => by
    rw [L.curve_eq_of_sameParam h]
  refine ⟨fun p ⟨hp, hp2, hpK⟩ => ?_, fun p ⟨hp, hp2, hpK⟩ q ⟨hq, hq2, hqK⟩ he hne => ?_,
    fun p ⟨hp, hp2, hpK⟩ q ⟨hq, hq2, hqK⟩ r ⟨hr, hr2, hrK⟩ he he' => ?_⟩
  · obtain ⟨i, s, rfl, hs⟩ := hpt p hp hp2 hpK
    obtain ⟨hreg, hhor⟩ := regular_of_resting hab hK hrest hτ hs
    refine ⟨hreg, fun v hv hv2 hv0 => ?_⟩
    obtain ⟨k, rfl⟩ := hhor v hv hv2
    rw [hds, smul_eq_zero] at hv0
    rw [hv0.resolve_right (hL.immersed i s), zero_smul]
  · obtain ⟨i, s, rfl, hs⟩ := hpt p hp hp2 hpK
    obtain ⟨j, u, rfl, hu⟩ := hpt q hq hq2 hqK
    intro v hv w hw hv2 hw2 hcr
    obtain ⟨k, rfl⟩ := (regular_of_resting hab hK hrest hτ hs).2 v hv hv2
    obtain ⟨l, rfl⟩ := (regular_of_resting hab hK hrest hτ hu).2 w hw hw2
    have hX := hL.planeCross_ne_zero (p := (i, s)) (q := (j, u))
      (fun h => hne (hsame (i, s) (j, u) h)) he
    rw [hds, hds] at hcr
    have hmul : k * l * Link.planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) u) = 0 := by
      simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hcr ⊢
      linear_combination hcr
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hX) with rfl | rfl <;> simp
  · obtain ⟨i, s, rfl, -⟩ := hpt p hp hp2 hpK
    obtain ⟨j, u, rfl, -⟩ := hpt q hq hq2 hqK
    obtain ⟨k, v, rfl, -⟩ := hpt r hr hr2 hrK
    exact (hL.sameParam_or (p := (i, s)) (q := (j, u)) (r := (k, v)) he he').imp (hsame _ _)
      (Or.imp (hsame _ _) (hsame _ _))

/-- A round disc about the set whose rim the link crosses transversally and at no crossing is a
column, if the pictures at the two times are in general position. -/
theorem isColumn_of_resting {centre : ℝ × ℝ} {radius : ℝ} (hr : 0 < radius) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hK : IsClosed K) (hKd : K ⊆ openRoundDisc centre radius)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ K → ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    (hL : L.IsGeneric) (ha : T.IsGenericOver a univ) (hb : T.IsGenericOver b univ)
    (hrim : ∀ i s, ((L.shadow i s).1 - centre.1) ^ 2 + ((L.shadow i s).2 - centre.2) ^ 2 =
      radius ^ 2 → L.radialSpeed centre i s ≠ 0 ∧
        ∀ j t, L.shadow i s = L.shadow j t → L.curve i s = L.curve j t) :
    T.IsColumn centre radius a b := by
  have hout : ∀ p : SpaceTime,
      (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2 → shadowPoint p ∉ K :=
    fun p hp h => (show (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 < radius ^ 2 from
      hKd h).ne hp
  have hpt : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ K →
      ∃ i s, p.1 = L.curve i s := fun p hp hpt hpK => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hrest p.2 hpt p.1 hpK).1 hp)
    exact ⟨i, s, hs.symm⟩
  refine ⟨hr, hab, hsub, ha, hb, fun t ht => (isGenericOver_of_resting hab hK hrest hL ht).mono
    (compl_subset_compl.2 hKd), fun p hp hpt' hpr v hv hv2 hrad => ?_,
    fun p hp q hq hpt' hpr ht hsh => ?_⟩
  · obtain ⟨i, s, hs⟩ := hpt p hp hpt' (hout p hpr)
    obtain ⟨x, t⟩ := p
    obtain rfl : x = L.curve i s := hs
    obtain ⟨k, rfl⟩ := (regular_of_resting hab hK hrest hpt' (hout _ hpr)).2 v hv hv2
    have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
    have hder : deriv (L.shadow i) s = (deriv (L.curve i) s 0, deriv (L.curve i) s 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv
    have hk : k * L.radialSpeed centre i s = 0 := by
      simp only [Link.radialSpeed, hder, Link.shadow]
      simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul] at hrad
      linear_combination hrad
    rw [(mul_eq_zero.1 hk).resolve_right (hrim i s hpr).1, zero_smul]
  · obtain ⟨i, s, hs⟩ := hpt p hp hpt' (hout p hpr)
    obtain ⟨j, u, hu⟩ := hpt q hq (ht ▸ hpt') (hsh ▸ hout p hpr)
    rw [shadowPoint, shadowPoint, hs, hu] at hsh
    rw [hs] at hpr
    exact Prod.ext (by rw [hs, hu]; exact (hrim i s hpr).2 j u hsh) ht

/-- A slice crosses the rim of a column transversally. -/
theorem IsColumn.radialSpeed_ne_zero {c : ℝ × ℝ} {r : ℝ} (hcol : T.IsColumn c r a b)
    (hτ : τ ∈ Icc a b) (hL : T.IsSliceAt τ L) (i : Fin L.numComponents) (s : ℝ)
    (h : ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2) :
    L.radialSpeed c i s ≠ 0 := by
  intro hrad
  obtain ⟨w, -, hpos⟩ := hL.2 i s
  have hv := hcol.rim_transverse (L.curve i s, τ) (hL.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩)) hτ h
    _ (mem_tangentSpan_of_isPositiveFrame T hpos).2 rfl
  have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
  have e : deriv (L.shadow i) s = (deriv (L.curve i) s 0, deriv (L.curve i) s 1) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv
  rw [Link.radialSpeed, e] at hrad
  exact L.deriv_ne_zero i s (congrArg Prod.fst (hv hrad))

end Canon.LinkCobordism
