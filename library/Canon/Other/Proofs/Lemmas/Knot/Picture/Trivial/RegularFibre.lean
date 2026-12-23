import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Descending
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.RegularPiece

/-!
# The slices over a small disc about a place without critical points

If no point of a cobordism over a place at a time is critical, and projected slices that stop
there turn back, then over every small disc about the place the slice at every nearby time of the
slab is regular, crosses the rim transversally and is descending: one arc for each point over the
place, ordered by height.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The points of the surface over a place at a time. -/
def fibre (x : ℝ × ℝ) (t : ℝ) : Set SpaceTime :=
  {p ∈ T.carrier | p.2 = t ∧ shadowPoint p = x}

private lemma continuous_shadowPoint : Continuous shadowPoint := by
  unfold shadowPoint
  fun_prop

private lemma isCompact_fibre (x : ℝ × ℝ) (t : ℝ) : IsCompact (T.fibre x t) :=
  T.isCompact.of_isClosed_subset (T.isCompact.isClosed.inter
    ((isClosed_eq continuous_snd continuous_const).inter
      (isClosed_eq continuous_shadowPoint continuous_const))) fun _ h => h.1

variable {x : ℝ × ℝ} {t : ℝ}

/-- A place of regular points where stopping projected slices turn back has finitely many points
over it. -/
theorem finite_fibre
    (hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ¬ T.IsCriticalPoint p)
    (hcusp : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ∀ c, T.IsLevelCurveAt p 2 c →
      shadowPoint (deriv c 0) = 0 → shadowPoint (iteratedDeriv 2 c 0) ≠ 0) :
    (T.fibre x t).Finite := by
  choose U hU hiso using fun p (hp : p ∈ T.fibre x t) =>
    T.exists_regularPiece hp.1 (hreg p hp.1 hp.2.1 hp.2.2)
      (hcusp p hp.1 hp.2.1 hp.2.2) (ε := 1) one_pos
  obtain ⟨s, hs⟩ := (T.isCompact_fibre x t).elim_nhds_subcover' U hU
  refine (s.finite_toSet.image Subtype.val).subset fun q hq => ?_
  obtain ⟨p, hps, hqU⟩ := mem_iUnion₂.1 (hs hq)
  exact ⟨p, hps, ((hiso p.1 p.2).1 q hqU hq.1 (hq.2.1.trans p.2.2.1.symm)
    (hq.2.2.trans p.2.2.2.symm)).symm⟩

/-- The finitely many points over a place lie at different heights, with gaps between them. -/
theorem exists_gap (hfin : (T.fibre x t).Finite) :
    ∃ ε > 0, ∀ p ∈ T.fibre x t, ∀ q ∈ T.fibre x t, p ≠ q → 2 * ε < |p.1 2 - q.1 2| := by
  have hheight : ∀ p ∈ T.fibre x t, ∀ q ∈ T.fibre x t, p ≠ q → p.1 2 ≠ q.1 2 := by
    intro p hp q hq hne e
    refine hne (Prod.ext ?_ (hp.2.1.trans hq.2.1.symm))
    have e' := hp.2.2.trans hq.2.2.symm
    simp only [shadowPoint, Prod.mk.injEq] at e'
    ext i; fin_cases i
    exacts [e'.1, e'.2, e]
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ T.fibre x t, ∀ q ∈ T.fibre x t, p ≠ q →
      2 * ε < |p.1 2 - q.1 2| := by
    refine hfin.eventually_all.2 fun p hp => hfin.eventually_all.2 fun q hq => ?_
    by_cases hne : p = q
    · exact Eventually.of_forall fun _ h => absurd hne h
    · have hpos := abs_pos.2 (sub_ne_zero.2 (hheight p hp q hq hne))
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with ε hε _
      linarith [hε.2]
  obtain ⟨ε, hε, hεpos⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, hεpos, hε⟩

/-- Nearby points of the surface over a small disc are near the points over its centre. -/
theorem eventually_near_fibre (U : T.fibre x t → Set SpaceTime) (hU : ∀ p, U p ∈ 𝓝 p.1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 t, ∀ y ∈ T.carrier, y.2 = τ →
      shadowPoint y ∈ roundDisc x r → ∃ p, y ∈ U p := by
  set K := T.carrier \ ⋃ p, interior (U p)
  have hK : IsCompact K := T.isCompact.diff (isOpen_iUnion fun _ => isOpen_interior)
  have hfar : (x, t) ∉ (fun y : SpaceTime => (shadowPoint y, y.2)) '' K := by
    rintro ⟨y, ⟨hy, hnot⟩, he⟩
    obtain ⟨hyx, hyt⟩ := Prod.ext_iff.1 he
    exact hnot (mem_iUnion.2 ⟨⟨y, hy, hyt, hyx⟩,
      mem_interior_iff_mem_nhds.2 (hU ⟨y, hy, hyt, hyx⟩)⟩)
  have hclosed : IsClosed ((fun y : SpaceTime => (shadowPoint y, y.2)) '' K) :=
    (hK.image (continuous_shadowPoint.prodMk continuous_snd)).isClosed
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hclosed.isOpen_compl.mem_nhds hfar)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hA
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hrρ
  filter_upwards [hB] with τ hτB
  rintro y hy rfl hdisc
  by_contra hne
  have hyK : y ∈ K := by
    refine ⟨hy, fun hmem => ?_⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hmem
    exact hne ⟨p, interior_subset (s := U p) hp⟩
  refine hAB (mk_mem_prod (hball ?_) hτB) ⟨y, hyK, rfl⟩
  have h₁ : |(shadowPoint y).1 - x.1| ≤ r := abs_le_of_sq_le_sq
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hdisc) hrρ.1.le
  have h₂ : |(shadowPoint y).2 - x.2| ≤ r := abs_le_of_sq_le_sq
    (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hdisc) hrρ.1.le
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (h₁.trans_lt hrρ.2) (h₂.trans_lt hrρ.2)

/-- Over a small disc about a place over which all points are regular and projected slices that
stop turn back, the slice at every nearby time of the slab is regular, crosses the rim
transversally and has a descending listing by arcs, each without vertical tangent or rising in
height without horizontal tangent. -/
theorem eventually_descendingListing
    (hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ¬ T.IsCriticalPoint p)
    (hcusp : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ∀ c, T.IsLevelCurveAt p 2 c →
      shadowPoint (deriv c 0) = 0 → shadowPoint (iteratedDeriv 2 c 0) ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] t,
      ∃ (m : ℕ) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)),
        T.IsDescendingListing τ x r ∅ γ ∧ ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
          ¬ T.IsCriticalPoint (γ k s, τ) ∧
          ((γ k s 0 - x.1) ^ 2 + (γ k s 1 - x.2) ^ 2 = r ^ 2 →
            ∀ v ∈ tangentSpan T.carrier (γ k s, τ), v.2 = 0 →
              (γ k s 0 - x.1) * v.1 0 + (γ k s 1 - x.2) * v.1 1 = 0 → v = 0) ∧
          (T.HasNoVerticalTangent (γ k s, τ) ∨
            (∀ v ∈ tangentSpan T.carrier (γ k s, τ), v.2 = 0 → v.1 2 = 0 → v = 0) ∧
              StrictMonoOn (fun u => γ k u 2) (Icc 0 1)) := by
  have hfin := T.finite_fibre hreg hcusp
  obtain ⟨ε, hεpos, hgap⟩ := T.exists_gap hfin
  choose U hU hiso harc using fun p (hp : p ∈ T.fibre x t) =>
    T.exists_regularPiece hp.1 (hreg p hp.1 hp.2.1 hp.2.2)
      (hcusp p hp.1 hp.2.1 hp.2.2) (ε := ε) hεpos
  have := hfin.fintype
  have hnear := T.eventually_near_fibre (fun p => U p.1 p.2) fun p => hU p.1 p.2
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p : T.fibre x t, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] t, _ :=
    eventually_all.2 fun p => (harc p.1 p.2).mono fun r hr => p.2.2.1 ▸ hr
  filter_upwards [hall, hnear] with r hr hrn
  filter_upwards [eventually_all.2 hr, mem_nhdsWithin_of_mem_nhds hrn] with τ hτ hτn
  choose γ hγc hγi hγset hγrim hγself hγall using hτ
  have hx : ∀ p : T.fibre x t, shadowPoint p.1 = x := fun p => p.2.2.2
  have hrim : ∀ p, ∀ s ∈ ({0, 1} : Set ℝ),
      (γ p s 0 - x.1) ^ 2 + (γ p s 1 - x.2) ^ 2 = r ^ 2 := fun p s hs => by
    rw [← hx p]; exact hγrim p s hs
  have hcover : {y | (y, τ) ∈ T.carrier ∧ (y 0, y 1) ∈ roundDisc x r} =
      ⋃ p, γ p '' Icc 0 1 := by
    refine Set.ext fun y => ⟨fun ⟨hy, hdisc⟩ => ?_, fun hy => ?_⟩
    · obtain ⟨p, hp⟩ := hτn (y, τ) hy rfl hdisc
      exact mem_iUnion.2 ⟨p, (hγset p).subset ⟨hy, hp, by rw [hx p]; exact hdisc⟩⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hy
      obtain ⟨h₁, -, h₃⟩ := (hγset p).superset hp
      exact ⟨h₁, hx p ▸ h₃⟩
  have hsep : ∀ p q, p ≠ q → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (γ p s 0, γ p s 1) = (γ q u 0, γ q u 1) →
        p.1.1 2 < q.1.1 2 ∧ γ p s 2 < γ q u 2 ∨ q.1.1 2 < p.1.1 2 ∧ γ q u 2 < γ p s 2 := by
    intro p q hne s hs u hu _
    have h₁ := abs_lt.1 (hγall p s hs).1
    have h₂ := abs_lt.1 (hγall q u hu).1
    have h₃ := hgap p.1 p.2 q.1 q.2 (fun e => hne (Subtype.ext e))
    rcases lt_abs.1 h₃ with h | h
    · exact .inr ⟨by linarith, by linarith⟩
    · exact .inl ⟨by linarith, by linarith⟩
  obtain ⟨e, f, hlist, -, -, hf⟩ := exists_descendingListing_of_pieces (T := T) (t := τ)
    (centre := x)
    (radius := r) ∅ γ (fun p => p.1.1 2) hγc hcover (fun p _ => hγi p) (by simp)
    (fun p _ => hrim p) (fun p _ => (hγself p).imp And.left And.left) hsep
  refine ⟨_, fun k s => γ (e k) (f (e k) s), by simpa using hlist, fun k s hs => ?_⟩
  obtain ⟨hfk, hmono⟩ := hf (e k) (Finset.notMem_empty _)
  have hfs : f (e k) s ∈ Icc (0 : ℝ) 1 := by
    rcases hfk with h | h <;> rw [h]
    exacts [hs, ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  obtain ⟨-, hc, htr⟩ := hγall (e k) _ hfs
  refine ⟨hc, fun hr' => ?_, ?_⟩
  · have h0 : (e k).1.1 0 = x.1 := congrArg Prod.fst (hx (e k))
    have h1 : (e k).1.1 1 = x.2 := congrArg Prod.snd (hx (e k))
    simp only [h0, h1] at htr
    exact htr hr'
  rcases hγself (e k) with ⟨-, himm⟩ | ⟨hm, himm⟩
  · exact .inl (himm _ hfs)
  · refine .inr ⟨himm _ hfs, ?_⟩
    exact hmono.resolve_left fun h => h.2.2 hm

end Canon.LinkCobordism
