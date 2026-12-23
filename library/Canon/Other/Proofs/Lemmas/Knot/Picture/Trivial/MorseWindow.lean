import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.CriticalSheet
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseKind
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.OtherSheets
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.SaddleLine

/-!
# Morse windows about horizontal critical points

A non-degenerate critical point of a nice surface without vertical tangent vector has arbitrarily
small layered Morse windows: the other sheets over its place are regular, each in a layer of
height, and the sheet through it shows a saddle, or a circle on one side and nothing on the
other. A line through the place separates the arcs of the saddle on one side and is crossed by
them on the other.

## Main results

* `LinkCobordism.exists_isLayeredWindow`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime}

/-- What is chosen once about a horizontal critical point: coordinates whose part `V` has only one
critical point and projects without vertical tangent vectors, and the sheets of the finitely many
other points over its place, at heights apart. -/
private lemma exists_neighbourhoods (hT : T.IsNice) (hp : T.IsCriticalPoint p)
    (ht : p.2 ∈ Ioo (0 : ℝ) 1) (hv : T.HasNoVerticalTangent p) (D : T.MorseData p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V ∈ 𝓝 (0 : ℝ × ℝ),
      InjOn (fun w => (D.map w 0, D.map w 1)) V ∧
      (∀ w ∈ V, |D.map w 2 - p.1 2| < ε ∧ D.point w ∈ T.carrier ∧
        (w ≠ 0 → ¬ T.IsCriticalPoint (D.point w)) ∧ T.HasNoVerticalTangent (D.point w)) ∧
      ∃ O : Set SpaceTime, O.Finite ∧ T.fibre (shadowPoint p) p.2 = insert p O ∧ p ∉ O ∧
        (∀ q ∈ O, ¬ T.IsCriticalPoint q ∧ 2 * ε < |p.1 2 - q.1 2|) ∧
        ∀ q ∈ O, ∀ q' ∈ O, q ≠ q' → 2 * ε < |q.1 2 - q'.1 2| := by
  set x := shadowPoint p
  set t := p.2
  obtain ⟨N, hN, hNinj, hNv⟩ := D.exists_projection_injective (D.projection_ne_zero hv)
  have hothers : ∀ q ∈ T.fibre x t, q ≠ p → ¬ T.IsCriticalPoint q := fun q hq hne =>
    (hT.over_critical p hp q hq.1 hne hq.2.1 hq.2.2).1
  have hfin : (T.fibre x t).Finite := by
    have hiso : ∀ q, ∀ hq : q ∈ T.fibre x t,
        ∃ U ∈ 𝓝 q, ∀ q' ∈ T.fibre x t, q' ∈ U → q' = q := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp
        refine ⟨_, eventually_nhdsWithin_iff.1 (D.cover N hN), fun q' hq' hU => ?_⟩
        obtain ⟨w, hw, rfl⟩ := hU hq'.1
        have h := hNinj hw (mem_of_mem_nhds hN) (hq'.2.2.trans (by
          show x = (D.map 0 0, D.map 0 1)
          rw [D.map_apply_zero]; rfl))
        show D.point w = q
        rw [h, D.point_zero]
      · obtain ⟨U, hU, hiso, -⟩ := T.exists_regularPiece hq.1
          (hothers q hq hqp) (hT.cusp q) (ε := 1) one_pos
        exact ⟨U, hU, fun q' hq' hq'U =>
          hiso q' hq'U hq'.1 (hq'.2.1.trans hq.2.1.symm) (hq'.2.2.trans hq.2.2.symm)⟩
    choose U hU hiso using hiso
    have hclosed : IsClosed {y : SpaceTime | y.2 = t ∧ shadowPoint y = x} :=
      (isClosed_eq continuous_snd continuous_const).inter
        (isClosed_eq (by unfold shadowPoint; fun_prop) continuous_const)
    obtain ⟨s, hs⟩ := (T.isCompact.of_isClosed_subset (T.isCompact.isClosed.inter hclosed)
      fun _ h => h.1).elim_nhds_subcover' U fun q hq => hU q hq
    refine (s.finite_toSet.image Subtype.val).subset fun q hq => ?_
    obtain ⟨q', hq's, hqU⟩ := mem_iUnion₂.1 (hs hq)
    exact ⟨q', hq's, (hiso q'.1 q'.2 q hq hqU).symm⟩
  obtain ⟨ε, hε, hgap⟩ := T.exists_gap hfin
  have hpf : p ∈ T.fibre x t := ⟨hp.1, rfl, rfl⟩
  have hheight : ∀ᶠ w in 𝓝 0, |D.map w 2 - p.1 2| < ε := by
    have hc : ContinuousAt (fun w => |D.map w 2 - p.1 2|) 0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
        D.smooth.self_of_nhds.continuousAt).sub continuousAt_const).abs
    exact hc.eventually (gt_mem_nhds (by simpa [D.map_apply_zero] using hε))
  refine ⟨ε, hε, _, inter_mem hN ((hheight.and D.local_spec).and D.eventually_not_isCriticalPoint),
    hNinj.mono inter_subset_left, fun w hw => ⟨hw.2.1.1, hw.2.1.2.1, hw.2.2, hNv w hw.1⟩,
    T.fibre x t \ {p}, hfin.subset sdiff_subset, (insert_sdiff_singleton.trans
      (insert_eq_of_mem hpf)).symm, fun h => h.2 rfl, fun q hq => ⟨hothers q hq.1 hq.2,
      hgap p hpf q hq.1 (Ne.symm hq.2)⟩, fun q hq q' hq' hne => hgap q hq.1 q' hq'.1 hne⟩

/-- Pieces making what is in `V` of the slice at `τ` over a disc about the place of the point,
jointly injectively projected, inside `V₀`. -/
private structure IsSheet (D : T.MorseData p) (V₀ V : Set (ℝ × ℝ)) (τ r : ℝ) {ι : Type}
    (closed : Finset ι) (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  cover : ∀ w ∈ V, (D.point w).2 = τ → shadowPoint (D.point w) ∈ roundDisc (shadowPoint p) r →
    ∃ i, D.map w ∈ γ i '' Icc 0 1
  continuousOn : ∀ i, ContinuousOn (γ i) (Icc 0 1)
  closed_eq : ∀ i ∈ closed, γ i 0 = γ i 1
  rim : ∀ i ∉ closed, ∀ s ∈ ({0, 1} : Set ℝ),
    (γ i s 0 - (shadowPoint p).1) ^ 2 + (γ i s 1 - (shadowPoint p).2) ^ 2 = r ^ 2
  joint : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    (γ i s 0, γ i s 1) = (γ j u 0, γ j u 1) →
      i = j ∧ (i ∈ closed → s ∈ Ico (0 : ℝ) 1 → u ∈ Ico (0 : ℝ) 1 → s = u) ∧
        (i ∉ closed → s = u)
  point : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ w ∈ V₀, (D.point w).2 = τ ∧ γ i s = D.map w ∧
    shadowPoint (D.point w) ∈ roundDisc (shadowPoint p) r

/-- The sheet beside the critical time: a circle on one side and nothing on the other, or two arcs
on either side, separated on one side by a line through the place and crossing it on the other. -/
private def HasSheets (D : T.MorseData p) (V₀ V : Set (ℝ × ℝ)) (r θ : ℝ) : Prop :=
  D.ρ = D.σ ∧ (∃ γ, IsSheet D V₀ V (p.2 + D.σ * θ) r Finset.univ fun _ : Unit => γ) ∧
      IsSheet D V₀ V (p.2 - D.σ * θ) r ∅ (PEmpty.elim : PEmpty → _) ∨
    D.ρ ≠ D.σ ∧ ∃ v : ℝ × ℝ →L[ℝ] ℝ,
      (∀ w ∈ V, |(D.point w).2 - p.2| ≤ θ → distSq (shadowPoint p) (D.map w) = r ^ 2 →
        v (D.map w 0, D.map w 1) ≠ v (shadowPoint p)) ∧
      (∃ γ : Bool → ℝ → EuclideanSpace ℝ (Fin 3),
        IsSheet D V₀ V (p.2 + D.σ * θ) r ∅ γ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
          v (shadowPoint p) < v (γ true s 0, γ true s 1) ∧
            v (γ false s 0, γ false s 1) < v (shadowPoint p)) ∧
      ∃ γ : Bool → ℝ → EuclideanSpace ℝ (Fin 3), IsSheet D V₀ V (p.2 - D.σ * θ) r ∅ γ ∧
        ∀ b, (v (γ b 0 0, γ b 0 1) - v (shadowPoint p)) *
          (v (γ b 1 0, γ b 1 1) - v (shadowPoint p)) < 0

/-- Less of the sheet is covered as well. -/
private lemma HasSheets.mono {D : T.MorseData p} {V₀ V V' : Set (ℝ × ℝ)} {r θ : ℝ}
    (h : HasSheets D V₀ V r θ) (hV : V' ⊆ V) : HasSheets D V₀ V' r θ := by
  have key : ∀ {τ} {ι : Type} {closed : Finset ι} {γ}, IsSheet D V₀ V τ r closed γ →
      IsSheet D V₀ V' τ r closed γ :=
    fun h => { h with cover := fun w hw => h.cover w (hV hw) }
  rcases h with ⟨hρ, ⟨γ, hγ⟩, hγ'⟩ | ⟨hρ, v, hline, ⟨γ, hγ, hs⟩, γ', hγ', hc⟩
  exacts [.inl ⟨hρ, ⟨γ, key hγ⟩, key hγ'⟩,
    .inr ⟨hρ, v, fun w hw => hline w (hV hw), ⟨γ, key hγ, hs⟩, γ', key hγ', hc⟩]

/-- With pieces of the other sheets at heights apart a sheet gives a steady listing by layers. -/
private lemma exists_layeredListing {D : T.MorseData p} {V₀ V : Set (ℝ × ℝ)} {ε r τ : ℝ}
    {O : Type} [Fintype O] (level : O → ℝ) (hlevel : ∀ i, 2 * ε < |p.1 2 - level i|)
    (hgap : ∀ i j, i ≠ j → 2 * ε < |level i - level j|)
    (hgood : ∀ w ∈ V₀, |D.map w 2 - p.1 2| < ε ∧ D.point w ∈ T.carrier ∧
      T.HasNoVerticalTangent (D.point w))
    {δ : O → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hcover : ∀ y, (y, τ) ∈ T.carrier → (y 0, y 1) ∈ roundDisc (shadowPoint p) r →
      (∃ w ∈ V, D.point w = (y, τ)) ∨ ∃ i, y ∈ δ i '' Icc 0 1)
    (hδ : ∀ i, ContinuousOn (δ i) (Icc 0 1) ∧ InjOn (δ i) (Icc 0 1) ∧
      (∀ s ∈ ({0, 1} : Set ℝ),
        (δ i s 0 - (shadowPoint p).1) ^ 2 + (δ i s 1 - (shadowPoint p).2) ^ 2 = r ^ 2) ∧
      ((InjOn (fun s => (δ i s 0, δ i s 1)) (Icc 0 1) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (δ i s, τ)) ∨
        (StrictMonoOn (fun s => δ i s 2) (Icc 0 1) ∨ StrictAntiOn (fun s => δ i s 2) (Icc 0 1)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoLevelTangent (δ i s, τ)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (δ i s, τ) ∈ T.carrier ∧
        (δ i s 0, δ i s 1) ∈ roundDisc (shadowPoint p) r ∧
        |δ i s 2 - level i| < ε ∧ ¬ T.IsCriticalPoint (δ i s, τ))
    {ι : Type} [Fintype ι] {closed : Finset ι} {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : IsSheet D V₀ V τ r closed γ) :
    let ℓ := insert (p.1 2 + ε) (Finset.univ.image fun i => level i + ε)
    ∃ (m : ℕ) (closed' : Finset (Fin m)) (f : Fin m ≃ ι ⊕ O)
      (η : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (R : Fin m → ℝ → ℝ),
      closed'.card = closed.card ∧
      T.IsSteadyListing τ (shadowPoint p) r closed' η ∧
      (∀ j, R j = id ∨ R j = fun s => 1 - s) ∧
      (∀ j b, f j = .inl b → LinkCobordism.layer ℓ (η j 0 2) = LinkCobordism.layer ℓ (p.1 2) ∧
        η j = fun s => γ b (R j s)) ∧
      ∀ j l, j < l → LinkCobordism.layer ℓ (η j 0 2) < LinkCobordism.layer ℓ (η l 0 2) ∨
        ∃ b b', f j = .inl b ∧ f l = .inl b' := by
  intro ℓ
  have hcov : ∀ y, (y, τ) ∈ T.carrier → (y 0, y 1) ∈ roundDisc (shadowPoint p) r →
      (∃ i, y ∈ γ i '' Icc 0 1) ∨ ∃ i, y ∈ δ i '' Icc 0 1 := fun y hy hd =>
    (hcover y hy hd).imp_left fun ⟨w, hw, he⟩ =>
      let ⟨i, hi⟩ := hγ.cover w hw (by rw [he]) (by rw [he]; exact hd)
      ⟨i, (show D.map w = y from congrArg Prod.fst he) ▸ hi⟩
  have hpt : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (γ i s, τ) ∈ T.carrier ∧
      (γ i s 0, γ i s 1) ∈ roundDisc (shadowPoint p) r ∧ |γ i s 2 - p.1 2| < ε ∧
        T.HasNoVerticalTangent (γ i s, τ) := fun i s hs => by
    obtain ⟨w, hw, hwτ, hwe, hwd⟩ := hγ.point i s hs
    obtain ⟨hwh, hwS, hwv⟩ := hgood w hw
    have hpt : ((γ i s, τ) : SpaceTime) = D.point w := Prod.ext hwe hwτ.symm
    rw [hwe] at *
    exact ⟨hpt ▸ hwS, hwd, hwh, hpt ▸ hwv⟩
  obtain ⟨m, closed', f, R, hcard, hsteady, hR, hk, hlt⟩ :=
    exists_steadyListing_of_sheet closed γ δ level hlevel hgap hcov hγ.continuousOn hγ.closed_eq
      hγ.rim hγ.joint hpt hδ
  exact ⟨m, closed', f, _, R, hcard, hsteady, hR,
    fun j b hb => ⟨hk j b hb, funext fun s => by simp [hb]⟩, hlt⟩

/-- The sheets beside the time and the pieces of the others lie in layers between levels just
above the heights of the sheets. -/
private lemma exists_layers {D : T.MorseData p} {V₀ V : Set (ℝ × ℝ)} {ε r : ℝ}
    {O : Type} [Fintype O] (level : O → ℝ) (hlevel : ∀ i, 2 * ε < |p.1 2 - level i|)
    (hgap : ∀ i j, i ≠ j → 2 * ε < |level i - level j|) (hV : V ⊆ V₀)
    (hgood : ∀ w ∈ V₀, |D.map w 2 - p.1 2| < ε ∧ D.point w ∈ T.carrier ∧
      T.HasNoVerticalTangent (D.point w))
    (hslice : ∀ᶠ τ in 𝓝 p.2, ∃ δ : O → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ y, (y, τ) ∈ T.carrier → (y 0, y 1) ∈ roundDisc (shadowPoint p) r →
        (∃ w ∈ V, D.point w = (y, τ)) ∨ ∃ i, y ∈ δ i '' Icc 0 1) ∧
      ∀ i, ContinuousOn (δ i) (Icc 0 1) ∧ InjOn (δ i) (Icc 0 1) ∧
      (∀ s ∈ ({0, 1} : Set ℝ),
        (δ i s 0 - (shadowPoint p).1) ^ 2 + (δ i s 1 - (shadowPoint p).2) ^ 2 = r ^ 2) ∧
      ((InjOn (fun s => (δ i s 0, δ i s 1)) (Icc 0 1) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (δ i s, τ)) ∨
        (StrictMonoOn (fun s => δ i s 2) (Icc 0 1) ∨ StrictAntiOn (fun s => δ i s 2) (Icc 0 1)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoLevelTangent (δ i s, τ)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (δ i s, τ) ∈ T.carrier ∧
        (δ i s 0, δ i s 1) ∈ roundDisc (shadowPoint p) r ∧
        |δ i s 2 - level i| < ε ∧ ¬ T.IsCriticalPoint (δ i s, τ))
    (hsheet : ∀ᶠ θ in 𝓝[>] (0 : ℝ), HasSheets D V₀ V r θ) :
    ∃ ℓ : Finset ℝ,
      (∀ᶠ τ in 𝓝 p.2, ∀ q ∈ T.carrier, q.2 = τ → shadowPoint q ∈ roundDisc (shadowPoint p) r →
        q.1 2 ∉ ℓ) ∧
      ∀ᶠ θ in 𝓝[>] (0 : ℝ),
        D.ρ = D.σ ∧ T.HasSeparateLayers (p.2 + D.σ * θ) (shadowPoint p) r 1 ℓ ∧
            T.HasSeparateLayers (p.2 - D.σ * θ) (shadowPoint p) r 0 ℓ ∨
          D.ρ ≠ D.σ ∧ T.HasPairLayers (shadowPoint p) r (p.2 - θ) (p.2 + θ) ℓ := by
  classical
  set ℓ : Finset ℝ := insert (p.1 2 + ε) (Finset.univ.image fun i => level i + ε)
  -- where the points over the disc are
  have hsheets : ∀ᶠ τ in 𝓝 p.2, ∀ y ∈ T.carrier, y.2 = τ →
      shadowPoint y ∈ roundDisc (shadowPoint p) r →
      (∃ w ∈ V, D.point w = y) ∨ ∃ i, |y.1 2 - level i| < ε := by
    filter_upwards [hslice] with τ ⟨δ, hcover, hδ⟩ y hy hyτ hd
    subst hyτ
    exact (hcover y.1 hy hd).imp_right fun ⟨i, s, hs, hsy⟩ => ⟨i, hsy ▸ ((hδ i).2.2.2.2 s hs).2.2.1⟩
  refine ⟨ℓ, ?_, ?_⟩
  · have hapart : ∀ {h l}, |h - l| < ε → (l = p.1 2 ∨ 2 * ε < |l - p.1 2|) →
        (∀ i, l = level i ∨ 2 * ε < |l - level i|) → h ∉ ℓ := fun {h l} hh hz hi hm => by
      have key : ∀ m, (l = m ∨ 2 * ε < |l - m|) → h ≠ m + ε := fun m hm' e => by
        have hh' := abs_lt.1 hh
        rcases hm' with rfl | g
        · linarith
        · rcases lt_abs.1 g with g | g <;> linarith
      rcases Finset.mem_insert.1 hm with e | e
      · exact key _ hz e
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 e
        exact key _ (hi i) rfl
    filter_upwards [hsheets] with τ hs y hy hyτ hd
    rcases hs y hy hyτ hd with ⟨w, hw, rfl⟩ | ⟨i, hi⟩
    · exact hapart (hgood w (hV hw)).1 (.inl rfl) fun j => .inr (hlevel j)
    · exact hapart hi (.inr (by rw [abs_sub_comm]; exact hlevel i)) fun j =>
        (eq_or_ne i j).imp (congrArg level) (hgap i j)
  have htime : ∀ c : ℝ, Tendsto (fun θ => p.2 + c * θ) (𝓝[>] (0 : ℝ)) (𝓝 p.2) := fun c =>
    (Continuous.tendsto' (by fun_prop) 0 p.2 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsheets
  filter_upwards [hsheet, (htime D.σ).eventually hslice, (htime (-D.σ)).eventually hslice,
    Ioo_mem_nhdsGT hη] with θ hθ ⟨δ, hcover, hδ⟩ hminus hθη
  rw [show p.2 + -D.σ * θ = p.2 - D.σ * θ by ring] at hminus
  obtain ⟨δ', hcover', hδ'⟩ := hminus
  rcases hθ with ⟨hρ, ⟨γ, hγ⟩, hγ'⟩ | ⟨hρ, v, hline, ⟨γ, hγ, hside⟩, γ', hγ', hcross⟩
  · obtain ⟨m, closed, f, η₁, -, hcard, hlist, -, -, hlt⟩ :=
      exists_layeredListing level hlevel hgap hgood hcover hδ hγ
    obtain ⟨m', closed', f', η₂, -, hcard', hlist', -, -, hlt'⟩ :=
      exists_layeredListing level hlevel hgap hgood hcover' hδ' hγ'
    refine .inl ⟨hρ, ⟨m, closed, η₁, by simpa using hcard, hlist,
      fun i j hij => (hlt i j hij).resolve_right ?_⟩,
      m', closed', η₂, by simpa using hcard', hlist',
      fun i j hij => (hlt' i j hij).resolve_right fun ⟨b, _⟩ => b.elim⟩
    rintro ⟨b, b', hb, hb'⟩
    exact hij.ne (f.injective (hb.trans hb'.symm))
  refine .inr ⟨hρ, LinkCobordism.layer ℓ (p.1 2), v, v (shadowPoint p),
    fun q hq hr hk => ?_, ?_⟩
  · rcases hball q.2 (by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [hq.2.2.1, hθη.2], by linarith [hq.2.2.2, hθη.2]⟩)
      q hq.1 rfl hq.2.1 with ⟨w, hw, rfl⟩ | ⟨i, hi⟩
    · exact hline w hw (abs_le.2 ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩) hr
    · exfalso
      have hi' := abs_lt.1 hi
      rcases lt_abs.1 (hlevel i) with g | g
      · exact (layer_lt_layer (y := level i + ε)
          (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
          (by linarith) (by linarith)).ne hk
      · exact (layer_lt_layer (y := p.1 2 + ε) (Finset.mem_insert_self _ _)
          (by linarith) (by linarith)).ne' hk
  have hI : ∀ {R : ℝ → ℝ}, R = id ∨ R = (fun s => 1 - s) →
      MapsTo R (Icc 0 1) (Icc 0 1) ∧ Injective R := fun {R} h => by
    rcases h with rfl | rfl
    exacts [⟨mapsTo_id _, injective_id⟩, ⟨fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      fun a b h => by simpa using h⟩]
  have hpair : ∀ {m} {f : Fin m ≃ Bool ⊕ O} {δ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
      {τ : ℝ} {R : Fin m → ℝ → ℝ} {γ : Bool → ℝ → EuclideanSpace ℝ (Fin 3)},
      T.IsSteadyListing τ (shadowPoint p) r ∅ δ →
      (∀ j b, f j = .inl b → LinkCobordism.layer ℓ (δ j 0 2) = LinkCobordism.layer ℓ (p.1 2) ∧
        δ j = fun s => γ b (R j s)) →
      (∀ j l, j < l → LinkCobordism.layer ℓ (δ j 0 2) < LinkCobordism.layer ℓ (δ l 0 2) ∨
        ∃ b b', f j = .inl b ∧ f l = .inl b') →
      T.IsPairListing τ (shadowPoint p) r ℓ (LinkCobordism.layer ℓ (p.1 2)) δ
        (f.symm (.inl true)) (f.symm (.inl false)) := fun {m f δ τ R γ} hsteady hk hlt =>
    ⟨hsteady, by simp, (hk _ _ (f.apply_symm_apply _)).1, (hk _ _ (f.apply_symm_apply _)).1,
      fun i j hij => (hlt i j hij).imp_right fun ⟨b, b', hb, hb'⟩ => by
        have hne : b ≠ b' := fun e => hij.ne (f.injective (hb.trans (e ▸ hb'.symm)))
        rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
        revert hne hb hb'
        cases b <;> cases b' <;> simp_all⟩
  obtain ⟨m, closed₁, f, η₁, R, hcard, hsteady, hR, hk, hlt⟩ :=
    exists_layeredListing level hlevel hgap hgood hcover hδ hγ
  obtain rfl := Finset.card_eq_zero.1 hcard
  obtain ⟨m', closed₂, f', η₂, R', hcard', hsteady', hR', hk', hlt'⟩ :=
    exists_layeredListing level hlevel hgap hgood hcover' hδ' hγ'
  obtain rfl := Finset.card_eq_zero.1 hcard'
  refine ⟨p.2 + D.σ * θ, p.2 - D.σ * θ, ?_, ⟨m, η₁, _, _, hpair hsteady hk hlt, fun s hs => ?_,
    fun s hs => ?_⟩, m', η₂, _, _, hpair hsteady' hk' hlt', fun i hi => ?_⟩
  · rcases D.sign_σ with h | h <;> rw [h]
    exacts [.inr ⟨by ring, by ring⟩, .inl ⟨by ring, by ring⟩]
  · rw [(hk _ _ (f.apply_symm_apply _)).2]
    exact (hside _ ((hI (hR _)).1 hs)).1
  · rw [(hk _ _ (f.apply_symm_apply _)).2]
    exact (hside _ ((hI (hR _)).1 hs)).2
  obtain ⟨b, hb⟩ : ∃ b, f' i = .inl b := by
    rcases hi with rfl | rfl <;> exact ⟨_, f'.apply_symm_apply _⟩
  rw [(hk' i b hb).2]
  obtain ⟨hmaps, hinj⟩ := hI (hR' i)
  refine ⟨fun s hs u hu h => hinj ((hγ'.joint b b _ (hmaps hs) _ (hmaps hu) h).2.2
    (Finset.notMem_empty b)), fun s hs => ?_, ?_⟩
  · obtain ⟨w, hw, hwτ, hwe, -⟩ := hγ'.point b _ (hmaps hs)
    exact (show ((γ' b (R' i s), p.2 - D.σ * θ) : SpaceTime) = D.point w from
      Prod.ext hwe hwτ.symm) ▸ (hgood w hw).2.2
  · rcases hR' i with h | h <;> simp only [h, id, sub_zero, sub_self]
    exacts [hcross b, by rw [mul_comm]; exact hcross b]

/-- About a saddle without vertical tangent vector there are the sheets beside its time. -/
private lemma exists_saddleSheets (D : T.MorseData p)
    (hv : T.HasNoVerticalTangent p) (hρ : D.ρ ≠ D.σ) {V₀ : Set (ℝ × ℝ)} (hV₀ : V₀ ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : ℝ × ℝ), V ⊆ V₀ ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ θ in 𝓝[>] (0 : ℝ), HasSheets D V₀ V r θ := by
  have hσ0 : D.σ ≠ 0 := by rcases D.sign_σ with a | a <;> simp [a]
  have hρ' : D.ρ = -D.σ := by
    rcases D.sign_σ with a | a <;> rcases D.sign_ρ with b | b <;> simp [a, b] at hρ ⊢
  have hproj := fun E : T.MorseData p => E.projection_ne_zero hv
  obtain ⟨ψ, hψ⟩ := D.exists_linearForm (hproj D)
  obtain ⟨Wl, hWl, hsign⟩ := D.exists_saddleLine hψ
  obtain ⟨W₁, hW₁, hW₁V, hs₁⟩ := D.exists_saddleSheet (hproj D) (inter_mem hV₀ hWl)
  have hswap : Continuous fun w : ℝ × ℝ => (w.2, w.1) := by fun_prop
  obtain ⟨W₂, hW₂, -, hs₂⟩ := D.swap.exists_saddleSheet (hproj D.swap)
    (V := (fun w => (w.2, w.1)) ⁻¹' (V₀ ∩ Wl))
    ((hswap.tendsto' 0 0 rfl).eventually (inter_mem hV₀ hWl))
  refine ⟨W₁ ∩ (fun w => (w.2, w.1)) ⁻¹' W₂,
    inter_mem hW₁ ((hswap.tendsto' 0 0 rfl).eventually hW₂), fun w hw => (hW₁V hw.1).1, ?_⟩
  filter_upwards [hs₁, hs₂, self_mem_nhdsWithin] with r hr₁ hr₂ (hr : 0 < r)
  filter_upwards [hr₁, hr₂, hsign r hr, self_mem_nhdsWithin] with θ h₁ h₂ hsgn' (hθ : 0 < θ)
  have htime' : ∀ w : ℝ × ℝ, |(D.point w).2 - p.2| = |w.1 ^ 2 - w.2 ^ 2| := fun w => by
    rw [show (D.point w).2 - p.2 = D.σ * (w.1 ^ 2 - w.2 ^ 2) by
      simp only [MorseData.point, hρ']; ring, abs_mul]
    rcases D.sign_σ with h | h <;> simp [h]
  obtain ⟨γ, hcov, hc, hpt, hrim, hjoint, c, hγc, hcsgn, -⟩ := h₁
  obtain ⟨γ', hcov', hc', hpt', hrim', hjoint', c', hγc', -, hends⟩ := h₂
  refine .inr ⟨hρ, ψ, fun w hw hwt hwr e => ?_, ⟨γ, ⟨fun w hw hwτ hd => ?_, hc,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => hrim i,
    fun i j s hs u hu h => ⟨(hjoint i j s hs u hu h).1,
      fun hi => absurd hi (Finset.notMem_empty i), fun _ => (hjoint i j s hs u hu h).2⟩,
    fun i s hs => ?_⟩, fun s hs => ?_⟩, γ', ⟨fun w hw hwτ hd => ?_, hc',
    fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => hrim' i,
    fun i j s hs u hu h => ⟨(hjoint' i j s hs u hu h).1,
      fun hi => absurd hi (Finset.notMem_empty i), fun _ => (hjoint' i j s hs u hu h).2⟩,
    fun i s hs => ?_⟩, fun b => ?_⟩
  · have h := hsgn' w (hW₁V hw.1).2 (.inl ⟨htime' w ▸ hwt, hwr⟩)
    simp [e] at h
  · refine mem_iUnion.1 (hcov w hw.1 ?_ hd)
    simp only [MorseData.point, hρ'] at hwτ
    exact mul_left_cancel₀ hσ0 (by linarith)
  · obtain ⟨w, hw, hq, he, hd⟩ := hpt i s hs
    exact ⟨w, hw.1, by simp only [MorseData.point, hρ']; rw [← hq]; ring, he, hd⟩
  · obtain ⟨he₁, hm₁, hq₁⟩ := hγc true s hs
    obtain ⟨he₂, hm₂, hq₂⟩ := hγc false s hs
    rw [he₁, he₂]
    exact ⟨sub_pos.1 (pos_of_mul_pos_right (hsgn' _ hm₁.2 (.inr hq₁)) (hcsgn s s).2.le),
      sub_neg.1 (neg_of_mul_pos_right (hsgn' _ hm₂.2 (.inr hq₂)) (hcsgn s s).1.le)⟩
  · have hd' : shadowPoint (D.swap.point (w.2, w.1)) ∈ roundDisc (shadowPoint p) r := hd
    refine mem_iUnion.1 (hcov' (w.2, w.1) hw.2 ?_ hd')
    simp only [MorseData.point, hρ'] at hwτ
    exact mul_left_cancel₀ hσ0 (by linarith)
  · obtain ⟨w, hw, hq, he, hd⟩ := hpt' i s hs
    refine ⟨(w.2, w.1), hw.1, ?_, he, hd⟩
    simp only [MorseData.point, hρ']
    rw [← hq]; ring
  · -- at the rim the form has the sign of the first coordinate
    have key : ∀ s ∈ ({0, 1} : Set ℝ),
        0 < (c' b s).2 * (ψ (γ' b s 0, γ' b s 1) - ψ (shadowPoint p)) := fun s hs => by
      obtain ⟨he, hm, hq⟩ := hγc' b s
        (by rcases hs with rfl | rfl <;> constructor <;> norm_num)
      have hdist : distSq (shadowPoint p) (D.map ((c' b s).2, (c' b s).1)) = r ^ 2 := by
        have h := hrim' b s hs
        rw [he] at h
        exact h
      rw [he]
      exact hsgn' _ hm.2 (.inl ⟨le_of_eq (by
        rw [abs_sub_comm, hq, abs_of_pos hθ]), hdist⟩)
    exact mul_neg_of_neg_of_pos (neg_of_mul_pos_right (key 0 (.inl rfl)) (hends b).1.le)
      (pos_of_mul_pos_right (key 1 (.inr rfl)) (hends b).2.le)

/-- A non-degenerate critical point of a nice surface without vertical tangent vector has
arbitrarily small layered Morse windows. -/
theorem exists_isLayeredWindow (hT : T.IsNice) (hp : T.IsNondegenerateCriticalPoint p)
    (hv : T.HasNoVerticalTangent p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r a b : ℝ, r < δ ∧ p.2 - δ < a ∧ a < p.2 ∧ p.2 < b ∧ b < p.2 + δ ∧
      T.IsLayeredWindow (shadowPoint p) r a b := by
  classical
  set x := shadowPoint p with hx
  set t := p.2 with htdef
  have ht : t ∈ Ioo (0 : ℝ) 1 := hp.2.1
  obtain ⟨D⟩ := T.nonempty_morseData hp
  obtain ⟨ε, hε, V₀, hV₀, hVinj, hVgood, O, hOfin, hfib, hpO, hO, hOgap⟩ :=
    exists_neighbourhoods hT hp.1 ht hv D
  have := hOfin.fintype
  obtain ⟨Uo, Bo, hUo, hBo, hBocov, hpieces⟩ := T.exists_regularSheets (O := O) Subtype.val
    (fun i => hfib ▸ mem_insert_of_mem p i.2) (fun i => (hO i i.2).1) hT.cusp hε
  have hσ0 : D.σ ≠ 0 := by rcases D.sign_σ with a | a <;> simp [a]
  -- the window, from coordinates `V` about the point, branches and sheets beside its time
  suffices h : ∃ V ∈ 𝓝 (0 : ℝ × ℝ), V ⊆ V₀ ∧ ∃ (κ : Type) (_ : Fintype κ) (B : κ → T.Branch x t),
      (∀ w ∈ V, D.σ * w.1 ^ 2 + D.ρ * w.2 ^ 2 = 0 → w ≠ 0 →
        ∃ i, ∃ s ∈ Icc (-(B i).width) (B i).width, (B i).curve s = D.map w) ∧
      (∀ i, ∀ s ∈ Icc (-(B i).width) (B i).width, ∃ w ∈ V₀, (B i).curve s = D.map w) ∧
      (∀ i j, ∀ s ∈ Icc (-(B i).width) (B i).width, ∀ u ∈ Icc (-(B j).width) (B j).width,
        (B i).curve s = (B j).curve u → i = j ∨ s = 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ θ in 𝓝[>] (0 : ℝ), HasSheets D V₀ V r θ by
    obtain ⟨V, hV, hVV, κ, _, B, hBcov, hBV, hBdisj, hsheet⟩ := h
    set Up : Set SpaceTime := {y | y ∈ T.carrier → ∃ w ∈ V, D.point w = y}
    have hUp : Up ∈ 𝓝 p := eventually_nhdsWithin_iff.1 (D.cover V hV)
    let U : T.fibre x t → Set SpaceTime := fun q =>
      if h : (q : SpaceTime) ∈ O then Uo ⟨q, h⟩ else Up
    have hU : ∀ q, U q ∈ 𝓝 q.1 := fun q => by
      by_cases h : (q : SpaceTime) ∈ O
      · simp only [U, dif_pos h]; exact hUo ⟨q, h⟩
      · simp only [U, dif_neg h]
        have hqf : (q : SpaceTime) ∈ insert p O := hfib ▸ q.2
        rw [(mem_insert_iff.1 hqf).resolve_right h]
        exact hUp
    have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 t, ∀ y ∈ T.carrier, y.2 = τ →
        shadowPoint y ∈ roundDisc x r → (∃ w ∈ V, D.point w = y) ∨ ∃ i, y ∈ Uo i := by
      filter_upwards [T.eventually_near_fibre U hU] with r hr
      filter_upwards [hr] with τ hτ y hy hyτ hd
      obtain ⟨q, hq⟩ := hτ y hy hyτ hd
      by_cases h : (q : SpaceTime) ∈ O
      · exact .inr ⟨⟨q, h⟩, by simpa only [U, dif_pos h] using hq⟩
      · exact .inl ((show y ∈ Up by simpa only [U, dif_neg h] using hq) hy)
    have hclean := T.frequently_rim_clean hT.contact (Sum.elim B Bo) ?_ ?_
    rotate_left
    · filter_upwards [hnear, self_mem_nhdsWithin] with r hr (hr0 : 0 < r) y hy hyt hrim
      rcases hr.self_of_nhds y hy hyt (le_of_eq hrim) with ⟨w, hw, rfl⟩ | ⟨i, hi⟩
      · obtain ⟨i, hi⟩ := hBcov w hw (by simp only [MorseData.point] at hyt; linarith) fun h => by
          rw [h, D.point_zero, hx] at hrim
          simp [shadowPoint] at hrim
          exact hr0.ne' (pow_eq_zero_iff two_ne_zero |>.1 hrim.symm)
        exact ⟨.inl i, hi⟩
      · exact ⟨.inr i, hBocov i y hi hy hyt⟩
    · rintro (i | i) (j | j) s hs u hu h
      · exact (hBdisj i j s hs u hu h).imp (congrArg Sum.inl) id
      · obtain ⟨w, hw, hwe⟩ := hBV i s hs
        have h₁ := abs_lt.1 (hVgood w hw).1
        have h₂ := abs_lt.1 (hBo j u hu)
        simp only [Sum.elim_inl, Sum.elim_inr, hwe] at h
        rw [← h] at h₂
        rcases lt_abs.1 (hO j j.2).2 with g | g <;> linarith
      · obtain ⟨w, hw, hwe⟩ := hBV j u hu
        have h₁ := abs_lt.1 (hVgood w hw).1
        have h₂ := abs_lt.1 (hBo i s hs)
        simp only [Sum.elim_inl, Sum.elim_inr, hwe] at h
        rw [h] at h₂
        rcases lt_abs.1 (hO i i.2).2 with g | g <;> linarith
      · refine .inl (congrArg Sum.inr (by_contra fun hne => ?_))
        have h₁ := abs_lt.1 (hBo i s hs)
        have h₂ := abs_lt.1 (hBo j u hu)
        simp only [Sum.elim_inr] at h
        rw [h] at h₁
        rcases lt_abs.1 (hOgap i i.2 j j.2 fun e => hne (Subtype.ext e)) with g | g <;> linarith
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)] at hpieces
    refine D.exists_isLayeredWindow_of_steady hp hδ ((hclean.and_eventually
      (hnear.and (hpieces.and hsheet))).mono fun r ⟨hclean, hnear, hpieces, hsheet⟩ =>
        ⟨?_, exists_layers (fun i : O => i.1.1 2) (fun i => (hO i i.2).2)
          (fun i j hij => hOgap i i.2 j j.2 fun e => hij (Subtype.ext e)) hVV
          (fun w hw => ⟨(hVgood w hw).1, (hVgood w hw).2.1, (hVgood w hw).2.2.2⟩) ?_ hsheet⟩)
    · filter_upwards [hclean, hnear, hpieces] with τ hcl hn ⟨γ, hγcov, hγ⟩
      refine ⟨hcl.1, hcl.2, fun y hy hyτ hd hc => ?_⟩
      rcases hn y hy hyτ hd with ⟨w, hw, rfl⟩ | ⟨i, hi⟩
      · by_cases hw0 : w = 0
        · rw [hw0, D.point_zero]
        · exact absurd hc ((hVgood w (hVV hw)).2.2.1 hw0)
      · subst hyτ
        obtain ⟨s, hs, hsy⟩ := hγcov i y.1 hy hi hd
        exact absurd hc (by
          have := ((hγ i).2.2.2.2 s hs).2.2.2
          rwa [hsy] at this)
    · filter_upwards [hnear, hpieces] with τ hn ⟨γ, hγcov, hγ⟩
      exact ⟨γ, fun y hy hd => (hn (y, τ) hy rfl hd).imp_right
        fun ⟨i, hi⟩ => ⟨i, hγcov i y hy hi hd⟩, hγ⟩
  have hproj := fun E : T.MorseData p => E.projection_ne_zero hv
  by_cases hρ : D.ρ = D.σ
  · -- an extremum
    have hquad : ∀ w : ℝ × ℝ, (D.point w).2 = t + D.σ * (w.1 ^ 2 + w.2 ^ 2) := fun w => by
      simp only [MorseData.point, hρ, htdef]; ring
    have hz : ∀ w : ℝ × ℝ, D.σ * w.1 ^ 2 + D.ρ * w.2 ^ 2 = 0 → w = 0 := fun w hw => by
      rw [hρ, ← mul_add] at hw
      have := (mul_eq_zero.1 hw).resolve_left hσ0
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg w.2]))
        (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg w.1]))
    refine ⟨V₀, hV₀, subset_rfl, PEmpty, inferInstance, PEmpty.elim,
      fun w _ hw hne => absurd (hz w hw) hne, fun i => i.elim, fun i => i.elim, ?_⟩
    filter_upwards [D.eventually_extremumSheet (hproj D) hV₀] with r hr
    filter_upwards [hr, self_mem_nhdsWithin] with θ ⟨γ, hcov, hc, hpt, h01, hinj⟩ (hθ : 0 < θ)
    refine .inl ⟨hρ, ⟨γ, fun w hw hwτ _ => ?_, fun _ => hc, fun _ _ => h01,
      fun i hi => absurd (Finset.mem_univ i) hi,
      fun i j s _ u _ h => ⟨rfl, fun _ hs hu => hinj hs hu h,
        fun hi => absurd (Finset.mem_univ i) hi⟩, fun i s hs => ?_⟩,
      fun w hw hwτ _ => ?_, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim⟩
    · rw [hquad] at hwτ
      exact ⟨(), hcov w (mul_left_cancel₀ hσ0 (by linarith))⟩
    · obtain ⟨w, hw, hq, he, hd⟩ := hpt s hs
      exact ⟨w, hw, by rw [hquad, hq], he, hd⟩
    · exfalso
      rw [hquad] at hwτ
      have : w.1 ^ 2 + w.2 ^ 2 = -θ := mul_left_cancel₀ hσ0 (by linarith)
      nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  · -- a saddle
    have hρ' : D.ρ = -D.σ := by
      rcases D.sign_σ with a | a <;> rcases D.sign_ρ with b | b <;>
        simp [a, b] at hρ ⊢
    obtain ⟨B, W, hW, hBcov, hBV, hBdisj⟩ := D.exists_saddleBranches hρ'
      (fun e _ h => by simpa using hproj D (e, 1) h) hV₀
      fun a ha b hb h => hVinj ha hb (by simp only [h])
    obtain ⟨V, hV, hVV, hsheets⟩ := exists_saddleSheets D hv hρ hV₀
    exact ⟨V ∩ W, inter_mem hV hW, fun w hw => hVV hw.1, Bool, inferInstance, B,
      fun w hw hq _ => hBcov w hw.2 hq, hBV, hBdisj,
      hsheets.mono fun r hr => hr.mono fun θ hθ => hθ.mono inter_subset_left⟩

end Canon.LinkCobordism
