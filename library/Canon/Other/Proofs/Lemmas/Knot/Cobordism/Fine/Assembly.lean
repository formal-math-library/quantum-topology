import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Agreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices

/-!
# A movie from event moves

If each of the finitely many singular times of a surface has an event move then an isotopy fixed
near the ends, made of isotopies in small windows about these times, carries the surface to one
with a movie between two times near the ends, outside which all pictures are in general position.

## Main results

* `LinkCobordism.IsIsotopicRelCollars.isCollared`;
* `LinkCobordism.HasMovieInside`, `LinkCobordism.HasMovieInside.nonempty_movie`;
* `LinkCobordism.exists_movie_of_hasEventMove`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

open LinkHomology

namespace LinkCobordism

variable {L₀ L₁ : Link}

/-- An isotopy fixed near the ends keeps collars. -/
theorem IsIsotopicRelCollars.isCollared {S S' : LinkCobordism L₀ L₁}
    (h : S.IsIsotopicRelCollars S') (hS : S.IsCollared) : S'.IsCollared := by
  obtain ⟨F, -, -, -, ⟨ε, hε, hfix⟩, himg, -⟩ := h
  obtain ⟨δ, hδ, hcol⟩ := hS
  obtain ⟨η, hη, hηε, hηδ⟩ : ∃ η > 0, η < ε ∧ η ≤ δ :=
    ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, (min_le_left _ _).trans_lt (half_lt_self hε),
      min_le_right _ _⟩
  refine ⟨η, hη, fun x t => ?_⟩
  have key : t ∉ Icc ε (1 - ε) → ((x, t) ∈ S'.carrier ↔ (x, t) ∈ S.carrier) := fun ht => by
    rw [← himg, mem_image_equiv, (F 1).symm_apply_eq.2 (hfix 1 (x, t) ht).symm]
  exact ⟨fun ht => (key fun h => by linarith [h.1, ht.2]).trans
      ((hcol x t).1 ⟨ht.1, ht.2.trans hηδ⟩),
    fun ht => (key fun h => by linarith [h.2, ht.1]).trans
      ((hcol x t).2 ⟨by linarith [ht.1], ht.2⟩)⟩

private theorem fderiv_eq_self_of_notMem {a b : ℝ} {e : SpaceTime → SpaceTime}
    (he : Differentiable ℝ e) (h : ∀ p : SpaceTime, p.2 ∉ Ioo a b → e p = p) {p : SpaceTime}
    (hp : p.2 ∉ Ioo a b) (u : SpaceTime) : fderiv ℝ e p u = u := by
  let A : Set SpaceTime := Prod.snd ⁻¹' if p.2 ≤ a then Iic a else Ici b
  have hA : p ∈ A ∧ ∀ q ∈ A, q.2 ∉ Ioo a b := by
    simp only [A, mem_preimage]
    split_ifs with hle
    · exact ⟨hle, fun q hq hq' => hq'.1.not_ge hq⟩
    · exact ⟨not_lt.1 fun hlt => hp ⟨not_le.1 hle, hlt⟩, fun q hq hq' => hq'.2.not_ge hq⟩
  have hu : UniqueDiffWithinAt ℝ A p := by
    refine uniqueDiffWithinAt_convex ?_ ?_ (subset_closure hA.1)
    · simp only [A]
      split_ifs
      exacts [(convex_Iic a).linear_preimage (LinearMap.snd ℝ _ ℝ),
        (convex_Ici b).linear_preimage (LinearMap.snd ℝ _ ℝ)]
    · simp only [A]
      rw [← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd]
      split_ifs
      exacts [⟨(0, a - 1), by simp⟩, ⟨(0, b + 1), by simp⟩]
  have h₁ := (he p).hasFDerivAt.hasFDerivWithinAt (s := A)
  have h₂ : HasFDerivWithinAt e (ContinuousLinearMap.id ℝ SpaceTime) A p :=
    (hasFDerivWithinAt_id p A).congr (fun q hq => h q (hA.2 q hq)) (h p hp)
  rw [hu.eq h₁ h₂, ContinuousLinearMap.id_apply]

namespace IsWindowIsotopy

variable {a b : ℝ} {F : ℝ → SpaceTime ≃ SpaceTime} (hF : IsWindowIsotopy a b F)
include hF

theorem symm_apply_of_notMem {p : SpaceTime} (hp : p.2 ∉ Ioo a b) (s : ℝ) :
    (F s).symm p = p :=
  (F s).symm_apply_eq.2 (hF.eq_self s p hp).symm

theorem snd_symm_eq (s : ℝ) (p : SpaceTime) : ((F s).symm p).2 = p.2 := by
  conv_rhs => rw [← (F s).apply_symm_apply p, hF.snd_eq]

/-- A window isotopy inside the open slab carries a cobordism to one isotopic to it, with the same
frames outside the window, and to cobordisms that agree where the given ones agree. -/
theorem exists_map (ha : 0 < a) (hb : b < 1) :
    ∃ Φ : LinkCobordism L₀ L₁ → LinkCobordism L₀ L₁, ∀ T : LinkCobordism L₀ L₁,
      (Φ T).carrier = F 1 '' T.carrier ∧
      (∀ p u v, T.IsPositiveFrame p u v →
        (Φ T).IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u) (fderiv ℝ (F 1) p v)) ∧
      T.IsIsotopicRelCollars (Φ T) ∧
      (∀ p u v, p.2 ∉ Ioo a b → ((Φ T).IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v)) ∧
      ∀ (T' : LinkCobordism L₀ L₁) (I : Set ℝ),
        (∀ p u v, p.2 ∈ I → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) →
          ∀ p u v, p.2 ∈ I → ((Φ T).IsPositiveFrame p u v ↔ (Φ T').IsPositiveFrame p u v) := by
  have he := contDiff_apply_one hF.contDiff
  have he' := contDiff_symm_apply_one hF.contDiff_symm
  have hend : ∀ x, F 1 (x, 0) = (x, 0) ∧ F 1 (x, 1) = (x, 1) := fun x =>
    ⟨hF.eq_self 1 _ fun h => by linarith [h.1, show ((x, (0 : ℝ)) : SpaceTime).2 = 0 from rfl],
      hF.eq_self 1 _ fun h => by linarith [h.2, show ((x, (1 : ℝ)) : SpaceTime).2 = 1 from rfl]⟩
  have hslab : ∀ p, (F 1 p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun p => by
    rw [hF.snd_eq]
  refine ⟨fun T => T.map (F 1) he he' hend hslab, fun T => ?_⟩
  have hpos : ∀ p u v, T.IsPositiveFrame p u v →
      (T.map (F 1) he he' hend hslab).IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u)
        (fderiv ℝ (F 1) p v) := fun p u v h => by
    simpa [map, pushforward, EndFixed.fderiv_symm_fderiv (he.differentiable (by simp))
      (he'.differentiable (by simp))] using h
  refine ⟨rfl, hpos, ⟨F, hF.contDiff, hF.contDiff_symm, hF.map_zero, ⟨min a (1 - b),
    lt_min ha (by linarith), fun s p hp => hF.eq_self s p fun h => hp
      ⟨(min_le_left _ _).trans h.1.le, by linarith [min_le_right a (1 - b), h.2]⟩⟩, rfl, hpos⟩,
    fun p u v hp => ?_, fun T' I h p u v hp => h _ _ _ (by rwa [hF.snd_symm_eq])⟩
  have hd := fun w => fderiv_eq_self_of_notMem (he'.differentiable (by simp))
    (fun q hq => hF.symm_apply_of_notMem hq 1) hp w
  simp [map, pushforward, hF.symm_apply_of_notMem hp, hd]

end IsWindowIsotopy

variable {T : LinkCobordism L₀ L₁}

/-- During an interval at each end all pictures of the surface are in general position, and in
between it has a movie. -/
def HasMovieInside (T : LinkCobordism L₀ L₁) : Prop :=
  ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ T.MovieBetween a b ∧
    (∀ τ ∈ Icc 0 a, T.IsGenericOver τ univ) ∧ ∀ τ ∈ Icc b 1, T.IsGenericOver τ univ

/-- A surface with a movie inside has one between any drawings of the ends. -/
theorem HasMovieInside.nonempty_movie (h : T.HasMovieInside) {D D' : LinkDiagram}
    (V : D.Drawing L₀) (V' : D'.Drawing L₁) : Nonempty (Movie T 0 V 1 V') := by
  obtain ⟨a, b, ha, hab, hb, hm, hga, hgb⟩ := h
  obtain ⟨E, L, hL, ⟨W⟩⟩ := T.exists_drawing_of_isGenericOver ⟨ha.le, by linarith⟩
    (hga a (right_mem_Icc.2 ha.le))
  obtain ⟨E', L', hL', ⟨W'⟩⟩ := T.exists_drawing_of_isGenericOver ⟨by linarith, hb.le⟩
    (hgb b (left_mem_Icc.2 hb.le))
  exact (((MovieBetween.of_isGenericOver ha (Icc_subset_Icc_right (by linarith)) hga).trans
    hm W hL).trans (.of_isGenericOver hb (Icc_subset_Icc_left (by linarith)) hgb) W' hL')
      _ _ V _ _ V' T.slice_zero T.slice_one

/-- A surface with ends in general position, finitely many singular times and an event move at
each of them is isotopic, by an isotopy fixed near the ends, to one with a movie inside. -/
theorem exists_movie_of_hasEventMove (h₀ : T.IsGenericOver 0 univ) (h₁ : T.IsGenericOver 1 univ)
    (hfin : {t ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver t univ}.Finite)
    (hev : ∀ t ∈ Icc (0 : ℝ) 1, ¬ T.IsGenericOver t univ → T.HasEventMove t) :
    ∃ T' : LinkCobordism L₀ L₁, T.IsIsotopicRelCollars T' ∧ T'.HasMovieInside := by
  suffices main : ∀ s : Finset ℝ, ∀ c ∈ Ioc (0 : ℝ) 1, T.IsGenericOver c univ →
      (∀ τ ∈ Icc 0 c, ¬ T.IsGenericOver τ univ → τ ∈ s) →
      ∃ T' : LinkCobordism L₀ L₁, T.IsIsotopicRelCollars T' ∧
        (∀ p u v, p.2 ∈ Icc c 1 → (T'.IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v)) ∧
        ∃ a b, 0 < a ∧ a < b ∧ b < c ∧ T'.MovieBetween a b ∧
          (∀ τ ∈ Icc 0 a, T'.IsGenericOver τ univ) ∧ ∀ τ ∈ Icc b c, T'.IsGenericOver τ univ by
    obtain ⟨T', hiso, -, hin⟩ := main hfin.toFinset 1 (right_mem_Ioc.2 one_pos)
      h₁ fun τ hτ hg => hfin.mem_toFinset.2 ⟨hτ, hg⟩
    exact ⟨T', hiso, hin⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro c hc _ hs
    have hg : ∀ τ ∈ Icc 0 c, T.IsGenericOver τ univ := fun τ hτ =>
      by_contra fun hg => Finset.notMem_empty τ (hs τ hτ hg)
    have hc' := hc.1
    refine ⟨T, .refl T, fun _ _ _ _ => Iff.rfl, c / 3, 2 * c / 3, by linarith, by linarith,
      by linarith, .of_isGenericOver (by linarith) (Icc_subset_Icc (by linarith)
        (by linarith [hc.2])) fun τ hτ => hg τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      fun τ hτ => hg τ ⟨hτ.1, by linarith [hτ.2]⟩, fun τ hτ => hg τ ⟨by linarith [hτ.1], hτ.2⟩⟩
  | insert t s hlt ih =>
    intro c hc hgc hs
    by_cases ht : t ∈ Icc 0 c ∧ ¬ T.IsGenericOver t univ
    swap
    · exact ih c hc hgc fun τ hτ hg =>
        (Finset.mem_insert.1 (hs τ hτ hg)).resolve_left fun e => ht (e ▸ ⟨hτ, hg⟩)
    obtain ⟨htc, htg⟩ := ht
    have ht0 : 0 < t := lt_of_le_of_ne htc.1 fun e => htg (e ▸ h₀)
    have htlt : t < c := lt_of_le_of_ne htc.2 fun e => htg (e ▸ hgc)
    obtain ⟨ε, hε, hεt, hεc, hεs⟩ : ∃ ε, 0 < ε ∧ ε < t ∧ ε < c - t ∧ ∀ x ∈ s, ε < t - x :=
      ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
        (((eventually_lt_nhds ht0).and
        ((eventually_lt_nhds (sub_pos.2 htlt)).and ((eventually_all_finset s).2 fun x hx =>
          eventually_lt_nhds (sub_pos.2 (hlt x hx))))).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨a, b, F, hta, hat, htb, hbt, hF, hmove⟩ := hev t ⟨htc.1, htc.2.trans hc.2⟩ htg ε hε
    have ha : 0 < a := by linarith
    have hbc : b < c := by linarith
    have hb : b < 1 := hbc.trans_le hc.2
    have hgen : ∀ τ, τ ∈ Icc 0 c → τ ∈ Ioo (t - ε) t ∨ t < τ → T.IsGenericOver τ univ := by
      intro τ hτ hτt
      by_contra hg
      rcases Finset.mem_insert.1 (hs τ hτ hg) with rfl | hx
      · exact hτt.elim (fun h => h.2.false) fun h => h.false
      · have := hεs τ hx
        rcases hτt with ⟨h, -⟩ | h <;> linarith [hlt τ hx]
    have hga := hgen a ⟨ha.le, by linarith⟩ (.inl ⟨hta, hat⟩)
    have hgb := hgen b ⟨by linarith, hbc.le⟩ (.inr htb)
    obtain ⟨T₁, hiso, hagree, a₁, b₁, ha₁, hab₁, hb₁, hmov, hga₁, hgb₁⟩ :=
      ih a ⟨ha, by linarith⟩ hga fun τ hτ hg =>
        (Finset.mem_insert.1 (hs τ ⟨hτ.1, by linarith [hτ.2]⟩ hg)).resolve_left fun e => by
          linarith [hτ.2, e.le, e.ge]
    obtain ⟨Φ, hΦ⟩ := hF.exists_map (L₀ := L₀) (L₁ := L₁) ha hb
    obtain ⟨himg, hfr, -, hout, htr⟩ := hΦ T
    obtain ⟨-, -, hiso₁, hout₁, -⟩ := hΦ T₁
    have hlater : ∀ p u v, p.2 ∈ Icc b 1 →
        ((Φ T₁).IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v) := fun p u v hp =>
      (hout₁ p u v fun h => h.2.not_ge hp.1).trans
        (hagree p u v ⟨by linarith [hp.1], hp.2⟩)
    have hwin : (Φ T₁).MovieBetween a b := (hmove (Φ T) himg hfr).congr (by linarith)
      (htr T₁ (Icc a b) fun p u v hp => (hagree p u v ⟨hp.1, hp.2.trans hb.le⟩).symm)
    have hkeep : ∀ p u v, p.2 ∈ Icc 0 a →
        (T₁.IsPositiveFrame p u v ↔ (Φ T₁).IsPositiveFrame p u v) := fun p u v hp =>
      (hout₁ p u v fun h => h.1.not_ge hp.2).symm
    have hstill : ∀ τ ∈ Icc 0 a, T₁.IsGenericOver τ univ → (Φ T₁).IsGenericOver τ univ :=
      fun τ hτ hg => by
        obtain ⟨D, L, hL, ⟨W⟩⟩ := T₁.exists_drawing_of_isGenericOver
          ⟨hτ.1, by linarith [hτ.2]⟩ hg
        exact ((isSliceAt_congr hkeep hτ).1 hL).isGenericOver_of_drawing W
    refine ⟨Φ T₁, hiso.trans hiso₁,
      fun p u v hp => hlater p u v ⟨hbc.le.trans hp.1, hp.2⟩,
      a₁, b, ha₁, by linarith, hbc, ?_, ?_, ?_⟩
    rotate_left
    · exact fun τ hτ => hstill τ ⟨hτ.1, by linarith [hτ.2]⟩ (hga₁ τ hτ)
    · intro τ hτ
      obtain ⟨D, L, hL, ⟨W⟩⟩ := T.exists_drawing_of_isGenericOver
        ⟨by linarith [hτ.1], hτ.2.trans hc.2⟩ (hgen τ ⟨by linarith [hτ.1], hτ.2⟩
          (.inr (by linarith [hτ.1])))
      exact ((isSliceAt_congr (fun p u v hp => (hlater p u v hp).symm)
        ⟨hτ.1, hτ.2.trans hc.2⟩).1 hL).isGenericOver_of_drawing W
    have hbefore : (Φ T₁).MovieBetween a₁ a := by
      obtain ⟨D, L, hL, ⟨W⟩⟩ := T₁.exists_drawing_of_isGenericOver ⟨by linarith, by linarith⟩
        (hgb₁ b₁ (left_mem_Icc.2 hb₁.le))
      refine (hmov.trans (.of_isGenericOver hb₁
        (Icc_subset_Icc (by linarith) (by linarith)) hgb₁) W hL).congr (by linarith)
        fun p u v hp => hkeep p u v ⟨by linarith [hp.1], hp.2⟩
    obtain ⟨D, L, hL, ⟨W⟩⟩ := T.exists_drawing_of_isGenericOver ⟨ha.le, by linarith⟩ hga
    have hLa : (Φ T₁).IsSliceAt a L := by
      refine (isSliceAt_congr (a := a) (b := a) (T' := Φ T₁) (fun p u v hp => ?_)
        (left_mem_Icc.2 le_rfl)).1 hL
      exact ((hout₁ p u v fun h => h.1.not_ge hp.2).trans
        (hagree p u v ⟨hp.1, by linarith [hp.2]⟩)).symm
    exact hbefore.trans hwin W hLa

end LinkCobordism

end Canon
