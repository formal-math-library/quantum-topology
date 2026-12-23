import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.DoubledTracks
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CableAlgebra

/-!
# The tracks of cabled obstacles

Cabled obstacles are parallels: whatever the positions, a word with obstacles cabled one after
the other has the tracks of close parallels of any tracks homotopic to those of the word. How
close depends on these tracks alone.

## Main results

* `Canon.PlaneMotion.exists_isCabling_homotopic`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.PlaneMotion

open BraidGroup SlicedTangle
open BraidWord (Layer)

variable {n M : ℕ} {obst : Finset (Fin n)} {w : BraidWord n} {π : Fin M → Fin n} {g : BraidWord M}

/-- The new layout is the old one behind the doubling. -/
private lemma comp_predAbove {K : ℕ} {π : Fin (K + 1) → Fin n} {π' : Fin (K + 2) → Fin n}
    {p : Fin (K + 1)} (h₁ : ∀ m, π' (p.succ.succAbove m) = π m) (h₂ : π' p.succ = π p) :
    π' = π ∘ p.predAbove := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove p.succ m with rfl | ⟨j, rfl⟩
  · rw [Function.comp_apply, Fin.predAbove_succ_self, h₂]
  · rw [Function.comp_apply, predAbove_succ_succAbove, h₁]

/-- A layout reached by doubling is in order. -/
theorem monotone_of_isCabling (hg : IsCabling obst w π g) : Monotone π := by
  induction hg with
  | refl => exact monotone_id
  | double p h _ _ _ h₁ h₂ ih =>
    rw [comp_predAbove h₁ h₂]
    exact ih.comp (Fin.predAbove_right_monotone p)

/-- A positive lower bound of finitely many positive numbers. -/
private lemma exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- An increasing coordinate keeps apart points `c` apart. -/
private lemma exists_gap {L c : ℝ} {R : ℝ → ℝ} (hR : Continuous R)
    (hm : StrictMonoOn R (Icc 0 L)) (hc : 0 < c) :
    ∃ δ > 0, ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, u + c ≤ v → R u + δ < R v := by
  have hK : IsCompact ((Icc 0 L ×ˢ Icc 0 L) ∩ {x : ℝ × ℝ | x.1 + c ≤ x.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd)
  rcases ((Icc 0 L ×ˢ Icc 0 L) ∩ {x : ℝ × ℝ | x.1 + c ≤ x.2}).eq_empty_or_nonempty with hE | hE
  · exact ⟨1, one_pos, fun u hu v hv huv =>
      (eq_empty_iff_forall_notMem.1 hE (u, v) ⟨⟨hu, hv⟩, huv⟩).elim⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hE
    (((hR.comp continuous_snd).sub (hR.comp continuous_fst)).continuousOn)
  have hpos : 0 < R x.2 - R x.1 := by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hx
    have h₃ : x.1 + c ≤ x.2 := h₃
    exact sub_pos.2 (hm h₁ h₂ (by linarith))
  refine ⟨(R x.2 - R x.1) / 2, half_pos hpos, fun u hu v hv huv => ?_⟩
  have : R x.2 - R x.1 ≤ R v - R u := hmin (show (u, v) ∈ _ from ⟨⟨hu, hv⟩, huv⟩)
  linarith

/-- Parallels for a wide coordinate are parallels for close shifts. -/
private lemma isParallel_restrict {o : Fin M → ℝ} {F : ℝ → ℝ} {η : ℝ} (h : IsParallel π 1 o F)
    (hη : η ≤ 1) (hmem : ∀ m, o m ∈ Ico 0 η) : IsParallel π η o F :=
  have hD : Icc (0 : ℝ) (n + 1 + η) ⊆ Icc 0 (n + 1 + 1) := Icc_subset_Icc_right (by linarith)
  { mem := hmem
    lt := h.lt
    contDiff := h.contDiff
    strictMonoOn := h.strictMonoOn.mono hD
    mapsTo := h.mapsTo.mono_left hD
    apply := h.apply }

/-- Cabled obstacles of a pure word are its parallels. -/
private theorem homotopic_of_isCabling
    (hw : IsTracks (rect n) (slots n) (layerTracks (Layer.ofWord w)))
    (hg : IsCabling obst w π g) : ∀ {o : Fin M → ℝ} {F : ℝ → ℝ}, IsParallel π 1 o F →
      Homotopic (rect M) (slots M) (layerTracks (Layer.ofWord g))
        (parallelTracks π o F (layerTracks (Layer.ofWord w))) := by
  have hap := (isTracks_layerTracks_ofWord (toPerm_eq_one_of_isTracks hw)).2
  induction hg with
  | refl =>
    intro o F hF
    have ho' : ∀ m : Fin n, (fun _ => (0 : ℝ)) m ∈ Ico (0 : ℝ) 1 := fun _ => ⟨le_rfl, one_pos⟩
    obtain ⟨F', hF'⟩ : ∃ F', IsParallel (M := n) _root_.id 1 (fun _ => (0 : ℝ)) F' :=
      ⟨_, exists_isParallel monotone_id le_rfl one_pos ho' fun m m' h e => absurd e h.ne⟩
    refine Homotopic.trans ?_ (homotopic_parallelTracks monotone_id le_rfl one_pos hw hap hF' hF)
    have key := homotopic_movedTracks hw hap (π := _root_.id)
      (Φ := fun s _ _ x => (1 - s) * x + s * F' x)
      (fun _ => ((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).add
        (contDiff_fst.mul (hF'.contDiff.comp (contDiff_snd.comp contDiff_snd))))
      fun s hs => by
        have hD : Icc (0 : ℝ) (n + 1) ⊆ Icc 0 (n + 1 + 1) := Icc_subset_Icc_right (by linarith)
        refine ⟨fun m z _ => ?_, fun m z x hx => convex_Icc _ _ hx (hF'.mapsTo (hD hx))
          (sub_nonneg.2 hs.2) hs.1 (by ring), fun m m' hne z x hx x' hx' _ e => ?_⟩
        · have := hF'.apply m
          simp only [_root_.id, add_zero] at this
          simp only [_root_.id, this]
          ring
        · have hmono : StrictMonoOn (fun x => (1 - s) * x + s * F' x) (Icc 0 (n + 1)) := by
            intro a ha b hb hab
            rcases hs.1.eq_or_lt with rfl | hs0
            · simpa using hab
            · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hs.2))
                (mul_lt_mul_of_pos_left (hF'.strictMonoOn (hD ha) (hD hb) hab) hs0)
          rw [hmono.injOn hx hx' e]
          exact ⟨hne, by simp⟩
    refine (Homotopic.of_eq hw ?_).trans (key.trans (Homotopic.of_eq key.right ?_)) <;>
      rintro _ ⟨m, rfl⟩ <;> funext z <;> simp [parallelTracks, movedTracks_slot]
  | @double K π π' g p h hprev _ _ h₁ h₂ ih =>
    intro o F hF
    have hπ' : π' = π ∘ p.predAbove := comp_predAbove h₁ h₂
    have hmono : Monotone π := monotone_of_isCabling hprev
    have hmono' : Monotone π' := hπ' ▸ hmono.comp (Fin.predAbove_right_monotone p)
    -- the shifts before the doubling
    set a : Fin (K + 1) → ℝ := fun j => o (p.succ.succAbove j) with ha
    have hamem : ∀ j, a j ∈ Ico (0 : ℝ) 1 := fun j => hF.mem _
    have halt : ∀ j j', j < j' → π j = π j' → a j < a j' := fun j j' hj e =>
      hF.lt _ _ (Fin.strictMono_succAbove _ hj) (by rw [h₁, h₁, e])
    obtain ⟨R, hR⟩ : ∃ R, IsParallel π 1 a R :=
      ⟨_, exists_isParallel hmono le_rfl one_pos hamem halt⟩
    have hIH := ih hR
    obtain ⟨η, hη₀, hη₁, hga, -, hmove⟩ := hIH.movedTracks
    -- room for the new shift
    obtain ⟨c, hc, hcle⟩ := exists_pos_le (fun x : Fin (K + 1) × Fin (K + 1) =>
      min (1 - a x.1) (if x.1 < x.2 ∧ π x.1 = π x.2 then a x.2 - a x.1 else 1)) fun x => by
        refine lt_min (sub_pos.2 (hamem _).2) ?_
        split_ifs with hx
        · exact sub_pos.2 (halt _ _ hx.1 hx.2)
        · exact one_pos
    obtain ⟨δ₀, hδ₀, hgap⟩ := exists_gap hR.contDiff.continuous hR.strictMonoOn hc
    set δ : ℝ := min (min δ₀ η) 1 / 2
    have hm : 0 < min (min δ₀ η) 1 := lt_min (lt_min hδ₀ hη₀) one_pos
    have hδ : 0 < δ ∧ δ ≤ δ₀ ∧ δ < η := by
      refine ⟨half_pos hm, ?_, ?_⟩ <;> simp only [δ] <;>
        linarith [min_le_left (min δ₀ η) 1, min_le_left δ₀ η, min_le_right δ₀ η]
    set b : Fin (K + 2) → ℝ := fun m => 2 * δ * doubleShift p m
    have hb : ∀ m, b m ∈ Icc 0 δ := fun m => ⟨mul_nonneg (by linarith) (doubleShift_mem p m).1,
      by
        have := mul_le_mul_of_nonneg_left (doubleShift_mem p m).2 (show 0 ≤ 2 * δ by linarith)
        simp only [b]
        linarith⟩
    have hbη : ∀ m, b m ∈ Ico 0 η := fun m => ⟨(hb m).1, (hb m).2.trans_lt hδ.2.2⟩
    have hbmem : ∀ m, b m ∈ Ico (0 : ℝ) 1 := fun m => ⟨(hb m).1, (hbη m).2.trans_le hη₁⟩
    have hblt : ∀ m m', m < m' → p.predAbove m = p.predAbove m' → b m < b m' := fun m m' hm e =>
      mul_lt_mul_of_pos_left (doubleShift_lt p hm e) (by linarith)
    obtain ⟨G, hP⟩ : ∃ G, IsParallel p.predAbove 1 b G :=
      ⟨_, exists_isParallel (Fin.predAbove_right_monotone p) le_rfl one_pos hbmem hblt⟩
    have hPη := isParallel_restrict hP hη₁ hbη
    have hfirst := (homotopic_cableWord (g := g) h p (toPerm_eq_one_of_isTracks hIH.left) hP).trans
      (hmove hPη.isMovement fun m => hP.contDiff.comp (contDiff_snd.add contDiff_const))
    -- both shifts at once
    have hd : ∀ m, ∀ x ∈ Icc (0 : ℝ) (n + 1), x + a (p.predAbove m) ∈ Icc (0 : ℝ) (n + 1 + 1) :=
      fun m x hx => hR.add_mem _ hx
    have hE : ∀ m, ∀ x ∈ Icc (0 : ℝ) (n + 1), R (x + a (p.predAbove m)) + b m ∈
        Icc (0 : ℝ) (((K + 1 : ℕ) : ℝ) + 1 + 1) := fun m x hx => by
      obtain ⟨u, v⟩ := hR.mapsTo (hd m x hx)
      exact ⟨add_nonneg u (hb m).1, add_le_add v (hbmem m).2.le⟩
    set Ψ : Fin (K + 2) → ℝ → ℝ := fun m x => G (R (x + a (p.predAbove m)) + b m)
    have far : ∀ m m', ∀ x ∈ Icc (0 : ℝ) (n + 1), ∀ x' ∈ Icc (0 : ℝ) (n + 1), x + 1 ≤ x' →
        Ψ m x < Ψ m' x' ∧ F (x + o m) < F (x' + o m') := by
      intro m m' x hx x' hx' hxx
      refine ⟨hP.strictMonoOn (hE m x hx) (hE m' x' hx') ?_,
        hF.strictMonoOn (hF.add_mem m hx) (hF.add_mem m' hx') ?_⟩
      · have := (le_min_iff.1 (hcle (p.predAbove m, p.predAbove m))).1
        have := hgap _ (hd m x hx) _ (hd m' x' hx')
          (by linarith [(hamem (p.predAbove m')).1])
        linarith [(hb m).2, (hb m').1, hδ.2.1]
      · linarith [(hF.mem m).2, (hF.mem m').1]
    have near : ∀ m m', m < m' → π' m = π' m' → ∀ x ∈ Icc (0 : ℝ) (n + 1),
        Ψ m x < Ψ m' x ∧ F (x + o m) < F (x + o m') := by
      intro m m' hm e x hx
      refine ⟨hP.strictMonoOn (hE m x hx) (hE m' x hx) ?_,
        hF.strictMonoOn (hF.add_mem m hx) (hF.add_mem m' hx) (by linarith [hF.lt m m' hm e])⟩
      rcases (Fin.predAbove_right_monotone p hm.le).eq_or_lt with hj | hj
      · rw [hj]
        linarith [hblt m m' hm hj]
      · have := (le_min_iff.1 (hcle (p.predAbove m, p.predAbove m'))).2
        rw [if_pos ⟨hj, by simpa [hπ'] using e⟩] at this
        have := hgap _ (hd m x hx) _ (hd m' x hx) (by linarith)
        linarith [(hb m).2, (hb m').1, hδ.2.1]
    have hlast := homotopic_movedTracks hw hap (π := π')
      (Φ := fun s m _ x => (1 - s) * Ψ m x + s * F (x + o m))
      (fun m => ((contDiff_const.sub contDiff_fst).mul (hP.contDiff.comp ((hR.contDiff.comp
        ((contDiff_snd.comp contDiff_snd).add contDiff_const)).add contDiff_const))).add
        (contDiff_fst.mul (hF.contDiff.comp
          ((contDiff_snd.comp contDiff_snd).add contDiff_const))))
      fun s hs => by
        have lt : ∀ {u v u' v' : ℝ}, u < u' → v < v' →
            (1 - s) * u + s * v < (1 - s) * u' + s * v' := fun {u v u' v'} hu hv => by
          rcases hs.1.eq_or_lt with rfl | hs0
          · simpa using hu
          · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le (sub_nonneg.2 hs.2))
              (mul_lt_mul_of_pos_left hv hs0)
        refine ⟨fun m z _ => ?_, fun m z x hx => convex_Icc _ _ ?_
          (hF.mapsTo (hF.add_mem m hx)) (sub_nonneg.2 hs.2) hs.1 (by ring),
          fun m m' hne z x hx x' hx' hxx e => ?_⟩
        · have hj : (π' m : ℝ) = π (p.predAbove m) := by rw [hπ']; rfl
          simp only [Ψ, hF.apply]
          rw [hj, hR.apply, hP.apply]
          ring
        · obtain ⟨u, v⟩ := hP.mapsTo (hE m x hx)
          refine ⟨u, v.trans (le_of_eq ?_)⟩
          push_cast
          ring
        · refine ⟨fun he => ?_, abs_lt.2 ⟨?_, ?_⟩⟩
          · obtain rfl := hxx he
            rcases lt_or_gt_of_ne hne with hm | hm
            · exact (lt (near m m' hm he x hx).1 (near m m' hm he x hx).2).ne e
            · exact (lt (near m' m hm he.symm x hx).1 (near m' m hm he.symm x hx).2).ne' e
          · by_contra hc
            exact (lt (far m m' x hx x' hx' (by linarith)).1
              (far m m' x hx x' hx' (by linarith)).2).ne e
          · by_contra hc
            exact (lt (far m' m x' hx' x hx (by linarith)).1
              (far m' m x' hx' x hx (by linarith)).2).ne' e
    refine hfirst.trans ((Homotopic.of_eq hfirst.right ?_).trans
      (hlast.trans (Homotopic.of_eq hlast.right ?_)))
    · rintro _ ⟨m, rfl⟩
      funext z
      simp [parallelTracks, movedTracks_slot, Ψ, hπ']
    · rintro _ ⟨m, rfl⟩
      funext z
      simp [parallelTracks, movedTracks_slot]

/-- **Cabled obstacles are parallels.** Close parallels of tracks homotopic to those of a word
have the tracks of its cablings, whatever the number and the layout of the strands. -/
theorem exists_isCabling_homotopic {γ : ℂ → ℝ → ℂ}
    (h : Homotopic (rect n) (slots n) (layerTracks (Layer.ofWord w)) γ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ IsApart n γ η ∧
      ∀ {M : ℕ} {π : Fin M → Fin n} {g : BraidWord M}, IsCabling obst w π g →
        ∀ {o : Fin M → ℝ} {F : ℝ → ℝ}, IsParallel π η o F →
          Homotopic (rect M) (slots M) (layerTracks (Layer.ofWord g))
            (parallelTracks π o F γ) := by
  obtain ⟨η, hη₀, hη₁, hwa, hγa, hmove⟩ := h.movedTracks
  refine ⟨η, hη₀, hη₁, hγa, fun {M π g} hg {o F} hF => ?_⟩
  have hmono := monotone_of_isCabling hg
  have hF₁ := exists_isParallel hmono le_rfl one_pos
    (fun m => ⟨(hF.mem m).1, (hF.mem m).2.trans_le hη₁⟩) hF.lt
  exact ((homotopic_of_isCabling h.left hg hF₁).trans (homotopic_parallelTracks hmono hη₁ hη₀
    h.left hwa (isParallel_restrict hF₁ hη₁ hF.mem) hF)).trans
    (hmove hF.isMovement fun m => hF.contDiff.comp (contDiff_snd.add contDiff_const))

end Canon.PlaneMotion
