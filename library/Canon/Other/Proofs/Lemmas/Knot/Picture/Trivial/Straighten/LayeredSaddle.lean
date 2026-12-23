import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LayerSlots
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.SaddleSlots

/-!
# The two ends of a layered saddle window

Fillings of the disc of a layered window about a saddle at its two times, the numbered ends
carried along the rim, have presentations by one list of strips from crossingless codes that
differ as before and after a saddle.

## Main results

* `LinkCobordism.IsLayeredWindow.havePresentations_of_saddle`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b t : ℝ} {n : ℕ}
  {ℓ : Finset ℝ} {k : ℕ}

/-- The arcs of a pair listing with the layers of their ends. -/
private theorem IsPairListing.exists_arcs {L : Link} {m : ℕ}
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} {i₀ i₁ : Fin m}
    (h : T.IsPairListing t c r ℓ k γ i₀ i₁) (hw : T.IsWindow c r a b) (ht : t ∈ Icc a b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) (hL : T.IsSliceAt t L)
    {e : Fin n → PictureEnd} (he : L.IsRimList c r e) :
    ∃ (A : L.DescendingArcs c r m) (σ : Fin n ≃ Fin m × Bool),
      (∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
      (∀ i, layer ℓ ((e i).1 2) = layer ℓ (γ (σ i).1 0 2)) ∧
      (∀ i j, i < j → layer ℓ (γ i 0 2) < layer ℓ (γ j 0 2) ∨
        layer ℓ (γ i 0 2) = k ∧ layer ℓ (γ j 0 2) = k) ∧
      (∀ j, layer ℓ (γ j 0 2) = k ↔ j = i₀ ∨ j = i₁) ∧
      (∀ i, ∃ u ∈ Icc (0 : ℝ) 1, (e i).1 = γ (σ i).1 u) ∧
      (∀ j, L.curve (A.comp j) '' Icc (A.lo j) (A.hi j) = γ j '' Icc 0 1) ∧
      ∀ i l, (σ l).1 = (σ i).1 → l ≠ i →
        ((e i).1 = γ (σ i).1 0 ∧ (e l).1 = γ (σ i).1 1 ∨
          (e i).1 = γ (σ i).1 1 ∧ (e l).1 = γ (σ i).1 0) := by
  obtain ⟨A, hA⟩ := IsSteadyListing.exists_descendingArcs h.steady hL hw.radius_pos
    (fun p hp hpt => hw.rim_transverse p hp (hpt.symm ▸ ht))
    (fun p hp q hq hpt => hw.rim_injective p hp q hq (hpt.symm ▸ ht))
  obtain ⟨σ, hσ⟩ := A.exists_endEquiv he
  have hend : ∀ i, (e i).1 = L.curve (A.comp (σ i).1) (A.endParam (σ i)) := fun i => by
    rw [hσ i]
  have hon : ∀ i, ∃ u ∈ Icc (0 : ℝ) 1, (e i).1 = γ (σ i).1 u := fun i => by
    have hm : A.endParam (σ i) ∈ Icc (A.lo (σ i).1) (A.hi (σ i).1) := by
      rcases A.endParam_mem (σ i) with g | g <;>
        simp [mem_singleton_iff.1 g, g, (A.lo_lt (σ i).1).le]
    obtain ⟨u, hu, hu'⟩ := (hA (σ i).1).1.subset (mem_image_of_mem _ hm)
    exact ⟨u, hu, (hend i).trans hu'.symm⟩
  refine ⟨A, σ, hσ, fun i => ?_, fun i j hij => ?_, fun j => ⟨fun hj => ?_, ?_⟩, hon,
    fun j => (hA j).1, fun i l hl hne => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := hon i
    rw [hu']
    refine layer_eq_of_continuousOn (f := γ (σ i).1) isPreconnected_Icc
      (h.steady.1.continuousOn _) (fun x hx => hℓ (γ (σ i).1 x, t) ?_) hu
      (left_mem_Icc.2 zero_le_one)
    obtain ⟨h₁, h₂⟩ := h.steady.1.cover.symm.subset (mem_iUnion.2 ⟨_, x, hx, rfl⟩)
    exact ⟨h₁, h₂, ht⟩
  · rcases h.layer_lt i j hij with g | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl g, .inr ⟨h.layer_fst, h.layer_snd⟩, .inr ⟨h.layer_snd, h.layer_fst⟩]
  · by_contra hne
    rw [not_or] at hne
    rcases lt_or_gt_of_ne hne.1 with g | g <;>
      rcases h.layer_lt _ _ g with f | ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
    exacts [f.ne (hj.trans h.layer_fst.symm), hne.1 f₁, hne.2 f₁,
      f.ne (h.layer_fst.trans hj.symm), hne.2 f₂, hne.1 f₂]
  · rintro (rfl | rfl)
    exacts [h.layer_fst, h.layer_snd]
  · have hb : (σ l).2 = !(σ i).2 := by
      cases hl2 : (σ l).2 <;> cases hi2 : (σ i).2 <;>
        first | rfl | exact absurd (σ.injective (Prod.ext hl (hl2.trans hi2.symm))) hne
    rw [hend i, hend l, hl]
    rcases hi2 : (σ i).2 <;> rw [hi2] at hb <;>
      simp only [Link.DescendingArcs.endParam, hl, hi2, hb, Bool.false_eq_true, if_false, if_true,
        Bool.not_false, Bool.not_true] <;>
      rcases (hA (σ i).1).2 with ⟨g, g'⟩ | ⟨g, g'⟩
    exacts [.inl ⟨g, g'⟩, .inr ⟨g, g'⟩, .inr ⟨g', g⟩, .inl ⟨g', g⟩]

open VirtualTangleDiagram in
/-- The separated and the crossing side of a saddle. -/
private theorem havePresentations_aux (hw : T.IsWindow c r a b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) (v : ℝ × ℝ →L[ℝ] ℝ) (y : ℝ)
    (hline : ∀ q ∈ T.columnPiece c r a b, ((q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 = r ^ 2) →
      layer ℓ (q.1 2) = k → v (shadowPoint q) ≠ y)
    {τ τ' : ℝ} (hτ : τ ∈ Icc a b) (hτ' : τ' ∈ Icc a b) {U V : Link} (hU : T.IsSliceAt τ U)
    (hUg : U.IsGeneric) (hV : T.IsSliceAt τ' V) (hVg : V.IsGeneric)
    {e e' : Fin n → PictureEnd} (F : U.HoleFilling (.disc c r) e)
    (F' : V.HoleFilling (.disc c r) e') (hdir : ∀ i, (e i).2 = (e' i).2)
    (hkey : ∀ i, layer ℓ ((e i).1 2) = layer ℓ ((e' i).1 2))
    (hside : ∀ i, layer ℓ ((e i).1 2) = k →
      (y < v ((e i).1 0, (e i).1 1) ↔ y < v ((e' i).1 0, (e' i).1 1)))
    (hA : ∃ (m : ℕ) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (i₀ i₁ : Fin m),
      T.IsPairListing τ c r ℓ k γ i₀ i₁ ∧ (∀ s ∈ Icc (0 : ℝ) 1, y < v (γ i₀ s 0, γ i₀ s 1)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, v (γ i₁ s 0, γ i₁ s 1) < y)
    (hB : ∃ (m : ℕ) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (i₀ i₁ : Fin m),
      T.IsPairListing τ' c r ℓ k γ i₀ i₁ ∧
        ∀ i, i = i₀ ∨ i = i₁ → InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, τ')) ∧
          (v (γ i 0 0, γ i 0 1) - y) * (v (γ i 1 0, γ i 1 1) - y) < 0) :
    HavePresentations AreSaddleJoined F.code F'.code := by
  classical
  obtain ⟨m, γ, i₀, i₁, hγ, hpos, hneg⟩ := hA
  obtain ⟨m', γ', j₀, j₁, hγ', hcross⟩ := hB
  obtain ⟨A, σ, hσ, hμ, hlt, hk, hon, himg, -⟩ :=
    hγ.exists_arcs hw hτ hℓ hU F.isTangleIn.isPiece.isRimList
  obtain ⟨A', σ', hσ', hμ', hlt', hk', -, himg', hends'⟩ :=
    hγ'.exists_arcs hw hτ' hℓ hV F'.isTangleIn.isPiece.isRimList
  -- the side of an end is that of its arc
  have harc : ∀ i, layer ℓ ((e i).1 2) = k →
      ((σ i).1 = i₀ ∧ y < v ((e i).1 0, (e i).1 1) ∨
        (σ i).1 = i₁ ∧ v ((e i).1 0, (e i).1 1) < y) := fun i hi => by
    obtain ⟨u, hu, hu'⟩ := hon i
    rcases (hk _).1 ((hμ i).symm.trans hi) with g | g
    · exact .inl ⟨g, by rw [hu', g]; exact hpos u hu⟩
    · exact .inr ⟨g, by rw [hu', g]; exact hneg u hu⟩
  refine A.havePresentations_of_saddle (μ := fun j => layer ℓ (γ j 0 2))
    (μ' := fun j => layer ℓ (γ' j 0 2)) (key := fun i => layer ℓ ((e i).1 2)) (k := k) A' hUg hVg
    F.isTangleIn F'.isTangleIn σ σ' hσ hσ' (fun i => ?_) hμ (fun i => (hkey i).trans (hμ' i))
    hlt hlt' ?_ (fun j j' hj hj' hne s hs u hu hsh => ?_) (fun j hj => ?_)
    (fun i => decide (y < v ((e i).1 0, (e i).1 1))) (fun i l hi hl => ?_)
    (fun i l hi hl hne => ?_) fun ι hι hιk => ?_
  · simpa [hσ i, hσ' i] using hdir i
  · rw [show (Finset.univ.filter fun j => layer ℓ (γ j 0 2) = k) = {i₀, i₁} by ext j; simp [hk j]]
    exact Finset.card_pair hγ.ne
  · obtain ⟨x, hx, hx'⟩ := (himg j).subset (mem_image_of_mem _ hs)
    obtain ⟨z, hz, hz'⟩ := (himg j').subset (mem_image_of_mem _ hu)
    have hv := congrArg v hsh
    simp only [Link.shadow, ← hx', ← hz'] at hv
    rcases (hk j).1 hj with rfl | rfl <;> rcases (hk j').1 hj' with rfl | rfl
    exacts [hne rfl, ((hneg z hz).trans (hpos x hx)).ne hv.symm,
      ((hneg x hx).trans (hpos z hz)).ne hv, hne rfl]
  · obtain ⟨hinj, hnv, -⟩ := hcross j ((hk' j).1 hj)
    refine ⟨fun s hs u hu hsh => ?_, fun s hs => ?_⟩
    · obtain ⟨x, hx, hx'⟩ := (himg' j).subset (mem_image_of_mem _ hs)
      obtain ⟨z, hz, hz'⟩ := (himg' j).subset (mem_image_of_mem _ hu)
      simp only [Link.shadow, ← hx', ← hz'] at hsh
      obtain rfl := hinj hx hz hsh
      exact (A'.inj j j s hs u hu (hx'.symm.trans hz')).2
    · obtain ⟨x, hx, hx'⟩ := (himg' j).subset (mem_image_of_mem _ hs)
      exact hV.deriv_shadow_ne_zero (hx' ▸ hnv x hx)
  · rcases harc i hi with ⟨g, f⟩ | ⟨g, f⟩ <;> rcases harc l hl with ⟨g', f'⟩ | ⟨g', f'⟩ <;>
      simp [g, g', f, f', f.not_gt, f'.not_gt, hγ.ne, hγ.ne.symm]
  · have hj : layer ℓ (γ' (σ' i).1 0 2) = k := by rw [← hμ', ← hkey]; exact hi
    have hlk : layer ℓ ((e l).1 2) = k := by rw [hkey, hμ', hl]; exact hj
    have hneg' := (hcross _ ((hk' _).1 hj)).2.2
    rw [ne_eq, decide_eq_decide, hside i hi, hside l hlk]
    rcases hends' i l hl hne with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g'] <;>
      rcases mul_neg_iff.1 hneg' with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
      simp only [sub_pos, sub_neg] at f f' <;> simp [f, f', f.not_gt, f'.not_gt]
  · refine F.isTangleIn.isPiece.isRimList.not_alternating v y hι
      (s := fun x => decide (y < v ((e (ι x)).1 0, (e (ι x)).1 1))) (fun x => ?_) (fun x => by simp)
    rcases harc _ (hιk x) with ⟨-, g⟩ | ⟨-, g⟩
    exacts [g.ne', g.ne]

open VirtualTangleDiagram in
/-- **The ends of a layered saddle window.** Fillings at the two times, the ends carried along the
rim, have presentations that differ as before and after a saddle. -/
theorem IsLayeredWindow.havePresentations_of_saddle (h : T.IsLayeredWindow c r a b)
    (hs : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p)
    {U V : Link} (hU : T.IsSliceAt a U) (hUg : T.IsGenericOver a univ) (hV : T.IsSliceAt b V)
    (hVg : T.IsGenericOver b univ) {e e' : Fin n → PictureEnd}
    (F : U.HoleFilling (.disc c r) e) (F' : V.HoleFilling (.disc c r) e')
    (hrim : T.IsRimMotion c r a b e e') : HavePresentations AreSaddleJoined F.code F'.code := by
  obtain ⟨ℓ, hℓ, hlay⟩ := h.exists_layers
  obtain ⟨p, hp, hnd, -⟩ := h.exists_critical
  obtain ⟨hmin, hmax⟩ := hs p hp hnd.1
  obtain ⟨-, -, k, v, y, hline, τ, τ', hτ, hA, hB⟩ :=
    ((hlay p hp hnd.1).resolve_left fun g => hmin g.1).resolve_left fun g => hmax g.1
  have hkey := hrim.layer_eq h.lt.le hℓ
  have hside := fun i (hi : layer ℓ ((e i).1 2) = k) => hrim.side_iff h.lt.le hℓ hline hi
  have hdir := fun i => (hrim i).1
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.lt.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 h.lt.le
  have hUg' := hU.isGeneric hUg
  have hVg' := hV.isGeneric hVg
  rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact havePresentations_aux h.toIsWindow hℓ v y hline ha hb hU hUg' hV hVg' F F' hdir hkey
      hside hA hB
  · exact (havePresentations_aux h.toIsWindow hℓ v y hline hb ha hV hVg' hU hUg' F' F
      (fun i => (hdir i).symm) (fun i => (hkey i).symm)
      (fun i hi => (hside i ((hkey i).trans hi)).symm) hA hB).symm AreSaddleJoined.symm

end Canon.LinkCobordism

end
