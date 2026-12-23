/-
Homeomorphisms of a punctured surface act on punctures, decorated metrics and signed lengths.
-/
import Canon.Lemmas.Teichmuller.Penner.IsotopyArcs
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Lemmas.Teichmuller.Penner.MetricClass
import Canon.Teichmuller.Decorated

/-!
# The action of homeomorphisms on decorated Teichmüller space

A homeomorphism of a punctured surface tends at every puncture to one puncture, so it permutes
the punctures and acts on decorated Teichmüller space functorially.  A homeomorphism isotopic to
the identity acts trivially, and the signed length of an image arc at the image point is that of
the arc at the point.

## Main results

* `Teichmuller.exists_tendsto_puncture`: the limit at a puncture.
* `Teichmuller.DecoratedSpace.map_trans`, `map_eq_of_isotopicB`: the action.
* `Teichmuller.DecoratedSpace.signedLength_map_image`: signed lengths are carried along.
-/

open Topology Filter Set UpperHalfPlane

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- Near a puncture there are points of the surface. -/
theorem neBot_comap_puncture (hS : Surface.IsPuncturedSurface ι g n) (q : Puncture ι) :
    (comap ι (𝓝 q.1)).NeBot := by
  have := t2Space_of_isPuncturedSurface hS
  refine comap_neBot fun W hW => ?_
  obtain ⟨E, hE, hE0, hEW⟩ := exists_chart_of_isPuncturedSurface hS (x := q.1)
    (inter_mem hW ((hS.2.2.1.sdiff (t := {q.1})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  obtain ⟨s, hs⟩ : E 1 ∈ range ι := by
    by_contra h
    exact (hEW (mem_range_self 1)).2
      ⟨h, fun h' => one_ne_zero (hE.injective (h'.trans hE0.symm))⟩
  exact ⟨s, hs.symm ▸ (hEW (mem_range_self 1)).1⟩

/-- A continuous image of a small punctured disc at a puncture stays near one puncture. -/
theorem exists_nhds_puncture_mapsTo (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    (q : Puncture ι) (V : Sbar → Set Sbar) (hV : ∀ w ∉ range ι, w ∈ V w ∧ IsOpen (V w))
    (hd : (range ι)ᶜ.PairwiseDisjoint V) :
    ∃ W ∈ 𝓝 q.1, ∃ w ∉ range ι, ∀ s, ι s ∈ W → ι (m s) ∈ V w := by
  have := t2Space_of_isPuncturedSurface hS
  have : CompactSpace Sbar := Surface.IsOfType.compactSpace hS.1
  set O := ⋃ w ∈ (range ι)ᶜ, V w
  have hO : IsOpen O := isOpen_biUnion fun w hw => (hV w hw).2
  have hsub : Oᶜ ⊆ range ι := fun x hx => by
    by_contra h
    exact hx (mem_biUnion h (hV x h).1)
  have hK : IsCompact (ι ⁻¹' Oᶜ) := by
    rw [hS.2.1.isInducing.isCompact_iff, image_preimage_eq_of_subset hsub]
    exact hO.isClosed_compl.isCompact
  have hL : IsClosed (ι '' (m.symm '' (ι ⁻¹' Oᶜ))) :=
    ((hK.image m.symm.continuous).image hS.2.1.continuous).isClosed
  obtain ⟨E, hE, hE0, hEW⟩ := exists_chart_of_isPuncturedSurface hS (x := q.1)
    (inter_mem (hL.isOpen_compl.mem_nhds (by rintro ⟨s, -, e⟩; exact q.2 ⟨s, e⟩))
      ((hS.2.2.1.sdiff (t := {q.1})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  have himg : ι '' (ι ⁻¹' range E) = E '' ({0}ᶜ : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨s, ⟨z, hz⟩, rfl⟩
      exact ⟨z, fun h0 => q.2 ⟨s, by rw [← hz, mem_singleton_iff.1 h0, hE0]⟩, hz⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs⟩ : E z ∈ range ι := by
        by_contra h
        exact (hEW (mem_range_self z)).2 ⟨h, fun h' => hz (hE.injective (h'.trans hE0.symm))⟩
      exact ⟨s, ⟨z, hs.symm⟩, hs⟩
  have hC : IsPreconnected (ι ⁻¹' range E) := by
    rw [← hS.2.1.isInducing.isPreconnected_image, himg]
    exact (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex])
      0).isPreconnected.image _ hE.continuous.continuousOn
  have hall : ∀ s ∈ ι ⁻¹' range E, ι (m s) ∈ O := fun s hs => by
    by_contra h
    exact (hEW hs).1 ⟨s, ⟨m s, h, m.symm_apply_apply s⟩, rfl⟩
  obtain ⟨s₀, hs₀⟩ : (ι ⁻¹' range E).Nonempty := by
    obtain ⟨x, hx⟩ : (ι '' (ι ⁻¹' range E)).Nonempty :=
      himg.symm ▸ ⟨E 1, 1, one_ne_zero, rfl⟩
    obtain ⟨s, hs, -⟩ := hx
    exact ⟨s, hs⟩
  obtain ⟨w, hw, hw₀⟩ := mem_iUnion₂.1 (hall s₀ hs₀)
  refine ⟨range E, hE.isOpen_range.mem_nhds ⟨0, hE0⟩, w, hw, fun s hs => ?_⟩
  refine (hC.image (fun s => ι (m s))
    (hS.2.1.continuous.comp m.continuous).continuousOn).subset_left_of_subset_union
    (u := V w) (v := ⋃ w' ∈ (range ι)ᶜ \ {w}, V w') (hV w hw).2
    (isOpen_biUnion fun w' hw' => (hV w' hw'.1).2)
    (disjoint_iUnion₂_right.2 fun w' hw' => hd hw hw'.1 (Ne.symm hw'.2)) ?_
    ⟨_, mem_image_of_mem _ hs₀, hw₀⟩ (mem_image_of_mem _ hs)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨w', hw', ht'⟩ := mem_iUnion₂.1 (hall t ht)
  rcases eq_or_ne w' w with rfl | hne
  · exact Or.inl ht'
  · exact Or.inr (mem_biUnion ⟨hw', hne⟩ ht')

/-- **A homeomorphism tends at a puncture to a puncture.** -/
theorem exists_tendsto_puncture (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    (q : Puncture ι) :
    ∃ q' : Puncture ι, Tendsto (fun s => ι (m s)) (comap ι (𝓝 q.1)) (𝓝 q'.1) := by
  classical
  have := t2Space_of_isPuncturedSurface hS
  have := neBot_comap_puncture hS q
  obtain ⟨U, hU, hUd⟩ := hS.2.2.1.t2_separation
  obtain ⟨W, hW, w, hw, hmaps⟩ :=
    exists_nhds_puncture_mapsTo hS m q U (fun x _ => hU x) hUd
  refine ⟨⟨w, hw⟩, fun N hN => ?_⟩
  obtain ⟨N', hN', hN'o, hwN'⟩ := mem_nhds_iff.1 hN
  obtain ⟨W', hW', w', hw', hmaps'⟩ := exists_nhds_puncture_mapsTo hS m q
    (fun x => if x = w then U x ∩ N' else U x)
    (fun x _ => by
      split_ifs with h
      · exact ⟨⟨(hU x).1, h ▸ hwN'⟩, (hU x).2.inter hN'o⟩
      · exact hU x)
    (hUd.mono_on fun x _ => by split_ifs <;> simp)
  obtain ⟨s, hs⟩ := Filter.nonempty_of_mem
    (preimage_mem_comap (m := ι) (inter_mem hW hW'))
  have e : w' = w := hUd.elim hw' hw <| not_disjoint_iff.2
    ⟨_, (by split_ifs <;> simp : (if w' = w then U w' ∩ N' else U w') ⊆ U w') (hmaps' s hs.2),
      hmaps s hs.1⟩
  refine mem_map.2 (mem_of_superset (preimage_mem_comap hW') fun t ht => hN' ?_)
  have := hmaps' t ht
  rw [if_pos e] at this
  exact this.2

namespace DecoratedSpace

/-- The limit at a puncture computes the action on punctures. -/
theorem tendsto_punctureMap (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    (q : Puncture ι) :
    Tendsto (fun s => ι (m s)) (comap ι (𝓝 q.1)) (𝓝 (punctureMap ι m q).1) := by
  have h := exists_tendsto_puncture hS m q
  rw [punctureMap, dif_pos h]
  exact h.choose_spec

/-- The action on punctures is the limit. -/
theorem punctureMap_eq (hS : Surface.IsPuncturedSurface ι g n) {m : S ≃ₜ S} {q q' : Puncture ι}
    (h : Tendsto (fun s => ι (m s)) (comap ι (𝓝 q.1)) (𝓝 q'.1)) : punctureMap ι m q = q' := by
  have := t2Space_of_isPuncturedSurface hS
  have := neBot_comap_puncture hS q
  exact Subtype.ext (tendsto_nhds_unique (tendsto_punctureMap hS m q) h)

/-- A composite acts on punctures by the composite. -/
theorem punctureMap_trans (hS : Surface.IsPuncturedSurface ι g n) (m m' : S ≃ₜ S)
    (q : Puncture ι) : punctureMap ι (m.trans m') q = punctureMap ι m' (punctureMap ι m q) :=
  punctureMap_eq hS ((tendsto_punctureMap hS m' _).comp
    (tendsto_comap_iff.2 (tendsto_punctureMap hS m q)))

/-- The identity fixes the punctures. -/
theorem punctureMap_refl (hS : Surface.IsPuncturedSurface ι g n) (q : Puncture ι) :
    punctureMap ι (Homeomorph.refl S) q = q :=
  punctureMap_eq hS tendsto_comap

/-- The inverse undoes the action on punctures. -/
theorem punctureMap_symm_apply (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    (q : Puncture ι) : punctureMap ι m.symm (punctureMap ι m q) = q := by
  rw [← punctureMap_trans hS, Homeomorph.self_trans_symm, punctureMap_refl hS]

/-- A homeomorphism isotopic to the identity fixes the punctures. -/
theorem punctureMap_eq_self (hS : Surface.IsPuncturedSurface ι g n) {h : S ≃ₜ S}
    (hh : h.IsotopicB (Homeomorph.refl S)) (q : Puncture ι) : punctureMap ι h q = q := by
  obtain ⟨F⟩ := hh
  refine punctureMap_eq hS fun N hN => ?_
  obtain ⟨V, hV, hVN⟩ := exists_nhds_isotopy_mem hS
    (fun t => (F.prop' t).homeomorph fun x => F (t, x)) F.continuous (t₀ := 1)
    (fun x => F.apply_one x) q.2 hN
  refine mem_map.2 (mem_of_superset (preimage_mem_comap hV) fun x hx => ?_)
  have h0 := hVN 0 x hx
  simp only [IsHomeomorph.homeomorph_apply, F.apply_zero] at h0
  exact h0

/-- The identity acts trivially. -/
theorem map_refl (hS : Surface.IsPuncturedSurface ι g n) (x : DecoratedSpace ι) :
    map (Homeomorph.refl S) x = x := by
  refine DecoratedSpace.ext ?_ (funext fun q => ?_)
  · change FiniteAreaSpace.map (Homeomorph.refl S) x.forget = x.forget
    induction x.forget using Quot.ind with
    | mk p => rfl
  · exact congrArg x.horocycleLength (punctureMap_refl hS q)

/-- A composite acts by the composite. -/
theorem map_trans (hS : Surface.IsPuncturedSurface ι g n) (m m' : S ≃ₜ S)
    (x : DecoratedSpace ι) : map (m.trans m') x = map m' (map m x) := by
  refine DecoratedSpace.ext ?_ (funext fun q => ?_)
  · change FiniteAreaSpace.map (m.trans m') x.forget =
      FiniteAreaSpace.map m' (FiniteAreaSpace.map m x.forget)
    induction x.forget using Quot.ind with
    | mk p => rfl
  · exact congrArg x.horocycleLength (punctureMap_trans hS m'.symm m.symm q)

/-- The inverse acts by the inverse. -/
theorem map_symm_map (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    (x : DecoratedSpace ι) : map m.symm (map m x) = x := by
  rw [← map_trans hS, Homeomorph.self_trans_symm, map_refl hS]

/-- **Isotopic homeomorphisms act in the same way.** -/
theorem map_eq_of_isotopicB (hS : Surface.IsPuncturedSurface ι g n) {m m' : S ≃ₜ S}
    (hm : m.IsotopicB m') : map (ι := ι) m = map m' := by
  have hh : (m.symm.trans m').IsotopicB (Homeomorph.refl S) := by
    have h := (Homeomorph.IsotopicB.refl m.symm).trans_homeomorph hm
    rw [Homeomorph.symm_trans_self] at h
    exact h.symm
  funext x
  refine DecoratedSpace.ext ?_ (funext fun q => ?_)
  · change FiniteAreaSpace.map m x.forget = FiniteAreaSpace.map m' x.forget
    induction x.forget using Quot.ind with
    | mk p =>
      exact Quot.sound ⟨m.symm.trans m', IsometryEquiv.refl ℍ, hh,
        funext fun z => congrArg m' (m.symm_apply_apply (p.1 z))⟩
  · have e : m'.symm = (m.symm.trans m').symm.trans m.symm :=
      Homeomorph.ext fun s => by simp
    refine congrArg x.horocycleLength ?_
    rw [e, punctureMap_trans hS, punctureMap_eq_self hS (isotopicB_symm_refl hh)]

/-- A homeomorphism carries a coordinate at a cusp to one at the image of the puncture. -/
theorem isCuspCoordinate_comp (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S) {p : ℍ → S}
    {q : Puncture ι} {c : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hc : IsCuspCoordinate ι p q c) :
    IsCuspCoordinate ι (m ∘ p) (punctureMap ι m q) c := by
  obtain ⟨hlim, hper, hmin⟩ := hc
  refine ⟨(tendsto_punctureMap hS m q).comp (tendsto_comap_iff.2 hlim),
    fun z => congrArg m (hper z), fun t ht => ?_⟩
  obtain ⟨z, hz⟩ := hmin t ht
  exact ⟨z, fun e => hz (m.injective e)⟩

/-- A signed length is carried along by a homeomorphism. -/
theorem HasSignedLength.map_image (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    {x : DecoratedSpace ι} {A : Set S} {δ : ℝ} (h : HasSignedLength x A δ) :
    HasSignedLength (map m x) (m '' A) δ := by
  obtain ⟨p, hp, a, l, γ, g₀, g₁, q₀, q₁, hmk, ha, hr, hl, hq₀, hq₁, hγ, t₀, t₁, t₂, t₃, e₀, e₁⟩ :=
    h
  have hlen : ∀ q, (map m x).horocycleLength (punctureMap ι m q) = x.horocycleLength q :=
    fun q => congrArg x.horocycleLength (punctureMap_symm_apply hS m q)
  refine ⟨m ∘ p, hp.homeomorph_comp m, ⟨m ∘ a, m.continuous.comp a.continuous⟩, l, γ, g₀, g₁,
    punctureMap ι m q₀, punctureMap ι m q₁, congrArg (FiniteAreaSpace.map m) hmk,
    m.isEmbedding.comp ha, ?_, fun t => congrArg m (hl t), isCuspCoordinate_comp hS m hq₀,
    isCuspCoordinate_comp hS m hq₁, hγ, t₀, t₁, t₂, t₃, ?_, ?_⟩
  · rw [← hr]
    exact range_comp m a
  · rw [hlen]; exact e₀
  · rw [hlen]; exact e₁

/-- **The signed length of an image arc at the image point.** -/
theorem signedLength_map_image (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    (x : DecoratedSpace ι) (A : Set S) :
    signedLength (map m x) (m '' A) = signedLength x A := by
  refine congrArg sSup (Set.ext fun δ => ⟨fun h => ?_, fun h => h.map_image hS m⟩)
  have h' := h.map_image hS m.symm
  rwa [map_symm_map hS, Set.image_image, funext m.symm_apply_apply, Set.image_id'] at h'

end DecoratedSpace

end Teichmuller
