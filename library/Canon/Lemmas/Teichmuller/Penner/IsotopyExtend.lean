/-
Isotopies of a space minus finitely many points are the isotopies of the space fixing the points.
-/
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.Topology.Isotopy

/-!
# Isotopies of a punctured space

Let `j : S → K` identify `S` with a compact Hausdorff space `K` less finitely many points.  An
isotopy of `S` from the identity extends to an isotopy of `K` that fixes these points: it is
uniformly proper, and near one of the points the track of a point of `S` is a connected set near
these points, hence near the one where it starts.  Conversely an isotopy of `K` that fixes the
points restricts to `S`.

## Main results

* `Topology.IsOpenEmbedding.exists_isotopy_extension`
* `Topology.IsOpenEmbedding.exists_isotopicB_of_isotopy`
-/

open Filter Topology Set
open scoped unitInterval

variable {S K : Type*} [TopologicalSpace S] [TopologicalSpace K] {j : S → K}

/-- **An isotopy of the complement of finitely many points of a compact surface extends.** -/
theorem Topology.IsOpenEmbedding.exists_isotopy_extension [T2Space K] [CompactSpace K]
    [LocallyConnectedSpace K] (hj : IsOpenEmbedding j) (hP : (range j)ᶜ.Finite) {h : S ≃ₜ S}
    (hh : h.IsotopicB (Homeomorph.refl S)) :
    ∃ H : I → K ≃ₜ K, Continuous (fun x : I × K => H x.1 x.2) ∧ H 0 = Homeomorph.refl K ∧
      (∀ t, ∀ x ∉ range j, H t x = x) ∧ ∀ s, H 1 (j s) = j (h s) := by
  classical
  obtain ⟨Φ⟩ := hh.symm
  have hF : ∀ t, IsHomeomorph fun s => Φ (t, s) := fun t => Φ.prop' t
  have hF0 : ∀ s, Φ (0, s) = s := fun s => Φ.apply_zero s
  have hF1 : ∀ s, Φ (1, s) = h s := fun s => Φ.apply_one s
  have : T2Space S := hj.isEmbedding.t2Space
  have : LocallyCompactSpace S := hj.locallyCompactSpace
  have : LocallyConnectedSpace S := hj.locallyConnectedSpace
  -- the stages, extended by the identity at the removed points
  let G : I × K → K := fun q => if hq : q.2 ∈ range j then j (Φ (q.1, hq.choose)) else q.2
  have hGj : ∀ t s, G (t, j s) = j (Φ (t, s)) := fun t s => by
    have hs : j s ∈ range j := mem_range_self s
    simp only [G, dif_pos hs, hj.injective hs.choose_spec]
  have hGP : ∀ t, ∀ x ∉ range j, G (t, x) = x := fun t x hx => dif_neg hx
  have hcont : Continuous G := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨t, x⟩ := q
    by_cases hx : x ∈ range j
    · obtain ⟨s, rfl⟩ := hx
      have hop : IsOpenEmbedding (Prod.map (id : I → I) j) := IsOpenEmbedding.id.prodMap hj
      refine (hop.continuousAt_iff (x := (t, s))).1 ?_
      have : (G ∘ Prod.map id j) = fun q : I × S => j (Φ q) := funext fun q => hGj q.1 q.2
      rw [this]
      exact (hj.continuous.comp Φ.continuous).continuousAt
    · rw [ContinuousAt, hGP t x hx, tendsto_nhds]
      intro W hW hxW
      obtain ⟨U, hU, hdisj⟩ := hP.t2_separation
      -- away from small neighbourhoods of the removed points all stages stay in a compact set
      set O : Set K := ⋃ y ∈ (range j)ᶜ \ {x}, U y
      set V : Set K := W ∩ U x
      have hVo : IsOpen V := hW.inter (hU x).2
      have hOo : IsOpen O := isOpen_biUnion fun y _ => (hU y).2
      have hcover : (range j)ᶜ ⊆ V ∪ O := fun y hy => by
        by_cases e : y = x
        · exact Or.inl (e ▸ ⟨hxW, (hU x).1⟩)
        · exact Or.inr (mem_biUnion ⟨hy, e⟩ (hU y).1)
      have hZ : IsCompact (j ⁻¹' (V ∪ O)ᶜ) := by
        refine (hj.isEmbedding.isInducing.isCompact_preimage_iff ?_).2
          (hVo.union hOo).isClosed_compl.isCompact
        exact compl_subset_comm.1 hcover
      obtain ⟨Z, hZc, hZ'⟩ := FareySet.exists_isCompact_forall_of_isHomeomorph
        Φ.toHomotopy.toContinuousMap hF hZ
      have hN : (univ : Set I) ×ˢ (V ∩ (j '' Z)ᶜ) ∈ 𝓝 (t, x) :=
        prod_mem_nhds univ_mem ((hVo.inter (hZc.image hj.continuous).isClosed.isOpen_compl).mem_nhds
          ⟨⟨hxW, (hU x).1⟩, fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩⟩)
      refine mem_of_superset hN ?_
      rintro ⟨t', y⟩ ⟨-, hyV, hyZ⟩
      change G (t', y) ∈ W
      by_cases hy : y ∈ range j
      · obtain ⟨s, rfl⟩ := hy
        rw [hGj]
        have htrack : IsPreconnected (range fun u : I => j (Φ (u, s))) :=
          isPreconnected_range (hj.continuous.comp (Φ.continuous.comp
            (continuous_id.prodMk continuous_const)))
        have hsub : (range fun u : I => j (Φ (u, s))) ⊆ V ∪ O := by
          rintro _ ⟨u, rfl⟩
          by_contra hu
          exact hyZ ⟨s, hZ' u s hu, rfl⟩
        have hVO : Disjoint V O := disjoint_left.2 fun z hz hz' => by
          obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz'
          exact disjoint_left.1 (hdisj hx hy.1 (Ne.symm hy.2)) hz.2 hzy
        exact (htrack.subset_left_of_subset_union hVo hOo hVO hsub
          ⟨j s, ⟨0, congrArg j (hF0 s)⟩, hyV⟩ ⟨t', rfl⟩).1
      · rw [hGP t' y hy]
        exact hyV.1
  -- every stage is a bijection
  have hbij : ∀ t, Function.Bijective fun x => G (t, x) := fun t => by
    have hjr : ∀ x, G (t, x) ∈ range j ↔ x ∈ range j := fun x => by
      refine ⟨fun hg => ?_, fun ⟨s, hs⟩ => ⟨_, (hs ▸ hGj t s).symm⟩⟩
      by_contra hx
      exact hx (hGP t x hx ▸ hg)
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · dsimp only at hab
      by_cases ha : a ∈ range j
      · obtain ⟨sb, rfl⟩ := (hjr b).1 (hab ▸ (hjr a).2 ha)
        obtain ⟨sa, rfl⟩ := ha
        rw [hGj, hGj] at hab
        exact congrArg j ((hF t).injective (hj.injective hab))
      · have hb : b ∉ range j := fun hb => ha ((hjr a).1 (hab ▸ (hjr b).2 hb))
        rwa [hGP t a ha, hGP t b hb] at hab
    · by_cases hy : y ∈ range j
      · obtain ⟨s, rfl⟩ := hy
        obtain ⟨s', rfl⟩ := (hF t).surjective s
        exact ⟨j s', hGj t s'⟩
      · exact ⟨y, hGP t y hy⟩
  let H : I → K ≃ₜ K := fun t => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hbij t)) (hcont.comp (continuous_const.prodMk continuous_id))
  refine ⟨H, hcont, Homeomorph.ext fun x => ?_, fun t x hx => hGP t x hx, fun s => ?_⟩
  · change G (0, x) = x
    by_cases hx : x ∈ range j
    · obtain ⟨s, rfl⟩ := hx
      rw [hGj, hF0]
    · exact hGP 0 x hx
  · change G (1, j s) = j (h s)
    rw [hGj, hF1]

/-- **An isotopy that fixes the removed points restricts to their complement.** -/
theorem Topology.IsOpenEmbedding.exists_isotopicB_of_isotopy (hj : IsOpenEmbedding j)
    (H : I → K ≃ₜ K) (hH : Continuous fun x : I × K => H x.1 x.2) (h0 : H 0 = Homeomorph.refl K)
    (hfix : ∀ t, ∀ x ∉ range j, H t x = x) :
    ∃ h : S ≃ₜ S, h.IsotopicB (Homeomorph.refl S) ∧ ∀ s, j (h s) = H 1 (j s) := by
  have hr : ∀ t x, x ∈ range j ↔ H t x ∈ range j := fun t x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> by_contra hn
    · exact hn (((H t).injective (hfix t _ hn)).symm ▸ hx)
    · exact hn (hfix t x hn ▸ hx)
  let e : S ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let h : I → S ≃ₜ S := fun t => e.trans (((H t).subtype (hr t)).trans e.symm)
  have hje : ∀ t s, j (h t s) = H t (j s) := fun t s =>
    congrArg Subtype.val (e.apply_symm_apply ((H t).subtype (hr t) (e s)))
  have hhc : Continuous fun x : I × S => h x.1 x.2 :=
    hj.isEmbedding.continuous_iff.2 <| (hH.comp (continuous_fst.prodMk
      (hj.continuous.comp continuous_snd))).congr fun x => (hje x.1 x.2).symm
  refine ⟨h 1, Homeomorph.IsotopicB.symm ⟨⟨⟨⟨fun x => h x.1 x.2, hhc⟩, fun s => ?_,
    fun s => rfl⟩, fun t => (h t).isHomeomorph⟩⟩, hje 1⟩
  exact hj.injective ((hje 0 s).trans (by rw [h0]; rfl))
