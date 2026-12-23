/-
Flips of a recut region found by names.
-/
import Canon.Lemmas.SpineCalculus.Moves.Weights.Recut

/-!
# Flips of a recut region found by names

In a recut region a tetrahedron is known by the names of its vertices. So a flip is found by the
five names: it suffices that the sets missing a name of `P` are in the list, that no further set
of it contains what two of them share, and that the tetrahedra across the shared sides stay in
the region.

## Main definitions

* `SpineCalculus.nameSet`: five names without one.

## Main results

* `SpineCalculus.LinkedTriangulation.Recut.exists_patch`: the patch with given names.
* `SpineCalculus.LinkedTriangulation.Recut.exists_flip`: the flip with given names.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- The five names but that at `p`. -/
def nameSet (idx : Fin 5 → Fin n) (p : Fin 5) : Finset (Fin n) :=
  (univ.erase p).image idx

/-- Membership in five names without one. -/
theorem mem_nameSet {idx : Fin 5 → Fin n} {p : Fin 5} {i : Fin n} :
    i ∈ nameSet idx p ↔ ∃ j, j ≠ p ∧ idx j = i := by
  simp [nameSet]

/-- A tetrahedron with five names but `p` has its vertices in an order among the names. -/
theorem exists_order {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {t : T.Tet} {pt : Fin n → M}
    {idx : Fin 5 → Fin n} {p : Fin 5}
    (h : Set.range (cornerPoint hT t) = pt '' ↑(nameSet idx p)) :
    ∃ π, ∀ a, cornerPoint hT t a = pt (idx (name p π a)) := by
  have hc : ∀ a, ∃ i, i ≠ p ∧ pt (idx i) = cornerPoint hT t a := fun a => by
    obtain ⟨j, hj, hja⟩ := h.subset (Set.mem_range_self a)
    obtain ⟨i, hi, rfl⟩ := mem_nameSet.1 hj
    exact ⟨i, hi, hja⟩
  choose i hi hia using hc
  have hinj : Function.Injective fun a => placeBeside p (i a) := fun a b hab => by
    refine cornerPoint_injective hT t ?_
    have e := congrArg p.succAbove hab
    simp only [succAbove_placeBeside p _ (hi a), succAbove_placeBeside p _ (hi b)] at e
    rw [← hia, ← hia, e]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun a => ?_⟩
  rw [name, Equiv.ofBijective_apply, succAbove_placeBeside p _ (hi a), hia]

namespace LinkedTriangulation

variable {T X : LinkedTriangulation M} {R : Set M} {pt : Fin n → M}
  {faces cells : Finset (Finset (Fin n))}

/-- Fewer faces may be remembered. -/
theorem Recut.mono_faces {faces' : Finset (Finset (Fin n))} (H : Recut T R pt faces cells X)
    (h : faces' ⊆ faces) : Recut T R pt faces' cells X :=
  ⟨H.isRegion, H.injOn, H.exists_cell, H.exists_tet, H.agreesOff, H.carrier_eq, H.weight_carrier,
    fun m hm f hf => H.weight_face m hm f (h hf)⟩

variable (hpt : Function.Injective pt) {idx : Fin 5 → Fin n} (hidx : Function.Injective idx)
  {P : Finset (Fin 5)} {E : Finset (Fin n)}

include hpt hidx in
/-- The patch with given names in a recut region, `E` being names that all shared sides have. -/
theorem Recut.exists_patch (H : Recut T R pt faces cells X)
    (hmem : ∀ p ∈ P, nameSet idx p ∈ cells)
    (honly : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E ⊆ nameSet idx p ∩ nameSet idx q ∧ ∀ c ∈ cells,
      nameSet idx p ∩ nameSet idx q ⊆ c → c = nameSet idx p ∨ c = nameSet idx q)
    (hclosed : ∀ t ∈ cellsIn X.quasiRegular R, ∀ a,
      (∀ i ∈ E, ∃ b, b ≠ a ∧ cornerPoint X.quasiRegular t b = pt i) →
        (X.tri.neighbourSide t a).1 ∈ cellsIn X.quasiRegular R) :
    ∃ Q : Patch X.tri P, (∀ p, Q.tet p ∈ cellsIn X.quasiRegular R) ∧
      ∀ p a, cornerPoint X.quasiRegular (Q.tet p) a = pt (idx (name p (Q.order p) a)) := by
  choose t ht htc using fun p : ↥P => H.exists_tet _ (hmem p p.2)
  choose π hπ using fun p => exists_order (htc p)
  have hname : Function.Injective (nameSet idx) := fun p q e => by
    by_contra hne
    obtain ⟨i, hi, hip⟩ := mem_nameSet.1 (e ▸ mem_nameSet.2 ⟨p, hne, rfl⟩ : idx p ∈ nameSet idx p)
    exact hi (hidx hip)
  have htinj : Function.Injective t := fun p q e => Subtype.ext (hname (Finset.coe_injective
    (hpt.image_injective ((htc p).symm.trans ((congrArg (fun u => Set.range
      (cornerPoint X.quasiRegular u)) e).trans (htc q))))))
  refine ⟨⟨t, htinj, π, fun p q hpq => ?_⟩, ht, hπ⟩
  have hpq' : (p : Fin 5) ≠ q := Subtype.coe_injective.ne hpq
  set a := place p (π p) q with ha
  have hna : name p (π p) a = q := name_place _ hpq'.symm
  obtain ⟨hE, honly'⟩ := honly p p.2 q q.2 hpq'
  have hbeyond : ∀ b ≠ a, cornerPoint X.quasiRegular (X.tri.neighbourSide (t p) a).1
      (X.tri.gluingPerm (t p) a b) = pt (idx (name p (π p) b)) := fun b hb => by
    rw [cornerPoint_neighbourSide X.quasiRegular hb, hπ]
  have hshare : ∀ i ∈ nameSet idx p ∩ nameSet idx q, ∃ b, b ≠ a ∧ idx (name p (π p) b) = i :=
    fun i hi => by
      obtain ⟨hip, hiq⟩ := Finset.mem_inter.1 hi
      obtain ⟨j, hj, rfl⟩ := mem_nameSet.1 hip
      obtain ⟨j', hj', he⟩ := mem_nameSet.1 hiq
      obtain rfl := hidx he
      refine ⟨place p (π p) j', fun e => hj' ?_, by rw [name_place _ hj]⟩
      rw [← name_place (π p) hj, e, hna]
  have hw : (X.tri.neighbourSide (t p) a).1 ∈ cellsIn X.quasiRegular R :=
    hclosed _ (ht p) a fun i hi =>
      let ⟨b, hb, hbi⟩ := hshare i (hE hi)
      ⟨b, hb, by rw [hπ, hbi]⟩
  obtain ⟨c, hc, hwc⟩ := H.exists_cell _ hw
  have hsub : nameSet idx p ∩ nameSet idx q ⊆ c := fun i hi => by
    obtain ⟨b, hb, rfl⟩ := hshare i hi
    obtain ⟨l, hl, hl'⟩ := hwc.subset ⟨_, hbeyond b hb⟩
    rwa [← hpt hl']
  have hwq : (X.tri.neighbourSide (t p) a).1 = t q := by
    rcases honly' c hc hsub with rfl | rfl
    · exact absurd (eq_of_range_cornerPoint_eq H.injOn hw (ht p) (hwc.trans (htc p).symm))
        (neighbourSide_fst_ne X.quasiRegular _ a)
    · exact eq_of_range_cornerPoint_eq H.injOn hw (ht q) (hwc.trans (htc q).symm)
  rw [hwq] at hbeyond
  have hoff : ∀ b ≠ a, X.tri.gluingPerm (t p) a b = corr p q (π p) (π q) b := fun b hb => by
    have hbq : name p (π p) b ≠ q := fun e => hb (name_injective _ _ (e.trans hna.symm))
    refine name_injective (q : Fin 5) (π q) ((hpt.comp hidx) ?_)
    show pt (idx _) = pt (idx _)
    rw [← hπ q, hbeyond b hb, name_corr, Equiv.swap_apply_of_ne_of_ne (name_ne _ _ _) hbq]
  have hcorr : X.tri.gluingPerm (t p) a = corr p q (π p) (π q) := Equiv.ext fun b => by
    obtain rfl | hb := eq_or_ne b a
    · by_contra hne
      obtain ⟨d, hd⟩ := (X.tri.gluingPerm (t p) a).surjective (corr p q (π p) (π q) a)
      have hda : d ≠ a := fun e => hne (e ▸ hd)
      exact hda ((corr p q (π p) (π q)).injective ((hoff d hda).symm.trans hd))
    · exact hoff b hb
  refine ⟨Prod.ext hwq ?_, hcorr⟩
  rw [← gluingPerm_apply_self, hcorr, ha, corr_place _ _ hpq']

variable [T2Space M]

include hpt hidx in
/-- The flip with given names in a recut region. If it removes an edge, that edge is not in the
link. -/
theorem Recut.exists_flip (H : Recut T R pt faces cells X) (h2 : 1 < P.card)
    (h2' : 1 < Pᶜ.card)
    (hmem : ∀ p ∈ P, nameSet idx p ∈ cells)
    (honly : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E ⊆ nameSet idx p ∩ nameSet idx q ∧ ∀ c ∈ cells,
      nameSet idx p ∩ nameSet idx q ⊆ c → c = nameSet idx p ∨ c = nameSet idx q)
    (hclosed : ∀ t ∈ cellsIn X.quasiRegular R, ∀ a,
      (∀ i ∈ E, ∃ b, b ≠ a ∧ cornerPoint X.quasiRegular t b = pt i) →
        (X.tri.neighbourSide t a).1 ∈ cellsIn X.quasiRegular R)
    (hlink : Pᶜ.card ≤ 2 → ∀ t ∈ cellsIn X.quasiRegular R, ∀ a b, a ≠ b →
      cornerPoint X.quasiRegular t a ∈ pt '' ↑(Pᶜ.image idx) →
        cornerPoint X.quasiRegular t b ∈ pt '' ↑(Pᶜ.image idx) →
          edgeOf X.tri t a b ∉ X.linkEdges)
    (hkept : ∀ c ∈ cells, (∀ p ∈ P, c ≠ nameSet idx p) → ∃ p ∈ P, idx p ∉ c)
    (hfaces : ∀ f ∈ faces, ∃ q ∈ Pᶜ, idx q ∉ f) :
    ∃ (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4)),
      Recut T R pt faces (flipCells (P.image idx) (Pᶜ.image idx) cells) (s.flip ord) := by
  obtain ⟨Q, hQ, hQc⟩ := H.exists_patch hpt hidx hmem honly hclosed
  have hnotMem : ∀ e ∈ X.linkEdges, ¬ Q.Removed e := by
    rintro e he ⟨p, v, w, hv, hw, hvw, hsub, rfl⟩
    have hc : Pᶜ.card ≤ 2 := (card_le_card hsub).trans_eq (card_pair hvw)
    have hab : place p (Q.order p) v ≠ place p (Q.order p) w := fun e' =>
      hvw (by rw [← name_place (Q.order p) hv, e', name_place _ hw])
    have hmem' : ∀ u, u ≠ (p : Fin 5) → u ∈ Pᶜ →
        cornerPoint X.quasiRegular (Q.tet p) (place p (Q.order p) u) ∈
          pt '' ↑(Pᶜ.image idx) := fun u hu huc =>
      ⟨idx u, mem_coe.2 (Finset.mem_image_of_mem idx huc), by rw [hQc, name_place _ hu]⟩
    have heq : Pᶜ = {v, w} := eq_of_subset_of_card_le hsub (by rw [card_pair hvw]; omega)
    exact hlink hc _ (hQ p) _ _ hab (hmem' v hv (by rw [heq]; simp))
      (hmem' w hw (by rw [heq]; simp)) he
  refine ⟨⟨Q, card_pos.1 (by omega), card_pos.1 (by omega), fun _ p q hpq => ?_, hnotMem⟩,
    fun _ => 1, ?_⟩
  · have hpq' : (p : Fin 5) ≠ q := Subtype.coe_injective.ne hpq
    show cornerPoint X.quasiRegular _ _ ≠ cornerPoint X.quasiRegular _ _
    rw [hQc, hQc, name_place _ hpq'.symm, name_place _ hpq']
    exact fun e => hpq'.symm (hidx (hpt e))
  set s : X.FlipSite P := ⟨Q, _, _, _, hnotMem⟩ with hs
  have hvertex : ∀ v, s.nameVertex v = pt (idx v) := fun v => by
    obtain ⟨p, hp, hpv⟩ := exists_mem_ne h2 v
    rw [← s.cornerPoint_place (p := ⟨p, hp⟩) hpv]
    exact (hQc ⟨p, hp⟩ _).trans (by rw [name_place _ hpv.symm])
  have himage : ∀ D : Finset (Fin 5), s.nameVertex '' ↑D = pt '' ↑(D.image idx) := fun D => by
    rw [coe_image, Set.image_image]
    exact Set.image_congr fun v _ => hvertex v
  have herase : ∀ p, (P.image idx ∪ Pᶜ.image idx).erase (idx p) = nameSet idx p := fun p => by
    rw [← image_union, union_compl, nameSet, image_erase hidx]
  refine H.flip hpt s _ hQ (himage P) (himage Pᶜ) (fun c hc hcA => ?_) fun f hf => ?_
  · obtain ⟨p, hp, hpc⟩ := hkept c hc fun p hp e => hcA (Finset.mem_image.2
      ⟨idx p, Finset.mem_image_of_mem idx hp, (herase p).trans e.symm⟩)
    exact ⟨_, Finset.mem_image_of_mem idx hp, hpc⟩
  · obtain ⟨q, hq, hqf⟩ := hfaces f hf
    exact ⟨_, Finset.mem_image_of_mem idx hq, hqf⟩

end LinkedTriangulation

end SpineCalculus

end
