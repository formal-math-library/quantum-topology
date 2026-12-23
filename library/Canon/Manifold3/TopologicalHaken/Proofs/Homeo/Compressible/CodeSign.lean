/-
The orientations of the coded pieces inside the banded manifold.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.ChainSign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ListOrientation
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedSystem
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceIndecomposable

/-!
# The pieces have the orientation of the banded manifold

A piece has a tetrahedron without an end triangle, as it is no tetrahedron by itself.  The
homeomorphism of the core onto the list fixes the inside of that tetrahedron, where the chains of
the piece and of the banded list are one signed tetrahedron.  So the embedding of the interior of a
piece keeps the orientations given by the signs.

## Main results

* `LowDimensionalTopology.DiscDatum.exists_member_off_ends`.
* `LowDimensionalTopology.DiscDatum.hasOrientationSign_piece`.
-/

open AlgebraicTopology Set Topology LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (IsTetrahedronList IsTopologicalHaken tetrahedraSpace)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList mem_of_mem_componentList isTetrahedronList_componentList)
open Canon (manifoldInterior)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable {D : DiscDatum} {r : List ℕ}

/-- **A piece has a tetrahedron without an end triangle.** -/
theorem exists_member_off_ends (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hr : r ∈ tetraList D.1) {s : List Bool} {col : List ℕ}
    (hx : IsPiece (componentList (D.1.1, tetraList D.1) r, s, col)) :
    ∃ l ∈ (componentList (D.1.1, tetraList D.1) r).2,
      ∀ k : Fin D.2.1.length × Bool, ∃ j, (endCorner D.1 D.2.1 k j : ℕ) ∉ l := by
  classical
  by_contra! hall
  set e := componentList (D.1.1, tetraList D.1) r with he
  have hT := hx.isTetrahedronList
  have hinj := endCorner_injective hP hB
  -- each member is an end triangle with one more label
  have hend : ∀ l ∈ e.2, ∃ k, ∀ j, (endCorner D.1 D.2.1 k j : ℕ) ∈ l := fun l hl => hall l hl
  have hmemP : ∀ l ∈ e.2, ∃ m ∈ D.1.2, ∀ v, v ∈ l ↔ v ∈ m := fun l hl => by
    obtain ⟨m, hm, hmem, -, -⟩ := exists_member_of_mem_tetraList hP
      (mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hl)
    exact ⟨m, hm, hmem⟩
  -- two members have at most one common label
  have hone : ∀ l ∈ e.2, ∀ l' ∈ e.2, ∀ a b, a ≠ b → a ∈ l → b ∈ l → a ∈ l' → b ∈ l' →
      l = l' := by
    intro l hl l' hl' a b hab hal hbl hal' hbl'
    obtain ⟨k, hk⟩ := hend l hl
    obtain ⟨k', hk'⟩ := hend l' hl'
    obtain ⟨m, hm, hmem⟩ := hmemP l hl
    obtain ⟨m', hm', hmem'⟩ := hmemP l' hl'
    obtain ⟨hl4, hlnd, -⟩ := hT l hl
    -- one of the two labels is on the end triangle of the first
    obtain ⟨j, hj⟩ : ∃ j, (endCorner D.1 D.2.1 k j : ℕ) ∈ l' := by
      by_contra! hno
      have hsub : [(endCorner D.1 D.2.1 k 0 : ℕ), endCorner D.1 D.2.1 k 1,
          endCorner D.1 D.2.1 k 2, a, b] ⊆ l := by
        simp [hk, hal, hbl]
      have hnd : [(endCorner D.1 D.2.1 k 0 : ℕ), endCorner D.1 D.2.1 k 1,
          endCorner D.1 D.2.1 k 2, a, b].Nodup := by
        have h01 : (endCorner D.1 D.2.1 k 0 : ℕ) ≠ endCorner D.1 D.2.1 k 1 := fun h => by
          simpa using hinj k (Fin.ext h)
        have h02 : (endCorner D.1 D.2.1 k 0 : ℕ) ≠ endCorner D.1 D.2.1 k 2 := fun h => by
          simpa using hinj k (Fin.ext h)
        have h12 : (endCorner D.1 D.2.1 k 1 : ℕ) ≠ endCorner D.1 D.2.1 k 2 := fun h => by
          simpa using hinj k (Fin.ext h)
        have ha : ∀ j, (endCorner D.1 D.2.1 k j : ℕ) ≠ a := fun j h => hno j (h ▸ hal')
        have hb : ∀ j, (endCorner D.1 D.2.1 k j : ℕ) ≠ b := fun j h => hno j (h ▸ hbl')
        simp [List.nodup_cons, ha, hb, hab, h01, h02, h12]
      have := (hnd.subperm hsub).length_le
      simp [hl4] at this
    obtain rfl : k = k' := eq_of_mem_endCorner hP hB hm' ((hmem' _).1 hj) ((hmem' _).1 (hk' 0))
    obtain ⟨M, w, -, -, -, -, huniq⟩ := exists_endMember (P := D.1) hP hB k
    have h1 := huniq m hm fun j => (hmem _).1 (hk j)
    have h2 := huniq m' hm' fun j => (hmem' _).1 (hk' j)
    refine eq_of_pairwise_lt (exists_member_of_mem_tetraList hP
      (mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hl)).choose_spec.2.2.1
      (exists_member_of_mem_tetraList hP
        (mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hl')).choose_spec.2.2.1
      fun v => ?_
    rw [hmem, hmem']
    constructor <;> intro hv
    · have := Finset.ext_iff.1 (h1.trans h2.symm)
        ⟨v, Nat.lt_succ_of_le ((hP m hm).2.2 v hv).2⟩
      simpa using this.1 (by simpa using hv)
    · have := Finset.ext_iff.1 (h1.trans h2.symm)
        ⟨v, Nat.lt_succ_of_le ((hP m' hm').2.2 v hv).2⟩
      simpa using this.2 (by simpa using hv)
  -- every face of a member is a side
  have hle : ∀ l ∈ e.2, ∀ v ∈ l, v ≤ D.1.1 := fun l hl v hv => ((hT l hl).2.2 v hv).2
  have hmem : ∀ {l : List ℕ}, l ∈ tetraList e ↔ l ∈ e.2 := mem_tetraList_componentList hP hr
  have hinc : ∀ l ∈ e.2, l.Pairwise (· < ·) := fun l hl =>
    (exists_member_of_mem_tetraList hT (hmem.2 hl)).choose_spec.2.2.1
  have hM := hx.isHaken.2.2.1
  have hface : ∀ l ∈ e.2, ∀ v ∈ l, l.erase v ∈ sideList e := by
    intro l hl v hv
    set u := l.erase v
    have h3 : u.length = 3 := by
      rw [List.length_erase_of_mem hv, (hT l hl).1]
    refine (mem_sideList_iff hT).2 ⟨(hinc l hl).sublist List.erase_sublist, h3,
      fun a ha => hle l hl a (List.mem_of_mem_erase ha), Finset.card_eq_one.2 ⟨l, ?_⟩⟩
    ext m
    rw [mem_membersOver, Finset.mem_singleton]
    refine ⟨fun ⟨hm, hum⟩ => ?_, fun h => ⟨h ▸ hmem.2 hl, h ▸ List.erase_subset⟩⟩
    obtain ⟨a, b, d, hu3⟩ : ∃ a b d, u = [a, b, d] := by
      match u, h3 with
      | [a, b, d], _ => exact ⟨a, b, d, rfl⟩
    have hand : u.Nodup := ((hinc l hl).sublist List.erase_sublist).imp fun h => h.ne
    have ha : a ∈ u := by simp [hu3]
    have hb : b ∈ u := by simp [hu3]
    exact hone m (hmem.1 hm) l hl a b (fun h => by simp [hu3, h] at hand) (hum ha) (hum hb)
      (List.mem_of_mem_erase ha) (List.mem_of_mem_erase hb)
  -- so the interior is made of open tetrahedra
  let U : List ℕ → Set (manifoldInterior 3 (tetrahedraSpace e)) := fun l =>
    {p | ∀ v : Fin (D.1.1 + 1), (v : ℕ) ∈ l → 0 < (p.1 : Fin (D.1.1 + 1) → ℝ) v}
  have hUopen : ∀ l, IsOpen (U l) := fun l => by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const ((continuous_apply v).comp
        (continuous_subtype_val.comp continuous_subtype_val))
  have hUcover : ∀ p, ∃ l ∈ e.2, p ∈ U l ∧ ∀ m ∈ e.2, p ∈ U m → m = l := fun p => by
    obtain ⟨l, hl, hp⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 p.1.2
    have hsupp : ∀ v : Fin (D.1.1 + 1), (p.1 : Fin (D.1.1 + 1) → ℝ) v ≠ 0 → (v : ℕ) ∈ l :=
      fun v hv => by_contra fun h => hv (hp.2 v h)
    refine ⟨l, hl, fun v hv => (hp.1.1 v).lt_of_ne fun h0 => ?_, fun m hm hpm => ?_⟩
    · have hpu : (p.1 : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (e.1, sideList e) :=
        NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨_, hface l hl v hv, hp.1, fun w hw => by
          by_contra hwz
          exact hw ((List.mem_erase_of_ne fun h => hwz (by rw [Fin.ext h]; exact h0.symm)).2
            (hsupp w hwz))⟩
      rw [tetrahedraSpace_sideList hM, Subtype.val_injective.mem_set_image,
        hM.boundary_eq_other] at hpu
      exact (hpu : p.1 ∉ manifoldInterior 3 _) p.2
    · refine eq_of_pairwise_lt (hinc m hm) (hinc l hl) fun a => ?_
      have hsub : m ⊆ l := fun a ha => hsupp ⟨a, Nat.lt_succ_of_le (hle m hm a ha)⟩
        (hpm ⟨a, Nat.lt_succ_of_le (hle m hm a ha)⟩ ha).ne'
      exact ((show m.Nodup from (hinc m hm).imp fun h => h.ne).subperm hsub).perm_of_length_le
        (by rw [(hT l hl).1, (hT m hm).1]) |>.mem_iff
  have : CompactSpace (tetrahedraSpace e) := hx.isHaken.1
  have : ConnectedSpace (tetrahedraSpace e) := hx.isHaken.2.1
  have hpre : IsPreconnected (manifoldInterior 3 (tetrahedraSpace e)) :=
    hM.toOther.isPreconnected_manifoldInterior
  -- hence there is one tetrahedron, and the group is trivial
  obtain ⟨l₀, hl₀⟩ : ∃ l, l ∈ e.2 := by
    obtain ⟨p⟩ := (inferInstance : Nonempty (tetrahedraSpace e))
    obtain ⟨l, hl, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 p.2
    exact ⟨l, hl⟩
  obtain ⟨p₀, hp₀, hp₀i⟩ := exists_point_mem_interior hT hM (hmem.2 hl₀) s
  have honly : ∀ l ∈ e.2, l = l₀ := fun l hl => by
    obtain ⟨p, hp, hpi⟩ := exists_point_mem_interior hT hM (hmem.2 hl) s
    have : PreconnectedSpace (manifoldInterior 3 (tetrahedraSpace e)) :=
      isPreconnected_iff_preconnectedSpace.1 hpre
    have hclopen : IsClopen (U l₀) := by
      refine ⟨⟨?_⟩, hUopen l₀⟩
      have heq : (U l₀)ᶜ = ⋃ m ∈ {m | m ∈ e.2 ∧ m ≠ l₀}, U m := by
        ext q
        simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
        obtain ⟨m, hm, hqm, huniq⟩ := hUcover q
        exact ⟨fun hq => ⟨m, ⟨hm, fun h => hq (h ▸ hqm)⟩, hqm⟩, fun ⟨m', hm', hq'⟩ hq =>
          hm'.2 ((huniq m' hm'.1 hq').trans (huniq l₀ hl₀ hq).symm)⟩
      rw [heq]
      exact isOpen_biUnion fun m _ => hUopen m
    have huniv := hclopen.eq_univ ⟨⟨p₀, hp₀i⟩, hp₀⟩
    obtain ⟨m, -, -, huniq⟩ := hUcover ⟨p, hpi⟩
    exact (huniq l hl hp).trans (huniq l₀ hl₀ (huniv.ge (mem_univ _))).symm
  have hconv : (tetrahedraSpace e : Set (Fin (e.1 + 1) → ℝ)) =
      NormalSurfaces.Conjugacy.faceSet e.1 l₀ := by
    ext q
    rw [NormalSurfaces.Conjugacy.mem_tetrahedraSpace, NormalSurfaces.Conjugacy.mem_faceSet]
    exact ⟨fun ⟨l, hl, h⟩ => honly l hl ▸ h, fun h => ⟨l₀, hl₀, h⟩⟩
  have hne : (tetrahedraSpace e : Set (Fin (e.1 + 1) → ℝ)).Nonempty := ⟨_, p₀.2⟩
  have : ContractibleSpace (tetrahedraSpace e) :=
    (hconv ▸ NormalSurfaces.Conjugacy.convex_faceSet e.1 l₀ :
      Convex ℝ (tetrahedraSpace e : Set (Fin (e.1 + 1) → ℝ))).contractibleSpace hne
  have := hx.nontrivial_fundamentalGroup p₀
  exact not_nontrivial_iff_subsingleton.2 inferInstance this

/-- **The interior of a piece keeps the orientation of the banded manifold**: an embedding that
follows a homeomorphism of the core onto the list which fixes what is off the open end triangles
has sign one for the orientations given by the signs. -/
theorem hasOrientationSign_piece (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hr : r ∈ tetraList D.1)
    (hx : IsPiece (componentList (D.1.1, tetraList D.1) r,
      signsOn D (componentList (D.1.1, tetraList D.1) r), colours D))
    {Θ : (bandedDiscs hP hB).core ≃ₜ tetrahedraSpace D.1}
    (hΘ : ∀ x : (bandedDiscs hP hB).core,
      (x : tetrahedraSpace (bandedList D)).1 ∈ tetrahedraSpace D.1 →
      (∀ k, ∃ j, (x : tetrahedraSpace (bandedList D)).1 (endCorner D.1 D.2.1 k j) = 0) →
        (Θ x : Fin (D.1.1 + 1) → ℝ) = (x : tetrahedraSpace (bandedList D)).1)
    {O : singularChain (manifoldInterior 3 (tetrahedraSpace (bandedList D))) 3 →
      manifoldInterior 3 (tetrahedraSpace (bandedList D)) → Prop}
    (hO : IsOrientation O)
    (hOX : MapsOrientation (⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldInterior 3 (tetrahedraSpace (bandedList D)), tetrahedraSpace (bandedList D))) O
      fun z x => HomologousRel {x}ᶜ z (signChain (bandedList D) D.2.2.1))
    {Q : singularChain
        (manifoldInterior 3 (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r))) 3 →
      manifoldInterior 3 (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) → Prop}
    (hQ : IsOrientation Q)
    (hQe : MapsOrientation (⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldInterior 3 (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)),
        tetrahedraSpace (componentList (D.1.1, tetraList D.1) r))) Q
      fun z x => HomologousRel {x}ᶜ z (signChain (componentList (D.1.1, tetraList D.1) r)
        (signsOn D (componentList (D.1.1, tetraList D.1) r))))
    (φ : C(manifoldInterior 3 (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)),
      manifoldInterior 3 (tetrahedraSpace (bandedList D))))
    (hφ : ∀ y, ∃ z : (bandedDiscs hP hB).core, (z : tetrahedraSpace (bandedList D)) = φ y ∧
      (Θ z : Fin (D.1.1 + 1) → ℝ) = y.1.1) :
    HasOrientationSign φ Q O 1 := by
  have hT : IsTetrahedronList (componentList (D.1.1, tetraList D.1) r) := hx.isTetrahedronList
  have hM := hx.isHaken.2.2.1
  have hmem : ∀ {l : List ℕ}, l ∈ tetraList (componentList (D.1.1, tetraList D.1) r) ↔
      l ∈ (componentList (D.1.1, tetraList D.1) r).2 :=
    mem_tetraList_componentList hP hr
  obtain ⟨l, hl, hoff⟩ := exists_member_off_ends hP hB hr hx
  obtain ⟨p, hpos, hpi⟩ := exists_point_mem_interior hT hM (hmem.2 hl)
    (signsOn D (componentList (D.1.1, tetraList D.1) r))
  have hsub := piece_subset_bandedList hP hr
  let f : C(tetrahedraSpace (componentList (D.1.1, tetraList D.1) r),
      tetrahedraSpace (bandedList D)) :=
    ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  have : ConnectedSpace (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) := hx.isHaken.2.1
  have : PreconnectedSpace
      (manifoldInterior 3 (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r))) :=
    isPreconnected_iff_preconnectedSpace.1 hM.toOther.isPreconnected_manifoldInterior
  have hinj : Function.Injective φ := fun y y' h => by
    obtain ⟨z, hz, hzy⟩ := hφ y
    obtain ⟨z', hz', hzy'⟩ := hφ y'
    obtain rfl : z = z' := Subtype.ext (hz.trans ((congrArg Subtype.val h).trans hz'.symm))
    exact Subtype.ext (Subtype.ext (hzy.symm.trans hzy'))
  refine hasOrientationSign_one_of_chain three_ne_zero
    (ι := (⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldInterior 3 (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)), _)))
    (κ := (⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldInterior 3 (tetrahedraSpace (bandedList D)), _)))
    Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal hQ hO hQe hOX
    (isOpenEmbedding_of_injective_of_euclidean_charts exists_chart_manifoldInterior
      exists_chart_manifoldInterior φ.continuous hinj)
    (f := f) (inclusion_injective hsub) (q := ⟨p, hpi⟩) ?_ ?_
  · -- near the point the core is fixed
    have hlP : l ∈ tetraList D.1 := mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hl
    have hUo : ∀ᶠ y in 𝓝 (⟨p, hpi⟩ :
        manifoldInterior 3 (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r))),
        ∀ v : Fin (D.1.1 + 1), (v : ℕ) ∈ l → 0 < (y.1 : Fin (D.1.1 + 1) → ℝ) v :=
      Filter.eventually_all.2 fun v => Filter.eventually_imp_distrib_left.2 fun hv =>
        (isOpen_lt continuous_const ((continuous_apply v).comp
          (continuous_subtype_val.comp continuous_subtype_val))).mem_nhds (hpos v hv)
    filter_upwards [hUo] with y hy
    obtain ⟨z, hz, hzy⟩ := hφ y
    have hyP : (y.1 : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace D.1 :=
      ((NormalSurfaces.Haken.tetrahedraSpace_componentList_subset
        (d := (D.1.1, tetraList D.1)) hr).trans
          (tetrahedraSpace_tetraList hP).subset) y.1.2
    let w : tetrahedraSpace (bandedList D) := Set.inclusion hsub y.1
    have hw : w ∈ (bandedDiscs hP hB).core := fun ⟨q, _, hqw⟩ =>
      bandMap_notMem hP hB q ((congrArg Subtype.val hqw).symm ▸ hyP)
    have hfix : (Θ ⟨w, hw⟩ : Fin (D.1.1 + 1) → ℝ) = y.1 := hΘ ⟨w, hw⟩ hyP fun k => by
      obtain ⟨j, hj⟩ := hoff k
      refine ⟨j, ?_⟩
      obtain ⟨m, hm, hym⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 y.1.2
      have hlm : l ⊆ m := fun a ha => by_contra fun h =>
        (hy ⟨a, Nat.lt_succ_of_le ((hT l hl).2.2 a ha).2⟩ ha).ne' (hym.2 _ h)
      have hml := eq_of_subset_tetraList hT (hmem.2 hl) (hmem.2 hm) hlm
      exact hym.2 _ (hml ▸ hj)
    have hzw : z = ⟨w, hw⟩ := Θ.injective (Subtype.ext (hzy.trans hfix.symm))
    show (φ y : tetrahedraSpace (bandedList D)) = w
    rw [← hz, hzw]
  · have hlR : l ∈ tetraList (bandedList D) :=
      mem_tetraList_bandedList.2
        (.inl (mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hl))
    have h1 := (homologousRel_signChain hT (hmem.2 hl)
      (signsOn D (componentList (D.1.1, tetraList D.1) r)) hpos).singularChainPush_compl
      (f := f) (inclusion_injective hsub)
    rw [image_singleton, map_smul] at h1
    erw [push_labelSimplex
      (simplexPoint_mem_space hT (hmem.2 hl) (List.Subset.refl l) (hT l hl).1) f fun _ => rfl,
      getD_signsOn (hmem.2 hl)] at h1
    exact h1.trans (homologousRel_signChain (isTetrahedronList_bandedList hP hB) hlR D.2.2.1
      (p := f p) hpos).symm

end LowDimensionalTopology.DiscDatum
