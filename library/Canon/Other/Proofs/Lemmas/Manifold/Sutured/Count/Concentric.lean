import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Passage
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Polar
import Canon.Other.Proofs.Lemmas.Topology.SphereCylinder

/-!
# The sutures of a polar piece are concentric

Let the edge of a polar piece off the filled sutures be a sphere without finitely many punctures.
At a filled suture the two sides of the edge end at two punctures, which every ordinary suture
separates, so off these two punctures the ordinary sutures are essential circles of a cylinder,
that is levels, and the other punctures are below or above all of them. The sign of the sutures
changes at each level and is positive at the bottom and negative at the top, so the number of
levels is odd.

## Main results

* `Canon.Sutured.IsPolar.exists_isConcentric`
* `Canon.Sutured.Piece.IsConcentric.sign_mul_sign_neg`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {F : Finset Sphere2} {ψ : N → Sphere2} {g : Sphere2 → N}

/-- The ordinary sutures, component by component. -/
private def ordinaryCircles (P : Piece N) : Set (Set N) :=
  connectedComponentIn P.sutures '' (P.sutures \ P.filled)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
private theorem subset_of_mem_ordinaryCircles {C : Set N} (hC : C ∈ ordinaryCircles P) :
    C ⊆ P.sutures \ P.filled := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hf => hx.2 (P.filled_components y hf
    ((connectedComponentIn_eq hy).le (mem_connectedComponentIn hx.1)))⟩

omit [T2Space N] in
private theorem finite_ordinaryCircles (P : Piece N) : (ordinaryCircles P).Finite :=
  P.finite_sutures_components.subset (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, rfl⟩)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
private theorem eq_of_mem_ordinaryCircles {C D : Set N} (hC : C ∈ ordinaryCircles P)
    (hD : D ∈ ordinaryCircles P) {y : N} (hyC : y ∈ C) (hyD : y ∈ D) : C = D := by
  obtain ⟨p, -, rfl⟩ := hC
  obtain ⟨q, -, rfl⟩ := hD
  exact (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyD).symm

private theorem exists_circle {C : Set N} (hC : C ∈ ordinaryCircles P) :
    ∃ γ : C(Circle, N), Injective γ ∧ range γ = C := by
  obtain ⟨y, hy, rfl⟩ := hC
  obtain ⟨e⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hy.1
  exact ⟨⟨Subtype.val ∘ e.symm, continuous_subtype_val.comp e.symm.continuous⟩,
    Subtype.val_injective.comp e.symm.injective, by
      rw [ContinuousMap.coe_mk, range_comp, e.symm.surjective.range_eq, image_univ,
        Subtype.range_coe]⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
private theorem biUnion_ordinaryCircles (P : Piece N) :
    ⋃ C ∈ ordinaryCircles P, C = P.sutures \ P.filled :=
  Subset.antisymm (iUnion₂_subset fun _ hC => subset_of_mem_ordinaryCircles hC)
    fun _ hy => mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hy, mem_connectedComponentIn hy.1⟩

private theorem isClosed_sutures_sdiff_filled (P : Piece N) :
    IsClosed (P.sutures \ P.filled) := by
  rw [← biUnion_ordinaryCircles]
  refine (finite_ordinaryCircles P).isClosed_biUnion fun C hC => ?_
  obtain ⟨γ, -, rfl⟩ := exists_circle hC
  exact (isCompact_range γ.continuous).isClosed

/-- The edge off the filled sutures in the coordinates of the sphere off finitely many points. -/
private structure IsPlanarMap (P : Piece N) (F : Finset Sphere2) (ψ : N → Sphere2)
    (g : Sphere2 → N) : Prop where
  continuousOn : ContinuousOn ψ (P.edge \ P.filled)
  continuousOn_inv : ContinuousOn g (↑F)ᶜ
  mapsTo : MapsTo ψ (P.edge \ P.filled) (↑F)ᶜ
  mapsTo_inv : MapsTo g (↑F)ᶜ (P.edge \ P.filled)
  leftInvOn : LeftInvOn g ψ (P.edge \ P.filled)
  rightInvOn : LeftInvOn ψ g (↑F)ᶜ

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
private theorem exists_isPlanarMap
    (φ : ↥(P.edge \ P.filled) ≃ₜ ↥((F : Set Sphere2)ᶜ)) (hne : (P.edge \ P.filled).Nonempty) :
    ∃ ψ g, IsPlanarMap P F ψ g := by
  classical
  obtain ⟨w, hw⟩ := hne
  let ψ : N → Sphere2 := fun y => if h : y ∈ P.edge \ P.filled then φ ⟨y, h⟩ else φ ⟨w, hw⟩
  let g : Sphere2 → N := fun p => if h : p ∈ (F : Set Sphere2)ᶜ then φ.symm ⟨p, h⟩ else w
  have hψ : ∀ y, ∀ h : y ∈ P.edge \ P.filled, ψ y = φ ⟨y, h⟩ := fun y h => dif_pos h
  have hg : ∀ p, ∀ h : p ∈ (F : Set Sphere2)ᶜ, g p = φ.symm ⟨p, h⟩ := fun p h => dif_pos h
  refine ⟨ψ, g, continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp φ.continuous).congr fun y => (hψ y.1 y.2).symm),
    continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp φ.symm.continuous).congr fun p => (hg p.1 p.2).symm),
    fun y hy => hψ y hy ▸ (φ ⟨y, hy⟩).2, fun p hp => hg p hp ▸ (φ.symm ⟨p, hp⟩).2,
    fun y hy => ?_, fun p hp => ?_⟩
  · rw [hg _ (hψ y hy ▸ (φ ⟨y, hy⟩).2)]
    simp [hψ y hy]
  · rw [hψ _ (hg p hp ▸ (φ.symm ⟨p, hp⟩).2)]
    simp [hg p hp]

/-- A connected open set of the sphere without finitely many points is connected. -/
private theorem isPreconnected_sdiff_finset {W : Set Sphere2} (hW : IsOpen W)
    (hc : IsPreconnected W) (F : Finset Sphere2) : IsPreconnected (W \ (F : Set Sphere2)) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2))
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hW hc F.finite_toSet

private theorem dense_compl_finset (F : Finset Sphere2) : Dense ((F : Set Sphere2)ᶜ) := by
  have : Nontrivial Sphere2 := by
    obtain ⟨x⟩ : Nonempty Sphere2 := inferInstance
    exact ⟨x, -x, ne_neg_of_mem_unit_sphere ℝ x⟩
  rw [compl_eq_univ_sdiff]
  exact dense_univ.sdiff_finite F.finite_toSet

namespace IsPlanarMap

variable (hψ : IsPlanarMap P F ψ g)
include hψ

omit [T2Space N] in
/-- Open sets of the sphere are open in the edge. -/
private theorem exists_isOpen_preimage {O : Set Sphere2} (hO : IsOpen O) :
    ∃ U, IsOpen U ∧ (P.edge \ P.filled) ∩ ψ ⁻¹' O = P.edge ∩ U ∧
      (P.edge \ P.filled) ∩ ψ ⁻¹' O = (P.edge \ P.filled) ∩ U := by
  obtain ⟨u, hu, hue⟩ := continuousOn_iff'.1 hψ.continuousOn O hO
  refine ⟨u \ P.filled, hu.sdiff P.isClosed_filled, ?_, ?_⟩ <;>
  · rw [inter_comm _ (ψ ⁻¹' O), hue]
    ext y
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto

omit [T2Space N] in
/-- A puncture is where the edge comes near some filled suture. -/
private theorem exists_filled_near {p : Sphere2} (hp : p ∈ F) :
    ∃ x ∈ P.filled, ∀ W ∈ 𝓝 p, ∀ U ∈ 𝓝 x, ∃ q ∈ W, q ∉ F ∧ g q ∈ U := by
  have : (𝓝[(F : Set Sphere2)ᶜ] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (dense_compl_finset F p)
  have hle : map g (𝓝[(F : Set Sphere2)ᶜ] p) ≤ 𝓟 (P.edge \ P.filled) :=
    tendsto_principal.2 (eventually_nhdsWithin_of_forall hψ.mapsTo_inv)
  obtain ⟨x, hx, hcx⟩ := P.isCompact_edge.exists_clusterPt
    (hle.trans (principal_mono.2 sdiff_subset))
  have hnear : ∀ W ∈ 𝓝 p, ∀ U ∈ 𝓝 x, ∃ q ∈ W, q ∉ F ∧ g q ∈ U := fun W hW U hU => by
    obtain ⟨_, hyU, q, hq, rfl⟩ := clusterPt_iff_nonempty.1 hcx hU
      (image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds hW) self_mem_nhdsWithin))
    exact ⟨q, hq.1, hq.2, hyU⟩
  refine ⟨x, by_contra fun hxf => ?_, hnear⟩
  obtain ⟨A, B, hA, hB, hpA, hxB, hd⟩ := t2_separation
    (fun e : p = ψ x => hψ.mapsTo ⟨hx, hxf⟩ (e ▸ hp))
  obtain ⟨U, hU, -, hUe⟩ := hψ.exists_isOpen_preimage hB
  obtain ⟨q, hqA, hqF, hqU⟩ := hnear A (hA.mem_nhds hpA) U
    (hU.mem_nhds (hUe.subset ⟨⟨hx, hxf⟩, hxB⟩).2)
  have hqB : g q ∈ ψ ⁻¹' B := (hUe.superset ⟨hψ.mapsTo_inv hqF, hqU⟩).2
  rw [mem_preimage, hψ.rightInvOn hqF] at hqB
  exact disjoint_left.1 hd hqA hqB

omit [IsManifold (𝓡 3) ∞ N] in
/-- A side of the edge at a filled suture ends at a puncture. -/
private theorem exists_puncture {S : Set N} (hS : S ⊆ P.edge \ P.filled) {x : N}
    (hx : x ∈ P.filled) (hcl : x ∈ closure S) : ∃ p ∈ F, p ∈ closure (ψ '' S) := by
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (map ψ (𝓝[S] x))
  refine ⟨p, by_contra fun hpF => ?_, mem_closure_iff_clusterPt.2
    (hp.mono (le_principal_iff.2 (image_mem_map self_mem_nhdsWithin)))⟩
  have hc : ContinuousAt g p := hψ.continuousOn_inv.continuousAt
    (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hpF)
  have hgp : ClusterPt (g p) (map g (map ψ (𝓝[S] x))) := hp.map hc tendsto_map
  have he : map g (map ψ (𝓝[S] x)) = 𝓝[S] x := by
    rw [Filter.map_map]
    exact (map_congr (eventually_nhdsWithin_of_forall fun y hy => hψ.leftInvOn (hS hy))).trans
      map_id
  rw [he] at hgp
  exact (hψ.mapsTo_inv hpF).2 (eq_of_nhds_neBot (hgp.mono nhdsWithin_le_nhds).neBot ▸ hx)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The image of an ordinary suture cuts the sphere, and the edge with it. -/
private theorem not_isPreconnected_sdiff {γ : Circle → N} (hγ : Continuous γ) (hi : Injective γ)
    (hE : range γ ⊆ P.edge \ P.filled) (hF : F.Nonempty) :
    ¬ IsPreconnected ((P.edge \ P.filled) \ range γ) := fun hpre => by
  obtain ⟨a, ha⟩ := hF
  have hc : Continuous (ψ ∘ γ) :=
    hψ.continuousOn.comp_continuous hγ fun u => hE (mem_range_self u)
  refine not_isPreconnected_compl_circle_sphere hc
    (fun u v h => hi (hψ.leftInvOn.injOn (hE (mem_range_self u)) (hE (mem_range_self v)) h))
    (n := a) (fun ⟨u, hu⟩ => hψ.mapsTo (hE (mem_range_self u))
      (show (ψ ∘ γ) u ∈ F from hu.symm ▸ ha)) ?_
  have ho : IsOpen (range (ψ ∘ γ))ᶜ := (isCompact_range hc).isClosed.isOpen_compl
  refine (hpre.image ψ (hψ.continuousOn.mono sdiff_subset)).subset_closure ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩ ⟨u, hu⟩
    exact hy.2 ⟨u, hψ.leftInvOn.injOn (hE (mem_range_self u)) hy.1 hu⟩
  · refine (dense_compl_finset F).open_subset_closure_inter ho |>.trans (closure_mono ?_)
    rintro p ⟨hpR, hpF⟩
    refine ⟨g p, ⟨hψ.mapsTo_inv hpF, fun ⟨u, hu⟩ => hpR ⟨u, ?_⟩⟩, hψ.rightInvOn hpF⟩
    rw [comp_apply, hu, hψ.rightInvOn hpF]

/-- At a filled suture the edge has two sides, which no connected set off an ordinary suture
meets both. -/
private theorem exists_sides [SigmaCompactSpace N] (hpol : IsPolar P) {x : N}
    (hx : x ∈ P.filled) :
    ∃ Sp Sm : Set N, (∀ y ∈ Sp, y ∈ P.edge \ P.filled ∧ 0 < P.sign y) ∧
      (∀ y ∈ Sm, y ∈ P.edge \ P.filled ∧ P.sign y < 0) ∧ x ∈ closure Sp ∧ x ∈ closure Sm ∧
      (∃ U ∈ 𝓝 x, (P.edge \ P.filled) ∩ U ⊆ Sp ∪ Sm) ∧
      ∀ C ∈ ordinaryCircles P, ∀ T, IsPreconnected T → T ⊆ (P.edge \ P.filled) \ C →
        (T ∩ Sp).Nonempty → (T ∩ Sm).Nonempty → False := by
  have hxs := P.filled_subset hx
  obtain ⟨U, hU, Sp, hSp, hSpc, hSpp, hUSp, hclp⟩ :=
    P.exists_nhds_isPreconnected_part (a := 1) abs_one hxs
  obtain ⟨U', hU', Sm, hSm, hSmc, hSmp, hUSm, hclm⟩ :=
    P.exists_nhds_isPreconnected_part (a := -1) (by simp) hxs
  have hp : ∀ y ∈ Sp, y ∈ P.edge \ P.filled ∧ 0 < P.sign y := fun y hy => by
    have h := hSpp y hy
    rw [one_mul] at h
    exact ⟨⟨hSp hy, fun hf => h.ne' (P.filled_subset hf).2⟩, h⟩
  have hm : ∀ y ∈ Sm, y ∈ P.edge \ P.filled ∧ P.sign y < 0 := fun y hy => by
    have h : P.sign y < 0 := by linarith [hSmp y hy]
    exact ⟨⟨hSm hy, fun hf => h.ne (P.filled_subset hf).2⟩, h⟩
  have hxp : x ∈ closure Sp := hclp x (mem_of_mem_nhds hU) hxs.1 (by rw [hxs.2, mul_zero])
  have hxm : x ∈ closure Sm := hclm x (mem_of_mem_nhds hU') hxs.1 (by rw [hxs.2, mul_zero])
  -- the ordinary sutures stay away
  have hS := isClosed_sutures_sdiff_filled P
  have hV : U ∩ U' ∩ (P.sutures \ P.filled)ᶜ ∈ 𝓝 x :=
    inter_mem (inter_mem hU hU') (hS.isOpen_compl.mem_nhds fun h => h.2 hx)
  have hcov : (P.edge \ P.filled) ∩ (U ∩ U' ∩ (P.sutures \ P.filled)ᶜ) ⊆ Sp ∪ Sm := by
    rintro y ⟨hy, ⟨hyU, hyU'⟩, hyS⟩
    rcases lt_trichotomy (P.sign y) 0 with h | h | h
    · exact Or.inr (hUSm y hyU' hy.1 (by linarith))
    · exact absurd ⟨⟨hy.1, h⟩, hy.2⟩ hyS
    · exact Or.inl (hUSp y hyU hy.1 (by linarith))
  refine ⟨Sp, Sm, hp, hm, hxp, hxm, ⟨_, hV, hcov⟩, fun C hC T hT hTC hTp hTm => ?_⟩
  have hC' : ∀ y ∈ Sp ∪ Sm, y ∈ (P.edge \ P.filled) \ C := by
    rintro y (hy | hy)
    · exact ⟨(hp y hy).1, fun h =>
        (hp y hy).2.ne' (subset_of_mem_ordinaryCircles hC h).1.2⟩
    · exact ⟨(hm y hy).1, fun h =>
        (hm y hy).2.ne (subset_of_mem_ordinaryCircles hC h).1.2⟩
  obtain ⟨γ, hγi, hγr⟩ := exists_circle hC
  refine hψ.not_isPreconnected_sdiff γ.continuous hγi
    (hγr.subset.trans fun y hy =>
      ⟨(subset_of_mem_ordinaryCircles hC hy).1.1, (subset_of_mem_ordinaryCircles hC hy).2⟩)
    ((hψ.exists_puncture (fun y hy => (hp y hy).1) hx hxp).imp fun _ => And.left) ?_
  rw [hγr]
  obtain ⟨v, hv, rfl⟩ := hC
  -- all parts come near the filled suture, so both sides and the set make all of it connected
  obtain ⟨p, hpT, hpSp⟩ := hTp
  have hA : IsPreconnected (T ∪ Sp ∪ Sm) :=
    (hT.union p hpT hpSp hSpc).union' (hTm.mono fun q hq => ⟨Or.inl hq.1, hq.2⟩) hSmc
  have hAsub : T ∪ Sp ∪ Sm ⊆ (P.edge \ P.filled) \ connectedComponentIn P.sutures v :=
    union_subset (union_subset hTC fun y hy => hC' y (Or.inl hy)) fun y hy => hC' y (Or.inr hy)
  refine isPreconnected_of_forall p fun y hy => ⟨_, union_subset hAsub
    (connectedComponentIn_subset _ y), Or.inl (Or.inl (Or.inl hpT)),
    Or.inr (mem_connectedComponentIn hy), hA.union' ?_ isPreconnected_connectedComponentIn⟩
  have hcl := hpol v hv y ⟨hy.1.1, fun h => h.elim hy.1.2 hy.2⟩ hx
  rw [← sdiff_sdiff] at hcl
  obtain ⟨w, hwV, hwK⟩ := mem_closure_iff_nhds.1 hcl _ hV
  rcases hcov ⟨(connectedComponentIn_subset _ _ hwK).1, hwV⟩ with h | h
  exacts [⟨w, Or.inl (Or.inr h), hwK⟩, ⟨w, Or.inr h, hwK⟩]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Sets at a filled suture that no connected set off an ordinary suture meets both lie on either
side of every level. -/
private theorem across {H : Circle × ℝ → Sphere2} (hH : Topology.IsOpenEmbedding H) {C : Set N}
    {c : ℝ} (hlev : H '' (univ ×ˢ {c}) = ψ '' C) {Sp Sm : Set N}
    (hs : ∀ T, IsPreconnected T → T ⊆ (P.edge \ P.filled) \ C →
      (T ∩ Sp).Nonempty → (T ∩ Sm).Nonempty → False)
    {p q : N} (hp : p ∈ P.edge \ P.filled) (hq : q ∈ P.edge \ P.filled) (hpS : p ∈ Sp)
    (hqS : q ∈ Sm) {sp sq : Circle × ℝ} (hsp : H sp = ψ p) (hsq : H sq = ψ q) :
    (sp.2 < c → ¬ sq.2 < c) ∧ (c < sp.2 → ¬ c < sq.2) := by
  have key : ∀ I : Set ℝ, IsOpen I → IsPreconnected I → c ∉ I → sp.2 ∈ I → sq.2 ∈ I →
      False := fun I hI hIc hcI h₁ h₂ => by
    have hWo : IsOpen (H '' (univ ×ˢ I)) := hH.isOpenMap _ (isOpen_univ.prod hI)
    refine hs (g '' (H '' (univ ×ˢ I) \ F)) ((isPreconnected_sdiff_finset hWo
      ((isPreconnected_univ.prod hIc).image _ hH.continuous.continuousOn) F).image g
        (hψ.continuousOn_inv.mono fun w hw => hw.2)) ?_
      ⟨p, ⟨ψ p, ⟨⟨sp, ⟨trivial, h₁⟩, hsp⟩, hψ.mapsTo hp⟩, hψ.leftInvOn hp⟩, hpS⟩
      ⟨q, ⟨ψ q, ⟨⟨sq, ⟨trivial, h₂⟩, hsq⟩, hψ.mapsTo hq⟩, hψ.leftInvOn hq⟩, hqS⟩
    rintro _ ⟨_, ⟨⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩, hwF⟩, rfl⟩
    refine ⟨hψ.mapsTo_inv hwF, fun hC => ?_⟩
    obtain ⟨⟨θ', t'⟩, ⟨-, ht'⟩, e⟩ :
        H (θ, t) ∈ H '' (univ ×ˢ {c}) := hlev ▸ ⟨_, hC, hψ.rightInvOn hwF⟩
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (hH.injective e)
    exact hcI (mem_singleton_iff.1 ht' ▸ ht)
  exact ⟨fun h₁ h₂ => key (Iio _) isOpen_Iio isPreconnected_Iio (lt_irrefl (a := c)) h₁ h₂,
    fun h₁ h₂ => key (Ioi _) isOpen_Ioi isPreconnected_Ioi (lt_irrefl (a := c)) h₁ h₂⟩

/-- Two punctures that every ordinary suture separates. -/
private theorem exists_poles [SigmaCompactSpace N] (hpol : IsPolar P)
    (hne : P.filled.Nonempty) :
    ∃ a ∈ F, ∃ b ∈ F, (∀ W ∈ 𝓝 a, ∃ y ∈ P.edge \ P.filled, 0 < P.sign y ∧ ψ y ∈ W) ∧
      (∀ W ∈ 𝓝 b, ∃ y ∈ P.edge \ P.filled, P.sign y < 0 ∧ ψ y ∈ W) ∧
      ∀ C ∈ ordinaryCircles P, a ∉ connectedComponentIn (ψ '' C)ᶜ b := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨Sp, Sm, hSp, hSm, hzp, hzm, -, hsep⟩ := hψ.exists_sides hpol hz
  obtain ⟨a, ha, haSp⟩ := hψ.exists_puncture (fun y hy => (hSp y hy).1) hz hzp
  obtain ⟨b, hb, hbSm⟩ := hψ.exists_puncture (fun y hy => (hSm y hy).1) hz hzm
  refine ⟨a, ha, b, hb, fun W hW => ?_, fun W hW => ?_, fun C hC hab => ?_⟩
  · obtain ⟨_, hy, y, hyS, rfl⟩ := mem_closure_iff_nhds.1 haSp W hW
    exact ⟨y, (hSp y hyS).1, (hSp y hyS).2, hy⟩
  · obtain ⟨_, hy, y, hyS, rfl⟩ := mem_closure_iff_nhds.1 hbSm W hW
    exact ⟨y, (hSm y hyS).1, (hSm y hyS).2, hy⟩
  have hCE : C ⊆ P.edge \ P.filled := fun y hy =>
    ⟨(subset_of_mem_ordinaryCircles hC hy).1.1, (subset_of_mem_ordinaryCircles hC hy).2⟩
  obtain ⟨γ, -, rfl⟩ := exists_circle hC
  have ho : IsOpen (ψ '' range γ)ᶜ := ((isCompact_range γ.continuous).image_of_continuousOn
    (hψ.continuousOn.mono hCE)).isClosed.isOpen_compl
  set W := connectedComponentIn (ψ '' range γ)ᶜ b
  have hmeet : ∀ {S : Set N} {p : Sphere2}, S ⊆ P.edge \ P.filled → p ∈ W →
      p ∈ closure (ψ '' S) → ((g '' (W \ F)) ∩ S).Nonempty := fun {S p} hS hp hcl => by
    obtain ⟨_, hqW, y, hy, rfl⟩ := mem_closure_iff.1 hcl W ho.connectedComponentIn hp
    exact ⟨y, ⟨ψ y, ⟨hqW, hψ.mapsTo (hS hy)⟩, hψ.leftInvOn (hS hy)⟩, hy⟩
  refine hsep _ hC (g '' (W \ F)) ((isPreconnected_sdiff_finset ho.connectedComponentIn
    isPreconnected_connectedComponentIn F).image g (hψ.continuousOn_inv.mono fun q hq => hq.2))
    ?_ (hmeet (fun y hy => (hSp y hy).1) hab haSp)
    (hmeet (fun y hy => (hSm y hy).1) (mem_connectedComponentIn ?_) hbSm)
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hψ.mapsTo_inv hq.2, fun hC =>
      connectedComponentIn_subset _ _ hq.1 ⟨g q, hC, hψ.rightInvOn hq.2⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact hψ.mapsTo (hCE hy) hb

/-- Off two punctures that all of them separate the ordinary sutures are levels of a cylinder with
these punctures at its ends. -/
private theorem exists_levels {a b : Sphere2} (hab : a ≠ b) (ha : a ∈ F) (hb : b ∈ F)
    (hsep : ∀ C ∈ ordinaryCircles P, a ∉ connectedComponentIn (ψ '' C)ᶜ b) :
    ∃ (H : Circle × ℝ → Sphere2) (c : ordinaryCircles P → ℝ), Topology.IsOpenEmbedding H ∧
      Injective c ∧ (∀ q ∉ F, q ∈ range H) ∧ (∀ C, H '' (univ ×ˢ {c C}) = ψ '' (C : Set N)) ∧
      (∀ t, ∀ᶠ q in 𝓝 a, q ∈ range H → q ∈ H '' (univ ×ˢ Iio t)) ∧
      ∀ t, ∀ᶠ q in 𝓝 b, q ∈ range H → q ∈ H '' (univ ×ˢ Ioi t) := by
  classical
  have := (finite_ordinaryCircles P).fintype
  choose γ hγi hγr using fun C : ordinaryCircles P => exists_circle C.2
  have hγE : ∀ C u, γ C u ∈ P.edge \ P.filled := fun C u =>
    have h := subset_of_mem_ordinaryCircles C.2 (hγr C ▸ mem_range_self u)
    ⟨h.1.1, h.2⟩
  have hψγ : ∀ C, range (ψ ∘ γ C) = ψ '' (C : Set N) := fun C => by rw [range_comp, hγr]
  obtain ⟨κ, hκ, hκr, hκa, hκb, hκn⟩ := Sphere2.exists_cylinder hab
  have hmem : ∀ C u, (ψ ∘ γ C) u ∈ range κ := fun C u => by
    rw [hκr]
    rintro (e | e)
    exacts [hψ.mapsTo (hγE C u) (show (ψ ∘ γ C) u ∈ F from e.symm ▸ ha),
      hψ.mapsTo (hγE C u) (show (ψ ∘ γ C) u ∈ F from (mem_singleton_iff.1 e).symm ▸ hb)]
  let J : ordinaryCircles P → C(Circle, Circle × ℝ) := fun C =>
    ⟨fun u => hκ.isEmbedding.toHomeomorph.symm ⟨_, hmem C u⟩,
      hκ.isEmbedding.toHomeomorph.symm.continuous.comp
        ((hψ.continuousOn.comp_continuous (γ C).continuous (hγE C)).subtype_mk _)⟩
  have hκJ : ∀ C, κ ∘ J C = ψ ∘ γ C := fun C => funext fun u => congrArg Subtype.val
    (hκ.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem C u⟩)
  have hJi : ∀ C, Injective (J C) := fun C u w e => hγi C (hψ.leftInvOn.injOn
    (hγE C u) (hγE C w)
    (by rw [← comp_apply (f := ψ), ← hκJ, comp_apply, e, ← comp_apply (f := κ), hκJ]; rfl))
  have hdisj : ∀ C D : ordinaryCircles P, C ≠ D → Disjoint (range (J C)) (range (J D)) := by
    intro C D hCD
    refine (disjoint_image_iff hκ.injective).1 ?_
    rw [← range_comp, ← range_comp, hκJ, hκJ, disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨w, e⟩
    refine hCD (Subtype.ext (eq_of_mem_ordinaryCircles C.2 D.2 (hγr C ▸ mem_range_self u) ?_))
    rw [← hψ.leftInvOn.injOn (hγE D w) (hγE C u) e]
    exact hγr D ▸ mem_range_self w
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_iUnion fun C => isCompact_range (continuous_snd.comp (J C).continuous)).isBounded
  set R := max M 0 + 1 with hR
  obtain ⟨G, hG, c, hc⟩ := exists_isBandShear_levels (lo := -R) (hi := R)
    (by linarith [le_max_right M 0]) Finset.univ J (fun C _ => hJi C)
    (fun C _ u => by
      have := abs_le.1 (hM _ (mem_iUnion.2 ⟨C, u, rfl⟩))
      simp only [comp_apply] at this
      constructor <;> linarith [le_max_left M 0])
    (fun C _ => hκn (J C) (hJi C) (by rw [hκJ, hψγ]; exact hsep C C.2))
    (fun C _ D _ h => hdisj C D h)
  let H : Circle × ℝ → Sphere2 := κ ∘ G
  have hH : Topology.IsOpenEmbedding H := hκ.comp G.isOpenEmbedding
  have hHr : range H = {a, b}ᶜ := by rw [range_comp, G.surjective.range_eq, image_univ, hκr]
  have hlev : ∀ C, H '' (univ ×ˢ {c C}) = κ '' range (J C) := fun C => by
    rw [image_comp, (hc C (Finset.mem_univ C)).2]
  obtain ⟨Q, hQ⟩ := hG.exists_top
  refine ⟨H, c, hH, fun C D e => by_contra fun hne => ?_, fun q hq => ?_,
    fun C => by rw [hlev, ← range_comp, hκJ, hψγ], fun t => ?_, fun t => ?_⟩
  · have h1 : H (1, c C) ∈ κ '' range (J C) := hlev C ▸ mem_image_of_mem H ⟨trivial, rfl⟩
    have h2 : H (1, c C) ∈ κ '' range (J D) := hlev D ▸ mem_image_of_mem H ⟨trivial, e⟩
    exact disjoint_left.1 ((disjoint_image_iff hκ.injective).2 (hdisj C D hne)) h1 h2
  · rw [hHr]
    rintro (rfl | rfl)
    exacts [hq ha, hq hb]
  · refine Sphere2.eventually_mem_image_of_end hH.continuous hab (fun h' => ?_) fun U hU => ?_
    · simpa using hHr.subset h'
    obtain ⟨t₁, ht₁⟩ := hκb U hU
    refine ⟨Icc t (max t₁ R), isCompact_Icc, fun x hx hx' => ?_⟩
    have h' : max t₁ R < x.2 := lt_of_not_ge fun h' => hx' ⟨not_lt.1 hx, h'⟩
    show κ (G x) ∈ U
    rw [hQ _ ((le_max_right t₁ R).trans h'.le)]
    exact ht₁ (Q x.1, x.2) ((le_max_left t₁ R).trans_lt h')
  · refine Sphere2.eventually_mem_image_of_end hH.continuous hab.symm (fun h' => ?_) fun U hU => ?_
    · simpa using hHr.subset h'
    obtain ⟨t₁, ht₁⟩ := hκa U hU
    refine ⟨Icc (min t₁ (-R)) t, isCompact_Icc, fun x hx hx' => ?_⟩
    have h' : x.2 < min t₁ (-R) := lt_of_not_ge fun h' => hx' ⟨h', not_lt.1 hx⟩
    show κ (G x) ∈ U
    rw [hG.apply_of_le x (h'.le.trans (min_le_right _ _))]
    exact ht₁ x (h'.trans_le (min_le_left _ _))

/-- **Coordinates of a polar piece**: off two punctures the ordinary sutures are levels of a
cylinder, every other puncture is below or above all of them, and the sign is somewhere positive
arbitrarily far down and negative arbitrarily far up. -/
private theorem exists_coordinates [SigmaCompactSpace N] (hpol : IsPolar P)
    (hne : P.filled.Nonempty) (hj : ¬ IsPreconnected (P.sutures \ P.filled)) :
    ∃ (H : Circle × ℝ → Sphere2) (n : ℕ) (h : Fin n → ℝ), Topology.IsOpenEmbedding H ∧
      2 ≤ n ∧ StrictMono h ∧ (∀ q ∉ F, q ∈ range H) ∧
      ψ '' (P.sutures \ P.filled) = H '' (univ ×ˢ range h) ∧
      (∀ θ t, H (θ, t) ∈ F → (∀ i, t < h i) ∨ ∀ i, h i < t) ∧
      (∀ c, ∃ y ∈ P.edge \ P.filled, 0 < P.sign y ∧ ψ y ∈ H '' (univ ×ˢ Iio c)) ∧
      ∀ c, ∃ y ∈ P.edge \ P.filled, P.sign y < 0 ∧ ψ y ∈ H '' (univ ×ˢ Ioi c) := by
  classical
  obtain ⟨a, ha, b, hb, haP, hbN, hsep⟩ := hψ.exists_poles hpol hne
  obtain ⟨v, hv⟩ : (P.sutures \ P.filled).Nonempty := nonempty_iff_ne_empty.2 fun h => hj (by
    rw [h]; exact isPreconnected_empty)
  let C₀ : ordinaryCircles P := ⟨_, mem_image_of_mem _ hv⟩
  have hab : a ≠ b := fun e => hsep C₀ C₀.2 (by
    rw [e]
    refine mem_connectedComponentIn fun ⟨y, hy, hye⟩ => hψ.mapsTo
      ⟨(subset_of_mem_ordinaryCircles C₀.2 hy).1.1, (subset_of_mem_ordinaryCircles C₀.2 hy).2⟩ ?_
    exact hye.symm ▸ hb)
  obtain ⟨H, c, hH, hci, hHF, hlev, hlow, hhigh⟩ := hψ.exists_levels hab ha hb hsep
  have := (finite_ordinaryCircles P).fintype
  set L := Finset.univ.image c with hL
  let h : Fin L.card → ℝ := fun i => L.orderEmbOfFin rfl i
  have hrange : range h = range c := by
    rw [show range h = range (L.orderEmbOfFin rfl) from rfl, Finset.range_orderEmbOfFin, hL]
    simp
  have hn : 2 ≤ L.card := by
    by_contra hlt
    rw [hL, Finset.card_image_of_injective _ hci, Finset.card_univ] at hlt
    have : Subsingleton (ordinaryCircles P) := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    refine hj (isPreconnected_of_forall v fun y hy => ⟨(C₀ : Set N),
      subset_of_mem_ordinaryCircles C₀.2, mem_connectedComponentIn hv.1, ?_,
      isPreconnected_connectedComponentIn⟩)
    rw [show C₀ = ⟨_, mem_image_of_mem _ hy⟩ from Subsingleton.elim _ _]
    exact mem_connectedComponentIn hy.1
  refine ⟨H, L.card, h, hH, hn, (L.orderEmbOfFin rfl).strictMono, hHF, ?_, fun θ t hp => ?_,
    fun t => ?_, fun t => ?_⟩
  · rw [hrange, ← iUnion_singleton_eq_range, prod_iUnion, image_iUnion]
    simp only [hlev]
    rw [← image_iUnion, ← biUnion_ordinaryCircles, biUnion_eq_iUnion]
  · by_contra! hbad
    obtain ⟨⟨i, hi⟩, k, hk⟩ := hbad
    obtain ⟨C, hC⟩ := hrange.subset (mem_range_self i)
    obtain ⟨D, hD⟩ := hrange.subset (mem_range_self k)
    have ht : ∀ C, t ≠ c C := fun C e => by
      obtain ⟨y, hy, hye⟩ := (hlev C).subset ⟨(θ, t), ⟨trivial, e⟩, rfl⟩
      have := subset_of_mem_ordinaryCircles C.2 hy
      exact hψ.mapsTo ⟨this.1.1, this.2⟩ (hye ▸ hp)
    have hlt : t ∈ Ioo (c C) (c D) :=
      ⟨((hC.symm ▸ hi : c C ≤ t)).lt_of_ne (ht C).symm,
        ((hD.symm ▸ hk : t ≤ c D)).lt_of_ne (ht D)⟩
    -- a point near the puncture is on a side at a filled suture, and the other side is beyond
    obtain ⟨x, hx, hnear⟩ := hψ.exists_filled_near hp
    obtain ⟨Sp, Sm, hSp, hSm, hxp, hxm, ⟨U, hU, hUS⟩, hsep'⟩ := hψ.exists_sides hpol hx
    obtain ⟨_, ⟨⟨θq, tq⟩, ⟨-, htq⟩, rfl⟩, hqF, hqU⟩ := hnear (H '' (univ ×ˢ Ioo (c C) (c D)))
      ((hH.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds ⟨(θ, t), ⟨trivial, hlt⟩, rfl⟩) U hU
    have hqE := hψ.mapsTo_inv hqF
    have hqH : H (θq, tq) = ψ (g (H (θq, tq))) := (hψ.rightInvOn hqF).symm
    rcases hUS ⟨hqE, hqU⟩ with hq | hq
    · obtain ⟨w, hw⟩ : Sm.Nonempty := closure_nonempty_iff.1 ⟨x, hxm⟩
      obtain ⟨⟨θw, tw⟩, hwH⟩ := hHF _ (hψ.mapsTo (hSm w hw).1)
      have key := fun E : ordinaryCircles P =>
        hψ.across hH (hlev E) (hsep' E E.2) hqE (hSm w hw).1 hq hw hqH hwH
      have h₁ := (key D).1 htq.2
      have h₂ := (key C).2 htq.1
      simp only [not_lt] at h₁ h₂
      linarith [htq.1, htq.2]
    · obtain ⟨w, hw⟩ : Sp.Nonempty := closure_nonempty_iff.1 ⟨x, hxp⟩
      obtain ⟨⟨θw, tw⟩, hwH⟩ := hHF _ (hψ.mapsTo (hSp w hw).1)
      have key := fun E : ordinaryCircles P =>
        hψ.across hH (hlev E) (hsep' E E.2) (hSp w hw).1 hqE hw hq hwH hqH
      rcases lt_or_ge tw (c D) with h' | h'
      · exact (key D).1 h' htq.2
      · exact (key C).2 (by linarith [htq.1, htq.2]) htq.1
  · obtain ⟨y, hy, hpos, hyW⟩ := haP _ (hlow t)
    exact ⟨y, hy, hpos, hyW (hHF _ (hψ.mapsTo hy))⟩
  · obtain ⟨y, hy, hneg, hyW⟩ := hbN _ (hhigh t)
    exact ⟨y, hy, hneg, hyW (hHF _ (hψ.mapsTo hy))⟩

end IsPlanarMap

omit [T2Space N] in
/-- The sign changes at each circle. -/
theorem Piece.IsConcentric.sign_mul_sign_neg [SigmaCompactSpace N] {j : ℕ}
    {band : Circle × ℝ → N} {inner outer : Set N} (h : P.IsConcentric j band inner outer) {k : ℕ}
    (hk : k < j) :
    P.sign (band (1, (k : ℝ) + 1 / 2)) * P.sign (band (1, (k : ℝ) + 3 / 2)) < 0 := by
  obtain ⟨U, hU, hUe⟩ := h.exists_isOpen_band (isOpen_Ioo (a := (k : ℝ)) (b := k + 2))
  have hxm : band (1, (k : ℝ) + 1) ∈ band '' (univ ×ˢ Ioo (k : ℝ) (k + 2)) :=
    mem_image_of_mem _ ⟨trivial, by linarith, by linarith⟩
  have hxs : band (1, (k : ℝ) + 1) ∈ P.sutures \ P.filled := h.sutures_eq.superset
    ⟨(1, (k : ℝ) + 1), ⟨trivial, k + 1, by omega, hk, by push_cast; rfl⟩, rfl⟩
  have hgap : ∀ a : ℝ, |a| = 1 → ∃ θ t, t ∈ Ioo (k : ℝ) (k + 2) ∧ t ≠ k + 1 ∧
      0 < a * P.sign (band (θ, t)) := fun a ha => by
    obtain ⟨V, hV, S, hSE, -, hSp, -, hcl⟩ := P.exists_nhds_isPreconnected_part ha hxs.1
    obtain ⟨w, hwU, hwS⟩ := mem_closure_iff.1 (hcl _ (mem_of_mem_nhds hV) hxs.1.1
      (by rw [hxs.1.2, mul_zero])) U hU (hUe.subset hxm).2
    obtain ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩ := hUe.superset ⟨hSE hwS, hwU⟩
    refine ⟨θ, t, ht, fun e => ?_, hSp _ hwS⟩
    have := hSp _ hwS
    rw [(h.sutures_eq.superset ⟨(θ, t), ⟨trivial, k + 1, by omega, hk,
      by rw [e]; push_cast; rfl⟩, rfl⟩).1.2, mul_zero] at this
    exact this.false
  obtain ⟨θ, t, ht, htne, hpos⟩ := hgap 1 abs_one
  obtain ⟨θ', t', ht', htne', hneg⟩ := hgap (-1) (by simp)
  have hsame : ∀ {θ : Circle} {s : ℝ}, s ∈ Ioo (k : ℝ) (k + 1) →
      0 < P.sign (band (θ, s)) * P.sign (band (1, (k : ℝ) + 1 / 2)) := fun {θ s} hs =>
    h.sign_mul_pos isPreconnected_Ioo (fun r hr i _ _ e => by
      have h₁ : k < i := by exact_mod_cast (e ▸ hr.1 : (k : ℝ) < i)
      have h₂ : i < k + 1 := by exact_mod_cast (e ▸ hr.2 : (i : ℝ) < k + 1)
      omega) ⟨_, ⟨trivial, hs⟩, rfl⟩
      ⟨(1, (k : ℝ) + 1 / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩
  have hsame' : ∀ {θ : Circle} {s : ℝ}, s ∈ Ioo ((k : ℝ) + 1) (k + 2) →
      0 < P.sign (band (θ, s)) * P.sign (band (1, (k : ℝ) + 3 / 2)) := fun {θ s} hs =>
    h.sign_mul_pos isPreconnected_Ioo (fun r hr i _ _ e => by
      have h₁ : k + 1 < i := by exact_mod_cast (e ▸ hr.1 : (k : ℝ) + 1 < i)
      have h₂ : i < k + 2 := by exact_mod_cast (e ▸ hr.2 : (i : ℝ) < k + 2)
      omega) ⟨_, ⟨trivial, hs⟩, rfl⟩
      ⟨(1, (k : ℝ) + 3 / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩
  rw [one_mul] at hpos
  rw [neg_one_mul, neg_pos] at hneg
  have hp : ∀ {A : ℝ}, 0 < P.sign (band (θ, t)) * A → 0 < A :=
    fun h' => pos_of_mul_pos_right h' hpos.le
  have hm : ∀ {A : ℝ}, 0 < P.sign (band (θ', t')) * A → A < 0 :=
    fun h' => neg_of_mul_pos_right h' hneg.le
  rcases lt_or_gt_of_ne htne with h₁ | h₁ <;> rcases lt_or_gt_of_ne htne' with h₂ | h₂
  · exact absurd (hm (hsame ⟨ht'.1, h₂⟩)) (hp (hsame ⟨ht.1, h₁⟩)).not_gt
  · exact mul_neg_of_pos_of_neg (hp (hsame ⟨ht.1, h₁⟩)) (hm (hsame' ⟨h₂, ht'.2⟩))
  · exact mul_neg_of_neg_of_pos (hm (hsame ⟨ht'.1, h₂⟩)) (hp (hsame' ⟨h₁, ht.2⟩))
  · exact absurd (hm (hsame' ⟨h₂, ht'.2⟩)) (hp (hsame' ⟨h₁, ht.2⟩)).not_gt

/-- **Concentric sutures**: on a polar piece whose edge off the filled sutures is planar, several
ordinary sutures are concentric; there are at least three, and the sign is positive in the inner
cap and negative in the outer one, which is connected. -/
theorem IsPolar.exists_isConcentric [SigmaCompactSpace N] (hpol : IsPolar P)
    (hne : P.filled.Nonempty) (hj : ¬ IsPreconnected (P.sutures \ P.filled))
    (hplanar : ∃ F : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥((F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ))) :
    ∃ (j : ℕ) (band : Circle × ℝ → N) (inner outer : Set N), 3 ≤ j ∧
      P.IsConcentric j band inner outer ∧ (∀ x ∈ inner, 0 < P.sign x) ∧
      (∀ x ∈ outer, P.sign x < 0) ∧ IsPreconnected outer := by
  classical
  obtain ⟨F, ⟨φ⟩⟩ := hplanar
  have hEne : (P.edge \ P.filled).Nonempty := by
    by_contra! h
    refine hj ?_
    rw [show P.sutures \ P.filled = ∅ from
      subset_empty_iff.1 fun y hy => h.subset ⟨hy.1.1, hy.2⟩]
    exact isPreconnected_empty
  obtain ⟨ψ, g, hψ⟩ := exists_isPlanarMap φ hEne
  obtain ⟨H, n, h, hH, hn, hmono, hHF, hS, hpunct, hlow, hhigh⟩ :=
    hψ.exists_coordinates hpol hne hj
  -- an interval of heights about all levels without punctures
  have hi₀ : 0 < n := by omega
  set i₀ : Fin n := ⟨0, hi₀⟩
  set i₁ : Fin n := ⟨n - 1, by omega⟩
  have hfst : ∀ i, h i₀ ≤ h i := fun i => hmono.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
  have hlst : ∀ i, h i ≤ h i₁ := fun i =>
    hmono.monotone (Fin.mk_le_mk.2 (by have := i.isLt; omega))
  set T : Set ℝ := Prod.snd '' (H ⁻¹' F)
  have hT : T.Finite :=
    ((F.finite_toSet.preimage hH.injective.injOn)).image _
  have hTI : ∀ t ∈ T, t < h i₀ ∨ h i₁ < t := by
    rintro _ ⟨⟨θ, t⟩, hp, rfl⟩
    exact (hpunct θ t hp).imp (fun h' => h' i₀) fun h' => h' i₁
  obtain ⟨l, hl, hlT⟩ : ∃ l < h i₀, ∀ t ∈ T, t < h i₀ → t < l := by
    obtain ⟨m, hm⟩ := ((hT.inter_of_left (Iio (h i₀))).insert
      (h i₀ - 1)).isCompact.exists_isGreatest (insert_nonempty _ _)
    have hm₀ : m < h i₀ := by
      rcases hm.1 with rfl | h'
      exacts [sub_one_lt _, h'.2]
    obtain ⟨l, h₁, h₂⟩ := exists_between hm₀
    exact ⟨l, h₂, fun t ht ht' => (hm.2 (Or.inr ⟨ht, ht'⟩)).trans_lt h₁⟩
  obtain ⟨u, hu, huT⟩ : ∃ u > h i₁, ∀ t ∈ T, h i₁ < t → u < t := by
    obtain ⟨m, hm⟩ := ((hT.inter_of_left (Ioi (h i₁))).insert
      (h i₁ + 1)).isCompact.exists_isLeast (insert_nonempty _ _)
    have hm₁ : h i₁ < m := by
      rcases hm.1 with rfl | h'
      exacts [lt_add_one _, h'.2]
    obtain ⟨u, h₁, h₂⟩ := exists_between hm₁
    exact ⟨u, h₁, fun t ht ht' => h₂.trans_le (hm.2 (Or.inr ⟨ht, ht'⟩))⟩
  have hlu : l < u := (hl.trans_le (hfst i₁)).trans hu
  obtain ⟨μ, hμc, hμm, hμr, hμi⟩ := exists_strictMono_levels hlu h hmono fun i =>
    ⟨hl.trans_le (hfst i), (hlst i).trans_lt hu⟩
  have hμ₁ : μ 1 = h i₀ := by simpa using hμi i₀
  have hμn : μ n = h i₁ := by
    have := hμi i₁
    rwa [show (((i₁ : ℕ) : ℝ) + 1) = n by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hi₀]] at this
  -- the band
  have hmem : ∀ x : Circle × ℝ, H (x.1, μ x.2) ∈ (F : Set Sphere2)ᶜ := fun x hx => by
    have hm := hμr.subset (mem_range_self x.2)
    rcases hTI (μ x.2) ⟨(x.1, μ x.2), hx, rfl⟩ with h' | h'
    exacts [(hlT _ ⟨(x.1, μ x.2), hx, rfl⟩ h').not_gt hm.1,
      (huT _ ⟨(x.1, μ x.2), hx, rfl⟩ h').not_gt hm.2]
  let band : Circle × ℝ → N := fun x => g (H (x.1, μ x.2))
  have hband : ∀ x, band x ∈ P.edge \ P.filled := fun x => hψ.mapsTo_inv (hmem x)
  have hψb : ∀ x, ψ (band x) = H (x.1, μ x.2) := fun x => hψ.rightInvOn (hmem x)
  have hμe : Topology.IsEmbedding μ := hμm.isEmbedding_of_ordConnected (by
    rw [hμr]; exact ordConnected_Ioo)
  have hbe : Topology.IsEmbedding band := by
    have hc : Continuous band := hψ.continuousOn_inv.comp_continuous
      (hH.continuous.comp (continuous_id.prodMap hμc)) hmem
    refine Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.of_comp (hc.subtype_mk hband)
      (continuousOn_iff_continuous_domRestrict.1 hψ.continuousOn) ?_)
    rw [show (P.edge \ P.filled).domRestrict ψ ∘ (fun x =>
      (⟨band x, hband x⟩ : ↥(P.edge \ P.filled))) = H ∘ Prod.map id μ from funext hψb]
    exact hH.isEmbedding.comp (Topology.IsEmbedding.id.prodMap hμe)
  have hrange : range band = (P.edge \ P.filled) ∩ ψ ⁻¹' (H '' (univ ×ˢ Ioo l u)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨hband x, (x.1, μ x.2), ⟨trivial, hμr.subset (mem_range_self _)⟩, (hψb x).symm⟩
    · rintro ⟨hy, ⟨θ, t⟩, ⟨-, ht⟩, e⟩
      obtain ⟨s, rfl⟩ := hμr.superset ht
      exact ⟨(θ, s), (congrArg g e).trans (hψ.leftInvOn hy)⟩
  have hopen : ∀ {I : Set ℝ}, IsOpen I → IsOpen (H '' (univ ×ˢ I)) := fun hI =>
    hH.isOpenMap _ (isOpen_univ.prod hI)
  set inner := (P.edge \ P.filled) ∩ ψ ⁻¹' (H '' (univ ×ˢ Iio (h i₀))) with hinner
  set outer := (P.edge \ P.filled) ∩ ψ ⁻¹' (H '' (univ ×ˢ Ioi (h i₁))) with houter
  have hheight : ∀ {y : N} {θ : Circle} {t : ℝ} {I : Set ℝ}, H (θ, t) = ψ y →
      y ∈ ψ ⁻¹' (H '' (univ ×ˢ I)) → t ∈ I := fun e ⟨x, ⟨_, hx⟩, e'⟩ => by
    obtain rfl := hH.injective (e'.trans e.symm)
    exact hx
  have hcon : P.IsConcentric n band inner outer := by
    refine ⟨hbe, range_subset_iff.2 hband, ?_, ?_, ?_, ?_, ?_, ?_, fun θ t ht => ?_,
      fun θ t ht => ?_, ?_⟩
    · obtain ⟨U, hU, hUe, -⟩ := hψ.exists_isOpen_preimage (hopen (isOpen_Ioo (a := l) (b := u)))
      exact ⟨U, hU, hrange.trans hUe⟩
    · obtain ⟨U, hU, -, hUe⟩ := hψ.exists_isOpen_preimage (hopen (isOpen_Iio (a := h i₀)))
      exact ⟨U, hU, hUe⟩
    · obtain ⟨U, hU, -, hUe⟩ := hψ.exists_isOpen_preimage (hopen (isOpen_Ioi (a := h i₁)))
      exact ⟨U, hU, hUe⟩
    · refine disjoint_left.2 fun y hi ho => ?_
      obtain ⟨⟨θ, t⟩, ⟨-, ht⟩, e⟩ := hi.2
      exact ((mem_Ioi.1 (hheight e ho.2)).trans ht).not_ge (hfst i₁)
    · refine disjoint_left.2 ?_
      rintro _ hy ⟨⟨θ, s⟩, ⟨-, hs₁, hs₂⟩, rfl⟩
      rcases hy with hy | hy
      · exact (mem_Iio.1 (hheight (hψb (θ, s)).symm hy.2)).not_ge (hμ₁ ▸ hμm.monotone hs₁)
      · exact (mem_Ioi.1 (hheight (hψb (θ, s)).symm hy.2)).not_ge (hμn ▸ hμm.monotone hs₂)
    · refine Subset.antisymm (fun y hy => ?_) ?_
      · obtain ⟨⟨θ, t⟩, e⟩ := hHF _ (hψ.mapsTo hy)
        rcases lt_or_ge t (h i₀) with h' | h'
        · exact Or.inl (Or.inl ⟨hy, (θ, t), ⟨trivial, h'⟩, e⟩)
        rcases lt_or_ge (h i₁) t with h'' | h''
        · exact Or.inr ⟨hy, (θ, t), ⟨trivial, h''⟩, e⟩
        obtain ⟨s, rfl⟩ := hμr.superset (⟨hl.trans_le h', h''.trans_lt hu⟩ : t ∈ Ioo l u)
        rw [← hμ₁, hμm.le_iff_le] at h'
        rw [← hμn, hμm.le_iff_le] at h''
        exact Or.inl (Or.inr ⟨(θ, s), ⟨trivial, h', h''⟩, (congrArg g e).trans (hψ.leftInvOn hy)⟩)
      · exact union_subset (union_subset inter_subset_left
          ((image_subset_range _ _).trans (range_subset_iff.2 hband))) inter_subset_left
    · refine ⟨hband _, (θ, μ t), ⟨trivial, ?_⟩, (hψb (θ, t)).symm⟩
      exact (hμm ht).trans_eq hμ₁
    · refine ⟨hband _, (θ, μ t), ⟨trivial, ?_⟩, (hψb (θ, t)).symm⟩
      exact hμn.symm.trans_lt (hμm ht)
    · refine Subset.antisymm (fun y hy => ?_) ?_
      · obtain ⟨⟨θ, t⟩, ⟨-, i, rfl⟩, e⟩ := hS.subset (mem_image_of_mem ψ hy)
        refine ⟨(θ, (i : ℕ) + 1), ⟨trivial, (i : ℕ) + 1, by omega, i.isLt, by push_cast; rfl⟩, ?_⟩
        show g _ = y
        rw [hμi, e, hψ.leftInvOn ⟨hy.1.1, hy.2⟩]
      · rintro _ ⟨⟨θ, t⟩, ⟨-, k, hk₁, hk₂, rfl⟩, rfl⟩
        have hk : μ (k : ℝ) = h ⟨k - 1, by omega⟩ := by
          rw [← hμi, ← Nat.cast_add_one, Nat.sub_add_cancel hk₁]
        obtain ⟨y, hy, e⟩ := hS.superset (⟨(θ, μ (k : ℝ)), ⟨trivial, hk ▸ mem_range_self _⟩, rfl⟩ :
          H (θ, μ (k : ℝ)) ∈ H '' (univ ×ˢ range h))
        show g (H (θ, μ (k : ℝ))) ∈ _
        rw [← e, hψ.leftInvOn ⟨hy.1.1, hy.2⟩]
        exact hy
  -- the caps are connected and without sutures
  have hcap : ∀ I : Set ℝ, IsOpen I → IsPreconnected I → (∀ i, h i ∉ I) →
      IsPreconnected ((P.edge \ P.filled) ∩ ψ ⁻¹' (H '' (univ ×ˢ I))) ∧
      ∀ x ∈ (P.edge \ P.filled) ∩ ψ ⁻¹' (H '' (univ ×ˢ I)),
        ∀ y ∈ (P.edge \ P.filled) ∩ ψ ⁻¹' (H '' (univ ×ˢ I)), 0 < P.sign x → 0 < P.sign y := by
    intro I hI hIc hfree
    set A := (P.edge \ P.filled) ∩ ψ ⁻¹' (H '' (univ ×ˢ I))
    have hA : A = g '' (H '' (univ ×ˢ I) \ F) := by
      refine Subset.antisymm (fun y hy => ⟨ψ y, ⟨hy.2, hψ.mapsTo hy.1⟩, hψ.leftInvOn hy.1⟩) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨hψ.mapsTo_inv hq.2, by rw [mem_preimage, hψ.rightInvOn hq.2]; exact hq.1⟩
    have hAc : IsPreconnected A := hA ▸ (isPreconnected_sdiff_finset (hopen hI)
      ((isPreconnected_univ.prod hIc).image _ hH.continuous.continuousOn) F).image g
        (hψ.continuousOn_inv.mono fun q hq => hq.2)
    refine ⟨hAc, fun x hx y hy hpos => lt_of_not_ge fun hle => ?_⟩
    obtain ⟨w, hw, hw0⟩ := (hAc.image _ P.continuous_sign.continuousOn).ordConnected.out
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hx) ⟨hle, hpos.le⟩
    obtain ⟨⟨θ, t⟩, ⟨-, i, rfl⟩, e⟩ :=
      hS.subset (mem_image_of_mem ψ (⟨⟨hw.1.1, hw0⟩, hw.1.2⟩ : w ∈ P.sutures \ P.filled))
    exact hfree i (hheight e hw.2)
  obtain ⟨hinc, hins⟩ := hcap _ isOpen_Iio isPreconnected_Iio fun i h' => (hfst i).not_gt h'
  obtain ⟨houtc, houts⟩ := hcap _ isOpen_Ioi isPreconnected_Ioi fun i h' => (hlst i).not_gt h'
  have hin : ∀ x ∈ inner, 0 < P.sign x := by
    obtain ⟨y, hy, hpos, hyH⟩ := hlow (h i₀)
    exact fun x hx => hins y ⟨hy, hyH⟩ x hx hpos
  have hout : ∀ x ∈ outer, P.sign x < 0 := by
    obtain ⟨y, hy, hneg, hyH⟩ := hhigh (h i₁)
    intro x hx
    refine lt_of_le_of_ne (not_lt.1 fun h' => (houts x hx y ⟨hy, hyH⟩ h').not_gt hneg) fun h0 => ?_
    obtain ⟨⟨θ, t⟩, ⟨-, i, rfl⟩, e⟩ :=
      hS.subset (mem_image_of_mem ψ (⟨⟨hx.1.1, h0⟩, hx.1.2⟩ : x ∈ P.sutures \ P.filled))
    exact (hlst i).not_gt (hheight e hx.2 : h i₁ < h i)
  have hsign : ∀ k : ℕ, k ≤ n → 0 < (-1 : ℝ) ^ k * P.sign (band (1, (k : ℝ) + 1 / 2)) := by
    intro k hk
    induction k with
    | zero =>
      have := hin _ (hcon.band_inner 1 (((0 : ℕ) : ℝ) + 1 / 2) (by norm_num))
      simpa using this
    | succ k ih =>
      have h' := ih (by omega)
      have hf := hcon.sign_mul_sign_neg (k := k) (by omega)
      rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = (k : ℝ) + 3 / 2 by push_cast; ring, pow_succ]
      rcases neg_one_pow_eq_or ℝ k with e | e <;> rw [e] at h' ⊢ <;> nlinarith
  have hodd : Odd n := (Nat.even_or_odd n).resolve_left fun he => by
    have h' := hsign n le_rfl
    rw [he.neg_one_pow, one_mul] at h'
    exact h'.not_gt (hout _ (hcon.band_outer 1 _ (by linarith)))
  exact ⟨n, band, inner, outer, by obtain ⟨m, rfl⟩ := hodd; omega, hcon, hin, hout, houtc⟩

end Canon.Sutured

end
