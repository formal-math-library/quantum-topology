/-
Mapping classes of a surface with marked points are those of the surface without these points.
-/
import Canon.Lemmas.ComplementaryLemmas.CuspEnds.ConnectedFilter
import Canon.Lemmas.Checks.DiffeoEvaluation
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.InteriorConnected
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.Proofs.FiniteTypeIsotopy
import Canon.Lemmas.Topology.PunctureIsotopy

/-!
# Marked points and punctures

The library keeps finitely many marked points on a surface where some sources remove them.  On a
compact surface both give the same mapping class group.

Route: a homeomorphism or an isotopy of the surface without the points extends over them.  A
diffeomorphism is moved near one point after the other until its extension is smooth.

## Main result

* `Surface.exists_mulEquiv_mod_restrictOpens`.
-/

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S X : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace X] {P : Set S} {j : X → S}

/-- Near each of finitely many points their complement is connected. -/
theorem exists_nhds_isPreconnected_sdiff [T2Space S] (hP : P.Finite) {p : S} (hp : p ∈ P)
    {N : Set S} (hN : N ∈ 𝓝 p) : ∃ U ∈ 𝓝 p, U ⊆ N ∧ IsPreconnected (U \ P) := by
  obtain ⟨D, hD, hpD, hDN, hDc⟩ := exists_isOpen_diff_singleton_isPreconnected p
    (inter_mem hN ((hP.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl))
  refine ⟨D, hD.mem_nhds hpD, fun x hx => (hDN hx).1, ?_⟩
  convert hDc using 1
  ext z
  exact and_congr_right fun hz => ⟨fun h h' => h (h' ▸ hp), fun h h' => (hDN hz).2 ⟨h', h⟩⟩

/-- A homeomorphism of a compact surface without finitely many points extends over these points. -/
theorem exists_homeomorph_over_points [T2Space S] [CompactSpace S] (hP : P.Finite)
    (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) (k : X ≃ₜ X) :
    ∃ K : S ≃ₜ S, ∀ x, K (j x) = j (k x) := by
  have hd : IsDenseInducing j :=
    ⟨hj.isInducing, (congrArg Dense hr).mpr (dense_compl_of_finite hP)⟩
  let e : X ≃ₜ ↥Pᶜ := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  have key (k : X ≃ₜ X) (y : S) : ∃ z, Tendsto (fun x => j (k x)) (comap j (𝓝 y)) (𝓝 z) := by
    by_cases hy : y ∈ P
    · have := hd.comap_nhds_neBot y
      have hl : ∀ s ∈ comap j (𝓝 y), ∃ t ∈ comap j (𝓝 y), t ⊆ s ∧ IsPreconnected t := by
        rintro s ⟨W, hW, hWs⟩
        obtain ⟨U, hU, hUW, hUc⟩ := exists_nhds_isPreconnected_sdiff hP hy hW
        refine ⟨_, preimage_mem_comap hU, (preimage_mono hUW).trans hWs, ?_⟩
        rwa [← hj.isInducing.isPreconnected_image, image_preimage_eq_inter_range, hr,
          ← Set.sdiff_eq]
      have hc : Tendsto (k.trans e) (comap j (𝓝 y)) (cocompact _) :=
        (((e.symm.trans k).trans e).isClosedEmbedding.tendsto_cocompact.comp
          (ComplementaryLemmas.CuspEnds.tendsto_cocompact (c := e) hy tendsto_comap)).congr fun x =>
            congrArg (fun x => e (k x)) (e.symm_apply_apply x)
      obtain ⟨z, -, hz⟩ :=
        ComplementaryLemmas.CuspEnds.exists_tendsto_nhds hP hl (k.trans e).continuous hc
      exact ⟨z, hz⟩
    · obtain ⟨x, rfl⟩ := hr.ge hy
      exact ⟨_, hj.isInducing.nhds_eq_comap x ▸ (hj.continuous.comp k.continuous).tendsto x⟩
  have hc (k : X ≃ₜ X) : Continuous (hd.extend fun x => j (k x)) := hd.continuous_extend (key k)
  have he (k : X ≃ₜ X) (x : X) : hd.extend (fun x => j (k x)) (j x) = j (k x) :=
    hd.extend_eq_at (hj.continuous.comp k.continuous).continuousAt
  have hi (k : X ≃ₜ X) :
      LeftInverse (hd.extend fun x => j (k.symm x)) (hd.extend fun x => j (k x)) :=
    congrFun (hd.dense.equalizer ((hc k.symm).comp (hc k)) continuous_id (funext fun x => by
      simp [he]))
  exact ⟨⟨⟨_, _, hi k, hi k.symm⟩, hc k, hc k.symm⟩, he k⟩

variable [IsManifold (𝓡∂ 2) ∞ S] [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 2) S} {oX : Manifold.Orientation (𝓡∂ 2) X}

/-- A diffeomorphism of the surface that keeps an open piece is one of this piece. -/
theorem mem_diffeoGroup_comap (hj : Injective j) (hjd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hjo : oX.Preserves o j) {Q : Set X} {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o (j '' Q)) {k : X ≃ₜ X}
    (hk : ∀ x, f (j x) = j (k x)) : k ∈ diffeoGroup oX Q :=
  (smoothIsotopicThrough_comap hj hjd hjo (F := fun _ => f) (fun _ => hf)
    ((contMDiff_of_mem_diffeoGroup hf).comp contMDiff_snd) (fun _ y => by
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨k.symm x, f.injective ?_⟩
        rw [hk, k.apply_symm_apply, hx]
      · rintro ⟨x, rfl⟩
        exact ⟨k x, (hk x).symm⟩) hk hk).mem_left

/-- A diffeomorphism of a compact surface without finitely many points, whose extension fixes these
points, is smoothly isotopic to one whose extension is smooth. -/
theorem exists_smoothIsotopic_of_extension [T2Space S] [CompactSpace S] (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) (hj : Injective j) (hr : range j = Pᶜ)
    (hjd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hjo : oX.Preserves o j) {Q : Set X}
    (hQ : Q.Finite) {k : X ≃ₜ X} (hk : k ∈ diffeoGroup oX Q) {K : S ≃ₜ S}
    (hK : ∀ x, K (j x) = j (k x)) (hKP : ∀ p ∈ P, K p = p) :
    ∃ f ∈ diffeoGroup o (P ∪ j '' Q), ∃ k' : X ≃ₜ X,
      SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup oX Q) k k' ∧ ∀ x, f (j x) = j (k' x) := by
  induction P, hP using Set.Finite.induction_on generalizing X K with
  | empty =>
    let Φ := hjd.diffeomorphOfBijective ⟨hj, range_eq_univ.1 (hr.trans compl_empty)⟩
    have hΦ (x : X) : Φ x = j x := rfl
    refine ⟨K, ?_, k, .refl hk hk.1.1.1, hK⟩
    rw [empty_union]
    refine mem_diffeoGroup_comap (o := oX) (j := Φ.symm) Φ.symm.injective
      Φ.symm.isLocalDiffeomorph ?_ (f := k) ?_ fun y => ?_
    · exact hjo.of_inverse (g := Φ.symm) Φ.apply_symm_apply (hjd.mdifferentiable (by simp))
        (Φ.symm.contMDiff.mdifferentiable (by simp))
    · rwa [← image_comp, show Φ.symm ∘ j = id from funext Φ.symm_apply_apply, image_id]
    · refine Φ.injective (?_ : Φ (k (Φ.symm y)) = Φ (Φ.symm (K y)))
      rw [hΦ, ← hK, ← hΦ, Φ.apply_symm_apply, Φ.apply_symm_apply]
  | @insert p P' hp hP' ih =>
    have hjp : ∀ x, j x ∉ insert p P' := fun x => hr.le (mem_range_self x)
    let U : Opens S := ⟨P'ᶜ, hP'.isClosed.isOpen_compl⟩
    have hjU : ∀ x, j x ∈ U := fun x hx => hjp x (mem_insert_of_mem p hx)
    let i : X → U := fun x => ⟨j x, hjU x⟩
    let q : U := ⟨p, hp⟩
    have hi : Injective i := fun x y h => hj (congrArg Subtype.val h)
    have hir : range i = {q}ᶜ := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩ h
        exact hjp x (.inl (congrArg Subtype.val h))
      · intro hy
        obtain ⟨x, hx⟩ := hr.ge (show (y : S) ∈ (insert p P')ᶜ from fun h => h.elim
          (fun h => hy (Subtype.ext h)) y.2)
        exact ⟨x, Subtype.ext hx⟩
    have hid : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ i :=
      Manifold.isLocalDiffeomorph_codRestrict_opens hjd U hjU
    have hval : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : U → S) :=
      Manifold.isLocalDiffeomorph_subtype_val U
    have hio : oX.Preserves (o.restrictOpens U) i := fun x =>
      (o.restrictOpens_preserves U (i x)).of_comp_left (hjo x) (hval.mdifferentiable (by simp) _)
        (hid.mdifferentiable (by simp) _)
    have hKU : ∀ y, y ∈ U ↔ K y ∈ U := fun y => not_congr
      ⟨fun h => (hKP y (.inr h)).symm ▸ h, fun h => K.injective (hKP _ (.inr h)) ▸ h⟩
    have : Nonempty X :=
      let ⟨_, hy⟩ := (dense_compl_of_finite (hP'.insert p)).nonempty_iff.2 ⟨p⟩
      let ⟨x, _⟩ := hr.ge hy
      ⟨x⟩
    obtain ⟨D, hD, hDc, hDP⟩ := exists_mem_nhds_isClosed_subset
      ((hP'.union (hQ.image j)).isClosed.isOpen_compl.mem_nhds
        (show p ∉ P' ∪ j '' Q from fun h => h.elim hp fun ⟨x, _, hx⟩ => hjp x (.inl hx)))
    obtain ⟨k₁, hk₁, F, hF, hFq, hFD, hFi⟩ := exists_smoothIsotopic_extension (p := q)
      (o := o.restrictOpens U) finrank_euclideanSpace_fin
      (((hval q).isInteriorPoint_iff (by simp)).2 (hPi (mem_insert p P'))) hi hir hid hio hk
      (K.subtype hKU) (fun x => Subtype.ext (hK x)) (N := Subtype.val ⁻¹' D)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hD)
      fun x hx h => hDP h (.inr (mem_image_of_mem j hx))
    have hF' : F ∈ diffeoGroup (o.restrictOpens U) (insert q (i '' Q)) := ⟨hF.1, by
      show F '' _ = _
      rw [image_insert_eq, hFq, show F '' (i '' Q) = i '' Q from hF.2]⟩
    -- the extension over the other points
    obtain ⟨L, hL⟩ := exists_homeomorph_over_points hP' U.isOpenEmbedding' Subtype.range_coe F
    have hLP : ∀ r ∈ P', L r = r := fun r hr => by
      have h1 : r ∈ closure (Dᶜ ∩ P'ᶜ) :=
        (dense_compl_of_finite hP').open_subset_closure_inter hDc.isOpen_compl
          fun h => hDP h (.inl hr)
      refine (closure_minimal (t := {y | L y = K y}) (fun y hy => ?_)
        (isClosed_eq L.continuous K.continuous) h1).trans (hKP r (.inr hr))
      exact (hL ⟨y, hy.2⟩).trans (congrArg Subtype.val (hFD ⟨y, hy.2⟩ hy.1))
    obtain ⟨f, hf, F₁, ⟨G, hG, hGs, hG0, hG1⟩, hf₁⟩ := ih (X := U)
      ((subset_insert p P').trans hPi) Subtype.val_injective Subtype.range_coe hval
      (o.restrictOpens_preserves U) ((hQ.image i).insert q) hF' hL hLP
    -- the isotopy keeps the point
    have hGQ : ∀ t, G t '' insert q (i '' Q) = insert q (i '' Q) := fun t => (hG t).2
    have hGq : ∀ t, G t q = q := fun t =>
      (isPreconnected_univ.constant_of_mapsTo ((hQ.image i).insert q).isDiscrete
        (f := fun s => G s q) (hGs.continuous.comp (.prodMk_left q)).continuousOn
        (fun s _ => (hGQ s).le (mem_image_of_mem _ (mem_insert _ _))) (mem_univ t)
        (mem_univ 0)).trans (by rw [hG0, hFq])
    have hie : IsOpenEmbedding i := IsOpenEmbedding.of_continuous_injective_isOpenMap
      hid.contMDiff.continuous hi hid.isLocalHomeomorph.isOpenMap
    have hGr : ∀ t y, y ∈ range i ↔ G t y ∈ range i := fun t y => by
      rw [hir]
      exact not_congr ⟨fun h => h ▸ hGq t, fun h => (G t).injective (h.trans (hGq t).symm)⟩
    let e := hie.toHomeomorph
    let k₂ : X ≃ₜ X := (e.trans ((G 1).subtype (hGr 1))).trans e.symm
    have hk₂ : ∀ x, G 1 (i x) = i (k₂ x) := fun x =>
      congrArg Subtype.val (e.apply_symm_apply ((G 1).subtype (hGr 1) (e x))).symm
    refine ⟨f, ?_, k₂, hk₁.trans (smoothIsotopicThrough_comap hi hid hio (F := G)
      (fun t => ⟨(hG t).1, ?_⟩) hGs (fun t y => (hGr t y).symm) (fun x => ?_) hk₂)
      (contMDiff_symm_of_mem_diffeoGroup hk₁.mem_right), fun x => ?_⟩
    · rwa [image_insert_eq, image_image, union_insert, ← insert_union] at hf
    · have hqQ : q ∉ i '' Q := fun ⟨x, _, hx⟩ => hir.le (mem_range_self x) hx
      show G t '' _ = _
      rw [← insert_sdiff_self_of_notMem hqQ, image_sdiff (G t).injective, image_singleton, hGq, hGQ]
    · rw [hG0, hFi]
    · exact (hf₁ (i x)).trans (congrArg Subtype.val (hG1 ▸ hk₂ x))

variable {U : Opens S}

/-- A homeomorphism that preserves the marked points keeps their complement. -/
theorem apply_mem_iff_of_eq_compl (hU : (U : Set S) = Pᶜ) {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (x : S) : f x ∈ U ↔ x ∈ U := by
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, hU]
  refine not_congr ?_
  conv_lhs => rw [← show f '' P = P from hf.2, f.injective.mem_set_image]

variable (o) in
/-- The restriction of diffeomorphisms to the complement of the marked points. -/
def restrictCompl (hU : (U : Set S) = Pᶜ) :
    diffeoGroup o P →* diffeoGroup (o.restrictOpens U) (∅ : Set U) where
  toFun f := ⟨f.1.subtype fun x => (apply_mem_iff_of_eq_compl hU f.2 x).symm,
    mem_diffeoGroup_comap Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val U)
      (o.restrictOpens_preserves U) (f := f.1) ⟨f.2.1, by rw [image_empty]; exact image_empty _⟩
      fun _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A diffeomorphism whose restriction is smoothly isotopic to the identity is itself so, with the
points marked. -/
theorem smoothIsotopicThrough_one_of_restrictCompl {g b : ℕ} (hS : IsOfType S g b 0) (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) (hU : (U : Set S) = Pᶜ) {f : diffeoGroup o P}
    (h : SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup (o.restrictOpens U) (∅ : Set U))
      (restrictCompl o hU f) 1) : SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o P) f 1 := by
  have := hS.compactSpace
  have := hS.t2Space
  obtain rfl : U = ⟨Pᶜ, hP.isClosed.isOpen_compl⟩ := Opens.ext hU
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := h.symm
  have := hS.locallyPathConnectedSpace
  have hc : Continuous fun q : unitInterval × ↥Pᶜ => F q.1 q.2 := hFs.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hUo : IsOpenEmbedding ((↑) : ↥Pᶜ → S) := hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  have := hUo.locallyCompactSpace
  have := hUo.locallyConnectedSpace
  have hc' := Teichmuller.continuous_symm_family (X := ↥Pᶜ) (fun t : unitInterval => F t) hc
  let Φ : (unitInterval × ↥Pᶜ) ≃ₜ (unitInterval × ↥Pᶜ) :=
    { toFun q := (q.1, F q.1 q.2)
      invFun q := (q.1, (F q.1).symm q.2)
      left_inv q := Prod.ext rfl ((F q.1).symm_apply_apply q.2)
      right_inv q := Prod.ext rfl ((F q.1).apply_symm_apply q.2)
      continuous_toFun := continuous_fst.prodMk hc
      continuous_invFun := continuous_fst.prodMk hc' }
  obtain ⟨G, hG, hG0, hGP, hGx⟩ := PunctureExtension.exists_isotopy_extending hP
    (fun q hq W hW => exists_nhds_isPreconnected_sdiff hP hq hW) Φ (fun _ => rfl) fun x => by
      show F ((0 : unitInterval) : ℝ) x = x
      rw [Set.Icc.coe_zero, hF0]; rfl
  have hG1 : ∀ x, G 1 x = (f : S ≃ₜ S) x := congrFun (Continuous.ext_on (dense_compl_of_finite hP)
    (G 1).continuous (f : S ≃ₜ S).continuous fun x hx => by
      rw [hGx 1 ⟨x, hx⟩]
      show (F ((1 : unitInterval) : ℝ) ⟨x, hx⟩ : S) = _
      rw [Set.Icc.coe_one, hF1]; rfl)
  refine Checks.MarkedIsotopy.smoothIsotopicThrough_one_of_homotopy hS hP hPi f.2
    ⟨⟨⟨fun q => G q.1 q.2, hG⟩, fun x => congrArg (· x) hG0, hG1⟩, fun t x hx => ?_⟩
    fun t x hx => ?_
  · rcases hx with hx | hx
    · have hxP : x ∉ P := fun h => ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx (hPi h)
      refine (hGx t ⟨x, hxP⟩).trans (congrArg Subtype.val ((hF t).1.2 ⟨x, hxP⟩ ?_))
      exact (Set.ext_iff.1 ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
        (⟨Pᶜ, hP.isClosed.isOpen_compl⟩ : Opens S)).preimage_boundary (by simp)) ⟨x, hxP⟩).1 hx
    · exact hGP t x hx
  · exact (hGx t ⟨x, hx⟩).symm ▸ (F t ⟨x, hx⟩).2

/-- **Marked points and punctures.**  Let `S` be a compact surface with a finite set `P` of marked
points.  Restriction to the complement of `P` is an isomorphism from the mapping class group of `S`
with the marked points `P` onto that of the surface `S` without the points of `P`. -/
theorem exists_mulEquiv_mod_restrictOpens {g b : ℕ} (hS : IsOfType S g b 0) (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) (hU : (U : Set S) = Pᶜ) :
    ∃ e : Mod o P ≃* Mod (o.restrictOpens U) (∅ : Set U), ∀ f : diffeoGroup o P,
      ∃ k : diffeoGroup (o.restrictOpens U) (∅ : Set U),
        (∀ x, ((k : U ≃ₜ U) x : S) = (f : S ≃ₜ S) x) ∧
          e (QuotientGroup.mk f) = QuotientGroup.mk k := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  have hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : U → S) :=
    Manifold.isLocalDiffeomorph_subtype_val U
  have hr : range (Subtype.val : U → S) = Pᶜ := Subtype.range_coe.trans hU
  let r := restrictCompl o hU
  let φ : Mod o P →* Mod (o.restrictOpens U) (∅ : Set U) := QuotientGroup.map _ _ r fun f hf => by
    obtain ⟨F, hF, hFs, hF0, hF1⟩ := hf
    exact smoothIsotopicThrough_comap Subtype.val_injective hd (o.restrictOpens_preserves U)
      (fun t => ⟨(hF t).1, by rw [image_empty]; exact image_empty _⟩) hFs
      (fun t y => by simpa using apply_mem_iff_of_eq_compl hU (hF t) y)
      (fun x => by rw [hF0]; rfl) fun x => by rw [hF1]; rfl
  refine ⟨MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).2 ?_, ?_⟩,
    fun f => ⟨r f, fun _ => rfl, rfl⟩⟩
  · rintro ⟨f⟩ h
    exact (QuotientGroup.eq_one_iff f).2 (smoothIsotopicThrough_one_of_restrictCompl hS hP hPi hU
      ((QuotientGroup.eq_one_iff (r f)).1 h))
  · rintro ⟨k⟩
    have := hP.to_subtype
    obtain ⟨K, hK⟩ := exists_homeomorph_over_points hP U.isOpenEmbedding' hr k.1
    have hKP : K '' P = P := by
      rw [← compl_inj_iff, ← image_compl_eq K.bijective, ← hr, ← range_comp]
      exact (congrArg range (funext hK)).trans (k.1.surjective.range_comp _)
    obtain ⟨g, hg, hgK⟩ := Checks.DiffeoEvaluation.exists_mem_diffeoGroup_forall_apply_eq o
      (by simp) Manifold.isPreconnected_interior (p := ((↑) : P → S)) (q := fun p => K p)
      Subtype.val_injective (K.injective.comp Subtype.val_injective) (fun p => hPi p.2)
      fun p => hPi (hKP.le (mem_image_of_mem K p.2))
    have hgP : g ∈ diffeoGroup o P :=
      ⟨hg.1, (image_congr fun p hp => hgK ⟨p, hp⟩).trans hKP⟩
    obtain ⟨f, hf, k₁, hk₁, hfk⟩ := exists_smoothIsotopic_of_extension (o := o) hP hPi
      Subtype.val_injective hr hd (o.restrictOpens_preserves U) finite_empty
      ((r ⟨g, hgP⟩)⁻¹ * k).2 (K := K.trans g.symm) (fun x => congrArg g.symm (hK x))
      fun p hp => (g.symm_apply_eq).2 (hgK ⟨p, hp⟩).symm
    rw [image_empty, union_empty] at hf
    have hfk₁ : (r ⟨f, hf⟩ : U ≃ₜ U) = k₁ := Homeomorph.ext fun x => Subtype.ext (hfk x)
    refine ⟨QuotientGroup.mk (⟨g, hgP⟩ * ⟨f, hf⟩), QuotientGroup.eq.2 ?_⟩
    have h := (SmoothIsotopicThrough.refl (inv_mem hk₁.mem_right)
      (contMDiff_symm_of_mem_diffeoGroup hk₁.mem_right)).mul hk₁
    rw [inv_mul_cancel, ← hfk₁] at h
    rw [map_mul, mul_inv_rev, mul_assoc]
    exact h

end Surface
