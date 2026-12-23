import Canon.Lemmas.FurtherProofs.BlobGluing.CollarCovers
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LevelGluing
import Canon.Lemmas.StatementNotions.PLFields.PLPart
import Canon.Lemmas.StatementNotions.PLLocalRelations.Proofs.CollaredFields
import Canon.Lemmas.StatementNotions.PLUnion.ProductFields

/-!
# Gluing in several steps

If relations are an ideal when a ball is glued from two of its parts in one step, then they are an
ideal when it is glued in several steps, where parts of the boundary of the smaller ball may be
glued together.

## Main results

* `PLBlob.IsLocalRelation.mapDomain_mem`: relations on a ball that is glued in several steps.
* `PLBlob.LocalRelations.exists_rel_eq_iff`: the local relations are the families of submodules with
  the ideal law for one gluing.
-/

open Set Function PLTopology
open scoped Manifold

universe w

namespace PLBlob

/-- A map on a manifold that is glued in several steps is piecewise linear if it is so before the
gluing. -/
theorem GluingSequence.isPL_of_comp_proj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : Set V} : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) {f : W → Q},
      IsPL (f ∘ h.proj) → IsPL f
  | _, _, _, .homeo e, f, hf => by
    have h : (f ∘ e) ∘ e.symm = f := funext fun w => congrArg f (e.apply_symm_apply w)
    exact h ▸ IsPL.comp hf e.symm.isPL
  | _, _, _, .glue g h, f, hf => h.isPL_of_comp_proj (g.isPL_of_comp_proj hf)

section Collar

variable {k : ℕ} {V E Z W : Manifold (k + 1)} {i : V → Z} {j : E → Z} {J : OneBall}

/-- The height in an inner collar of `V` is a function on every manifold that is glued from `V` and
`E`. -/
theorem exists_collarHeight (hij : Manifold.IsSum i j) (h : GluingSequence Z W)
    (e : (withCollar V J).Homeo V)
    (he : ∀ b, e (collarMap V J (V.boundary.cylinderEnd J b)) = V.incl b) :
    ∃ Φ : W → J.carrier, IsPL Φ ∧
      (∀ q, Φ (h.proj (i (e q))) = (BoundaryPart.whole V).collarHeight q) ∧
        ∀ y, (Φ (h.proj (j y))).1 = J.1.snd := by
  let s : J.carrier := ⟨J.1.snd, right_mem_Icc.2 J.2.le⟩
  obtain ⟨Ψ, hΨ, hi, hj⟩ := IsSum.exists_desc hij
    (f := fun v => (BoundaryPart.whole V).collarHeight (e.symm v)) (g := fun _ => s)
    (BoundaryPart.isPL_collarHeight.comp e.symm.isPL) (isPL_const s)
  have hrim (z) (hz : z ∈ Z.rim) : Ψ z = s := by
    rcases IsSum.exists_left_or_right hij z with ⟨v, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨b, rfl⟩ := hij.mem_rim_left.1 hz
      rw [hi, ← he, e.symm_apply_apply]
      rfl
    · exact hj y
  have hΨh (z z') (hz : h.proj z = h.proj z') : Ψ z = Ψ z' := by
    by_cases h1 : z ∈ Z.rim
    · by_cases h2 : z' ∈ Z.rim
      · rw [hrim z h1, hrim z' h2]
      · rw [h.eq_of_proj_eq h2 hz.symm]
    · rw [h.eq_of_proj_eq h1 hz]
  have hΦ (z) : Ψ (surjInv h.proj_surjective (h.proj z)) = Ψ z :=
    hΨh _ _ (surjInv_eq h.proj_surjective _)
  have hc : (fun w => Ψ (surjInv h.proj_surjective w)) ∘ h.proj = Ψ := funext hΦ
  exact ⟨fun w => Ψ (surjInv h.proj_surjective w), h.isPL_of_comp_proj (hc.symm ▸ hΨ),
    fun q => (hΦ _).trans ((hi _).trans (congrArg _ (e.symm_apply_apply q))),
    fun y => congrArg Subtype.val ((hΦ _).trans (hj y))⟩

/-- The manifold `V` with a short external collar, in `V` with a longer one. -/
abbrev collarShort (V : Manifold (k + 1)) {a b t : ℝ} (hat : a < t) (htb : t < b) :
    withCollar V (.mk hat) → withCollar V (.mk (hat.trans htb)) :=
  (BoundaryPart.whole V).collarIncl (J := .mk hat) (J' := .mk (hat.trans htb)) (hm := .inl rfl)
    (hm' := .inl rfl) (OneBall.subset_left hat htb)

/-- The rest of the longer collar. -/
abbrev collarRest (V : Manifold (k + 1)) {a b t : ℝ} (hat : a < t) (htb : t < b) :
    V.boundary.cylinder (.mk htb) → withCollar V (.mk (hat.trans htb)) :=
  collarMap V _ ∘ V.boundary.cylinderIncl (OneBall.subset_right hat htb)

/-- **Cutting along an inner collar.**  Let `W` be glued from `V` and `E`, and let `V` be identified
with `V` with an external collar.  For all levels `t` but finitely many, `W` is covered by an
embedded copy of `V` with the collar up to `t`, and by the rest; the rest is covered by `E` and by
the rest of the collar. -/
theorem exists_isCover_collar (hij : Manifold.IsSum i j) (h : GluingSequence Z W) {a b : ℝ}
    {hab : a < b} (e : (withCollar V (.mk hab)).Homeo V)
    (he : ∀ p, e (collarMap V (.mk hab) (V.boundary.cylinderEnd (.mk hab) p)) = V.incl p) :
    ∃ Φ : W → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) Φ ∧ ∃ T : Set ℝ, T.Finite ∧ ∀ t ∉ T, ∀ (hat : a < t)
      (htb : t < b), ∃ (M M' : Manifold (k + 1)) (N : Manifold k) (m : M → W) (m' : M' → W)
        (c : N → M.boundary) (c' : N → M'.boundary) (κ : (withCollar V (.mk hat)).Homeo M)
        (f : E → M') (g : V.boundary.cylinder (.mk htb) → M'), IsCover m m' c c' ∧
          range m' = {w | t ≤ Φ w} ∧ m ∘ κ = h.proj ∘ i ∘ e ∘ collarShort V hat htb ∧
            IsPL f ∧ IsPL g ∧ m' ∘ f = h.proj ∘ j ∧
              m' ∘ g = h.proj ∘ i ∘ e ∘ collarRest V hat htb ∧
                ∀ y, y ∈ range f ∨ y ∈ range g := by
  obtain ⟨Φ, hΦ, hΦi, hΦj⟩ := exists_collarHeight hij h e he
  have hΦ' : PL.IsPLMap 𝓘(ℝ, ℝ) fun w => (Φ w).1 := (isPL_iff_val fun _ => rfl).1 hΦ
  obtain ⟨T, hT, hcov⟩ := exists_finite_isCover_level W hΦ'
  refine ⟨_, hΦ', T, hT, fun t ht hat htb => ?_⟩
  obtain ⟨M, M', N, m, m', c, c', hc, hm, hm'⟩ := hcov t ht
  have hrim (q) : i (e (collarShort V hat htb q)) ∉ Z.rim := by
    intro hq
    obtain ⟨p, hp⟩ := hij.mem_rim_left.1 hq
    have h1 := congrArg (fun q => ((BoundaryPart.whole V).collarHeight q).1)
      (EquivLike.injective e ((he p).trans hp))
    exact ((BoundaryPart.height_mem q.2).2.trans_lt htb : q.1 (0 : Fin (V.ambientDim + 1)) < b).ne
      h1.symm
  have hi : IsPL (h.proj ∘ i ∘ e) := h.isPL_proj.comp (hij.isPL_left.comp e.isPL)
  obtain ⟨κ, hκ, hκm⟩ := exists_lift hc.isPL_left hc.injective_left
    (hi.comp ((BoundaryPart.whole V).isPL_collarIncl _ : IsPL (collarShort V hat htb))) fun q => by
      rw [hm]
      exact (congrArg Subtype.val (hΦi _)).trans_le (BoundaryPart.height_mem q.2).2
  have hκb : Bijective κ := by
    refine ⟨fun q q' hq => (BoundaryPart.whole V).collarIncl_injective _ (EquivLike.injective e
      (hij.injective_left (h.eq_of_proj_eq (hrim q)
        ((hκm q).symm.trans ((congrArg m hq).trans (hκm q')))))), fun x => ?_⟩
    have hx : (Φ (m x)).1 ≤ t := hm.subset ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := h.proj_surjective (m x)
    rw [← hz] at hx
    rcases IsSum.exists_left_or_right hij z with ⟨v, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨q, rfl⟩ := EquivLike.surjective e v
      rw [hΦi] at hx
      exact ⟨⟨q.1, q.2.imp_right fun h => ⟨⟨h.1.1, hx⟩, h.2⟩⟩, hc.injective_left ((hκm _).trans hz)⟩
    · exact absurd hx (htb.trans_eq (hΦj y).symm).not_ge
  obtain ⟨κ, rfl⟩ := exists_homeo_of_bijective hκ hκb
  obtain ⟨f, hf, hfm⟩ := exists_lift hc.isPL_right hc.injective_right
    (h.isPL_proj.comp hij.isPL_right) fun y => by
      rw [hm']
      exact htb.le.trans_eq (hΦj y).symm
  obtain ⟨g, hg, hgm⟩ := exists_lift hc.isPL_right hc.injective_right
    (hi.comp (((BoundaryPart.whole V).isPL_collarCylinder _ _).comp
      (V.boundary.isPL_cylinderIncl (OneBall.subset_right hat htb)))) fun q => by
        rw [hm']
        exact q.2.1.1.trans_eq (congrArg Subtype.val (hΦi (collarRest V hat htb q))).symm
  refine ⟨M, M', N, m, m', c, c', κ, f, g, hc, hm', funext hκm, hf, hg, funext hfm, funext hgm,
    fun y => ?_⟩
  have hy : t ≤ (Φ (m' y)).1 := hm'.subset ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := h.proj_surjective (m' y)
  rcases IsSum.exists_left_or_right hij z with ⟨v, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨q, rfl⟩ := EquivLike.surjective e v
    rw [← hz, hΦi] at hy
    obtain ⟨r, rfl, hr, -⟩ := (BoundaryPart.whole V).exists_collarCylinder_eq
      (q.2.resolve_left fun h => (hat.trans_le hy).ne' h.1).2
    exact .inr ⟨⟨r.1, ⟨hy.trans_eq (congrArg Subtype.val hr).symm, r.2.1.2⟩, r.2.2⟩,
      hc.injective_right ((hgm _).trans hz)⟩
  · exact .inl ⟨x, hc.injective_right ((hfm x).trans hz)⟩

end Collar

namespace SystemOfFields

variable {n k : ℕ} {S : SystemOfFields n} {V : Manifold (k + 1)} {J : OneBall}

/-- A field on `V` and the product field of its boundary value form a field on `V` with an external
collar. -/
theorem exists_withCollar {x : S.Field V} {c : S.Field (V.boundary.cylinder J)}
    (hc : S.Restricts (V.boundary.cylinderProj J) (S.bd x) c) : ∃ w : S.Field (withCollar V J),
      S.Restricts (externalCollar V J).incl w x ∧ S.Restricts (collarMap V J) w c := by
  obtain ⟨e, he, h⟩ := (BoundaryPart.whole V).exists_isCover_base J
  exact exists_restricts_of_isCover h (S.restricts_bd x) (he ▸ restricts_cylinderEnd hc (.inl rfl))

/-- The field with a shorter collar is the restriction of the one with a longer collar. -/
theorem restricts_collarShort {a b t : ℝ} (hat : a < t) (htb : t < b) {y : S.Field V.boundary}
    {x : S.Field V} {c : S.Field (V.boundary.cylinder (.mk (hat.trans htb)))}
    {c' : S.Field (V.boundary.cylinder (.mk hat))}
    {w : S.Field (withCollar V (.mk (hat.trans htb)))} {w' : S.Field (withCollar V (.mk hat))}
    (hc : S.Restricts (V.boundary.cylinderProj _) y c)
    (hc' : S.Restricts (V.boundary.cylinderProj _) y c')
    (hx : S.Restricts (externalCollar V (.mk (hat.trans htb))).incl w x)
    (hw : S.Restricts (collarMap V (.mk (hat.trans htb))) w c)
    (hx' : S.Restricts (externalCollar V (.mk hat)).incl w' x)
    (hw' : S.Restricts (collarMap V (.mk hat)) w' c') :
    S.Restricts (collarShort V hat htb) w w' := by
  obtain ⟨e, -, H⟩ := (BoundaryPart.whole V).exists_isCover_base (.mk hat)
  exact restricts_of_isCover H hx' hw' hx
    (S.restricts_comp (f := collarMap V (.mk (hat.trans htb))) hw
      (S.restricts_of_comp (V.boundary.isPL_cylinderIncl (OneBall.subset_left hat htb)) hc hc'))

end SystemOfFields

/-- Two linear combinations that differ term by term by elements of a submodule. -/
theorem sub_mapDomain_mem {α β K : Type*} [CommRing K] {N : Submodule K (β →₀ K)} {f g : α → β}
    {u : α →₀ K} (h : ∀ x ∈ u.support, Finsupp.single (f x) 1 - Finsupp.single (g x) 1 ∈ N) :
    u.mapDomain f - u.mapDomain g ∈ N := by
  rw [Finsupp.mapDomain, Finsupp.mapDomain, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun x hx => ?_
  have := N.smul_mem (u x) (h x hx)
  rwa [smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one] at this

namespace IsLocalRelation

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K]
  {U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary → Submodule K (S.Field B →₀ K)}

/-- **Gluing in several steps.**  Let a ball `B` be glued in several steps from a ball `B'` and from
`B''`, where parts of the boundary of `B'` may be glued together.  Gluing a field `r` on `B''` to
the terms of a relation on `B'` gives a relation on `B`. -/
theorem mapDomain_mem (hU : IsLocalRelation S U) {B' B'' Z B : Manifold (n + 1)} {i : B' → Z}
    {j : B'' → Z} (hij : Manifold.IsSum i j) (h : GluingSequence Z B) (hB' : B'.IsBall)
    (hB : B.IsBall) (r : S.Field B'') (glued : S.Field B' → S.Field B) {b' b u}
    (hu : u ∈ U B' hB' b') (H : ∀ x ∈ u.support, ∃ z, S.Splits h (glued x) z ∧
      S.Restricts i z x ∧ S.Restricts j z r ∧ S.bd (glued x) = b) :
    u.mapDomain glued ∈ U B hB b := by
  classical
  obtain hu0 | ⟨x₀, hx₀⟩ := u.support.eq_empty_or_nonempty
  · rw [Finsupp.support_eq_empty.1 hu0, Finsupp.mapDomain_zero]
    exact zero_mem _
  have hb' := hU.bd_eq_of_mem hu
  obtain ⟨o, ho, htop, hφ⟩ := hU.exists_isCollared hij h hB b'
  have : Nonempty (S.Field B') := ⟨x₀⟩
  choose! φ hφ hφb hφe hφU using hφ
  -- the fields that are glued from the squeezed fields
  let G (p : S.Field B') : S.Field B :=
    if hp : ∃ y z, S.Splits h y z ∧ S.Restricts i z p ∧ S.Restricts j z r then hp.choose
    else glued p
  have hG {p y z} (hy : S.Splits h y z) (hp : S.Restricts i z p) (hr : S.Restricts j z r) :
      G p = y := by
    have hex : ∃ y z, S.Splits h y z ∧ S.Restricts i z p ∧ S.Restricts j z r := ⟨y, z, hy, hp, hr⟩
    obtain ⟨z', hy', hp', hr'⟩ := hex.choose_spec
    obtain rfl := S.eq_of_restricts_summands hij hp hr hp' hr'
    exact (dif_pos hex).trans (hy'.eq hy)
  have key (x) (hx : x ∈ u.support) : ∃ z, S.Splits h (G (φ x)) z ∧ S.Restricts i z (φ x) ∧
      S.Restricts j z r ∧ S.bd (G (φ x)) = b ∧
        Finsupp.single (glued x) 1 - Finsupp.single (G (φ x)) 1 ∈ U B hB b := by
    obtain ⟨z, hz, hzi, hzj, hb⟩ := H x hx
    obtain ⟨z', hz'i, hz'j⟩ := S.exists_sum hij (φ x) r
    obtain ⟨y, hy, hyb⟩ := S.exists_splits h hz (S.bd_eq_of_summands hij hzi hz'i hzj hz'j
      ((hb' x hx).trans (hφb x (hb' x hx)).symm) rfl)
    obtain ⟨-, hm⟩ := hφU x (hb' x hx) z z' _ y r hzi hzj hz'i hz'j hz hy
    rw [hG hy hz'i hz'j]
    exact ⟨z', hy, hz'i, hz'j, hyb.symm.trans hb, hb ▸ hm⟩
  have hv : u.mapDomain φ ∈ U B' hB' b' := by
    have h1 : u.mapDomain id - u.mapDomain φ ∈ U B' hB' b' := sub_mapDomain_mem fun x hx => by
      have := hU.sub_mem hB' ((hφb x (hb' x hx)).trans (hb' x hx).symm) (hφe x (hb' x hx))
      rwa [hb' x hx] at this
    rw [Finsupp.mapDomain_id] at h1
    exact (Submodule.sub_mem_iff_right _ hu).1 h1
  have hsub : u.mapDomain glued - u.mapDomain (G ∘ φ) ∈ U B hB b :=
    sub_mapDomain_mem fun x hx => (key x hx).choose_spec.2.2.2.2
  refine (Submodule.sub_mem_iff_left _ ?_).1 hsub
  rw [Finsupp.mapDomain_comp]
  -- cut `B` along a level in the collar of `B'` at which the glued fields split
  obtain ⟨e, he, he', heb⟩ := exists_homeo_of_isFull (OneBall.mk (zero_lt_one' ℝ)) ho htop
  obtain ⟨Φ, hΦ, T₀, hT₀, hcov⟩ := exists_isCover_collar hij h e heb
  choose T hT hTr using fun y : S.Field B => exists_isMeagre_restricts hΦ y
  obtain ⟨t, ⟨h0, h1⟩, ht⟩ := (hT₀.isMeagre.union (isMeagre_iUnion fun x : u.support =>
    hT (G (φ x)))).exists_mem_Ioo (zero_lt_one' ℝ)
  obtain ⟨M, M', N, m, m', s, s', κ, f, g, hs, hm', hκ, hf, hg, hfm, hgm, hfg⟩ :=
    hcov t (fun h => ht (.inl h)) h0 h1
  obtain ⟨e₁, he₁, he₁', -⟩ := exists_homeo_of_isFull (OneBall.mk h0) ho htop
  obtain ⟨c, hc⟩ := S.exists_restricts_product n.lt_succ_self
    (.inl (B'.boundary.isProduct_cylinderProj (OneBall.mk (zero_lt_one' ℝ)))) b'
  obtain ⟨c₁, hc₁⟩ := S.exists_restricts_product n.lt_succ_self
    (.inl (B'.boundary.isProduct_cylinderProj (OneBall.mk h0))) b'
  obtain ⟨c₂, hc₂⟩ := S.exists_restricts_product n.lt_succ_self
    (.inl (B'.boundary.isProduct_cylinderProj (OneBall.mk h1))) b'
  let ε : B'.Homeo M := e₁.symm.trans κ
  have hε (p) : S.map ε.symm (S.map ε p) = p := S.map_map_symm ε.symm p
  -- below the level they are the squeezed fields, above it they do not depend on `x`
  have hcut (x) (hx : x ∈ u.support) : S.Restricts m (G (φ x)) (S.map ε (φ x)) ∧
      ∃ y, S.Restricts m' (G (φ x)) y ∧ S.Restricts f y r ∧ S.Restricts g y c₂ := by
    obtain ⟨z, hz, hzi, hzj, -⟩ := key x hx
    obtain ⟨w, hw, hwc⟩ := SystemOfFields.exists_withCollar ((hb' x hx).symm ▸ hc)
    obtain ⟨w₁, hw₁, hwc₁⟩ := SystemOfFields.exists_withCollar ((hb' x hx).symm ▸ hc₁)
    have h2 := (hφ x (hb' x hx)).map_eq he he' hw ((hb' x hx).symm ▸ hc) hwc
    have h3 := (hφ x (hb' x hx)).map_eq he₁ he₁' hw₁ ((hb' x hx).symm ▸ hc₁) hwc₁
    have h4 : S.Restricts (h.proj ∘ i ∘ e) (G (φ x)) w :=
      S.restricts_comp hz.restricts_proj (S.restricts_comp hzi (h2 ▸ S.restricts_map e w))
    obtain ⟨y, hy⟩ := hTr (G (φ x)) t (fun h => ht (.inr (mem_iUnion.2 ⟨⟨x, hx⟩, h⟩))) M' m'
      (.inr ⟨hs.isPL_right, hs.injective_right, hm'⟩)
    refine ⟨?_, y, hy, S.restricts_of_comp hf hy (hfm ▸ S.restricts_comp hz.restricts_proj hzj),
      S.restricts_of_comp hg hy (hgm ▸ S.restricts_comp (f := h.proj ∘ i ∘ e)
        h4 (S.restricts_comp (f := collarMap B' _) hwc (S.restricts_of_comp
          (B'.boundary.isPL_cylinderIncl (OneBall.subset_right h0 h1)) hc hc₂)))⟩
    have h5 : (m ∘ κ) ∘ κ.symm = m := funext fun y => congrArg m (κ.apply_symm_apply y)
    have h6 : S.map ε (φ x) = S.map κ w₁ := by
      rw [← h3, S.map_trans]
      exact congrArg (S.map κ) (S.map_map_symm e₁.symm w₁)
    rw [← h5, hκ, h6]
    exact S.restricts_comp (S.restricts_comp (f := h.proj ∘ i ∘ e) h4
      (SystemOfFields.restricts_collarShort h0 h1 hc hc₁ hw hwc hw₁ hwc₁))
        (S.restricts_map_symm κ w₁)
  obtain ⟨-, y, hy, hyr, hyc⟩ := hcut x₀ hx₀
  obtain ⟨Z', i', j', hij'⟩ := exists_isSum M M'
  have hM : M.IsBall := hB'.elim fun η => ⟨ε.symm.trans η⟩
  have hi' : (gluingOfCover hij' hs).proj ∘ i' = m := funext (gluingOfCover_proj_left hij' hs)
  have hj' : (gluingOfCover hij' hs).proj ∘ j' = m' := funext (gluingOfCover_proj_right hij' hs)
  have hu' : (u.mapDomain φ).mapDomain (S.map ε) ∈ U M hM (S.map ε.boundary b') :=
    hU.map_rel hB' hM ε b' ▸ Submodule.mem_map_of_mem hv
  have := hU.ideal hM hB (gluingOfCover hij' hs) y (G ∘ S.map ε.symm) (b := b) hij'
    (hi'.symm ▸ hs.injective_left) (hj'.symm ▸ hs.injective_right) hu' fun p hp => by
      obtain ⟨_, hp', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp')
      obtain ⟨h1, y', hy', hyr', hyc'⟩ := hcut x hx
      obtain rfl := SystemOfFields.eq_of_restricts₂ hfg hyr hyc hyr' hyc'
      rw [hi', hj', comp_apply, hε]
      exact ⟨h1, hy', (key x hx).choose_spec.2.2.2.1⟩
  rwa [← Finsupp.mapDomain_comp, comp_assoc, (funext hε : S.map ε.symm ∘ S.map ε = id)] at this

end IsLocalRelation

/-- **The ideal law for one gluing is enough.**  Let every field that restricts along a gluing
decomposition be glued along it step by step, as strict associativity demands.  Then a family `U` of
submodules is a local relation if and only if it is functorial, contains the differences of extended
isotopic fields and is an ideal for the gluing of a ball from two of its parts in one step. -/
theorem LocalRelations.exists_rel_eq_iff {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w}
    [CommRing K] {U : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary →
      Submodule K (S.Field B →₀ K)}
    (hS : ∀ {Z B : Manifold (n + 1)} (h : GluingSequence Z B) (y : S.Field B) (z : S.Field Z),
      S.Restricts h.proj y z → S.Splits h y z) :
    (∃ L : LocalRelations S K, L.rel = U) ↔ IsLocalRelation S U := by
  constructor
  · rintro ⟨L, rfl⟩
    refine ⟨L.bd_eq_of_mem, L.map_rel, fun hB x y h h' =>
      L.sub_mem_of_extendedIsotopic hB x y ⟨⟨rfl, h⟩, h'⟩, ?_⟩
    intro B' B'' Z B i j hB' hB g r glued b' b u hij _ _ hu H
    exact L.ideal hB' hB (.glue g (.homeo (.refl _))) r glued hij hu H
  · intro hU
    refine ⟨⟨U, hU.bd_eq_of_mem, hU.map_rel, ?_, ?_⟩, rfl⟩
    · rintro B b hB x y ⟨⟨rfl, h⟩, h'⟩
      exact hU.sub_mem hB h h'
    · intro B' B'' Z B i j hB' hB h r glued b' b u hij hu H
      refine hU.mapDomain_mem hij h hB' hB r glued hu fun x hx => ?_
      obtain ⟨hx, hr, hb⟩ := H x hx
      obtain ⟨z, hz, hzr⟩ := S.exists_sum hij x r
      exact ⟨z, hS h _ z (S.restricts_sum hij hz hzr hx hr), hz, hzr, hb⟩

end PLBlob
