import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Completeness

/-!
# Poincaré's theorem for ideal tetrahedra

If the faces of finitely many ideal tetrahedra are matched, horospheres included, and every edge
closes up after one full turn, then the pairings generate a group that acts freely and properly
discontinuously on hyperbolic space. Its orbit space is the space of tetrahedra without vertices
glued along their faces.

## Main results

* `Canon.IdealGluing.isUniformizingGroup`
* `Canon.IdealGluing.gluedHomeomorph`
-/

noncomputable section

open Matrix Set Filter Topology MeasureTheory
open scoped MatrixGroups Pointwise

namespace Canon.IdealGluing

open UpperHalfSpace3 IdealTetrahedron

variable {ι : Type*} [Finite ι] {D : IdealGluing ι}

instance (D : IdealGluing ι) : IsIsometricSMul D.group UpperHalfSpace3 :=
  ⟨fun γ => γ.1.isometry⟩

/-- Any two placed tetrahedra of the group at a point are in one star there. -/
theorem mem_tileStar_group (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry)
    {x : UpperHalfSpace3} {t t' : D.group × ι} (ht : x ∈ D.tile t) (ht' : x ∈ D.tile t') :
    t' ∈ D.tileStar D.groupPairing x t :=
  mem_tileStar_of_mem hD (D.isGauge_groupPairing hp) D.closure_range_groupPairing ht ht'

/-- The placed tetrahedra are locally finite. -/
theorem locallyFinite_tile (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) :
    LocallyFinite (D.tile (G := D.group)) := fun x => by
  obtain ⟨hfin, hev⟩ := finite_and_eventually_mem hD (D.isGauge_groupPairing hp)
    D.closure_range_groupPairing x
  exact ⟨_, hev, hfin.subset fun t ⟨y, hy, hy'⟩ => hy' t hy⟩

/-- The placed tetrahedra cover. -/
theorem exists_mem_tile_group [Nonempty ι] (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) (x : UpperHalfSpace3) :
    ∃ t : D.group × ι, x ∈ D.tile t :=
  exists_mem_tile hD (D.isGauge_groupPairing hp) D.closure_range_groupPairing x

/-- The group acts freely. -/
theorem eq_one_of_smul_eq [Nonempty ι] (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry)
    (γ : D.group) (x : UpperHalfSpace3) (h : γ • x = x) : γ = 1 := by
  obtain ⟨t, ht⟩ := exists_mem_tile_group hD hp x
  have hq := D.isGauge_groupPairing hp
  have ht' : x ∈ D.tile (translateTile γ t) := by
    rw [← h]; exact (mem_tile_translateTile γ t x).2 ht
  have hcoord : D.tileCoord (translateTile γ t) x = D.tileCoord t x := by
    conv_lhs => rw [← h]
    exact tileCoord_translateTile γ t x
  have hone : translateTile γ t = t → γ = 1 := fun e => by
    have := congrArg Prod.fst e
    simpa [translateTile] using this
  have hmem := mem_tileStar_group hD hp ht ht'
  rcases tile_point_cases hD hq ht with hz | ⟨a, ha, hz⟩ | ⟨F, m, δ, n₀, hF, hn₀, hw, hall⟩
  · rw [tileStar_eq_singleton hz] at hmem
    exact hone hmem
  · rw [tileStar_eq_pair hD hq ht ha hz] at hmem
    rcases hmem with e | e
    · exact hone e
    · have hzero : D.tileCoord (translateTile γ t) x (D.perm t.2 a a) = 0 := by
        rw [e, tileCoord_neighbourTile_of_zero hD hq ha, ha]
      rw [hcoord] at hzero
      exact absurd ⟨(congrArg Prod.snd e).symm, by_contra fun hne => hz _ hne hzero⟩
        (hD.ne_self t.2 a)
  · rw [← hw, tileStar_eq_walk hD hq hF hn₀ hall] at hmem
    obtain ⟨n, hn, he⟩ := hmem
    have hsame : SameEdge (D.next^[n] F) (D.next^[n₀] F) := by
      refine ⟨(congrArg Prod.snd he).trans rfl, ?_⟩
      have hiff : ∀ b, b = (D.next^[n] F).2 2 ∨ b = (D.next^[n] F).2 3 ↔
          b = (D.next^[n₀] F).2 2 ∨ b = (D.next^[n₀] F).2 3 := fun b => by
        rw [← (hall n).2, ← (hall n₀).2, he, hw, hcoord]
      have h23 : (D.next^[n] F).2 2 ≠ (D.next^[n] F).2 3 :=
        (D.next^[n] F).2.injective.ne (by decide)
      rcases (hiff _).1 (Or.inl rfl) with e2 | e2 <;> rcases (hiff _).1 (Or.inr rfl) with e3 | e3
      exacts [absurd (e2.trans e3.symm) h23, Or.inl ⟨e2, e3⟩, Or.inr ⟨e2, e3⟩,
        absurd (e2.trans e3.symm) h23]
    rcases lt_trichotomy n n₀ with hlt | rfl | hgt
    · exact absurd hsame (hF.not_sameEdge _ _ hlt hn₀)
    · exact hone (by rw [← hw]; exact he.symm)
    · refine absurd ⟨hsame.1.symm, ?_⟩ (hF.not_sameEdge _ _ hgt hn)
      rcases hsame.2 with ⟨e2, e3⟩ | ⟨e2, e3⟩
      exacts [Or.inl ⟨e2.symm, e3.symm⟩, Or.inr ⟨e3.symm, e2.symm⟩]

/-- The group acts properly discontinuously. -/
theorem properlyDiscontinuousSMul [Nonempty ι] (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) : ProperlyDiscontinuousSMul D.group UpperHalfSpace3 := by
  refine ⟨fun {K L} hK hL => ?_⟩
  have hfin := fun {M : Set UpperHalfSpace3} (hM : IsCompact M) =>
    (locallyFinite_tile hD hp).finite_nonempty_inter_compact hM
  refine ((hfin hL).prod (hfin hK)).image (fun q => q.1.1 * q.2.1⁻¹) |>.subset fun γ hγ => ?_
  obtain ⟨_, ⟨x, hxK, rfl⟩, hxL⟩ := hγ
  obtain ⟨t, ht⟩ := exists_mem_tile_group hD hp x
  exact ⟨(translateTile γ t, t), ⟨⟨γ • x, (mem_tile_translateTile γ t x).2 ht, hxL⟩,
    ⟨x, ht, hxK⟩⟩, mul_inv_cancel_right γ t.1⟩

/-- The pairings generate a group that uniformizes its orbit space. -/
theorem isUniformizingGroup [Nonempty ι] (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) :
    IsUniformizingGroup D.group (MulAction.orbitRel.Quotient D.group UpperHalfSpace3) :=
  ⟨properlyDiscontinuousSMul hD hp, eq_one_of_smul_eq hD hp, ⟨Homeomorph.refl _⟩⟩

/-! ### The glued tetrahedra -/

variable (D) in
/-- The orbit of a weighted point. -/
def toOrbit (q : WeightedPoint ι) : MulAction.orbitRel.Quotient D.group UpperHalfSpace3 :=
  Quotient.mk'' (cellPoint (D.vertex q.1.1) q.1.2)

omit [Finite ι] in
theorem cellPoint_mem_tile (hD : D.IsMatched) (q : WeightedPoint ι) :
    cellPoint (D.vertex q.1.1) q.1.2 ∈ D.tile ((1 : D.group), q.1.1) := by
  rw [mem_tile_iff, inv_one, one_smul]
  exact cellPoint_mem (hD.independent _) q.2

omit [Finite ι] in
/-- The weights of a point in the tetrahedron across a face are the matched ones. -/
theorem cellWeight_neighbourTile (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry)
    {t : D.group × ι} {a : Fin 4} {x : UpperHalfSpace3} (ha : D.tileCoord t x a = 0) :
    cellWeight (D.vertex (D.neighbourTile D.groupPairing t a).2)
        ((D.neighbourTile D.groupPairing t a).1⁻¹ • x) =
      cellWeight (D.vertex t.2) (t.1⁻¹ • x) ∘ (D.perm t.2 a).symm := by
  have hb := fun b => tileCoord_neighbourTile_of_zero hD (D.isGauge_groupPairing hp) ha b
  have hsum : ∑ l, D.tileCoord (D.neighbourTile D.groupPairing t a) x l =
      ∑ b, D.tileCoord t x b := by
    rw [← Equiv.sum_comp (D.perm t.2 a)]
    exact Finset.sum_congr rfl fun b _ => hb b
  funext l
  obtain ⟨b, rfl⟩ := (D.perm t.2 a).surjective l
  change (∑ l, D.tileCoord (D.neighbourTile D.groupPairing t a) x l)⁻¹ *
      D.tileCoord (D.neighbourTile D.groupPairing t a) x (D.perm t.2 a b) =
    (∑ l, D.tileCoord t x l)⁻¹ * D.tileCoord t x ((D.perm t.2 a).symm (D.perm t.2 a b))
  rw [hsum, hb, Equiv.symm_apply_apply]

/-- Weighted points have one orbit exactly when the gluing relates them. -/
theorem toOrbit_eq_iff (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry)
    (q q' : WeightedPoint ι) :
    D.toOrbit q = D.toOrbit q' ↔ Relation.EqvGen D.Glue q q' := by
  have hq := D.isGauge_groupPairing hp
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' h)
    set x := cellPoint (D.vertex q.1.1) q.1.2 with hx
    have ht : x ∈ D.tile ((1 : D.group), q.1.1) := cellPoint_mem_tile hD q
    have ht' : x ∈ D.tile (γ, q'.1.1) := by
      have := (mem_tile_translateTile γ _ _).2 (cellPoint_mem_tile hD q')
      change γ • cellPoint (D.vertex q'.1.1) q'.1.2 ∈ _ at this
      rw [show γ • cellPoint (D.vertex q'.1.1) q'.1.2 = x from hγ] at this
      simpa [translateTile] using this
    have key : ∀ t, t ∈ D.tileStar D.groupPairing x ((1 : D.group), q.1.1) →
        ∀ ht : x ∈ D.tile t, Relation.EqvGen D.Glue q
          ⟨(t.2, cellWeight (D.vertex t.2) (t.1⁻¹ • x)), cellWeight_mem (hD.independent _) ht⟩ := by
      intro t hstar
      induction hstar with
      | refl =>
        intro _
        convert Relation.EqvGen.refl q using 1
        refine Subtype.ext (Prod.ext rfl ?_)
        simp [hx, cellWeight_cellPoint (hD.independent _) q.2]
      | @tail u w _ hc ih =>
        intro hw
        obtain ⟨a, hu, ha, rfl⟩ := hc
        refine (ih hu).trans _ _ _ (.rel _ _ ⟨a, ?_, Prod.ext rfl ?_⟩)
        · show (∑ l, D.tileCoord u x l)⁻¹ * D.tileCoord u x a = 0
          rw [ha, mul_zero]
        · exact cellWeight_neighbourTile hD hp ha
    convert key _ (mem_tileStar_group hD hp ht ht') ht' using 1
    refine Subtype.ext (Prod.ext rfl ?_)
    show q'.1.2 = cellWeight (D.vertex q'.1.1) (γ⁻¹ • x)
    rw [show γ⁻¹ • x = cellPoint (D.vertex q'.1.1) q'.1.2 from
      inv_smul_eq_iff.2 hγ.symm, cellWeight_cellPoint (hD.independent _) q'.2]
  · intro h
    induction h with
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
    | rel q q' hr =>
      obtain ⟨a, ha, he⟩ := hr
      set x := cellPoint (D.vertex q.1.1) q.1.2 with hx
      have hca : D.tileCoord ((1 : D.group), q.1.1) x a = 0 := by
        simp [tileCoord, hx, pointCoord_cellPoint (hD.independent _) q.2, ha]
      have hmem := Cross.mem hD hq (x := x)
        ⟨a, cellPoint_mem_tile hD q, hca, rfl⟩
      have hw := cellWeight_neighbourTile hD hp hca
      have h2 : q'.1.1 = D.neighbour q.1.1 a := congrArg Prod.fst he
      have h3 : q'.1.2 = q.1.2 ∘ (D.perm q.1.1 a).symm := congrArg Prod.snd he
      have hpt := cellPoint_cellWeight (hD.independent _) hmem
      simp only [neighbourTile, one_mul, inv_inv, inv_one, one_smul] at hw hpt
      rw [hx, cellWeight_cellPoint (hD.independent _) q.2, ← hx, ← h3] at hw
      rw [hw] at hpt
      refine Quotient.sound' (MulAction.orbitRel_apply.2 ⟨(D.groupPairing q.1.1 a)⁻¹, ?_⟩)
      change (D.groupPairing q.1.1 a)⁻¹ • cellPoint (D.vertex q'.1.1) q'.1.2 = x
      rw [h2, hpt, inv_smul_smul]

variable [TopologicalSpace ι] [DiscreteTopology ι]

omit [Finite ι] in
theorem continuous_toOrbit (hD : D.IsMatched) : Continuous D.toOrbit := by
  refine continuous_quotient_mk'.comp (continuous_iff_continuousAt.2 fun q => ?_)
  have hi : Continuous fun r : WeightedPoint ι => r.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hev : ∀ᶠ r : WeightedPoint ι in 𝓝 q, r.1.1 = q.1.1 :=
    ((isOpen_discrete ({q.1.1} : Set ι)).preimage hi).mem_nhds rfl
  have hat : Tendsto (fun r : WeightedPoint ι => r.1.2) (𝓝 q) (𝓝[weightSimplex] q.1.2) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.comp continuous_subtype_val).continuousAt,
      .of_forall fun r => r.2⟩
  refine ((continuousOn_cellPoint (hD.independent q.1.1) q.1.2 q.2).tendsto.comp hat).congr' ?_
  filter_upwards [hev] with r hr
  simp only [Function.comp_apply, hr]

omit [TopologicalSpace ι] [DiscreteTopology ι] in
theorem surjective_toOrbit [Nonempty ι] (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) :
    Function.Surjective D.toOrbit := by
  intro y
  induction y using Quotient.inductionOn' with
  | h x =>
    obtain ⟨t, ht⟩ := exists_mem_tile_group hD hp x
    refine ⟨⟨(t.2, cellWeight (D.vertex t.2) (t.1⁻¹ • x)),
      cellWeight_mem (hD.independent _) ht⟩, Quotient.sound' (MulAction.orbitRel_apply.2
        ⟨t.1⁻¹, ?_⟩)⟩
    exact (cellPoint_cellWeight (hD.independent _) ht).symm

omit [DiscreteTopology ι] in
/-- The map to the orbit space is closed, as the placed tetrahedra are locally finite. -/
theorem isClosedMap_toOrbit [Nonempty ι] (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) :
    IsClosedMap D.toOrbit := by
  intro C hC
  obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  set S : D.group × ι → Set UpperHalfSpace3 := fun t =>
    D.tile t ∩ (fun x => (t.2, cellWeight (D.vertex t.2) (t.1⁻¹ • x))) ⁻¹' C' with hS
  have hclosed : IsClosed (⋃ t, S t) := by
    refine ((locallyFinite_tile hD hp).subset fun t => inter_subset_left).isClosed_iUnion
      fun t => ?_
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_tile t) hC'
    exact continuousOn_const.prodMk ((continuousOn_cellWeight (hD.independent _)).comp
      (isometry_smul UpperHalfSpace3 t.1⁻¹).continuous.continuousOn fun x hx => hx)
  convert hclosed using 1
  ext x
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' he.symm)
    change γ • cellPoint (D.vertex q.1.1) q.1.2 = x at hγ
    refine mem_iUnion.2 ⟨(γ, q.1.1), ?_, ?_⟩
    · rw [mem_tile_iff, ← hγ, inv_smul_smul]
      exact cellPoint_mem (hD.independent _) q.2
    · show (q.1.1, cellWeight (D.vertex q.1.1) (γ⁻¹ • x)) ∈ C'
      rw [← hγ, inv_smul_smul, cellWeight_cellPoint (hD.independent _) q.2]
      exact hq
  · intro hx
    obtain ⟨t, ht, htC⟩ := mem_iUnion.1 hx
    refine ⟨⟨(t.2, cellWeight (D.vertex t.2) (t.1⁻¹ • x)),
      cellWeight_mem (hD.independent _) ht⟩, htC, Quotient.sound' (MulAction.orbitRel_apply.2
        ⟨t.1⁻¹, ?_⟩)⟩
    exact (cellPoint_cellWeight (hD.independent _) ht).symm

/-- **Poincaré's theorem**: the tetrahedra without vertices, glued along their faces, are
homeomorphic to the orbit space of the group of the pairings. -/
def gluedHomeomorph [Nonempty ι] (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) :
    Quot D.Glue ≃ₜ MulAction.orbitRel.Quotient D.group UpperHalfSpace3 :=
  (Equiv.ofBijective
    (Quot.lift D.toOrbit fun q q' h => (toOrbit_eq_iff hD hp q q').2 (.rel _ _ h))
    ⟨by
      rintro ⟨q⟩ ⟨q'⟩ h
      exact Quot.eqvGen_sound ((toOrbit_eq_iff hD hp q q').1 h), fun y => by
      obtain ⟨q, hq⟩ := surjective_toOrbit hD hp y
      exact ⟨Quot.mk _ q, hq⟩⟩).toHomeomorphOfContinuousClosed
    (isQuotientMap_quot_mk.continuous_iff.2 (continuous_toOrbit hD)) fun C hC => by
      convert isClosedMap_toOrbit hD hp _ (hC.preimage continuous_quot_mk) using 1
      ext y
      constructor
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨q, rfl⟩ := Quot.mk_surjective c
        exact ⟨q, hc, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, hq, rfl⟩

end Canon.IdealGluing

end
