/-
Straightening the images of all the lifted edges in the universal cover of a triangulated
surface.
-/
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.PruneEdge
import Canon.Lemmas.TopManifold.Boundary

/-!
# Straightening all the lifted edges

Let `side' : G × F → Fin 3 → E` label the sides of the copies `(g, f)` of finitely many ideal
triangles so that the copies form a tree, let the group `G` act on the glued space `X` by
translation of the copies, and let `p : X → S` be the quotient covering map of this action; this
is the universal cover of a triangulated surface `S`, glued from the lifts of the faces.  Let `Θ`
be a homeomorphism of `X` that commutes with `G` and is the identity near the missing vertices.

This file proves that the images under `Θ` of all the sides of all the copies can be brought
back onto the sides at once, by a homeomorphism of `X` that commutes with `G`, covers a
homeomorphism of `S` isotopic to the identity and is the identity near the missing vertices
(`Surface.IdealRealization.exists_homeomorph_straighten_all`).  The lifts of one edge of `S` are
treated together: the image of one of them is pushed into the open square of its two faces
(`Surface.IdealRealization.exists_homeomorph_prune_edge`) and straightened there
(`Surface.IdealRealization.exists_homeomorph_straighten_edge`), by homeomorphisms that preserve
the sides already straightened.

## Main statements

* `Surface.IdealRealization.image_sideSet_eq_of_isBoundarySide`: a homeomorphism that is the
  identity near the missing vertices preserves every boundary side.
* `Surface.IdealRealization.exists_homeomorph_straighten_one`: one more lifted edge is
  straightened, the sides that are preserved remain so.
* `Surface.IdealRealization.exists_homeomorph_straighten_all`: all the lifted edges are
  straightened.
-/

open Set Topology

open scoped Manifold

namespace Surface

namespace IdealRealization

/-- The sides of a glued space of ideal triangles form a locally finite family. -/
theorem locallyFinite_sideSet {F E : Type*} {side : F → Fin 3 → E} (hs : SideLeTwo side) :
    LocallyFinite fun q : F × Fin 3 => sideSet side q.1 q.2 := by
  intro z
  obtain ⟨t, ht, hfin⟩ := locallyFinite_range_mk hs z
  refine ⟨t, ht, (hfin.prod (finite_univ : (univ : Set (Fin 3)).Finite)).subset ?_⟩
  rintro ⟨c, m⟩ ⟨w, hw, hwt⟩
  exact ⟨⟨w, sideSet_subset_range_mk side c m hw, hwt⟩, mem_univ _⟩

/-- **Boundary sides are preserved.**  A homeomorphism of a glued space of ideal triangles that
is the identity near the missing vertices maps every side that is glued to no other side onto
itself: it preserves the boundary of the glued space, of which the boundary sides are the
connected components. -/
theorem image_sideSet_eq_of_isBoundarySide {F E : Type*} {side : F → Fin 3 → E}
    (hs : SideLeTwo side) (Θ : IdealRealization side ≃ₜ IdealRealization side) {r : ℝ}
    (hr : r < 1) (hΘr : ∀ z, r < sumSq side z → Θ z = z) {c : F} {m : Fin 3}
    (hb : IsBoundarySide side c m) : Θ '' sideSet side c m = sideSet side c m := by
  have : Fact (SideLeTwo side) := ⟨hs⟩
  -- the boundary is the union of the boundary sides, and homeomorphisms preserve it
  have hB : ∀ z, z ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔
      ∃ (c' : F) (m' : Fin 3), IsBoundarySide side c' m' ∧ z ∈ sideSet side c' m' := by
    intro z
    rw [boundary_eq]
    constructor
    · rintro ⟨g, x, j, rfl, hx, hb'⟩
      exact ⟨g, j, hb', x, hx, rfl⟩
    · rintro ⟨c', m', hb', x, hx, rfl⟩
      exact ⟨c', x, m', rfl, hx, hb'⟩
  have hΦB : ∀ (Φ : IdealRealization side ≃ₜ IdealRealization side) (z : IdealRealization side),
      z ∈ (𝓡∂ 2).boundary (IdealRealization side) →
      Φ z ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
    intro Φ z hz
    rw [← TopManifold.boundary_eq_modelBoundary] at hz ⊢
    rw [← TopManifold.image_boundary Φ]
    exact mem_image_of_mem _ hz
  -- a homeomorphism that is the identity near the missing vertices maps the side into itself
  have key : ∀ Φ : IdealRealization side ≃ₜ IdealRealization side,
      (∀ z, r < sumSq side z → Φ z = z) → Φ '' sideSet side c m ⊆ sideSet side c m := by
    intro Φ hΦr
    have hA₂ : IsClosed (⋃ q : {q : F × Fin 3 // IsBoundarySide side q.1 q.2 ∧ q ≠ (c, m)},
        sideSet side q.1.1 q.1.2) :=
      ((locallyFinite_sideSet hs).comp_injective Subtype.val_injective).isClosed_iUnion
        fun q => isClosed_sideSet hs _ _
    have hpre : IsPreconnected (Φ '' sideSet side c m) :=
      (isPreconnected_sideSet side c m).image _ Φ.continuous.continuousOn
    have hsub : Φ '' sideSet side c m ⊆ sideSet side c m ∪
        ⋃ q : {q : F × Fin 3 // IsBoundarySide side q.1 q.2 ∧ q ≠ (c, m)},
          sideSet side q.1.1 q.1.2 := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c', m', hb', hz⟩ := (hB _).1 (hΦB Φ y ((hB y).2 ⟨c, m, hb, hy⟩))
      by_cases hq : (c', m') = (c, m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact Or.inl hz
      · exact Or.inr (mem_iUnion.2 ⟨⟨(c', m'), hb', hq⟩, hz⟩)
    obtain ⟨y₀, hy₀, hy₀r⟩ := exists_mem_sideSet_sumSq_gt side c m hr
    by_contra hcon
    obtain ⟨z, hz, hzn⟩ := not_subset.1 hcon
    obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_closed_iff.1 hpre _ _ (isClosed_sideSet hs c m) hA₂
      hsub ⟨y₀, ⟨y₀, hy₀, hΦr y₀ hy₀r⟩, hy₀⟩ ⟨z, hz, (hsub hz).resolve_left hzn⟩
    obtain ⟨q, hw'⟩ := mem_iUnion.1 hw2
    exact q.2.2 (hb q.1 (side_eq_of_mem_sideSet hs hw' hw1))
  refine Subset.antisymm (key Θ hΘr) fun z hz => ?_
  have h := key Θ.symm fun z hz => by rw [Homeomorph.symm_apply_eq, hΘr z hz]
  exact ⟨Θ.symm z, h ⟨z, hz, rfl⟩, Θ.apply_symm_apply z⟩

variable {F E : Type*} {G : Type*} [Group G] {side' : G × F → Fin 3 → E}
  [MulAction G (IdealRealization side')] {S : Type*} [TopologicalSpace S]
  {p : IdealRealization side' → S}

/-- **One more lifted edge is straightened.**  In the universal cover glued from the translates
of the faces, let `Θ` be a homeomorphism commuting with the translations, equal to the identity
near the missing vertices and preserving the boundary sides, and let the side `k` of `a` be
glued to the side `l` of `b`.  Then there is a homeomorphism `Ψ` commuting with the translations,
covering a homeomorphism isotopic to the identity and equal to the identity near the missing
vertices, that carries the image under `Θ` of the side back onto the side, and the image of
every side preserved by `Θ` back onto that side. -/
theorem exists_homeomorph_straighten_one [T2Space S] (hp : IsQuotientCoveringMap p G)
    (ht : IsTreeLabelling side')
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    {a b : G × F} {k l : Fin 3} (hne : (a, k) ≠ (b, l)) (hab : side' a k = side' b l)
    (Θ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΘG : ∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x)
    (hΘr : ∃ r < 1, ∀ z, r < sumSq side' z → Θ z = z)
    (hΘb : ∀ (c : G × F) (m : Fin 3), IsBoundarySide side' c m →
      Θ '' sideSet side' c m = sideSet side' c m) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∃ r' < 1, ∀ z, r' < sumSq side' z → Ψ z = z) ∧
      Ψ '' (Θ '' sideSet side' a k) = sideSet side' a k ∧
      ∀ (c : G × F) (m : Fin 3), Θ '' sideSet side' c m = sideSet side' c m →
        Ψ '' (Θ '' sideSet side' c m) = sideSet side' c m := by
  have hs := ht.sideLeTwo
  have := t2Space_of_sideLeTwo hs
  have hne' : a ≠ b := ht.ne_of_side_eq hne hab
  -- into the open square
  obtain ⟨Ψ₁, ψ₁, hΨ₁G, hψ₁, hiso₁, ⟨r₁, hr₁, hΨ₁r⟩, hΨ₁fix, hΨ₁U⟩ :=
    exists_homeomorph_prune_edge hp ht hinj hmk hne hab Θ hΘG hΘr hΘb
  obtain ⟨r, hr, hΘr'⟩ := hΘr
  have himg₁ : ∀ s : Set (IdealRealization side'), Θ.trans Ψ₁ '' s = Ψ₁ '' (Θ '' s) :=
    fun s => (image_image Ψ₁ Θ s).symm
  have hΘ₁G : ∀ (g : G) (x : IdealRealization side'),
      (Θ.trans Ψ₁) (g • x) = g • (Θ.trans Ψ₁) x := fun g x => by
    show Ψ₁ (Θ (g • x)) = g • Ψ₁ (Θ x)
    rw [hΘG, hΨ₁G]
  -- onto the side
  obtain ⟨Ψ₂, ψ₂, hΨ₂G, hψ₂, hiso₂, ⟨r₂, hr₂, hΨ₂r⟩, hΨ₂fix, hΨ₂e⟩ :=
    exists_homeomorph_straighten_edge hp hinj hmk hs hne' hab (Θ.trans Ψ₁) hΘ₁G
      (max_lt hr hr₁) (fun z hz => by
        show Ψ₁ (Θ z) = z
        rw [hΘr' z ((le_max_left _ _).trans_lt hz), hΨ₁r z ((le_max_right _ _).trans_lt hz)])
      (by rw [himg₁]; exact hΨ₁U)
  have himg : ∀ s : Set (IdealRealization side'), Ψ₁.trans Ψ₂ '' (Θ '' s) =
      Ψ₂ '' (Θ.trans Ψ₁ '' s) := fun s => by
    rw [himg₁]
    exact (image_image Ψ₂ Ψ₁ _).symm
  refine ⟨Ψ₁.trans Ψ₂, ψ₁.trans ψ₂, fun g x => ?_, fun x => ?_, hiso₁.trans_homeomorph hiso₂,
    ⟨max r₁ r₂, max_lt hr₁ hr₂, fun z hz => ?_⟩, ?_, fun c m hcm => ?_⟩
  · show Ψ₂ (Ψ₁ (g • x)) = g • Ψ₂ (Ψ₁ x)
    rw [hΨ₁G, hΨ₂G]
  · show ψ₂ (ψ₁ (p x)) = p (Ψ₂ (Ψ₁ x))
    rw [hψ₁, hψ₂]
  · show Ψ₂ (Ψ₁ z) = z
    rw [hΨ₁r z ((le_max_left _ _).trans_lt hz), hΨ₂r z ((le_max_right _ _).trans_lt hz)]
  · rw [himg]
    exact hΨ₂e
  · -- a side preserved by `Θ` is fixed by `Ψ₁`; it is a translate of the given side, or it
    -- does not meet the translates of the open square
    have h₁ : Θ.trans Ψ₁ '' sideSet side' c m = sideSet side' c m :=
      image_trans_eq_of_forall_eq hcm (hΨ₁fix c m hcm)
    rw [himg, h₁]
    by_cases hmeet : ∃ g : G, ∃ x ∈ sideSet side' c m,
        g • x ∈ squareChart side' a k b l '' SquareChart.inner
    · obtain ⟨g, x, hx, hgx⟩ := hmeet
      have hgx' : g • x ∈ sideSet side' (g * c.1, c.2) m := smul_mem_sideSet hmk g hx
      have hlab : side' (g * c.1, c.2) m = side' a k :=
        side_eq_of_mem_sideSet hs hgx' (mem_sideSet_of_mem_image_inner hs hne' hab hgx hgx')
      have hge : (g • ·) '' sideSet side' c m = sideSet side' a k := by
        rw [image_smul_sideSet hmk, sideSet_eq_of_side_eq hs hlab]
      have h₂ : Θ.trans Ψ₁ '' sideSet side' a k = sideSet side' a k := by
        rw [← hge, image_image_smul_comm hΘ₁G, h₁]
      rw [h₂] at hΨ₂e
      have h₃ : (g • ·) '' (Ψ₂ '' sideSet side' c m) = (g • ·) '' sideSet side' c m := by
        rw [← image_image_smul_comm hΨ₂G, hge, hΨ₂e]
      exact (MulAction.injective g).image_injective h₃
    · push Not at hmeet
      exact (image_congr fun x hx => hΨ₂fix x fun g => hmeet g x hx).trans (image_id' _)

/-- **All the lifted edges are straightened.**  In the universal cover glued from the
translates of finitely many faces, let `Θ` be a homeomorphism commuting with the translations
and equal to the identity near the missing vertices.  Then there is a homeomorphism `Ψ`
commuting with the translations, covering a homeomorphism isotopic to the identity and equal to
the identity near the missing vertices, that carries the image under `Θ` of every side of every
copy back onto that side. -/
theorem exists_homeomorph_straighten_all [Finite F] [T2Space S]
    (hp : IsQuotientCoveringMap p G) (ht : IsTreeLabelling side')
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    (Θ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΘG : ∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x)
    (hΘr : ∃ r < 1, ∀ z, r < sumSq side' z → Θ z = z) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∃ r' < 1, ∀ z, r' < sumSq side' z → Ψ z = z) ∧
      ∀ (c : G × F) (m : Fin 3), Ψ '' (Θ '' sideSet side' c m) = sideSet side' c m := by
  have hΘb : ∀ (c : G × F) (m : Fin 3), IsBoundarySide side' c m →
      Θ '' sideSet side' c m = sideSet side' c m := by
    obtain ⟨r, hr, hΘr'⟩ := hΘr
    exact fun c m hb => image_sideSet_eq_of_isBoundarySide ht.sideLeTwo Θ hr hΘr' hb
  -- the sides over the base sides of a finite set `P` are straightened, by induction on `P`
  have main : ∀ P : Set (F × Fin 3), P.Finite →
      ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
        (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
        (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
        (∃ r' < 1, ∀ z, r' < sumSq side' z → Ψ z = z) ∧
        (∀ q ∈ P, ∀ g : G,
          Ψ '' (Θ '' sideSet side' (g, q.1) q.2) = sideSet side' (g, q.1) q.2) ∧
        ∀ (c : G × F) (m : Fin 3), Θ '' sideSet side' c m = sideSet side' c m →
          Ψ '' (Θ '' sideSet side' c m) = sideSet side' c m := by
    intro P hP
    induction P, hP using Set.Finite.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl _, Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl,
        Homeomorph.IsotopicB.refl _, ⟨0, zero_lt_one, fun _ _ => rfl⟩,
        fun q hq => absurd hq (notMem_empty q), fun c m hcm => (image_id _).trans hcm⟩
    | @insert q P _ _ ih =>
      obtain ⟨Ψ', ψ', hΨ'G, hψ', hiso', ⟨r', hr', hΨ'r⟩, hΨ'P, hΨ'pres⟩ := ih
      obtain ⟨r, hr, hΘr'⟩ := hΘr
      have himg' : ∀ s : Set (IdealRealization side'), Θ.trans Ψ' '' s = Ψ' '' (Θ '' s) :=
        fun s => (image_image Ψ' Θ s).symm
      have hΘ'G : ∀ (g : G) (x : IdealRealization side'),
          (Θ.trans Ψ') (g • x) = g • (Θ.trans Ψ') x := fun g x => by
        show Ψ' (Θ (g • x)) = g • Ψ' (Θ x)
        rw [hΘG, hΨ'G]
      have hΘ'r : ∃ r < 1, ∀ z, r < sumSq side' z → (Θ.trans Ψ') z = z :=
        ⟨max r r', max_lt hr hr', fun z hz => by
          show Ψ' (Θ z) = z
          rw [hΘr' z ((le_max_left _ _).trans_lt hz), hΨ'r z ((le_max_right _ _).trans_lt hz)]⟩
      have hΘ'b : ∀ (c : G × F) (m : Fin 3), IsBoundarySide side' c m →
          Θ.trans Ψ' '' sideSet side' c m = sideSet side' c m := fun c m hb => by
        rw [himg']
        exact hΨ'pres c m (hΘb c m hb)
      -- the translates of a side preserved by an equivariant homeomorphism are preserved
      have htrans : ∀ (Φ : IdealRealization side' ≃ₜ IdealRealization side'),
          (∀ (g : G) (x : IdealRealization side'), Φ (g • x) = g • Φ x) →
          Φ '' sideSet side' (1, q.1) q.2 = sideSet side' (1, q.1) q.2 → ∀ g : G,
          Φ '' sideSet side' (g, q.1) q.2 = sideSet side' (g, q.1) q.2 := by
        intro Φ hΦG hΦ g
        have h := image_smul_sideSet hmk g ((1 : G), q.1) q.2
        rw [mul_one] at h
        rw [← h, image_image_smul_comm hΦG, hΦ]
      by_cases hb : IsBoundarySide side' (1, q.1) q.2
      · -- a boundary side: nothing to do
        refine ⟨Ψ', ψ', hΨ'G, hψ', hiso', ⟨r', hr', hΨ'r⟩, ?_, hΨ'pres⟩
        rintro q' (rfl | hq') g
        · rw [← himg']
          exact htrans _ hΘ'G (hΘ'b _ _ hb) g
        · exact hΨ'P q' hq' g
      · -- an interior side: one more edge
        unfold IsBoundarySide at hb
        push Not at hb
        obtain ⟨⟨b, l⟩, hbl, hbl'⟩ := hb
        have hbl : side' b l = side' (1, q.1) q.2 := hbl
        obtain ⟨Ψ'', ψ'', hΨ''G, hψ'', hiso'', ⟨r'', hr'', hΨ''r⟩, hΨ''e, hΨ''pres⟩ :=
          exists_homeomorph_straighten_one hp ht hinj hmk (fun h => hbl' h.symm) hbl.symm
            (Θ.trans Ψ') hΘ'G hΘ'r hΘ'b
        have himg : ∀ s : Set (IdealRealization side'), Ψ'.trans Ψ'' '' (Θ '' s) =
            Ψ'' '' (Θ.trans Ψ' '' s) := fun s => by
          rw [himg']
          exact (image_image Ψ'' Ψ' _).symm
        have himg'' : ∀ s : Set (IdealRealization side'),
            (Θ.trans Ψ').trans Ψ'' '' s = Ψ'' '' (Θ.trans Ψ' '' s) :=
          fun s => (image_image Ψ'' (Θ.trans Ψ') s).symm
        refine ⟨Ψ'.trans Ψ'', ψ'.trans ψ'', fun g x => ?_, fun x => ?_,
          hiso'.trans_homeomorph hiso'', ⟨max r' r'', max_lt hr' hr'', fun z hz => ?_⟩, ?_,
          fun c m hcm => ?_⟩
        · show Ψ'' (Ψ' (g • x)) = g • Ψ'' (Ψ' x)
          rw [hΨ'G, hΨ''G]
        · show ψ'' (ψ' (p x)) = p (Ψ'' (Ψ' x))
          rw [hψ', hψ'']
        · show Ψ'' (Ψ' z) = z
          rw [hΨ'r z ((le_max_left _ _).trans_lt hz),
            hΨ''r z ((le_max_right _ _).trans_lt hz)]
        · rintro q' (rfl | hq') g
          · rw [himg, ← himg'']
            refine htrans _ (fun g x => ?_) (by rw [himg'']; exact hΨ''e) g
            show Ψ'' (Ψ' (Θ (g • x))) = g • Ψ'' (Ψ' (Θ x))
            rw [hΘG, hΨ'G, hΨ''G]
          · rw [himg]
            exact hΨ''pres _ _ (by rw [himg']; exact hΨ'P q' hq' g)
        · rw [himg]
          exact hΨ''pres c m (by rw [himg']; exact hΨ'pres c m hcm)
  obtain ⟨Ψ, ψ, hΨG, hψ, hiso, hΨr, hΨP, -⟩ := main univ finite_univ
  exact ⟨Ψ, ψ, hΨG, hψ, hiso, hΨr, fun c m => hΨP (c.2, m) (mem_univ _) c.1⟩

end IdealRealization

end Surface
