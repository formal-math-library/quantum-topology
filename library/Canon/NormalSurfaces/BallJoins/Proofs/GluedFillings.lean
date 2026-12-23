/-
Fillings of all tetrahedra of a gluing.
-/
import Canon.Lemmas.NormalSurface.PieceCuts
import Canon.Lemmas.NormalSurface.Skeleton.Descent
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.NormalSurfaces.BallJoins.Proofs.BallUnion

/-!
# Fillings of the tetrahedra of a gluing

The boundaries of all tetrahedra are divided into two sides in the same way on glued faces.  A
family of fillings gives two closed sets of the glued space.  Whether one of them is a union of
balls does not depend on the fillings, and is unchanged by homeomorphisms of the tetrahedra that
keep the faces and agree on glued faces.

## Main definitions

* `NormalSurfaces.IsDivision`: two sides on the boundaries, agreeing on glued faces.
* `NormalSurfaces.gluedSolid`: the union of the balls over one side in the glued space.
* `NormalSurfaces.HasBallSide`: this union is a disjoint union of balls for all fillings.

## Main results

* `NormalSurfaces.exists_homeomorph_of_compatible`: maps of the tetrahedra descend.
* `NormalSurfaces.gluedSolid_inter_image`: a piece that meets the boundary inside one open face.
* `NormalSurfaces.hasBallSide_of_exists`: one family of fillings suffices.
* `NormalSurfaces.HasBallSide.of_homeomorph`: invariance.
-/

open Set Topology BallCut NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- A homeomorphism carries a filling to a filling of the carried division. -/
def BallFilling.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {R : Set X}
    {side : Bool → Set X} (F : BallFilling R side) (e : X ≃ₜ Y) {R' : Set Y}
    {side' : Bool → Set Y} (hR : e '' R = R') (hs : ∀ b, e '' side b = side' b) :
    BallFilling R' side' where
  index := F.index
  finite := F.finite
  colour := F.colour
  part i := e '' F.part i
  block i := e '' F.block i
  isClosed_part i := e.isClosedMap _ (F.isClosed_part i)
  isConnected_part i := (F.isConnected_part i).image e e.continuous.continuousOn
  disjoint_part i j h hc := (disjoint_image_iff e.injective).2 (F.disjoint_part i j h hc)
  iUnion_part b := by rw [← image_iUnion, F.iUnion_part, hs]
  block_inter i := by rw [← hR, ← image_inter e.injective, F.block_inter]
  isBallPair_block i := by
    have h := (F.isBallPair_block i).image e
    rwa [image_union, image_iUnion,
      show (fun j : {j // j ≠ i} => e '' (F.block i ∩ F.block j)) = fun j : {j // j ≠ i} =>
        e '' F.block i ∩ e '' F.block j from funext fun j => image_inter e.injective] at h
  isBallPair_cap i j h hne := by
    rw [← image_inter e.injective, image_nonempty] at hne
    rw [← image_inter e.injective, ← image_inter e.injective]
    exact (F.isBallPair_cap i j h hne).image e
  disjoint_block i j h hd :=
    (disjoint_image_iff e.injective).2 (F.disjoint_block i j h
      ((disjoint_image_iff e.injective).1 hd))
  iUnion_block := by rw [← image_iUnion, F.iUnion_block, image_univ, e.surjective.range_eq]

/-- A solid of a carried filling is the carried solid. -/
theorem BallFilling.solid_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Set X} {side : Bool → Set X} (F : BallFilling R side) (e : X ≃ₜ Y) {R' : Set Y}
    {side' : Bool → Set Y} (hR : e '' R = R') (hs : ∀ b, e '' side b = side' b) (b : Bool) :
    (F.image e hR hs).solid b = e '' F.solid b := by
  simp only [BallFilling.solid, image_iUnion]
  rfl

variable {τ : Type} (g : TetrahedralGluing τ)

/-- Two sides of the boundaries of the tetrahedra, the same on glued faces. -/
structure IsDivision (side : τ → Bool → Set (stdSimplex ℝ (Fin 4))) : Prop where
  /-- The sides cover the boundary and lie on it. -/
  union_eq : ∀ t, side t true ∪ side t false = simplexBoundary
  /-- Glued points are on the same sides. -/
  mem_iff : ∀ t a b (x : (stdSimplex ℝ (Fin 4))), (x : Fin 4 → ℝ) a = 0 →
    (permPoint (g.vertexMap (t, a)) x ∈ side (g.partner (t, a)).1 b ↔ x ∈ side t b)

/-- The balls over one side in all tetrahedra, in the glued space. -/
def gluedSolid {side : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
    (F : ∀ t, BallFilling simplexBoundary (side t))
    (b : Bool) : Set g.space :=
  ⋃ t, (fun y => Quot.mk g.Glued ⟨t, y⟩) '' (F t).solid b

/-- For every family of fillings of the division, the side `b` is a disjoint union of balls. -/
def HasBallSide (side : τ → Bool → Set (stdSimplex ℝ (Fin 4))) (b : Bool) : Prop :=
  ∀ F : ∀ t, BallFilling simplexBoundary (side t), IsBallUnion (gluedSolid g F b)

variable {g}

/-- **Maps of the tetrahedra that keep faces and agree on glued faces descend.** -/
theorem exists_homeomorph_of_compatible (h : τ → ((stdSimplex ℝ (Fin 4)) ≃ₜ (stdSimplex ℝ (Fin 4))))
    (hf : ∀ t, IsFacePreserving (h t))
    (hglue : ∀ t a (x : (stdSimplex ℝ (Fin 4))), (x : Fin 4 → ℝ) a = 0 →
      h (g.partner (t, a)).1 (permPoint (g.vertexMap (t, a)) x) =
        permPoint (g.vertexMap (t, a)) (h t x)) :
    ∃ e : g.space ≃ₜ g.space, ∀ t y, e (Quot.mk _ ⟨t, y⟩) = Quot.mk _ ⟨t, h t y⟩ := by
  let fwd : g.space → g.space := Quot.map (fun p => ⟨p.1, h p.1 p.2⟩) fun ⟨t, x⟩ ⟨u, y⟩ hp => by
    obtain ⟨a, ha, rfl, rfl⟩ := (g.glued_iff _ _).1 hp
    exact (g.glued_iff _ _).2 ⟨a, (hf t x a).2 ha, rfl, hglue t a x ha⟩
  let bwd : g.space → g.space :=
    Quot.map (fun p => ⟨p.1, (h p.1).symm p.2⟩) fun ⟨t, x⟩ ⟨u, y⟩ hp => by
      obtain ⟨a, ha, rfl, rfl⟩ := (g.glued_iff _ _).1 hp
      have ha' : ((h t).symm x : Fin 4 → ℝ) a = 0 :=
        (hf t _ a).1 (by rw [Homeomorph.apply_symm_apply]; exact ha)
      refine (g.glued_iff _ _).2 ⟨a, ha', rfl, (Homeomorph.symm_apply_eq _).2 ?_⟩
      rw [hglue t a _ ha', Homeomorph.apply_symm_apply]
  exact ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := by
      rintro ⟨t, x⟩
      show Quot.mk g.Glued ⟨t, (h t).symm (h t x)⟩ = _
      rw [Homeomorph.symm_apply_apply]
    right_inv := by
      rintro ⟨t, x⟩
      show Quot.mk g.Glued ⟨t, h t ((h t).symm x)⟩ = _
      rw [Homeomorph.apply_symm_apply]
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_sigma fun t => continuous_sigmaMk.comp (h t).continuous))
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_sigma fun t => continuous_sigmaMk.comp (h t).symm.continuous)) },
    fun t y => rfl⟩

/-- A homeomorphism carries the glued solids along. -/
theorem image_gluedSolid {side side' : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
    (F : ∀ t, BallFilling simplexBoundary (side t))
    (F' : ∀ t, BallFilling simplexBoundary (side' t)) (b : Bool)
        (h : τ → ((stdSimplex ℝ (Fin 4)) ≃ₜ (stdSimplex ℝ (Fin 4))))
    (hF : ∀ t, h t '' (F t).solid b = (F' t).solid b) {e : g.space ≃ₜ g.space}
    (he : ∀ t y, e (Quot.mk _ ⟨t, y⟩) = Quot.mk _ ⟨t, h t y⟩) :
    e '' gluedSolid g F b = gluedSolid g F' b := by
  simp only [gluedSolid, image_iUnion, image_image, he, ← hF]

/-- **One family of fillings suffices**, since two families differ by a homeomorphism. -/
theorem hasBallSide_of_exists {side : τ → Bool → Set (stdSimplex ℝ (Fin 4))} {b : Bool}
    (F : ∀ t, BallFilling simplexBoundary (side t)) (hF : IsBallUnion (gluedSolid g F b)) :
    HasBallSide g side b := fun F' => by
  choose σ h hfix _ _ hsolid using fun t => (F t).exists_homeomorph (F' t)
  have hface : ∀ t, IsFacePreserving (h t) := fun t x a => by
    constructor
    · intro hx
      have hbd : h t x ∈ simplexBoundary := ⟨a, hx⟩
      have hxx : x = h t x := (h t).injective (hfix t _ hbd).symm
      rwa [hxx]
    · intro hx
      rwa [hfix t x ⟨a, hx⟩]
  obtain ⟨e, he⟩ := exists_homeomorph_of_compatible (g := g) h hface fun t a x hx => by
    rw [hfix t x ⟨a, hx⟩, hfix _ _ ⟨g.vertexMap (t, a) a, by rw [permPoint_apply]; exact hx⟩]
  exact image_gluedSolid F F' b h (fun t => hsolid t b) he ▸ hF.image e

/-- **Homeomorphisms of the tetrahedra that keep faces and agree on glued faces keep ball
sides.** -/
theorem HasBallSide.of_homeomorph {side side' : τ → Bool → Set (stdSimplex ℝ (Fin 4))} {b : Bool}
    (hb : HasBallSide g side b) (h : τ → ((stdSimplex ℝ (Fin 4)) ≃ₜ (stdSimplex ℝ (Fin 4))))
        (hf : ∀ t, IsFacePreserving (h t))
    (hglue : ∀ t a (x : (stdSimplex ℝ (Fin 4))), (x : Fin 4 → ℝ) a = 0 →
      h (g.partner (t, a)).1 (permPoint (g.vertexMap (t, a)) x) =
        permPoint (g.vertexMap (t, a)) (h t x))
    (hs : ∀ t c, h t '' side t c = side' t c) : HasBallSide g side' b := fun F' => by
  have hback : ∀ t c, (h t).symm '' side' t c = side t c := fun t c => by
    rw [← hs, ← image_comp, (h t).symm_comp_self, image_id]
  have hR : ∀ t, (h t).symm '' simplexBoundary = simplexBoundary := fun t => by
    conv_lhs => rw [← (hf t).image_simplexBoundary]
    rw [← image_comp, (h t).symm_comp_self, image_id]
  obtain ⟨e, he⟩ := exists_homeomorph_of_compatible (g := g) h hf hglue
  have := hb fun t => (F' t).image (h t).symm (hR t) (hback t)
  refine image_gluedSolid (fun t => (F' t).image (h t).symm (hR t) (hback t)) F' b h
    (fun t => ?_) he ▸ this.image e
  rw [BallFilling.solid_image, ← image_comp, (h t).self_comp_symm, image_id]

/-- A point inside a tetrahedron, or inside the face `a`, is glued only to itself and, on the
face, to its partner. -/
theorem eq_or_of_mk_eq {t u : τ} {x y : (stdSimplex ℝ (Fin 4))} {a : Fin 4}
    (hx : ∀ c, c ≠ a → (x : Fin 4 → ℝ) c ≠ 0)
    (h : (Quot.mk g.Glued ⟨t, x⟩ : g.space) = Quot.mk _ ⟨u, y⟩) :
    (u = t ∧ y = x) ∨ ((x : Fin 4 → ℝ) a = 0 ∧ u = (g.partner (t, a)).1 ∧
      y = permPoint (g.vertexMap (t, a)) x) := by
  have key : ∀ {p q : Σ _ : τ, (stdSimplex ℝ (Fin 4))} {c : Fin 4},
      (∀ d, (p.2 : Fin 4 → ℝ) d = 0 → d = c) →
      g.Glued p q → (p.2 : Fin 4 → ℝ) c = 0 ∧
        q = ⟨(g.partner (p.1, c)).1, permPoint (g.vertexMap (p.1, c)) p.2⟩ := by
    intro p q c hp hpq
    obtain ⟨d, hd, hq, e⟩ := (g.glued_iff _ _).1 hpq
    obtain rfl := hp d hd
    exact ⟨hd, Sigma.ext hq.symm (heq_of_eq e)⟩
  set m : Σ _ : τ, (stdSimplex ℝ (Fin 4)) :=
      ⟨(g.partner (t, a)).1, permPoint (g.vertexMap (t, a)) x⟩ with hm
  have hx' : ∀ c, (x : Fin 4 → ℝ) c = 0 → c = a := fun c hc => by_contra fun e => hx c e hc
  have hm0 : ∀ c, (m.2 : Fin 4 → ℝ) c = 0 → c = (g.partner (t, a)).2 := fun c hc => by
    obtain ⟨d, rfl⟩ := (g.vertexMap (t, a)).surjective c
    rw [hm, permPoint_apply] at hc
    rw [hx' d hc, g.vertexMap_self (t, a)]
  have hmem : (⟨u, y⟩ : Σ _ : τ, (stdSimplex ℝ (Fin 4))) ∈
      {q : Σ _ : τ, (stdSimplex ℝ (Fin 4)) | q = ⟨t, x⟩ ∨ (x : Fin 4 → ℝ) a = 0 ∧ q = m} := by
    refine mem_of_mk_eq (fun p hp q hpq => ?_) (.inl rfl) h
    rcases hp with rfl | ⟨-, rfl⟩
    · exact .inr (key hx' hpq)
    · refine .inl ((key hm0 hpq).2.trans ?_)
      simp only [hm, Prod.mk.eta, g.partner_partner, g.vertexMap_partner]
      refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun i => ?_))
      show (x : Fin 4 → ℝ) ((g.vertexMap (t, a)).symm ((g.vertexMap (t, a))⁻¹.symm i)) = _
      simp [Equiv.Perm.inv_def]
  rcases hmem with e | ⟨ha, e⟩ <;> obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 e
  exacts [.inl ⟨h1, eq_of_heq h2⟩, .inr ⟨ha, h1, eq_of_heq h2⟩]

/-- **A piece that meets the boundary inside one open face meets the balls over a side where it
does in its tetrahedron**, up to points of that side on the face. -/
theorem gluedSolid_inter_image {side : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
    (hdiv : IsDivision g side)
    (F : ∀ t, BallFilling simplexBoundary (side t)) (b : Bool) {t : τ} {a : Fin 4}
        {n : Set (stdSimplex ℝ (Fin 4))}
    (hn : ∀ x ∈ n, ∀ c, c ≠ a → (x : Fin 4 → ℝ) c ≠ 0) :
    gluedSolid g F b ∩ (fun y => Quot.mk g.Glued ⟨t, y⟩) '' n =
      (fun y => Quot.mk g.Glued ⟨t, y⟩) '' ((F t).solid b ∩ n) := by
  refine subset_antisymm ?_ fun z => ?_
  · rintro _ ⟨hz, x, hx, rfl⟩
    obtain ⟨u, y, hy, e⟩ := mem_iUnion.1 hz
    refine ⟨x, ⟨?_, hx⟩, rfl⟩
    rcases eq_or_of_mk_eq (hn x hx) e.symm with ⟨rfl, rfl⟩ | ⟨ha, rfl, rfl⟩
    · exact hy
    obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 hy
    have hbd : permPoint (g.vertexMap (t, a)) x ∈ simplexBoundary :=
      ⟨g.vertexMap (t, a) a, by rw [permPoint_apply]; exact ha⟩
    have hside : x ∈ side t b :=
      (hdiv.mem_iff t a b x ha).1 ((F _).iUnion_part b ▸
        mem_iUnion.2 ⟨⟨i, hi⟩, ((F _).block_inter i).subset ⟨hyi, hbd⟩⟩)
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 (((F t).iUnion_part b).superset hside)
    exact mem_iUnion.2 ⟨⟨j, hj⟩, (F t).part_subset_block j hxj⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_iUnion.2 ⟨t, x, hx.1, rfl⟩, x, hx.2, rfl⟩

/-- **A piece that meets the boundary inside one open face is embedded.** -/
theorem isEmbedding_mk_of_face [Finite τ] {t : τ} {a : Fin 4} {n : Set (stdSimplex ℝ (Fin 4))}
    (hn : IsClosed n)
    (hint : ∀ x ∈ n, ∀ c, c ≠ a → (x : Fin 4 → ℝ) c ≠ 0) :
    IsEmbedding fun x : n => (Quot.mk g.Glued ⟨t, x⟩ : g.space) := by
  have := g.t2Space_space
  have : CompactSpace n := isCompact_iff_compactSpace.1 hn.isCompact
  have hc : Continuous fun x : n => (Quot.mk g.Glued ⟨t, x⟩ : g.space) :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_subtype_val)
  refine (hc.isClosedEmbedding fun x y e => Subtype.ext ?_).isEmbedding
  rcases eq_or_of_mk_eq (hint x x.2) e with ⟨-, h⟩ | ⟨ha, hu, h⟩
  · exact h.symm
  -- both lie on the face, whose partner is another face
  have hy : (y : (stdSimplex ℝ (Fin 4))) ∈ n := y.2
  have hva : g.vertexMap (t, a) a = a := by
    by_contra hne
    refine hint y hy _ hne ?_
    rw [h, permPoint_apply]
    exact ha
  exact absurd (Prod.ext hu.symm ((g.vertexMap_self (t, a)).symm.trans hva)) (g.partner_ne (t, a))

end NormalSurfaces
