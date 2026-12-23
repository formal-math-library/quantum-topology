import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SlabSquare
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs.PaintingCylinder

/-!
# The balls of a tight carving as prisms

A frame makes every slab a square times the interval. Each ball with a face is then a disc times
the interval: the upright segments of its faces and of the squares of its band sides are fibres,
and its points in the boundary of the manifold are the ends.

## Main definitions

* `Canon.Carving.Frame`, `Canon.Carving.BallProduct`

## Main results

* `Canon.Carving.IsTight.exists_frame`, `Canon.Carving.Frame.exists_ballProduct`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Squares on the discs of the slabs with upright sides in the band and level sides in the
boundary of the manifold. -/
structure Frame {W : Type} [TopologicalSpace W] (K : Carving W) where
  /-- The squares. -/
  chart : Fin K.numSlabs → (I × I ≃ₜ closedBall (0 : E2) 1)
  norm_eq_one_iff : ∀ i z, ‖(chart i z : E2)‖ = 1 ↔ (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1)
  mem_bandSides_iff : ∀ i z t, K.slab i (chart i z, t) ∈ K.bandSides ↔ z.1 = 0 ∨ z.1 = 1
  mem_outer_iff : ∀ i z t, K.slab i (chart i z, t) ∈ K.outer ↔ z.2 = 0 ∨ z.2 = 1

/-- A ball as a disc times the interval, with squares on its part of the band. -/
structure BallProduct {W : Type} [TopologicalSpace W] {K : Carving W} (F : K.Frame) (C : Set W)
    where
  /-- The squares on the band sides. -/
  Square : Type
  [finite_square : Finite Square]
  /-- The product. -/
  product : C(planeDisc × I, W)
  /-- The squares. -/
  square : Square → C(I × I, W)
  /-- The side of a square on an upright side of a face. -/
  glue : {p // range (slabFace K.slab p) ⊆ C} × Bool ≃ Square × Bool
  injective_product : Injective product
  range_product : range product = C
  product_mem_outer_iff : ∀ z, product z ∈ K.outer ↔ z.2 = 0 ∨ z.2 = 1
  face_upright : ∀ p, range (slabFace K.slab p) ⊆ C → ∀ a, ∃ x d, ∀ s,
    slabFace K.slab p (F.chart p.1 (a, s)) = product (x, cond d (σ s) s)
  square_upright : ∀ j a, ∃ x d, ∀ s, square j (a, s) = product (x, cond d (σ s) s)
  injective_square : ∀ j, Injective (square j)
  disjoint_square : Pairwise (Disjoint on fun j => range (square j))
  square_mem_bandSides : ∀ j z, square j z ∈ K.bandSides
  square_mem_outer_iff : ∀ j z, square j z ∈ K.outer ↔ z.2 = 0 ∨ z.2 = 1
  square_mem_slab : ∀ j z i, square j z ∈ range (K.slab i) → z.1 = 0 ∨ z.1 = 1
  exists_square : ∀ y ∈ C, y ∈ K.bandSides → (∀ i, y ∉ range (K.slab i)) →
    ∃ j z, square j z = y
  square_glue : ∀ p : {p // range (slabFace K.slab p) ⊆ C}, ∀ b, ∃ ε : Bool, ∀ s,
    square (glue (p, b)).1 (cond (glue (p, b)).2 1 0, s) =
      slabFace K.slab p.1 (F.chart p.1.1 (cond b 1 0, cond ε (σ s) s))

variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [CompactSpace W]
  {K : Carving W}

/-- A tight carving has a frame. -/
theorem IsTight.exists_frame (hK : K.IsTight) : Nonempty K.Frame := by
  choose κ hn hd hl using hK.exists_slab_square
  have hcorner : ∀ i z, z ∈ K.crossings i →
      ∃ a b : Bool, z = κ i (cond a 1 0, cond b 1 0) := by
    intro i
    let c : Bool × Bool → closedBall (0 : E2) 1 := fun q => κ i (cond q.1 1 0, cond q.2 1 0)
    have hc : Injective c := fun q q' h => by
      have := (κ i).injective h
      obtain ⟨a, b⟩ := q
      obtain ⟨a', b'⟩ := q'
      cases a <;> cases a' <;> cases b <;> cases b' <;> simp at this ⊢
    have hsub : range c ⊆ K.crossings i := range_subset_iff.2 fun q =>
      (hK.isTransverse.slab_mem_iff (w := (c q, ⟨0, by norm_num⟩))).1 (bandSides_inter_outer.le
        ⟨hd i _ (by cases q.1 <;> simp) _, hl i _ (by cases q.2 <;> simp) _⟩)
    have := Set.eq_of_subset_of_ncard_le hsub (by
      rw [hK.ncard_crossings, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hc]
      simp) (hK.isTransverse.finite_crossings i)
    intro z hz
    obtain ⟨⟨a, b⟩, rfl⟩ := this.ge hz
    exact ⟨a, b, rfl⟩
  have hrim : ∀ i z t, K.slab i (κ i z, t) ∈ K.bandSides ∨ K.slab i (κ i z, t) ∈ K.outer →
      (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1) := fun i z t h =>
    (hn i z).1 ((K.slabsInBody.mem_iff i (κ i z, t)).1 h.symm)
  have hboth : ∀ i z t, K.slab i (κ i z, t) ∈ K.bandSides → K.slab i (κ i z, t) ∈ K.outer →
      (z.1 = 0 ∨ z.1 = 1) ∧ (z.2 = 0 ∨ z.2 = 1) := fun i z t h h' => by
    obtain ⟨a, b, hab⟩ := hcorner i _
      ((hK.isTransverse.slab_mem_iff (w := (κ i z, t))).1 (bandSides_inter_outer.le ⟨h, h'⟩))
    rw [(κ i).injective hab]
    cases a <;> cases b <;> simp
  exact ⟨⟨κ, hn, fun i z t => ⟨fun h => (hrim i z t (Or.inl h)).elim id
      fun h' => (hboth i z t h (hl i z h' t)).1, fun h => hd i z h t⟩,
    fun i z t => ⟨fun h => (hrim i z t (Or.inr h)).elim
      (fun h' => (hboth i z t (hd i z h' t) h).2) id, fun h => hl i z h t⟩⟩⟩

/-- A ball with a face is a prism. -/
theorem Frame.exists_ballProduct (F : K.Frame) (hK : K.IsTight) {C : Set W}
    (hC : C ∈ K.ballComponents) {p₀ : Fin K.numSlabs × Bool} {w₀ : closedBall (0 : E2) 1}
    (h₀ : slabFace K.slab p₀ w₀ ∈ C) : Nonempty (BallProduct F C) := by
  obtain ⟨V, E, _, _, _, P, e, face, he, her, hfi, hfr, hdisc, hdk, hlt, -⟩ :=
    hK.exists_painting hC h₀
  let κ : V → (I × I ≃ₜ closedBall (0 : E2) 1) := fun v => F.chart (face v).1
  have hκ : P.IsFramed κ := by
    refine ⟨fun v z => F.norm_eq_one_iff _ z, fun v z hz => (hdk _).2 ?_,
      fun v z hz => (hlt _).2 ?_⟩
    · exact (hdisc v (κ v z)).symm ▸ (F.mem_bandSides_iff _ z _).2 hz
    · exact (hdisc v (κ v z)).symm ▸ (F.mem_outer_iff _ z _).2 hz
  obtain ⟨D, _, q, π, hqi, hqd, hqk, hql, hqv, hqc, hqg⟩ := P.exists_squares hκ
  obtain ⟨θ, hθc, hθi, hθs, hθl, hθv, hθq⟩ :=
    P.exists_cylinder hκ q π hqi hqd hqk hql hqv hqc hqg
  -- fill the cylinder with the ball
  obtain ⟨ψ, hψ⟩ := exists_ball_sphere hC
  have hB : IsEmbedding fun p => (ψ.symm p : W) :=
    IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding
  have hBs : (fun p => (ψ.symm p : W)) '' {p | ‖p.1‖ = 1} = (e ∘ θ) '' cylinderFrontier := by
    rw [image_comp, hθs, image_univ, her]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(ψ.symm p).2, (hψ _).1 ((ψ.apply_symm_apply p).symm ▸ hp)⟩
    · rintro ⟨hx, hc⟩
      exact ⟨ψ ⟨x, hx⟩, (hψ _).2 hc, congrArg Subtype.val (ψ.symm_apply_apply _)⟩
  obtain ⟨H, hH, hHr, hHθ⟩ := exists_embedding_cylinder_of_ball
    (he.continuous.comp_continuousOn hθc) (fun a ha b hb h => hθi ha hb (he.injective h)) hB hBs
  have hHC : range H = C := by
    rw [hHr]
    ext x
    exact ⟨fun ⟨p, hp⟩ => hp ▸ (ψ.symm p).2,
      fun hx => ⟨ψ ⟨x, hx⟩, congrArg Subtype.val (ψ.symm_apply_apply _)⟩⟩
  have hHo : ∀ z, H z ∈ K.outer ↔ z.2 = 0 ∨ z.2 = 1 := fun z => by
    by_cases hz : z ∈ cylinderFrontier
    · rw [hHθ z hz, Function.comp_apply, ← hlt]
      exact hθl z hz
    · refine iff_of_false (fun hout => hz ?_) fun h => hz (Or.inr h)
      obtain ⟨u, hu⟩ := her.ge (show H z ∈ _ from ⟨hHC.le (mem_range_self z), Or.inl (Or.inl hout)⟩)
      obtain ⟨z', hz', rfl⟩ := hθs.ge (mem_univ u)
      exact hH.injective ((hHθ z' hz').trans hu) ▸ hz'
  let g : {p // range (slabFace K.slab p) ⊆ C} → V := fun p => ((hfr p.1).2 p.2).choose
  have hg : ∀ p, face (g p) = p.1 := fun p => ((hfr p.1).2 p.2).choose_spec
  have hgb : Bijective g := ⟨fun p p' h => Subtype.ext ((hg p).symm.trans (h ▸ hg p')),
    fun v => ⟨⟨face v, (hfr _).1 (mem_range_self v)⟩, hfi (hg _)⟩⟩
  refine ⟨⟨D, ⟨H, hH.continuous⟩, fun j => ⟨e ∘ q j, he.continuous.comp (q j).continuous⟩,
    ((Equiv.ofBijective g hgb).prodCongr (Equiv.refl Bool)).trans π, hH.injective, hHC, hHo,
    fun p hp a => ?_, fun j a => ?_, fun j => he.injective.comp (hqi j), fun j j' hjj => ?_,
    fun j z => (hdk _).1 (hqk j z), fun j z => (hlt _).symm.trans (hql j z), fun j z i hi => ?_,
    fun y hy hyb hyoff => ?_, fun p b => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := (hfr p).2 hp
    obtain ⟨x, d, hx, hs⟩ := hθv v a
    refine ⟨x, d, fun s => ?_⟩
    show _ = H _
    rw [hHθ (x, _) (Or.inl hx), Function.comp_apply, ← hs, hdisc]
  · obtain ⟨x, d, hx, hs⟩ := hθq j a
    refine ⟨x, d, fun s => ?_⟩
    show e (q j (a, s)) = H _
    rw [hHθ (x, _) (Or.inl hx), Function.comp_apply, ← hs]
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact (hqd hjj).ne_of_mem (mem_range_self z) (mem_range_self z') (he.injective hz').symm
  · obtain ⟨w, hw⟩ := hi
    have hzC := her.le (mem_range_self (q j z))
    obtain ⟨b, hb⟩ := exists_slabFace_of_mem_balls (i := i) (w := w)
      (hw.symm ▸ ballComponent_subset hC hzC.1)
    have hf : slabFace K.slab (i, b) w.1 = e (q j z) := hb.trans hw
    obtain ⟨v, hv⟩ := (hfr (i, b)).2 (range_slabFace_subset hC (hf.symm ▸ hzC.1))
    exact hqv j z v ⟨w.1, he.injective ((hdisc v w.1).trans (hv.symm ▸ hf))⟩
  · obtain ⟨u, rfl⟩ := her.ge (show y ∈ _ from ⟨hy, Or.inl (Or.inr hyb)⟩)
    obtain ⟨j, z, rfl⟩ := hqc u ((hdk u).2 hyb) fun v ⟨w, hw⟩ =>
      hyoff (face v).1 ⟨_, (hdisc v w).symm.trans (congrArg e hw)⟩
    exact ⟨j, z, rfl⟩
  · obtain ⟨ε, hε⟩ := hqg (g p, b)
    refine ⟨ε, fun s => ?_⟩
    show e (q (π (g p, b)).1 _) = _
    rw [← hg p, ← hdisc]
    exact congrArg e (hε s)

end Canon.Carving
