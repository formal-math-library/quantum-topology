import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BandAnnuli
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BandInterpolation

/-!
# A tight carving makes an interval bundle

In a tight carving each slab is a square times the interval, each ball a disc times the interval
and each piece of the band an annulus times the interval, with the boundary of the manifold at
the ends of the fibres and fibres meeting in whole fibres.

## Main results

* `Canon.Carving.IsTight.isIntervalBundleOverSurface`
-/

noncomputable section

open Set Metric Function Topology Bundle
open scoped unitInterval

namespace Canon.Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [CompactSpace W]
  {K : Carving W}

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- A ball is a disc times the interval. -/
private theorem isIntervalBundleOverSurface_ball
    (e : W ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : IsIntervalBundleOverSurface W := by
  obtain ⟨Θ, -⟩ := exists_homeomorph_cylinder_closedBall
  exact IsIntervalBundleOverSurface.of_homeomorph (e.trans Θ.symm)
    ⟨planeDisc, inferInstance, isTopologicalManifoldWithBoundary_closedBall, Prod.fst, fun b =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (planeDisc × I)).toOpenPartialHomeomorph
         baseSet := univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, mem_univ b⟩⟩

/-- Two segments are equal up to turning over. -/
private def Agree {X : Type} (γ δ : I → X) : Prop := ∃ d : Bool, ∀ s, γ s = δ (cond d (σ s) s)

private theorem Agree.symm {X : Type} {γ δ : I → X} (h : Agree γ δ) : Agree δ γ := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun s => ?_⟩
  rw [hd]
  cases d <;> simp

private theorem Agree.trans {X : Type} {γ δ η : I → X} (h : Agree γ δ) (h' : Agree δ η) :
    Agree γ η := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := h'
  refine ⟨d ^^ d', fun s => ?_⟩
  rw [hd, hd']
  cases d <;> cases d' <;> simp

/-- An upright segment of a slab. -/
private abbrev slabFibre (F : K.Frame) (i : Fin K.numSlabs) (q : I × Icc (-1 : ℝ) 1) : I → W :=
  fun s => K.slab i (F.chart i (q.1, s), q.2)

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- Upright segments of slabs that meet are equal. -/
private theorem slabFibre_eq {F : K.Frame} {i j : Fin K.numSlabs} {q q' : I × Icc (-1 : ℝ) 1}
    {s s' : I} (h : slabFibre F i q s = slabFibre F j q' s') :
    slabFibre F i q = slabFibre F j q' := by
  obtain ⟨rfl, hw⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint h
  have h1 := congrArg Prod.fst ((F.chart i).injective (congrArg Prod.fst hw))
  have h2 := congrArg Prod.snd hw
  rw [show q = q' from Prod.ext h1 h2]

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- Where an upright segment of a slab meets a ball it is a fibre of it. -/
private theorem agree_slab_product {F : K.Frame} {C : Set W} (hC : C ∈ K.ballComponents)
    (B : BallProduct F C) {i : Fin K.numSlabs} {q : I × Icc (-1 : ℝ) 1} {s : I}
    (h : slabFibre F i q s ∈ C) : ∃ x, Agree (slabFibre F i q) fun u => B.product (x, u) := by
  obtain ⟨b, hb⟩ := exists_slabFace_of_mem_balls (ballComponent_subset hC h)
  have hq : q.2 = faceLevel b :=
    (congrArg Prod.snd ((K.slabsInBody.isEmbedding i).injective hb)).symm
  have hf : slabFace K.slab (i, b) (F.chart i (q.1, s)) ∈ C := by
    rw [show slabFace K.slab (i, b) (F.chart i (q.1, s)) = K.slab i (F.chart i (q.1, s), q.2)
      from hb]
    exact h
  obtain ⟨x, d, hd⟩ := B.face_upright (i, b) (range_slabFace_subset hC hf) q.1
  refine ⟨x, d, fun u => ?_⟩
  show K.slab i (F.chart i (q.1, u), q.2) = _
  rw [hq]
  exact hd u

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
/-- Where an upright segment of a square meets a slab it is an upright segment of it. -/
private theorem agree_square_slab {F : K.Frame} {C : Set W} (B : BallProduct F C) {j : B.Square}
    {a s : I} {i : Fin K.numSlabs} (h : B.square j (a, s) ∈ range (K.slab i)) :
    ∃ (i' : Fin K.numSlabs) (q : I × Icc (-1 : ℝ) 1),
      Agree (fun u => B.square j (a, u)) (slabFibre F i' q) := by
  obtain ⟨c, rfl⟩ : ∃ c : Bool, a = cond c 1 0 := by
    rcases B.square_mem_slab j (a, s) i h with h | h <;> dsimp only at h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨⟨p, b⟩, hpb⟩ := B.glue.surjective (j, c)
  obtain ⟨ε, hε⟩ := B.square_glue p b
  rw [hpb] at hε
  exact ⟨p.1.1, (cond b 1 0, faceLevel p.1.2), ε, hε⟩

omit [T2Space W] [SecondCountableTopology W] [CompactSpace W] in
private theorem mem_of_upright {F : K.Frame} {C : Set W} (B : BallProduct F C) (j : B.Square)
    (a s : I) : B.square j (a, s) ∈ C := by
  obtain ⟨x, d, hd⟩ := B.square_upright j a
  exact hd s ▸ B.range_product.le (mem_range_self _)

omit [SecondCountableTopology W] [CompactSpace W] in
/-- The band over one piece of the surface as an annulus times the interval, its fibres on the
sides being upright segments of squares and slabs. -/
private theorem exists_band_piece (F : K.Frame)
    (hW : IsTopologicalManifoldWithBoundary 3 W) (hor : IsOrientableManifold 3 W)
    (prod : ∀ C, C ∈ K.ballComponents → BallProduct F C) (g : K.surface) :
    ∃ φ : C((Circle × Icc (-1 : ℝ) 1) × I, W), Injective φ ∧
      range φ = K.band '' (Prod.fst ⁻¹' connectedComponent g) ∧
      (∀ z, φ z ∈ manifoldBoundary 3 W ↔ z.2 = 0 ∨ z.2 = 1) ∧
      ∀ x s, φ (x, s) ∈ K.body →
        (∃ C, ∃ hC : C ∈ K.ballComponents, ∃ j a,
          Agree (fun u => φ (x, u)) fun u => (prod C hC).square j (a, u)) ∨
        ∃ i q, Agree (fun u => φ (x, u)) (slabFibre F i q) := by
  obtain ⟨P, hP, hPf⟩ := F.exists_side_annulus hW hor prod g false
  obtain ⟨Q, hQ, hQf⟩ := F.exists_side_annulus hW hor prod g true
  have hends : ∀ R : Circle × I ≃ₜ connectedComponent g,
      (∀ q, (R q : K.surface) ∈ manifoldBoundary 2 K.surface ↔ q.2 = 0 ∨ q.2 = 1) →
      R '' {q | q.2 = 0 ∨ q.2 = 1} =
        {y : connectedComponent g | (y : K.surface) ∈ manifoldBoundary 2 K.surface} := by
    intro R hR
    ext y
    obtain ⟨q, rfl⟩ := R.surjective y
    exact R.injective.mem_set_image.trans (hR q).symm
  have := K.isSurface.t2Space
  obtain ⟨Ψ, a, b, hΨt, hΨ0, hΨ1, hΨe⟩ :=
    exists_annulusInterpolation P Q ((hends P hP).trans (hends Q hQ).symm)
  let G : (Circle × Icc (-1 : ℝ) 1) × I → K.surface × Icc (-1 : ℝ) 1 := fun z =>
    (((Ψ ((z.1.1, z.2), z.1.2)).1 : K.surface), z.1.2)
  refine ⟨⟨K.band ∘ G, K.isEmbedding_band.continuous.comp (by fun_prop)⟩, ?_, ?_, fun z => ?_,
    fun x s hxs => ?_⟩
  · rintro ⟨⟨θ, t⟩, s⟩ ⟨⟨θ', t'⟩, s'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (K.isEmbedding_band.injective h)
    dsimp only at h2
    subst h2
    have := Ψ.injective (Prod.ext (Subtype.ext h1) ((hΨt _).trans (hΨt ((θ', s'), t)).symm) :
      Ψ ((θ, s), t) = Ψ ((θ', s'), t))
    obtain ⟨h3, h4⟩ := Prod.mk.inj (Prod.mk.inj this).1
    subst h3 h4
    rfl
  · refine subset_antisymm (range_subset_iff.2 fun z => ⟨G z, (Ψ _).1.2, rfl⟩) ?_
    rintro _ ⟨⟨y, t⟩, hy, rfl⟩
    obtain ⟨⟨⟨θ, s⟩, t'⟩, hz⟩ := Ψ.surjective (⟨y, hy⟩, t)
    obtain rfl : t' = t := (hΨt _).symm.trans (congrArg Prod.snd hz)
    refine ⟨((θ, t'), s), congrArg K.band (Prod.ext ?_ rfl)⟩
    exact congrArg (fun w : connectedComponent g × Icc (-1 : ℝ) 1 => (w.1 : K.surface)) hz
  · refine (K.band_mem_boundary_iff _).trans ?_
    rw [← hΨe (z.1.1, z.2) z.1.2, hends P hP]
    rfl
  · obtain ⟨θ, t⟩ := x
    obtain ⟨c, rfl⟩ := exists_eq_faceLevel (band_mem_body_iff.1 hxs)
    obtain ⟨θ', ψ, d, hψ, hf⟩ : ∃ (θ' : Circle) (R : Circle × I ≃ₜ connectedComponent g) (d : Bool),
        (∀ u, (Ψ ((θ, u), faceLevel c)).1 = R (θ', cond d (σ u) u)) ∧
        ∀ θ'', (∃ C, ∃ hC : C ∈ K.ballComponents, ∃ j a, ∃ d : Bool, ∀ s,
            K.band (R (θ'', s), faceLevel c) = (prod C hC).square j (a, cond d (σ s) s)) ∨
          ∃ i, ∃ e d : Bool, ∃ t, ∀ s, K.band (R (θ'', s), faceLevel c) =
            K.slab i (F.chart i (cond e 1 0, cond d (σ s) s), t) := by
      cases c
      · exact ⟨θ, P, false, fun u => congrArg Prod.fst (hΨ0 (θ, u)), hPf⟩
      · exact ⟨cond a θ θ⁻¹, Q, b, fun u => congrArg Prod.fst (hΨ1 (θ, u)), hQf⟩
    have key : Agree (fun u => K.band (G ((θ, faceLevel c), u)))
        fun u => K.band (ψ (θ', u), faceLevel c) :=
      ⟨d, fun u => congrArg (fun y : connectedComponent g => K.band ((y : K.surface), faceLevel c))
        (hψ u)⟩
    rcases hf θ' with ⟨C, hC, j, a', h⟩ | ⟨i, e, e', t, h⟩
    · exact Or.inl ⟨C, hC, j, a', key.trans h⟩
    · exact Or.inr ⟨i, (cond e 1 0, t), key.trans ⟨e', h⟩⟩

/-- A tight carving of an orientable manifold with boundary makes it an interval bundle over a
surface. -/
theorem IsTight.isIntervalBundleOverSurface {W : Type} [TopologicalSpace W] [CompactSpace W]
    [ConnectedSpace W] {K : Carving W} (hW : IsTopologicalManifoldWithBoundary 3 W)
    (hor : IsOrientableManifold 3 W) (hbd : (manifoldBoundary 3 W).Nonempty) (hK : K.IsTight) :
    IsIntervalBundleOverSurface W := by
  have := hW.t2Space
  have := hW.secondCountable
  by_cases hball : Nonempty (W ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · exact isIntervalBundleOverSurface_ball hball.some
  obtain ⟨F⟩ := hK.exists_frame
  have hprod : ∀ C, C ∈ K.ballComponents → Nonempty (BallProduct F C) := fun C hC => by
    obtain ⟨p, w, hpw⟩ := (hK.exists_face_or_nonempty_homeomorph_ball hbd hC).resolve_right hball
    exact F.exists_ballProduct hK hC hpw
  let prod : ∀ C, C ∈ K.ballComponents → BallProduct F C := fun C hC => (hprod C hC).some
  choose band hbinj hbr hbb hbf using fun c : ConnectedComponents K.surface =>
    exists_band_piece F hW hor prod c.exists_rep.choose
  have hrep : ∀ c : ConnectedComponents K.surface, connectedComponent c.exists_rep.choose =
      ConnectedComponents.mk ⁻¹' {c} := fun c => by
    conv_rhs => rw [← c.exists_rep.choose_spec]
    exact connectedComponents_preimage_singleton.symm
  have := K.isSurface.finite_connectedComponents
  have := (finite_ballComponents (K := K)).to_subtype
  -- the pieces
  let ι : Type := Fin K.numSlabs ⊕ K.ballComponents ⊕ ConnectedComponents K.surface
  let B : ι → Type := Sum.elim (fun _ => I × Icc (-1 : ℝ) 1)
    (Sum.elim (fun _ => planeDisc) fun _ => Circle × Icc (-1 : ℝ) 1)
  let topB : ∀ i, TopologicalSpace (B i) := by
    rintro (i | C | c) <;> dsimp only [B, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have : ∀ i, CompactSpace (B i) := by
    have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    rintro (i | C | c)
    exacts [(inferInstance : CompactSpace (I × Icc (-1 : ℝ) 1)),
      (inferInstance : CompactSpace planeDisc),
      (inferInstance : CompactSpace (Circle × Icc (-1 : ℝ) 1))]
  let slabPiece : Fin K.numSlabs → C((I × Icc (-1 : ℝ) 1) × I, W) := fun i =>
    ⟨fun z => slabFibre F i z.1 z.2, (K.slabsInBody.isEmbedding i).continuous.comp
      (((F.chart i).continuous.comp (by fun_prop)).prodMk (by fun_prop))⟩
  let φ : ∀ i, C(B i × I, W) := fun i => match i with
    | .inl i => slabPiece i
    | .inr (.inl C) => (prod C.1 C.2).product
    | .inr (.inr c) => band c
  have hbandC : ∀ {c x s} {C : K.ballComponents}, band c (x, s) ∈ C.1 →
      ∃ y, Agree (fun u => band c (x, u)) fun u => (prod C.1 C.2).product (y, u) := by
    intro c x s C hs
    rcases hbf c x s (balls_subset_body (ballComponent_subset C.2 hs)) with
      ⟨C', hC', j, a, hA⟩ | ⟨i, q, hA⟩
    · obtain ⟨d, hd⟩ := hA
      obtain rfl : C' = C.1 := ballComponent_unique hC' C.2
        (mem_of_upright (prod C' hC') j a _)
        (by
          rw [← show band c (x, s) = (prod C' hC').square j (a, cond d (σ s) s) from hd s]
          exact hs)
      obtain ⟨y, d', hy⟩ := (prod _ hC').square_upright j a
      exact ⟨y, Agree.trans ⟨d, hd⟩ ⟨d', hy⟩⟩
    · obtain ⟨d, hd⟩ := hA
      obtain ⟨y, hy⟩ := agree_slab_product C.2 (prod C.1 C.2) (q := q) (s := cond d (σ s) s)
        (i := i) (by rw [← show band c (x, s) = slabFibre F i q _ from hd s]; exact hs)
      exact ⟨y, Agree.trans ⟨d, hd⟩ hy⟩
  have hbandS : ∀ {c x s i q u}, band c (x, s) = slabFibre F i q u →
      Agree (fun u => band c (x, u)) (slabFibre F i q) := by
    intro c x s i q u h
    have hbody : band c (x, s) ∈ K.body := h ▸ K.slabsInBody.range_subset i (mem_range_self _)
    have : ∃ i' q', Agree (fun u => band c (x, u)) (slabFibre F i' q') := by
      rcases hbf c x s hbody with ⟨C', hC', j, a, ⟨d, hd⟩⟩ | h'
      · obtain ⟨i', q', hA⟩ := agree_square_slab (prod C' hC') (j := j) (a := a)
          (s := cond d (σ s) s) (i := i) ⟨_, h.symm.trans (hd s)⟩
        exact ⟨i', q', Agree.trans ⟨d, hd⟩ hA⟩
      · exact h'
    obtain ⟨i', q', d, hd⟩ := this
    rw [slabFibre_eq (h.symm.trans (hd s))]
    exact ⟨d, hd⟩
  -- pieces meet in whole fibres
  have hinj : ∀ i, Injective (φ i) := by
    rintro (i | C | c)
    · rintro ⟨⟨a, t⟩, u⟩ ⟨⟨a', t'⟩, u'⟩ h
      obtain ⟨hw, ht : t = t'⟩ := Prod.mk.inj ((K.slabsInBody.isEmbedding i).injective h)
      obtain ⟨ha, hu⟩ := Prod.mk.inj ((F.chart i).injective hw)
      exact Prod.ext (Prod.ext ha ht) hu
    · exact (prod C.1 C.2).injective_product
    · exact hbinj c
  have hmeet : ∀ i j (b : B i) (c : B j) (s t : I), φ i (b, s) = φ j (c, t) →
      Agree (fun u => φ i (b, u)) fun u => φ j (c, u) := by
    have hsame : ∀ i (b b' : B i) (s t : I), φ i (b, s) = φ i (b', t) →
        Agree (fun u => φ i (b, u)) fun u => φ i (b', u) := fun i b b' s t h => by
      have hb : b = b' := congrArg Prod.fst (hinj i h)
      subst hb
      exact ⟨false, fun _ => rfl⟩
    have hSC : ∀ i (C : K.ballComponents) q y s t,
        slabFibre F i q s = (prod C.1 C.2).product (y, t) →
        Agree (slabFibre F i q) fun u => (prod C.1 C.2).product (y, u) := fun i C q y s t h => by
      obtain ⟨y', hy'⟩ := agree_slab_product C.2 (prod C.1 C.2)
        (h.symm ▸ (prod C.1 C.2).range_product.le (mem_range_self _))
      obtain ⟨d, hd⟩ := hy'
      obtain rfl : y = y' :=
        congrArg Prod.fst ((prod C.1 C.2).injective_product (h.symm.trans (hd s)))
      exact ⟨d, hd⟩
    have hBC : ∀ c (C : K.ballComponents) x y s t,
        band c (x, s) = (prod C.1 C.2).product (y, t) →
        Agree (fun u => band c (x, u)) fun u => (prod C.1 C.2).product (y, u) :=
      fun c C x y s t h => by
      obtain ⟨y', d, hd⟩ := hbandC (C := C)
        (h.symm ▸ (prod C.1 C.2).range_product.le (mem_range_self _) : band c (x, s) ∈ C.1)
      obtain rfl : y = y' :=
        congrArg Prod.fst ((prod C.1 C.2).injective_product (h.symm.trans (hd s)))
      exact ⟨d, hd⟩
    rintro (i | C | c) (j | C' | c') b b' s t h
    · obtain rfl : i = j := (slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint h).1
      exact hsame (Sum.inl i) b b' s t h
    · exact hSC i C' b b' s t h
    · exact (hbandS h.symm).symm
    · exact (hSC j C b' b t s h.symm).symm
    · obtain rfl : C = C' := Subtype.ext (ballComponent_unique C.2 C'.2
        ((prod C.1 C.2).range_product.le ⟨(b, s), rfl⟩)
        ((prod C'.1 C'.2).range_product.le ⟨(b', t), h.symm⟩))
      exact hsame (Sum.inr (Sum.inl C)) b b' s t h
    · exact (hBC c' C b' b t s h.symm).symm
    · exact hbandS h
    · exact hBC c C' b b' s t h
    · obtain rfl : c = c' := by
        obtain ⟨q, hq, hqe⟩ := (hbr c).le ⟨(b, s), rfl⟩
        obtain ⟨q', hq', hqe'⟩ := (hbr c').le ⟨(b', t), rfl⟩
        rw [hrep, mem_preimage, mem_preimage, mem_singleton_iff] at hq hq'
        rw [← hq, ← hq', K.isEmbedding_band.injective (hqe.trans (h.trans hqe'.symm))]
      exact hsame (Sum.inr (Sum.inr c)) b b' s t h
  have houter : ∀ x ∈ K.body, x ∈ manifoldBoundary 3 W ↔ x ∈ K.outer := fun x hx =>
    ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  refine isIntervalBundleOverSurface_of_pieces hW φ hinj (fun x => ?_) hmeet ?_
  · by_cases hx : x ∈ K.body
    · by_cases hxs : x ∈ ⋃ i, range (K.slab i)
      · obtain ⟨i, ⟨w, t⟩, rfl⟩ := mem_iUnion.1 hxs
        obtain ⟨⟨a, s⟩, rfl⟩ := (F.chart i).surjective w
        exact ⟨.inl i, ((a, t), s), rfl⟩
      · have hxb : x ∈ K.balls :=
          ⟨hx, fun hm => hxs (iUnion_mono (fun i => image_subset_range _ _) hm)⟩
        let C : K.ballComponents := ⟨_, mem_image_of_mem _ hxb⟩
        obtain ⟨z, hz⟩ := (prod C.1 C.2).range_product.ge (mem_connectedComponentIn hxb)
        exact ⟨.inr (.inl C), z, hz⟩
    · obtain ⟨q, -, rfl⟩ := not_not.1 hx
      let c : ConnectedComponents K.surface := ConnectedComponents.mk q.1
      obtain ⟨z, hz⟩ := (hbr c).ge ⟨q, (hrep c).ge rfl, rfl⟩
      exact ⟨.inr (.inr c), z, hz⟩
  · rintro (i | C | c) z
    · exact (houter _ (K.slabsInBody.range_subset i (mem_range_self _))).trans
        (F.mem_outer_iff i (z.1.1, z.2) z.1.2)
    · exact (houter _ (balls_subset_body (ballComponent_subset C.2
        ((prod C.1 C.2).range_product.le (mem_range_self z))))).trans
          ((prod C.1 C.2).product_mem_outer_iff z)
    · exact hbb c z

end Canon.Carving
