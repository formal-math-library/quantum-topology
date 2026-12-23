/-
A Seifert fibred piece filled to a closed Seifert fibred manifold.
-/
import Canon.Bridge.Proofs.Heegaard.Existence
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.FillingOrientable
import Canon.Bridge.Proofs.Manifold3.GraphFilling.Domain
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.NormalSurfaces.TorusFamily.BoundaryFibres
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibredGluing
import Canon.Manifold3.FibredTube
import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Filling a fibred piece

The boundary of a Seifert fibred piece consists of finitely many tori with coordinates in which
the fibres are the circles `{u} × S¹`.  Solid tori glued along these coordinates, with product
fibrations, extend the fibration to a closed orientable manifold, in which they are tubes round
regular fibres.

## Main results

* `LowDimensionalTopology.Chambers.exists_fibredTori`: the coordinates.
* `LowDimensionalTopology.Chambers.exists_regularFilling`: the filling.
-/

noncomputable section

open Set Function Topology Metric Manifold3
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Chambers

open NormalSurfaces.TorusFamily (exists_homeomorph_fibres mem_connectedComponentIn_boundary_of_rel)

variable {X : Type} [TopologicalSpace X]

/-- **The boundary tori of a fibred piece**, in coordinates in which the fibres are the circles
over the points of the first factor. -/
theorem exists_fibredTori [CompactSpace X] (hne : (Canon.manifoldBoundary 3 X).Nonempty)
    (htor : ∀ x ∈ Canon.manifoldBoundary 3 X,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ Circle × Circle))
    (S : SeifertFibration X) :
    ∃ (n : ℕ) (φ : Fin n → Circle × Circle → X), 0 < n ∧ (∀ i, IsClosedEmbedding (φ i)) ∧
      (∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k))) ∧
      ⋃ i, range (φ i) = TopManifold.boundary 3 X ∧
      (∀ i a b, S.fibres (φ i a) (φ i b) ↔ a.1 = b.1) ∧
      ∀ i a y, S.fibres y (φ i a) → y ∈ range (φ i) := by
  have : T2Space X := S.isOrientableManifold.t2Space
  obtain ⟨-, hsc, cs, -, -⟩ := S.isOrientableManifold
  let := cs
  have hN : TopManifold.IsTopologicalManifold 3 X :=
    TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨hsc, ‹_›, ⟨cs⟩⟩
  have heq : Canon.manifoldBoundary 3 X = TopManifold.boundary 3 X := by
    rw [Canon.manifoldBoundary_eq_boundary, TopManifold.boundary_eq_modelBoundary]
  set B := TopManifold.boundary 3 X with hB
  have hBc : IsCompact B :=
    hN.isClosed_boundary.isCompact
  have htorus : ∀ x : B, ∃ φ : Circle × Circle → X, IsClosedEmbedding φ ∧
      range φ = connectedComponentIn B x ∧ (∀ a b, S.fibres (φ a) (φ b) ↔ a.1 = b.1) ∧
      ∀ a y, S.fibres y (φ a) → y ∈ range φ := fun x => by
    obtain ⟨h, hh⟩ := exists_homeomorph_fibres S x.2 (by
      have h := htor x (heq.superset x.2)
      rwa [heq] at h)
    have hr : range (fun a => (h a : X)) = connectedComponentIn B x := by
      rw [show (fun a => (h a : X)) = Subtype.val ∘ h from rfl, h.surjective.range_comp,
        Subtype.range_coe]
    exact ⟨fun a => h a, (continuous_subtype_val.comp h.continuous).isClosedEmbedding
      (Subtype.val_injective.comp h.injective), hr, hh, fun a y hy => by
        rw [hr]
        exact mem_connectedComponentIn_boundary_of_rel S (hr.subset (mem_range_self a)) hy⟩
  choose φ hφ hφr hφf hφs using htorus
  -- the tori are open in the boundary, so finitely many cover it
  have hopen : ∀ x, ∃ O : Set X, IsOpen O ∧ O ∩ B = range (φ x) := fun x => by
    have hsub : ∀ p, φ x p ∈ B := fun p =>
      connectedComponentIn_subset _ _ (hφr x ▸ mem_range_self p)
    let ψ : Circle × Circle → B := fun p => ⟨φ x p, hsub p⟩
    have hψ : IsOpenMap ψ :=
      Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id Function.injective_id
        TopManifold.exists_chart_circle_prod_circle
        (fun q => TopManifold.exists_chart_boundary (n := 2) q) ((hφ x).continuous.subtype_mk _)
        fun p q hpq => (hφ x).injective (congrArg Subtype.val hpq)
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hψ.isOpen_range
    refine ⟨O, hO, Set.ext fun y => ⟨fun ⟨hy, hyB⟩ => ?_, ?_⟩⟩
    · obtain ⟨p, hp⟩ := hOeq.subset (show (⟨y, hyB⟩ : B) ∈ Subtype.val ⁻¹' O from hy)
      exact ⟨p, congrArg Subtype.val hp⟩
    · rintro ⟨p, rfl⟩
      exact ⟨hOeq.superset (mem_range_self p), hsub p⟩
  choose O hO hOB using hopen
  have hmem : ∀ x : B, (x : X) ∈ range (φ x) := fun x =>
    hφr x ▸ mem_connectedComponentIn x.2
  obtain ⟨s, hs⟩ := hBc.elim_finite_subcover O hO fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, ((hOB ⟨y, hy⟩).superset (hmem ⟨y, hy⟩)).1⟩
  classical
  let R : Finset (Set X) := s.image fun x => range (φ x)
  let e := R.equivFin
  have hR : ∀ i, ∃ x, range (φ x) = (e.symm i : Set X) := fun i => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (e.symm i).2
    exact ⟨x, hx⟩
  choose x hx using hR
  refine ⟨R.card, fun i => φ (x i), ?_, fun i => hφ _, fun i k hik => ?_, ?_,
    fun i => hφf _, fun i => hφs _⟩
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hs (heq.subset hy))
    exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hz⟩
  · refine disjoint_left.2 fun y hyi hyk => hik (e.symm.injective (Subtype.ext ?_))
    rw [← hx i, ← hx k, hφr, hφr]
    rw [hφr] at hyi hyk
    exact (connectedComponentIn_eq hyi).trans (connectedComponentIn_eq hyk).symm
  · refine Subset.antisymm (iUnion_subset fun i => hφr (x i) ▸ connectedComponentIn_subset _ _)
      fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hs hy)
    refine mem_iUnion.2 ⟨e ⟨_, Finset.mem_image_of_mem _ hz⟩, ?_⟩
    rw [hx, e.symm_apply_apply]
    exact (hOB z).subset ⟨hyz, hy⟩

/-- A point of the boundary circle of the disc. -/
abbrev rimPoint (a : Circle × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(a.1 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe a.1).le⟩, a.2)

/-- Solid tori glued along given coordinates, with the seam identified point by point. -/
theorem exists_gluing [CompactSpace X] [T2Space X] {n : ℕ} (φ : Fin n → Circle × Circle → X)
    (hφ : ∀ i, IsClosedEmbedding (φ i))
    (hd : ∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k))) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (j : X → Y)
      (g : Fin n → closedBall (0 : ℂ) 1 × Circle → Y),
      IsDehnFillingGluing j g (fun i => range (φ i)) (fun i u => φ i (u, 1)) ∧
        ∀ i a, g i (rimPoint a) = j (φ i a) := by
  let a : (Σ _ : Fin n, Circle × Circle) → X := fun x => φ x.1 x.2
  let b : (Σ _ : Fin n, Circle × Circle) → Σ _ : Fin n, closedBall (0 : ℂ) 1 × Circle :=
    fun x => ⟨x.1, rimPoint x.2⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have ha : IsClosedEmbedding a := (continuous_sigma fun i => (hφ i).continuous).isClosedEmbedding
    fun ⟨i, x⟩ ⟨k, y⟩ h => by
      obtain rfl : i = k := by_contra fun hne => disjoint_left.1 (hd i k hne) ⟨x, rfl⟩ ⟨y, h.symm⟩
      have hxy : x = y := (hφ i).injective h
      rw [hxy]
  have hb : IsClosedEmbedding b := (continuous_sigma fun i =>
    (continuous_sigmaMk (σ := fun _ : Fin n => closedBall (0 : ℂ) 1 × Circle) (i := i)).comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      continuous_snd)).isClosedEmbedding fun ⟨i, x⟩ ⟨k, y⟩ h => by
      simp only [b, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h' := eq_of_heq h
      have h₁ : x.1 = y.1 :=
        Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) h')
      have h₂ : x.2 = y.2 := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => z.2) h'
      rw [show x = y from Prod.ext h₁ h₂]
  have hseam : ∀ i y, GluedSpace.inr a b ⟨i, rimPoint y⟩ = GluedSpace.inl a b (φ i y) :=
    fun i y => (GluedSpace.inl_seam (a := a) (b := b) ⟨i, y⟩).symm
  refine ⟨GluedSpace a b, inferInstance, GluedSpace.inl a b, fun i x => GluedSpace.inr a b ⟨i, x⟩,
    ⟨GluedSpace.isClosedEmbedding_inl ha hb,
      fun i => (GluedSpace.isClosedEmbedding_inr ha hb).comp IsClosedEmbedding.sigmaMk,
      fun i k hik => disjoint_left.2 ?_, eq_univ_of_forall fun x => ?_,
      fun i => Subset.antisymm ?_ ?_, fun i => Subset.antisymm ?_ ?_, fun i u => hseam i (u, 1)⟩,
    hseam⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hik (congrArg Sigma.fst (GluedSpace.inr_injective ha.injective hb.injective hy)).symm
  · rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨⟨i, q⟩, rfl⟩
    exacts [Or.inl ⟨p, rfl⟩, Or.inr (mem_iUnion.2 ⟨i, q, rfl⟩)]
  · rintro _ ⟨⟨p, rfl⟩, q, hq⟩
    obtain ⟨⟨k, y⟩, hy, hy'⟩ :=
      (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hq.symm
    obtain rfl : i = k := congrArg Sigma.fst hy'
    exact ⟨p, ⟨y, hy.symm⟩, rfl⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨mem_range_self _, rimPoint y, hseam i y⟩
  · rintro _ ⟨⟨w, v⟩, hw, rfl⟩
    exact ⟨φ i (⟨(w : ℂ), mem_sphere_zero_iff_norm.2 hw⟩, v), ⟨_, rfl⟩, (hseam i _).symm⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨rimPoint y, Circle.norm_coe y.1, hseam i y⟩

section Glued

variable {n : ℕ} {φ : Fin n → Circle × Circle → X} {Y : Type} [TopologicalSpace Y] {j : X → Y}
  {g : Fin n → closedBall (0 : ℂ) 1 × Circle → Y}

/-- The product fibrations of the glued solid tori extend a fibration with these boundary
circles. -/
theorem exists_fibration_glued [T2Space X] [CompactSpace X] (S : SeifertFibration X)
    (hφd : ∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k)))
    (hφcov : ⋃ i, range (φ i) = TopManifold.boundary 3 X)
    (hφf : ∀ i a b, S.fibres (φ i a) (φ i b) ↔ a.1 = b.1)
    (hφs : ∀ i a y, S.fibres y (φ i a) → y ∈ range (φ i))
    (h : IsDehnFillingGluing j g (fun i => range (φ i)) (fun i u => φ i (u, 1)))
    (hseam : ∀ i a, g i (rimPoint a) = j (φ i a)) (hY : IsOrientableManifold Y) :
    ∃ SY : SeifertFibration Y, (∀ a b, SY.fibres (j a) (j b) ↔ S.fibres a b) ∧
      (∀ i a b, SY.fibres (g i a) (g i b) ↔ fibredSolidTorus 0 1 a b) ∧
      ∀ i x y, SY.fibres x y → x ∈ range (g i) → y ∈ range (g i) := by
  classical
  obtain ⟨hj, hg, hgd, hcov, hint, hrim, -⟩ := id h
  have huniq : ∀ {i k : Fin n} {z}, z ∈ range (g i) → z ∈ range (g k) → i = k :=
    fun hi hk => by_contra fun hik => disjoint_left.1 (hgd _ _ hik) hi hk
  have hrj : ∀ i p, g i p ∈ range j ↔ ‖(p.1 : ℂ)‖ = 1 := h.apply_mem_range_iff_norm_eq_one
  have hfst : ∀ a b : closedBall (0 : ℂ) 1 × Circle, fibredSolidTorus 0 1 a b ↔ a.1 = b.1 :=
    fun a b => ⟨fun ⟨θ, h1, _⟩ => Subtype.ext (h1.trans (by simp)).symm,
      fun e => ⟨b.2 / a.2, by simp [e], by simp⟩⟩
  -- the fibres, told apart by a map
  let Φ : Y → Quotient S.fibres ⊕ (Fin n × closedBall (0 : ℂ) 1) := fun y =>
    if hy : y ∈ range j then Sum.inl (Quotient.mk _ hy.choose)
    else if hy' : ∃ i, y ∈ range (g i) then Sum.inr (hy'.choose, hy'.choose_spec.choose.1)
    else Sum.inl (Quotient.mk _ ((hcov.ge (mem_univ y)).resolve_right fun h' =>
      hy' (mem_iUnion.1 h')).choose)
  have hΦj : ∀ x, Φ (j x) = Sum.inl (Quotient.mk _ x) := fun x => by
    have hy : j x ∈ range j := mem_range_self x
    show (if hy : _ then _ else _) = _
    rw [dif_pos hy, hj.injective hy.choose_spec]
  have hΦg : ∀ i p, ‖(p.1 : ℂ)‖ ≠ 1 → Φ (g i p) = Sum.inr (i, p.1) := fun i p hp => by
    have hy : g i p ∉ range j := fun hy => hp ((hrj i p).1 hy)
    have hy' : ∃ k, g i p ∈ range (g k) := ⟨i, mem_range_self p⟩
    show (if hy : _ then _ else _) = _
    rw [dif_neg hy, dif_pos hy']
    have gen : ∀ k, ∀ hk : g i p ∈ range (g k), (k, hk.choose.1) = (i, p.1) := fun k hk => by
      obtain rfl : i = k := huniq (mem_range_self p) hk
      rw [(hg i).injective hk.choose_spec]
    exact congrArg Sum.inr (gen _ _)
  have hΦrim : ∀ i p, ‖(p.1 : ℂ)‖ = 1 → ∀ q, ‖(q.1 : ℂ)‖ = 1 →
      (Φ (g i p) = Φ (g i q) ↔ p.1 = q.1) := fun i p hp q hq => by
    have hp' : g i p = j (φ i (⟨(p.1 : ℂ), mem_sphere_zero_iff_norm.2 hp⟩, p.2)) :=
      hseam i (⟨(p.1 : ℂ), mem_sphere_zero_iff_norm.2 hp⟩, p.2)
    have hq' : g i q = j (φ i (⟨(q.1 : ℂ), mem_sphere_zero_iff_norm.2 hq⟩, q.2)) :=
      hseam i (⟨(q.1 : ℂ), mem_sphere_zero_iff_norm.2 hq⟩, q.2)
    rw [hp', hq', hΦj, hΦj, Sum.inl.injEq, Quotient.eq]
    refine (hφf i _ _).trans ⟨fun e => Subtype.ext (congrArg (fun u : Circle => (u : ℂ)) e),
      fun e => Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) e)⟩
  let r : Setoid Y := Setoid.ker Φ
  have hrj' : ∀ a b, r (j a) (j b) ↔ S.fibres a b := fun a b => by
    show Φ (j a) = Φ (j b) ↔ _
    rw [hΦj, hΦj, Sum.inl.injEq, Quotient.eq]
  have hrg : ∀ i p q, r (g i p) (g i q) ↔ fibredSolidTorus 0 1 p q := fun i p q => by
    rw [hfst]
    show Φ (g i p) = Φ (g i q) ↔ _
    by_cases hp : ‖(p.1 : ℂ)‖ = 1 <;> by_cases hq : ‖(q.1 : ℂ)‖ = 1
    · exact hΦrim i p hp q hq
    · obtain ⟨x, hx⟩ := (hrj i p).2 hp
      rw [hΦg i q hq, ← hx, hΦj]
      exact iff_of_false Sum.inl_ne_inr fun e => hq (e ▸ hp)
    · obtain ⟨x, hx⟩ := (hrj i q).2 hq
      rw [hΦg i p hp, ← hx, hΦj]
      exact iff_of_false Sum.inr_ne_inl fun e => hp (e ▸ hq)
    · rw [hΦg i p hp, hΦg i q hq, Sum.inr.injEq, Prod.mk.injEq, and_iff_right rfl]
  have hsatj : ∀ {x y}, r x y → x ∈ range j → y ∈ range j := fun {x y} hxy => by
    rintro ⟨a, rfl⟩
    rcases hcov.ge (mem_univ y) with hy | hy
    · exact hy
    · obtain ⟨k, q, rfl⟩ := mem_iUnion.1 hy
      refine (hrj k q).2 (by_contra fun hq => ?_)
      exact Sum.inl_ne_inr ((hΦj a).symm.trans (hxy.trans (hΦg k q hq)))
  have hsatg : ∀ i x y, r x y → x ∈ range (g i) → y ∈ range (g i) := by
    rintro i _ y hxy ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : ℂ)‖ = 1
    · obtain ⟨x, hx⟩ := (hrj i p).2 hp
      obtain ⟨z, rfl⟩ := hsatj hxy ⟨x, hx⟩
      rw [← hx, hrj'] at hxy
      obtain ⟨a, rfl⟩ := (h.preimage_range i).subset (show x ∈ j ⁻¹' range (g i) from ⟨p, hx.symm⟩)
      exact (h.preimage_range i).superset (hφs i a z (S.fibres.symm hxy))
    · rcases hcov.ge (mem_univ y) with ⟨z, rfl⟩ | hy
      · exact absurd ((hΦg i p hp).symm.trans (hxy.trans (hΦj z))) Sum.inr_ne_inl
      · obtain ⟨k, q, rfl⟩ := mem_iUnion.1 hy
        by_cases hq : ‖(q.1 : ℂ)‖ = 1
        · obtain ⟨z, hz⟩ := (hrj k q).2 hq
          exact absurd ((hΦg i p hp).symm.trans (hxy.trans (hz ▸ hΦj z))) Sum.inr_ne_inl
        · obtain rfl : i = k := congrArg Prod.fst
            (Sum.inr.inj ((hΦg i p hp).symm.trans (hxy.trans (hΦg k q hq))))
          exact ⟨q, rfl⟩
  suffices hloc : ∀ y : Y, ∃ (N : Set Y) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {z | r z y} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p q).r (e a) (e b) from
    ⟨SeifertFibration.ofLocalModels hY r hloc, hrj', hrg, hsatg⟩
  -- all tori but one left out
  have key : ∀ (i : Fin n) (y : Y), (∀ k, k ≠ i → y ∉ range (g k)) →
      ∃ (N : Set Y) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {z | r z y} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
    intro i y hy
    let W : Set Y := (⋃ k : {k : Fin n // k ≠ i}, range (g k))ᶜ
    have hW : IsOpen W :=
      (isClosed_iUnion_of_finite fun k : {k : Fin n // k ≠ i} => (hg k).isClosed_range).isOpen_compl
    have hWsat : ∀ a ∈ W, ∀ b, r a b → b ∈ W := fun a ha b hab hb => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hb
      exact ha (mem_iUnion.2 ⟨k, hsatg k b a (r.symm hab) hk⟩)
    have hgW : ∀ p, g i p ∈ W := fun p hp => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      exact k.2 (huniq (mem_range_self p) hk).symm
    let A : Set W := Subtype.val ⁻¹' range j
    let B : Set W := Subtype.val ⁻¹' range (g i)
    let U : Set X := j ⁻¹' W
    have hU : IsOpen U := hW.preimage hj.continuous
    have hUsat : ∀ a ∈ U, ∀ b, S.fibres a b → b ∈ U := fun a ha b hab =>
      hWsat _ ha _ ((hrj' a b).2 hab)
    let fA : U → A := fun x => ⟨⟨j x, x.2⟩, mem_range_self (x : X)⟩
    have hfA : IsEmbedding fA := IsEmbedding.of_comp
      (((hj.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val)
      (hj.isEmbedding.comp IsEmbedding.subtypeVal)
    let eA : U ≃ₜ A := hfA.toHomeomorphOfSurjective fun ⟨⟨_, hz⟩, x, hx⟩ =>
      ⟨⟨x, by show j x ∈ W; rw [hx]; exact hz⟩, Subtype.ext (Subtype.ext hx)⟩
    let fB : closedBall (0 : ℂ) 1 × Circle → B := fun p => ⟨⟨g i p, hgW p⟩, mem_range_self p⟩
    have hfB : IsEmbedding fB := IsEmbedding.of_comp
      (((hg i).continuous.subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) (hg i).isEmbedding
    let eB : closedBall (0 : ℂ) 1 × Circle ≃ₜ B := hfB.toHomeomorphOfSurjective
      fun ⟨⟨_, hz⟩, p, hp⟩ => ⟨p, Subtype.ext (Subtype.ext hp)⟩
    let SA := (S.restrict U hU hUsat).map eA
    let ST : SeifertFibration (closedBall (0 : ℂ) 1 × Circle) :=
      SeifertFibration.ofLocalModels isOrientableManifold_solidTorus (fibredSolidTorus 0 1)
        fun _ => ⟨univ, 0, 1, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ b _ => mem_univ b,
          isCoprime_one_right, one_ne_zero, fun _ _ => Iff.rfl⟩
    let SB := ST.map eB
    have hA' : ∀ a b : A, SA.fibres a b ↔ r a b := fun a b => by
      obtain ⟨a, rfl⟩ := eA.surjective a
      obtain ⟨b, rfl⟩ := eA.surjective b
      show S.fibres (eA.symm (eA a) : U) (eA.symm (eA b) : U) ↔ _
      rw [eA.symm_apply_apply, eA.symm_apply_apply]
      exact (hrj' a b).symm
    have hB' : ∀ a b : B, SB.fibres a b ↔ r a b := fun a b => by
      obtain ⟨a, rfl⟩ := eB.surjective a
      obtain ⟨b, rfl⟩ := eB.surjective b
      show fibredSolidTorus 0 1 (eB.symm (eB a)) (eB.symm (eB b)) ↔ _
      rw [eB.symm_apply_apply, eB.symm_apply_apply]
      exact (hrg i a b).symm
    have hAB : A ∪ B = univ := eq_univ_of_forall fun z => by
      rcases hcov.ge (mem_univ (z : Y)) with h' | h'
      · exact Or.inl h'
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
        by_cases hki : k = i
        · subst hki
          exact Or.inr hk
        · exact absurd (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩) z.2
    obtain ⟨SW, hSA, hSB, hsat⟩ := NormalSurfaces.TorusFamily.exists_seifertFibration_union
      (hY.of_isOpen hW) (A := A) (B := B) (hj.isClosed_range.preimage continuous_subtype_val)
      ((hg i).isClosed_range.preimage continuous_subtype_val) hAB SA SB
      (fun x x' z z' hxz hx'z => by
        rw [hA', hB', show ((x : W) : Y) = ((z : W) : Y) from congrArg Subtype.val hxz,
          show ((x' : W) : Y) = ((z' : W) : Y) from congrArg Subtype.val hx'z])
      (fun x hx => by
        have hall : ∀ w : A, w ∈ TopManifold.boundary 3 A → (w : W) ∈ B := fun w hw => by
          obtain ⟨w, rfl⟩ := eA.surjective w
          rw [← mem_preimage, TopManifold.preimage_boundary (n := 3) eA,
            TopManifold.boundary_subtype_of_isOpen hU, mem_preimage, ← hφcov, mem_iUnion] at hw
          obtain ⟨k, hk⟩ := hw
          by_cases hki : k = i
          · subst hki
            exact (h.preimage_range k).superset hk
          · exact absurd (mem_iUnion.2 ⟨⟨k, hki⟩, (h.preimage_range k).superset hk⟩) w.2
        refine ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun w hw => hall w hw⟩
        obtain ⟨x, rfl⟩ := eA.surjective x
        rw [← mem_preimage, TopManifold.preimage_boundary (n := 3) eA,
          TopManifold.boundary_subtype_of_isOpen hU, mem_preimage, ← hφcov]
        exact mem_iUnion.2 ⟨i, (h.preimage_range i).subset hx⟩)
      (fun z hz => by
        have hall : ∀ w : B, w ∈ TopManifold.boundary 3 B ↔ (w : W) ∈ A := fun w => by
          obtain ⟨w, rfl⟩ := eB.surjective w
          rw [← mem_preimage, TopManifold.preimage_boundary (n := 3) eB,
            TopManifold.boundary_solidTorus]
          exact (hrj i w).symm
        exact ⟨(hall z).2 hz, Filter.mem_of_superset self_mem_nhdsWithin fun w hw => (hall w).1 hw⟩)
    have heq : ∀ a b : W, SW.fibres a b ↔ r a b := fun a b => by
      rcases (hAB.ge (mem_univ a)) with ha | ha
      · exact ⟨fun hab => (hA' ⟨a, ha⟩ ⟨b, (hsat a b hab).1 ha⟩).1
          ((hSA ⟨a, ha⟩ ⟨b, (hsat a b hab).1 ha⟩).1 hab),
          fun hab => (hSA ⟨a, ha⟩ ⟨b, hsatj hab ha⟩).2 ((hA' ⟨a, ha⟩ ⟨b, hsatj hab ha⟩).2 hab)⟩
      · exact ⟨fun hab => (hB' ⟨a, ha⟩ ⟨b, (hsat a b hab).2 ha⟩).1
          ((hSB ⟨a, ha⟩ ⟨b, (hsat a b hab).2 ha⟩).1 hab),
          fun hab => (hSB ⟨a, ha⟩ ⟨b, hsatg i _ _ hab ha⟩).2
            ((hB' ⟨a, ha⟩ ⟨b, hsatg i _ _ hab ha⟩).2 hab)⟩
    have hyW : y ∈ W := fun h' => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h'
      exact hy k k.2 hk
    exact NormalSurfaces.TorusFamily.exists_nhds_of_isOpenEmbedding hW.isOpenEmbedding_subtypeVal
      (s := SW.fibres) (u := (⟨y, hyW⟩ : W)) heq
      (fun a z haz => ⟨⟨z, hWsat _ a.2 z haz⟩, rfl⟩) (SW.exists_nhds _)
  intro y
  by_cases hy : ∃ i, y ∈ range (g i)
  · obtain ⟨i, hi⟩ := hy
    exact key i y fun k hki hk => hki (huniq hk hi)
  · rcases n.eq_zero_or_pos with rfl | hn
    · -- nothing is glued
      have hsurj : Surjective j := fun z => (hcov.ge (mem_univ z)).resolve_right fun h' => by
        obtain ⟨k, -⟩ := mem_iUnion.1 h'
        exact k.elim0
      obtain ⟨x, rfl⟩ := hsurj y
      exact NormalSurfaces.TorusFamily.exists_nhds_of_isOpenEmbedding
        (hj.isEmbedding.toHomeomorphOfSurjective hsurj).isOpenEmbedding
        (s := S.fibres) (u := x) (fun a b => (hrj' a b).symm) (fun a z _ => hsurj z)
        (S.exists_nhds x)
    · exact key ⟨0, hn⟩ y fun k _ hk => hy ⟨k, hk⟩

end Glued

/-- **The regular filling of a fibred piece**: a closed oriented Seifert manifold in which the
piece is the outside of tubes round regular fibres. -/
theorem exists_regularFilling [CompactSpace X] [ConnectedSpace X]
    (hne : (Canon.manifoldBoundary 3 X).Nonempty)
    (htor : ∀ x ∈ Canon.manifoldBoundary 3 X,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ Circle × Circle))
    (S : SeifertFibration X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) 1 Y) (_ : T2Space Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (_o : Manifold.Orientation (𝓡 3) Y) (SY : SeifertFibration Y) (n : ℕ) (j : X → Y)
      (φ : Fin n → Circle × Circle → X) (V : Fin n → SY.FibredTube),
      0 < n ∧ IsDehnFillingGluing j (fun i => (V i).toFun) (fun i => range (φ i))
        (fun i u => φ i (u, 1)) ∧
      ⋃ i, range (φ i) = TopManifold.boundary 3 X ∧
      (∀ i, IsClosedEmbedding (φ i)) ∧ (∀ i a, (V i).boundaryPoint a = j (φ i a)) ∧
      (∀ i, (V i).p = 0 ∧ (V i).α = 1) ∧ ∀ a b, SY.fibres (j a) (j b) ↔ S.fibres a b := by
  have : T2Space X := S.isOrientableManifold.t2Space
  obtain ⟨n, φ, hn, hφ, hφd, hφcov, hφf, hφs⟩ := exists_fibredTori hne htor S
  obtain ⟨Y, tY, j, g, hgl, hseam⟩ := exists_gluing φ hφ hφd
  have hN : TopManifold.IsTopologicalManifold 3 X := by
    obtain ⟨-, hsc, cs, -, -⟩ := S.isOrientableManifold
    exact TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨hsc, ‹_›, ⟨cs⟩⟩
  have hsub : ∀ i, range (φ i) ⊆ TopManifold.boundary 3 X := fun i =>
    hφcov ▸ subset_iUnion (fun k => range (φ k)) i
  have hfill := hgl.isDehnFilling_of_subset_boundary hN hsub
  have := hgl.t2Space
  have := hgl.compactSpace
  have := hgl.connectedSpace
  have hM := hgl.isTopologicalManifold hN hsub
  have hempty := hgl.boundary_eq_empty hN hφcov
  have hchart : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), y ∈ ψ.source :=
    fun y => by
      by_contra hno
      exact (eq_empty_iff_forall_notMem.1 hempty y) ((hM.mem_boundary_iff y).2 hno)
  have := hM.secondCountableTopology
  obtain ⟨cs, hsm⟩ := Bridge.exists_smoothStructure hchart
  let := cs
  have : IsManifold (𝓡 3) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have hXor : Canon.IsOrientableManifold 3 X := by
    obtain ⟨-, hsc, csX, hsmX, horX⟩ := S.isOrientableManifold
    let := csX
    exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace horX
  have hor : Manifold.IsOrientableB (𝓡 3) Y := by
    rw [Manifold.isOrientableB_iff_nonempty_orientation, finrank_euclideanSpace_fin]
    exact Export.nonempty_orientation_of_isOrientableManifold
      (hfill.isOrientableManifold hXor)
  obtain ⟨SY, hSj, hSg, hsat⟩ := exists_fibration_glued S hφd hφcov hφf hφs hgl hseam
    (GraphFilling.isOrientableManifold_of_charted hor)
  obtain ⟨o⟩ := hor
  let V : Fin n → SY.FibredTube := fun i =>
    { toFun := g i
      p := 0
      α := 1
      isClosedEmbedding := hgl.2.1 i
      isCoprime := isCoprime_one_right
      α_pos := one_pos
      comap_fibres := Setoid.ext fun a b => hSg i a b
      mem_range_of_rel := hsat i
      range_mem_nhdsSet := by
        have hopen : IsOpen (range j ∪ ⋃ k : {k : Fin n // k ≠ i}, range (g k))ᶜ :=
          (hgl.1.isClosed_range.union (isClosed_iUnion_of_finite fun k : {k : Fin n // k ≠ i} =>
            (hgl.2.1 k).isClosed_range)).isOpen_compl
        refine mem_nhdsSet_iff_exists.2 ⟨_, hopen, ?_, fun y hy => ?_⟩
        · rintro _ ⟨p, hp, rfl⟩ (h' | h')
          · rw [hgl.apply_mem_range_iff_norm_eq_one, show (p.1 : ℂ) = 0 from hp, norm_zero] at h'
            exact zero_ne_one h'
          · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
            exact disjoint_left.1 (hgl.2.2.1 i k (Ne.symm k.2)) (mem_range_self p) hk
        · rcases hgl.2.2.2.1.ge (mem_univ y) with h' | h'
          · exact absurd (Or.inl h') hy
          · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
            by_cases hki : k = i
            · exact hki ▸ hk
            · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)) hy }
  exact ⟨Y, tY, cs, inferInstance, inferInstance, inferInstance, inferInstance, o, SY, n, j, φ, V,
    hn, hgl, hφcov, hφ, fun i a => hseam i a, fun i => ⟨rfl, rfl⟩, hSj⟩

end LowDimensionalTopology.Chambers
