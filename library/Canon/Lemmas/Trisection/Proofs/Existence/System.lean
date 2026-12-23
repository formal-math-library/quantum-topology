/-
The corner system of a trisection diagram.
-/
import Canon.Lemmas.Trisection.Proofs.Existence.Collar
import Canon.Lemmas.Trisection.Proofs.Existence.FaceMap
import Canon.Lemmas.Trisection.Proofs.Existence.Recognised
import Canon.Lemmas.Trisection.Proofs.Glued.Shrink

/-!
# The corner system of a trisection diagram

The pieces are the models of the 1-handlebodies, glued along the handlebodies in which the curves
of the colours bound discs.

## Main result

* `Trisection.exists_cornerSystem`
-/

open Set Function Topology HandleCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Trisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev o₂ := Manifold.Orientation.euclidean 2
private abbrev o₄ := Manifold.Orientation.euclidean 4

/-- The time of a collar of the boundary of a piece says where the interior is. -/
private theorem mem_interior_iff {Y : Type*} [TopologicalSpace Y] {L : Y × ℝ → E4}
    (hL : IsOpenMap L) (hc : Continuous L) {P : Set E4} (hP : ∀ y t, L (y, t) ∈ P ↔ t ≤ 0) (y : Y)
    (t : ℝ) : L (y, t) ∈ interior P ↔ t < 0 := by
  have h2 : L ⁻¹' P = Prod.snd ⁻¹' Iic (0 : ℝ) := Set.ext fun a => hP a.1 a.2
  rw [← mem_preimage, hL.preimage_interior_eq_interior_preimage hc, h2,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Iic]
  rfl

/-- The radial map keeps the signs of the coordinates. -/
private theorem exists_shrink_eq {ρ : ℝ} (hρ : 0 < ρ) (v : E2) :
    ∃ r, 0 < r ∧ ∀ i, shrink ρ v i = r * v i :=
  ⟨ρ * (√(1 + ‖v‖ ^ 2))⁻¹, by positivity, fun _ => rfl⟩

/-- **The corner system of a diagram.**  Its pieces are the models, its faces are handlebodies and
the curves of the colours bound discs in them. -/
theorem exists_cornerSystem (T : Diagram) : ∃ G : CornerSystem T.surface.orientation,
    (∀ c, G.P c = model (T.k c)) ∧
    (∀ c, ∃ e : G.face c ≃ₜ Manifold3.handlebody T.genus, ∀ q : G.face c,
      (q : E4) ∈ G.core c ↔ (e q : ℂ × ℝ) ∈ frontier (Manifold3.handlebody T.genus)) ∧
    ∀ c i, ∃ D : Metric.closedBall (0 : ℂ) 1 → E4, IsEmbedding D ∧ range D ⊆ G.face c ∧
      (∀ z, D z ∈ G.core c ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = G.E c (T.curve c i u, 0) := by
  have := DiagramModels.connectedSpace_surface T
  choose C V hL using exists_isLevel T
  choose Ψ δ hδ hΨ hΨV hΨC using fun c => (hL c).exists_faceMap (hL (c + 1))
  obtain ⟨c₀, hc₀⟩ := Finite.exists_min δ
  choose L h1 h2 h3 h4 h5 h6 using fun c =>
    exists_modelCollar T.surface.orientation (hL c).isSideCollar.isLocalDiffeomorph
  let f (c : Fin 3) : E4 → E4 := extend (L c) (fun b => L (c + 1) (Ψ c b.1, -b.2)) id
  let E (c : Fin 3) (a : T.surface.carrier × E2) : E4 :=
    L c (C c (a.1, shrink (δ c₀) a.2 0), -(shrink (δ c₀) a.2 1))
  have hf (c : Fin 3) (y t) : f c (L c (y, t)) = L (c + 1) (Ψ c y, -t) :=
    (h2 c).extend_apply _ _ _
  have hint (c : Fin 3) (y t) : L c (y, t) ∈ interior (model (T.k c)) ↔ t < 0 :=
    mem_interior_iff (h1 c).isOpenMap (h1 c).contMDiff.continuous (h3 c) y t
  have hc (v : E2) (i : Fin 2) : |shrink (δ c₀) v i| < δ c₀ :=
    (PiLp.norm_apply_le _ i).trans_lt (norm_shrink_lt (hδ c₀) v)
  have hn (v : E2) : shrink (δ c₀) (-v) = -shrink (δ c₀) v := by simp [shrink]
  have hfE (c : Fin 3) (x v) : f c (E c (x, v)) = E (c + 1) (x, -v) := by
    rw [hf, (hΨC c x _ ((hc v 0).trans_le (hc₀ c))).2]
    simp only [E, hn]
    rfl
  have hfl (c : Fin 3) (y t) (hy : y ∈ (Ψ c).source) :
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (f c) (L c (y, t)) := by
    have e : f c ∘ L c = L (c + 1) ∘ Prod.map (Ψ c) (fun t => -t) := funext fun a => hf c a.1 a.2
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (h1 c (y, t)) (e ▸
      IsLocalDiffeomorphAt.comp (𝓡 4) E4 (IsLocalDiffeomorphAt.prodMap ⟨Ψ c, hy, fun _ _ => rfl⟩
        ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph t)) (h1 _ _))
  have hs (a : T.surface.carrier × E2) : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2))
      ((𝓡 2).prod (𝓡 2)) ∞ (Prod.map id (shrink (δ c₀))) a :=
    ((Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph a.1).prodMap
      (isLocalDiffeomorph_shrink (hδ c₀) a.2)
  have hEl (c : Fin 3) : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ (E c) := fun a =>
    IsLocalDiffeomorphAt.comp (𝓡 4) E4 (hs a) (h5 c _)
  have hEo (c : Fin 3) : (T.surface.orientation.prod o₂).Preserves o₄ (E c) := fun a => by
    have h7 : (T.surface.orientation.prod o₂).PreservesAt (T.surface.orientation.prod o₂)
        (Prod.map id (shrink (δ c₀))) a :=
      (T.surface.orientation.preservesAt_id a.1).prodMap (preserves_shrink (hδ c₀) a.2)
        mdifferentiableAt_id ((isLocalDiffeomorph_shrink (hδ c₀) a.2).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp
      (g := fun a : T.surface.carrier × E2 => L c (C c (a.1, a.2 0), -a.2 1)) (h6 c _) h7
      ((h5 c _).mdifferentiableAt (by simp)) ((hs a).mdifferentiableAt (by simp))
  let G : CornerSystem T.surface.orientation := {
    P := fun c => model (T.k c)
    K := fun c => L c '' ((closure (V c))ᶜ ×ˢ univ)
    K' := fun c => L c '' (V c ×ˢ univ)
    f := f
    E := E
    isCompact := fun c => Model.isCompact_model _
    isOpen_K := fun c => (h1 c).isOpenMap _ (isClosed_closure.isOpen_compl.prod isOpen_univ)
    isOpen_K' := fun c => (h1 c).isOpenMap _ ((hL c).isSideCollar.isOpen.prod isOpen_univ)
    disjoint := fun c => (disjoint_image_iff (h2 c)).2
      (Disjoint.set_prod_left (disjoint_compl_left_iff_subset.2 subset_closure) _ _)
    injOn := by
      rintro c _ ⟨⟨y, t⟩, hy, rfl⟩ _ ⟨⟨y', t'⟩, hy', rfl⟩ e
      rw [hf, hf] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h2 _ e)
      exact congrArg (L c) (Prod.ext ((Ψ c).toPartialEquiv.injOn (hΨ c (subset_closure hy.1))
        (hΨ c (subset_closure hy'.1)) e1) (neg_injective e2))
    image_eq := fun c => by
      ext q
      constructor
      · rintro ⟨_, ⟨⟨y, t⟩, ⟨hy, -⟩, rfl⟩, rfl⟩
        exact ⟨(Ψ c y, -t), ⟨hΨV c ▸ mem_image_of_mem _ hy, mem_univ _⟩, (hf ..).symm⟩
      · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩
        rw [← hΨV c] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨_, ⟨(y, -t), ⟨hy, mem_univ _⟩, rfl⟩, by rw [hf, neg_neg]⟩
    mem_iff := by
      rintro c _ ⟨⟨y, t⟩, -, rfl⟩
      rw [hf, h3, hint, not_lt, neg_nonpos]
    mem_interior_iff := by
      rintro c _ ⟨⟨y, t⟩, -, rfl⟩
      rw [hf, h3, hint, not_le, neg_lt_zero]
    isLocalDiffeomorphAt := by
      rintro c _ ⟨⟨y, t⟩, ⟨hy, -⟩, rfl⟩
      exact hfl c y t (hΨ c (subset_closure hy))
    preservesAt := by
      rintro c _ ⟨⟨y, t⟩, ⟨hy, -⟩, rfl⟩
      have hcl : IsPreconnected (closure (V c)) := by
        obtain ⟨g, hg, -, e⟩ := (hL c).isSmoothHandlebody_closure
        rw [← e]
        exact (Manifold3.isPathConnected_smoothHandlebody _).isConnected.isPreconnected.image g
          hg.contMDiffOn.continuousOn
      obtain ⟨x⟩ : Nonempty T.surface.carrier := inferInstance
      have hx : E c (x, 0) ∈ L c '' (closure (V c) ×ˢ univ) := by
        refine ⟨_, ⟨?_, mem_univ _⟩, rfl⟩
        by_contra h
        have h8 := ((hL c).isSideCollar.mem_compl_closure_iff x _).1 h
        simp [shrink] at h8
      refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
        (by simp) ((hcl.prod isPreconnected_univ).image (L c)
          (h1 c).contMDiff.continuous.continuousOn) ?_ hx ?_
            ⟨(y, t), ⟨subset_closure hy, mem_univ _⟩, rfl⟩
      · rintro _ ⟨⟨y, t⟩, ⟨hy, -⟩, rfl⟩
        exact hfl c y t (hΨ c hy)
      · have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun v : E2 => -v) 0 :=
          (by fun_prop : DifferentiableAt ℝ (fun v : E2 => -v) 0).mdifferentiableAt
        have h8 : (T.surface.orientation.prod o₂).PreservesAt (T.surface.orientation.prod o₂)
            (Prod.map id fun v => -v) (x, 0) :=
          (T.surface.orientation.preservesAt_id x).prodMap
            ((Manifold.Orientation.euclidean_preserves_neg_iff 2).2 even_two 0)
            mdifferentiableAt_id hd
        have e : f c ∘ E c = E (c + 1) ∘ Prod.map id fun v => -v := funext fun a => hfE c a.1 a.2
        refine (hEo c (x, 0)).of_comp_right ?_ ((hfl c _ _ (hΨC c x _
          ((hc 0 0).trans_le (hc₀ c))).1).mdifferentiableAt (by simp))
            ((hEl c _).mdifferentiableAt (by simp))
        rw [e]
        exact (hEo (c + 1) _).comp h8 ((hEl _ _).mdifferentiableAt (by simp))
          (mdifferentiableAt_id.prodMap hd)
    injective := fun c a b e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h2 c e)
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((hL c).isSideCollar.injective e1)
      refine Prod.ext e3 ((isOpenEmbedding_shrink (hδ c₀)).injective (PiLp.ext fun i => ?_))
      fin_cases i
      exacts [e4, neg_injective e2]
    isLocalDiffeomorph := hEl
    preserves := hEo
    E_mem := fun c x v => by
      obtain ⟨r, hr, h⟩ := exists_shrink_eq (hδ c₀) v
      rw [h3, neg_nonpos, h, mul_nonneg_iff_of_pos_left hr]
    E_mem_K := fun c x v => by
      obtain ⟨r, hr, h⟩ := exists_shrink_eq (hδ c₀) v
      rw [(h2 c).mem_set_image, mem_prod, and_iff_left (mem_univ _),
        (hL c).isSideCollar.mem_compl_closure_iff, h, mul_pos_iff_of_pos_left hr]
    E_mem_K' := fun c x v => by
      obtain ⟨r, hr, h⟩ := exists_shrink_eq (hδ c₀) v
      rw [(h2 c).mem_set_image, mem_prod, and_iff_left (mem_univ _),
        (hL c).isSideCollar.mem_iff, h, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hr, neg_pos]
    f_E := fun c x v _ => hfE c x v
    frontier_subset := fun c q hq => by
      obtain ⟨y, rfl⟩ := h4 c hq
      by_cases hy : y ∈ closure (V c)
      · rw [closure_eq_self_union_frontier, (hL c).isSideCollar.frontier_eq] at hy
        obtain hy | ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
        · exact .inl (.inr ⟨(y, 0), ⟨hy, mem_univ _⟩, rfl⟩)
        · have ht : t = 0 := ht
          exact .inr ⟨x, by simp [E, shrink, ht]⟩
      · exact .inl (.inl ⟨(y, 0), ⟨hy, mem_univ _⟩, rfl⟩) }
  have hE (c : Fin 3) (x) : E c (x, 0) = L c (C c (x, 0), 0) := by simp [E, shrink]
  have hcore (c : Fin 3) (y) : L c (y, 0) ∈ G.core c ↔ y ∈ range fun x => C c (x, 0) := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (Prod.ext_iff.1 (h2 c ((hE c x).symm.trans hx))).1⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, hE c x⟩
  have hfr (c : Fin 3) : frontier (V c) = range fun x => C c (x, 0) := by
    rw [(hL c).isSideCollar.frontier_eq, prod_singleton, image_image, image_univ]
  have hface (c : Fin 3) (y) : L c (y, 0) ∈ G.face c ↔ y ∈ (V c)ᶜ := by
    have h7 : L c (y, 0) ∈ frontier (G.P c) :=
      ⟨subset_closure ((h3 c y 0).2 le_rfl), fun h => ((hint c y 0).1 h).false⟩
    have h8 : L c (y, 0) ∈ G.K c ↔ y ∈ (closure (V c))ᶜ :=
      (h2 c).mem_set_image.trans (and_iff_left (mem_univ _))
    rw [CornerSystem.face, mem_inter_iff, and_iff_right h7, mem_union, h8, hcore, ← hfr,
      (hL c).isSideCollar.isOpen.frontier_eq, mem_compl_iff, mem_compl_iff, Set.mem_sdiff]
    have h9 := @subset_closure _ _ (V c) y
    tauto
  have hemb (c : Fin 3) : IsEmbedding fun y => L c (y, 0) :=
    ((h1 c).isLocalHomeomorph.isOpenEmbedding_of_injective (h2 c)).isEmbedding.comp
      (isEmbedding_prodMkLeft 0)
  refine ⟨G, fun _ => rfl, fun c => ?_, fun c i => ?_⟩
  · obtain ⟨e, he⟩ := Bridge.exists_homeomorph_of_isSmoothHandlebody (hL c).isSmoothHandlebody_compl
    have hr : range ((fun y => L c (y, 0)) ∘ ((↑) : ↥(V c)ᶜ → _)) = G.face c := by
      ext q
      constructor
      · rintro ⟨y, rfl⟩
        exact (hface c y).2 y.2
      · intro hq
        obtain ⟨y, rfl⟩ := h4 c hq.1
        exact ⟨⟨y, (hface c y).1 hq⟩, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H : ↥(V c)ᶜ ≃ₜ G.face c, ∀ y, (H y : E4) = L c (y, 0) :=
      ⟨((hemb c).comp IsEmbedding.subtypeVal).toHomeomorph.trans (.setCongr hr), fun _ => rfl⟩
    refine ⟨H.symm.trans e, fun q => ?_⟩
    obtain ⟨y, rfl⟩ := H.surjective q
    rw [Homeomorph.trans_apply, H.symm_apply_apply, ← he, frontier_compl, hfr, hH, hcore]
  · obtain ⟨D, h7, h8, h9, h10⟩ := (hL c).boundDiscs_compl i
    refine ⟨fun z => L c (D z, 0), (hemb c).comp h7, ?_, fun z => (hcore c _).trans (h9 z),
      fun z u hz => (congrArg (fun y => L c (y, 0)) (h10 z u hz)).trans (hE c _).symm⟩
    rintro _ ⟨z, rfl⟩
    exact (hface c _).2 (h8 (mem_range_self z))

end Trisection
