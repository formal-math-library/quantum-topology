/-
The isotopy classes of the embeddings of a marked fat graph in a punctured surface.
-/
import Canon.Lemmas.Links2.Graph.Thickening
import Canon.Lemmas.QuantumTeichmuller.MarkedEmbedding
import Canon.Lemmas.QuantumTeichmuller.Proofs.MappingClassSymmetry
import Canon.Lemmas.QuantumTeichmuller.SurfaceAction
import Canon.Published2.FatGraph.DualPosition

/-!
# Embeddings of marked fat graphs

The objects of the modular groupoid are the combinatorial types of marked fat graphs, and its
morphisms are given by pairs of isotopy classes of embeddings of such graphs in the surface.  The
library records an isotopy class of embeddings by the ideal triangulation dual to its image and by a
mapping class.  Here this record is compared with the embeddings.

* `Published2.FatGraph.Thickening.homotopic_spine_comp_retraction`: the surface of a fat graph
  shrinks to the graph.
* `FareySet.exists_markedEmbedding_of_homeomorph`: the marked embeddings are the isotopy classes of
  the embeddings of the fat graph.
-/

noncomputable section

open Set Surface
open scoped Manifold unitInterval NNReal

namespace Published2.FatGraph.Thickening

variable {V L : Type*} (Γ : FatGraph V L)

/-- The surface of a fat graph shrinks to the graph. -/
theorem homotopic_spine_comp_retraction :
    ((spine Γ).comp (retraction Γ)).Homotopic (ContinuousMap.id _) := by
  let c (s : I) : ℝ≥0 := ⟨s, s.2.1⟩
  have hc : Continuous c := continuous_subtype_val.subtype_mk _
  let F : C(Thickening Γ, C(I, Thickening Γ)) := lift
    ⟨fun p => .const I (spine Γ p), ContinuousMap.continuous_const'.comp (spine Γ).continuous⟩
    (fun e => ContinuousMap.curry ⟨fun q : (I × ℝ≥0) × I => strip Γ e q.1.1 (c q.2 * q.1.2),
      (continuous_strip e).comp (by fun_prop : Continuous fun q : (I × ℝ≥0) × I =>
        (q.1.1, c q.2 * q.1.2))⟩)
    (fun v => ContinuousMap.curry ⟨fun q : ℂ × I => plane Γ v (c q.2 • q.1),
      (continuous_plane v).comp (by fun_prop)⟩)
    (fun e t => by ext s; simp [strip_zero]) (fun e y => by ext s; exact strip_one e _)
    fun v => by ext s; simp [plane_zero]
  refine ⟨⟨F.uncurry.comp .prodSwap, fun x => ?_, fun x => ?_⟩⟩ <;>
    rcases exists_eq x with ⟨p, rfl⟩ | ⟨e, t, y, rfl⟩ | ⟨v, z, rfl⟩
  · rfl
  · exact (congrArg (strip Γ e t) (zero_mul y)).trans (strip_zero e t)
  · exact (congrArg (plane Γ v) (zero_smul _ z)).trans (plane_zero v)
  · rfl
  · exact congrArg (strip Γ e t) (one_mul y)
  · exact congrArg (plane Γ v) (one_smul _ z)

end Published2.FatGraph.Thickening

namespace FareySet

open Published2 Published2.FatGraph

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {n : ℕ} {mu : Surface.IdealTriangulation S (Fin n) ι}
  {T : IdealTriangulation G p cusp ι}

/-- A homeomorphism takes the ideal triangulation of the surface with the lift `T` to one whose lift
is the image of `T` under the symmetry by which the homeomorphism acts on the cusps. -/
theorem IdealTriangulation.IsGeometricLift.smul (h : T.IsGeometricLift mu) {φ : S ≃ₜ S}
    {Φ : orderNormalizer G C} {Ψ : E ≃ₜ E} (hΨ : ∀ x, p (Ψ x) = φ (p x))
    (hΦ : ∀ c, Filter.map Ψ (cusp c) = cusp ((Φ : Equiv.Perm C) c)) :
    (Φ • T).IsGeometricLift (mu.congr φ) := by
  obtain ⟨e, he, hl⟩ := IdealTriangulation.exists_equiv_isotopyClass_map (ι := ι) T
  have key {U : IdealTriangulation G p cusp ι} {m : ℕ}
      {lam : Surface.IdealTriangulation S (Fin m) ι} (hU : U.IsGeometricLift lam) :
      e (Quot.mk _ ⟨m, lam⟩) = U := IdealTriangulation.ext_label_iff fun s i =>
    (hl _ s i).trans (Checks.FareySet.label_eq_some_iff_exists_lift hU s i).symm
  obtain ⟨L, hL⟩ := Checks.FareySet.exists_isGeometricLift_of_farey T (mu.congr φ)
  have hL' : L = Φ • T :=
    (key hL).symm.trans ((he φ Φ ⟨Ψ, hΨ, hΦ⟩ n mu).trans (congrArg (Φ • ·) (key h)))
  exact hL' ▸ hL

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {hb : ∀ e, ¬ mu.IsBoundaryEdge e}

/-- **The marked embeddings are the isotopy classes of the embeddings of the fat graph.**  Let `T`
be the lift of an ideal triangulation `mu` of the oriented surface `S`, and let the homeomorphism
`h`, from the surface of the fat graph dual to `mu` onto `S`, put this graph in dual position.  An
embedding of the graph in `S`, onto which `S` shrinks and with the same cyclic orders, is given as
the restriction to the graph of a homeomorphism `k` from its surface onto `S` such that `k ∘ h⁻¹`
preserves the orientation.

There is a map `R` from these embeddings onto the marked embeddings of the combinatorial type of
`T`.  Homotopic embeddings have the same value, and embeddings with the same value are carried to
each other by an isotopy of `S`.  If a mapping class carries one embedding to another, it carries
the value of the first to the value of the second.  The image of `R k` is the lift of the ideal
triangulation dual to the image of `k`. -/
theorem exists_markedEmbedding_of_homeomorph (hT : T.IsGeometricLift mu)
    {h : Thickening (ofTriangulation mu hb) ≃ₜ S} (hh : IsDualPosition h) :
    ∃ R : {k : Thickening (ofTriangulation mu hb) ≃ₜ S //
        o.HomeomorphPreserves o (h.symm.trans k)} → MarkedEmbedding T.modularClass,
      Function.Surjective R ∧
      (∀ k k' (F : C(I × Graph.Realization _, S)), (∀ x, F (0, x) = k.1 (spine _ x)) →
        (∀ x, F (1, x) = k'.1 (spine _ x)) → R k = R k') ∧
      (∀ k k', R k = R k' → ∃ F : C(I × S, S), (∀ t, IsHomeomorph fun x => F (t, x)) ∧
        (∀ x, F (0, x) = x) ∧ ∀ x, F (1, k.1 (spine _ x)) = k'.1 (spine _ x)) ∧
      (∀ k k' (Ψ : E ≃ₜ E) (Φ : orderNormalizer G C), (∀ x, p (Ψ x) = k'.1 (k.1.symm (p x))) →
        (∀ c, Filter.map Ψ (cusp c) = cusp ((Φ : Equiv.Perm C) c)) →
          R k' = (Φ : MappingClassGroup G C) • R k) ∧
      ∀ k, (R k).image.IsGeometricLift (mu.congr (h.symm.trans k.1)) ∧
        IsDualPosition (T := mu.congr (h.symm.trans k.1)) (hT := hb) k.1 := by
  obtain ⟨H, N, hN, Θ, hH, hNH, hΘ⟩ := T.exists_mulEquiv_orderNormalizer (o := o)
  obtain ⟨e₀, he₀⟩ := MarkedEmbedding.exists_image_eq (T := T) rfl
  let φ (k : {k : Thickening (ofTriangulation mu hb) ≃ₜ S //
      o.HomeomorphPreserves o (h.symm.trans k)}) : H := ⟨h.symm.trans k.1, (hH _).2 k.2⟩
  have hdiv (k k') (x : S) : (φ k' / φ k : H).1 x = k'.1 (k.1.symm x) := by
    rw [div_eq_mul_inv]
    exact congrArg k'.1 (h.symm_apply_apply _)
  -- the symmetry by which a homeomorphism acts on the cusps represents its mapping class
  have hlift (ψ : H) (u : E ≃ₜ E) (Φ : orderNormalizer G C) (hu : ∀ x, p (u x) = ψ.1 (p x))
      (hΦ : ∀ c, Filter.map u (cusp c) = cusp ((Φ : Equiv.Perm C) c)) : Θ ψ = Φ := by
    obtain ⟨Φ', hΦ', h⟩ := (hΘ ψ).2 u hu
    refine h.trans (congrArg _ (Subtype.ext (Equiv.ext fun x => ?_)))
    by_contra hne
    have hd := T.disjoint_cusp _ _ hne
    have := T.cusp_neBot ((Φ' : Equiv.Perm C) x)
    rw [← hΦ, hΦ', disjoint_self] at hd
    exact this.ne hd
  refine ⟨fun k => Θ (φ k) • e₀, fun e => ?_, fun k k' F hF0 hF1 => ?_, fun k k' hk => ?_,
    fun k k' Ψ Φ hΨ hΦ => ?_, fun k => ?_⟩
  · obtain ⟨y, rfl⟩ := e₀.exists_smul_eq e
    obtain ⟨ψ, hψ⟩ := QuotientGroup.mk_surjective (Θ.symm y)
    have hψ' : h.symm.trans (h.trans ψ.1) = ψ.1 := Homeomorph.ext fun x => by simp
    refine ⟨⟨h.trans ψ.1, (congrArg (o.HomeomorphPreserves o) hψ').mpr ((hH _).1 ψ.2)⟩,
      congrArg (· • e₀) ?_⟩
    exact (congrArg (fun x : H => Θ x) (Subtype.ext hψ')).trans
      ((congrArg Θ hψ).trans (Θ.apply_symm_apply y))
  · obtain ⟨n, T₀, -⟩ := T.exists_surface
    have := T₀.t2Space
    have : PathConnectedSpace S :=
      T.isQuotientCoveringMap.surjective.pathConnectedSpace T.isQuotientCoveringMap.continuous
    obtain ⟨x⟩ : Nonempty S := PathConnectedSpace.nonempty
    refine congrArg (fun y => Θ y • e₀) (QuotientGroup.eq_iff_div_mem.2 ((hNH _).2 ?_))
    let j (k : Thickening (ofTriangulation mu hb) ≃ₜ S) :
        C(Thickening (ofTriangulation mu hb), S) := k
    have hr (k) : (((j k).comp (spine _)).comp (retraction _)).Homotopic (j k) :=
      .comp (.refl (j k)) (Thickening.homotopic_spine_comp_retraction _)
    have hk : ((j k.1).comp (spine _)).Homotopic ((j k'.1).comp (spine _)) := ⟨⟨F, hF0, hF1⟩⟩
    have hid : ((φ k / φ k' : H).1 : C(S, S)).Homotopic (.id S) := by
      convert ((hr k.1).symm.trans ((hk.comp (.refl _)).trans (hr k'.1))).comp
        (.refl (k'.1.symm : C(S, _))) using 1
      · exact ContinuousMap.ext (hdiv k' k)
      · exact ContinuousMap.ext fun x => (k'.1.apply_symm_apply x).symm
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 <| T₀.isotopicThrough_one_of_induces
      (fun s => ⟨chartAt _ s, mem_chart_source _ s⟩)
      (Homeomorph.induces_id_one_of_homotopic (x := x) hid)
    exact ⟨F, fun t => (hF t).elim fun k hk => (funext hk.2 : ⇑k = _) ▸ k.isHomeomorph, h0, h1⟩
  · obtain ⟨F, hF, h0, h1⟩ := (hNH _).1 (QuotientGroup.eq_iff_div_mem.1
      (Θ.injective (MarkedEmbedding.smul_left_injective hk.symm)))
    refine ⟨F.comp ⟨fun q => (unitInterval.symm q.1, q.2), by fun_prop⟩,
      fun t => hF (unitInterval.symm t), fun x => ?_, fun x => ?_⟩
    · exact (congrArg (fun t => F (t, x)) unitInterval.symm_zero).trans (h1 x)
    · refine (congrArg (fun t => F (t, _)) unitInterval.symm_one).trans ((h0 _).trans ?_)
      rw [hdiv, Homeomorph.symm_apply_apply]
  · have hdiv' := hlift (φ k' / φ k) Ψ Φ (fun x => (hΨ x).trans (hdiv k k' _).symm) hΦ
    rw [← hdiv', smul_smul, ← map_mul, ← QuotientGroup.mk_mul, div_mul_cancel]
  · obtain ⟨Ψ, hΨ⟩ := (hΘ (φ k)).1
    obtain ⟨Φ, hΦ, hφ⟩ := (hΘ (φ k)).2 Ψ hΨ
    have hk (x) : h.symm.trans k.1 (h x) = k.1 x := congrArg k.1 (h.symm_apply_apply x)
    have he (x) (e : ι) : k.1 x ∈ (mu.congr (h.symm.trans k.1)).edgeSet e ↔ h x ∈ mu.edgeSet e := by
      rw [mu.congr_edgeSet, ← hk, (h.symm.trans k.1).injective.mem_set_image]
    refine ⟨?_, fun f => ?_, fun q =>
      (hh.exists_crossing q).imp fun _ ht t e => (he _ e).trans (ht t e)⟩
    · change (Θ (φ k) • e₀).image.IsGeometricLift _
      rw [hφ, MarkedEmbedding.image_smul, he₀]
      exact hT.smul hΨ hΦ
    · obtain ⟨⟨x, hx⟩, hf⟩ := hh.vertex_mem f
      refine ⟨⟨x, (congrArg _ hx).trans (hk _)⟩, fun hmem => hf ?_⟩
      obtain ⟨e, hmem⟩ := mem_iUnion.1 hmem
      exact mem_iUnion.2 ⟨e, (he _ e).1 hmem⟩

end FareySet

end
