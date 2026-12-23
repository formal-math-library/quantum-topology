import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceMotion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.EdgeMotion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.FaceSystem

/-!
# Normal curve systems with equal crossing numbers differ by a motion

Two normal curve systems that cross every edge equally often differ by a motion of the punctured
surface from the identity that keeps every edge, along which each point on an edge stays between
its first and last place: the crossings are slid along the edges and then the arcs are moved
inside the faces.

## Main result

* `Canon.IdealTriangulation.IsNormalSystem.exists_motion`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open PlaneCurves

variable {S : MarkedSurface} {T : IdealTriangulation S} {X X' : Set S.punctured}

/-- A compact set that is a graph near every edge and agrees near the edges with another, meeting
every open face in crossing arcs, is carried onto the other inside one open face by a motion fixed
off that face. -/
lemma exists_motion_face {X₁ : Set S.punctured} (h' : T.IsNormalSystem X') (hX₁ : IsCompact X₁)
    (hagree : ∀ (e : Fin T.numEdges) (x : S.punctured), (x : S.carrier) ∈ (T.edge e).inner →
      ∀ᶠ y in 𝓝 x, (y ∈ X₁ ↔ y ∈ X'))
    {f : Fin T.numFaces} {n : ℕ} {γ : Fin n → ℝ → S.punctured}
    (hγ : ∀ i, T.IsCrossingArc f (γ i)) (hd : Pairwise (Disjoint on fun i => γ i '' Ioo 0 1))
    (hcov : ⋃ i, γ i '' Ioo 0 1 = X₁ ∩ {x : S.punctured | (x : S.carrier) ∈ T.openFace f}) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ s (x : S.punctured), (x : S.carrier) ∉ T.openFace f → Φ s x = x) ∧
      ∀ x : S.punctured, (x : S.carrier) ∈ T.openFace f → (Φ 1 x ∈ X' ↔ x ∈ X₁) := by
  let E' : ∀ m, T.EdgeChart (T.side f m) := fun m => (T.exists_edgeChart (T.side f m)).some
  obtain ⟨D, hband⟩ := exists_straightDisc_charts E'
  have hg₁ : ∀ m (x : ℝ), (E' m).toFun (x, 0) ∈ X₁ → ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧
      (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ g 0 = x ∧
      ∀ᶠ z in 𝓝[univ ×ˢ (E' m).heights] (x, 0), ((E' m).toFun z ∈ X₁ ↔ z.1 = g z.2) := by
    intro m x hx
    have hev := hagree _ ((E' m).toFun (x, 0)) ((E' m).toFun_axis_mem_inner x)
    obtain ⟨g, W, hW, hW0, hg, hg0, hgev⟩ := h'.exists_graph _ (E' m) x (hev.self_of_nhds.1 hx)
    refine ⟨g, W, hW, hW0, hg, hg0, ?_⟩
    filter_upwards [hgev, ((E' m).eventually_nhds_iff ((E' m).axis_mem x)).1 hev] with z hz hz'
      using hz'.trans hz
  obtain ⟨n', δ, hδ, hdδ, hcovδ⟩ := h'.exists_arcs f
  obtain ⟨u, hu, hdu, hus, hUX⟩ := D.exists_discArcs E' hband hX₁.isClosed hg₁ hγ hd hcov
  obtain ⟨v, hv, hdv, hvs, hVY⟩ := D.exists_discArcs E' hband h'.isCompact.isClosed
    (fun m => h'.exists_graph _ (E' m)) hδ hdδ hcovδ
  -- an open set about the skeleton on which the two agree
  set A : Set S.punctured := interior {y | y ∈ X₁ ↔ y ∈ X'}
  set W : Set S.carrier := Subtype.val '' A ∪ (Subtype.val '' (X₁ ∪ X'))ᶜ
  have hW : IsOpen W := (S.punctured.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    isOpen_interior).union ((hX₁.union h'.isCompact).image
      continuous_subtype_val).isClosed.isOpen_compl
  have hsk : D.disc '' sphere 0 1 ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    refine or_iff_not_imp_right.2 fun hn => ?_
    obtain ⟨y, hy, hye⟩ := notMem_compl_iff.1 hn
    obtain ⟨e, he⟩ := mem_iUnion.1
      ((D.disc_mem_skeleton hz).resolve_left (hye ▸ y.2))
    exact ⟨y, mem_interior_iff_mem_nhds.2 (hagree e y (hye.symm ▸ he)), hye⟩
  have hXY : Subtype.val '' X₁ ∩ W = Subtype.val '' X' ∩ W := by
    ext x
    refine and_congr_left fun hx => ?_
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · rw [Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image]
      exact interior_subset (s := {y | y ∈ X₁ ↔ y ∈ X'}) hy
    · exact iff_of_false (fun h => hx (image_mono subset_union_left h))
        fun h => hx (image_mono subset_union_right h)
  obtain ⟨Ψ, g, C, hΨo, hΨs, hΨd, hΨr, hg, hC, hgC, hg0, hgb, hgd, hiff⟩ :=
    D.exists_faceMotion hu hv hdu hdv hus hvs hUX hVY hW hsk hXY
  have hgm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => g q.1 q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.contMDiff
  obtain ⟨Φ, hΦ, hΦΨ, hΦid, hΦout⟩ := exists_diffeomorph_extend hΨo hΨs hΨd (g := g) hgm hgb
    (fun s q => by rw [mfderiv_eq_fderiv]; exact hgd s q) hC hgC
  refine ⟨Φ, hΦ, hΦid 0 (funext hg0), fun s x hx => hΦout s x ?_, fun x hx => ?_⟩
  · rintro ⟨q, -, rfl⟩
    exact hx (hΨr ▸ ⟨q, rfl⟩)
  · obtain ⟨q, hq⟩ := hΨr.superset hx
    obtain rfl : Ψ q = x := Subtype.ext hq
    rw [hΦΨ, ← Subtype.val_injective.mem_set_image (s := X'), hiff q,
      Subtype.val_injective.mem_set_image]

namespace IsNormalSystem

/-- **Two normal curve systems that cross every edge equally often differ by a motion.** It keeps
every edge, and along it each point of the first system on an edge stays between its first and
last place. -/
theorem exists_motion (h : T.IsNormalSystem X) (h' : T.IsNormalSystem X')
    (hcount : ∀ e, (Subtype.val '' X ∩ (T.edge e).inner).ncard =
      (Subtype.val '' X' ∩ (T.edge e).inner).ncard) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ Φ 1 '' X = X' ∧
      (∀ s e (x : S.punctured), (x : S.carrier) ∈ (T.edge e).inner →
        (Φ s x : S.carrier) ∈ (T.edge e).inner) ∧
      ∀ x ∈ X, ∀ e, (x : S.carrier) ∈ (T.edge e).inner → ∀ I : Set S.carrier, IsPreconnected I →
        I ⊆ (T.edge e).inner → (x : S.carrier) ∈ I → (Φ 1 x : S.carrier) ∈ I →
          ∀ s, (Φ s x : S.carrier) ∈ I := by
  classical
  obtain ⟨Φ, hΦ, hΦ0, hΦc, hΦe⟩ := h.exists_motion_edges h' hcount
  have hinj : Injective (Φ 1 : S.punctured → S.punctured) := (Φ 1).injective
  set X₁ := Φ 1 '' X
  have hagree : ∀ (e : Fin T.numEdges) (x : S.punctured), (x : S.carrier) ∈ (T.edge e).inner →
      ∀ᶠ y in 𝓝 x, (y ∈ X₁ ↔ y ∈ X') := by
    intro e x hx
    obtain ⟨x₀, rfl⟩ : ∃ x₀, Φ 1 x₀ = x := (Φ 1).surjective x
    have hev := (hΦe e).1 x₀ ((hΦc 1).mem_inner_iff.1 hx)
    have ht : Tendsto (Φ 1).symm (𝓝 (Φ 1 x₀)) (𝓝 x₀) := by
      simpa using (Φ 1).symm.continuous.tendsto (Φ 1 x₀)
    filter_upwards [ht.eventually hev] with y hy
    rw [(Φ 1).apply_symm_apply] at hy
    rw [hy, show y ∈ X₁ ↔ (Φ 1).symm y ∈ X from ⟨fun ⟨w, hw, hwy⟩ => by
      rw [← hwy, (Φ 1).symm_apply_apply]; exact hw,
      fun hw => ⟨_, hw, (Φ 1).apply_symm_apply y⟩⟩]
  have hX₁ : IsCompact X₁ := h.isCompact.image (Φ 1).continuous
  suffices key : ∀ F : Finset (Fin T.numFaces),
      ∃ Ψ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Ψ q.1 q.2) ∧
        (∀ x, Ψ 0 x = x) ∧
        (∀ s (x : S.punctured), (∀ f ∈ F, (x : S.carrier) ∉ T.openFace f) → Ψ s x = x) ∧
        ∀ f ∈ F, ∀ x : S.punctured, (x : S.carrier) ∈ T.openFace f →
          (Ψ 1 x : S.carrier) ∈ T.openFace f ∧ (Ψ 1 x ∈ X' ↔ x ∈ X₁) by
    obtain ⟨Ψ, hΨ, hΨ0, hΨfix, hΨf⟩ := key Finset.univ
    have hedge : ∀ (e : Fin T.numEdges) (x : S.punctured), (x : S.carrier) ∈ (T.edge e).inner →
        ∀ s, Ψ s x = x := fun e x hx s =>
      hΨfix s x fun f _ => disjoint_left.1 (T.edge_face_disjoint e f) hx
    have hΨ1 : ∀ x, Ψ 1 x ∈ X' ↔ x ∈ X₁ := fun x => by
      rcases exists_inner_or_openFace (T := T) x with ⟨e, he⟩ | ⟨f, hf⟩
      · rw [hedge e x he 1]
        exact (hagree e x he).self_of_nhds.symm
      · exact (hΨf f (Finset.mem_univ f) x hf).2
    refine ⟨fun s => (Φ s).trans (Ψ s), hΨ.comp (contMDiff_fst.prodMk hΦ), fun x => ?_, ?_,
      fun s e x hx => ?_, fun x hxX e hx I hI hIe hxI h1I s => ?_⟩
    · show Ψ 0 (Φ 0 x) = x
      rw [hΦ0, hΨ0]
    · ext y
      obtain ⟨x, rfl⟩ : ∃ x, Ψ 1 x = y := (Ψ 1).surjective y
      rw [hΨ1]
      exact ⟨fun ⟨w, hw, hwx⟩ => (Ψ 1).injective hwx ▸ mem_image_of_mem _ hw,
        fun ⟨w, hw, hwx⟩ => ⟨w, hw, congrArg (Ψ 1) hwx⟩⟩
    · show (Ψ s (Φ s x) : S.carrier) ∈ _
      rw [hedge e _ ((hΦc s).inner x e hx) s]
      exact (hΦc s).inner x e hx
    · have hs : ∀ s, Ψ s (Φ s x) = Φ s x := fun s => hedge e _ ((hΦc s).inner x e hx) s
      show (Ψ s (Φ s x) : S.carrier) ∈ I
      rw [hs]
      exact (hΦe e).2 x hxX hx I hI hIe hxI
        (hs 1 ▸ (show (Ψ 1 (Φ 1 x) : S.carrier) ∈ I from h1I)) s
  intro F
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun x => rfl, fun _ _ _ => rfl,
      fun f hf => absurd hf (Finset.notMem_empty f)⟩
  | insert f F hf ih =>
    obtain ⟨Ψ, hΨ, hΨ0, hΨfix, hΨf⟩ := ih
    obtain ⟨n, γ, hγ, hd, hcov⟩ := h.exists_arcs f
    obtain ⟨Θ, hΘ, hΘ0, hΘfix, hΘf⟩ := exists_motion_face h' hX₁ hagree (f := f)
      (γ := fun i => Φ 1 ∘ γ i) (fun i => (hΦc 1).isCrossingArc (hγ i))
      (fun i j hij => by
        show Disjoint ((Φ 1 ∘ γ i) '' Ioo 0 1) ((Φ 1 ∘ γ j) '' Ioo 0 1)
        rw [image_comp, image_comp]
        exact (disjoint_image_iff hinj).2 (hd hij))
      (by
        simp only [image_comp]
        rw [← image_iUnion, hcov, image_inter hinj]
        refine congrArg (X₁ ∩ ·) (Subset.antisymm ?_ fun y hy => ?_)
        · rintro _ ⟨x, hx, rfl⟩
          exact (hΦc 1).openFace x f hx
        · obtain ⟨x, rfl⟩ : ∃ x, Φ 1 x = y := (Φ 1).surjective y
          exact mem_image_of_mem _ ((hΦc 1).mem_openFace_iff.1 hy))
    have hoff : ∀ f' ∈ F, ∀ x : S.punctured, (x : S.carrier) ∈ T.openFace f' →
        (x : S.carrier) ∉ T.openFace f := fun f' hf' x hx =>
      disjoint_left.1 (T.face_disjoint fun e : f' = f => hf (e ▸ hf')) hx
    refine ⟨fun s => (Ψ s).trans (Θ s), hΘ.comp (contMDiff_fst.prodMk hΨ), fun x => ?_,
      fun s x hx => ?_, fun f' hf' x hx => ?_⟩
    · show Θ 0 (Ψ 0 x) = x
      rw [hΨ0, hΘ0]
    · show Θ s (Ψ s x) = x
      rw [hΨfix s x fun g hg => hx g (Finset.mem_insert_of_mem hg),
        hΘfix s x (hx f (Finset.mem_insert_self f F))]
    show (Θ 1 (Ψ 1 x) : S.carrier) ∈ T.openFace f' ∧ (Θ 1 (Ψ 1 x) ∈ X' ↔ x ∈ X₁)
    rcases Finset.mem_insert.1 hf' with rfl | hf'F
    · rw [hΨfix 1 x fun g hg hxg => hoff g hg x hxg hx]
      refine ⟨by_contra fun hn => hn ?_, hΘf x hx⟩
      have : Θ 1 x = x := (Θ 1).injective (hΘfix 1 _ hn)
      rwa [this]
    · obtain ⟨hin, hiff⟩ := hΨf f' hf'F x hx
      rw [hΘfix 1 _ (hoff f' hf'F _ hin)]
      exact ⟨hin, hiff⟩

end IsNormalSystem

end Canon.IdealTriangulation

end
