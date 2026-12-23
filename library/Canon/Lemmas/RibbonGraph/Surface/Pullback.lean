/-
Diagrams over the image of an embedding of surfaces are images of diagrams.
-/
import Canon.Lemmas.RibbonGraph.Surface.Confine
import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.Verticals
import Canon.Lemmas.RibbonGraph.Surface.MapRelations

/-!
# Pulling diagrams back along an embedding

Let `f` be an orientation-preserving embedding of the surface `M` into the surface `N`. Its
range is open and its inverse `Function.invFun f` is smooth there. An open set `U` of `M` is
carried onto an open set `V` of `N`, every boundary over `V` is the image of one over `U`, and
every diagram over `V` has the figure of the image of a diagram over `U`.

## Main statements

* `RibbonGraphB.contMDiffOn_invFun`, `RibbonGraphB.mapDeriv_invFun`: the inverse of an embedding.
* `RibbonGraphB.SurfaceBoundary.exists_map_eq`: pulling back a boundary.
* `RibbonGraphB.SurfaceDiagram.exists_figure_map_eq`: pulling back a diagram.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  {f : M → N} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hinj : Function.Injective f)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

include hf hdet in
/-- The range of an embedding of surfaces is open. -/
theorem isOpen_range_embedding : IsOpen (range f) :=
  (isLocalDiffeomorph_of_det_pos hf hdet).isOpenMap.isOpen_range

include hf hinj hdet in
/-- The inverse of an embedding of surfaces is smooth on its range. -/
theorem contMDiffOn_invFun [Nonempty M] :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (invFun f) (range f) := by
  rintro _ ⟨p, rfl⟩
  have h := isLocalDiffeomorph_of_det_pos hf hdet p
  refine (h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with q hq
  exact hinj ((invFun_eq ⟨_, h.localInverse_right_inv hq⟩).trans
    (h.localInverse_right_inv hq).symm)

include hf hinj hdet in
/-- The differentials of an embedding and of its inverse are inverse to each other, and the
latter keeps the orientation. -/
theorem mapDeriv_invFun [Nonempty M] {q : N} (hq : q ∈ range f) :
    (∀ v, mapDeriv (invFun f) q (mapDeriv f (invFun f q) v) = v) ∧
      (∀ v, mapDeriv f (invFun f q) (mapDeriv (invFun f) q v) = v) ∧
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (invFun f) q : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  have ho := isOpen_range_embedding hf hdet
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (invFun f) q :=
    ((contMDiffOn_invFun hf hinj hdet).contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  obtain ⟨p, rfl⟩ := hq
  rw [leftInverse_invFun hinj p]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p := hf.mdifferentiableAt (by simp)
  have h1 : invFun f ∘ f = id := invFun_comp hinj
  have hleft : ∀ v, mapDeriv (invFun f) (f p) (mapDeriv f p v) = v := fun v => by
    rw [← mapDeriv_comp hg hd, h1, mapDeriv_id]
  refine ⟨hleft, fun v => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (mapDeriv f p).toLinearMap)).1 (mapDeriv_injective (hdet p)) v
    exact congrArg (mapDeriv f p) (hleft u)
  · have h2 := det_mfderiv_id_pos (M := M) p
    rw [← h1, det_mfderiv_comp hg hd] at h2
    exact pos_of_mul_pos_left h2 (hdet p).le

variable {C : Type u} {U : Opens M} {V : Opens N} (hV : ∀ p ∈ U, f p ∈ V)
  (hsurj : ∀ q ∈ V, ∃ p ∈ U, f p = q)

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] in
include hinj hsurj in
/-- Every boundary over `V` is the image of a boundary over `U`. -/
theorem SurfaceBoundary.exists_map_eq (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C) :
    ∃ A' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
      A'.map f V hV hinj.injOn (fun p _ => injective_of_det_pos (hdet p)) = A := by
  set Φ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool → TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool :=
    fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2) with hΦ
  have hΦi : Injective Φ := by
    rintro ⟨⟨p, ξ⟩, c⟩ ⟨⟨p', ξ'⟩, c'⟩ h
    obtain rfl : p = p' := hinj (congrArg (fun z => z.1.proj) h :)
    obtain rfl : c = c' := (congrArg Prod.snd h :)
    have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p ξ : ℝ × ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p ξ' := (congrArg (fun z => (z.1.snd : ℝ × ℝ)) h :)
    obtain rfl : ξ = ξ' := injective_of_det_pos (hdet p) h2
    rfl
  refine ⟨⟨{a | Φ a ∈ A.pts ∧ a.1.proj ∈ U}, ?_, fun a ha => ha.2, fun a ha h0 => ?_,
    fun a ha b hb h => ?_⟩, ?_⟩
  · exact (A.finite.preimage hΦi.injOn).subset fun a ha => ha.1
  · refine A.framing_ne_zero _ ha.1 ?_
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1.proj a.1.snd = 0
    rw [h0, map_zero]
  · exact hΦi (A.position_injective _ ha.1 _ hb.1 (congrArg f h))
  · refine SurfaceBoundary.ext_pts (Subset.antisymm ?_ ?_)
    · rintro _ ⟨a, ha, rfl⟩
      exact ha.1
    · rintro ⟨⟨q, η⟩, c⟩ hb
      obtain ⟨p, hp, rfl⟩ := hsurj q (A.mem_surface _ hb)
      obtain ⟨ξ, rfl⟩ := (bijective_of_det_pos (hdet p)).2 η
      exact ⟨(⟨p, ξ⟩, c), ⟨hb, hp⟩, rfl⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsOrientedAtlas M]
  [IsOrientedAtlas N]

omit [MonoidalCategory C] [RightRigidCategory C] [IsOrientedAtlas M] [IsOrientedAtlas N] in
omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] in
include hinj hdet in
/-- An embedding is injective on figures. -/
theorem SurfaceFigure.map_injective : Injective (SurfaceFigure.map (C := C) f) := by
  intro T T' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · refine (Function.Injective.image_injective ?_) h1
    rintro ⟨⟨p, t⟩, τ, n, c⟩ ⟨⟨p', t'⟩, τ', n', c'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨ep, rfl⟩, eτ, en, rfl⟩ := e
    obtain rfl := hinj ep
    rw [mapDeriv_injective (hdet p) eτ, mapDeriv_injective (hdet p) en]
  · refine (Function.Injective.image_injective ?_) h2
    rintro ⟨w, c⟩ ⟨w', c'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨ew, rfl⟩ := e
    refine Prod.ext (funext fun q => ?_) rfl
    have := congrFun ew q
    exact Prod.ext (hinj (congrArg Prod.fst this :)) (congrArg Prod.snd this :)

include hf hinj hdet hsurj in
/-- **Pulling back a diagram.** A diagram over `V` between the images of two boundaries over `U`
has the figure of the image of a diagram over `U` between those boundaries. -/
theorem SurfaceDiagram.exists_figure_map_eq {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : SurfaceDiagram V (A'.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))
      (B'.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))) :
    ∃ T' : SurfaceDiagram U A' B', T'.figure.map f = T.figure := by
  obtain ⟨T₀, hfig, hst, hpl⟩ := T.exists_figure_eq_forall_fst_mem
  rw [← hfig]
  clear hfig T
  rcases isEmpty_or_nonempty M with hM | hM
  · have hU : U = ⊥ := Opens.ext (eq_empty_of_forall_notMem fun p _ => hM.false p)
    subst hU
    have hVb : V = ⊥ := Opens.ext (eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨p, -⟩ := hsurj q hq
      exact hM.false p)
    subst hVb
    obtain rfl : A' = B' := A'.eq_empty_of_bot.trans B'.eq_empty_of_bot.symm
    refine ⟨verticals A', ?_⟩
    rw [T₀.isVertical_of_bot, isVertical_verticals A']
    exact (SurfaceBoundary.cylinder_map A' f ⊥ hV hinj.injOn _).symm
  set g := invFun f with hg
  have ho := isOpen_range_embedding hf hdet
  have hgs := contMDiffOn_invFun hf hinj hdet
  have hrange : ∀ q ∈ V, q ∈ range f := fun q hq => by
    obtain ⟨p, -, h⟩ := hsurj q hq
    exact ⟨p, h⟩
  have hgd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g q := fun q hq =>
    (hgs.contMDiffAt (ho.mem_nhds (hrange q hq))).mdifferentiableAt (by simp)
  have hgU : ∀ q ∈ V, g q ∈ U ∧ f (g q) = q := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hsurj q hq
    rw [hg, leftInverse_invFun hinj p]
    exact ⟨hp, rfl⟩
  have hgi : ∀ q ∈ V, ∀ q' ∈ V, g q = g q' → q = q' := fun q hq q' hq' h => by
    rw [← (hgU q hq).2, ← (hgU q' hq').2, h]
  have hD := fun q (hq : q ∈ V) => mapDeriv_invFun hf hinj hdet (hrange q hq)
  have hginj : ∀ q ∈ V, Injective (mapDeriv g q) := fun q hq => mapDeriv_injective (hD q hq).2.2
  have hface : ∀ top : Bool, ∀ a ∈ (if top then
      (B'.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p)) else
      (A'.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))).pts,
      ∃ a' ∈ (if top then B' else A').pts, a'.2 = a.2 ∧ g a.1.proj = a'.1.proj ∧
        mapDeriv g a.1.proj ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) =
          ((a'.1.snd : ℝ × ℝ).1, (a'.1.snd : ℝ × ℝ).2, 0) := by
    intro top a ha
    have ha' : ∃ a' ∈ (if top then B' else A').pts,
        (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a'.1, a'.2) = a := by cases top <;> exact ha
    obtain ⟨a', ha', rfl⟩ := ha'
    have hp : a'.1.proj ∈ U := by
      cases top
      · exact A'.mem_surface a' ha'
      · exact B'.mem_surface a' ha'
    refine ⟨a', ha', rfl, leftInverse_invFun hinj _, ?_⟩
    have h := (hD _ (hV _ hp)).1 ((a'.1.snd : ℝ × ℝ).1, (a'.1.snd : ℝ × ℝ).2, 0)
    rw [leftInverse_invFun hinj] at h
    exact h
  have hsd := fun r s => spaceDeriv_map (f := g) (g := T₀.strand r) (x := s) (hgd _ (hst r s))
    ((T₀.strand_contMDiff r).1.mdifferentiableAt (by simp))
  have hpd := fun c q => spaceDeriv_map (f := g) (g := T₀.plaque c) (x := q) (hgd _ (hpl c q))
    ((T₀.plaque_contMDiff c).1.mdifferentiableAt (by simp))
  refine ⟨{
    graph := T₀.graph
    colouring := T₀.colouring
    strand := fun r s => (g (T₀.strand r s).1, (T₀.strand r s).2)
    framing := fun r s => mapDeriv g (T₀.strand r s).1 (T₀.framing r s)
    plaque := fun c q => (g (T₀.plaque c q).1, (T₀.plaque c q).2)
    boundary_covered := fun top a' ha' => by
      obtain ⟨b, hb, h⟩ := T₀.boundary_covered top
        (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a'.1, a'.2)
        (by cases top <;> exact ⟨a', ha', rfl⟩)
      refine ⟨b, hb, ?_⟩
      rw [h]
      exact Prod.ext (leftInverse_invFun hinj a'.1.proj) rfl
    plaque_upward := fun c q hq => T₀.plaque_upward c q hq
    strand_contMDiff := fun r => ⟨hgs.comp_contMDiff (T₀.strand_contMDiff r).1
      fun s => hrange _ (hst r s), (T₀.strand_contMDiff r).2⟩
    framing_contMDiff := fun r => by
      refine ⟨?_, (T₀.framing_contMDiff r).2⟩
      have h1 := hgs.contMDiffOn_tangentMapWithin (m := ∞) le_rfl ho.uniqueMDiffOn
      refine (h1.comp_contMDiff (T₀.framing_contMDiff r).1
        fun s => hrange _ (hst r s)).congr fun s => ?_
      exact (tangentMapWithin_eq_tangentMap (f := g) (s := range f)
        (p := ⟨(T₀.strand r s).1, ((T₀.framing r s).1, (T₀.framing r s).2.1)⟩)
        (ho.uniqueMDiffWithinAt (hrange _ (hst r s))) (hgd _ (hst r s))).symm
    plaque_contMDiff := fun c => ⟨hgs.comp_contMDiff (T₀.plaque_contMDiff c).1
      fun q => hrange _ (hpl c q), (T₀.plaque_contMDiff c).2⟩
    framing_independent := fun r s hs => by
      rw [hsd r s]
      have h := (T₀.framing_independent r s hs).map' (mapDeriv g (T₀.strand r s).1).toLinearMap
        (LinearMap.ker_eq_bot.2 (hginj _ (hst r s)))
      have e : ![mapDeriv g (T₀.strand r s).1 (spaceDeriv (T₀.strand r) s 1),
          mapDeriv g (T₀.strand r s).1 (T₀.framing r s)] =
          ⇑(mapDeriv g (T₀.strand r s).1) ∘
            ![spaceDeriv (T₀.strand r) s 1, T₀.framing r s] := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact h
    plaque_immersion := fun c q hq => by
      rw [funext (hpd c q)]
      exact (hginj _ (hpl c q)).comp (T₀.plaque_immersion c q hq)
    annular_periodic := fun r hr =>
      ⟨fun s => by simp only [(T₀.annular_periodic r hr).1 s],
        fun s => by simp only [(T₀.annular_periodic r hr).1 s, (T₀.annular_periodic r hr).2 s]⟩
    strand_injective := fun r r' s s' hs hs' h =>
      T₀.strand_injective r r' s s' hs hs' (Prod.ext
        (hgi _ (hst r s) _ (hst r' s') (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    plaque_injective := fun c c' q q' hq hq' h =>
      T₀.plaque_injective c c' q q' hq hq' (Prod.ext
        (hgi _ (hpl c q) _ (hpl c' q') (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    strand_plaque := fun r c s q hs hq h =>
      T₀.strand_plaque r c s q hs hq (Prod.ext
        (hgi _ (hst r s) _ (hpl c q) (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    legs_attached := fun c top => by
      obtain ⟨xs, h1, h2, h3⟩ := T₀.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [List.forall₂_iff_zip] at h3 ⊢
      refine ⟨h3.1, fun {b x} hbx => ?_⟩
      obtain ⟨e1, ⟨α, β, hβ, e2⟩, e3⟩ := h3.2 hbx
      refine ⟨by simp only [e1], ⟨α, β, hβ, ?_⟩, ?_⟩
      · rw [hsd, hpd, hpd, ← map_smul, e2, e1, map_add, map_smul, map_smul]
      · rw [hpd, hpd]
        simp only [e1, det3_mapDeriv]
        exact mul_pos (hD _ (hpl c _)).2.2 e3
    strand_mem := fun r s hs h => ⟨(hgU _ (hst r s)).1, (T₀.strand_mem r s hs h).2⟩
    plaque_mem := fun c q hq => ⟨(hgU _ (hpl c q)).1, (T₀.plaque_mem c q hq).2⟩
    free_end := fun b hb => by
      obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := T₀.free_end b hb
      obtain ⟨a', ha', hc, hp, hd⟩ := hface top a ha
      refine ⟨top, a', ha', h1.trans (congrArg Prod.fst hc).symm,
        (congrArg Prod.snd hc).trans h2, ?_, ?_, ?_⟩
      · simp only [h3]
        exact Prod.ext hp rfl
      · simp only [h3, h4]
        exact hd
      · filter_upwards [h5] with s hs
        refine ⟨?_, ?_⟩
        · simp only [hs.1]
          exact hp
        · simp only [hs.1, hs.2, h3] }, ?_⟩
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, SurfaceFigure.map, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [hg] at *
      simp only [map_add, map_smul, hsd, (hD _ (hst r s)).2.1, (hgU _ (hst r s)).2]
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [hg] at *
      simp only [map_add, map_smul, hsd, (hD _ (hst r s)).2.1, (hgU _ (hst r s)).2]
  · simp only [figure, SurfaceFigure.map]
    rw [← range_comp]
    refine congrArg range (funext fun c => Prod.ext (funext fun q => ?_) rfl)
    exact Prod.ext (hgU _ (hpl c q.1)).2 rfl

end RibbonGraphB

end
