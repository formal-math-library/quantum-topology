import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereGluing
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Squeeze

/-!
# Gluing along spheres in steps

A manifold glued from pieces along some of the pairs, glued further along the discs that the
others give in it, is glued from all the pairs, and conversely.

## Main results

* `SphereGluingData.IsGluedBy.induced`: the discs of further pairs in a glued manifold;
* `SphereGluingData.IsGluedBy.compose`, `SphereGluingData.IsGluedBy.decompose`: gluing in two
  steps.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.SphereGluingData

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ι σ : Type} [Finite σ] {D : SphereGluingData ι σ}

/-- A gluing map of a piece is an injection off the closed balls whose image meets no point of a
disc with the parameter in the closed ball. -/
theorem IsGluedBy.gluingMap_ne_of_mem_interior {κ : Type} {Q : κ → ClosedOrientedManifold 3}
    {q : ι → κ} {f : ∀ a, (D.part a).carrier → (Q (q a)).carrier} (h : D.IsGluedBy Q q f) {a : ι}
    {x : (D.part a).carrier} (hx : x ∈ D.interior a) {y : D.Parts} (hy : y ∈ D.exterior)
    (hne : y ≠ ⟨a, x⟩) : D.gluingMap Q q f ⟨a, x⟩ ≠ D.gluingMap Q q f y := fun e => by
  rcases (h.eq_iff _ (mk_mem_exterior_of_mem_interior hx) _ hy).1 e with e' | ⟨s, b, v, hv, e', -⟩
  · exact hne e'.symm
  · exact notMem_interior_of_eq_discIn (mem_sphere_zero_iff_norm.1 hv).le e' hx

variable {σ₀ τ κ κ' : Type} [Finite σ₀] [Finite τ] {k : σ₀ → σ} {hk : Injective k} {l : τ → σ}
  {E : SphereGluingData κ τ} {q : ι → κ} {f : ∀ a, (D.part a).carrier → (E.part (q a)).carrier}

/-- Gluing along some of the pairs and then along the others is gluing along all of them. -/
theorem IsGluedBy.compose (hcover : ∀ s, s ∈ range k ∨ s ∈ range l) (hdisj : ∀ s t, k s ≠ l t)
    (hf : (D.comap k hk).IsGluedBy E.part q f) {R : κ' → ClosedOrientedManifold 3} {r : κ → κ'}
    {g : ∀ c, (E.part c).carrier → (R (r c)).carrier} (hg : E.IsGluedBy R r g)
    (hE : ∀ t b (v : E3), ‖v‖ ≤ 1 →
      E.discIn t b v = D.gluingMap E.part q f (D.discIn (l t) b v)) :
    D.IsGluedBy R (r ∘ q) fun a => g (q a) ∘ f a := by
  set F : D.Parts → E.Parts := D.gluingMap E.part q f
  set G : E.Parts → Σ c, (R c).carrier := E.gluingMap R r g
  have hcomp : D.gluingMap R (r ∘ q) (fun a => g (q a) ∘ f a) = G ∘ F := rfl
  -- the discs of the second family lie off the first
  have hl : ∀ t b (v : E3), ‖v‖ ≤ 1 →
      D.discIn (l t) b v ∈ (D.comap k hk).exterior := fun t b v hv =>
    mem_exterior_iff.2 fun s b' w hw e =>
      hdisj s t (eq_of_discIn_eq hv hw.le e).1.symm
  have hne : ∀ t b (v : E3), ‖v‖ ≤ 1 → ∀ s b' (w : E3), ‖w‖ ≤ 1 →
      D.discIn (l t) b v ≠ (D.comap k hk).discIn s b' w := fun t b v hv s b' w hw e =>
    hdisj s t (eq_of_discIn_eq hv hw e).1.symm
  have hsub : D.exterior ⊆ (D.comap k hk).exterior := fun x hx =>
    mem_exterior_iff.2 fun s b v hv e => mem_exterior_iff.1 hx (k s) b v hv e
  have hinj : ∀ x ∈ (D.comap k hk).exterior, ∀ t b (v : E3), ‖v‖ ≤ 1 →
      F x = E.discIn t b v → x = D.discIn (l t) b v := fun x hx t b v hv e => by
    rcases (hf.eq_iff x hx _ (hl t b v hv)).1 (e.trans (hE t b v hv)) with e' | ⟨s, b', w, hw,
      -, e'⟩
    · exact e'
    · exact absurd e' (hne t b v hv s _ w (mem_sphere_zero_iff_norm.1 hw).le)
  have hmaps : MapsTo F D.exterior E.exterior := fun x hx =>
    mem_exterior_iff.2 fun t b v hv e =>
      mem_exterior_iff.1 hx (l t) b v hv (hinj x (hsub hx) t b v hv.le e)
  refine ⟨?_, ?_, fun x hx y hy => ?_, fun a => ?_⟩
  · rw [hcomp]
    exact hg.continuousOn.comp (hf.continuousOn.mono hsub) hmaps
  · rw [hcomp]
    intro z _
    obtain ⟨y, hy, rfl⟩ := hg.surjOn (mem_univ z)
    obtain ⟨x, hx, rfl⟩ := hf.surjOn (mem_univ y)
    refine ⟨x, mem_exterior_iff.2 fun s b v hv e => ?_, rfl⟩
    rcases hcover s with ⟨s₀, rfl⟩ | ⟨t, rfl⟩
    · exact mem_exterior_iff.1 hx s₀ b v hv e
    · exact mem_exterior_iff.1 hy t b v hv (by rw [hE t b v hv.le]; exact congrArg F e)
  · rw [hcomp]
    refine Iff.trans (hg.eq_iff _ (hmaps hx) _ (hmaps hy)) ⟨?_, ?_⟩
    · rintro (e | ⟨t, b, v, hv, ex, ey⟩)
      · rcases (hf.eq_iff x (hsub hx) y (hsub hy)).1 e with e' | ⟨s, b, v, hv, e', e''⟩
        · exact .inl e'
        · exact .inr ⟨k s, b, v, hv, e', e''⟩
      · exact .inr ⟨l t, b, v, hv, hinj x (hsub hx) t b v (mem_sphere_zero_iff_norm.1 hv).le ex,
          hinj y (hsub hy) t _ v (mem_sphere_zero_iff_norm.1 hv).le ey⟩
    · rintro (rfl | ⟨s, b, v, hv, ex, ey⟩)
      · exact .inl rfl
      · rcases hcover s with ⟨s₀, rfl⟩ | ⟨t, rfl⟩
        · exact .inl ((hf.eq_iff x (hsub hx) y (hsub hy)).2 (.inr ⟨s₀, b, v, hv, ex, ey⟩))
        · refine .inr ⟨t, b, v, hv, ?_, ?_⟩
          · show F x = _
            rw [hE t b v (mem_sphere_zero_iff_norm.1 hv).le, ex]
          · show F y = _
            rw [hE t _ v (mem_sphere_zero_iff_norm.1 hv).le, ey]
  · have hint : ∀ x ∈ D.interior a, x ∈ (D.comap k hk).interior a := fun x hx h => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 h
      obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 hs
      exact hx (mem_iUnion.2 ⟨k s, mem_iUnion.2 ⟨b, v, hv, e⟩⟩)
    have him : ∀ x ∈ D.interior a, f a x ∈ E.interior (q a) := fun x hx h => by
      obtain ⟨t, ht⟩ := mem_iUnion.1 h
      obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 ht
      rw [mem_closedBall_zero_iff] at hv
      refine notMem_interior_of_eq_discIn (s := l t) (b := b) hv ?_ hx
      exact hinj ⟨a, x⟩ (hsub (mk_mem_exterior_of_mem_interior hx)) t b v hv e.symm
    have hfc := (hf.continuousOn_interior a).mono hint
    refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨((hg.continuousOn_interior (q a)).comp_continuous
        (continuousOn_iff_continuous_domRestrict.1 hfc) fun x => him x.1 x.2 :), fun x => ?_⟩
    refine (isTopologicallyOrientationPreservingAt_restrict_iff (f := g (q a) ∘ f a) x).2 ?_
    have h0 : IsTopologicallyOrientationPreservingAt (D.part a).orientation
        (E.part (q a)).orientation (f a) x.1 := hf.at_interior (hint x.1 x.2)
    have hfi : InjOn (f a) (D.interior a : Set (D.part a).carrier) :=
      (hf.injOn_interior a).mono hint
    have hfc' : ContinuousOn (f a) (D.interior a : Set (D.part a).carrier) := hfc
    exact (isTopologicallyOrientationPreservingAt_comp_iff (D.interior a).isOpen x.2 hfc'
      hfi (E.interior (q a)).isOpen (him x.1 x.2)
      (hg.continuousOn_interior (q a)) (hg.injOn_interior (q a))
      h0).2 (hg.at_interior (him x.1 x.2))

/-- If gluing along all the pairs gives manifolds, then so does gluing along some of them and
then along the others. -/
theorem IsGluedBy.decompose [Finite ι] (hcover : ∀ s, s ∈ range k ∨ s ∈ range l)
    (hdisj : ∀ s t, k s ≠ l t) (hf : (D.comap k hk).IsGluedBy E.part q f)
    {R : κ' → ClosedOrientedManifold 3} {r : κ → κ'}
    {G : ∀ a, (D.part a).carrier → (R (r (q a))).carrier} (h : D.IsGluedBy R (r ∘ q) G)
    (hE : ∀ t b (v : E3), ‖v‖ ≤ 1 →
      E.discIn t b v = D.gluingMap E.part q f (D.discIn (l t) b v)) :
    ∃ g, E.IsGluedBy R r g := by
  set F : D.Parts → E.Parts := D.gluingMap E.part q f
  set H : D.Parts → Σ c, (R c).carrier := D.gluingMap R (r ∘ q) G
  have hl : ∀ t b (v : E3), ‖v‖ ≤ 1 →
      D.discIn (l t) b v ∈ (D.comap k hk).exterior := fun t b v hv =>
    mem_exterior_iff.2 fun s b' w hw e =>
      hdisj s t (eq_of_discIn_eq hv hw.le e).1.symm
  have hsub : D.exterior ⊆ (D.comap k hk).exterior := fun x hx =>
    mem_exterior_iff.2 fun s b v hv e => mem_exterior_iff.1 hx (k s) b v hv e
  have hinj : ∀ x ∈ (D.comap k hk).exterior, ∀ t b (v : E3), ‖v‖ ≤ 1 →
      F x = E.discIn t b v → x = D.discIn (l t) b v := fun x hx t b v hv e => by
    rcases (hf.eq_iff x hx _ (hl t b v hv)).1 (e.trans (hE t b v hv)) with e' | ⟨s, b', w, hw,
      -, e'⟩
    · exact e'
    · exact absurd (eq_of_discIn_eq hv (mem_sphere_zero_iff_norm.1 hw).le e').1.symm (hdisj s t)
  have hmaps : MapsTo F D.exterior E.exterior := fun x hx =>
    mem_exterior_iff.2 fun t b v hv e =>
      mem_exterior_iff.1 hx (l t) b v hv (hinj x (hsub hx) t b v hv.le e)
  have hsur : ∀ y ∈ E.exterior, ∃ x ∈ D.exterior, F x = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hf.surjOn (mem_univ y)
    refine ⟨x, mem_exterior_iff.2 fun s b v hv e => ?_, rfl⟩
    rcases hcover s with ⟨s₀, rfl⟩ | ⟨t, rfl⟩
    · exact mem_exterior_iff.1 hx s₀ b v hv e
    · exact mem_exterior_iff.1 hy t b v hv (by rw [hE t b v hv.le]; exact congrArg F e)
  -- the further gluing identifies what the composite identifies
  have hker : ∀ x ∈ D.exterior, ∀ z ∈ D.exterior, (H x = H z ↔ F x = F z ∨
      ∃ t b, ∃ v ∈ sphere (0 : E3) 1, F x = E.discIn t b v ∧ F z = E.discIn t (!b) v) := by
    intro x hx z hz
    rw [h.eq_iff x hx z hz, hf.eq_iff x (hsub hx) z (hsub hz)]
    constructor
    · rintro (rfl | ⟨s, b, v, hv, ex, ez⟩)
      · exact .inl (.inl rfl)
      · rcases hcover s with ⟨s₀, rfl⟩ | ⟨t, rfl⟩
        · exact .inl (.inr ⟨s₀, b, v, hv, ex, ez⟩)
        · have hv' := (mem_sphere_zero_iff_norm.1 hv).le
          exact .inr ⟨t, b, v, hv, by rw [hE t b v hv', ex], by rw [hE t _ v hv', ez]⟩
    · rintro ((rfl | ⟨s, b, v, hv, ex, ez⟩) | ⟨t, b, v, hv, ex, ez⟩)
      · exact .inl rfl
      · exact .inr ⟨k s, b, v, hv, ex, ez⟩
      · have hv' := (mem_sphere_zero_iff_norm.1 hv).le
        exact .inr ⟨l t, b, v, hv, hinj x (hsub hx) t b v hv' ex, hinj z (hsub hz) t _ v hv' ez⟩
  -- the map of a part is read off any preimage
  have hex : ∀ c y, ∃ w : (R (r c)).carrier, ∀ x ∈ D.exterior,
      F x = (⟨c, y⟩ : E.Parts) → H x = ⟨r c, w⟩ := fun c y => by
    obtain ⟨⟨a, z⟩, hz, e⟩ := hf.surjOn (mem_univ (⟨c, y⟩ : E.Parts))
    obtain ⟨rfl, hzy⟩ := Sigma.mk.inj_iff.1 e
    refine ⟨G a z, fun x hx hxy => (hker x hx ⟨a, z⟩ ?_).2 (.inl (hxy.trans e.symm))⟩
    refine mem_exterior_iff.2 fun s b v hv e' => ?_
    rcases hcover s with ⟨s₀, rfl⟩ | ⟨t, rfl⟩
    · exact mem_exterior_iff.1 hz s₀ b v hv e'
    · exact mem_exterior_iff.1 (hmaps hx) t b v hv
        (hxy.trans (e.symm.trans ((congrArg F e').trans (hE t b v hv.le).symm)))
  choose g hg using hex
  have hgF : ∀ x ∈ D.exterior, E.gluingMap R r g (F x) = H x := fun x hx =>
    (hg _ _ x hx rfl).symm
  have hcont : ContinuousOn (E.gluingMap R r g) E.exterior := by
    have hFc : ContinuousOn F D.exterior := hf.continuousOn.mono hsub
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨F '' (D.exterior ∩ H ⁻¹' C),
      ((D.isCompact_exterior.of_isClosed_subset (h.continuousOn.preimage_isClosed_of_isClosed
        (isCompact_exterior (D := D)).isClosed hC) inter_subset_left).image_of_continuousOn
          (hFc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    refine ⟨fun ⟨hyC, hy⟩ => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hsur y hy
      exact ⟨⟨x, ⟨hx, show H x ∈ C from hgF x hx ▸ hyC⟩, rfl⟩, hy⟩
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hy⟩
      exact ⟨show E.gluingMap R r g (F x) ∈ C by rw [hgF x hx]; exact hxC, hy⟩
  have heq : ∀ y ∈ E.exterior, ∀ y' ∈ E.exterior,
      E.gluingMap R r g y = E.gluingMap R r g y' ↔
        y = y' ∨ ∃ t b, ∃ v ∈ sphere (0 : E3) 1, y = E.discIn t b v ∧ y' = E.discIn t (!b) v := by
    intro y hy y' hy'
    obtain ⟨x, hx, rfl⟩ := hsur y hy
    obtain ⟨x', hx', rfl⟩ := hsur y' hy'
    rw [hgF x hx, hgF x' hx']
    exact hker x hx x' hx'
  refine ⟨g, hcont, fun w _ => ?_, heq, fun c => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h.surjOn (mem_univ w)
    exact ⟨F x, hmaps hx, hgF x hx⟩
  -- preserving orientation on a dense set suffices
  have hgc : ContinuousOn (g c) (E.interior c : Set (E.part c).carrier) := by
    refine (IsEmbedding.sigmaMk (σ := fun c => (R c).carrier)
      (i := r c)).isInducing.continuousOn_iff.2 ?_
    exact hcont.comp (continuous_sigmaMk (σ := fun c => (E.part c).carrier) (i := c)).continuousOn
      fun y hy => mk_mem_exterior_of_mem_interior hy
  have hgi : InjOn (g c) (E.interior c : Set (E.part c).carrier) := fun y hy y' hy' e => by
    rcases (heq _ (mk_mem_exterior_of_mem_interior hy) _ (mk_mem_exterior_of_mem_interior hy')).1
      (congrArg (Sigma.mk (β := fun c => (R c).carrier) (r c)) e) with e' | ⟨t, b, v, hv, e', -⟩
    · exact eq_of_heq (Sigma.mk.inj e').2
    · exact absurd hy (notMem_interior_of_eq_discIn (mem_sphere_zero_iff_norm.1 hv).le e')
  refine isTopologicallyOrientationPreserving_of_dense
    (f := fun y : E.interior c => g c y) (continuousOn_iff_continuous_domRestrict.1 hgc)
    (fun y y' e => Subtype.ext (hgi y.2 y'.2 e))
    (S := {y | ∃ a, ∃ x ∈ D.interior a, F ⟨a, x⟩ = (⟨c, y.1⟩ : E.Parts)}) (fun y => ?_) ?_
  · obtain ⟨x, hx, hxy⟩ := hsur _ (mk_mem_exterior_of_mem_interior y.2)
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ y V).1 hV
    have hm : Sigma.mk (β := fun c => (E.part c).carrier) c '' (W ∩ E.interior c) ∈ 𝓝 (F x) :=
      hxy ▸ (IsOpenEmbedding.sigmaMk (σ := fun c => (E.part c).carrier)).image_mem_nhds.2
        (inter_mem hW ((E.interior c).isOpen.mem_nhds y.2))
    obtain ⟨⟨a, z⟩, ⟨w, ⟨hwW, hwi⟩, e⟩, hz⟩ := mem_closure_iff_nhdsWithin_neBot.1
      (exterior_subset_closure hx) |>.nonempty_of_mem <| inter_mem
      (nhdsWithin_mono _ (fun z hz => mk_mem_exterior_of_mem_interior hz)
        ((hf.continuousOn.mono hsub x hx).tendsto hm)) self_mem_nhdsWithin
    exact ⟨⟨w, hwi⟩, hWV hwW, a, z, hz, e.symm⟩
  · rintro ⟨y, hy⟩ ⟨a, x, hx, e⟩
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl : f a x = y := eq_of_heq e
    refine (isTopologicallyOrientationPreservingAt_restrict_iff (f := g (q a)) _).2 ?_
    have hint : (D.interior a : Set (D.part a).carrier) ⊆ (D.comap k hk).interior a :=
      fun z hz h => by
        obtain ⟨s, hs⟩ := mem_iUnion.1 h
        obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 hs
        exact hz (mem_iUnion.2 ⟨k s, mem_iUnion.2 ⟨b, v, hv, e⟩⟩)
    refine (isTopologicallyOrientationPreservingAt_comp_iff (D.interior a).isOpen hx
      ((hf.continuousOn_interior a).mono hint) ((hf.injOn_interior a).mono hint)
      (E.interior (q a)).isOpen hy hgc hgi (hf.at_interior (hint hx))).1
      ((h.at_interior hx).congr ?_)
    filter_upwards [(D.interior a).isOpen.mem_nhds hx] with z hz
    exact (eq_of_heq (Sigma.mk.inj (hgF ⟨a, z⟩ (mk_mem_exterior_of_mem_interior hz))).2).symm

variable {Q : κ → ClosedOrientedManifold 3}

/-- The image of an open set of interior points is open. -/
theorem IsGluedBy.isOpen_image [Finite ι] {f : ∀ a, (D.part a).carrier → (Q (q a)).carrier}
    (h : D.IsGluedBy Q q f) {a : ι} {W : Set (D.part a).carrier} (hW : IsOpen W)
    (hWi : W ⊆ D.interior a) : IsOpen (f a '' W) := by
  set S : Set D.Parts := Sigma.mk (β := fun a => (D.part a).carrier) a '' W
  have hS : IsOpen S :=
    (IsOpenEmbedding.sigmaMk (σ := fun a => (D.part a).carrier) (i := a)).isOpenMap W hW
  have hK : IsCompact (D.exterior \ S) :=
    D.isCompact_exterior.of_isClosed_subset
      ((D.isCompact_exterior).isClosed.sdiff hS) sdiff_subset
  have hC := (hK.image_of_continuousOn (h.continuousOn.mono sdiff_subset)).isClosed
  convert hC.isOpen_compl.preimage
    (continuous_sigmaMk (σ := fun c => (Q c).carrier) (i := q a)) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨y, ⟨hy, hyS⟩, e⟩
    exact h.gluingMap_ne_of_mem_interior (hWi hx) hy (fun e' => hyS ⟨x, hx, e'.symm⟩) e.symm
  · intro hz
    obtain ⟨y, hy, e⟩ := h.surjOn (mem_univ (⟨q a, z⟩ : Σ c, (Q c).carrier))
    obtain ⟨x, hx, rfl⟩ : y ∈ S := not_not.1 fun hyS => hz ⟨y, ⟨hy, hyS⟩, e⟩
    exact ⟨x, hx, eq_of_heq (Sigma.mk.inj e).2⟩

omit [Finite σ] [Finite τ] in
/-- A disc of a further pair may be parametrised so as to lie off the closed balls of the others,
without change on the closed unit ball. -/
theorem exists_squeeze_mem_interior (hdisj : ∀ s t, k s ≠ l t) (t : τ) (b : Bool) :
    ∃ ρ : E3 → E3, IsOpenEmbedding ρ ∧ (∀ v, ‖v‖ ≤ 1 → ρ v = v) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) (standardOrientation 3) ρ ∧
      ∀ v, D.disc (l t) b (ρ v) ∈ (D.comap k hk).interior (D.piece (l t) b) := by
  set A := D.disc (l t) b ⁻¹' ((D.comap k hk).interior (D.piece (l t) b) :
    Set (D.part (D.piece (l t) b)).carrier)
  have hA : IsOpen A := ((D.comap k hk).interior _).isOpen.preimage
    (D.isOpenEmbedding (l t) b).continuous
  have h1 : closedBall (0 : E3) 1 ⊆ A := fun v hv h => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 h
    obtain ⟨b', w, hw, e⟩ := mem_iUnion.1 hs
    exact hdisj s t (eq_of_discIn_eq (D := D) (mem_closedBall_zero_iff.1 hw)
      (mem_closedBall_zero_iff.1 hv) e).1
  obtain ⟨ε, hε, hεA⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open hA h1
  rw [cthickening_closedBall hε.le zero_le_one] at hεA
  obtain ⟨ρ, hρ, hfix, hlt, ho⟩ := exists_isOpenEmbedding_squeeze (n := 3) hε
  exact ⟨ρ, hρ, hfix, ho, fun v => hεA (mem_closedBall_zero_iff.2 (by linarith [hlt v]))⟩

variable [Finite ι] {f : ∀ a, (D.part a).carrier → (Q (q a)).carrier}

/-- The further pairs as data in the glued manifolds. -/
def IsGluedBy.induced (hf : (D.comap k hk).IsGluedBy Q q f) (hl : Injective l)
    (hdisj : ∀ s t, k s ≠ l t) : SphereGluingData κ τ where
  part := Q
  piece t b := q (D.piece (l t) b)
  disc t b := f _ ∘ D.disc (l t) b ∘
    (exists_squeeze_mem_interior (D := D) (hk := hk) hdisj t b).choose
  isOpenEmbedding t b := by
    obtain ⟨hρ, -, -, hmem⟩ :=
      (exists_squeeze_mem_interior (D := D) (hk := hk) hdisj t b).choose_spec
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((hf.continuousOn_interior _).comp_continuous
        ((D.isOpenEmbedding (l t) b).continuous.comp hρ.continuous) hmem)
      (fun v w e => hρ.injective ((D.isOpenEmbedding (l t) b).injective
        (hf.injOn_interior _ (hmem v) (hmem w) e))) fun U hU => ?_
    rw [image_comp]
    exact hf.isOpen_image (((D.isOpenEmbedding (l t) b).comp hρ).isOpenMap U hU)
      (image_subset_iff.2 fun v _ => hmem v)
  orientation_true t := by
    obtain ⟨hρ, -, ho, hmem⟩ :=
      (exists_squeeze_mem_interior (D := D) (hk := hk) hdisj t true).choose_spec
    refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨(hf.continuousOn_interior _).comp_continuous
        ((D.isOpenEmbedding (l t) true).continuous.comp hρ.continuous) hmem, fun v => ?_⟩
    refine (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
      ((D.isOpenEmbedding (l t) true).comp hρ).continuous.continuousOn
      ((D.isOpenEmbedding (l t) true).comp hρ).injective.injOn
      ((D.comap k hk).interior _).isOpen (hmem v) (hf.continuousOn_interior _)
      (hf.injOn_interior _) ?_).2 (hf.at_interior (hmem v))
    exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
      hρ.continuous.continuousOn hρ.injective.injOn isOpen_univ (mem_univ _)
      (D.isOpenEmbedding (l t) true).continuous.continuousOn
      (D.isOpenEmbedding (l t) true).injective.injOn (ho.at v)).2 ((D.orientation_true (l t)).at _)
  orientation_false t := by
    obtain ⟨hρ, -, ho, hmem⟩ :=
      (exists_squeeze_mem_interior (D := D) (hk := hk) hdisj t false).choose_spec
    refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨(hf.continuousOn_interior _).comp_continuous
        ((D.isOpenEmbedding (l t) false).continuous.comp hρ.continuous) hmem, fun v => ?_⟩
    refine (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
      ((D.isOpenEmbedding (l t) false).comp hρ).continuous.continuousOn
      ((D.isOpenEmbedding (l t) false).comp hρ).injective.injOn
      ((D.comap k hk).interior _).isOpen (hmem v) (hf.continuousOn_interior _)
      (hf.injOn_interior _) ?_).2 ((hf.at_interior (hmem v)).neg)
    exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
      hρ.continuous.continuousOn hρ.injective.injOn isOpen_univ (mem_univ _)
      (D.isOpenEmbedding (l t) false).continuous.continuousOn
      (D.isOpenEmbedding (l t) false).injective.injOn (ho.at v)).2
      ((D.orientation_false (l t)).at _)
  disjoint := fun u w huw => disjoint_left.2 fun z hu hw => huw <| by
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hu
    obtain ⟨_, ⟨v', hv', rfl⟩, e⟩ := hw
    obtain ⟨-, hfix, -, hmem⟩ :=
      (exists_squeeze_mem_interior (D := D) (hk := hk) hdisj u.1 u.2).choose_spec
    obtain ⟨-, hfix', -, hmem'⟩ :=
      (exists_squeeze_mem_interior (D := D) (hk := hk) hdisj w.1 w.2).choose_spec
    rw [mem_closedBall_zero_iff] at hv hv'
    have h1 := hfix v hv ▸ hmem v
    have h2 := hfix' v' hv' ▸ hmem' v'
    simp only [comp_apply, hfix v hv, hfix' v' hv'] at e
    rcases (hf.eq_iff _ (mk_mem_exterior_of_mem_interior h2) _
      (mk_mem_exterior_of_mem_interior h1)).1 e with e' | ⟨s, b', x, hx, e', -⟩
    · obtain ⟨e₁, e₂, -⟩ := eq_of_discIn_eq (D := D) hv' hv e'
      exact (Prod.ext (hl e₁) e₂).symm
    · exact absurd h2 (notMem_interior_of_eq_discIn (mem_sphere_zero_iff_norm.1 hx).le e')

omit [Finite σ] [Finite τ] in
/-- On the closed balls the discs in the glued manifold are the images of the given ones. -/
theorem IsGluedBy.induced_discIn (hf : (D.comap k hk).IsGluedBy Q q f) (hl : Injective l)
    (hdisj : ∀ s t, k s ≠ l t) (t : τ) (b : Bool) {v : E3} (hv : ‖v‖ ≤ 1) :
    (hf.induced hl hdisj).discIn t b v = D.gluingMap Q q f (D.discIn (l t) b v) := by
  show (⟨_, f _ (D.disc (l t) b _)⟩ : Σ c, (Q c).carrier) = _
  rw [(exists_squeeze_mem_interior (D := D) (hk := hk) hdisj t b).choose_spec.2.1 v hv]
  rfl

variable {R : ClosedOrientedManifold 3}

/-- Gluing the further pairs in the glued manifolds gives a manifold glued from all the pairs. -/
theorem IsGluedBy.isGlued_of_induced (hf : (D.comap k hk).IsGluedBy Q q f) (hl : Injective l)
    (hdisj : ∀ s t, k s ≠ l t) (hcover : ∀ s, s ∈ range k ∨ s ∈ range l)
    (h : (hf.induced hl hdisj).IsGlued R) : D.IsGlued R := by
  obtain ⟨g, hg⟩ := h
  exact ⟨fun a => g (q a) ∘ f a, IsGluedBy.compose (E := hf.induced hl hdisj) hcover hdisj hf hg
    fun t b _ hv => hf.induced_discIn hl hdisj t b hv⟩

/-- A manifold glued from all the pairs is glued from the further pairs in the manifolds glued
from the others. -/
theorem IsGluedBy.isGlued_induced (hf : (D.comap k hk).IsGluedBy Q q f) (hl : Injective l)
    (hdisj : ∀ s t, k s ≠ l t) (hcover : ∀ s, s ∈ range k ∨ s ∈ range l) (h : D.IsGlued R) :
    (hf.induced hl hdisj).IsGlued R := by
  obtain ⟨G, hG⟩ := h
  exact IsGluedBy.decompose (E := hf.induced hl hdisj) (r := fun _ : κ => ()) hcover hdisj hf hG
    fun t b _ hv => hf.induced_discIn hl hdisj t b hv

end Canon.SphereGluingData
