/-
The model curves of a glued curve are glued from those of the restricted discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Patches
import Canon.Lemmas.StableMappingClass.Moduli.Covers.GluedParts
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Assembly

/-!
# Model curves with unsmoothed joins

Where the nodes at which parts of a curve are joined are not smoothed, the model curve is glued,
along the same labels, from the model curves of the parts at the restricted parameters.

## Main definitions

* `IsGluingVia.sigmaCore`, `IsGluingVia.sigmaPlane`: the two maps onto the model curves of the
  parts, from the core and from the models of the glued curve.

## Main results

* `IsGluingVia.exists_biholomorph_sigma`, `IsGluingVia.isGluing_curve`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n g' n' : ℕ}

namespace PartMap

variable {C' : StableNodalCurve g' n'} {C : StableNodalCurve g n} (I : PartMap C' C)
  (F : CoverDiscs C) (h : Nonempty (I.Critical F))

/-- A cut disc of the part, as one of `C`. -/
def cut : Cut (I.restrict F h).crit C'.nodes → Cut F.crit C.nodes
  | .inl j => .inl (I.critEquiv F j).1
  | .inr (k, b) => .inr (I.node k, b)

/-- Its disc is that of the part. -/
theorem site_cut (q : Cut (I.restrict F h).crit C'.nodes) :
    I.site F (.inl q) = .inl (I.cut F h q) := by
  rcases q with j | ⟨k, b⟩ <;> rfl

variable (w : Param F.crit C.nodes n)

open scoped Classical in
/-- The models and their gluing maps are those of the restricted parameter. -/
theorem cut_model_eq (q : Cut (I.restrict F h).crit C'.nodes) :
    pieceSource w (I.cut F h q) = I.cut F h (pieceSource (I.paramMap F w) q) ∧
      toPiece w (I.cut F h q) = toPiece (I.paramMap F w) q ∧
      pieceDom w (I.cut F h q) = pieceDom (I.paramMap F w) q ∧
      F.specialValue w (I.cut F h q) =
        (I.restrict F h).specialValue (I.paramMap F w) q := by
  rcases q with j | ⟨k, b⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The points of the part in a collar. -/
theorem toFun_mem_collar_iff {q : Cut (I.restrict F h).crit C'.nodes} {x : C'.carrier} :
    I.toFun x ∈ F.collar (I.cut F h q) ↔ x ∈ (I.restrict F h).collar q := by
  have hc : ∀ z : ℂ, ‖z‖ ≤ 2 → I.toFun (((I.restrict F h).coord (.inl q)).symm z) =
      (F.coord (.inl (I.cut F h q))).symm z := fun z hz => by
    rw [← I.site_cut F h q]
    exact I.toFun_coord_symm F hz
  constructor
  · rintro ⟨z, hz, he⟩
    exact ⟨z, hz,
      I.isOpenEmbedding.injective ((hc z (mem_ball_zero_iff.1 hz.1).le).trans he)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (hc z (mem_ball_zero_iff.1 hz.1).le).symm⟩

/-- The point of the part is in the restricted core when its image is in the core. -/
theorem mem_core_restrict {x : C'.carrier} (hx : I.toFun x ∈ F.core) :
    x ∈ (I.restrict F h).core := by
  by_contra hn
  obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hn)
  have hz' := mem_closedBall_zero_iff.1 hz
  have he : I.toFun (((I.restrict F h).coord (.inl q)).symm z) =
      (F.coord (.inl (I.cut F h q))).symm z := by
    rw [← I.site_cut F h q]
    exact I.toFun_coord_symm F (hz'.trans one_le_two)
  rw [he] at hx
  exact ((F.symm_mem_core_iff (hz'.trans one_le_two)).1 hx rfl).not_ge hz'

open scoped Classical in
/-- The parameter at a mark which is a branch is the value at its node. -/
theorem paramMap_mark_inl {a : Fin n'} {p : Fin C.nodes × Bool} (ha : I.mark a = .inl p) :
    (I.paramMap F w).2.2 a = (w.2.1 p.1).1 := by
  change markParam F (I.mark a) w = _
  rw [ha]
  rfl

end PartMap

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

namespace IsGluingVia

variable {ι : Type} {gs ns : ι → ℕ} {C : StableNodalCurve g n}
  {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)} {I : ∀ v, PartMap (Cs v) C}
  (hG : IsGluingVia C Cs joins leg fun v => (I v).toFun) {F : CoverDiscs C}
  (hc : ∀ v, Nonempty ((I v).Critical F)) {w : Param F.crit C.nodes n}
  (hw' : ∀ v, ‖(I v).paramMap F w‖ < 1 / 8)

open scoped Classical in
/-- The model curves of the parts, side by side. -/
abbrev PartModels : Type := Σ v, ((I v).restrict F (hc v)).Carrier ((I v).paramMap F w) (hw' v)

open scoped Classical in
/-- A point of the glued curve, in the model curve of its part. -/
def sigmaCore (y : C.carrier) : PartModels hc hw' :=
  Sigma.map id (fun v x => ((I v).restrict F (hc v)).corePatch ((I v).paramMap F w) (hw' v) x)
    ((Equiv.ofBijective _ hG.bijective).symm y)

include hG in
omit hc hw' in
/-- Every cut disc is a disc of a part. -/
theorem exists_site_inl (q : Cut F.crit C.nodes) :
    ∃ v t, (I v).site F t = .inl q :=
  hG.exists_part_site (I := I) (fun _ => rfl) F (.inl q)

open scoped Classical in
/-- The point `z` of the model at the disc `t` of the part `v`. -/
def sigmaSite (v : ι)
    (t : Cut ((I v).restrict F (hc v)).crit (Cs v).nodes ⊕ Fin (ns v)) (z : ℂ) :
    PartModels hc hw' :=
  ⟨v, Sum.elim (fun q => ((I v).restrict F (hc v)).piecePatch ((I v).paramMap F w) (hw' v) q z)
    (fun a => ((I v).restrict F (hc v)).corePatch ((I v).paramMap F w) (hw' v)
      ((((I v).restrict F (hc v)).coord (.inr a)).symm (z + ((I v).paramMap F w).2.2 a))) t⟩

open scoped Classical in
/-- The point `z` of the model at a cut disc, in the model curve of its part. -/
def sigmaPiece (q : Cut F.crit C.nodes) (z : ℂ) : PartModels hc hw' :=
  sigmaSite hc hw' (hG.exists_site_inl q).choose (hG.exists_site_inl q).choose_spec.choose z

open scoped Classical in
/-- The plane of the models, mapped to the model curves of the parts. -/
def sigmaPlane (y : ℂ) : PartModels hc hw' :=
  if h : ∃ q, y - F.shift q ∈ pieceDom w q then
    hG.sigmaPiece hc hw' h.choose (y - F.shift h.choose)
  else hG.sigmaPiece hc hw' (.inl ⟨0, F.crit_pos⟩) 0

open scoped Classical in
/-- A point of a part goes to the core of its model. -/
theorem sigmaCore_apply (v : ι) (x : (Cs v).carrier) :
    hG.sigmaCore hc hw' ((I v).toFun x) =
      ⟨v, ((I v).restrict F (hc v)).corePatch ((I v).paramMap F w) (hw' v) x⟩ := by
  have h : (Equiv.ofBijective _ hG.bijective).symm ((I v).toFun x) = ⟨v, x⟩ :=
    (Equiv.ofBijective _ hG.bijective).symm_apply_eq.2 rfl
  rw [sigmaCore, h]
  rfl

open scoped Classical in
/-- The model at a cut disc is that at the disc of the part. -/
theorem sigmaPiece_eq {q : Cut F.crit C.nodes} {v : ι}
    {t : Cut ((I v).restrict F (hc v)).crit (Cs v).nodes ⊕ Fin (ns v)}
    (ht : (I v).site F t = .inl q) : hG.sigmaPiece hc hw' q = sigmaSite hc hw' v t := by
  have h := (hG.exists_site_inl q).choose_spec.choose_spec
  obtain rfl := hG.part_unique (I := I) (fun _ => rfl) F (h.trans ht.symm)
  obtain rfl := (I _).site_injective F (h.trans ht.symm)
  rfl

open scoped Classical in
/-- In a model the map of the plane is that of the model. -/
theorem sigmaPlane_apply (hw : ‖w‖ < 1 / 8) {q : Cut F.crit C.nodes} {y : ℂ}
    (hy : y - F.shift q ∈ pieceDom w q) :
    hG.sigmaPlane hc hw' y = hG.sigmaPiece hc hw' q (y - F.shift q) := by
  have h : ∃ q, y - F.shift q ∈ pieceDom w q := ⟨q, hy⟩
  simp only [sigmaPlane, dif_pos h]
  rw [CoverDiscs.piece_unique hw h.choose_spec hy]

include hG hc in
omit hw' in
/-- A cut disc is cut in a part or is a branch at which parts are joined. -/
theorem cut_or_join (q : Cut F.crit C.nodes) : (∃ v q', (I v).cut F (hc v) q' = q) ∨
    ∃ v a p, (I v).mark a = .inl p ∧ q = .inr p := by
  obtain ⟨v, t, h⟩ := hG.exists_site_inl (F := F) q
  rcases t with q' | a
  · exact Or.inl ⟨v, q', Sum.inl_injective (((I v).site_cut F (hc v) q').symm.trans h)⟩
  · simp only [PartMap.site] at h
    rcases hm : (I v).mark a with p | j <;> rw [hm] at h <;> simp at h
    exact Or.inr ⟨v, a, p, hm, h.symm⟩

open scoped Classical in
/-- At a disc cut in a part. -/
theorem sigmaPiece_cut (v : ι) (q' : Cut ((I v).restrict F (hc v)).crit (Cs v).nodes) :
    hG.sigmaPiece hc hw' ((I v).cut F (hc v) q') = sigmaSite hc hw' v (.inl q') :=
  hG.sigmaPiece_eq hc hw' ((I v).site_cut F (hc v) q')

variable {v : ι} {a : Fin (ns v)} {p : Fin C.nodes × Bool} {z : ℂ}

open scoped Classical in
/-- At a branch where parts are joined. -/
theorem sigmaPiece_join (ha : (I v).mark a = .inl p) :
    hG.sigmaPiece hc hw' (.inr p) = sigmaSite hc hw' v (.inr a) :=
  hG.sigmaPiece_eq hc hw' (by simp [PartMap.site, ha])

omit hG hc hw' in
open scoped Classical in
/-- The model at an unsmoothed join is the disc moved by the parameter of the mark. -/
theorem mem_pieceDom_join (ha : (I v).mark a = .inl p) (ht : (w.2.1 p.1).2 = 0) :
    z ∈ pieceDom w (.inr p) ↔ ‖z + ((I v).paramMap F w).2.2 a‖ < 2 := by
  rw [(I v).paramMap_mark_inl F w ha]
  obtain ⟨k, b⟩ := p
  simp [pieceDom, pieceRoom, pieceRadius, ht]

omit hG hw' in
open scoped Classical in
/-- The disc at a joined mark lies in the core of the part. -/
theorem coord_symm_mem_core_join (hz : ‖z‖ ≤ 2) :
    (((I v).restrict F (hc v)).coord (.inr a)).symm z ∈ ((I v).restrict F (hc v)).core :=
  (((I v).restrict F (hc v)).symm_mem_core_iff hz).2 fun h => by simp at h

omit hG hw' in
open scoped Classical in
/-- The disc at a joined mark goes onto that at the branch. -/
theorem toFun_coord_symm_join (ha : (I v).mark a = .inl p) (hz : ‖z‖ ≤ 2) :
    (I v).toFun ((((I v).restrict F (hc v)).coord (.inr a)).symm z) =
      (F.coord (.inl (.inr p))).symm z := by
  rw [← show (I v).site F (.inr a) = .inl (.inr p) by simp [PartMap.site, ha]]
  exact (I v).toFun_coord_symm F hz

omit hG in
open scoped Classical in
/-- A point of a part over the core is in the source of the patch of the core. -/
theorem mem_source_corePatch {x : (Cs v).carrier} (hx : (I v).toFun x ∈ F.core) :
    x ∈ (((I v).restrict F (hc v)).corePatch ((I v).paramMap F w) (hw' v)).source := by
  rw [CoverDiscs.source_corePatch]
  exact (I v).mem_core_restrict F (hc v) hx

open scoped Classical in
/-- The map of the core is holomorphic. -/
theorem mdifferentiableOn_sigmaCore :
    haveI := fun v =>
      ((I v).restrict F (hc v)).riemannSurface_carrier ((I v).paramMap F w) (hw' v)
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (hG.sigmaCore hc hw') F.core := by
  intro y hy
  obtain ⟨⟨v, x⟩, rfl⟩ := hG.bijective.2 y
  set D := (I v).restrict F (hc v)
  have : Nonempty (Cs v).carrier := nonempty_carrier (Cs v)
  have hr : range (I v).toFun ∈ 𝓝 ((I v).toFun x) :=
    (I v).isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self x)
  have hinv : invFun (I v).toFun ((I v).toFun x) = x :=
    leftInverse_invFun (I v).isOpenEmbedding.injective x
  refine (MDifferentiableAt.congr_of_eventuallyEq ?_ (show
    hG.sigmaCore hc hw' =ᶠ[𝓝 ((I v).toFun x)]
    fun y => ⟨v, D.corePatch _ (hw' v) (invFun (I v).toFun y)⟩ from ?_)
    ).mdifferentiableWithinAt
  · refine (mdifferentiable_sigmaMk (X := fun v =>
        ((I v).restrict F (hc v)).Carrier ((I v).paramMap F w) (hw' v)) v _).comp _
      (MDifferentiableAt.comp _ ?_ ((mdifferentiableOn_invFun (I v).mdifferentiable
        (I v).isOpenEmbedding).mdifferentiableAt hr))
    rw [hinv]
    exact (D.mdifferentiableOn_patches _ (hw' v)).2.mdifferentiableAt
      ((D.corePatch _ (hw' v)).open_source.mem_nhds (mem_source_corePatch hc hw' hy))
  · filter_upwards [hr] with y ⟨x', hx'⟩
    subst hx'
    rw [hG.sigmaCore_apply hc hw', leftInverse_invFun (I v).isOpenEmbedding.injective x']

variable (hw : ‖w‖ < 1 / 8) (hS : ∀ v a p, (I v).mark a = .inl p → (w.2.1 p.1).2 = 0)

include hw hS

open scoped Classical in
/-- The map of the models is holomorphic. -/
theorem mdifferentiableOn_sigmaPlane :
    haveI := fun v =>
      ((I v).restrict F (hc v)).riemannSurface_carrier ((I v).paramMap F w) (hw' v)
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (hG.sigmaPlane hc hw') (F.pieces w) := by
  intro y hy
  obtain ⟨q, hq⟩ := mem_iUnion.1 hy
  have hev : hG.sigmaPlane hc hw' =ᶠ[𝓝 y] fun y => hG.sigmaPiece hc hw' q (y - F.shift q) :=
    eventually_of_mem (((isOpen_pieceDom w q).preimage (by fun_prop)).mem_nhds hq) fun y hy =>
      hG.sigmaPlane_apply hc hw' hw hy
  refine (MDifferentiableAt.congr_of_eventuallyEq ?_ hev).mdifferentiableWithinAt
  have hsub : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => y - F.shift q) y :=
    mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.sub_const _)
  refine MDifferentiableAt.comp y (g := hG.sigmaPiece hc hw' q) ?_ hsub
  have hmk := fun v => mdifferentiable_sigmaMk
    (X := fun v => ((I v).restrict F (hc v)).Carrier ((I v).paramMap F w) (hw' v)) v
  rcases hG.cut_or_join hc q with ⟨v, q', rfl⟩ | ⟨v, a, p, ha, rfl⟩
  · rw [hG.sigmaPiece_cut hc hw']
    refine (hmk v _).comp _ ?_
    refine ((((I v).restrict F (hc v)).mdifferentiableOn_patches _ (hw' v)).1
      q').mdifferentiableAt
      ((((I v).restrict F (hc v)).piecePatch _ (hw' v) q').open_source.mem_nhds ?_)
    rw [CoverDiscs.source_piecePatch, ← ((I v).cut_model_eq F (hc v) w q').2.2.1]
    exact hq
  · rw [hG.sigmaPiece_join hc hw' ha]
    set D := (I v).restrict F (hc v)
    set δ := ((I v).paramMap F w).2.2 a
    have hz : ‖y - F.shift (.inr p) + δ‖ < 2 := (mem_pieceDom_join ha (hS v a p ha)).1 hq
    have hshift : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => z + δ) (y - F.shift (.inr p)) :=
      mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.add_const _)
    have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.coord (.inr a)).symm
        (y - F.shift (.inr p) + δ) :=
      ((D.contMDiffOn_coord_symm (.inr a)).contMDiffAt
        ((D.coord (.inr a)).open_target.mem_nhds (D.closedBall_subset _
          (mem_closedBall_zero_iff.2 hz.le)))).mdifferentiableAt (by simp)
    have hpat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D.corePatch _ (hw' v))
        ((D.coord (.inr a)).symm (y - F.shift (.inr p) + δ)) :=
      (D.mdifferentiableOn_patches _ (hw' v)).2.mdifferentiableAt
        ((D.corePatch _ (hw' v)).open_source.mem_nhds (by
          rw [CoverDiscs.source_corePatch]
          exact coord_symm_mem_core_join hc hz.le))
    exact (hmk v _).comp _ (MDifferentiableAt.comp (y - F.shift (.inr p))
      (f := fun z : ℂ => z + δ) (hpat.comp _ hsymm) hshift)

open scoped Classical in
/-- The two maps agree on the collars. -/
theorem sigmaPlane_collar {x : C.carrier} {s : Cut F.crit C.nodes} (hxs : x ∈ F.collar s) :
    hG.sigmaPlane hc hw' (F.shift (pieceSource w s) + toPiece w s (F.coord (.inl s) x)) =
      hG.sigmaCore hc hw' x := by
  obtain ⟨-, h₁, h₂, h₃⟩ := F.mem_collar hxs
  rw [hG.sigmaPlane_apply hc hw' hw (q := pieceSource w s)
    (by rw [add_sub_cancel_left]; exact toPiece_mem hw s h₁ h₂), add_sub_cancel_left]
  rcases hG.cut_or_join hc s with ⟨v, q', rfl⟩ | ⟨v, a, p, ha, rfl⟩
  · obtain ⟨e₁, e₂, -⟩ := (I v).cut_model_eq F (hc v) w q'
    obtain ⟨x', rfl⟩ : x ∈ range (I v).toFun := by
      rw [← h₃]
      refine (I v).symm_mem_range F ?_ h₂.le
      rw [← (I v).site_cut F (hc v) q']
      exact (I v).center_site_mem F _
    have hx' := ((I v).toFun_mem_collar_iff F (hc v)).1 hxs
    have hcx : F.coord (.inl ((I v).cut F (hc v) q')) ((I v).toFun x') =
        ((I v).restrict F (hc v)).coord (.inl q') x' := by
      rw [← (I v).site_cut F (hc v) q']
      exact ((I v).coord_apply F _ x').symm
    rw [e₁, hG.sigmaPiece_cut hc hw', e₂, hcx, hG.sigmaCore_apply hc hw',
      ((I v).restrict F (hc v)).corePatch_of_mem_collar _ (hw' v) hx']
    rfl
  · have ht := hS v a p ha
    obtain ⟨k, b⟩ := p
    simp only at ht
    rw [show pieceSource w (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b) by
        simp [pieceSource, ht], hG.sigmaPiece_join hc hw' ha, ← h₃, (F.coord_symm h₂.le).2,
      show ∀ z, toPiece w (.inr (k, b) : Cut F.crit C.nodes) z = z - (w.2.1 k).1 from fun z => by
        simp [toPiece, ht]]
    rw [← toFun_coord_symm_join hc ha h₂.le, hG.sigmaCore_apply hc hw']
    simp [sigmaSite, (I v).paramMap_mark_inl F w ha]

open scoped Classical in
/-- The two images meet only on the collars. -/
theorem exists_mem_collar_of_sigmaCore_eq {x : C.carrier} (hx : x ∈ F.core) {y : ℂ}
    (hy : y ∈ F.pieces w) (he : hG.sigmaCore hc hw' x = hG.sigmaPlane hc hw' y) :
    ∃ s, x ∈ F.collar s := by
  obtain ⟨⟨v', x'⟩, rfl⟩ := hG.bijective.2 x
  obtain ⟨q, hq⟩ := mem_iUnion.1 hy
  rw [hG.sigmaCore_apply hc hw', hG.sigmaPlane_apply hc hw' hw hq] at he
  rcases hG.cut_or_join hc q with ⟨v, q', rfl⟩ | ⟨v, a, p, ha, rfl⟩
  · rw [hG.sigmaPiece_cut hc hw'] at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    rw [mem_preimage, ((I v').cut_model_eq F (hc v') w q').2.2.1] at hq
    obtain ⟨s, hs, -, -⟩ := (((I v').restrict F (hc v')).corePatch_eq_piecePatch_iff _ (hw' v')
      ((I v').mem_core_restrict F (hc v') hx) hq).1 (eq_of_heq he)
    exact ⟨_, ((I v').toFun_mem_collar_iff F (hc v')).2 hs⟩
  · rw [hG.sigmaPiece_join hc hw' ha] at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    have hz := (mem_pieceDom_join ha (hS v' a p ha)).1 hq
    have hxe := (((I v').restrict F (hc v')).corePatch _ (hw' v')).injOn
      (mem_source_corePatch hc hw' hx) (by
        rw [CoverDiscs.source_corePatch]
        exact coord_symm_mem_core_join hc hz.le) (eq_of_heq he)
    refine ⟨.inr p, ?_⟩
    change (I v').toFun x' ∈ _
    change (I v').toFun x' ∈ F.core at hx
    have hxe' : (I v').toFun x' = (F.coord (.inl (.inr p))).symm
        (y - F.shift (.inr p) + ((I v').paramMap F w).2.2 a) :=
      (congrArg _ hxe).trans (toFun_coord_symm_join hc ha hz.le)
    rw [hxe'] at hx ⊢
    exact F.symm_mem_collar ((F.symm_mem_core_iff hz.le).1 hx rfl) hz

omit hw hS in
open scoped Classical in
/-- The map of the core is injective. -/
theorem injOn_sigmaCore : InjOn (hG.sigmaCore hc hw') F.core := by
  intro x hx y hy he
  obtain ⟨⟨v, x'⟩, rfl⟩ := hG.bijective.2 x
  obtain ⟨⟨v', y'⟩, rfl⟩ := hG.bijective.2 y
  rw [hG.sigmaCore_apply hc hw', hG.sigmaCore_apply hc hw'] at he
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
  exact congrArg _ ((((I v).restrict F (hc v)).corePatch _ (hw' v)).injOn
    (mem_source_corePatch hc hw' hx) (mem_source_corePatch hc hw' hy) (eq_of_heq he))

open scoped Classical in
/-- The map of the models is injective. -/
theorem injOn_sigmaPlane : InjOn (hG.sigmaPlane hc hw') (F.pieces w) := by
  intro x hx y hy he
  obtain ⟨p₁, hp₁⟩ := mem_iUnion.1 hx
  obtain ⟨p₂, hp₂⟩ := mem_iUnion.1 hy
  rw [hG.sigmaPlane_apply hc hw' hw hp₁, hG.sigmaPlane_apply hc hw' hw hp₂] at he
  rw [mem_preimage] at hp₁ hp₂
  suffices hpq : p₁ = p₂ ∧ x - F.shift p₁ = y - F.shift p₂ by
    obtain ⟨rfl, h⟩ := hpq
    exact sub_left_injective h
  have hdom := fun {v a p} {z : ℂ} (ha : (I v).mark a = .inl p) (h : z ∈ pieceDom w (.inr p)) =>
    ((mem_pieceDom_join ha (hS v a p ha)).1 h).le
  rcases hG.cut_or_join hc p₁ with ⟨v, q₁, rfl⟩ | ⟨v, a₁, j₁, ha₁, rfl⟩ <;>
    rcases hG.cut_or_join hc p₂ with ⟨v', q₂, rfl⟩ | ⟨v', a₂, j₂, ha₂, rfl⟩
  · rw [hG.sigmaPiece_cut hc hw', hG.sigmaPiece_cut hc hw'] at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    rw [((I v).cut_model_eq F (hc v) w q₁).2.2.1] at hp₁
    rw [((I v).cut_model_eq F (hc v) w q₂).2.2.1] at hp₂
    obtain ⟨rfl, h⟩ :=
      ((I v).restrict F (hc v)).piecePatch_inj _ (hw' v) hp₁ hp₂ (eq_of_heq he)
    exact ⟨rfl, h⟩
  · rw [hG.sigmaPiece_cut hc hw', hG.sigmaPiece_join hc hw' ha₂] at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    rw [((I v).cut_model_eq F (hc v) w q₁).2.2.1] at hp₁
    obtain ⟨s, hs, -, -⟩ := (((I v).restrict F (hc v)).corePatch_eq_piecePatch_iff _ (hw' v)
      (coord_symm_mem_core_join hc (hdom ha₂ hp₂)) hp₁).1 (eq_of_heq he).symm
    obtain ⟨h₀, -, h₂, h₃⟩ := ((I v).restrict F (hc v)).mem_collar hs
    exact absurd (((I v).restrict F (hc v)).eq_of_symm_eq h₂.le (hdom ha₂ hp₂) h₃).1 (by simp)
  · rw [hG.sigmaPiece_cut hc hw', hG.sigmaPiece_join hc hw' ha₁] at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    rw [((I v).cut_model_eq F (hc v) w q₂).2.2.1] at hp₂
    obtain ⟨s, hs, -, -⟩ := (((I v).restrict F (hc v)).corePatch_eq_piecePatch_iff _ (hw' v)
      (coord_symm_mem_core_join hc (hdom ha₁ hp₁)) hp₂).1 (eq_of_heq he)
    obtain ⟨h₀, -, h₂, h₃⟩ := ((I v).restrict F (hc v)).mem_collar hs
    exact absurd (((I v).restrict F (hc v)).eq_of_symm_eq h₂.le (hdom ha₁ hp₁) h₃).1 (by simp)
  · rw [hG.sigmaPiece_join hc hw' ha₁, hG.sigmaPiece_join hc hw' ha₂] at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    obtain ⟨hs, hzz⟩ := ((I v).restrict F (hc v)).eq_of_symm_eq (hdom ha₁ hp₁) (hdom ha₂ hp₂)
      ((((I v).restrict F (hc v)).corePatch _ (hw' v)).injOn
        (by rw [CoverDiscs.source_corePatch]; exact coord_symm_mem_core_join hc (hdom ha₁ hp₁))
        (by rw [CoverDiscs.source_corePatch]; exact coord_symm_mem_core_join hc (hdom ha₂ hp₂))
        (eq_of_heq he))
    obtain rfl := Sum.inr_injective hs
    obtain rfl := Sum.inl_injective (ha₁.symm.trans ha₂)
    exact ⟨rfl, add_right_cancel hzz⟩

open scoped Classical in
/-- The two maps reach every point of the model curves of the parts. -/
theorem mem_image_sigmaCore_or_sigmaPlane (y : PartModels hc hw') :
    y ∈ hG.sigmaCore hc hw' '' F.core ∪ hG.sigmaPlane hc hw' '' F.pieces w := by
  obtain ⟨v, ξ⟩ := y
  set D := (I v).restrict F (hc v)
  rcases D.exists_patch _ (hw' v) ξ with ⟨q', z, hz, rfl⟩ | ⟨x, hx, hns, rfl⟩
  · refine Or.inr ⟨F.shift ((I v).cut F (hc v) q') + z, ?_, ?_⟩
    · exact CoverDiscs.shift_add_mem (by rwa [((I v).cut_model_eq F (hc v) w q').2.2.1])
    · rw [hG.sigmaPlane_apply hc hw' hw (q := (I v).cut F (hc v) q') (by
        rwa [add_sub_cancel_left, ((I v).cut_model_eq F (hc v) w q').2.2.1]),
        hG.sigmaPiece_cut hc hw', add_sub_cancel_left]
      rfl
  · by_cases hxc : (I v).toFun x ∈ F.core
    · exact Or.inl ⟨_, hxc, hG.sigmaCore_apply hc hw' v x⟩
    obtain ⟨q, z, hz, he⟩ := mem_iUnion.1 (not_not.1 hxc)
    rw [mem_closedBall_zero_iff] at hz
    have hxr : F.center (.inl q) ∈ range (I v).toFun :=
      (((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
        ((F.coord (.inl q)).continuousOn_symm.mono (F.closedBall_subset _))).subset_isClopen
          (I v).isClopen_range ⟨_, ⟨z, mem_closedBall_zero_iff.2 (hz.trans one_le_two), he⟩,
            x, rfl⟩) ⟨0, mem_closedBall_self zero_le_two, rfl⟩
    obtain ⟨t, ht⟩ := (I v).exists_site_eq F hxr
    rw [← ht] at he
    have hxt : x = (D.coord t).symm z := (I v).isOpenEmbedding.injective
      (he.symm.trans ((I v).toFun_coord_symm F (hz.trans one_le_two)).symm)
    rcases t with q' | a
    · subst hxt
      exact absurd ((D.symm_mem_core_iff (hz.trans one_le_two)).1 hx rfl) hz.not_gt
    simp only [PartMap.site] at ht
    rcases ha : (I v).mark a with p | j <;> rw [ha] at ht <;> simp at ht
    subst ht
    have hmem : z - ((I v).paramMap F w).2.2 a ∈ pieceDom w (.inr p) := by
      rw [mem_pieceDom_join ha (hS v a p ha), sub_add_cancel]
      linarith
    refine Or.inr ⟨F.shift (.inr p) + (z - ((I v).paramMap F w).2.2 a),
      CoverDiscs.shift_add_mem hmem, ?_⟩
    rw [hG.sigmaPlane_apply hc hw' hw (q := .inr p) (by rwa [add_sub_cancel_left]),
      hG.sigmaPiece_join hc hw' ha, add_sub_cancel_left]
    simp [sigmaSite, hxt, D]

include hG

open scoped Classical in
/-- **The model curve is the model curves of the parts, side by side**, special points going to
special and marked points. -/
theorem exists_biholomorph_sigma :
    haveI := F.riemannSurface_carrier w hw
    haveI := fun v =>
      ((I v).restrict F (hc v)).riemannSurface_carrier ((I v).paramMap F w) (hw' v)
    ∃ e : RiemannSurface.Biholomorph (F.Carrier w hw) (PartModels hc hw'),
      (∀ v q', e.toEquiv (F.specialPoint w hw ((I v).cut F (hc v) q')) =
        ⟨v, ((I v).restrict F (hc v)).specialPoint ((I v).paramMap F w) (hw' v) q'⟩) ∧
      (∀ v a p, (I v).mark a = .inl p → e.toEquiv (F.specialPoint w hw (.inr p)) =
        ⟨v, ((I v).restrict F (hc v)).markPoint ((I v).paramMap F w) (hw' v) a⟩) ∧
      ∀ v a j, (I v).mark a = .inr j → e.toEquiv (F.markPoint w hw j) =
        ⟨v, ((I v).restrict F (hc v)).markPoint ((I v).paramMap F w) (hw' v) a⟩ := by
  have := F.riemannSurface_carrier w hw
  have := fun v =>
    ((I v).restrict F (hc v)).riemannSurface_carrier ((I v).paramMap F w) (hw' v)
  obtain ⟨e, hecore, hepiece⟩ := F.exists_biholomorph_carrier hw
    (hG.mdifferentiableOn_sigmaCore hc hw') (hG.injOn_sigmaCore hc hw')
    (hG.mdifferentiableOn_sigmaPlane hc hw' hw hS) (hG.injOn_sigmaPlane hc hw' hw hS)
    (fun x s => hG.sigmaPlane_collar hc hw' hw hS)
    (fun x hx y => hG.exists_mem_collar_of_sigmaCore_eq hc hw' hw hS hx)
    (hG.mem_image_sigmaCore_or_sigmaPlane hc hw' hw hS)
  have hpatch : ∀ q z, z ∈ pieceDom w q →
      e.toEquiv (F.piecePatch w hw q z) = hG.sigmaPiece hc hw' q z := by
    intro q z hz
    rw [F.piecePatch_apply w hw hz, hepiece,
      hG.sigmaPlane_apply hc hw' hw (q := q) (by rw [add_sub_cancel_left]; exact hz),
      add_sub_cancel_left]
  refine ⟨e, fun v q' => ?_, fun v a p ha => ?_, fun v a j ha => ?_⟩
  · obtain ⟨e₁, -, -, e₄⟩ := (I v).cut_model_eq F (hc v) w q'
    rw [(F.specialPoint_markPoint_eq w hw).1, hpatch _ _ (CoverDiscs.specialValue_mem hw _).1, e₁,
      hG.sigmaPiece_cut hc hw', e₄,
      (((I v).restrict F (hc v)).specialPoint_markPoint_eq _ (hw' v)).1]
    rfl
  · have ht := hS v a p ha
    obtain ⟨k, b⟩ := p
    simp only at ht
    rw [(F.specialPoint_markPoint_eq w hw).1, hpatch _ _ (CoverDiscs.specialValue_mem hw _).1,
      show pieceSource w (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b) by
        simp [pieceSource, ht],
      hG.sigmaPiece_join hc hw' ha,
      (((I v).restrict F (hc v)).specialPoint_markPoint_eq _ (hw' v)).2]
    simp [sigmaSite, CoverDiscs.specialValue, halfPow, ht]
  · have hu : ((I v).paramMap F w).2.2 a = w.2.2 j := by
      change PartMap.markParam F ((I v).mark a) w = _
      rw [ha]
      rfl
    have hz : ‖w.2.2 j‖ ≤ 2 := (Param.norm_mark_lt hw j).le.trans (by norm_num)
    have hx : (I v).toFun ((((I v).restrict F (hc v)).coord (.inr a)).symm (w.2.2 j)) =
        (F.coord (.inr j)).symm (w.2.2 j) := by
      rw [← show (I v).site F (.inr a) = .inr j by simp [PartMap.site, ha]]
      exact (I v).toFun_coord_symm F hz
    have hxc : (F.coord (.inr j)).symm (w.2.2 j) ∈ F.core :=
      (F.symm_mem_core_iff hz).2 fun h => by simp at h
    rw [(F.specialPoint_markPoint_eq w hw).2, F.corePatch_apply w hw hxc, hecore]
    change hG.sigmaCore hc hw' ((F.coord (.inr j)).symm (w.2.2 j)) = _
    rw [← hx, hG.sigmaCore_apply hc hw',
      (((I v).restrict F (hc v)).specialPoint_markPoint_eq _ (hw' v)).2, hu]

omit hw' hw hc in
/-- The two marks of a join are at the two branches of one node, not smoothed. -/
theorem exists_node_of_mem_joins {z : Sym2 (Σ v, Fin (ns v))} (hz : z ∈ joins) :
    ∃ a b k ba bb, z = s(a, b) ∧ (w.2.1 k).2 = 0 ∧ ba ≠ bb ∧
      (I a.1).mark a.2 = .inl (k, ba) ∧ (I b.1).mark b.2 = .inl (k, bb) := by
  obtain ⟨k, hk⟩ : Sym2.map (fun p : Σ v, Fin (ns v) =>
      (I p.1).toFun ((Cs p.1).mark p.2)) z ∈ C.nodePairs := by
    rw [hG.nodePairs_eq]
    exact Or.inr ⟨z, hz, rfl⟩
  simp only at hk
  have hall : ∀ q ∈ z, ∃ b, (I q.1).mark q.2 = .inl (k, b) := by
    intro q hq
    have hm : (I q.1).toFun ((Cs q.1).mark q.2) ∈ s((C.node k).1, (C.node k).2) :=
      hk ▸ Sym2.mem_map.2 ⟨q, hq, rfl⟩
    rw [(I q.1).mark_eq] at hm
    rcases Sym2.mem_iff.1 hm with h | h
    · exact ⟨false, IsGluingVia.injective_elim_branch_mark C (a₂ := .inl (k, false)) h⟩
    · exact ⟨true, IsGluingVia.injective_elim_branch_mark C (a₂ := .inl (k, true)) h⟩
  induction z using Sym2.ind with
  | h a b =>
    obtain ⟨ba, ha⟩ := hall a (Sym2.mem_mk_left a b)
    obtain ⟨bb, hb⟩ := hall b (Sym2.mem_mk_right a b)
    refine ⟨a, b, k, ba, bb, rfl, hS _ _ _ ha, fun h => ?_, ha, hb⟩
    subst h
    rw [Sym2.map_mk, (I a.1).mark_eq, (I b.1).mark_eq, ha, hb] at hk
    refine (toNodalCurve C).node_fst_ne_snd k ?_
    rcases Sym2.eq_iff.1 hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact h₁.trans h₂.symm

open scoped Classical in
/-- **The nodes of the model curve** are those of the model curves of the parts and the joins. -/
theorem nodePairs_curve_eq (hN : ∃ f P r, F.Normalises f P r)
    (hN' : ∀ v, ∃ f P r, ((I v).restrict F (hc v)).Normalises f P r)
    {i : ∀ v, ((I v).restrict F (hc v)).Carrier ((I v).paramMap F w) (hw' v) → F.Carrier w hw}
    (hspec : ∀ v q', i v (((I v).restrict F (hc v)).specialPoint _ (hw' v) q') =
      F.specialPoint w hw ((I v).cut F (hc v) q'))
    (hjoin : ∀ v a p, (I v).mark a = .inl p →
      i v (((I v).restrict F (hc v)).markPoint _ (hw' v) a) = F.specialPoint w hw (.inr p)) :
    (F.curve w hN hw).nodePairs =
      (⋃ v, Sym2.map (i v) ''
        (((I v).restrict F (hc v)).curve ((I v).paramMap F w) (hN' v) (hw' v)).nodePairs) ∪
      Sym2.map (fun p : Σ v, Fin (ns v) =>
        i p.1 (((I p.1).restrict F (hc p.1)).markPoint _ (hw' p.1) p.2)) '' joins := by
  have hnode : ∀ v j, Sym2.map (i v)
      s((((I v).restrict F (hc v)).node _ (hw' v) j).1,
        (((I v).restrict F (hc v)).node _ (hw' v) j).2) =
      s(F.specialPoint w hw (.inr ((I v).node
          (((I v).restrict F (hc v)).keptEquiv ((I v).paramMap F w) j).1, false)),
        F.specialPoint w hw (.inr ((I v).node
          (((I v).restrict F (hc v)).keptEquiv ((I v).paramMap F w) j).1, true))) := by
    intro v j
    rw [Sym2.map_mk]
    simp only [CoverDiscs.node, hspec, PartMap.cut]
  have hjoins : ∀ z ∈ joins, ∃ k, (w.2.1 k).2 = 0 ∧
      (∀ q ∈ z, ∃ b, (I q.1).mark q.2 = .inl (k, b)) ∧
      Sym2.map (fun p : Σ v, Fin (ns v) =>
        i p.1 (((I p.1).restrict F (hc p.1)).markPoint _ (hw' p.1) p.2)) z =
      s(F.specialPoint w hw (.inr (k, false)), F.specialPoint w hw (.inr (k, true))) := by
    intro z hz
    obtain ⟨a, b, k, ba, bb, rfl, ht, hne, ha, hb⟩ := hG.exists_node_of_mem_joins hS hz
    refine ⟨k, ht, fun q hq => ?_, ?_⟩
    · rcases Sym2.mem_iff.1 hq with rfl | rfl
      exacts [⟨ba, ha⟩, ⟨bb, hb⟩]
    rw [Sym2.map_mk, hjoin _ _ _ ha, hjoin _ _ _ hb]
    cases ba <;> cases bb
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne
  ext z
  constructor
  · rintro ⟨l, rfl⟩
    have ht := (F.keptEquiv w l).2
    have hmem : s((C.node (F.keptEquiv w l).1).1, (C.node (F.keptEquiv w l).1).2) ∈
        C.nodePairs := ⟨_, rfl⟩
    rw [hG.nodePairs_eq] at hmem
    rcases hmem with hmem | ⟨z₀, hz₀, he⟩
    · obtain ⟨v, _, ⟨j, rfl⟩, he⟩ := mem_iUnion.1 hmem
      have hk : (I v).node j = (F.keptEquiv w l).1 := nodePair_injective C (by
        simp only [(I v).node_eq]
        exact he)
      let j' : ((I v).restrict F (hc v)).keptNode ((I v).paramMap F w) := ⟨j, by
        change (w.2.1 ((I v).node j)).2 = 0
        rwa [hk]⟩
      refine Or.inl (mem_iUnion.2
        ⟨v, _, ⟨(((I v).restrict F (hc v)).keptEquiv _).symm j', rfl⟩, ?_⟩)
      refine (hnode v _).trans ?_
      rw [Equiv.apply_symm_apply]
      simp only [j', hk]
      rfl
    · obtain ⟨k, -, hk, hk'⟩ := hjoins z₀ hz₀
      refine Or.inr ⟨z₀, hz₀, hk'.trans ?_⟩
      obtain ⟨q, hq⟩ : ∃ q, q ∈ z₀ := ⟨_, z₀.out_fst_mem⟩
      obtain ⟨b, hb⟩ := hk q hq
      have hm : (I q.1).toFun ((Cs q.1).mark q.2) ∈
          s((C.node (F.keptEquiv w l).1).1, (C.node (F.keptEquiv w l).1).2) :=
        he ▸ Sym2.mem_map.2 ⟨q, hq, rfl⟩
      rw [(I q.1).mark_eq, hb] at hm
      obtain rfl : k = (F.keptEquiv w l).1 := by
        rcases Sym2.mem_iff.1 hm with h | h
        · exact congrArg Prod.fst (Sum.inl_injective
            (IsGluingVia.injective_elim_branch_mark C (a₂ := .inl (_, false)) h))
        · exact congrArg Prod.fst (Sum.inl_injective
            (IsGluingVia.injective_elim_branch_mark C (a₂ := .inl (_, true)) h))
      rfl
  · rintro (h | ⟨z₀, hz₀, rfl⟩)
    · obtain ⟨v, _, ⟨j, rfl⟩, rfl⟩ := mem_iUnion.1 h
      let k : F.keptNode w :=
        ⟨(I v).node (((I v).restrict F (hc v)).keptEquiv ((I v).paramMap F w) j).1,
          (((I v).restrict F (hc v)).keptEquiv ((I v).paramMap F w) j).2⟩
      refine ⟨(F.keptEquiv w).symm k, ((hnode v j).trans ?_).symm⟩
      simp [CoverDiscs.curve, CoverDiscs.node, k]
    · obtain ⟨k, ht, -, hk⟩ := hjoins z₀ hz₀
      refine ⟨(F.keptEquiv w).symm ⟨k, ht⟩, (hk.trans ?_).symm⟩
      simp [CoverDiscs.curve, CoverDiscs.node]

open scoped Classical in
/-- **The model curve is glued from those of the parts** where the joins are not smoothed. -/
theorem isGluing_curve (hN : ∃ f P r, F.Normalises f P r)
    (hN' : ∀ v, ∃ f P r, ((I v).restrict F (hc v)).Normalises f P r) :
    (F.curve w hN hw).IsGluing
      (fun v => ((I v).restrict F (hc v)).curve ((I v).paramMap F w) (hN' v) (hw' v))
      joins leg := by
  have := F.riemannSurface_carrier w hw
  have := fun v =>
    ((I v).restrict F (hc v)).riemannSurface_carrier ((I v).paramMap F w) (hw' v)
  obtain ⟨e, hspec, hjoin, hleg⟩ := hG.exists_biholomorph_sigma hc hw' hw hS
  refine isGluing_iff_exists_isGluingVia.2 ⟨fun v ξ => e.toEquiv.symm ⟨v, ξ⟩, hG.covers,
    fun v => ?_, fun v => ?_, ?_,
    hG.nodePairs_curve_eq hc hw' hw hS hN hN'
      (fun v q' => e.toEquiv.symm_apply_eq.2 (hspec v q').symm)
      (fun v a p ha => e.toEquiv.symm_apply_eq.2 (hjoin v a p ha).symm), fun j => ?_⟩
  · exact e.mdifferentiable_invFun.comp (mdifferentiable_sigmaMk _)
  · exact (biholHomeomorph e).symm.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
  · exact e.toEquiv.symm.bijective
  · obtain ⟨a, ha⟩ := (I (leg j).1).mark_cases j ⟨_, (hG.mark_eq j).symm⟩
    have : a = (leg j).2 := (Cs (leg j).1).injective_mark ((I (leg j).1).isOpenEmbedding.injective
      ((((I (leg j).1).mark_eq a).trans (by rw [ha]; rfl)).trans (hG.mark_eq j)))
    rw [← this]
    exact e.toEquiv.eq_symm_apply.2 (hleg _ _ _ ha)

end IsGluingVia

end StableMappingClass.Moduli
