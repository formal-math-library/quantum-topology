/-
Gluing the local models to a stable curve with discs cut out.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Discs
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.PieceAnalysis
import Canon.Lemmas.Manifold.OpenGluing

/-!
# The normalisation of the model curve

For small parameters `w` the models are placed side by side in `ℂ` and glued to the core along
the collars.  The result is a compact Riemann surface, in which core and models are open.

## Main definitions

* `CoverDiscs.pieces`, `CoverDiscs.model`, `CoverDiscs.Carrier`.
* `CoverDiscs.ofCore`, `CoverDiscs.ofPiece`: the core and the models in the glued surface.

## Main results

* `CoverDiscs.riemannSurface_carrier`, `CoverDiscs.compactSpace_carrier`.
* `CoverDiscs.ofCore_eq_ofPiece`: how they are glued.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Gluing

variable {𝕜 E H : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {m : WithTop ℕ∞}
  {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N]
  {D : Manifold.OpenGluing M N} (hσ : ∀ x ∈ D.U, ContMDiffAt I I m D.σ x)
  (hτ : ∀ y ∈ D.V, ContMDiffAt I I m D.τ y)
include hσ hτ

/-- Gluing maps of class `C^m` give `C^m` identifications, over any field. -/
theorem hasTransitions_proj : Manifold.HasContMDiffTransitions I m D.proj := by
  refine Manifold.hasContMDiffTransitions_sumElim
    (Manifold.hasContMDiffTransitions_of_injective D.inl_injective)
    (Manifold.hasContMDiffTransitions_of_injective D.inr_injective) ?_ ?_
  · intro a b hab
    obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 hab
    exact ⟨D.σ, hσ a ha, rfl, D.inr_σ_eventuallyEq ha⟩
  · intro b a hab
    obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 hab.symm
    exact ⟨D.τ, hτ _ (D.σ_mem a ha), D.τ_σ a ha, D.inl_τ_eventuallyEq (D.σ_mem a ha)⟩

variable [IsManifold I m M] [IsManifold I m N]

/-- The glued space is a manifold over any field. -/
theorem isManifold_openGluing : IsManifold I m D.Space :=
  Manifold.isManifold_chartedSpace D.isLocalHomeomorph_proj D.surjective_proj
    (hasTransitions_proj hσ hτ)

/-- The two inclusions are local diffeomorphisms. -/
theorem isLocalDiffeomorph_openGluing :
    IsLocalDiffeomorph I I m D.inl ∧ IsLocalDiffeomorph I I m D.inr := by
  have h := Manifold.isLocalDiffeomorph_chartedSpace D.isLocalHomeomorph_proj D.surjective_proj
    (hasTransitions_proj hσ hτ)
  exact ⟨fun x => (isLocalDiffeomorphAt_comp_inl_iff (f := D.proj)).2 (h (Sum.inl x)),
    fun y => (isLocalDiffeomorphAt_comp_inr_iff (f := D.proj)).2 (h (Sum.inr y))⟩

end Gluing

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The place of a model in the plane. -/
def shift (p : Cut F.crit C.nodes) : ℂ :=
  8 * ((Fintype.equivFin (Cut F.crit C.nodes) p : ℕ) : ℂ)

/-- The places are far apart. -/
theorem shift_unique {p q : Cut F.crit C.nodes} {y : ℂ} (hp : ‖y - F.shift p‖ < 4)
    (hq : ‖y - F.shift q‖ < 4) : p = q := by
  refine (Fintype.equivFin _).injective (Fin.ext ?_)
  set a := ((Fintype.equivFin (Cut F.crit C.nodes) p : ℕ) : ℤ) with ha
  set b := ((Fintype.equivFin (Cut F.crit C.nodes) q : ℕ) : ℤ) with hb
  have h : ‖((8 * (a - b) : ℤ) : ℂ)‖ < 8 := by
    have e : ((8 * (a - b) : ℤ) : ℂ) = y - F.shift q - (y - F.shift p) := by
      simp only [shift, ha, hb]
      push_cast
      ring
    rw [e]
    linarith [norm_sub_le (y - F.shift q) (y - F.shift p)]
  rw [Complex.norm_intCast] at h
  have h' : |8 * (a - b)| < 8 := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

variable (w : Param F.crit C.nodes n)

/-- The models, side by side in the plane. -/
def pieces : Opens ℂ :=
  ⟨⋃ p, (fun y => y - F.shift p) ⁻¹' pieceDom w p,
    isOpen_iUnion fun p => (isOpen_pieceDom w p).preimage (by fun_prop)⟩

variable {F w}

/-- A point of a model is in the union. -/
theorem shift_add_mem {p : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ pieceDom w p) :
    F.shift p + u ∈ F.pieces w :=
  mem_iUnion.2 ⟨p, by rwa [mem_preimage, add_sub_cancel_left]⟩

/-- A point of the union is in one model only. -/
theorem piece_unique (hw : ‖w‖ < 1 / 8) {p q : Cut F.crit C.nodes} {y : ℂ}
    (hp : y - F.shift p ∈ pieceDom w p) (hq : y - F.shift q ∈ pieceDom w q) : p = q :=
  F.shift_unique ((norm_lt_three hw hp.2).trans (by norm_num))
    ((norm_lt_three hw hq.2).trans (by norm_num))

variable (F w)

/-- A point of the union, used as a default value. -/
def somePiece (hw : ‖w‖ < 1 / 8) : F.pieces w :=
  ⟨F.shift (.inl ⟨0, F.crit_pos⟩) + 0, shift_add_mem ⟨trivial, by
    simp only [pieceRadius]
    rw [Real.sqrt_lt' two_pos]
    simpa using (Param.norm_crit_lt hw (⟨0, F.crit_pos⟩ : Fin F.crit)).trans (by norm_num)⟩⟩

open scoped Classical in
/-- The gluing map of the collars. -/
def gluingMap (hw : ‖w‖ < 1 / 8) (x : F.core) : F.pieces w :=
  if h : ∃ s, (x : C.carrier) ∈ F.collar s then
    ⟨F.shift (pieceSource w h.choose) + toPiece w h.choose (F.coord (.inl h.choose) x),
      shift_add_mem (toPiece_mem hw _ (F.mem_collar h.choose_spec).2.1
        (F.mem_collar h.choose_spec).2.2.1)⟩
  else F.somePiece w hw

/-- The part of a model that is glued. -/
def edge (p : Cut F.crit C.nodes) : Set ℂ :=
  {u | u ∈ pieceDom w p ∧ 1 < pieceRadius w p u}

/-- The part that is glued is open. -/
theorem isOpen_edge (p : Cut F.crit C.nodes) : IsOpen (F.edge w p) := by
  refine isOpen_iff_mem_nhds.2 fun u hu => inter_mem ((isOpen_pieceDom w p).mem_nhds hu.1) ?_
  have h := (continuousAt_pieceRadius (w := fun _ : ℂ => w) (b := 0) analyticAt_const
    (Eventually.of_forall fun _ _ => Iff.rfl) p hu.1.1).comp
    (f := fun v : ℂ => ((0 : ℂ), v)) (x := u) (by fun_prop)
  exact continuousAt_const.eventually_lt h hu.2

open scoped Classical in
/-- The inverse of the gluing map. -/
def gluingInv (hw : ‖w‖ < 1 / 8) (y : F.pieces w) : F.core :=
  if h : ∃ p, (y : ℂ) - F.shift p ∈ F.edge w p then
    ⟨(F.coord (.inl (fromSide w h.choose ((y : ℂ) - F.shift h.choose)))).symm
        (fromPiece w h.choose ((y : ℂ) - F.shift h.choose)), by
      obtain ⟨-, -, h₃⟩ := to_fromPiece hw h.choose_spec.1.1 h.choose_spec.2
      exact (F.symm_mem_core_iff (h₃.trans_le h.choose_spec.1.2.le)).2 fun _ =>
        h₃.symm ▸ h.choose_spec.2⟩
  else F.nonempty_core.some

/-- The gluing map in a given collar. -/
theorem gluingMap_eq (hw : ‖w‖ < 1 / 8) {x : F.core} {s : Cut F.crit C.nodes}
    (hx : (x : C.carrier) ∈ F.collar s) :
    (F.gluingMap w hw x : ℂ) =
      F.shift (pieceSource w s) + toPiece w s (F.coord (.inl s) x) := by
  have h : ∃ s, (x : C.carrier) ∈ F.collar s := ⟨s, hx⟩
  obtain rfl := F.collar_unique hx h.choose_spec
  rw [gluingMap, dif_pos h]

/-- The inverse on the glued part of a given model. -/
theorem gluingInv_eq (hw : ‖w‖ < 1 / 8) {y : F.pieces w} {p : Cut F.crit C.nodes}
    (hy : (y : ℂ) - F.shift p ∈ F.edge w p) :
    (F.gluingInv w hw y : C.carrier) =
      (F.coord (.inl (fromSide w p ((y : ℂ) - F.shift p)))).symm
        (fromPiece w p ((y : ℂ) - F.shift p)) := by
  have h : ∃ p, (y : ℂ) - F.shift p ∈ F.edge w p := ⟨p, hy⟩
  obtain rfl := piece_unique hw hy.1 h.choose_spec.1
  rw [gluingInv, dif_pos h]

/-- The collars map onto the glued parts. -/
theorem gluingMap_mem_edge (hw : ‖w‖ < 1 / 8) {x : F.core} {s : Cut F.crit C.nodes}
    (hx : (x : C.carrier) ∈ F.collar s) :
    (F.gluingMap w hw x : ℂ) - F.shift (pieceSource w s) ∈ F.edge w (pieceSource w s) := by
  obtain ⟨-, h₁, h₂, -⟩ := F.mem_collar hx
  rw [F.gluingMap_eq w hw hx, add_sub_cancel_left]
  exact ⟨toPiece_mem hw s h₁ h₂, by rwa [pieceRadius_toPiece hw s h₁]⟩

/-- The glued parts map onto the collars. -/
theorem gluingInv_mem_collar (hw : ‖w‖ < 1 / 8) {y : F.pieces w} {p : Cut F.crit C.nodes}
    (hy : (y : ℂ) - F.shift p ∈ F.edge w p) :
    (F.gluingInv w hw y : C.carrier) ∈ F.collar (fromSide w p ((y : ℂ) - F.shift p)) := by
  obtain ⟨-, -, h₃⟩ := to_fromPiece hw hy.1.1 hy.2
  rw [F.gluingInv_eq w hw hy]
  exact F.symm_mem_collar (h₃.symm ▸ hy.2) (h₃.symm ▸ hy.1.2)

/-- The gluing data of the models and the core. -/
def model (hw : ‖w‖ < 1 / 8) : Manifold.OpenGluing F.core (F.pieces w) where
  U := ⟨{x | ∃ s, (x : C.carrier) ∈ F.collar s}, by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun s => (F.isOpen_collar s).preimage continuous_subtype_val⟩
  V := ⟨{y | ∃ p, (y : ℂ) - F.shift p ∈ F.edge w p}, by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun p => (F.isOpen_edge w p).preimage (by fun_prop)⟩
  σ := F.gluingMap w hw
  τ := F.gluingInv w hw
  σ_mem x hx := by
    obtain ⟨s, hs⟩ := hx
    exact ⟨_, F.gluingMap_mem_edge w hw hs⟩
  τ_mem y hy := by
    obtain ⟨p, hp⟩ := hy
    exact ⟨_, F.gluingInv_mem_collar w hw hp⟩
  τ_σ x hx := by
    obtain ⟨s, hs⟩ := hx
    obtain ⟨-, h₁, -, h₄⟩ := F.mem_collar hs
    refine Subtype.ext ?_
    rw [F.gluingInv_eq w hw (F.gluingMap_mem_edge w hw hs), F.gluingMap_eq w hw hs,
      add_sub_cancel_left, (from_toPiece hw s h₁).1, (from_toPiece hw s h₁).2, h₄]
  σ_τ y hy := by
    obtain ⟨p, hp⟩ := hy
    obtain ⟨e₁, e₂, e₃⟩ := to_fromPiece hw hp.1.1 hp.2
    refine Subtype.ext ?_
    rw [F.gluingMap_eq w hw (F.gluingInv_mem_collar w hw hp), F.gluingInv_eq w hw hp,
      (F.coord_symm (e₃.trans_le hp.1.2.le)).2, e₁, e₂, add_sub_cancel]
  continuousOn_σ := by
    rintro x ⟨s, hs⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    obtain ⟨h₀, h₁, -, -⟩ := F.mem_collar hs
    have hφ : ContinuousAt (fun u : ℂ => F.shift (pieceSource w s) + toPiece w s u)
        (F.coord (.inl s) x) :=
      continuousAt_const.add ((analyticAt_toPiece (w := fun _ : ℂ => w) (b := 0) analyticAt_const
        hw (Eventually.of_forall fun _ _ => Iff.rfl) s h₁).comp₂ analyticAt_const
          analyticAt_id).continuousAt
    refine (hφ.comp (f := fun x : F.core => F.coord (.inl s) x) (x := x)
      (((F.coord (.inl s)).continuousAt h₀).comp continuous_subtype_val.continuousAt)).congr ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((F.isOpen_collar s).mem_nhds hs)] with x' hx'
    exact (F.gluingMap_eq w hw hx').symm
  continuousOn_τ := by
    rintro y ⟨p, hp⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    obtain ⟨-, -, e₃⟩ := to_fromPiece hw hp.1.1 hp.2
    have hn : ∀ᶠ _b in 𝓝 (0 : ℂ), SameNodes w w := Eventually.of_forall fun _ _ => Iff.rfl
    have hside : ∀ᶠ u in 𝓝 ((y : ℂ) - F.shift p),
        fromSide w p u = fromSide w p ((y : ℂ) - F.shift p) :=
      (Continuous.prodMk_right (0 : ℂ)).continuousAt.eventually
        (eventually_fromSide_eq (w := fun _ : ℂ => w) (b := 0) analyticAt_const hw hn p
          hp.1.1 hp.2)
    have hφ : ContinuousAt (fromPiece w p) ((y : ℂ) - F.shift p) :=
      ((analyticAt_fromPiece (w := fun _ : ℂ => w) (b := 0) analyticAt_const hw hn p
        hp.1.1 hp.2).comp₂ analyticAt_const analyticAt_id).continuousAt
    have hsub : ContinuousAt (fun y : F.pieces w => (y : ℂ) - F.shift p) y := by fun_prop
    refine (ContinuousAt.comp (f := fun y : F.pieces w => (y : ℂ) - F.shift p)
      (((F.coord (.inl (fromSide w p ((y : ℂ) - F.shift p)))).continuousAt_symm
        (F.closedBall_subset _ (mem_closedBall_zero_iff.2 (e₃.trans_le hp.1.2.le)))).comp hφ)
      hsub).congr ?_
    filter_upwards [hsub.preimage_mem_nhds ((F.isOpen_edge w p).mem_nhds hp),
      hsub.eventually hside] with y' hy' hs'
    simp only [comp_apply]
    rw [F.gluingInv_eq w hw hy', hs']

/-- The normalisation of the model curve. -/
abbrev Carrier (hw : ‖w‖ < 1 / 8) : Type :=
  (F.model w hw).Space

/-- The core in the glued surface. -/
def ofCore (hw : ‖w‖ < 1 / 8) (x : F.core) : F.Carrier w hw :=
  (F.model w hw).inl x

/-- The models in the glued surface. -/
def ofPiece (hw : ‖w‖ < 1 / 8) (y : F.pieces w) : F.Carrier w hw :=
  (F.model w hw).inr y

/-- A point of the core is a point of a model exactly when it is glued to it. -/
theorem ofCore_eq_ofPiece (hw : ‖w‖ < 1 / 8) {x : F.core} {y : F.pieces w} :
    F.ofCore w hw x = F.ofPiece w hw y ↔
      (∃ s, (x : C.carrier) ∈ F.collar s) ∧ F.gluingMap w hw x = y :=
  (F.model w hw).inl_eq_inr_iff

/-- The gluing map and its inverse are analytic. -/
theorem contMDiffAt_gluing (hw : ‖w‖ < 1 / 8) :
    (∀ x ∈ (F.model w hw).U, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (F.model w hw).σ x) ∧
      ∀ y ∈ (F.model w hw).V, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (F.model w hw).τ y := by
  have hn : ∀ᶠ _b in 𝓝 (0 : ℂ), SameNodes w w := Eventually.of_forall fun _ _ => Iff.rfl
  constructor
  · rintro x ⟨s, hs⟩
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (F.gluingMap w hw) x
    rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    obtain ⟨h₀, h₁, -, -⟩ := F.mem_collar hs
    have hφ : AnalyticAt ℂ (fun u : ℂ => F.shift (pieceSource w s) + toPiece w s u)
        (F.coord (.inl s) x) :=
      analyticAt_const.add ((analyticAt_toPiece (w := fun _ : ℂ => w) (b := 0) analyticAt_const
        hw hn s h₁).comp₂ analyticAt_const analyticAt_id)
    refine ((hφ.contDiffAt.contMDiffAt.comp (x : C.carrier)
      ((F.contMDiffOn_coord _).contMDiffAt ((F.coord _).open_source.mem_nhds h₀))).comp x
        contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((F.isOpen_collar s).mem_nhds hs)] with x' hx'
    exact F.gluingMap_eq w hw hx'
  · rintro y ⟨p, hp⟩
    obtain ⟨-, -, e₃⟩ := to_fromPiece hw hp.1.1 hp.2
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (F.gluingInv w hw) y
    have hside : ∀ᶠ u in 𝓝 ((y : ℂ) - F.shift p),
        fromSide w p u = fromSide w p ((y : ℂ) - F.shift p) :=
      (Continuous.prodMk_right (0 : ℂ)).continuousAt.eventually
        (eventually_fromSide_eq (w := fun _ : ℂ => w) (b := 0) analyticAt_const hw hn p
          hp.1.1 hp.2)
    have hφ : AnalyticAt ℂ (fromPiece w p) ((y : ℂ) - F.shift p) :=
      (analyticAt_fromPiece (w := fun _ : ℂ => w) (b := 0) analyticAt_const hw hn p
        hp.1.1 hp.2).comp₂ analyticAt_const analyticAt_id
    rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    have hsub : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y : F.pieces w => (y : ℂ) - F.shift p) y :=
      (contDiffAt_id.sub contDiffAt_const).contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt
    refine ((((F.contMDiffOn_coord_symm
      (.inl (fromSide w p ((y : ℂ) - F.shift p)))).contMDiffAt ((F.coord _).open_target.mem_nhds
      (F.closedBall_subset _ (mem_closedBall_zero_iff.2 (e₃.trans_le hp.1.2.le))))).comp _
        hφ.contDiffAt.contMDiffAt).comp y hsub).congr_of_eventuallyEq ?_
    filter_upwards [hsub.continuousAt.preimage_mem_nhds ((F.isOpen_edge w p).mem_nhds hp),
      hsub.continuousAt.eventually hside] with y' hy' hs'
    simp only [comp_apply]
    rw [F.gluingInv_eq w hw hy', hs']

/-- The glued surface is Hausdorff. -/
theorem t2Space_carrier (hw : ‖w‖ < 1 / 8) : T2Space (F.Carrier w hw) := by
  refine (F.model w hw).t2Space fun x y hx hy => ?_
  have hA : IsOpen {x : F.core | ∀ s : Cut F.crit C.nodes,
      (x : C.carrier) ∉ (F.coord (.inl s)).symm '' closedBall 0 (3 / 2)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun s =>
      ((F.isCompact_closedDisc _ (by norm_num)).isClosed.isOpen_compl).preimage
        continuous_subtype_val
  have hB : IsOpen {y : F.pieces w | ∀ p, (y : ℂ) - F.shift p ∈ pieceDom w p →
      pieceRadius w p ((y : ℂ) - F.shift p) < 3 / 2} := by
    refine isOpen_iff_mem_nhds.2 fun y' hy' => ?_
    obtain ⟨p, hp⟩ := mem_iUnion.1 y'.2
    have hc : ContinuousAt (fun y : F.pieces w => ((0 : ℂ), (y : ℂ) - F.shift p)) y' := by fun_prop
    have h := (continuousAt_pieceRadius (w := fun _ : ℂ => w) (b := 0) analyticAt_const
      (Eventually.of_forall fun _ _ => Iff.rfl) p hp.1).comp
      (f := fun y : F.pieces w => ((0 : ℂ), (y : ℂ) - F.shift p)) (x := y') hc
    filter_upwards [h.eventually_lt continuousAt_const (hy' p hp),
      (((isOpen_pieceDom w p).preimage (by fun_prop : Continuous fun y : F.pieces w =>
        (y : ℂ) - F.shift p)).mem_nhds hp)] with y'' h₁ h₂ q hq
    obtain rfl := piece_unique hw h₂ hq
    exact h₁
  refine ⟨_, _, hA, hB, ?_, ?_, ?_⟩
  · rintro s ⟨z, hz, he⟩
    rw [mem_closedBall_zero_iff] at hz
    have hlt : ‖z‖ < 2 := hz.trans_lt (by norm_num)
    have h1 : 1 < ‖z‖ := (F.symm_mem_core_iff hlt.le).1 (he ▸ x.2) rfl
    exact hx ⟨s, he ▸ F.symm_mem_collar h1 hlt⟩
  · intro p hp
    by_contra h
    exact hy ⟨p, hp, by linarith [not_lt.1 h]⟩
  · rintro x' hx' ⟨s, hs⟩ hσ
    obtain ⟨h₀, h₁, h₂, h₄⟩ := F.mem_collar hs
    have hlt := hσ _ (F.gluingMap_mem_edge w hw hs).1
    change pieceRadius w _ ((F.gluingMap w hw x' : ℂ) - _) < _ at hlt
    rw [F.gluingMap_eq w hw hs, add_sub_cancel_left, pieceRadius_toPiece hw s h₁] at hlt
    exact hx' s ⟨_, mem_closedBall_zero_iff.2 hlt.le, h₄⟩

/-- The glued surface is compact. -/
theorem compactSpace_carrier (hw : ‖w‖ < 1 / 8) : CompactSpace (F.Carrier w hw) := by
  have := C.compactSpace
  set K₁ : Set C.carrier := {x | ∀ s : Cut F.crit C.nodes,
    x ∉ (F.coord (.inl s)).symm '' ball 0 (3 / 2)}
  have hK₁ : IsClosed K₁ := by
    simp only [K₁, ofPred_forall]
    exact isClosed_iInter fun s => (F.isOpen_image_symm _ isOpen_ball
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).isClosed_compl
  have hsub₁ : K₁ ⊆ F.core := by
    intro x hx hx'
    obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 hx'
    exact hx s ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)), rfl⟩
  set K₂ : Set ℂ := ⋃ p : Cut F.crit C.nodes, (fun u => F.shift p + u) ''
    {u | u ∈ pieceRoom w p ∧ pieceRadius w p u ≤ 3 / 2}
  have hK₂ : IsCompact K₂ :=
    isCompact_iUnion fun p => (isCompact_pieceRoom_le hw p).image (by fun_prop)
  have hsub₂ : K₂ ⊆ F.pieces w := iUnion_subset fun p => by
    rintro _ ⟨u, hu, rfl⟩
    exact shift_add_mem ⟨hu.1, hu.2.trans_lt (by norm_num)⟩
  refine (F.model w hw).compactSpace (K₁ := Subtype.val ⁻¹' K₁) (K₂ := Subtype.val ⁻¹' K₂)
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK₁.isCompact (by simpa using hsub₁))
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK₂ (by simpa using hsub₂)) ?_ ?_
  · intro x
    rw [or_iff_not_imp_left]
    intro hx
    obtain ⟨s, z, hz, he⟩ : ∃ s : Cut F.crit C.nodes,
        (x : C.carrier) ∈ (F.coord (.inl s)).symm '' ball 0 (3 / 2) := by
      by_contra h
      exact hx (not_exists.1 h)
    rw [mem_ball_zero_iff] at hz
    have h1 : 1 < ‖z‖ := (F.symm_mem_core_iff (hz.le.trans (by norm_num))).1 (he ▸ x.2) rfl
    have hs : (x : C.carrier) ∈ F.collar s :=
      he ▸ F.symm_mem_collar h1 (hz.trans (by norm_num))
    refine ⟨⟨s, hs⟩, mem_iUnion.2 ⟨pieceSource w s, _, ⟨(F.gluingMap_mem_edge w hw hs).1.1, ?_⟩,
      add_sub_cancel _ _⟩⟩
    rw [F.gluingMap_eq w hw hs, add_sub_cancel_left, ← he,
      (F.coord_symm (hz.le.trans (by norm_num))).2, pieceRadius_toPiece hw s h1]
    exact hz.le
  · intro y
    rw [or_iff_not_imp_left]
    intro hy
    obtain ⟨p, hp⟩ := mem_iUnion.1 y.2
    have hlt : 3 / 2 < pieceRadius w p ((y : ℂ) - F.shift p) := by
      by_contra h
      exact hy (mem_iUnion.2 ⟨p, _, ⟨hp.1, not_lt.1 h⟩, add_sub_cancel _ _⟩)
    have he : (y : ℂ) - F.shift p ∈ F.edge w p := ⟨hp, by linarith⟩
    refine ⟨⟨p, he⟩, fun s => ?_⟩
    obtain ⟨-, -, e₃⟩ := to_fromPiece hw hp.1 he.2
    change (F.gluingInv w hw y : C.carrier) ∉ _
    rw [F.gluingInv_eq w hw he]
    rintro ⟨z, hz, hzs⟩
    rw [mem_ball_zero_iff] at hz
    obtain ⟨-, rfl⟩ :=
      F.eq_of_symm_eq (hz.le.trans (by norm_num)) (e₃.trans_le hp.2.le) hzs
    linarith

/-- The glued surface is a Riemann surface. -/
theorem riemannSurface_carrier (hw : ‖w‖ < 1 / 8) : RiemannSurface (F.Carrier w hw) :=
  { toIsManifold := isManifold_openGluing (F.contMDiffAt_gluing w hw).1
      (F.contMDiffAt_gluing w hw).2
    toT2Space := F.t2Space_carrier w hw }

/-- Core and models are open in the glued surface, holomorphically. -/
theorem isLocalDiffeomorph_ofCore_ofPiece (hw : ‖w‖ < 1 / 8) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (F.ofCore w hw) ∧
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (F.ofPiece w hw) :=
  isLocalDiffeomorph_openGluing (F.contMDiffAt_gluing w hw).1 (F.contMDiffAt_gluing w hw).2

end CoverDiscs

end StableMappingClass.Moduli
