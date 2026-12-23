import Canon.Lemmas.FurtherTheory.StolzTeichner.FibreComponents
import Canon.Lemmas.Supergeometry.GermMaps
import Canon.Lemmas.Supergeometry.Line.OddSign
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic

/-!
# The spin double cover of a family of super Euclidean lines

The odd coordinates of the charts of a family of super Euclidean lines are determined, near each
point and up to functions of the parameters, up to sign.  The choices of the sign form a double
cover, on which isometries act.

## Main definitions

* `Supermanifold.LineFamily.Spin Y A`: the spin double cover of the part `A` of the family `Y`, with
  the exchange `-` of its sheets.
* `Supermanifold.LineFamily.Spin.map`: the map of the double covers that belongs to the germ of an
  isometry.

## Main results

* `Supermanifold.LineFamily.Spin.isCoveringMap_point`, `point_eq_iff`: it is a double cover.
* `Supermanifold.LineFamily.Spin.map_flip`: the flip exchanges the sheets.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace FurtherTheory

/-- The fibres of the composite with a local homeomorphism are connected locally if those of the map
are. -/
theorem IsFibrewiseConnected.comp_isLocalHomeomorph {X X' S : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace S] {p : X → S} {e : X' → X}
    (h : IsFibrewiseConnected p) (he : IsLocalHomeomorph e) : IsFibrewiseConnected (p ∘ e) := by
  intro x N hN
  obtain ⟨φ, hx, rfl⟩ := he x
  have hx' := φ.map_source hx
  obtain ⟨W, hW, hWN, hc⟩ := h (φ x) (φ.target ∩ φ.symm ⁻¹' N)
    (inter_mem (φ.open_target.mem_nhds hx') (φ.continuousAt_symm hx' (by rwa [φ.left_inv hx])))
  refine ⟨φ.symm '' W, ?_, image_subset_iff.2 fun y hy => (hWN hy).2, hc.mono fun t ht => ?_⟩
  · have := φ.symm.image_mem_nhds hx' hW
    rwa [φ.left_inv hx] at this
  · have e : φ.symm '' W ∩ (p ∘ φ) ⁻¹' {t} = φ.symm '' (W ∩ p ⁻¹' {t}) := by
      rw [← image_inter_preimage]
      exact congrArg _ (ext fun y => and_congr_right fun hy =>
        (congrArg (p · = t) (φ.right_inv (hWN hy).1)).to_iff)
    exact e ▸ ht.image _ (φ.continuousOn_symm.mono fun y hy => (hWN hy.1).1)

end FurtherTheory

namespace Supermanifold.LineFamily

variable {S S' S'' : Supermanifold.{0}} {Y'' : LineFamily S''} {Y' : LineFamily S'}
  {Y : LineFamily S} {A'' : Set Y''.total.space} {A' : Set Y'.total.space} {A : Set Y.total.space}
  {f : Hom S' S} {φ : Germ A' A}

/-- The coordinates of the spin double cover: over the domain of a chart it has the sheets `1` and
`-1`, which a change of the chart exchanges where it changes the sign of the odd coordinate. -/
def spinCore (Y : LineFamily S) (A : Set Y.total.space) : FiberBundleCore Y.atlas A ℤˣ where
  baseSet c := {y | y.1 ∈ c.1.domain}
  isOpen_baseSet c := c.1.domain.2.preimage continuous_subtype_val
  indexAt y := ⟨_, (Y.exists_chart y.1).choose_spec.1⟩
  mem_baseSet_at y := (Y.exists_chart y.1).choose_spec.2
  coordChange c d y ε := germSign (.id S) (Germ.id A) c.1 d.1 y * ε
  coordChange_self c y hy ε :=
    (congrArg (· * ε) ((hasSign_id hy).germSign_eq c.2)).trans (one_mul ε)
  continuousOn_coordChange c d := fun ⟨y, ε⟩ hy => by
    have h : ContinuousAt (fun z : A × ℤˣ => germSign (.id S) (Germ.id A) c.1 d.1 y * z.2) (y, ε) :=
      by fun_prop
    refine (h.congr ?_).continuousWithinAt
    filter_upwards [continuousAt_fst.eventually ((isIsometricGerm_id Y A).eventually_germSign
      c.2 d.2 hy.1.1 hy.1.2)] with z hz
    exact congrArg (· * z.2) hz.symm
  coordChange_comp c d e y hy ε := (mul_assoc _ _ _).symm.trans (congrArg (· * ε)
    ((isIsometricGerm_id Y A).germSign_id_mul c.2 d.2 e.2 hy.1.1 hy.1.2 hy.2))

/-- The spin double cover of the part `A` of a family of super Euclidean lines: a point of it is a
point of `A` with one of the two odd coordinates `±θ` near this point. -/
def Spin (Y : LineFamily S) (A : Set Y.total.space) : Type :=
  (spinCore Y A).TotalSpace

namespace Spin

instance : TopologicalSpace (Y.Spin A) :=
  inferInstanceAs (TopologicalSpace (spinCore Y A).TotalSpace)

/-- The point below. -/
def point (a : Y.Spin A) : A :=
  (spinCore Y A).proj a

/-- The sheet of a point over the domain of a chart. -/
def sheet (c : Y.atlas) (a : Y.Spin A) : ℤˣ :=
  ((spinCore Y A).localTriv c a).2

theorem isCoveringMap_point : IsCoveringMap (point : Y.Spin A → A) :=
  FiberBundle.isCoveringMap (F := ℤˣ) (E := (spinCore Y A).Fiber)

theorem continuous_point : Continuous (point : Y.Spin A → A) :=
  isCoveringMap_point.continuous

theorem surjective_point : Function.Surjective (point : Y.Spin A → A) := fun y =>
  ⟨⟨y, (1 : ℤˣ)⟩, rfl⟩

theorem exists_chart (a : Y.Spin A) : ∃ c : Y.atlas, a.point.1 ∈ c.1.domain :=
  let ⟨c, hc, h⟩ := Y.exists_chart a.point.1
  ⟨⟨c, hc⟩, h⟩

theorem ext_sheet {a b : Y.Spin A} (c : Y.atlas) (h : a.point = b.point)
    (h' : a.sheet c = b.sheet c) : a = b := by
  obtain ⟨y, ε⟩ := a
  obtain ⟨y', ε'⟩ := b
  obtain rfl : y = y' := h
  exact congrArg (Bundle.TotalSpace.mk y) (mul_left_cancel (G := ℤˣ) h')

theorem continuousAt_iff {X : Type*} [TopologicalSpace X] {g : X → Y.Spin A} {x : X} (c : Y.atlas)
    (h : (g x).point.1 ∈ c.1.domain) :
    ContinuousAt g x ↔ ContinuousAt (point ∘ g) x ∧ ContinuousAt (sheet c ∘ g) x :=
  ((spinCore Y A).localTriv c).tendsto_nhds_iff h

theorem continuousAt_sheet {c : Y.atlas} {a : Y.Spin A} (h : a.point.1 ∈ c.1.domain) :
    ContinuousAt (sheet c) a :=
  ((continuousAt_iff (g := id) c h).1 continuousAt_id).2

instance : T2Space (Y.Spin A) where
  t2 a b hab := by
    by_cases h : a.point = b.point
    · exact isCoveringMap_point.isSeparatedMap a b h hab
    · obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation h
      exact ⟨_, _, hU.preimage continuous_point, hV.preimage continuous_point, ha, hb,
        hd.preimage _⟩

/-- The exchange of the sheets. -/
instance : InvolutiveNeg (Y.Spin A) where
  neg a := ⟨a.1, Neg.neg (α := ℤˣ) a.2⟩
  neg_neg a := congrArg (Bundle.TotalSpace.mk a.1) (neg_neg (G := ℤˣ) a.2)

theorem point_neg (a : Y.Spin A) : (-a).point = a.point := rfl

theorem sheet_neg (c : Y.atlas) (a : Y.Spin A) : (-a).sheet c = -a.sheet c :=
  mul_neg (α := ℤˣ) _ _

instance : ContinuousNeg (Y.Spin A) where
  continuous_neg := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨c, h⟩ := a.exists_chart
    refine (continuousAt_iff c h).2 ⟨continuous_point.continuousAt, ?_⟩
    exact (continuousAt_sheet h).neg.congr (.of_forall fun b => (sheet_neg c b).symm)

theorem neg_ne_self (a : Y.Spin A) : -a ≠ a := fun h => by
  obtain ⟨c, -⟩ := a.exists_chart
  exact neg_units_ne_self _ ((sheet_neg c a).symm.trans (congrArg (sheet c) h))

theorem point_eq_iff {a b : Y.Spin A} : a.point = b.point ↔ a = b ∨ a = -b := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨c, -⟩ := a.exists_chart
    have key : ∀ x y : ℤˣ, x = y ∨ x = -y := by decide
    exact (key (a.sheet c) (b.sheet c)).imp (ext_sheet c h) fun e =>
      ext_sheet c h (e.trans (sheet_neg c b).symm)
  · rintro (rfl | rfl)
    exacts [rfl, b.point_neg]

theorem isProperMap_point : IsProperMap (point : Y.Spin A → A) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_point, fun C hC => ?_,
    fun y => ?_⟩
  · have h : (point '' C)ᶜ = point '' (Cᶜ ∩ Neg.neg ⁻¹' Cᶜ) := by
      ext y
      obtain ⟨a, rfl⟩ := surjective_point y
      refine ⟨fun h => ⟨a, ⟨fun ha => h ⟨a, ha, rfl⟩, fun ha => h ⟨-a, ha, rfl⟩⟩, rfl⟩, ?_⟩
      rintro ⟨b, ⟨hb, hb'⟩, e⟩ ⟨a', ha', e'⟩
      rcases point_eq_iff.1 (e'.trans e.symm) with rfl | rfl
      exacts [hb ha', hb' ha']
    rw [← isOpen_compl_iff, h]
    exact isCoveringMap_point.isOpenMap _
      (hC.isOpen_compl.inter (hC.isOpen_compl.preimage continuous_neg))
  · obtain ⟨a, rfl⟩ := surjective_point y
    exact ((finite_singleton (-a)).insert a).isCompact.of_isClosed_subset
      (isClosed_singleton.preimage continuous_point) fun b hb => point_eq_iff.1 hb

theorem isProperMap_proj (h : IsProperMap fun y : A => Y.proj y) :
    IsProperMap fun a : Y.Spin A => Y.proj a.point :=
  h.comp isProperMap_point

theorem isFibrewiseConnected (h : FurtherTheory.IsFibrewiseConnected fun y : A => Y.proj y) :
    FurtherTheory.IsFibrewiseConnected fun a : Y.Spin A => Y.proj a.point :=
  h.comp_isLocalHomeomorph isCoveringMap_point.isLocalHomeomorph

/-- The map of the double covers that belongs to the germ of an isometry. -/
def map (_ : IsIsometricGerm f Y' Y φ) (a : Y'.Spin A') : Y.Spin A :=
  ⟨φ.toFun a.point, Mul.mul (α := ℤˣ) (germSign f φ ((spinCore Y' A').indexAt a.point).1
    ((spinCore Y A).indexAt (φ.toFun a.point)).1 a.point) a.2⟩

theorem point_map (hφ : IsIsometricGerm f Y' Y φ) (a : Y'.Spin A') :
    (map hφ a).point = φ.toFun a.point := rfl

theorem sheet_map (hφ : IsIsometricGerm f Y' Y φ) {a : Y'.Spin A'} {c' : Y'.atlas} {c : Y.atlas}
    (hc' : a.point.1 ∈ c'.1.domain) (hc : (φ.toFun a.point).1 ∈ c.1.domain) :
    (map hφ a).sheet c = germSign f φ c'.1 c.1 a.point * a.sheet c' := by
  have h' := (spinCore Y' A').mem_baseSet_at a.point
  have h := (spinCore Y A).mem_baseSet_at (φ.toFun a.point)
  refine (mul_assoc (G := ℤˣ) _ _ _).symm.trans (Eq.trans ?_ (mul_assoc (G := ℤˣ) _ _ _))
  refine congrArg (HMul.hMul (α := ℤˣ) (β := ℤˣ) · a.2) ?_
  exact (hφ.germSign_id_mul (Subtype.prop _) (Subtype.prop _) c.2 h' h hc).trans
    (hφ.germSign_mul_id (Subtype.prop _) c.2 c'.2 h' hc' hc).symm

theorem continuous_map (hφ : IsIsometricGerm f Y' Y φ) : Continuous (map hφ) :=
  continuous_iff_continuousAt.2 fun a => by
    obtain ⟨c', hc'⟩ := a.exists_chart
    obtain ⟨c, hc⟩ := (map hφ a).exists_chart
    have h := φ.continuous_toFun.comp continuous_point
    refine (continuousAt_iff c hc).2 ⟨h.continuousAt, ?_⟩
    refine ((continuousAt_sheet hc').const_mul (germSign f φ c'.1 c.1 a.point)).congr ?_
    filter_upwards [((c'.1.domain.2.preimage continuous_subtype_val).preimage
      continuous_point).mem_nhds hc', ((c.1.domain.2.preimage continuous_subtype_val).preimage
        h).mem_nhds hc, continuous_point.continuousAt.eventually
          (hφ.eventually_germSign c'.2 c.2 hc' hc)] with b hb' hb e
    exact (congrArg (· * b.sheet c') e).symm.trans (sheet_map hφ hb' hb).symm

theorem map_neg (hφ : IsIsometricGerm f Y' Y φ) (a : Y'.Spin A') : map hφ (-a) = -map hφ a := by
  obtain ⟨c', hc'⟩ := a.exists_chart
  obtain ⟨c, hc⟩ := (map hφ a).exists_chart
  refine ext_sheet c rfl ?_
  rw [sheet_neg, sheet_map hφ hc' hc, sheet_map hφ (a := -a) hc' hc, sheet_neg]
  exact mul_neg _ _

theorem map_map {f' : Hom S'' S'} {ψ : Germ A'' A'} (hφ : IsIsometricGerm f Y' Y φ)
    (hψ : IsIsometricGerm f' Y'' Y' ψ) (a : Y''.Spin A'') :
    map hφ (map hψ a) = map (hφ.comp hψ) a := by
  obtain ⟨c'', hc''⟩ := a.exists_chart
  obtain ⟨c', hc'⟩ := (map hψ a).exists_chart
  obtain ⟨c, hc⟩ := (map hφ (map hψ a)).exists_chart
  have e := φ.toFun_comp ψ a.point
  refine ext_sheet c e.symm ?_
  rw [sheet_map hφ hc' hc, sheet_map hψ hc'' hc',
    sheet_map (hφ.comp hψ) hc'' ((congrArg (fun y => y.1 ∈ c.1.domain) e).mpr hc),
    hφ.germSign_comp hψ c''.2 c'.2 c.2 hc'' hc' hc, mul_assoc]
  rfl

theorem map_id (h : IsIsometricGerm (.id S) Y Y (Germ.id A)) (a : Y.Spin A) : map h a = a := by
  obtain ⟨c, hc⟩ := a.exists_chart
  refine ext_sheet c rfl ((sheet_map h hc hc).trans ?_)
  rw [(hasSign_id hc).germSign_eq c.2, one_mul]

/-- The flip exchanges the sheets. -/
theorem map_flip (h : IsIsometricGerm (parityHom S) Y Y (Germ.flip A)) (a : Y.Spin A) :
    map h a = -a := by
  obtain ⟨c, hc⟩ := a.exists_chart
  refine ext_sheet c rfl ((sheet_map h hc hc).trans ?_)
  rw [(hasSign_flip hc).germSign_eq c.2, sheet_neg, neg_one_mul]

theorem injective_map (hφ : IsIsometricGerm f Y' Y φ) (h : Function.Injective φ.toFun) :
    Function.Injective (map hφ) := fun a b e => by
  refine (point_eq_iff.1 (h (congrArg point e))).resolve_right ?_
  rintro rfl
  exact neg_ne_self _ ((map_neg hφ b).symm.trans e)

theorem exists_map_eq (hφ : IsIsometricGerm f Y' Y φ) {y : A'} {a : Y.Spin A}
    (h : a.point = φ.toFun y) : ∃ b, b.point = y ∧ map hφ b = a := by
  obtain ⟨b, rfl⟩ := surjective_point y
  rcases point_eq_iff.1 (h.trans (point_map hφ b).symm) with rfl | rfl
  exacts [⟨b, rfl, rfl⟩, ⟨-b, rfl, map_neg hφ b⟩]

theorem isProperMap_map (hφ : IsIsometricGerm f Y' Y φ) (h : IsProperMap φ.toFun) :
    IsProperMap (map hφ) :=
  isProperMap_of_comp_of_t2 (continuous_map hφ) continuous_point (h.comp isProperMap_point)

end Spin

end Supermanifold.LineFamily

end
