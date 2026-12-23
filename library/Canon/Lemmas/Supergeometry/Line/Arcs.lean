import Canon.Lemmas.Supergeometry.Line.CircleMaps
import Canon.Lemmas.Supergeometry.Line.ClosedFamily
import Canon.Lemmas.Supergeometry.Line.Spin
import Canon.Lemmas.Supergeometry.Line.Translations
import Canon.Lemmas.Supergeometry.Line.ZeroTime
import Canon.Lemmas.Supergeometry.Sum
import Mathlib.Topology.LocalAtTarget

/-!
# Circles cut into two arcs

The circles of length `ℓ` over `S` are glued from two arcs, bordisms from the empty object to the
points of time `0` and `ℓ / 2` and from there to the empty object.

## Main definitions

* `Supermanifold.LineFamily.GlobalCoords.ZeroTime c`: an odd line of time zero in `S × ℝ^{1|1}`,
  and `Supermanifold.LineFamily.GlobalCoords.zeroTime q W`, that over a superdomain.
* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.cutCircle`: the circles as an object, whose core
  consists of two points.
* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.firstArc`,
  `Supermanifold.LineFamily.GlobalCoords.ZeroTime.secondArc`: the arcs.

## Main results

* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.exists_isGluing`: the circles are glued from them.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

section

variable {L M N S : Supermanifold.{u}}

theorem isEmbedding_incl (M : Supermanifold.{u}) (U : Opens M.space) : (M.incl U).IsEmbedding :=
  ⟨IsEmbedding.subtypeVal, fun V b x hx => ⟨subImage V, fun y hy => by
    obtain ⟨z, hz, e⟩ := hy
    exact Subtype.ext e ▸ hz, b, ⟨x, hx, rfl⟩, rfl⟩⟩

theorem Hom.IsEmbedding.of_comp {g : Hom M N} {k : Hom L M} (h : (g.comp k).IsEmbedding) :
    k.IsEmbedding := by
  refine ⟨h.1.of_comp k.toContinuousMap.continuous g.toContinuousMap.continuous, fun V b x hx => ?_⟩
  obtain ⟨W, hW, a, hxW, ha⟩ := h.2 V b x hx
  exact ⟨Opens.comap g.toContinuousMap W, hW, g.pullback W a, hxW, ha⟩

/-- An embedding remains one after composition with a morphism that identifies a neighbourhood of
its image with an open set. -/
theorem Hom.IsOpenEmbeddingOn.isEmbedding_comp {f : Hom M N} {U : Opens M.space}
    (h : f.IsOpenEmbeddingOn U) {i : Hom L M} (hi : i.IsEmbedding) (hU : ∀ t, i t ∈ U) :
    (f.comp i).IsEmbedding := by
  obtain ⟨σ, hσ, e⟩ := h.exists_section
  let k : Hom L (N.sub ⟨f '' U, h.isOpen_image⟩) := (f.comp i).lift fun t => ⟨i t, hU t, rfl⟩
  have hk : (N.incl _).comp k = f.comp i := incl_comp_lift _ _
  have hσk : σ.comp k = i :=
    h.hom_ext (fun t => hσ _) hU ((congrArg (Hom.comp · k) e).trans hk)
  have hk' : k.IsEmbedding := .of_comp (g := σ) (hσk ▸ hi)
  exact hk ▸ (isEmbedding_incl N _).comp hk'

/-- A chart composed with an isomorphism over the parameters. -/
theorem LineChart.IsOpenEmbedding.pullback_iso {p : Hom M S} {p' : Hom N S} {c : LineChart M}
    (hc : c.IsOpenEmbedding p) {φ : Hom N M} {ψ : Hom M N} (h : φ.comp ψ = .id M)
    (h' : ψ.comp φ = .id N) (hp : p.comp φ = p') : (c.pullback φ).IsOpenEmbedding p' := by
  have hφ (x) : φ (ψ x) = x := congrArg (fun k : Hom M M => k x) h
  have hψ (x) : ψ (φ x) = x := congrArg (fun k : Hom N N => k x) h'
  let e : N.space ≃ₜ M.space :=
    { toFun := φ
      invFun := ψ
      left_inv := hψ
      right_inv := hφ
      continuous_toFun := φ.toContinuousMap.continuous
      continuous_invFun := ψ.toContinuousMap.continuous }
  have hpos (y : (c.pullback φ).domain) :
      (c.pullback φ).position p' y = c.position p ⟨φ y, y.2⟩ :=
    Prod.ext (congrArg (fun k : Hom N S => k y.1) hp).symm (evalAt_pullback φ c.coords.time y)
  have he : Topology.IsOpenEmbedding fun y : (c.pullback φ).domain => (⟨φ y, y.2⟩ : c.domain) :=
    e.isOpenEmbedding.restrictPreimage (c.domain : Set M.space)
  refine ⟨(congrArg Topology.IsOpenEmbedding (funext hpos)).mpr (hc.1.comp he), fun T f m hm => ?_⟩
  have key {k k' : Hom T M} (hk : k = k')
      (hk' : (c.pullback k').coords = m.map (T.restrict le_top)) :
      (c.pullback k).coords = m.map (T.restrict le_top) := by
    subst hk
    exact hk'
  obtain ⟨g, ⟨hg, hpg, hgm⟩, hu⟩ := hc.2 T f m fun t => by
    obtain ⟨y, hy⟩ := hm t
    exact ⟨_, (hpos y).symm.trans hy⟩
  have hg' : φ.comp (ψ.comp g) = g := congrArg (Hom.comp · g) h
  refine ⟨ψ.comp g, ⟨fun t => (congrArg (· ∈ c.domain) (hφ (g t))).mpr (hg t), ?_, key hg' hgm⟩,
    fun k ⟨hk, hpk, hkm⟩ => ?_⟩
  · exact (congrArg (Hom.comp · (ψ.comp g)) hp.symm).trans ((congrArg p.comp hg').trans hpg)
  · have e₁ := hu (φ.comp k) ⟨hk, (congrArg (Hom.comp · k) hp).trans hpk, hkm⟩
    exact (congrArg (Hom.comp · k) h').symm.trans (congrArg ψ.comp e₁)

end

namespace LineFamily.GlobalCoords

variable {S : Supermanifold.{0}} {Y : LineFamily S} (c : GlobalCoords Y)

theorem continuous_time : Continuous c.time :=
  continuous_snd.comp c.homeomorph.continuous

theorem isOpenMap_time : IsOpenMap c.time :=
  isOpenMap_snd.comp c.homeomorph.isOpenMap

/-- The translation of the time by `a`. -/
def translate (a : ℝ) : Hom Y.total Y.total :=
  c.move c (.id S) (constantIsometry _ (.ofAdd a, 1))

theorem translate_comp_translate (a b : ℝ) :
    (c.translate a).comp (c.translate b) = c.translate (a + b) := by
  refine (c.move_comp_move c c _ _ _ _).trans (congrArg (c.move c (.id S)) ?_)
  rw [constantIsometry_map, ← map_mul]
  rfl

theorem translate_zero : c.translate 0 = .id Y.total :=
  (congrArg (c.move c (.id S)) (map_one (constantIsometry _))).trans c.move_one

theorem time_constantIsometry (x : Multiplicative ℝ × ℤˣ) (y : Y.total.space) :
    c.time (c.move c (.id S) (constantIsometry _ x) y) = x.1.toAdd + c.time y :=
  (c.time_move c _ _ y).trans (congrArg (· + _) ((S.evalAt _).commutes _))

theorem time_translate (a : ℝ) (y : Y.total.space) : c.time (c.translate a y) = a + c.time y :=
  c.time_constantIsometry _ y

theorem proj_translate (a : ℝ) (y : Y.total.space) : Y.proj (c.translate a y) = Y.proj y :=
  c.proj_move c _ _ y

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℤˣ)

/-- The projection to the circles of length `ℓ`. -/
def toSpinCircle : Hom Y.total (c.spinCircle hℓ ε).total :=
  (c.circleCovering _ (length_constantIsometry_pos hℓ ε)).toQuotient

theorem proj_toSpinCircle (y : Y.total.space) :
    (c.spinCircle hℓ ε).proj (c.toSpinCircle hℓ ε y) = Y.proj y :=
  c.proj_circle _ _

theorem toSpinCircle_eq_iff {x y : Y.total.space} :
    c.toSpinCircle hℓ ε x = c.toSpinCircle hℓ ε y ↔
      Y.proj x = Y.proj y ∧ ∃ n : ℤ, c.time y = n * ℓ + c.time x := by
  refine (c.circleMap_eq_iff _ (length_constantIsometry_pos hℓ ε)).trans ?_
  have h (n : ℤ) : constantIsometry (S.functions ⊤) (.ofAdd ℓ, ε) ^ n =
      constantIsometry _ (.ofAdd (n * ℓ), ε ^ n) := by
    refine (map_zpow _ _ _).symm.trans (congrArg _ (Prod.ext ?_ rfl))
    exact Multiplicative.toAdd.injective ((toAdd_zpow _ _).trans (zsmul_eq_mul _ _))
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨(show Y.proj _ = Y.proj x from c.proj_move c (.id S) _ x).symm, n, ?_⟩
    rw [h]
    exact c.time_constantIsometry _ x
  · rintro ⟨e, n, hn⟩
    refine ⟨n, c.ext ((c.proj_move c _ _ x).trans e) ?_⟩
    rw [h, hn]
    exact c.time_constantIsometry _ x

/-- The points whose time differs from `a` by less than half the length of the circle. -/
def near (ℓ a : ℝ) : Opens Y.total.space :=
  ⟨{y | |c.time y - a| < ℓ / 2}, isOpen_lt (c.continuous_time.sub continuous_const).abs
    continuous_const⟩

theorem isOpenEmbeddingOn_toSpinCircle (a : ℝ) :
    (c.toSpinCircle hℓ ε).IsOpenEmbeddingOn (c.near ℓ a) := by
  refine Covering.isOpenEmbeddingOn _ fun y hy n hn => ?_
  have h : c.time (c.move c (.id S) (constantIsometry _ (.ofAdd ℓ, ε) ^ n.toAdd) y) =
      n.toAdd * ℓ + c.time y := (c.time_move_zpow _ _ y).trans
    (congrArg (_ * · + _) ((S.evalAt (⟨Y.proj y, trivial⟩ : (⊤ : Opens S.space))).commutes ℓ))
  have h₁ : |n.toAdd * ℓ + c.time y - a| < ℓ / 2 := h ▸ hn
  have h₂ : |c.time y - a| < ℓ / 2 := hy
  have h₃ : |(n.toAdd : ℝ) * ℓ| < ℓ := by
    rw [abs_lt] at *
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hℓ, mul_lt_iff_lt_one_left hℓ] at h₃
  exact Multiplicative.toAdd.injective (Int.abs_lt_one_iff.1 (by exact_mod_cast h₃))

/-- The part of the circles that consists of the images of the times in `A`. -/
def arc (A : Set ℝ) : Set (c.spinCircle hℓ ε).total.space :=
  c.toSpinCircle hℓ ε '' (c.time ⁻¹' A)

theorem isOpen_arc {A : Set ℝ} (hA : IsOpen A) : IsOpen (c.arc hℓ ε A) :=
  (c.circleCovering _ (length_constantIsometry_pos hℓ ε)).isOpenMap_proj _
    (hA.preimage c.continuous_time)

theorem arc_mono {A B : Set ℝ} (h : A ⊆ B) : c.arc hℓ ε A ⊆ c.arc hℓ ε B :=
  image_mono (preimage_mono h)

theorem arc_union (A B : Set ℝ) : c.arc hℓ ε (A ∪ B) = c.arc hℓ ε A ∪ c.arc hℓ ε B :=
  image_union _ _ _

theorem arc_closure_subset (A : Set ℝ) : c.arc hℓ ε (closure A) ⊆ closure (c.arc hℓ ε A) := by
  rw [arc, c.isOpenMap_time.preimage_closure_eq_closure_preimage c.continuous_time]
  exact image_closure_subset_closure_image (c.toSpinCircle hℓ ε).toContinuousMap.continuous

theorem arc_length : c.arc hℓ ε {ℓ} = c.arc hℓ ε {0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨c.translate (-ℓ) y, (c.time_translate _ y).trans (neg_add_eq_zero.2 hy.symm),
      (c.toSpinCircle_eq_iff hℓ ε).2 ⟨c.proj_translate _ y, 1, ?_⟩⟩
    rw [time_translate, Int.cast_one, one_mul, add_neg_cancel_left]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨c.translate ℓ y, (c.time_translate _ y).trans (add_eq_left.2 hy),
      (c.toSpinCircle_eq_iff hℓ ε).2 ⟨c.proj_translate _ y, -1, ?_⟩⟩
    rw [time_translate, Int.cast_neg, Int.cast_one, neg_one_mul, neg_add_cancel_left]

theorem compl_arc {A : Set ℝ} (hA : A ⊆ Ico 0 ℓ) :
    (c.arc hℓ ε A)ᶜ = c.arc hℓ ε (Ico 0 ℓ \ A) := by
  refine subset_antisymm (fun x hx => ?_) ?_
  · obtain ⟨y, rfl⟩ := (c.circleCovering _ (length_constantIsometry_pos hℓ ε)).surjective_proj x
    have h : c.toSpinCircle hℓ ε (c.translate (-(⌊c.time y / ℓ⌋ * ℓ)) y) = c.toSpinCircle hℓ ε y :=
      (c.toSpinCircle_eq_iff hℓ ε).2 ⟨c.proj_translate _ y, ⌊c.time y / ℓ⌋, by
        rw [time_translate, add_neg_cancel_left]⟩
    refine ⟨_, ⟨?_, fun h' => hx ⟨_, h', h⟩⟩, h⟩
    rw [time_translate, neg_add_eq_sub]
    exact ⟨sub_nonneg.2 ((le_div_iff₀ hℓ).1 (Int.floor_le _)), sub_lt_iff_lt_add.2
      ((div_lt_iff₀ hℓ).1 (Int.lt_floor_add_one _) |>.trans_eq (by ring))⟩
  · rintro _ ⟨y, ⟨hy, hyA⟩, rfl⟩ ⟨z, hz, e⟩
    obtain ⟨-, n, hn⟩ := (c.toSpinCircle_eq_iff hℓ ε).1 e
    have hz' := hA hz
    have h : |(n : ℝ) * ℓ| < ℓ := abs_lt.2 ⟨by linarith [hy.1, hz'.2], by linarith [hy.2, hz'.1]⟩
    rw [abs_mul, abs_of_pos hℓ, mul_lt_iff_lt_one_left hℓ] at h
    obtain rfl := Int.abs_lt_one_iff.1 (show |n| < 1 by exact_mod_cast h)
    rw [Int.cast_zero, zero_mul, zero_add] at hn
    exact hyA (hn ▸ hz)

/-- The points opposite to those of time `a` are not near them. -/
theorem disjoint_image_near {a b : ℝ} (h : |b - a| = ℓ / 2) :
    Disjoint (c.toSpinCircle hℓ ε '' c.near ℓ a) (c.arc hℓ ε {b}) := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
  obtain ⟨-, n, hn⟩ := (c.toSpinCircle_eq_iff hℓ ε).1 e.symm
  have hy' : |c.time y - a| < ℓ / 2 := hy
  have hz' : c.time z = b := hz
  have h₁ : |(n : ℝ) * ℓ| < ℓ := by
    rw [show (n : ℝ) * ℓ = (b - a) - (c.time y - a) by linarith]
    linarith [abs_sub (b - a) (c.time y - a)]
  rw [abs_mul, abs_of_pos hℓ, mul_lt_iff_lt_one_left hℓ] at h₁
  obtain rfl := Int.abs_lt_one_iff.1 (show |n| < 1 by exact_mod_cast h₁)
  rw [Int.cast_zero, zero_mul, zero_add] at hn
  exact hy'.ne (by rw [← hn, hz', h])

theorem isClosed_arc (a : ℝ) : IsClosed (c.arc hℓ ε {a}) := by
  let σ (s : S.space) : Y.total.space := c.homeomorph.symm (s, a)
  have hσ (s) : (Y.proj (σ s), c.time (σ s)) = (s, a) := c.homeomorph.apply_symm_apply (s, a)
  have hc : Continuous σ := c.homeomorph.symm.continuous.comp (by fun_prop)
  convert isClosed_eq continuous_id ((c.toSpinCircle hℓ ε).toContinuousMap.continuous.comp
    (hc.comp (c.spinCircle hℓ ε).proj.toContinuousMap.continuous)) using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine congrArg (c.toSpinCircle hℓ ε) (c.ext ?_ (hy.trans (congrArg Prod.snd (hσ _)).symm))
    exact (c.proj_toSpinCircle hℓ ε y).symm.trans (congrArg Prod.fst (hσ _)).symm
  · intro h
    exact ⟨_, congrArg Prod.snd (hσ _), h.symm⟩

/-- The odd line of time zero in a product of `S` with the super Euclidean line. -/
structure ZeroTime where
  /-- The line, as a family over `S`. -/
  core : Supermanifold.{0}
  /-- Its inclusion. -/
  incl : Hom core Y.total
  isEmbedding_incl : incl.IsEmbedding
  evenDim_core : core.evenDim = S.evenDim
  oddDim_core : core.oddDim = S.oddDim + 1
  time_eq_zero : incl.pullback ⊤ c.coords.time = 0
  range_incl : range incl = c.time ⁻¹' {0}

namespace ZeroTime

variable {c} (z : ZeroTime c)

theorem time_incl (k : z.core.space) : c.time (z.incl k) = 0 :=
  z.range_incl.subset (mem_range_self k)

/-- The odd line of time `a`. -/
def line (a : ℝ) : Hom z.core Y.total :=
  (c.translate a).comp z.incl

theorem time_line (a : ℝ) (k : z.core.space) : c.time (z.line a k) = a :=
  (c.time_translate a _).trans (by rw [time_incl, add_zero])

theorem range_line (a : ℝ) : range (z.line a) = c.time ⁻¹' {a} := by
  refine subset_antisymm (range_subset_iff.2 (z.time_line a)) fun y (hy : c.time y = a) => ?_
  obtain ⟨s, hs⟩ : c.translate (-a) y ∈ range z.incl := z.range_incl.superset <|
    (c.time_translate _ y).trans (neg_add_eq_zero.2 hy.symm)
  refine ⟨s, (congrArg (c.translate a) hs).trans ?_⟩
  exact congrArg (fun k : Hom Y.total Y.total => k y)
    ((c.translate_comp_translate a (-a)).trans ((congrArg c.translate (add_neg_cancel a)).trans
      c.translate_zero))

theorem isEmbedding_line (a : ℝ) : (z.line a).IsEmbedding :=
  .comp (Hom.isEmbedding_of_comp_eq_id (r := c.translate (-a))
    ((c.translate_comp_translate _ _).trans ((congrArg c.translate (neg_add_cancel a)).trans
      c.translate_zero))) z.isEmbedding_incl

/-- The points of time `a` on the circles of length `ℓ`. -/
def onCircle (a : ℝ) : Hom z.core (c.spinCircle hℓ ε).total :=
  (c.toSpinCircle hℓ ε).comp (z.line a)

theorem range_onCircle (a : ℝ) : range (z.onCircle hℓ ε a) = c.arc hℓ ε {a} :=
  (range_comp (c.toSpinCircle hℓ ε) (z.line a)).trans (congrArg _ (z.range_line a))

include hℓ in
theorem mem_near (a : ℝ) (k : z.core.space) : z.line a k ∈ c.near ℓ a := by
  change |c.time (z.line a k) - a| < ℓ / 2
  rw [time_line, sub_self, abs_zero]
  exact half_pos hℓ

theorem isEmbedding_onCircle (a : ℝ) : (z.onCircle hℓ ε a).IsEmbedding :=
  (c.isOpenEmbeddingOn_toSpinCircle hℓ ε a).isEmbedding_comp (z.isEmbedding_line a)
    (z.mem_near hℓ a)

/-- Near the points of time `a` the time on the circle can be measured from `a`. -/
theorem exists_mem_atlas (a : ℝ) : ∃ d ∈ (c.spinCircle hℓ ε).atlas,
    (d.domain : Set (c.spinCircle hℓ ε).total.space) = c.toSpinCircle hℓ ε '' c.near ℓ a ∧
      (z.onCircle hℓ ε a).pullback d.domain d.coords.time = 0 := by
  have h₁ (a : ℝ) : (c.translate (-a)).comp (c.translate a) = .id Y.total := by
    rw [translate_comp_translate, neg_add_cancel, translate_zero]
  have h₂ : (c.translate a).comp (c.translate (-a)) = .id Y.total := by
    rw [translate_comp_translate, add_neg_cancel, translate_zero]
  have hc : (c.chart.pullback (c.translate (-a))).IsOpenEmbedding Y.proj :=
    (Y.isOpenEmbedding _ c.mem_atlas).pullback_iso (h₁ a) h₂ (c.proj_comp_move c _ _)
  obtain ⟨d, hd, hdB, h, e⟩ := hc.exists_descend_eq
    (c.proj_circle_comp (length_constantIsometry_pos hℓ ε))
    (c.isOpenEmbeddingOn_toSpinCircle hℓ ε a) (isOpenEmbeddingOn_id ⊤) (fun _ _ => trivial)
    fun _ _ => trivial
  refine ⟨d, mem_quotientAtlas hd hdB c.mem_atlas (fun _ _ => trivial) fun b hb => ?_, hdB, ?_⟩
  · exact ((c.isometry c (.id S) _).isometricAt _ c.mem_atlas _ c.mem_atlas b trivial
      trivial).trans (LineChart.isometricAt_of_eq (fun _ _ => trivial) h hb e)
  · let f := (c.toSpinCircle hℓ ε).pullback d.domain d.coords.time
    have h₄ : ((z.line a).pullback ⊤ ((c.translate (-a)).pullback ⊤ c.coords.time)) = 0 := by
      refine (Hom.pullback_congr (show (c.translate (-a)).comp (z.line a) = z.incl from
        congrArg (Hom.comp · z.incl) (h₁ a)) ⊤ c.coords.time).trans ?_
      rw [z.time_eq_zero]
      exact map_zero _
    have hB : Opens.comap (z.line a).toContinuousMap (c.near ℓ a) ≤
        Opens.comap (z.line a).toContinuousMap (d.pullback (c.toSpinCircle hℓ ε)).domain :=
      fun x hx => h hx
    have h₅ : z.core.restrict hB ((z.line a).pullback _ f) = 0 :=
      ((z.line a).pullback_restrict h f).symm.trans
        ((congrArg ((z.line a).pullback _) (congrArg LinePoint.time e)).trans
          (((z.line a).pullback_restrict _ _).trans
            ((congrArg (z.core.restrict _) h₄).trans (map_zero _))))
    refine (z.core.restrict_refl _ _).symm.trans ((z.core.restrict_restrict
      (fun x _ => z.mem_near hℓ a x) hB ((z.line a).pullback _ f)).symm.trans ?_)
    rw [h₅]
    exact map_zero _

/-- The points of time `0` and `ℓ / 2`. -/
def ends : Hom (z.core.sum z.core rfl rfl) (c.spinCircle hℓ ε).total :=
  sumDesc (z.onCircle hℓ ε 0) (z.onCircle hℓ ε (ℓ / 2))

theorem onCircle_notMem {a b : ℝ} (h : |b - a| = ℓ / 2) (k : z.core.space) :
    z.onCircle hℓ ε b k ∉ c.toSpinCircle hℓ ε '' c.near ℓ a := fun hk =>
  disjoint_left.1 (c.disjoint_image_near hℓ ε h) hk
    (z.range_onCircle hℓ ε b ▸ mem_range_self k)

include hℓ in
theorem abs_half_sub_zero : |ℓ / 2 - 0| = ℓ / 2 := by
  rw [sub_zero, abs_of_pos (half_pos hℓ)]

include hℓ in
theorem abs_zero_sub_half : |0 - ℓ / 2| = ℓ / 2 := by
  rw [zero_sub, abs_neg, abs_of_pos (half_pos hℓ)]

theorem disjoint_range_onCircle :
    Disjoint (range (z.onCircle hℓ ε 0)) (range (z.onCircle hℓ ε (ℓ / 2))) := by
  rw [disjoint_left]
  rintro _ ⟨k, rfl⟩ ⟨k', e⟩
  exact z.onCircle_notMem hℓ ε (abs_half_sub_zero hℓ) k' (e ▸ ⟨_, z.mem_near hℓ 0 k, rfl⟩)

theorem isClosed_range_onCircle (a : ℝ) : IsClosed (range (z.onCircle hℓ ε a)) :=
  z.range_onCircle hℓ ε a ▸ c.isClosed_arc hℓ ε a

theorem isEmbedding_ends : (z.ends hℓ ε).IsEmbedding :=
  isEmbedding_sumDesc (z.isEmbedding_onCircle ..) (z.isEmbedding_onCircle ..)
    (z.isClosed_range_onCircle ..) (z.isClosed_range_onCircle ..) (z.disjoint_range_onCircle ..)

theorem range_ends : range (z.ends hℓ ε) = c.arc hℓ ε {0, ℓ / 2} := by
  refine (Sum.elim_range _ _).trans ?_
  rw [range_onCircle, range_onCircle]
  exact (c.arc_union hℓ ε _ _).symm

theorem exists_chart_ends (x : (c.spinCircle hℓ ε).total.space) :
    ∃ d ∈ (c.spinCircle hℓ ε).atlas, (z.ends hℓ ε).pullback d.domain d.coords.time = 0 ∧
      x ∈ d.domain := by
  have hs {b : ℝ} {U : Opens (c.spinCircle hℓ ε).total.space}
      (h : ∀ k, z.onCircle hℓ ε b k ∉ U) (a : (c.spinCircle hℓ ε).total.functions U) :
      (z.onCircle hℓ ε b).pullback U a = 0 :=
    (z.core.subsingleton_functions fun k hk => h k hk).elim _ _
  by_cases hx : x ∈ c.arc hℓ ε {0}
  · obtain ⟨d, hd, hdB, e⟩ := z.exists_mem_atlas hℓ ε 0
    refine ⟨d, hd, Prod.ext e (hs (fun k hk => ?_) _), hdB.superset (image_mono ?_ hx)⟩
    · exact z.onCircle_notMem hℓ ε (abs_half_sub_zero hℓ) k (hdB.subset hk)
    · intro y (hy : c.time y = 0)
      change |c.time y - 0| < ℓ / 2
      rw [hy, sub_self, abs_zero]
      exact half_pos hℓ
  · obtain ⟨d, hd, hdB, e⟩ := z.exists_mem_atlas hℓ ε (ℓ / 2)
    refine ⟨d, hd, Prod.ext (hs (fun k hk => ?_) _) e, hdB.superset (image_mono ?_
      ((c.compl_arc hℓ ε (singleton_subset_iff.2 ⟨le_rfl, hℓ⟩)).subset hx))⟩
    · exact z.onCircle_notMem hℓ ε (abs_zero_sub_half hℓ) k (hdB.subset hk)
    · intro y (hy : c.time y ∈ Ico 0 ℓ \ {0})
      have h₀ : 0 < c.time y := hy.1.1.lt_of_ne fun e => hy.2 e.symm
      change |c.time y - ℓ / 2| < ℓ / 2
      rw [abs_lt]
      constructor <;> linarith [hy.1.2]

/-- The circles of length `ℓ` with the points of time `0` and `ℓ / 2` as core. -/
def cutCircle : LineObject S where
  total := (c.spinCircle hℓ ε).total
  proj := (c.spinCircle hℓ ε).proj
  atlas := {d ∈ (c.spinCircle hℓ ε).atlas | (z.ends hℓ ε).pullback d.domain d.coords.time = 0}
  isOpenEmbedding d hd := (c.spinCircle hℓ ε).isOpenEmbedding d hd.1
  exists_chart x :=
    let ⟨d, hd, e, hx⟩ := z.exists_chart_ends hℓ ε x
    ⟨d, ⟨hd, e⟩, hx⟩
  isometricAt d hd d' hd' := (c.spinCircle hℓ ε).isometricAt d hd.1 d' hd'.1
  core := z.core.sum z.core rfl rfl
  incl := z.ends hℓ ε
  isEmbedding_incl := z.isEmbedding_ends hℓ ε
  evenDim_core := z.evenDim_core
  oddDim_core := z.oddDim_core
  time_eq_zero _ hd := hd.2
  isProperMap_core := (c.isProperMap_circle _).comp (IsClosedEmbedding.isProperMap
    ⟨(z.isEmbedding_ends hℓ ε).1, (Sum.elim_range (z.onCircle hℓ ε 0) _).symm ▸
      (z.isClosed_range_onCircle ..).union (z.isClosed_range_onCircle ..)⟩)
  plus := ⟨c.arc hℓ ε (Ioo 0 (ℓ / 2)), c.isOpen_arc _ _ isOpen_Ioo⟩
  minus := ⟨c.arc hℓ ε (Ioo (ℓ / 2) ℓ), c.isOpen_arc _ _ isOpen_Ioo⟩
  disjoint_sides := by
    refine subset_compl_iff_disjoint_left.1 (Subset.trans (c.arc_mono hℓ ε ?_)
      (c.compl_arc hℓ ε ?_).superset)
    · exact fun _ ht => ⟨⟨(half_pos hℓ).le.trans ht.1.le, ht.2⟩, fun h => h.2.not_gt ht.1⟩
    · exact fun _ ht => ⟨ht.1.le, ht.2.trans (half_lt_self hℓ)⟩
  compl_core := by
    rw [range_ends, compl_arc _ _ _ (insert_subset ⟨le_rfl, hℓ⟩
      (singleton_subset_iff.2 ⟨(half_pos hℓ).le, half_lt_self hℓ⟩))]
    refine Eq.trans (congrArg (c.arc hℓ ε) (Set.ext fun t => ⟨fun ⟨h, h'⟩ => ?_, ?_⟩))
      (c.arc_union hℓ ε _ _)
    · rw [mem_insert_iff, mem_singleton_iff, not_or] at h'
      exact (lt_or_gt_of_ne h'.2).imp (fun k => ⟨h.1.lt_of_ne' h'.1, k⟩) fun k => ⟨k, h.2⟩
    · rintro (h | h)
      · exact ⟨⟨h.1.le, h.2.trans (half_lt_self hℓ)⟩, by simp [h.1.ne', h.2.ne]⟩
      · have ht := (half_pos hℓ).trans h.1
        exact ⟨⟨ht.le, h.2⟩, by simp [ht.ne', h.1.ne']⟩
  core_subset_closure := by
    have h : c.arc hℓ ε {0, ℓ / 2} = c.arc hℓ ε {ℓ / 2, ℓ} := (c.arc_union hℓ ε {0} _).trans
      ((union_comm _ _).trans ((congrArg _ (c.arc_length hℓ ε).symm).trans
        (c.arc_union hℓ ε {ℓ / 2} _).symm))
    rw [range_ends]
    refine subset_inter ((c.arc_mono hℓ ε ?_).trans (c.arc_closure_subset hℓ ε _))
      (h.subset.trans ((c.arc_mono hℓ ε ?_).trans (c.arc_closure_subset hℓ ε _)))
    · rw [closure_Ioo (half_pos hℓ).ne]
      exact insert_subset ⟨le_rfl, (half_pos hℓ).le⟩
        (singleton_subset_iff.2 ⟨(half_pos hℓ).le, le_rfl⟩)
    · rw [closure_Ioo (half_lt_self hℓ).ne]
      exact insert_subset ⟨le_rfl, (half_lt_self hℓ).le⟩
        (singleton_subset_iff.2 ⟨(half_lt_self hℓ).le, le_rfl⟩)

/-- The identity of the circles. -/
def toCircle : Isometry (.id S) (z.cutCircle hℓ ε).toLineFamily (c.spinCircle hℓ ε) :=
  ⟨.id _, rfl, fun d hd => (c.spinCircle hℓ ε).isometricAt d hd.1⟩

/-- The arc from time `0` to time `ℓ / 2`. -/
def firstArc : LineBordism (emptyObject S) (z.cutCircle hℓ ε) :=
  cutFirst (z.toCircle hℓ ε) (Homeomorph.refl _).isHomeomorph (c.isProperMap_circle _)

/-- The arc from time `ℓ / 2` to time `ℓ`. -/
def secondArc : LineBordism (z.cutCircle hℓ ε) (emptyObject S) :=
  cutSecond (z.toCircle hℓ ε) (Homeomorph.refl _).isHomeomorph (c.isProperMap_circle _)

/-- The circles are glued from two arcs. -/
theorem exists_isGluing : ∃ (g₁ : Germ (z.firstArc hℓ ε).core (closedBordism _ (c.isProperMap_circle
    (length_constantIsometry_pos hℓ ε))).core) (g₂ : Germ (z.secondArc hℓ ε).core _),
      LineBordism.IsGluing (B := closedBordism _ (c.isProperMap_circle
        (length_constantIsometry_pos hℓ ε))) g₁ g₂ :=
  ⟨_, _, isGluing_cut _ _ _⟩

end ZeroTime

/-- The odd line of time zero over a superdomain. -/
def zeroTime {p : ℕ} (q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    (productCoords q W).ZeroTime where
  core := superDomain p (q + 1) W
  incl := zeroIncl q fun s hs => mem_overOpens 0 s hs
  isEmbedding_incl := isEmbedding_zeroIncl (fun _ h => h) _
  evenDim_core := rfl
  oddDim_core := rfl
  time_eq_zero := time_zeroIncl (fun _ h => h) _ _ rfl
  range_incl := (range_zeroIncl (fun _ h => h) _).trans
    (Set.ext fun x => (congrArg (· = (0 : ℝ)) (time_productCoords (q := q) x)).symm.to_iff)

end LineFamily.GlobalCoords

end Supermanifold

end
