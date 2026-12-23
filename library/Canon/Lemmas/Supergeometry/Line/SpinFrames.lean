import Canon.Lemmas.Supergeometry.Line.OddDerivative
import Canon.Lemmas.Supergeometry.Line.SpinCover
import Canon.Supergeometry.EuclideanLine.Twist.FreeFermions

/-!
# Frames and the spin double cover

## Main definitions

* `Supermanifold.LineFamily.Frame.toSpin`: the point of the spin double cover that belongs to a
  frame.

## Main results

* `Supermanifold.LineFamily.Frame.isImage_iff`: isometries send frames to frames as they send points
  of the double cover.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LineIsometry LinePoint)

namespace LineChart

variable {M S : Supermanifold.{0}} {p : Hom M S} {c c' : LineChart M} {y : M.space}

/-- The sign of a change of charts is the ratio of the odd coordinates. -/
theorem SignAt.sameOddAt_iff (hc : c.IsOpenEmbedding p) {σ : ℤˣ} (h : c.SignAt p c' y σ)
    {r r' : ℤˣ} : c'.SameOddAt p c r r' y ↔ r * σ = r' := by
  obtain ⟨V, b, W, hW, hW', hV, hyW, e⟩ := h.exists_odd_eq
  constructor
  · rintro ⟨V₁, b₁, W₁, h₁', h₁, hV₁, hy₁, e₁⟩
    obtain ⟨D, hD, -, hDb, hDc⟩ := hc.exists_oddDerivative (hW hyW)
    have k' : D c'.domain (hW' hyW) c'.coords.odd = (σ : ℤ) := by
      have h₀ : D W hyW (M.restrict hV (p.pullback V b)) = 0 := hDb V W hV hyW b
      rw [← hD W _ hW' hyW, e, map_add, map_zsmul, hD, hDc, h₀, add_zero, zsmul_eq_mul, mul_one]
    have k := congrArg (D W₁ hy₁) e₁
    rw [map_zsmul, hD, k', map_add, map_zsmul, hD, hDc] at k
    have k₂ : D W₁ hy₁ (M.restrict hV₁ (p.pullback V₁ b₁)) = 0 := hDb V₁ W₁ hV₁ hy₁ b₁
    rw [k₂, add_zero, zsmul_eq_mul, zsmul_eq_mul, mul_one] at k
    exact Units.ext (Int.cast_injective (α := ℝ) ((Int.cast_mul _ _).trans k))
  · rintro rfl
    refine ⟨V, (r : ℤ) • b, W, hW', hW, hV, hyW, ?_⟩
    rw [e, smul_add, smul_smul, Units.val_mul]
    exact congrArg (_ + ·) (map_zsmul (p.pullTo hV).toAlgHom _ _).symm

/-- The relation between odd coordinates is preserved by pullbacks. -/
theorem SameOddAt.pullback {N : Supermanifold.{0}} {r r' : ℤ} (j : Hom N M) {x : N.space}
    (h : c.SameOddAt p c' r r' (j x)) :
    (c.pullback j).SameOddAt (p.comp j) (c'.pullback j) r r' x := by
  obtain ⟨V, b, W, h₁, h₂, hV, hy, e⟩ := h
  refine ⟨V, b, Opens.comap j.toContinuousMap W, fun _ hx => h₁ hx, fun _ hx => h₂ hx,
    fun _ hx => hV hx, hy, ?_⟩
  have hk {X : Opens M.space} (h : W ≤ X) (a : M.functions X) :
      j.pullTo le_rfl (M.restrict h a) =
        N.restrict (fun _ hx => h hx : Opens.comap j.toContinuousMap W ≤ _) (j.pullback X a) :=
    congrArg (fun k : SuperCommAlgebra.Hom _ _ => k a) (j.pullTo_comp_restrict le_rfl h)
  have e := congrArg (j.pullTo (W := Opens.comap j.toContinuousMap W) le_rfl) e
  rw [map_zsmul, map_add, map_zsmul, hk, hk] at e
  exact e.trans (congrArg (HAdd.hAdd _)
    (congrArg (fun k : SuperCommAlgebra.Hom _ _ => k b) (p.pullTo_comp_pullTo j hV le_rfl)))

end LineChart

namespace LineFamily

variable {S S' : Supermanifold.{0}} {Y' : LineFamily S'} {Y : LineFamily S}
  {A' : Set Y'.total.space} {A : Set Y.total.space} {f : Hom S' S} {φ : Germ A' A}

/-- An isometry sends one frame to another if it sends the point of one to that of the other and the
signs of the frames differ by that of the isometry. -/
theorem Frame.isImage_iff_germSign (hφ : IsIsometricGerm f Y' Y φ) {a' : Y'.Frame A'}
    {a : Y.Frame A} : Frame.IsImage φ a' a ↔ φ.toFun a'.point = a.point ∧
      a.1 * germSign f φ a'.2.1 a.2.1 a'.point = a'.1 := by
  constructor
  · rintro ⟨κ, rfl, e, h⟩
    have e : Germ.toFun (Quot.mk _ κ) a'.point = a.point := Subtype.ext e
    refine ⟨e, ?_⟩
    obtain ⟨κ', e', hκ', h'⟩ := hφ.hasSign_germSign a'.2.1.2 a.2.1.2 a'.2.2.2
      ((congrArg Subtype.val e) ▸ a.2.2.2)
    obtain ⟨U, hU, hU', hA, e₁⟩ := Germ.mk_eq_mk_iff.1 e'
    have hi {D : Opens Y'.total.space} (hD : U ≤ D) : (Y'.total.incl D).comp
      (Y'.total.inclusion hD) = Y'.total.incl U := incl_comp_inclusion hD
    have h₁ := h.pullback (Y'.total.inclusion hU) (x := ⟨a'.point, hA a'.point.2⟩)
    have h₂ := h'.map (φ := Y'.total.inclusion hU') (y := ⟨a'.point, hA a'.point.2⟩) (f := .id S')
      (p' := Y'.proj.comp (Y'.total.incl U)) (by
        rw [Hom.comp_assoc, hi]
        rfl)
    have ec {D : Opens Y'.total.space} (hD : U ≤ D) :
        (a'.2.1.1.pullback (Y'.total.incl D)).pullback (Y'.total.inclusion hD) =
          a'.2.1.1.pullback (Y'.total.incl U) := congrArg a'.2.1.1.pullback (hi hD)
    have eκ : (a.2.1.1.pullback κ.1.map).pullback (Y'.total.inclusion hU) =
        (a.2.1.1.pullback κ'.1.map).pullback (Y'.total.inclusion hU') :=
      congrArg a.2.1.1.pullback e₁
    rw [ec, Hom.comp_assoc, hi, eκ] at h₁
    rw [ec] at h₂
    exact (h₂.sameOddAt_iff ((Y'.isOpenEmbedding _ a'.2.1.2).sub U)).1 h₁
  · rintro ⟨e, h⟩
    obtain ⟨κ, rfl, hκ, h'⟩ := hφ.hasSign_germSign a'.2.1.2 a.2.1.2 a'.2.2.2
      ((congrArg Subtype.val e) ▸ a.2.2.2)
    exact ⟨κ, rfl, congrArg Subtype.val e,
      (h'.sameOddAt_iff ((Y'.isOpenEmbedding _ a'.2.1.2).sub κ.1.domain)).2 h⟩

namespace Frame

theorem exists_spin (a : Y.Frame A) : ∃ b : Y.Spin A, b.point = a.point ∧ b.sheet a.2.1 = a.1 := by
  obtain ⟨b, hb⟩ := Spin.surjective_point a.point
  have key : ∀ x y : ℤˣ, x = y ∨ -x = y := by decide
  rcases key (b.sheet a.2.1) a.1 with h | h
  exacts [⟨b, hb, h⟩, ⟨-b, hb, (b.sheet_neg _).trans h⟩]

/-- The point of the spin double cover that belongs to a frame. -/
def toSpin (a : Y.Frame A) : Y.Spin A :=
  a.exists_spin.choose

theorem point_toSpin (a : Y.Frame A) : a.toSpin.point = a.point :=
  a.exists_spin.choose_spec.1

theorem sheet_toSpin (a : Y.Frame A) : a.toSpin.sheet a.2.1 = a.1 :=
  a.exists_spin.choose_spec.2

theorem toSpin_eq_iff {a : Y.Frame A} {b : Y.Spin A} :
    a.toSpin = b ↔ b.point = a.point ∧ b.sheet a.2.1 = a.1 := by
  refine ⟨?_, fun h => Spin.ext_sheet a.2.1 (a.point_toSpin.trans h.1.symm)
    (a.sheet_toSpin.trans h.2.symm)⟩
  rintro rfl
  exact ⟨a.point_toSpin, a.sheet_toSpin⟩

theorem toSpin_neg (a : Y.Frame A) : toSpin (-a.1, a.2) = -a.toSpin :=
  toSpin_eq_iff.2 ⟨a.point_toSpin, (Spin.sheet_neg _ _).trans (congrArg _ a.sheet_toSpin)⟩

/-- The frame over the domain of a chart that belongs to a point of the spin double cover. -/
def ofSpin (c : Y.atlas) (b : Y.Spin A) (h : b.point.1 ∈ c.1.domain) : Y.Frame A :=
  (b.sheet c, ⟨c, b.point, h⟩)

theorem toSpin_ofSpin (c : Y.atlas) (b : Y.Spin A) (h : b.point.1 ∈ c.1.domain) :
    (ofSpin c b h).toSpin = b :=
  toSpin_eq_iff.2 ⟨rfl, rfl⟩

theorem continuous_ofSpin (c : Y.atlas) :
    Continuous fun b : {b : Y.Spin A // b.point.1 ∈ c.1.domain} => ofSpin c b.1 b.2 := by
  refine .prodMk (continuous_iff_continuousAt.2 fun b => ?_)
    (continuous_sigmaMk.comp ((Spin.continuous_point.comp continuous_subtype_val).subtype_mk _))
  exact (Spin.continuousAt_sheet b.2).comp continuousAt_subtype_val

theorem surjective_toSpin : Function.Surjective (toSpin : Y.Frame A → Y.Spin A) := fun b =>
  let ⟨c, h⟩ := b.exists_chart
  ⟨ofSpin c b h, toSpin_ofSpin c b h⟩

theorem continuous_point : Continuous (point : Y.Frame A → A) :=
  (continuous_sigma (f := fun x : Σ c : Y.atlas, {y : A // y.1 ∈ c.1.domain} => x.2.1)
    fun _ => continuous_subtype_val).comp continuous_snd

theorem eventually_chart_eq (a : Y.Frame A) : ∀ᶠ b in 𝓝 a, b.2.1 = a.2.1 :=
  continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_sigma_fst_preimage {a.2.1}).mem_nhds rfl)

theorem continuous_toSpin : Continuous (toSpin : Y.Frame A → Y.Spin A) := by
  refine continuous_iff_continuousAt.2 fun a => (Spin.continuousAt_iff a.2.1 ?_).2 ⟨?_, ?_⟩
  · exact (congrArg (fun y => y.1 ∈ a.2.1.1.domain) a.point_toSpin).mpr a.2.2.2
  · exact continuous_point.continuousAt.congr (.of_forall fun b => b.point_toSpin.symm)
  · refine continuous_fst.continuousAt.congr ?_
    filter_upwards [a.eventually_chart_eq] with b hb
    exact (sheet_toSpin b).symm.trans (congrArg (Spin.sheet · (toSpin b)) hb)

theorem isImage_iff (hφ : IsIsometricGerm f Y' Y φ) {a' : Y'.Frame A'} {a : Y.Frame A} :
    Frame.IsImage φ a' a ↔ Spin.map hφ a'.toSpin = a.toSpin := by
  rw [isImage_iff_germSign hφ, eq_comm (b := a.toSpin), toSpin_eq_iff, Spin.point_map, point_toSpin]
  refine and_congr_right fun h => ?_
  have key : ∀ x g y : ℤˣ, x * g = y ↔ g * y = x := by decide
  rw [key, Spin.sheet_map hφ (c' := a'.2.1), point_toSpin, sheet_toSpin]
  · rw [point_toSpin]
    exact a'.2.2.2
  · rw [point_toSpin, h]
    exact a.2.2.2

theorem isImage_id_iff {a b : Y.Frame A} :
    Frame.IsImage (.id A) a b ↔ a.toSpin = b.toSpin := by
  rw [isImage_iff (isIsometricGerm_id Y A), Spin.map_id]

end Frame

end LineFamily

end Supermanifold

end
