import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Seam
import Canon.Other.Proofs.Lemmas.Knot.Exterior.CircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Topology.SeamPaths

/-!
# The glued surface is injective

The exterior of a cable is cut along the boundary torus of the companion into the exterior of the
companion and the cable space. If both are injective on fundamental groups in it, and the straight
surface is injective and boundary injective, then so is the surface glued from its copies and a
level set.

## Main results

* `Canon.CableSurface.StraightSurface.isPi1Injective_glued`
* `Canon.CableSurface.StraightSurface.exists_path_homotopic_boundary_glued`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval

namespace Canon.CableSurface

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X}

/-- In a manifold the exterior of a tube has small null-homotopic loops in each of its open
sets. -/
theorem exists_nullLoops_nhds_of_isOpen [T2Space X] (hX : manifoldInterior 3 X = univ)
    (hτ : IsTube τ)
    (U : Set (knotExterior τ)) (hU : IsOpen U) (x : U) :
    ∃ V ∈ 𝓝 x, ∀ (a : U) (l : Path a a), (∀ t, l t ∈ V) → l.Homotopic (Path.refl a) := by
  obtain ⟨r, hr⟩ := hτ.exists_retraction
  have hopen : IsOpen (tubeCore τ)ᶜ := (isCompact_range
    (hτ.isEmbedding.continuous.comp (by unfold SolidTorus.core; fun_prop))).isClosed.isOpen_compl
  let W : Set X := Subtype.val '' (r ⁻¹' U)
  have hW : IsOpen W := hopen.isOpenMap_subtype_val _ (hU.preimage r.continuous)
  have hxW : (x : knotExterior τ).1 ∈ W :=
    ⟨knotExteriorToCompl τ x, show r _ ∈ U by rw [hr]; exact x.2, rfl⟩
  obtain ⟨e, he⟩ : ((x : knotExterior τ) : X) ∈ manifoldInterior 3 X := hX ▸ mem_univ _
  obtain ⟨V, hV, hxV, hVs⟩ := exists_simplyConnected_nhds_of_chart e hW ⟨_, hxW⟩ he
  have hWc : ∀ z : W, ∃ hz : z.1 ∈ (tubeCore τ)ᶜ, r ⟨z.1, hz⟩ ∈ U := fun z => by
    obtain ⟨y, hy, e⟩ := z.2
    exact ⟨e ▸ y.2, by simpa [← e] using hy⟩
  let R : C(W, U) := ⟨fun z => ⟨r ⟨z.1, (hWc z).1⟩, (hWc z).2⟩,
    (r.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hmem : IsOpen {a : U | ((a : knotExterior τ) : X) ∈ Subtype.val '' V} :=
    (hW.isOpenMap_subtype_val V hV).preimage (by fun_prop)
  refine ⟨_, hmem.mem_nhds ⟨_, hxV, rfl⟩, fun a l hl => ?_⟩
  have hW' : ∀ t, ((l t : knotExterior τ) : X) ∈ W := fun t => by
    obtain ⟨y, -, e⟩ := hl t
    exact e ▸ y.2
  have hVt : ∀ t, (⟨_, hW' t⟩ : W) ∈ V := fun t => by
    obtain ⟨y, hy, e⟩ := hl t
    exact (Subtype.ext e : y = ⟨_, hW' t⟩) ▸ hy
  have hRa : ∀ (b : U) (hb : ((b : knotExterior τ) : X) ∈ W), R ⟨_, hb⟩ = b := fun b _ =>
    Subtype.ext (hr b)
  let l' : Path (⟨_, hVt 0⟩ : V) ⟨_, hVt 0⟩ :=
    { toFun := fun t => ⟨_, hVt t⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := Subtype.ext (Subtype.ext (by simp)) }
  have h := (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
    (R.comp ⟨Subtype.val, continuous_subtype_val⟩)
  have e0 : R ⟨_, hW' 0⟩ = a := (hRa _ _).trans l.source
  convert h.pathCast e0.symm e0.symm using 1
  · exact Path.ext (funext fun t => (hRa _ (hW' t)).symm)
  · exact Path.ext (funext fun _ => e0.symm)

/-- In a manifold every point of the exterior of a tube has a neighbourhood whose loops are
null-homotopic in the exterior. -/
theorem exists_nullLoops_nhds_knotExterior [T2Space X] (hX : manifoldInterior 3 X = univ)
    (hτ : IsTube τ) (x : knotExterior τ) :
    ∃ N ∈ 𝓝 x, ∀ (a : knotExterior τ) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨V, hV, h⟩ := exists_nullLoops_nhds_of_isOpen hX hτ univ isOpen_univ ⟨x, mem_univ x⟩
  let e : C(knotExterior τ, (univ : Set (knotExterior τ))) :=
    ⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩
  refine ⟨e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV, fun a l hl => ?_⟩
  obtain ⟨F⟩ := (h _ (l.map e.continuous) fun t => hl ⟨t, rfl⟩).map
    ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨F.cast (Path.ext rfl) (Path.ext rfl)⟩

variable {p : ℤ} {q : ℕ} {f : Circle × ℂ → X} (hf : IsOpenEmbedding f)
  (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ))

/-- The point at radius `1 + t / 4`. -/
def radialPoint (w : Torus × Ioo (-1 : ℝ) 1) : Circle × ℂ :=
  (w.1.1, ((1 + (w.2 : ℝ) / 4 : ℝ) : ℂ) * w.1.2)

theorem norm_radialPoint (w : Torus × Ioo (-1 : ℝ) 1) :
    ‖(radialPoint w).2‖ = 1 + (w.2 : ℝ) / 4 := by
  rw [radialPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [w.2.2.1])]

include hq in
theorem radialPoint_mem_iff (w : Torus × Ioo (-1 : ℝ) 1) :
    radialPoint w ∈ space p q ↔ (w.2 : ℝ) ≤ 0 := by
  have hn := norm_radialPoint w
  refine ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, ?_⟩⟩
  have h2 := StraightSurface.two_le_of_radial (p := p) hq (x := radialPoint w)
    (by linarith [w.2.2.1])
  have h3 := norm_sub_norm_le (orbitCoord p q (radialPoint w)) 1
  rw [norm_one] at h3
  linarith

/-- The product neighbourhood of the companion's boundary torus in the exterior of the cable. -/
def bicollar (w : Torus × Ioo (-1 : ℝ) 1) : knotExterior (cableTube τ p q (one_le_two.trans hq)) :=
  ⟨f (radialPoint w), (mem_knotExterior_cableTube_iff _ hf hfτ hpq).2 (by
    rcases le_total (w.2 : ℝ) 0 with h | h
    · exact Or.inr ⟨_, (radialPoint_mem_iff hq w).2 h, rfl⟩
    · exact Or.inl ((mem_knotExterior_iff hf hfτ _).2 (by rw [norm_radialPoint]; linarith)))⟩

theorem isOpenEmbedding_bicollar : IsOpenEmbedding (bicollar hf hfτ hq hpq) := by
  let O : Set (Circle × ℂ) := {y | 3 / 4 < ‖y.2‖ ∧ ‖y.2‖ < 5 / 4}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hne : ∀ y : O, y.1.2 ≠ 0 := fun y h => by
    have := y.2.1
    rw [h, norm_zero] at this
    norm_num at this
  let e : Torus × Ioo (-1 : ℝ) 1 ≃ₜ O :=
    { toFun := fun w => ⟨radialPoint w, by
        show _ < _ ∧ _ < _
        rw [norm_radialPoint]
        constructor <;> linarith [w.2.2.1, w.2.2.2]⟩
      invFun := fun y => ((y.1.1, unitDirection ⟨y.1.2, hne y⟩),
        ⟨4 * (‖y.1.2‖ - 1), by linarith [y.2.1], by linarith [y.2.2]⟩)
      left_inv := fun w => by
        refine Prod.ext (Prod.ext rfl (Circle.ext ?_)) (Subtype.ext ?_)
        · show (radialPoint w).2 / (‖(radialPoint w).2‖ : ℂ) = _
          rw [norm_radialPoint, radialPoint, mul_div_cancel_left₀]
          exact_mod_cast (by linarith [w.2.2.1] : (1 + (w.2 : ℝ) / 4) ≠ 0)
        · show 4 * (‖(radialPoint w).2‖ - 1) = w.2
          rw [norm_radialPoint]
          ring
      right_inv := fun y => by
        refine Subtype.ext (Prod.ext rfl ?_)
        show ((1 + 4 * (‖y.1.2‖ - 1) / 4 : ℝ) : ℂ) * (y.1.2 / (‖y.1.2‖ : ℂ)) = y.1.2
        rw [show 1 + 4 * (‖y.1.2‖ - 1) / 4 = ‖y.1.2‖ by ring]
        exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hne y))
      continuous_toFun := by unfold radialPoint; fun_prop
      continuous_invFun := by fun_prop }
  have h : IsOpenEmbedding fun w => (bicollar hf hfτ hq hpq w : X) :=
    hf.comp (hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  refine ⟨(IsEmbedding.subtypeVal.of_comp_iff).1 h.isEmbedding, ?_⟩
  rw [← preimage_image_eq (range (bicollar hf hfτ hq hpq)) Subtype.val_injective, ← range_comp]
  exact h.isOpen_range.preimage continuous_subtype_val

/-- The boundary torus of the companion in the exterior of the cable. -/
def seamTorus : Set (knotExterior (cableTube τ p q (one_le_two.trans hq))) :=
  range fun z : Torus => bicollar hf hfτ hq hpq (z, ⟨0, by simp⟩)

theorem isEmbedding_seamTorus :
    IsEmbedding fun z : Torus => bicollar hf hfτ hq hpq (z, ⟨0, by simp⟩) :=
  (isOpenEmbedding_bicollar hf hfτ hq hpq).isEmbedding.comp (isEmbedding_prodMkLeft _)

/-- The product neighbourhood on the points of the torus. -/
def seamCollar (w : seamTorus hf hfτ hq hpq × Ioo (-1 : ℝ) 1) :
    knotExterior (cableTube τ p q (one_le_two.trans hq)) :=
  bicollar hf hfτ hq hpq ((isEmbedding_seamTorus hf hfτ hq hpq).toHomeomorph.symm w.1, w.2)

theorem isOpenEmbedding_seamCollar : IsOpenEmbedding (seamCollar hf hfτ hq hpq) :=
  (isOpenEmbedding_bicollar hf hfτ hq hpq).comp
    ((Homeomorph.prodCongr (isEmbedding_seamTorus hf hfτ hq hpq).toHomeomorph.symm
      (Homeomorph.refl _)).isOpenEmbedding)

theorem seamCollar_zero (x : seamTorus hf hfτ hq hpq) :
    seamCollar hf hfτ hq hpq (x, ⟨0, by simp⟩) = x :=
  congrArg Subtype.val ((isEmbedding_seamTorus hf hfτ hq hpq).toHomeomorph.apply_symm_apply x)

/-- The two parts of the exterior of the cable. -/
def cableHalf (s : Bool) : Set (knotExterior (cableTube τ p q (one_le_two.trans hq))) :=
  bif s then range (fromCompanion (τ := τ) (p := p) (one_le_two.trans hq))
  else range (fromSpace hf hfτ (one_le_two.trans hq) hpq)

theorem bicollar_mem_half_iff (s : Bool) (w : Torus × Ioo (-1 : ℝ) 1) :
    bicollar hf hfτ hq hpq w ∈ cableHalf hf hfτ hq hpq s ↔
      0 ≤ SeamPaths.sideSign s * (w.2 : ℝ) := by
  cases s
  · simp only [cableHalf, SeamPaths.sideSign, cond_false, neg_mul, one_mul, neg_nonneg]
    rw [← radialPoint_mem_iff (p := p) hq w]
    exact ⟨fun ⟨y, hy⟩ => hf.injective (congrArg Subtype.val hy) ▸ y.2,
      fun h => ⟨⟨_, h⟩, rfl⟩⟩
  · simp only [cableHalf, SeamPaths.sideSign, cond_true, one_mul]
    have h := mem_knotExterior_iff hf hfτ (radialPoint w)
    rw [norm_radialPoint] at h
    exact ⟨fun ⟨m, hm⟩ => by
        have := h.1 (by
          rw [show f (radialPoint w) = m from (congrArg Subtype.val hm).symm]
          exact m.2)
        linarith,
      fun hw => ⟨⟨_, h.2 (by linarith)⟩, rfl⟩⟩

theorem seamCollar_mem_half_iff (s : Bool)
    {z : knotExterior (cableTube τ p q (one_le_two.trans hq))}
    (hz : z ∈ range (seamCollar hf hfτ hq hpq)) :
    z ∈ cableHalf hf hfτ hq hpq s ↔
      0 ≤ SeamPaths.sideSign s * TwoSidedLift.height (seamCollar hf hfτ hq hpq) z := by
  obtain ⟨w, rfl⟩ := hz
  rw [TwoSidedLift.height_apply (isOpenEmbedding_seamCollar hf hfτ hq hpq).injective]
  exact bicollar_mem_half_iff hf hfτ hq hpq s _

include hq in
theorem cableHalf_inter_subset (hτ : IsTube τ) :
    cableHalf hf hfτ hq hpq true ∩ cableHalf hf hfτ hq hpq false ⊆ seamTorus hf hfτ hq hpq := by
  rintro _ ⟨⟨m, rfl⟩, ⟨y, hy⟩⟩
  obtain ⟨z, hyz, -⟩ := exists_torus_of_eq hτ hf hfτ _ hpq hy.symm
  refine ⟨z, (Subtype.ext ?_).trans hy⟩
  show f (radialPoint (z, ⟨0, _⟩)) = f y.1
  simp [radialPoint, hyz]

theorem cableHalf_union : cableHalf hf hfτ hq hpq true ∪ cableHalf hf hfτ hq hpq false = univ :=
  range_union_range hf hfτ _ hpq

theorem isClosed_cableHalf [T2Space X] (hτ : IsTube τ) (s : Bool) :
    IsClosed (cableHalf hf hfτ hq hpq s) := by
  cases s
  exacts [(isCompact_range (isEmbedding_fromSpace hf hfτ _ hpq).continuous).isClosed,
    StraightSurface.isClosed_range_fromCompanion (hτ := hτ) hq]

/-- The boundary torus of the cable is where the cable space meets the inner rim. -/
theorem fromSpace_mem_boundaryTorus_iff (y : space p q) :
    fromSpace hf hfτ (one_le_two.trans hq) hpq y ∈
      range ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ()) ↔
      ‖orbitCoord p q y.1 - 1‖ = 1 / 2 := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hbd : ∀ z : Torus, ((isTube_cableTube hq1 hf hfτ hpq).isTubeFamily.boundaryTorus () z : X) =
      f (framedPatternMap p q (z.1, (z.2 : ℂ))) := fun z => cableTube_apply hq1 hfτ _
  constructor
  · rintro ⟨z, hz⟩
    have e := hf.injective ((hbd z).symm.trans (congrArg Subtype.val hz))
    rw [← e, framedPatternMap, norm_orbitCoord_tubeMap_sub_one p q hq1,
      squeeze_of_norm_eq_one (by rw [norm_shear, Circle.norm_coe]), norm_shear, Circle.norm_coe]
  · intro hy
    obtain ⟨g, -, hfg, -⟩ := exists_tubeMap_eq p q hq1 hpq
    set u := g ⟨y.1, by rw [hy]; norm_num⟩
    have hu : tubeMap p q u = y.1 := hfg _
    have h1 : ‖squeeze u.2‖ = 1 := by
      have := norm_orbitCoord_tubeMap_sub_one p q hq1 u
      rw [hu, hy] at this
      linarith
    have h2 : ‖u.2‖ = 1 := le_antisymm ((norm_squeeze_le_one_iff _).1 h1.le)
      (not_lt.1 fun hlt => (((norm_squeeze_lt_one_iff _).2 hlt).ne h1))
    let v := (shear (-(p * q))).symm u
    have hv : ‖v.2‖ = 1 := by
      rw [← norm_shear (-(p * q)) v]
      simp only [v, Homeomorph.apply_symm_apply, h2]
    refine ⟨(v.1, ⟨v.2, mem_sphere_zero_iff_norm.2 hv⟩), Subtype.ext ((hbd _).trans ?_)⟩
    show f (tubeMap p q (shear (-(p * q)) v)) = f y.1
    simp only [v, Homeomorph.apply_symm_apply, hu]

namespace StraightSurface

variable {hτ : IsTube τ} {a : ℤ} (S : StraightSurface hτ a) [T2Space X] [CompactSpace X]
  [LocallyPathConnectedSpace X] [PreconnectedSpace X] (hX : manifoldInterior 3 X = univ)
  (hk : p - q * a ≠ 0)
  (h₁ : IsPi1Injective (range (fromCompanion (τ := τ) (p := p) (one_le_two.trans hq))))
  (h₂ : IsPi1Injective (range (fromSpace hf hfτ (one_le_two.trans hq) hpq)))
  (hbd : S.IsBoundaryInjective)

omit [T2Space X] [CompactSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] in
include hq hk in
/-- The rate of the level set is not zero. -/
theorem levelRate_ne_zero : (q : ℤ) * (S.numCircles * (p - q * a)) ≠ 0 :=
  mul_ne_zero (by omega) (mul_ne_zero (by exact_mod_cast S.numCircles_pos.ne') hk)

/-- The inclusion of a copy, moved from the surface along the product neighbourhood. -/
def copyShift (q : ℕ) (j : Fin q) :
    ContinuousMap.Homotopy (⟨Subtype.val, continuous_subtype_val⟩ : C(S.carrier, knotExterior τ))
      ⟨fun x => S.copiesWidth q ((x, j), ⟨0, by simp⟩),
          (S.isOpenEmbedding_copiesWidth q).continuous.comp
        (by fun_prop)⟩ where
  toFun w := S.width (w.2, ⟨(w.1 : ℝ) * copyStrip S.numCircles q (j, ⟨0, by simp⟩), abs_lt.1 (by
    rw [abs_mul, abs_of_nonneg w.1.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) w.1.2.2).trans_lt
      (abs_lt.2 (copyStrip _ _ _).2))⟩)
  continuous_toFun := S.isOpenEmbedding_width.continuous.comp (by fun_prop)
  map_zero_left x :=
    (congrArg (fun t => S.width (x, t)) (Subtype.ext (zero_mul _))).trans (S.width_zero x)
  map_one_left x := congrArg (fun t => S.width (x, t)) (Subtype.ext (one_mul _))

omit [CompactSpace X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] in
include hX in
/-- A point of a copy is on the torus if the point of the surface is. -/
theorem copyPoint_mem_torus_iff {x : S.carrier} {j : Fin q} :
    S.copiesWidth q ((x, j), ⟨0, by simp⟩) ∈ range (hτ.isTubeFamily.boundaryTorus ()) ↔
      (x : knotExterior τ) ∈ range (hτ.isTubeFamily.boundaryTorus ()) :=
  S.width_mem_torus_iff hX x _

omit [LocallyPathConnectedSpace X] [PreconnectedSpace X] in
/-- A path in the glued surface that stays in the companion's part lies in one copy. -/
theorem exists_copyPath {a' b' : S.glued hf hfτ hq hpq} (α : Path a' b')
    (hα : ∀ t, (α t).1 ∈ cableHalf hf hfτ hq hpq true) :
    ∃ (j : Fin q) (x y : S.carrier) (γ : Path x y), ∀ t, (α t).1 = S.copyPoint hq (γ t, j) := by
  have hmem : ∀ t, (α t).1 ∈ range (S.copyPoint (p := p) hq) := fun t => by
    rcases (α t).2 with h | ⟨y, hy, e⟩
    · exact h
    · obtain ⟨m, hm⟩ := hα t
      rw [← e]
      exact S.fromSpace_mem_range_copyPoint hf hfτ hq hpq (y := ⟨y, hy⟩) (hm.trans e.symm)
  let u : I → S.carrier × Fin q := fun t => (hmem t).choose
  have hu : ∀ t, S.copyPoint hq (u t) = (α t).1 := fun t => (hmem t).choose_spec
  have huc : Continuous u := (S.isEmbedding_copyPoint hq).isInducing.continuous_iff.2 (by
    rw [show S.copyPoint hq ∘ u = fun t => (α t).1 from funext hu]
    exact α.continuous.subtype_val)
  have hj : ∀ t, (u t).2 = (u 0).2 := fun t =>
    PreconnectedSpace.constant inferInstance huc.snd
  exact ⟨(u 0).2, _, _, ⟨⟨fun t => (u t).1, huc.fst⟩, rfl, rfl⟩, fun t => by
    rw [← hu t]
    exact congrArg _ (Prod.ext rfl (hj t))⟩

omit [LocallyPathConnectedSpace X] [PreconnectedSpace X] [CompactSpace X] [T2Space X] in
/-- A path in the glued surface that stays in the cable space lies in the level set. -/
theorem exists_levelPath {a' b' : S.glued hf hfτ hq hpq} (α : Path a' b')
    (hα : ∀ t, (α t).1 ∈ cableHalf hf hfτ hq hpq false)
    (hlevel : ∀ z : space p q,
      fromSpace hf hfτ (one_le_two.trans hq) hpq z ∈ S.glued hf hfτ hq hpq → z ∈ S.levelPart p q) :
    ∃ (x y : S.levelPart p q) (γ : Path x y),
      ∀ t, (α t).1 = fromSpace hf hfτ (one_le_two.trans hq) hpq (γ t).1 := by
  let u : I → space p q := fun t => (hα t).choose
  have hu : ∀ t, fromSpace hf hfτ _ hpq (u t) = (α t).1 := fun t => (hα t).choose_spec
  have huc : Continuous u := (isEmbedding_fromSpace hf hfτ _ hpq).isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hu] using α.continuous.subtype_val)
  exact ⟨_, _, ⟨⟨fun t => ⟨u t, hlevel _ ((hu t).symm ▸ (α t).2)⟩, huc.subtype_mk _⟩, rfl, rfl⟩,
    fun t => (hu t).symm⟩

omit [LocallyPathConnectedSpace X] [PreconnectedSpace X] [CompactSpace X] in
include hX hk in
/-- The glued surface meets the cable space in the level set. -/
theorem mem_levelPart_of_mem_glued {z : space p q}
    (h : fromSpace hf hfτ (one_le_two.trans hq) hpq z ∈ S.glued hf hfτ hq hpq) :
    z ∈ S.levelPart p q := by
  rcases h with ⟨⟨x, j⟩, hx⟩ | ⟨y, hy, hyz⟩
  · obtain ⟨y₀, hy₀, -⟩ := S.exists_partWidth_eq hf hfτ hq hpq hX hk (x := x) (j := j) (y := z) hx
    exact (isEmbedding_fromSpace hf hfτ _ hpq).injective (hy₀.symm.trans hx) ▸ y₀.2
  · exact (isEmbedding_fromSpace hf hfτ _ hpq).injective hyz ▸ hy

omit [LocallyPathConnectedSpace X] [PreconnectedSpace X] in
include hX hk h₁ h₂ hbd in
/-- A piece of the glued surface that returns to the torus can be pushed into it. -/
theorem exists_path_in_seamTorus (s : Bool) (a' b' : S.glued hf hfτ hq hpq)
    (_ : a'.1 ∈ seamTorus hf hfτ hq hpq) (_ : b'.1 ∈ seamTorus hf hfτ hq hpq) (α : Path a' b')
    (hα : ∀ t, (α t).1 ∈ cableHalf hf hfτ hq hpq s) (β : Path a'.1 b'.1)
    (hβ : ∀ t, β t ∈ seamTorus hf hfτ hq hpq)
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ η : Path a' b', (∀ t, (η t).1 ∈ seamTorus hf hfτ hq hpq) ∧ α.Homotopic η := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  choose z hz using hβ
  have hzc : Continuous z := (isEmbedding_seamTorus hf hfτ hq hpq).isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hz] using β.continuous)
  have hbt : ∀ z : Torus, (hτ.isTubeFamily.boundaryTorus () z : X) =
      (bicollar hf hfτ hq hpq (z, ⟨0, by simp⟩) : X) := fun z => by
    rw [coe_boundaryTorus hτ hfτ]
    simp [bicollar, radialPoint]
  cases s
  · -- in the cable space the rotation keeps the torus
    obtain ⟨x, y, γ, hγ⟩ := S.exists_levelPath hf hfτ hq hpq α hα
      fun z => S.mem_levelPart_of_mem_glued hf hfτ hq hpq hX hk
    have hιC := isEmbedding_fromSpace hf hfτ hq1 hpq
    let B : I → space p q := fun t => ⟨radialPoint (z t, ⟨0, by simp⟩),
      (radialPoint_mem_iff hq _).2 le_rfl⟩
    have hB : ∀ t, fromSpace hf hfτ hq1 hpq (B t) = β t := fun t => (Subtype.ext rfl).trans (hz t)
    have hB0 : B 0 = x.1 :=
        hιC.injective ((hB 0).trans (by rw [β.source, ← α.source, hγ 0, γ.source]))
    have hB1 : B 1 = y.1 :=
        hιC.injective ((hB 1).trans (by rw [β.target, ← α.target, hγ 1, γ.target]))
    let β' : Path x.1 y.1 := ⟨⟨B, by
      have : Continuous fun t => radialPoint (z t, ⟨0, by simp⟩) := by unfold radialPoint; fun_prop
      exact this.subtype_mk _⟩, hB0, hB1⟩
    have ea : fromSpace hf hfτ hq1 hpq x.1 = a'.1 := by rw [← α.source, hγ 0, γ.source]
    have eb : fromSpace hf hfτ hq1 hpq y.1 = b'.1 := by rw [← α.target, hγ 1, γ.target]
    have hh : (γ.map continuous_subtype_val).Homotopic β' :=
      homotopic_of_isPi1Injective_range hιC h₂ _ _ (by
        convert hαβ.pathCast ea eb using 1 <;> ext t
        · exact congrArg Subtype.val (hγ t).symm
        · exact congrArg Subtype.val (hB t))
    obtain ⟨η, hη, hγη⟩ : ∃ η : Path x y, (∀ t, ‖((η t).1.1.2 : ℂ)‖ = 1) ∧ γ.Homotopic η :=
      FlowLevel.exists_path_homotopic
      (φ := (rotation p q).restrict (isInvariant_space p q))
      (c := ((q * (S.numCircles * (p - q * a)) : ℤ) : ℝ)) (A := {x : space p q | ‖x.1.2‖ = 1})
      (Int.cast_ne_zero.2 (S.levelRate_ne_zero hq hk))
      (levelMap_rotation p q _ _)
      (fun t x hx => by
        show ‖((rotation p q) t x.1).2‖ = 1
        simpa [rotation] using hx)
      γ β' (fun t => by
        show ‖(radialPoint _).2‖ = 1
        rw [norm_radialPoint]
        simp) hh
    let F : C(S.levelPart p q, S.glued hf hfτ hq hpq) :=
      ⟨fun y => ⟨fromSpace hf hfτ hq1 hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩,
        ((hιC.continuous.comp continuous_subtype_val)).subtype_mk _⟩
    refine ⟨(η.map F.continuous).cast (Subtype.ext ea.symm) (Subtype.ext eb.symm), fun t => ?_, ?_⟩
    · have hn : ‖(η t).1.1.2‖ = 1 := hη t
      refine ⟨((η t).1.1.1, ⟨(η t).1.1.2, mem_sphere_zero_iff_norm.2 hn⟩), Subtype.ext ?_⟩
      simp [bicollar, radialPoint]
      rfl
    · convert (hγη.map F).pathCast (Subtype.ext ea.symm) (Subtype.ext eb.symm) using 1
      ext t
      exact congrArg Subtype.val (hγ t)
  · -- a copy is moved to the surface
    obtain ⟨j, x, y, γ, hγ⟩ := S.exists_copyPath hf hfτ hq hpq α hα
    have hιX := isEmbedding_fromCompanion (τ := τ) (p := p) hq1
    let φ : C(S.carrier, knotExterior τ) :=
      ⟨fun x => S.copiesWidth q ((x, j), ⟨0, by simp⟩),
        (S.isOpenEmbedding_copiesWidth q).continuous.comp (by fun_prop)⟩
    let B : I → knotExterior τ := fun t => hτ.isTubeFamily.boundaryTorus () (z t)
    have hB : ∀ t, fromCompanion hq1 (B t) = β t := fun t =>
      (Subtype.ext (hbt (z t))).trans (hz t)
    have ea : fromCompanion hq1 (φ x) = a'.1 := by rw [← α.source, hγ 0, γ.source]; rfl
    have eb : fromCompanion hq1 (φ y) = b'.1 := by rw [← α.target, hγ 1, γ.target]; rfl
    have hB0 : B 0 = φ x := hιX.injective ((hB 0).trans (β.source.trans ea.symm))
    have hB1 : B 1 = φ y := hιX.injective ((hB 1).trans (β.target.trans eb.symm))
    let β' : Path (φ x) (φ y) :=
      ⟨⟨B, by
        rw [show B = fun t => S.collar (z t, ⟨0, by simp⟩) from funext fun t =>
            (S.collar_zero _).symm]
        exact S.isOpenEmbedding_collar.continuous.comp (hzc.prodMk continuous_const)⟩, hB0, hB1⟩
    have hh : (γ.map φ.continuous).Homotopic β' :=
      homotopic_of_isPi1Injective_range hιX h₁ _ _ (by
        convert hαβ.pathCast ea eb using 1 <;> ext t
        · exact congrArg Subtype.val (hγ t).symm
        · exact congrArg Subtype.val (hB t))
    let K := S.copyShift q j
    have hxT : (x : knotExterior τ) ∈ range (hτ.isTubeFamily.boundaryTorus ()) :=
      (S.copyPoint_mem_torus_iff hX).1 ⟨z 0, hB0⟩
    have hyT : (y : knotExterior τ) ∈ range (hτ.isTubeFamily.boundaryTorus ()) :=
      (S.copyPoint_mem_torus_iff hX).1 ⟨z 1, hB1⟩
    obtain ⟨η, hη, hγη⟩ := hbd x y γ ((K.evalAt x).trans (β'.trans (K.evalAt y).symm))
      (fun t => by
        have hK : ∀ (x : S.carrier),
            (x : knotExterior τ) ∈ range (hτ.isTubeFamily.boundaryTorus ()) →
            ∀ u, K.evalAt x u ∈ range (hτ.isTubeFamily.boundaryTorus ()) := fun x hx u =>
          (S.width_mem_torus_iff hX x _).2 hx
        rw [Path.trans_apply]
        split_ifs
        · exact hK x hxT _
        · rw [Path.trans_apply]
          split_ifs
          exacts [⟨_, rfl⟩, hK y hyT _])
      (by
        rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          ← Path.Homotopic.Quotient.eq.2 hh, ← Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt K γ),
          Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl])
    let F : C(S.carrier, S.glued hf hfτ hq hpq) :=
      ⟨fun x => ⟨S.copyPoint hq (x, j), Or.inl (mem_range_self _)⟩,
        ((S.isEmbedding_copyPoint hq).continuous.comp (by fun_prop)).subtype_mk _⟩
    refine ⟨(η.map F.continuous).cast (Subtype.ext ea.symm) (Subtype.ext eb.symm), fun t => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := (S.copyPoint_mem_torus_iff hX (j := j)).2 (hη t)
      exact ⟨w, Subtype.ext ((hbt w).symm.trans (congrArg Subtype.val hw))⟩
    · convert (hγη.map F).pathCast (Subtype.ext ea.symm) (Subtype.ext eb.symm) using 1
      ext t
      exact congrArg Subtype.val (hγ t)

include hX hk h₁ h₂ hbd in
/-- A path in the glued surface that is homotopic in the exterior of the cable into one part is
homotopic in the surface into that part. -/
theorem exists_path_homotopic_half {s : Bool} {a' b' : S.glued hf hfτ hq hpq} (α : Path a' b')
    (β : Path a'.1 b'.1) (hβ : ∀ t, β t ∈ cableHalf hf hfτ hq hpq s)
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ γ : Path a' b', (∀ t, (γ t).1 ∈ cableHalf hf hfτ hq hpq s) ∧ α.Homotopic γ := by
  have hτ' : IsTube (cableTube τ p q (one_le_two.trans hq)) := isTube_cableTube _ hf hfτ hpq
  have := hτ'.pathConnectedSpace_knotExterior
  have := hτ'.locallyPathConnectedSpace_knotExterior
  obtain ⟨E, _, π, hπ, hsurj, _, _⟩ :=
    exists_simplyConnected_covering (exists_nullLoops_nhds_knotExterior hX hτ')
  have : LocallyPathConnectedSpace Circle :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective |>.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (seamTorus hf hfτ hq hpq) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph
      (isEmbedding_seamTorus hf hfτ hq hpq).toHomeomorph.symm.isLocalHomeomorph
  refine SeamPaths.exists_path_homotopic (e := S.seamMap hf hfτ hq hpq)
    (H := cableHalf hf hfτ hq hpq) (C := seamTorus hf hfτ hq hpq)
    (isClosed_cableHalf hf hfτ hq hpq hτ) (cableHalf_union hf hfτ hq hpq)
    (cableHalf_inter_subset hf hfτ hq hpq hτ) (S.isOpenEmbedding_seamMap hf hfτ hq hpq) ?_ ?_
    (isCompact_range (isEmbedding_seamTorus hf hfτ hq hpq).continuous)
    (isOpenEmbedding_seamCollar hf hfτ hq hpq) (seamCollar_zero hf hfτ hq hpq)
    (fun s z hz => seamCollar_mem_half_iff hf hfτ hq hpq s hz) hπ
    (S.exists_path_in_seamTorus hf hfτ hq hpq hX hk h₁ h₂ hbd) hsurj α β hβ hαβ
  · rintro ⟨w, hw⟩ ⟨z, hz : _ = w⟩
    refine S.mem_range_seamMap_of_mem hf hfτ hq hpq (z := ⟨w, hw⟩) ?_ ?_
    · obtain ⟨m, hm⟩ := (bicollar_mem_half_iff hf hfτ hq hpq true (z, ⟨0, by simp⟩)).2 (by simp)
      rcases hw with h | ⟨y, hy, e⟩
      · exact h
      · exact e ▸ S.fromSpace_mem_range_copyPoint hf hfτ hq hpq (y := ⟨y, hy⟩)
          ((hm.trans hz).trans e.symm)
    · obtain ⟨m, hm⟩ := (bicollar_mem_half_iff hf hfτ hq hpq false (z, ⟨0, by simp⟩)).2 (by simp)
      exact ⟨m, S.mem_levelPart_of_mem_glued hf hfτ hq hpq hX hk ((hm.trans hz).symm ▸ hw),
        hm.trans hz⟩
  · intro s w hw
    rcases le_or_gt 0 (w.2 : ℝ) with h | h
    · rcases h.eq_or_lt with h0 | hpos
      · have hi : w = (w.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext h0.symm)
        rw [hi, S.seamMap_of_nonneg hf hfτ hq hpq _ le_rfl]
        cases s
        · rw [S.copyPoint_seamUpper_zero hf hfτ hq hpq]
          exact mem_range_self _
        · exact mem_range_self _
      · obtain rfl : s = true := by
          cases s
          · simp [SeamPaths.sideSign] at hw; linarith
          · rfl
        rw [S.seamMap_of_nonneg hf hfτ hq hpq w h]
        exact mem_range_self _
    · obtain rfl : s = false := by
        cases s
        · rfl
        · simp [SeamPaths.sideSign] at hw; linarith
      rw [S.seamMap_of_neg hf hfτ hq hpq w h]
      exact mem_range_self _

include hX hk h₁ h₂ hbd in
/-- The glued surface is injective on fundamental groups. -/
theorem isPi1Injective_glued (hS : IsPi1Injective S.carrier) :
    IsPi1Injective (S.glued hf hfτ hq hpq) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  intro x
  refine (fundamentalGroup_map_injective_iff _ x).2 fun l hl => ?_
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  have hl' : (l.map continuous_subtype_val).Homotopic (Path.refl x.1) :=
    Path.Homotopic.Quotient.eq.1 hl
  obtain ⟨s, hs⟩ := SeamPaths.mem_or_mem (cableHalf_union hf hfτ hq hpq) x.1
  obtain ⟨γ, hγ, hlγ⟩ := S.exists_path_homotopic_half hf hfτ hq hpq hX hk h₁ h₂ hbd l _
    (fun _ => hs) hl'
  have hγ' : (γ.map continuous_subtype_val).Homotopic (Path.refl x.1) :=
    (hlγ.map ⟨Subtype.val, continuous_subtype_val⟩).symm.trans hl'
  rw [Path.Homotopic.Quotient.eq.2 hlγ, ← Path.Homotopic.Quotient.mk_refl]
  refine Path.Homotopic.Quotient.eq.2 ?_
  cases s
  · obtain ⟨u, v, η, hη⟩ := S.exists_levelPath hf hfτ hq hpq γ hγ
      fun z => S.mem_levelPart_of_mem_glued hf hfτ hq hpq hX hk
    have hιC := isEmbedding_fromSpace hf hfτ hq1 hpq
    have eu : fromSpace hf hfτ hq1 hpq u.1 = x.1 := by rw [← η.source, ← hη 0, γ.source]
    obtain rfl : v = u := Subtype.ext (hιC.injective (by
      rw [eu, ← η.target, ← hη 1, γ.target]))
    have h := homotopic_of_isPi1Injective_range hιC h₂ (η.map continuous_subtype_val)
      (Path.refl v.1) (by
        convert hγ'.pathCast eu eu using 1 <;> ext t
        · exact congrArg Subtype.val (hη t).symm
        · exact congrArg Subtype.val eu)
    have hnull := (fundamentalGroup_map_injective_iff _ v).1
      (isPi1Injective_level p q hq1 (mul_ne_zero (by exact_mod_cast S.numCircles_pos.ne') hk) _ _ v)
      (.mk η) (Path.Homotopic.Quotient.eq.2 h)
    let F : C(S.levelPart p q, S.glued hf hfτ hq hpq) :=
      ⟨fun y => ⟨fromSpace hf hfτ hq1 hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩,
        (hιC.continuous.comp continuous_subtype_val).subtype_mk _⟩
    convert ((Path.Homotopic.Quotient.eq.1 hnull).map F).pathCast
      (Subtype.ext eu.symm) (Subtype.ext eu.symm) using 1 <;> ext t
    · exact congrArg Subtype.val (hη t)
    · exact congrArg Subtype.val eu.symm
  · obtain ⟨j, u, v, η, hη⟩ := S.exists_copyPath hf hfτ hq hpq γ hγ
    have hιX := isEmbedding_fromCompanion (τ := τ) (p := p) hq1
    let φ : C(S.carrier, knotExterior τ) :=
      ⟨fun x => S.copiesWidth q ((x, j), ⟨0, by simp⟩),
        (S.isOpenEmbedding_copiesWidth q).continuous.comp (by fun_prop)⟩
    have eu : S.copyPoint (p := p) hq (u, j) = x.1 := by rw [← η.source, ← hη 0, γ.source]
    obtain rfl : v = u := congrArg Prod.fst ((S.isEmbedding_copyPoint hq).injective
      (show S.copyPoint (p := p) hq (v, j) = S.copyPoint hq (u, j) by
        rw [eu, ← η.target, ← hη 1, γ.target]))
    have eu' : fromCompanion hq1 (φ v) = x.1 := eu
    have h := homotopic_of_isPi1Injective_range hιX h₁ (η.map φ.continuous) (Path.refl (φ v)) (by
      convert hγ'.pathCast eu' eu' using 1 <;> ext t
      · exact congrArg Subtype.val (hη t).symm
      · exact congrArg Subtype.val eu')
    have hnull := (fundamentalGroup_map_injective_iff φ v).1
      (fundamentalGroup_map_injective_of_homotopic ⟨S.copyShift q j⟩ (hS v))
      (.mk η) (Path.Homotopic.Quotient.eq.2 h)
    let F : C(S.carrier, S.glued hf hfτ hq hpq) :=
      ⟨fun x => ⟨S.copyPoint hq (x, j), Or.inl (mem_range_self _)⟩,
        ((S.isEmbedding_copyPoint hq).continuous.comp (by fun_prop)).subtype_mk _⟩
    convert ((Path.Homotopic.Quotient.eq.1 hnull).map F).pathCast
      (Subtype.ext eu.symm) (Subtype.ext eu.symm) using 1 <;> ext t
    · exact congrArg Subtype.val (hη t)
    · exact congrArg Subtype.val eu.symm

include hX hk h₁ h₂ hbd in
/-- A path in the glued surface that is homotopic into the boundary torus of the cable is
homotopic in the surface into the boundary of the surface. -/
theorem exists_path_homotopic_boundary_glued {a' b' : S.glued hf hfτ hq hpq} (α : Path a' b')
    (β : Path a'.1 b'.1)
    (hβ : ∀ t, β t ∈
      range ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ()))
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ γ : Path a' b', (∀ t, (γ t).1 ∈
      range ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ())) ∧
      α.Homotopic γ := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hιC := isEmbedding_fromSpace hf hfτ hq1 hpq
  have hrim : ∀ t, ∃ y : space p q, fromSpace hf hfτ hq1 hpq y = β t := fun t => by
    obtain ⟨z, hz⟩ := hβ t
    refine ⟨⟨_, (collarPoint_mem (p := p) hq1 (z, ⟨0, by simp⟩)).1⟩,
      Subtype.ext ((Eq.trans ?_ (cableTube_apply hq1 hfτ _).symm).trans (congrArg Subtype.val hz))⟩
    simp [fromSpace, collarPoint, SolidTorus.boundaryMap]
  obtain ⟨γ, hγ, hαγ⟩ := S.exists_path_homotopic_half hf hfτ hq hpq hX hk h₁ h₂ hbd (s := false)
    α β hrim hαβ
  obtain ⟨u, v, η, hη⟩ := S.exists_levelPath hf hfτ hq hpq γ hγ
    fun z => S.mem_levelPart_of_mem_glued hf hfτ hq hpq hX hk
  choose B hB using hrim
  have hBc : Continuous B := hιC.isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hB] using β.continuous)
  have eu : fromSpace hf hfτ hq1 hpq u.1 = a'.1 := by rw [← η.source, ← hη 0, γ.source]
  have ev : fromSpace hf hfτ hq1 hpq v.1 = b'.1 := by rw [← η.target, ← hη 1, γ.target]
  let β' : Path u.1 v.1 := ⟨⟨B, hBc⟩, hιC.injective ((hB 0).trans (β.source.trans eu.symm)),
    hιC.injective ((hB 1).trans (β.target.trans ev.symm))⟩
  have hh : (η.map continuous_subtype_val).Homotopic β' :=
    homotopic_of_isPi1Injective_range hιC h₂ _ _ (by
      convert ((hαγ.map ⟨Subtype.val, continuous_subtype_val⟩).symm.trans hαβ).pathCast eu ev
        using 1 <;> ext t
      · exact congrArg Subtype.val (hη t).symm
      · exact congrArg Subtype.val (hB t))
  obtain ⟨δ, hδ, hηδ⟩ : ∃ δ : Path u v,
      (∀ t, ‖orbitCoord p q (δ t).1.1 - 1‖ = 1 / 2) ∧ η.Homotopic δ :=
    FlowLevel.exists_path_homotopic
    (φ := (rotation p q).restrict (isInvariant_space p q))
    (c := ((q * (S.numCircles * (p - q * a)) : ℤ) : ℝ))
    (A := {x : space p q | ‖orbitCoord p q x.1 - 1‖ = 1 / 2})
    (Int.cast_ne_zero.2 (S.levelRate_ne_zero hq hk))
    (levelMap_rotation p q _ _)
    (fun t x hx => by
      show ‖orbitCoord p q (rotation p q t x.1) - 1‖ = 1 / 2
      rwa [orbitCoord_rotation])
    η β' (fun t => (fromSpace_mem_boundaryTorus_iff hf hfτ hq hpq (B t)).1 (by
      rw [hB t]
      exact hβ t)) hh
  let F : C(S.levelPart p q, S.glued hf hfτ hq hpq) :=
    ⟨fun y => ⟨fromSpace hf hfτ hq1 hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩,
      (hιC.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨(δ.map F.continuous).cast (Subtype.ext eu.symm) (Subtype.ext ev.symm),
    fun t => (fromSpace_mem_boundaryTorus_iff hf hfτ hq hpq (δ t).1).2 (hδ t), hαγ.trans ?_⟩
  convert (hηδ.map F).pathCast (Subtype.ext eu.symm) (Subtype.ext ev.symm) using 1
  ext t
  exact congrArg Subtype.val (hη t)

end StraightSurface

end Canon.CableSurface

end
