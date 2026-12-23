/-
Positive numberings of the tetrahedra of an H-triangulation.
-/
import Canon.Lemmas.Ptolemy.Relabelling
import Canon.Lemmas.RelativeModular.StateSum.Basic.Data
import Canon.Lemmas.TuraevViro.GluedTetrahedra

/-!
# Positive numberings

A numbering of the vertices of a tetrahedron is positive exactly when the coordinates at the last
three vertices give a map of local sign one at the barycentre. Positive numberings exist, two of
them differ by even permutations and two glued tetrahedra induce opposite orders on their face.

## Main results

* `TuraevViro.HTriangulation.isPositiveNumbering_iff_hasLocalSign`.
* `TuraevViro.HTriangulation.exists_isPositiveNumbering`: positive numberings exist.
* `TuraevViro.HTriangulation.IsPositiveNumbering.sign_inv_mul`: they differ by even permutations.
* `TuraevViro.HTriangulation.IsPositiveNumbering.sign_gluing`: glued faces have opposite orders.
-/

noncomputable section

open Set Topology Filter Ptolemy Module
open scoped Manifold

namespace TuraevViro.HTriangulation

theorem det_reflectMatrix_eq_sign : ∀ (σ : Equiv.Perm (Fin 4)) (a : Fin 4),
    (reflectMatrix σ a).det = -(Equiv.Perm.sign σ : ℤ) := by
  simp only [Matrix.det_fin_three]
  decide +kernel

/-- The barycentre in the coordinates at the labels `1, 2, 3`. -/
def barycentre : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ => 1 / 4

theorem simplexPoint_barycentre (c : Fin 4) : simplexPoint barycentre c = 1 / 4 :=
  congrFun (simplexPoint_toLp (x := fun _ : Fin 4 => (1 / 4 : ℝ))
    (by norm_num [Fin.sum_univ_four])) c

theorem barycentre_mem_openTetrahedron : barycentre ∈ openTetrahedron := fun i => by
  rw [simplexPoint_barycentre]
  norm_num

variable {M : Type*} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)

/-- The point of the tetrahedron `t` with the coordinates `x`. -/
def pointWith (t : H.tri.Tet) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    truncatedTetrahedron (H.tri.ideal t) :=
  ⟨x, hx, fun b hb => (H.quasiRegular.1 t b hb).elim⟩

open Classical in
/-- The map of the tetrahedron `t` in the coordinates at the last three vertices of `σ`. -/
def numberingMap (t : H.tri.Tet) (σ : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) : M :=
  if h : simplexPoint y ∘ σ.symm ∈ stdSimplex ℝ (Fin 4) then
    H.tri.tetrahedronMap t (H.pointWith t h)
  else H.vertexPoint t 0

variable {H}

theorem comp_symm_mem_stdSimplex (σ : Equiv.Perm (Fin 4)) {y : EuclideanSpace ℝ (Fin 3)}
    (h : simplexPoint y ∈ stdSimplex ℝ (Fin 4)) :
    simplexPoint y ∘ σ.symm ∈ stdSimplex ℝ (Fin 4) :=
  ⟨fun _ => h.1 _, (Equiv.sum_comp σ.symm (simplexPoint y)).trans h.2⟩

theorem numberingMap_of_mem (t : H.tri.Tet) (σ : Equiv.Perm (Fin 4))
    {y : EuclideanSpace ℝ (Fin 3)} (h : simplexPoint y ∈ stdSimplex ℝ (Fin 4)) :
    H.numberingMap t σ y =
      H.tri.tetrahedronMap t (H.pointWith t (comp_symm_mem_stdSimplex σ h)) :=
  dif_pos _

theorem continuous_tetrahedronMap (t : H.tri.Tet) : Continuous (H.tri.tetrahedronMap t) :=
  H.tri.homeo.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)

theorem continuousOn_numberingMap (t : H.tri.Tet) (σ : Equiv.Perm (Fin 4)) :
    ContinuousOn (H.numberingMap t σ) {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let K := {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4)}
  have he : Continuous fun y : K => H.pointWith t (comp_symm_mem_stdSimplex σ y.2) :=
    Continuous.subtype_mk (continuous_pi fun i =>
      (continuous_apply (σ.symm i)).comp (continuous_simplexPoint.comp continuous_subtype_val)) _
  exact ((continuous_tetrahedronMap t).comp he).congr fun y => (numberingMap_of_mem t σ y.2).symm

theorem openTetrahedron_subset :
    openTetrahedron ⊆ {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4)} :=
  fun y hy => ⟨fun i => (hy i).le, sum_simplexPoint y⟩

theorem injOn_numberingMap (t : H.tri.Tet) (σ : Equiv.Perm (Fin 4)) :
    InjOn (H.numberingMap t σ) {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4)} := fun y hy z hz e => by
  rw [numberingMap_of_mem t σ hy, numberingMap_of_mem t σ hz] at e
  have := congrArg (fun p : truncatedTetrahedron (H.tri.ideal t) => (p : Fin 4 → ℝ) ∘ σ)
    (H.quasiRegular.2 t e)
  exact simplexPoint_injective (by simpa [pointWith, Function.comp_assoc] using this)

/-- A point inside a tetrahedron is the image of no other point. -/
theorem eq_of_tetrahedronMap_eq {t t' : H.tri.Tet} {p : truncatedTetrahedron (H.tri.ideal t)}
    {q : truncatedTetrahedron (H.tri.ideal t')} (hp : ∀ i, (p : Fin 4 → ℝ) i ≠ 0)
    (e : H.tri.tetrahedronMap t p = H.tri.tetrahedronMap t' q) : t' = t := by
  have h := (QuotInvariant.mk_eq_mk_iff_of_isolated (r := GlueStep H.tri.side H.tri.perm
    H.tri.ideal) (a := ⟨t, p⟩) (b := ⟨t', q⟩) ?_ ?_).1 (H.tri.homeo.injective e)
  · exact (congrArg Sigma.fst h).symm
  · rintro ⟨u, r⟩ ⟨f, rfl, h0, -⟩
    exact hp _ h0
  · rintro ⟨u, r⟩ ⟨f, rfl, h0, ht, hq⟩
    exact hp (H.tri.perm f (H.tri.side (f, false)).2)
      (by rw [hq]; simpa using h0)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π π' : H.tri.Tet → Equiv.Perm (Fin 4)}

theorem exists_hasLocalSign_numberingMap (o : Manifold.Orientation (𝓡 3) M) (t : H.tri.Tet)
    (σ : Equiv.Perm (Fin 4)) : ∃ s, o.HasLocalSign (H.numberingMap t σ) barycentre s :=
  Manifold.Orientation.exists_hasLocalSign (by norm_num) o isOpen_openTetrahedron
    ((continuousOn_numberingMap t σ).mono openTetrahedron_subset)
    ((injOn_numberingMap t σ).mono openTetrahedron_subset) barycentre_mem_openTetrahedron

theorem hasLocalSign_numberingMap_unique {t : H.tri.Tet} {σ : Equiv.Perm (Fin 4)} {s s' : ℤ}
    (h : o.HasLocalSign (H.numberingMap t σ) barycentre s)
    (h' : o.HasLocalSign (H.numberingMap t σ) barycentre s') : s = s' :=
  h.unique isOpen_openTetrahedron ((continuousOn_numberingMap t σ).mono openTetrahedron_subset)
    ((injOn_numberingMap t σ).mono openTetrahedron_subset) barycentre_mem_openTetrahedron h'

/-- The sign is the same at all points of the open tetrahedron. -/
theorem hasLocalSign_numberingMap {t : H.tri.Tet} {σ : Equiv.Perm (Fin 4)} {s : ℤ}
    (h : o.HasLocalSign (H.numberingMap t σ) barycentre s) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ openTetrahedron) : o.HasLocalSign (H.numberingMap t σ) y s :=
  h.of_isPreconnected (by norm_num) isOpen_openTetrahedron
    ((continuousOn_numberingMap t σ).mono openTetrahedron_subset)
    ((injOn_numberingMap t σ).mono openTetrahedron_subset) convex_openTetrahedron.isPreconnected
    subset_rfl barycentre_mem_openTetrahedron hy

/-- Relabelling by `τ` multiplies the sign by that of `τ`. -/
theorem hasLocalSign_numberingMap_mul {t : H.tri.Tet} {σ : Equiv.Perm (Fin 4)} {s : ℤ}
    (τ : Equiv.Perm (Fin 4)) (h : o.HasLocalSign (H.numberingMap t σ) barycentre s) :
    o.HasLocalSign (H.numberingMap t (σ * τ)) barycentre (Equiv.Perm.sign τ * s) := by
  have hb : permuteThrough τ barycentre = barycentre := permuteThrough_barycentre τ
  refine (hasLocalSign_comp_permuteThrough τ (hb ▸ h)).congr (Eventually.of_forall fun y => ?_)
  classical
  exact congrArg (fun x : Fin 4 → ℝ => if h : x ∈ stdSimplex ℝ (Fin 4) then
    H.tri.tetrahedronMap t (H.pointWith t h) else H.vertexPoint t 0)
    (show simplexPoint (permuteThrough τ y) ∘ σ.symm = simplexPoint y ∘ (σ * τ).symm by
      rw [simplexPoint_permuteThrough]; rfl)

/-- A numbering is positive exactly when in its coordinates the maps of the tetrahedra have sign
one at the barycentre. -/
theorem isPositiveNumbering_iff_hasLocalSign :
    H.tri.IsPositiveNumbering o π ↔
      ∀ t, o.HasLocalSign (H.numberingMap t (π t)) barycentre 1 := by
  refine forall_congr' fun t => ⟨fun ⟨g, A, hg, ho, hp⟩ => ?_, fun ⟨A, hA, hp⟩ => ?_⟩
  · have heq : g =ᶠ[𝓝 barycentre] H.numberingMap t (π t) := by
      filter_upwards [isOpen_openTetrahedron.mem_nhds barycentre_mem_openTetrahedron] with y hy
      rw [numberingMap_of_mem t _ (openTetrahedron_subset hy)]
      exact hg y _ fun i => by simp [pointWith, simplexPoint]
    refine Manifold.Orientation.HasLocalSign.congr ⟨A, Or.inl ⟨rfl, ?_⟩, hp⟩ heq
    rw [Basis.orientation_map, Basis.orientation_reindex] at ho
    exact ho.symm
  · refine ⟨H.numberingMap t (π t), A, fun y x hx => ?_, ?_, hp⟩
    · obtain rfl : y = WithLp.toLp 2 fun i => ((x : Fin 4 → ℝ) ∘ π t) i.succ := by
        ext i
        exact (hx i).symm
      have hs : simplexPoint (WithLp.toLp 2 fun i => ((x : Fin 4 → ℝ) ∘ π t) i.succ) =
          (x : Fin 4 → ℝ) ∘ π t :=
        simplexPoint_toLp ((Equiv.sum_comp (π t) (x : Fin 4 → ℝ)).trans x.2.1.2)
      rw [numberingMap_of_mem t _ (by rw [hs]; exact ⟨fun i => x.2.1.1 _,
        (Equiv.sum_comp (π t) (x : Fin 4 → ℝ)).trans x.2.1.2⟩)]
      congr 1
      refine Subtype.ext (funext fun c => ?_)
      show simplexPoint _ ((π t).symm c) = _
      rw [hs]
      simp
    · obtain ⟨-, e⟩ | ⟨h, -⟩ := hA
      · rw [Basis.orientation_map, Basis.orientation_reindex]
        exact e.symm
      · norm_num at h

/-- Every H-triangulation of an oriented manifold has a positive numbering. -/
theorem exists_isPositiveNumbering (H : HTriangulation M L) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ π, H.tri.IsPositiveNumbering o π := by
  have key : ∀ t, ∃ σ, o.HasLocalSign (H.numberingMap t σ) barycentre 1 := fun t => by
    obtain ⟨s, hs⟩ := exists_hasLocalSign_numberingMap o t 1
    rcases hs.eq_one_or_neg_one with rfl | rfl
    · exact ⟨1, hs⟩
    · refine ⟨1 * Equiv.swap 2 3, ?_⟩
      have := hasLocalSign_numberingMap_mul (Equiv.swap 2 3) hs
      simpa using this
  choose π hπ using key
  exact ⟨π, isPositiveNumbering_iff_hasLocalSign.2 hπ⟩

/-- An even relabelling of a positive numbering is positive. -/
theorem IsPositiveNumbering.mul_alternating (h : H.tri.IsPositiveNumbering o π)
    (τ : H.tri.Tet → alternatingGroup (Fin 4)) :
    H.tri.IsPositiveNumbering o fun t => π t * (τ t).1 := by
  rw [isPositiveNumbering_iff_hasLocalSign] at h ⊢
  intro t
  have := hasLocalSign_numberingMap_mul (τ t).1 (h t)
  rwa [Equiv.Perm.mem_alternatingGroup.1 (τ t).2, Units.val_one, one_mul] at this

/-- Two positive numberings differ by even permutations. -/
theorem IsPositiveNumbering.sign_inv_mul (h : H.tri.IsPositiveNumbering o π)
    (h' : H.tri.IsPositiveNumbering o π') (t : H.tri.Tet) :
    Equiv.Perm.sign ((π t)⁻¹ * π' t) = 1 := by
  rw [isPositiveNumbering_iff_hasLocalSign] at h h'
  have h1 := hasLocalSign_numberingMap_mul ((π t)⁻¹ * π' t) (h t)
  rw [mul_inv_cancel_left] at h1
  exact Units.ext ((mul_one _).symm.trans (hasLocalSign_numberingMap_unique h1 (h' t)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The two sides of a face are in different tetrahedra. -/
theorem side_fst_ne (H : HTriangulation M L) (f : H.tri.Face) :
    (H.tri.side (f, true)).1 ≠ (H.tri.side (f, false)).1 := fun e => by
  have ha : (H.tri.side (f, true)).2 ≠ (H.tri.side (f, false)).2 := fun e' => by
    simpa using H.tri.side.injective (Prod.ext e e')
  set a := (H.tri.side (f, false)).2
  let x : Fin 4 → ℝ := fun c => if c = a then 0 else 1 / 3
  have hx : x ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun c => by dsimp [x]; split_ifs <;> norm_num, ?_⟩
    exact (show ∀ b : Fin 4, ∑ c, (if c = b then (0 : ℝ) else 1 / 3) = 1 by
      intro b; fin_cases b <;> simp +decide [Fin.sum_univ_four] <;> norm_num) a
  have hx' : x ∘ (H.tri.perm f).symm ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun i => hx.1 _, (Equiv.sum_comp _ x).trans hx.2⟩
  have hglue : H.tri.tetrahedronMap _ (H.pointWith (H.tri.side (f, false)).1 hx) =
      H.tri.tetrahedronMap _ (H.pointWith (H.tri.side (f, true)).1 hx') :=
    congrArg H.tri.homeo (Quot.sound ⟨f, rfl, by simp [pointWith, x, a], rfl, rfl⟩)
  suffices key : ∀ t (_ : t = (H.tri.side (f, false)).1) (y : Fin 4 → ℝ)
      (hy : y ∈ stdSimplex ℝ (Fin 4)),
      H.tri.tetrahedronMap _ (H.pointWith (H.tri.side (f, false)).1 hx) =
        H.tri.tetrahedronMap _ (H.pointWith t hy) → y = x by
    have h := congrFun (key _ e _ hx' hglue) (H.tri.side (f, true)).2
    simp only [Function.comp_apply, ← H.tri.perm_apex, Equiv.symm_apply_apply] at h
    rw [H.tri.perm_apex] at h
    simp [x, a, ha] at h
  rintro t rfl y hy h
  exact (congrArg Subtype.val (H.quasiRegular.2 _ h)).symm

/-- The two tetrahedra at a face in the coordinates of the first. -/
def faceMap (H : HTriangulation M L) (π : H.tri.Tet → Equiv.Perm (Fin 4)) (f : H.tri.Face)
    (y : EuclideanSpace ℝ (Fin 3)) : M :=
  if 0 ≤ simplexPoint y ((π (H.tri.side (f, false)).1).symm (H.tri.side (f, false)).2) then
    H.numberingMap (H.tri.side (f, false)).1 (π (H.tri.side (f, false)).1) y
  else H.numberingMap (H.tri.side (f, true)).1 (π (H.tri.side (f, true)).1) (reflectThrough
    ((π (H.tri.side (f, true)).1)⁻¹ * H.tri.perm f * π (H.tri.side (f, false)).1)
    ((π (H.tri.side (f, false)).1).symm (H.tri.side (f, false)).2) y)

/-- Positive numberings induce opposite orders on the two sides of every face: carried by the
gluing to the other side, a positive numbering becomes negative. -/
theorem IsPositiveNumbering.sign_gluing (h : H.tri.IsPositiveNumbering o π) (f : H.tri.Face) :
    Equiv.Perm.sign
      ((π (H.tri.side (f, true)).1)⁻¹ * H.tri.perm f * π (H.tri.side (f, false)).1) = -1 := by
  rw [isPositiveNumbering_iff_hasLocalSign] at h
  set t := (H.tri.side (f, false)).1 with ht
  set t' := (H.tri.side (f, true)).1 with ht'
  set a := (π t).symm (H.tri.side (f, false)).2 with ha
  set ρ := (π t')⁻¹ * H.tri.perm f * π t with hρ
  have hg : ∀ y, faceMap H π f y = if 0 ≤ simplexPoint y a then H.numberingMap t (π t) y
      else H.numberingMap t' (π t') (reflectThrough ρ a y) := fun y => rfl
  have hx : Continuous fun y => simplexPoint y a :=
    (continuous_apply _).comp continuous_simplexPoint
  have hcont : ContinuousOn (faceMap H π f) (faceNhd a) := by
    refine ContinuousOn.congr ?_ fun y _ => hg y
    refine ContinuousOn.if (fun y hy => ?_) ?_ ?_
    · have h0 : simplexPoint y a = 0 :=
        ((frontier_le_subset_eq continuous_const hx) hy.2).symm
      rw [numberingMap_of_mem t _ (mem_domain_of_nonneg hy.1 h0.ge).1,
        numberingMap_of_mem t' _ (mem_domain_reflectThrough (σ := ρ) hy.1 h0.le).1]
      refine congrArg H.tri.homeo (Quot.sound ⟨f, rfl, h0, rfl, funext fun i => ?_⟩)
      simp [pointWith, simplexPoint_reflectThrough, reflectCoord_of_eq_zero h0, hρ,
        Equiv.Perm.inv_def, Equiv.Perm.mul_def]
    · exact (continuousOn_numberingMap t _).mono fun y hy =>
        (mem_domain_of_nonneg hy.1 ((isClosed_le continuous_const hx).closure_subset hy.2)).1
    · refine (continuousOn_numberingMap t' _).comp ?_ fun y hy => ?_
      · exact (((reflectLinear ρ a).continuous.add continuous_const).congr
          fun y => (reflectThrough_eq y).symm).continuousOn
      · refine (mem_domain_reflectThrough hy.1 ?_).1
        have hsub : closure {z | ¬0 ≤ simplexPoint z a} ⊆ {z | simplexPoint z a ≤ 0} :=
          closure_minimal (fun z hz => le_of_not_ge hz) (isClosed_le hx continuous_const)
        exact hsub hy.2
  have cross : ∀ y z : EuclideanSpace ℝ (Fin 3), y ∈ faceNhd a → z ∈ faceNhd a →
      0 ≤ simplexPoint y a → simplexPoint z a < 0 →
      H.numberingMap t (π t) y ≠ H.numberingMap t' (π t') (reflectThrough ρ a z) := by
    intro y z hy hz hy0 hz0 e
    have hR := reflectThrough_mem_openTetrahedron (σ := ρ) hz hz0
    rw [numberingMap_of_mem t _ (mem_domain_of_nonneg hy hy0).1,
      numberingMap_of_mem t' _ (openTetrahedron_subset hR)] at e
    exact side_fst_ne H f
      (eq_of_tetrahedronMap_eq (fun i => (hR ((π t').symm i)).ne') e.symm).symm
  have hinj : InjOn (faceMap H π f) (faceNhd a) := by
    intro y hy z hz e
    rw [hg, hg] at e
    split_ifs at e with hy0 hz0 hz0
    · exact injOn_numberingMap t _ (mem_domain_of_nonneg hy hy0).1
        (mem_domain_of_nonneg hz hz0).1 e
    · exact absurd e (cross y z hy hz hy0 (not_le.1 hz0))
    · exact absurd e.symm (cross z y hz hy hz0 (not_le.1 hy0))
    · have h1 := congrArg simplexPoint (injOn_numberingMap t' _
        (mem_domain_reflectThrough (σ := ρ) hy (not_le.1 hy0).le).1
        (mem_domain_reflectThrough (σ := ρ) hz (not_le.1 hz0).le).1 e)
      rw [simplexPoint_reflectThrough, simplexPoint_reflectThrough] at h1
      exact simplexPoint_injective (reflectCoord_injective h1)
  have hD : (reflectLinear ρ a).det = ((-Equiv.Perm.sign ρ : ℤˣ) : ℤ) := by
    rw [det_reflectLinear, det_reflectMatrix_eq_sign]
    simp
  have hne : (reflectLinear ρ a).det ≠ 0 := by
    rw [hD]
    exact_mod_cast (-Equiv.Perm.sign ρ).ne_zero
  let L' := (reflectLinear ρ a).toContinuousLinearEquivOfDetNeZero hne
  have eL : LinearMap.det L'.toLinearEquiv.toLinearMap = ((-Equiv.Perm.sign ρ : ℤˣ) : ℤ) := hD
  -- the far side
  set q := nearFacePoint a (-(1 / 48)) with hq
  have hqN : q ∈ faceNhd a := nearFacePoint_mem (by norm_num) (by norm_num)
  have hqa : simplexPoint q a < 0 := by simp [hq, simplexPoint_nearFacePoint]
  have hfar := hasLocalSign_numberingMap (h t')
      (reflectThrough_mem_openTetrahedron (σ := ρ) hqN hqa)
  rw [reflectThrough_eq] at hfar
  have hsq : o.HasLocalSign (faceMap H π f) q (((-Equiv.Perm.sign ρ : ℤˣ) : ℤ) * 1) := by
    refine (Manifold.Orientation.HasLocalSign.comp_linear_add L' _ ?_ hfar).congr ?_
    · rcases Int.units_eq_one_or (-Equiv.Perm.sign ρ) with hs | hs
      · exact Or.inl ⟨by rw [hs]; rfl, by rw [eL, hs]; norm_num⟩
      · exact Or.inr ⟨by rw [hs]; rfl, by rw [eL, hs]; norm_num⟩
    · filter_upwards [hx.continuousAt.eventually (gt_mem_nhds hqa)] with w hw
      rw [hg, if_neg hw.not_ge, reflectThrough_eq w]
      rfl
  -- the near side
  set p := nearFacePoint a (1 / 48) with hp
  have hpN : p ∈ faceNhd a := nearFacePoint_mem (by norm_num) (by norm_num)
  have hpT : p ∈ openTetrahedron := fun i => by
    rw [hp, simplexPoint_nearFacePoint]
    dsimp only
    split_ifs <;> norm_num
  have hsp : o.HasLocalSign (faceMap H π f) p 1 := by
    refine (hasLocalSign_numberingMap (h t) hpT).congr ?_
    filter_upwards [isOpen_openTetrahedron.mem_nhds hpT] with w hw
    rw [hg, if_pos (hw _).le]
  have hkey := hsp.unique isOpen_faceNhd hcont hinj hpN
    (hsq.of_isPreconnected (by norm_num) isOpen_faceNhd hcont hinj convex_faceNhd.isPreconnected
      subset_rfl hqN hpN)
  rw [mul_one] at hkey
  exact neg_eq_iff_eq_neg.1 (Units.ext hkey.symm : -Equiv.Perm.sign ρ = 1)

end TuraevViro.HTriangulation

end
