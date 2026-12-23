/-
Moving families of discs as isotopies of strips of the plane.
-/
import Canon.Lemmas.RibbonGraph.Surface.Collar
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.OpenSurface
import Canon.Published5.SkeinDiscs

/-!
# Moving discs as moving strips

A family of `r` disjoint discs in a surface is an embedding of `r` disjoint strips of the plane.  So
a moving family is an isotopy of embeddings of one surface, which acts on ribbon diagrams.

## Main definitions

* `Links5.SkeinDiscs.strips`, `Links5.SkeinDiscs.stripMap`: the strips and a moving family on them.
* `Links5.SkeinDiscs.stripPoints`: one coloured point in the middle of each strip.

## Main results

* `Links5.SkeinDiscs.isEmbeddingIsotopy_stripMap`: a smoothly moving family is an isotopy.
* `Links5.SkeinDiscs.image_stripPoints`: it takes the middles of the strips to the points in the
  discs.
-/

open CategoryTheory Set Filter Topology Function TopologicalSpace RibbonGraphB
open Published5.SkeinDiscs (DiscFamily)
open scoped Manifold ContDiff

noncomputable section

namespace Links5.SkeinDiscs

universe v u

variable {r : ℕ}

/-- The strips around the first `r` vertical lines with integral coordinate. -/
def strips (r : ℕ) : Opens (ℝ × ℝ) :=
  ⟨⋃ i : Fin r, {p | |p.1 - i| < 1 / 2}, isOpen_iUnion fun i =>
    isOpen_lt (by fun_prop) continuous_const⟩

/-- The strip around a point. -/
def stripIndex (p : strips r) : Fin r :=
  (mem_iUnion.1 p.2).choose

theorem abs_sub_stripIndex (p : strips r) : |p.1.1 - stripIndex p| < 1 / 2 :=
  (mem_iUnion.1 p.2).choose_spec

theorem stripIndex_eq {p : strips r} {i : Fin r} (h : |p.1.1 - i| < 1 / 2) :
    stripIndex p = i := by
  have h2 := abs_sub_stripIndex p
  rw [abs_lt] at h h2
  have h3 : ((stripIndex p : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
  have h4 : ((i : ℕ) : ℝ) < (stripIndex p : ℕ) + 1 := by linarith
  norm_cast at h3 h4
  exact Fin.ext (by omega)

theorem eventually_stripIndex_eq (p : strips r) : ∀ᶠ q in 𝓝 p, stripIndex q = stripIndex p :=
  (((continuous_fst.comp continuous_subtype_val).sub continuous_const).abs.continuousAt.eventually
    (gt_mem_nhds (abs_sub_stripIndex p))).mono fun _ => stripIndex_eq

/-- The translation of a strip to the strip around the centre of the unit square. -/
def stripShift (i : Fin r) : ℝ × ℝ :=
  (1 / 2 - i, 0)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A moving family of discs on the strips. -/
def stripMap (σ : ℝ → Fin r → ℝ × ℝ → M) (t : ℝ) (p : strips r) : M :=
  σ t (stripIndex p) (p.1 + stripShift (stripIndex p))

variable {σ : ℝ → Fin r → ℝ × ℝ → M}
  (hσ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    fun z : ℝ × (ℝ × ℝ) => σ z.1 i z.2)

include hσ in
theorem contMDiff_stripMap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    fun z : ℝ × strips r => stripMap σ z.1 z.2 := by
  rintro ⟨t, p⟩
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : ℝ × strips r => σ z.1 (stripIndex p) (z.2.1 + stripShift (stripIndex p)) :=
    (hσ _).comp (contMDiff_fst.prodMk
      ((contDiff_id.add contDiff_const).contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)))
  refine (h _).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_stripIndex_eq p)] with z hz
  rw [stripMap, hz]

theorem mfderiv_subtypeVal (W : Opens (ℝ × ℝ)) (x : W) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) x =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [((contMDiff_subtype_val (n := ∞)) x).mdifferentiableAt (by simp) |>.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  refine (Filter.EventuallyEq.fderiv_eq (f := id) ?_).trans fderiv_id
  filter_upwards [(Opens.chartAt_subtype_val_symm_eventuallyEq W (x := x)).symm] with z hz
  exact hz

include hσ in
theorem mfderiv_stripMap (t : ℝ) (p : strips r) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (stripMap σ t) p =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t (stripIndex p)) (p.1 + stripShift (stripIndex p)) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (σ t (stripIndex p)) :=
    (hσ _).comp (contMDiff_const.prodMk contMDiff_id)
  have h : stripMap σ t =ᶠ[𝓝 p]
      (fun q => σ t (stripIndex p) (q + stripShift (stripIndex p))) ∘ Subtype.val := by
    filter_upwards [eventually_stripIndex_eq p] with q hq
    rw [stripMap, hq]
    rfl
  refine h.mfderiv_eq.trans ((mfderiv_comp p
    ((contMDiff_comp_add_const hs _).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp))).trans ?_)
  rw [mfderiv_subtypeVal]
  exact (ContinuousLinearMap.comp_id _).trans (mfderiv_comp_add_const hs _ _)

variable {U : Opens M} (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e : DiscFamily r U, e.map = σ t)

include hσ h in
/-- A moving family of discs is an isotopy of the strips. -/
theorem isEmbeddingIsotopy_stripMap :
    IsEmbeddingIsotopy (stripMap σ) (⊤ : Opens (strips r)) U where
  contMDiff := contMDiff_stripMap hσ
  mapsTo t ht p _ := by
    obtain ⟨e, he⟩ := h t ht
    rw [stripMap, ← he]
    exact e.mem _ _
  injOn t ht p _ q _ hpq := by
    obtain ⟨e, he⟩ := h t ht
    rw [stripMap, stripMap, ← he] at hpq
    obtain ⟨h1, h2⟩ := e.injective _ _ _ _ hpq
    rw [h1] at h2
    exact Subtype.ext (add_right_cancel h2)
  det_pos t ht p _ := by
    obtain ⟨e, he⟩ := h t ht
    rw [mfderiv_stripMap hσ, ← he]
    exact e.det_pos _ _

variable {C : Type u}

/-- The middle of a strip. -/
def stripCentre (i : Fin r) : strips r :=
  ⟨(i, 1 / 2), mem_iUnion.2 ⟨i, by simp⟩⟩

theorem stripIndex_stripCentre (i : Fin r) : stripIndex (stripCentre i) = i :=
  stripIndex_eq (by simp [stripCentre])

/-- One coloured point in the middle of each strip. -/
def stripPoints (X : Fin r → C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (strips r)) C where
  pts := range fun i =>
    ((⟨stripCentre i, (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (strips r)), X i, true)
  finite := finite_range _
  mem_surface _ _ := trivial
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    exact fun h => one_ne_zero (congrArg Prod.fst h : (1 : ℝ) = 0)
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    obtain rfl : i = j := by
      rw [← stripIndex_stripCentre i, ← stripIndex_stripCentre j]
      exact congrArg stripIndex h
    rfl

include hσ in
/-- The framed middle of a strip goes to the framed centre of the disc. -/
theorem tangentMap_stripMap (t : ℝ) (i : Fin r) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (stripMap σ t)
        (⟨stripCentre i, (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (strips r)) =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t i)
        (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
  have key : ∀ (j : Fin r) (q : ℝ × ℝ), j = i → q = (1 / 2, 1 / 2) →
      (⟨σ t j q, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t j) q : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) M) = tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t i)
          (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
    rintro _ _ rfl rfl
    rfl
  refine Eq.trans ?_ (key _ ((stripCentre i).1 + stripShift (stripIndex (stripCentre i)))
    (stripIndex_stripCentre i)
      (by rw [stripIndex_stripCentre]; simp [stripCentre, stripShift]))
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => (⟨stripMap σ t (stripCentre i), L (1, 0)⟩ :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) (mfderiv_stripMap hσ t (stripCentre i))

/-- The images of the middles of the strips are the points of the family of discs. -/
theorem image_stripPoints {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (e : DiscFamily r U) (he : e.map = σ t)
    (X : Fin r → C) :
    (isEmbeddingIsotopy_stripMap hσ h).image ht (stripPoints X) = e.points X := by
  refine SurfaceBoundary.ext_pts ?_
  show (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (strips r) × C × Bool =>
    (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (stripMap σ t) z.1, z.2)) '' range _ = range _
  rw [← range_comp]
  refine congrArg range (funext fun i => ?_)
  rw [he]
  exact Prod.ext (tangentMap_stripMap hσ t i) rfl

end Links5.SkeinDiscs
