/-
Surfaces with parametrised boundary circles are pushed back along their collars.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.SameGraph
import Canon.Lemmas.Links5.Proofs.StringNet.ArcMove
import Canon.Lemmas.Links5.Proofs.StringNet.Ends
import Canon.Lemmas.Links5.Proofs.StringNet.Reparam
import Canon.Lemmas.Published5.StringNet.CollarChange
import Canon.Lemmas.Published5.StringNet.InsertionLegs

/-!
# Surfaces with parametrised boundary circles are pushed back along their collars

A surface with parametrised boundary circles is pushed back along the vertical legs by changes of
the height on its collars. A graph with vertical legs that is pushed back in this way, with its legs
continued down to their old ends, has the class of the graph.

## Main definitions

* `Links5.StringNet.lift`: the changes of the height.

## Main results

* `Links5.StringNet.isMove_of_isSurfaceEmbedding`: piecewise-linear embeddings are moves.
* `Links5.StringNet.exists_isSqueeze`: the surface is pushed back, and the class is kept.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData IsPLPath)
open Canon.StringNet (IsMove IsMoveFamily)
open FurtherTheorems.AnnularNets (Cylinder proj heightMap joinPath isPLPath_joinPath)
open Published5.StringNet

universe w s v u

section Moves

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S} {U : Set S}

/-- **A piecewise-linear embedding of an oriented surface into itself is a move.** -/
theorem isMove_of_isSurfaceEmbedding {Φ : S → S} (h : IsSurfaceEmbedding σ σ Φ)
    (hU : MapsTo Φ U U) : IsMove (topOrientation σ) U ∅ Φ where
  continuous := h.continuous
  injective := h.injective
  mapsTo := hU
  mapsTo_interior _ _ := mem_manifoldInterior _
  fixes _ hx := hx.elim
  positive g p hp := by
    obtain ⟨e, he, hx⟩ := σ.exists_chart (g p)
    have hc := h.continuous.comp_continuousOn e.continuousOn_symm
    have hi := h.injective.comp_injOn e.symm.injOn
    have ht : e.target ∈ 𝓝 (e (g p)) := e.open_target.mem_nhds (e.map_source hx)
    have h1 : (topOrientation σ).IsPositiveAt (Φ ∘ e.symm) (e (g p)) := by
      refine isPositiveAt_topOrientation e.open_target hc hi (e.map_source hx) fun e' he' hx' => ?_
      rw [comp_apply, e.left_inv hx] at hx'
      obtain ⟨u, hu, A, hA, hs⟩ := h.positive e he e' he' (g p) hx hx'
      refine ⟨e.target ∩ e.symm ⁻¹' u, inter_mem ht ((e.continuousAt_symm
        (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx])), A, hA, fun y hy => ?_⟩
      obtain ⟨a, ha, ea⟩ := hs _ hy.2
      exact ⟨a, ha, ea.trans (congrArg a (e.right_inv hy.1))⟩
    refine (Canon.SurfaceOrientation.IsPositiveAt.comp (f := e ∘ g) h1 (hp.2.2 e he hx)
      ((e.continuousAt hx).comp hp.2.1) ht hc hi).congr ?_
    filter_upwards [hp.2.1.eventually (e.open_source.eventually_mem hx)] with z hz
    exact congrArg Φ (e.left_inv hz)

end Moves

/-! ### The changes of the height -/

/-- The change of the height that lifts the height `-1` to `-1 + 5 s / 4` and moves nothing above
the height `1 / 2`, for `s` in `[0, 1]`. -/
def lift (s : ℝ) : ℝ ≃o ℝ :=
  maxIso (OrderIso.refl ℝ) (affineIso (α := 1 - 5 / 6 * projIcc (0 : ℝ) 1 zero_le_one s)
    (by linarith [(projIcc (0 : ℝ) 1 zero_le_one s).2.2])
    (5 / 12 * projIcc (0 : ℝ) 1 zero_le_one s))

theorem lift_apply (s y : ℝ) : lift s y =
    max y ((1 - 5 / 6 * projIcc (0 : ℝ) 1 zero_le_one s) * y +
      5 / 12 * projIcc (0 : ℝ) 1 zero_le_one s) :=
  rfl

theorem lift_of_le {s y : ℝ} (hy : 1 / 2 ≤ y) : lift s y = y := by
  rw [lift_apply, max_eq_left]
  nlinarith [mul_le_mul_of_nonneg_left hy (projIcc (0 : ℝ) 1 zero_le_one s).2.1]

theorem le_lift (s y : ℝ) : y ≤ lift s y :=
  le_max_left _ _

theorem lift_neg_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : lift s (-1) = -1 + 5 / 4 * s := by
  rw [lift_apply, projIcc_of_mem _ hs, max_eq_right] <;> linarith [hs.1]

theorem isCollarChange_lift (s : ℝ) : IsCollarChange (lift s) where
  hasPieces := .max hasPieces_refl (hasPieces_affineIso _ _)
  apply_of_le y hy := lift_of_le (by linarith)

/-- The change of the height that is `lift 1` above the circles and fixes the height `-1`. -/
def slip : ℝ ≃o ℝ :=
  minIso (lift 1) (maxIso (OrderIso.refl ℝ) (affineIso (α := 2) two_pos 1))

theorem slip_apply (y : ℝ) : slip y = min (lift 1 y) (max y (2 * y + 1)) :=
  rfl

theorem lift_one (y : ℝ) : lift 1 y = max y (y / 6 + 5 / 12) := by
  rw [lift_apply, projIcc_right]
  congr 1
  ring

theorem slip_of_nonneg {y : ℝ} (hy : 0 ≤ y) : slip y = lift 1 y := by
  rw [slip_apply, lift_one]
  exact min_eq_left (max_le (le_max_left _ _) (le_max_of_le_right (by linarith)))

theorem le_slip (y : ℝ) : y ≤ slip y :=
  le_min (le_lift 1 y) (le_max_left _ _)

theorem slip_neg_one : slip (-1) = -1 := by
  rw [slip_apply, lift_one]
  norm_num

theorem isCollarChange_slip : IsCollarChange slip where
  hasPieces := .min (isCollarChange_lift 1).hasPieces
    (.max hasPieces_refl (hasPieces_affineIso _ _))
  apply_of_le y hy := (slip_of_nonneg (by linarith)).trans (lift_of_le (by linarith))

theorem continuous_lift : Continuous fun p : ℝ × ℝ => lift p.1 p.2 := by
  have h : Continuous fun s : ℝ => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have h' := h.comp (continuous_fst (Y := ℝ))
  exact continuous_snd.max (((continuous_const.sub (continuous_const.mul h')).mul
    continuous_snd).add (continuous_const.mul h'))

section Collars

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S} {A : Type}
  (c : Collars σ A)

/-! ### The parts of the collars below a height -/

/-- The parts of the collars up to a height. -/
abbrev below (m : ℝ) : Set S :=
  ⋃ a, c.map a '' {x | x.2 ≤ m}

theorem map_mem_iUnion {P : Set ℝ} {a : A} {y : Cylinder} :
    c.map a y ∈ ⋃ b, c.map b '' {x | x.2 ∈ P} ↔ y.2 ∈ P := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨a, y, h, rfl⟩⟩
  obtain ⟨b, z, hz, e⟩ := mem_iUnion.1 h
  obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e
  exact hz

theorem map_mem_below {m : ℝ} {a : A} {y : Cylinder} : c.map a y ∈ below c m ↔ y.2 ≤ m :=
  map_mem_iUnion c (P := Iic m)

theorem notMem_below {m : ℝ} {x : S} (h : ∀ a, x ∉ range (c.map a)) : x ∉ below c m := fun hx =>
  let ⟨a, y, _, e⟩ := mem_iUnion.1 hx
  h a ⟨y, e⟩

/-- A change of the height moves these parts. -/
theorem image_shift (f : ℝ ≃o ℝ) (m : ℝ) : c.shift f '' (below c m)ᶜ = (below c (f m))ᶜ := by
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
    · rw [c.shift_map]
      exact fun h => hx ((map_mem_below c).2 (f.le_iff_le.1 ((map_mem_below c).1 h)))
    · rw [c.shift_of_forall _ h]
      exact notMem_below c h
  · intro hx
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
    · refine ⟨c.map a (heightMap f.symm y), fun h => hx ((map_mem_below c).2 ?_), ?_⟩
      · exact f.symm_apply_le.1 ((map_mem_below c).1 h)
      · rw [c.shift_map]
        exact congrArg (c.map a) (Prod.ext rfl (f.apply_symm_apply _))
    · exact ⟨x, notMem_below c h, c.shift_of_forall _ h⟩

/-- Above the circles the two changes of the height are the same. -/
theorem shift_slip {x : S} (h : ∀ a y, x = c.map a y → 0 ≤ y.2) :
    c.shift slip x = c.shift (lift 1) x := by
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx
  · rw [c.shift_map, c.shift_map]
    exact congrArg (c.map a) (Prod.ext rfl (slip_of_nonneg (h a y rfl)))
  · rw [c.shift_of_forall _ hx, c.shift_of_forall _ hx]

/-! ### The legs -/

section Legs

variable [Fintype A] {C : Type u} {W : A → CircleValue C} {p q : (ℝ → S) × C}

/-- The legs are vertical. -/
theorem exists_of_mem_legs (hp : p ∈ c.legs W) :
    ∃ (a : A) (x : ℝ), ∀ t, p.1 t = c.map a (proj ⟨x, 1 / 4 - 5 / 4 * t⟩) := by
  obtain ⟨a, -, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
  refine ⟨a, x.1, fun t => congrArg (c.map a) ((proj_lineMap _ _ _ t).trans ?_)⟩
  congr 2
  ring

/-- Legs with one lower end run alike. -/
theorem leg_eq_of_one (hp : p ∈ c.legs W) (hq : q ∈ c.legs W) (h : p.1 1 = q.1 1) (t : ℝ) :
    p.1 t = q.1 t := by
  obtain ⟨a, x, e⟩ := exists_of_mem_legs c hp
  obtain ⟨b, y, e'⟩ := exists_of_mem_legs c hq
  rw [e, e'] at h
  obtain ⟨rfl, hxy⟩ := c.eq_of_map_eq h
  rw [e, e']
  exact congrArg (c.map a) (Prod.ext (congrArg Prod.fst hxy :) rfl)

/-- The lower ends of the legs stay. -/
theorem shift_slip_one (hp : p ∈ c.legs W) : c.shift slip (p.1 1) = p.1 1 := by
  obtain ⟨a, x, e⟩ := exists_of_mem_legs c hp
  rw [e, c.shift_map]
  refine congrArg (c.map a) (Prod.ext rfl ?_)
  change slip (1 / 4 - 5 / 4 * 1) = 1 / 4 - 5 / 4 * 1
  rw [show (1 / 4 - 5 / 4 * 1 : ℝ) = -1 by norm_num, slip_neg_one]

end Legs

/-! ### The surface pushed back -/

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

theorem isOpen_iUnion_image {P : Set ℝ} (hP : IsOpen P) :
    IsOpen (⋃ a, c.map a '' {x | x.2 ∈ P}) :=
  isOpen_iUnion fun a => (c.isSurfaceEmbedding a).isOpenMap _ (hP.preimage continuous_snd)

theorem isClosed_below [Finite A] (m : ℝ) : IsClosed (below c m) := by
  rcases le_total 0 m with h | h
  · exact c.isClosed_below h
  have e : below c m = below c 0 ∩ (⋃ a, c.map a '' {x | x.2 ∈ Ioi m})ᶜ := by
    ext x
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx
    · rw [mem_inter_iff, map_mem_below, map_mem_below, mem_compl_iff, map_mem_iUnion]
      exact ⟨fun h' => ⟨h'.trans h, not_lt.2 h'⟩, fun h' => not_lt.1 h'.2⟩
    · exact ⟨fun h' => (notMem_below c hx h').elim, fun h' => (notMem_below c hx h'.1).elim⟩
  rw [e]
  exact c.isClosed.inter (isOpen_iUnion_image c isOpen_Ioi).isClosed_compl

theorem subset_interior_below {m n : ℝ} (h : m < n) : below c m ⊆ interior (below c n) :=
  Subset.trans (iUnion_mono fun _ => image_mono fun _ hx => (lt_of_le_of_lt hx h : _ < n))
    (interior_maximal (iUnion_mono fun _ => image_mono fun x (hx : x.2 < n) => (hx.le : x.2 ≤ n))
      (isOpen_iUnion_image c isOpen_Iio))

/-- The changes of the height on the collars are continuous in the time. -/
theorem continuous_shift_lift [Finite A] : Continuous (uncurry fun s => c.shift (lift s)) := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
  · have hO : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (c.map a)) :=
      IsOpenEmbedding.id.prodMap (.of_continuous_injective_isOpenMap
        (c.isSurfaceEmbedding a).continuous (c.isSurfaceEmbedding a).injective
        (c.isSurfaceEmbedding a).isOpenMap)
    have e : uncurry (fun s => c.shift (lift s)) ∘ Prod.map id (c.map a) =
        fun p => c.map a (p.2.1, lift p.1 p.2.2) := funext fun p => c.shift_map _ _ _
    refine (hO.continuousAt_iff (x := (s, y))).1 ?_
    rw [e]
    exact ((c.isSurfaceEmbedding a).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_lift.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))))).continuousAt
  · refine continuousAt_snd.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_below c (1 / 2)).isOpen_compl.mem_nhds (notMem_below c h))] with p hp
    obtain ⟨s', x'⟩ := p
    rcases c.exists_or_forall x' with ⟨a, y, rfl⟩ | h'
    · change c.map a y = c.shift (lift s') (c.map a y)
      rw [c.shift_map]
      exact congrArg (c.map a) (Prod.ext rfl
        (lift_of_le (not_le.1 fun h => hp ((map_mem_below c).2 h)).le).symm)
    · exact (c.shift_of_forall _ h').symm

theorem isMoveFamily_lift [Finite A] (m : ℝ) :
    IsMoveFamily (topOrientation σ) (below c m)ᶜ ∅ fun s => c.shift (lift s) where
  continuous := continuous_shift_lift c
  isMove s := isMove_of_isSurfaceEmbedding (c.isSurfaceEmbedding_shift (isCollarChange_lift s))
    (mapsTo_iff_image_subset.2 ((image_shift c _ m).subset.trans (compl_subset_compl.2
      (iUnion_mono fun a => image_mono fun _ hx => hx.trans (le_lift s m)))))
  zero x := by
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
    · refine (c.shift_map _ a y).trans (congrArg (c.map a) (Prod.ext rfl ?_))
      change lift 0 y.2 = y.2
      rw [lift_apply, projIcc_left]
      simp
    · exact c.shift_of_forall _ h

variable [Fintype A] {C : Type u} (W : A → CircleValue C)

/-- **The surface is pushed back along the legs.** -/
theorem isSqueeze_lift : IsSqueeze σ (c.value W) (below c (-1))ᶜ (below c (1 / 8)) (below c (1 / 6))
    (⋃ a, c.map a '' {x | x.2 ∈ Iio (1 / 4)}) fun s => c.shift (lift s) where
  isOpen := (isClosed_below c _).isOpen_compl
  subset := compl_subset_compl.2 (iUnion_mono fun a => image_mono fun x (hx : x.2 ≤ -1) =>
    (hx.trans (by norm_num) : x.2 ≤ 0))
  leg_mem p hp t ht h := by
    obtain ⟨a, x, e⟩ := exists_of_mem_legs c hp
    rw [e, map_mem_below] at h
    change 1 / 4 - 5 / 4 * t ≤ -1 at h
    linarith [ht.2]
  end_notMem p hp h := by
    obtain ⟨a, x, e⟩ := exists_of_mem_legs c hp
    rw [e, mem_compl_iff, map_mem_below] at h
    exact h (by change 1 / 4 - 5 / 4 * (1 : ℝ) ≤ -1; norm_num)
  isMoveFamily := isMoveFamily_lift c _
  apply_end p hp s hs := by
    obtain ⟨a, x, e⟩ := exists_of_mem_legs c hp
    rw [e, e, c.shift_map]
    refine congrArg (c.map a) (Prod.ext rfl ?_)
    change lift s (1 / 4 - 5 / 4 * 1) = 1 / 4 - 5 / 4 * (1 - s)
    rw [show (1 / 4 - 5 / 4 * 1 : ℝ) = -1 by norm_num, lift_neg_one hs]
    ring
  leg_notMem p hp s hs t ht h := by
    obtain ⟨a, x, e⟩ := exists_of_mem_legs c hp
    rw [image_shift, lift_neg_one hs, e, mem_compl_iff, map_mem_below] at h
    refine h ?_
    change 1 / 4 - 5 / 4 * t ≤ -1 + 5 / 4 * s
    linarith [ht.1]
  isOpen_image := by
    rw [image_shift]
    exact (isClosed_below c _).isOpen_compl
  disjoint_image := by
    rw [image_shift, lift_neg_one (right_mem_Icc.2 zero_le_one), disjoint_compl_left_iff_subset]
    refine iUnion_mono fun a => image_mono fun x (hx : x.2 < 1 / 4) => ?_
    change x.2 ≤ -1 + 5 / 4 * 1
    linarith
  isClosed := isClosed_below c _
  isClosed' := isClosed_below c _
  isOpen_frozen := isOpen_iUnion_image c isOpen_Iio
  compl_subset := (compl_compl _).subset.trans (subset_interior_below c (by norm_num))
  subset_interior := subset_interior_below c (by norm_num)
  subset_frozen := iUnion_mono fun a => image_mono fun x (hx : x.2 ≤ 1 / 6) =>
    (lt_of_le_of_lt hx (by norm_num) : x.2 < 1 / 4)

/-! ### The edges at the legs -/

variable [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

section Edges

variable {W} (Γ : GraphWithLegs σ c.interior (c.value W))

/-- Below the circles a graph consists of its legs. -/
theorem exists_leg_of_lt {a : A} {y : Cylinder} (hy : c.map a y ∈ Γ.support) (h0 : y.2 < 0) :
    ∃ p ∈ c.legs W, ∃ u ∈ Ioc (1 / 5 : ℝ) 1, p.1 u = c.map a y := by
  obtain ⟨h1, h2⟩ := c.height_of_map_mem Γ hy
  obtain ⟨q, hq, e⟩ := h2 h0.le
  refine ⟨_, List.mem_flatMap.2 ⟨a, by simp, List.mem_map_of_mem hq⟩, (1 / 4 - y.2) * (4 / 5),
    ⟨by linarith, by linarith⟩, congrArg (c.map a) (((proj_lineMap _ _ _ _).trans ?_).trans e.symm)⟩
  congr 2
  ring

/-- An edge with a point of a leg below the circle contains all of this part of the leg. -/
theorem edge_one_eq_of_leg {e : Fin Γ.numEdges} {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {p : (ℝ → S) × C} (hp : p ∈ c.legs W) (hu : u ∈ Ioc (1 / 5 : ℝ) 1) (h : Γ.edge e s = p.1 u) :
    Γ.edge e 1 = p.1 1 ∧ (∀ u ∈ Icc (1 / 5 : ℝ) 1, p.1 u ∈ Γ.edge e '' Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Γ.edge e s = p.1 1 → s = 1 := by
  obtain ⟨K, hK, -, ha⟩ := Γ.agree
  have hout : ∀ t ∈ Icc (1 / 5 : ℝ) 1, p.1 t ∉ K := fun t ht hm => by
    obtain ⟨a, x, e⟩ := exists_of_mem_legs c hp
    have := hK hm
    rw [e, c.map_mem_interior] at this
    change 0 < 1 / 4 - 5 / 4 * t at this
    linarith [ht.1]
  have h5 : (1 / 5 : ℝ) ∈ Icc (1 / 5 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (1 / 5 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨e₀, -, hh, he₀⟩ := exists_end_of_strands Γ.toColouredGraph ha.2 hp false (hout 1 h1)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨e', χ, -, hm, -, hI, hχ⟩ := ha.2.1 ⟨i, hi⟩ (1 / 5) ⟨by norm_num, by norm_num⟩ 1
    ⟨zero_le_one, le_rfl⟩ (by norm_num) hout
  have hv : Γ.vertex (Γ.target e₀) = (c.legs W)[i].1 1 := (Γ.edge_one e₀).symm.trans he₀
  have huniq : ∀ e₁, ∀ s₁ ∈ Icc (0 : ℝ) 1, Γ.edge e₁ s₁ = (c.legs W)[i].1 1 → e₁ = e₀ ∧ s₁ = 1 := by
    intro e₁ s₁ hs₁ h₁
    rcases hs₁.1.eq_or_lt with rfl | h0
    · have h2 := (Γ.mem_halfEdges (Γ.target e₀) (e₁, true)).2
        (Γ.vertex_injective ((Γ.edge_zero e₁).symm.trans (h₁.trans hv.symm)))
      have h3 : (e₁, true) ∈ [(e₀, false)] := hh ▸ h2
      simp at h3
    rcases hs₁.2.eq_or_lt with rfl | h2
    · have h2 := (Γ.mem_halfEdges (Γ.target e₀) (e₁, false)).2
        (Γ.vertex_injective ((Γ.edge_one e₁).symm.trans (h₁.trans hv.symm)))
      have h3 : (e₁, false) ∈ [(e₀, false)] := hh ▸ h2
      exact ⟨by simpa using h3, rfl⟩
    · exact absurd ⟨_, hv.trans h₁.symm⟩ (Γ.edge_mem e₁ s₁ ⟨h0, h2⟩).2
  obtain ⟨rfl, hχ1⟩ := huniq e' (χ 1) (hI h1) (hχ 1 h1)
  obtain rfl : e = e' := by
    rcases hu.2.eq_or_lt with rfl | hu1
    · exact (huniq e s hs h).1
    · have hu' : u ∈ Icc (1 / 5 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      exact (BordismPresentation.StringNets.eq_of_edge_eq Γ.toColouredGraph
        ⟨(hI h5).1.trans_lt (hm h5 hu' hu.1), hχ1 ▸ hm hu' h1 hu1⟩ hs ((hχ u hu').trans h.symm)).1
  exact ⟨he₀, fun u hu => ⟨χ u, hI hu, hχ u hu⟩, fun s hs h => (huniq e s hs h).2⟩

/-- A vertex below the circles is the lower end of a leg. -/
theorem vertex_eq_of_lt {v : Fin Γ.numVertices} {a : A} {y : Cylinder}
    (hv : Γ.vertex v = c.map a y) (h0 : y.2 < 0) :
    ∃ i : Fin (c.legs W).length, Γ.vertex v = (c.legs W)[i].1 1 := by
  obtain ⟨K, hK, -, ha⟩ := Γ.agree
  obtain ⟨v', hv', -⟩ := ha.1.2 v fun h => by
    have := hK h
    rw [hv, c.map_mem_interior] at this
    exact lt_asymm h0 this
  obtain ⟨i, b, rfl⟩ := exists_strandEnd _ v'
  rw [vertex_strandEnd] at hv'
  refine ⟨i, ?_⟩
  cases b
  · exact hv'.symm
  · obtain ⟨b, x, e⟩ := exists_of_mem_legs c (List.getElem_mem i.2)
    have h1 := (e 0).symm.trans (hv'.trans hv)
    obtain ⟨-, rfl⟩ := c.eq_of_map_eq h1
    change 1 / 4 - 5 / 4 * (0 : ℝ) < 0 at h0
    norm_num at h0

/-- An edge that ends in a leg, pushed back along it and continued down to its old end, is up to its
parameter the edge moved by `slip`. -/
theorem exists_timeChange_joinPath {e : Fin Γ.numEdges} {p : (ℝ → S) × C} (hp : p ∈ c.legs W)
    (he : Γ.edge e 1 = p.1 1) : ∃ ψ, IsTimeChange ψ ∧
      EqOn (fun t => c.shift slip (Γ.edge e (ψ t)))
        (joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1) (Icc 0 1) := by
  have := σ.t2Space
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF := c.isSurfaceEmbedding_shift (isCollarChange_lift 1)
  have hS := c.isSurfaceEmbedding_shift isCollarChange_slip
  obtain ⟨-, hleg, hone⟩ := edge_one_eq_of_leg c Γ hI1 hp ⟨by norm_num, le_rfl⟩ he
  obtain ⟨a, x, hpx⟩ := exists_of_mem_legs c hp
  have hjoin : (c.shift (lift 1) ∘ Γ.edge e) 1 = p.1 0 := by
    rw [comp_apply, he, (isSqueeze_lift c W).apply_end p hp 1 hI1, sub_self]
  have hpl := isPLPath_joinPath (hF.path (Γ.isPLPath e)) ((c.value W).2.2.2 p hp).1 hjoin
  -- the edge does not meet itself
  have hγ : InjOn (Γ.edge e) (Icc 0 1) := by
    intro s hs t ht h
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact (hone t ht (h.symm.trans he)).symm
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact hone s hs (h.trans he)
    rcases hs.1.eq_or_lt with rfl | hs0
    · rcases ht.1.eq_or_lt with rfl | ht0
      · rfl
      · exact (BordismPresentation.StringNets.eq_of_edge_eq Γ.toColouredGraph ⟨ht0, ht1⟩ hs
          h.symm).2
    · exact (BordismPresentation.StringNets.eq_of_edge_eq Γ.toColouredGraph ⟨hs0, hs1⟩ ht h).2.symm
  -- the lower part of the leg
  have key : ∀ z, -1 ≤ z → z ≤ 5 / 12 →
      c.map a (proj ⟨x, z⟩) ∈ (c.shift slip ∘ Γ.edge e) '' Icc 0 1 := by
    intro z hz hz'
    have h2 : -1 ≤ slip.symm z := slip.le_symm_apply.2 (slip_neg_one.trans_le hz)
    have h3 : slip.symm z ≤ 0 := slip.symm_apply_le.2 (hz'.trans (by
      rw [slip_of_nonneg le_rfl, lift_one]
      norm_num))
    obtain ⟨s, hs, hs'⟩ := hleg ((1 / 4 - slip.symm z) * (4 / 5)) ⟨by linarith, by linarith⟩
    refine ⟨s, hs, (congrArg (c.shift slip) (hs'.trans (hpx _))).trans ?_⟩
    rw [c.shift_map]
    refine congrArg (c.map a) (Prod.ext rfl ?_)
    change slip (1 / 4 - 5 / 4 * ((1 / 4 - slip.symm z) * (4 / 5))) = z
    rw [show 1 / 4 - 5 / 4 * ((1 / 4 - slip.symm z) * (4 / 5)) = slip.symm z by ring,
      slip.apply_symm_apply]
  -- the points of the edge below the circles
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b y, Γ.edge e s = c.map b y → y.2 < 0 →
      s ≠ 0 ∧ ∃ u ∈ Icc (1 / 5 : ℝ) 1, Γ.edge e s = c.map a (proj ⟨x, 1 / 4 - 5 / 4 * u⟩) := by
    intro s hs b y h h0
    obtain ⟨q, hq, u, hu, hqu⟩ := exists_leg_of_lt c Γ ((congrArg (· ∈ Γ.support) h).mp
      (BordismPresentation.StringNets.edge_mem_support Γ.toGraphData e hs)) h0
    have hqp := leg_eq_of_one c hq hp
      ((edge_one_eq_of_leg c Γ hs hq hu (h.trans hqu.symm)).1.symm.trans he)
    refine ⟨?_, u, ⟨hu.1.le, hu.2⟩, (h.trans hqu.symm).trans ((hqp u).trans (hpx u))⟩
    rintro rfl
    obtain ⟨i, hi⟩ := vertex_eq_of_lt c Γ ((Γ.edge_zero e).symm.trans h) h0
    have hi' := (Γ.edge_zero e).trans hi
    exact zero_ne_one ((edge_one_eq_of_leg c Γ hs (List.getElem_mem i.2) ⟨by norm_num, le_rfl⟩
      hi').2.2 0 hs hi')
  have hfst : ∀ t ≤ (1 / 2 : ℝ), joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1 t =
      c.shift (lift 1) (Γ.edge e (2 * t)) := fun t ht => if_pos ht
  have hsnd : ∀ t, (1 / 2 : ℝ) < t → joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1 t =
      p.1 (2 * t - 1) := fun t ht => if_neg (not_le.2 ht)
  have hmaps : MapsTo (joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1) (Icc 0 1)
      ((c.shift slip ∘ Γ.edge e) '' Icc 0 1) := by
    intro t ht
    rcases le_or_gt t (1 / 2) with h | h
    · rw [hfst t h]
      have ht' : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      by_cases hl : ∃ b y, Γ.edge e (2 * t) = c.map b y ∧ y.2 < 0
      · obtain ⟨b, y, hy, h0⟩ := hl
        obtain ⟨-, u, hu, hu'⟩ := hlow _ ht' b y hy h0
        rw [hu', c.shift_map]
        refine key (lift 1 (1 / 4 - 5 / 4 * u)) ((le_lift _ _).trans' (by linarith [hu.2])) ?_
        rw [lift_one]
        exact max_le (by linarith [hu.1]) (by linarith [hu.1])
      · exact ⟨_, ht', shift_slip c fun b y hy => not_lt.1 fun h0 => hl ⟨b, y, hy, h0⟩⟩
    · rw [hsnd t h, hpx]
      exact key _ (by linarith [ht.2]) (by linarith)
  have hdisj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 1 / 2 < t →
      joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1 s ≠
        joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1 t := by
    intro s hs t ht hs' ht' h
    rw [hfst s hs', hsnd t ht', hpx, c.shift_eq_map_iff] at h
    have h1 := (c.height_of_map_mem Γ ((congrArg (· ∈ Γ.support) h).mp
      (BordismPresentation.StringNets.edge_mem_support Γ.toGraphData e
        ⟨by linarith [hs.1], by linarith⟩))).1
    have h2 : lift 1 (-1) ≤ 1 / 4 - 5 / 4 * (2 * t - 1) := (lift 1).le_symm_apply.1 h1
    rw [lift_neg_one hI1] at h2
    linarith
  have hinj : InjOn (joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1) (Icc 0 1) := by
    intro s hs t ht h
    rcases le_or_gt s (1 / 2) with hs' | hs' <;> rcases le_or_gt t (1 / 2) with ht' | ht'
    · rw [hfst s hs', hfst t ht'] at h
      linarith [hγ ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩
        (hF.injective h)]
    · exact (hdisj s hs t ht hs' ht' h).elim
    · exact (hdisj t ht s hs ht' hs' h.symm).elim
    · rw [hsnd s hs', hsnd t ht'] at h
      linarith [((c.value W).2.2.2 p hp).2.1 ⟨by linarith, by linarith [hs.2]⟩
        ⟨by linarith, by linarith [ht.2]⟩ h]
  have hzero : joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1 0 = c.shift slip (Γ.edge e 0) := by
    rw [hfst 0 (by norm_num), mul_zero]
    exact (shift_slip c fun b y hy => not_lt.1 fun h0 => (hlow 0 hI0 b y hy h0).1 rfl).symm
  have hend : joinPath (c.shift (lift 1) ∘ Γ.edge e) p.1 1 = c.shift slip (Γ.edge e 1) := by
    rw [hsnd 1 (by norm_num), he, shift_slip_one c hp]
    norm_num
  obtain ⟨ψ, h0, h1, hm, hc, -, h⟩ := exists_strictMonoOn_comp (c := c.shift slip ∘ Γ.edge e)
    zero_le_one zero_le_one (hS.continuous.comp_continuousOn
      (BordismPresentation.StringNets.continuousOn_graph_edge Γ.toColouredGraph e))
    (hS.injective.comp_injOn hγ) (continuousOn_iff_continuous_domRestrict.2 hpl.1) hinj hmaps hzero
    hend
  exact ⟨ψ, ⟨hm, hc, h0, h1⟩, h⟩

end Edges

/-! ### The class of the graph -/

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [Preadditive C] in
/-- A star depends only on the edges at the times in `[0, 1]`. -/
theorem isStar_congr {D : GraphData C S} {E : Fin D.numEdges → ℝ → S}
    (hE : ∀ e, EqOn (D.edge e) (E e) (Icc 0 1)) {h : ℂ → S} {Q : Set ℂ} {v : Fin D.numVertices}
    {m : ℂ} {q : List ℂ} (hs : D.IsStar h Q v m q) :
    GraphData.IsStar { D with edge := E } h Q v m q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  refine ⟨h1, h2, h3, h4, fun i a z ha hz => ?_, h6, fun e t ht he => ?_⟩
  · obtain ⟨ψ, h0, hm, hc, hI, hg⟩ := h5 i a z ha hz
    refine ⟨ψ, h0, hm, hc, hI, fun t ht => Eq.trans (hE a.1 ?_).symm (hg t ht)⟩
    cases a.2
    · exact ⟨by simpa using (hI ht).2, by simpa using (hI ht).1⟩
    · exact hI ht
  · obtain ⟨z, hz, hz'⟩ := h7 e t ht ((congrArg (· ∈ h '' Q) (hE e ht)).mpr he)
    exact ⟨z, hz, (congrArg (· ∈ h '' segment ℝ m z) (hE e ht)).mp hz'⟩

variable {L : LegFamily C c.interior} (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]

omit [Fintype A] in
/-- **The parameters of the edges do not matter.** -/
theorem exists_mk_eq_of_timeChange (Γ : GraphWithLegs σ c.interior L) {D : GraphData C S}
    (hD : Γ.toGraphData = D) {E : Fin D.numEdges → ℝ → S}
    (hE : ∀ e, ∃ ψ, IsTimeChange ψ ∧ EqOn (D.edge e ∘ ψ) (E e) (Icc 0 1))
    (hpl : ∀ e, IsPLPath (E e)) :
    ∃ Γ' : GraphWithLegs σ c.interior L, Γ'.toGraphData = { D with edge := E } ∧
      SpaceWithLegs.mk k Γ' = SpaceWithLegs.mk k Γ := by
  subst hD
  choose ψ hψ hE using hE
  choose χ hχ hψχ using fun e => (hψ e).exists_inverse
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hE' : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, E e t = Γ.edge e (ψ e t) := fun e t ht => (hE e ht).symm
  have key : GraphData.AgreeOutside { Γ.toGraphData with edge := E } Γ.toGraphData ∅ :=
    ⟨BordismPresentation.StringNets.occursOutside_of_reparam _ _ ∅ id id ψ (fun _ => rfl)
      (fun e => ⟨(hψ e).strictMonoOn, (hψ e).continuousOn, (hψ e).zero, (hψ e).one, fun t ht =>
        (hE' e t ht).symm⟩) fun v => ⟨rfl, (List.map_id _).symm, rfl, Category.comp_id _⟩,
    BordismPresentation.StringNets.occursOutside_of_reparam _ _ ∅ id id χ (fun _ => rfl)
      (fun e => ⟨(hχ e).strictMonoOn, (hχ e).continuousOn, (hχ e).zero, (hχ e).one, fun t ht =>
        (hE' e _ ((hχ e).mapsTo ht)).trans (congrArg (Γ.edge e) (hψχ e t ht))⟩)
      fun v => ⟨rfl, (List.map_id _).symm, rfl, Category.comp_id _⟩⟩
  obtain ⟨K, hK, hKc, hL⟩ := Γ.agree
  refine ⟨⟨{ toGraphData := { Γ.toGraphData with edge := E }
             vertex_injective := Γ.vertex_injective
             vertex_mem := Γ.vertex_mem
             isPLPath := hpl
             edge_zero := fun e => by
               refine (hE' e 0 h0).trans ?_
               rw [(hψ e).zero]
               exact Γ.edge_zero e
             edge_one := fun e => by
               refine (hE' e 1 h1).trans ?_
               rw [(hψ e).one]
               exact Γ.edge_one e
             edge_injOn := fun e => ((Γ.edge_injOn e).comp ((hψ e).strictMonoOn.injOn.mono
               Ioo_subset_Icc_self) (hψ e).mapsTo_Ioo).congr fun t ht =>
                 hE e (Ioo_subset_Icc_self ht)
             edge_mem := fun e t ht => (congrArg (· ∈ univ \ range Γ.vertex)
               (hE' e t (Ioo_subset_Icc_self ht))).mpr (Γ.edge_mem e _ ((hψ e).mapsTo_Ioo ht))
             edge_disjoint := fun e e' he t ht t' ht' h =>
               Γ.edge_disjoint e e' he _ ((hψ e).mapsTo_Ioo ht) _ ((hψ e').mapsTo_Ioo ht')
                 ((hE' e t (Ioo_subset_Icc_self ht)).symm.trans
                   (h.trans (hE' e' t' (Ioo_subset_Icc_self ht'))))
             nodup_halfEdges := Γ.nodup_halfEdges
             mem_halfEdges := Γ.mem_halfEdges
             star := fun v =>
               let ⟨h, hh, hs⟩ := Γ.star v
               ⟨h, hh, isStar_congr (D := { Γ.toGraphData with edge := fun e => Γ.edge e ∘ ψ e })
                 hE (isStar_comp hψ hs)⟩ }, K, hK, hKc,
        BordismPresentation.StringNets.AgreeOutside.trans
          (BordismPresentation.StringNets.agreeOutside_mono (empty_subset _) key) hL⟩, rfl, ?_⟩
  exact c.mk_eq_of_agreeOutside k key

/-- **A graph that is pushed back along its legs, with its legs continued down to their old ends,
has the class of the graph.** -/
theorem exists_mk_eq_extend (hC : BordismPresentation.StringNets.IsUnitCentral C)
    (Γ : GraphWithLegs σ c.interior (c.value W))
    (G : Canon.StringNet.GraphData (endValue (c.value W))) (hΓ : Γ.toGraphData = closeData G) :
    ∃ Γ' : GraphWithLegs σ c.interior (c.value W),
      Γ'.toGraphData = closeData (extendData G (fun s => c.shift (lift s)) 1) ∧
        SpaceWithLegs.mk k Γ' = SpaceWithLegs.mk k Γ := by
  obtain ⟨Γ₁, hΓ₁, hk⟩ := c.exists_mk_eq_of_shift (k := k) Γ hC isCollarChange_slip le_slip
    slip_neg_one
  rw [hk]
  obtain ⟨⟨D, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩, hag⟩ := Γ
  obtain rfl : D = closeData G := hΓ
  clear hk
  let Γ : GraphWithLegs σ c.interior (c.value W) :=
    ⟨⟨closeData G, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩, hag⟩
  have hB : ∀ i : Fin (c.legs W).length, Γ.vertex (Fin.natAdd _ i) = (c.legs W)[i].1 1 := fun i =>
    Fin.append_right _ _ _
  have hA : ∀ v, Γ.vertex (Fin.castAdd _ v) = G.vertex v := fun v => Fin.append_left _ _ _
  -- vertices of the graph
  have hv : ∀ v, c.shift slip (G.vertex v) = c.shift (lift 1) (G.vertex v) := fun v =>
    shift_slip c fun a y h => by
      by_contra! h0
      obtain ⟨i, hi⟩ := vertex_eq_of_lt c Γ ((hA v).trans h) h0
      cases finSumFinEquiv.injective ((finSumFinEquiv_apply_left v).trans
        ((Γ.vertex_injective (hi.trans (hB i).symm)).trans (finSumFinEquiv_apply_right i).symm))
  -- points of edges below the circles
  have he : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a y, G.edge e s = c.map a y → y.2 < 0 →
      ∃ i : Fin (c.legs W).length, G.target e = .inr i ∧
        ∃ u ∈ Ioc (1 / 5 : ℝ) 1, (c.legs W)[i].1 u = c.map a y := by
    intro e s hs a y h h0
    obtain ⟨p, hp, u, hu, hpu⟩ := exists_leg_of_lt c Γ ((congrArg (· ∈ Γ.support) h).mp
      (BordismPresentation.StringNets.edge_mem_support Γ.toGraphData e hs)) h0
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    refine ⟨⟨i, hi⟩, ?_, u, hu, hpu⟩
    have h1 := (edge_one_eq_of_leg c Γ hs hp hu (h.trans hpu.symm)).1
    have h2 := Γ.vertex_injective ((Γ.edge_one e).symm.trans (h1.trans (hB ⟨i, hi⟩).symm))
    exact finSumFinEquiv.injective (h2.trans (finSumFinEquiv_apply_right _).symm)
  have hv' : c.shift slip ∘ (closeData G).vertex =
      (closeData (extendData G (fun s => c.shift (lift s)) 1)).vertex := by
    funext v
    refine Fin.addCases (fun v => ?_) (fun i => ?_) v
    · exact (congrArg (c.shift slip) (Fin.append_left _ _ v)).trans
        ((hv v).trans (Fin.append_left (c.shift (lift 1) ∘ G.vertex)
          (endValue (c.value W)).point v).symm)
    · exact (congrArg (c.shift slip) (Fin.append_right _ _ i)).trans
        ((shift_slip_one c (List.getElem_mem i.2)).trans (Fin.append_right
          (c.shift (lift 1) ∘ G.vertex) (endValue (c.value W)).point i).symm)
  suffices key : ∀ e, IsPLPath ((closeData (extendData G (fun s => c.shift (lift s)) 1)).edge e) ∧
      ∃ ψ, IsTimeChange ψ ∧ EqOn (fun t => c.shift slip (G.edge e (ψ t)))
        ((closeData (extendData G (fun s => c.shift (lift s)) 1)).edge e) (Icc 0 1) by
    obtain ⟨Γ', h1, h2⟩ := exists_mk_eq_of_timeChange c k Γ₁ hΓ₁ (fun e => (key e).2)
      fun e => (key e).1
    exact ⟨Γ', h1.trans (congrArg (fun w => ({ closeData (extendData G
      (fun s => c.shift (lift s)) 1) with vertex := w } : GraphData C S)) hv'), h2⟩
  intro e
  rcases ht : G.target e with v | b
  · have hE : (closeData (extendData G (fun s => c.shift (lift s)) 1)).edge e =
        c.shift (lift 1) ∘ G.edge e := by
      funext t
      change (G.target e).elim _ _ = _
      rw [ht]
      rfl
    rw [hE]
    refine ⟨(c.isSurfaceEmbedding_shift (isCollarChange_lift 1)).path (Γ.isPLPath e), id,
      ⟨strictMonoOn_id, continuousOn_id, rfl, rfl⟩, fun t ht' => shift_slip c fun a y h => ?_⟩
    by_contra! h0
    obtain ⟨i, hi, -⟩ := he e t ht' a y h h0
    rw [ht] at hi
    cases hi
  · have hp : (c.legs W)[b] ∈ c.legs W := List.getElem_mem b.2
    have h1 : G.edge e 1 = (c.legs W)[b].1 1 := (Γ.edge_one e).trans (Eq.trans (congrArg Γ.vertex
      ((congrArg finSumFinEquiv ht).trans (finSumFinEquiv_apply_right _))) (hB b))
    have hE : (closeData (extendData G (fun s => c.shift (lift s)) 1)).edge e =
        joinPath (c.shift (lift 1) ∘ G.edge e) (c.legs W)[b].1 := by
      funext t
      change (G.target e).elim _ _ = _
      rw [ht]
      change (if t ≤ 1 - 1 / 2 then c.shift (lift 1) (G.edge e (t / (1 - 1 / 2))) else _) = _
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show t / (1 / 2) = 2 * t by ring]
      rfl
    rw [hE]
    refine ⟨isPLPath_joinPath ((c.isSurfaceEmbedding_shift (isCollarChange_lift 1)).path
      (Γ.isPLPath e)) ((c.value W).2.2.2 _ hp).1 ?_, exists_timeChange_joinPath c Γ hp h1⟩
    refine (congrArg (c.shift (lift 1)) h1).trans
      (((isSqueeze_lift c W).apply_end _ hp 1 (right_mem_Icc.2 zero_le_one)).trans ?_)
    rw [sub_self]

/-- **A surface with parametrised boundary circles is pushed back along its legs, and the classes of
the graphs on it are kept.** -/
theorem exists_isSqueeze (hC : BordismPresentation.StringNets.IsUnitCentral C) :
    ∃ (F F' O : Set S) (φ : ℝ → S → S),
      IsSqueeze σ (c.value W) (⋃ a, c.map a '' {x | x.2 ≤ -1})ᶜ F F' O φ ∧
      ∀ (G : Canon.StringNet.ColouredGraph (topOrientation σ) (⋃ a, c.map a '' {x | x.2 ≤ -1})ᶜ
          (endValue (c.value W)))
        (Γ : GraphWithLegs σ c.interior (c.value W)), Γ.toGraphData = closeData G.toGraphData →
        ∃ Γ' : GraphWithLegs σ c.interior (c.value W),
          Γ'.toGraphData = closeData (extendData G.toGraphData φ 1) ∧
            SpaceWithLegs.mk k Γ' = SpaceWithLegs.mk k Γ :=
  ⟨_, _, _, _, isSqueeze_lift c W, fun G Γ hΓ => exists_mk_eq_extend c W k hC Γ G.toGraphData hΓ⟩

end Collars

end Links5.StringNet

end
