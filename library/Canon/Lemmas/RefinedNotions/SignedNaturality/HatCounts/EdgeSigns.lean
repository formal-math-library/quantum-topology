/-
Signs of classes of discs, triangles and rectangles from square roots along their edges.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSplice
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SquareRoots

/-!
# Signs along edges

Let `g` be a continuous map from a set to the circle.  Along an edge of a disc, triangle or
rectangle in this set `g` has a square root, and whether its values at the two vertices lie in one
half plane is a sign that depends on the class only.  The signs are read from classes in a space
with further coordinates, which are such square roots along the edges.

The names are in the namespace `RefinedNotions.SignedNaturality.EdgeSigns`.

## Main definitions

* `edgeSign`: the sign of a class along an edge.
* `discSign`, `triangleSign`, `rectangleSign`: the products of these signs.
* `lifted`: points with a square root of `g` among the coordinates.

## Main results

* `discSign_lowerDisc`, `triangleSign_lowerTriangle`, `rectangleSign_lowerRectangle`: the signs are
  read from the vertices.
* `exists_lowerDisc_stop`, `exists_lowerTriangle`, `exists_lowerRectangle`: each class has square
  roots along its edges.
-/

open Set Metric HeegaardFloer FloerAnalysis
open scoped unitInterval

noncomputable section

namespace RefinedNotions.SignedNaturality.EdgeSigns

variable {b : Bool} {s t : ℝ}

/-! ### Signs of classes along an edge -/

variable {X : Type*} [TopologicalSpace X] {T : Set X} {p q : X}
  {Q : C(closedBall (0 : ℂ) 1, X) → Prop}

/-- The maps with the property `Q` send the arc between the heights `s` and `t` into `T`, and its
ends to `p` and `q`. -/
structure IsEdge (Q : C(closedBall (0 : ℂ) 1, X) → Prop) (T : Set X) (b : Bool) (s t : ℝ)
    (p q : X) : Prop where
  mem : ∀ u, Q u → ∀ y, u (arc b s t y) ∈ T
  start : ∀ u, Q u → u (arc b s t s) = p
  stop : ∀ u, Q u → u (arc b s t t) = q

/-- The sign of a class of maps of the disc along an edge: that of a square root of `g` there. -/
def edgeSign (h : IsEdge Q T b s t p q) (g : C(T, Circle)) :
    (Quot fun a b : {u // Q u} => ContinuousMap.HomotopicWith a.1 b.1 Q) → ℤˣ :=
  Quot.lift (fun u =>
    rootSign ⟨fun y => g ⟨u.1 (arc b s t y), h.mem _ u.2 y⟩, by fun_prop⟩ s t) <| by
    rintro u v ⟨H⟩
    have hH := fun (a : I) => H.prop' a
    let F : C(ℝ × ℝ, Circle) := ⟨fun p => g ⟨H (projIcc 0 1 zero_le_one p.1, arc b s t p.2),
      h.mem _ (hH _) _⟩, by fun_prop⟩
    have hF := rootSign_eq_of_family F (s := s) (t := t)
      (fun a => congrArg g (Subtype.ext ((h.start _ (hH (projIcc 0 1 zero_le_one a))).trans
        (h.start _ (hH _)).symm)))
      (fun a => congrArg g (Subtype.ext ((h.stop _ (hH (projIcc 0 1 zero_le_one a))).trans
        (h.stop _ (hH _)).symm))) 1
    have h0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
    have h1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
    refine (congrArg (rootSign · s t) (ContinuousMap.ext fun y => ?_)).trans
      (hF.symm.trans (congrArg (rootSign · s t) (ContinuousMap.ext fun y => ?_))) <;>
    refine congrArg g (Subtype.ext ?_)
    · exact (H.apply_zero _).symm.trans (congrArg (fun a => H (a, arc b s t y)) h0.symm)
    · exact (congrArg (fun a => H (a, arc b s t y)) h1).trans (H.apply_one _)

variable {Ta Tb Tc Td : Set X} {x y z v : X}

theorem isEdge_disc (b : Bool) :
    IsEdge (IsWhitneyDisk Ta Tb x y) (bif b then Ta else Tb) b (-1) 1 x y where
  mem u h r := by
    cases b
    exacts [h.2.2.2 _ (norm_arc r) (re_arc (b := false) r),
      h.2.2.1 _ (norm_arc r) (re_arc (b := true) r)]
  start _ h := h.1 _ (coe_arc_bottom (by norm_num) le_rfl)
  stop _ h := h.2.1 _ (coe_arc_top le_rfl (by norm_num))

/-- The sign of a class of discs. -/
def discSign (ga : C(Ta, Circle)) (gb : C(Tb, Circle)) (φ : WhitneyClass Ta Tb x y) : ℤˣ :=
  edgeSign (Q := IsWhitneyDisk Ta Tb x y) (isEdge_disc true) ga φ *
    edgeSign (Q := IsWhitneyDisk Ta Tb x y) (isEdge_disc false) gb φ

theorem isEdge_triangle_right : IsEdge (IsWhitneyTriangle Ta Tb Tc x y v) Ta true (-1) 1 x v where
  mem _ h r := h.2.2.2.1 _ (norm_arc r) (re_arc (b := true) r)
  start _ h := h.1 _ (coe_arc_bottom (by norm_num) le_rfl)
  stop _ h := h.2.2.1 _ (coe_arc_top le_rfl (by norm_num))

theorem isEdge_triangle_lower : IsEdge (IsWhitneyTriangle Ta Tb Tc x y v) Tb false (-1) 0 x y where
  mem _ h r := h.2.2.2.2.1 _ (norm_arc r) (re_arc (b := false) r)
    (arc_im_mem le_rfl (by norm_num) (by norm_num) r).2
  start _ h := h.1 _ (coe_arc_bottom (by norm_num) (by norm_num))
  stop _ h := h.2.1 _ (coe_arc_eq le_rfl (by norm_num) (by norm_num) ⟨by norm_num, le_rfl⟩ (by simp)
    (by simp) (by simp))

theorem isEdge_triangle_upper : IsEdge (IsWhitneyTriangle Ta Tb Tc x y v) Tc false 0 1 y v where
  mem _ h r := h.2.2.2.2.2 _ (norm_arc r) (re_arc (b := false) r)
    (arc_im_mem (by norm_num) (by norm_num) le_rfl r).1
  start _ h := h.2.1 _ (coe_arc_eq (by norm_num) (by norm_num) le_rfl ⟨le_rfl, by norm_num⟩
    (by simp) (by simp) (by simp))
  stop _ h := h.2.2.1 _ (coe_arc_top (by norm_num) (by norm_num))

/-- The sign of a class of triangles. -/
def triangleSign (ga : C(Ta, Circle)) (gb : C(Tb, Circle)) (gc : C(Tc, Circle))
    (ψ : TriangleClass Ta Tb Tc x y v) : ℤˣ :=
  edgeSign (Q := IsWhitneyTriangle Ta Tb Tc x y v) isEdge_triangle_right ga ψ *
    edgeSign (Q := IsWhitneyTriangle Ta Tb Tc x y v) isEdge_triangle_lower gb ψ *
    edgeSign (Q := IsWhitneyTriangle Ta Tb Tc x y v) isEdge_triangle_upper gc ψ

theorem isEdge_rectangle_right :
    IsEdge (BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v)) Ta true (-1) 1
      x v where
  mem _ h r := (h _ (norm_arc r)).2.2.2.2.1 (re_arc (b := true) r)
  start _ h := (h _ (norm_arc _)).1 (coe_arc_bottom (by norm_num) le_rfl)
  stop _ h := (h _ (norm_arc _)).2.2.2.1 (coe_arc_top le_rfl (by norm_num))

theorem isEdge_rectangle_lower :
    IsEdge (BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v)) Tb false (-1)
      (-1 / 2) x y where
  mem _ h r := (h _ (norm_arc r)).2.2.2.2.2.1 (re_arc (b := false) r)
    (arc_im_mem le_rfl (by norm_num) (by norm_num) r).2
  start _ h := (h _ (norm_arc _)).1 (coe_arc_bottom (by norm_num) (by norm_num))
  stop _ h := (h _ (norm_arc _)).2.1 (re_arc (b := false) _)
    (arc_im_eq le_rfl (by norm_num) (by norm_num) ⟨by norm_num, le_rfl⟩)

theorem isEdge_rectangle_middle :
    IsEdge (BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v)) Tc false (-1 / 2)
      (1 / 2) y z where
  mem _ h r := (h _ (norm_arc r)).2.2.2.2.2.2.1 (re_arc (b := false) r)
    (arc_im_mem (by norm_num) (by norm_num) (by norm_num) r).1
    (arc_im_mem (by norm_num) (by norm_num) (by norm_num) r).2
  start _ h := (h _ (norm_arc _)).2.1 (re_arc (b := false) _)
    (arc_im_eq (by norm_num) (by norm_num) (by norm_num) ⟨le_rfl, by norm_num⟩)
  stop _ h := (h _ (norm_arc _)).2.2.1 (re_arc (b := false) _)
    (arc_im_eq (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, le_rfl⟩)

theorem isEdge_rectangle_upper :
    IsEdge (BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v)) Td false (1 / 2) 1
      z v where
  mem _ h r := (h _ (norm_arc r)).2.2.2.2.2.2.2 (re_arc (b := false) r)
    (arc_im_mem (by norm_num) (by norm_num) le_rfl r).1
  start _ h := (h _ (norm_arc _)).2.2.1 (re_arc (b := false) _)
    (arc_im_eq (by norm_num) (by norm_num) le_rfl ⟨le_rfl, by norm_num⟩)
  stop _ h := (h _ (norm_arc _)).2.2.2.1 (coe_arc_top (by norm_num) (by norm_num))

/-- The sign of a class of rectangles. -/
def rectangleSign (ga : C(Ta, Circle)) (gb : C(Tb, Circle)) (gc : C(Tc, Circle))
    (gd : C(Td, Circle)) (R : RectangleClass Ta Tb Tc Td x y z v) : ℤˣ :=
  edgeSign isEdge_rectangle_right ga R * edgeSign isEdge_rectangle_lower gb R *
    edgeSign isEdge_rectangle_middle gc R * edgeSign isEdge_rectangle_upper gd R

/-! ### Square roots along all edges -/

variable {κ : Type*}

/-- The points over `T`, with further complex coordinates of which that of index `k` is a square
root of `g`. -/
def lifted (g : C(T, Circle)) (k : κ) : Set (X × (κ → ℂ)) :=
  {p | ∃ h : p.1 ∈ T, p.2 k ^ 2 = g ⟨p.1, h⟩}

/-- Classes of maps are carried along a map of spaces. -/
def mapClass {Y : Type*} [TopologicalSpace Y] (π : C(Y, X)) {Q' : C(closedBall (0 : ℂ) 1, Y) → Prop}
    (h : ∀ u, Q' u → Q (π.comp u)) :
    (Quot fun a b : {u // Q' u} => ContinuousMap.HomotopicWith a.1 b.1 Q') →
      Quot fun a b : {u // Q u} => ContinuousMap.HomotopicWith a.1 b.1 Q :=
  Quot.map (fun u => ⟨π.comp u.1, h _ u.2⟩) fun _ _ ⟨H⟩ =>
    ⟨{ toFun := fun a => π (H a)
       map_zero_left := fun a => congrArg π (H.apply_zero a)
       map_one_left := fun a => congrArg π (H.apply_one a)
       prop' := fun a => h _ (H.prop' a) }⟩

theorem edgeSign_mapClass {Q' : C(closedBall (0 : ℂ) 1, X × (κ → ℂ)) → Prop} {k : κ}
    {p' q' : X × (κ → ℂ)} (h : IsEdge Q T b s t p q) (g : C(T, Circle))
    (h' : IsEdge Q' (lifted g k) b s t p' q') (hQ : ∀ u, Q' u → Q (ContinuousMap.fst.comp u)) (φ) :
    edgeSign h g (mapClass ContinuousMap.fst hQ φ) = halfSign (p'.2 k) * halfSign (q'.2 k) := by
  obtain ⟨u, hu⟩ := φ
  refine (rootSign_eq (V := fun r => (u (arc b s t r)).2 k) (by fun_prop)
    (fun r => (h'.mem u hu r).choose_spec) s t).trans ?_
  rw [h'.start u hu, h'.stop u hu]

/-- A square root of `g` along an edge, as a function of the height, with a prescribed value. -/
theorem IsEdge.exists_root (h : IsEdge Q T b s t p q) (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (g : C(T, Circle)) {u : C(closedBall (0 : ℂ) 1, X)} (hu : Q u) (k : κ) {r : ℝ} {w : κ → ℂ}
    (hw : r ∈ Icc s t → (u (arc b s t r), w) ∈ lifted g k) :
    ∃ R : C(ℝ, ℂ), R r = w k ∧ ∀ (z : closedBall (0 : ℂ) 1) (V : κ → ℂ), ‖(z : ℂ)‖ = 1 →
      (bif b then 0 ≤ (z : ℂ).re else (z : ℂ).re ≤ 0) → (z : ℂ).im ∈ Icc s t →
      V k = R (z : ℂ).im → (u z, V) ∈ lifted g k := by
  obtain ⟨R, hR, hR'⟩ := exists_root_on ⟨fun y => g ⟨u (arc b s t y), h.mem u hu y⟩, by fun_prop⟩
    (isClosed_Icc (a := s) (b := t)) (r := r) (w := w k) fun hr => (hw hr).choose_spec
  refine ⟨R, hR, fun z V hz hb hi hV => ?_⟩
  have e : arc b s t (z : ℂ).im = z :=
    eq_of_im_eq (norm_arc _) hz (re_arc _) hb (arc_im_eq hs hst ht hi)
  have h1 := hR' _ hi
  have h2 := h.mem u hu (z : ℂ).im
  rw [← hV] at h1
  rw [e] at h2
  refine ⟨h2, h1.trans ?_⟩
  simp only [ContinuousMap.coe_mk, e]

theorem IsEdge.start_mem (h : IsEdge Q T b s t p q)
    (φ : Quot fun a b : {u // Q u} => ContinuousMap.HomotopicWith a.1 b.1 Q) : p ∈ T := by
  obtain ⟨u, hu⟩ := φ
  exact h.start u hu ▸ h.mem u hu s

theorem IsEdge.stop_mem (h : IsEdge Q T b s t p q)
    (φ : Quot fun a b : {u // Q u} => ContinuousMap.HomotopicWith a.1 b.1 Q) : q ∈ T := by
  obtain ⟨u, hu⟩ := φ
  exact h.stop u hu ▸ h.mem u hu t

variable {i j k l : κ} {ga : C(Ta, Circle)} {gb : C(Tb, Circle)} {gc : C(Tc, Circle)}
  {gd : C(Td, Circle)} {x' y' z' v' : X × (κ → ℂ)}

/-- The class of discs beneath one with square roots along the edges. -/
def lowerDisc : WhitneyClass (lifted ga i) (lifted gb j) x' y' → WhitneyClass Ta Tb x'.1 y'.1 :=
  mapClass (Q := IsWhitneyDisk Ta Tb x'.1 y'.1) ContinuousMap.fst fun _ h =>
    ⟨fun z hz => congrArg Prod.fst (h.1 z hz), fun z hz => congrArg Prod.fst (h.2.1 z hz),
      fun z hz hr => (h.2.2.1 z hz hr).1, fun z hz hr => (h.2.2.2 z hz hr).1⟩

theorem discSign_lowerDisc (φ : WhitneyClass (lifted ga i) (lifted gb j) x' y') :
    discSign ga gb (lowerDisc φ) =
      halfSign (x'.2 i) * halfSign (y'.2 i) * (halfSign (x'.2 j) * halfSign (y'.2 j)) :=
  congrArg₂ _ (edgeSign_mapClass _ _ (isEdge_disc true) _ φ)
    (edgeSign_mapClass _ _ (isEdge_disc false) _ φ)

/-- Some coordinates vary, the others are constant. -/
theorem exists_coordinates {ι : Type*} {e : ι → κ} (he : Function.Injective e) {r : ℝ} {w : κ → ℂ}
    {R : ι → C(ℝ, ℂ)} (h : ∀ a, R a r = w (e a)) :
    ∃ V : C(ℝ, κ → ℂ), V r = w ∧ ∀ a y, V y (e a) = R a y := by
  classical
  refine ⟨ContinuousMap.pi fun k => if h : ∃ a, e a = k then R h.choose else .const _ (w k),
    funext fun k => ?_, fun a y => ?_⟩
  · simp only [ContinuousMap.pi_eval]
    split_ifs with hk
    exacts [(h _).trans (congrArg w hk.choose_spec), rfl]
  · have hk : ∃ b, e b = e a := ⟨a, rfl⟩
    simp only [ContinuousMap.pi_eval, dif_pos hk, he hk.choose_spec]

/-- The map with further coordinates that depend on the height. -/
def withHeight (u : C(closedBall (0 : ℂ) 1, X)) (V : C(ℝ, κ → ℂ)) :
    C(closedBall (0 : ℂ) 1, X × (κ → ℂ)) :=
  u.prodMk (V.comp ⟨fun z => (z : ℂ).im, by fun_prop⟩)

theorem exists_disc_lift (he : Function.Injective ![i, j]) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Ta Tb x y u) {r : ℝ} {w : κ → ℂ}
    (hi : (u (arc true (-1) 1 r), w) ∈ lifted ga i)
    (hj : (u (arc false (-1) 1 r), w) ∈ lifted gb j) :
    ∃ V : C(ℝ, κ → ℂ), V r = w ∧
      IsWhitneyDisk (lifted ga i) (lifted gb j) (x, V (-1)) (y, V 1) (withHeight u V) := by
  obtain ⟨R, hR, hR'⟩ := (isEdge_disc true).exists_root le_rfl (by norm_num) le_rfl ga hu i
    (r := r) (w := w) fun _ => hi
  obtain ⟨S, hS, hS'⟩ := (isEdge_disc false).exists_root le_rfl (by norm_num) le_rfl gb hu j
    (r := r) (w := w) fun _ => hj
  obtain ⟨V, hV, hi⟩ := exists_coordinates (R := ![R, S]) he (r := r) (w := w)
    (Fin.forall_fin_two.2 ⟨hR, hS⟩)
  have him : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun z =>
    abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))
  refine ⟨V, hV, fun z hz => Prod.ext (hu.1 z hz) ?_, fun z hz => Prod.ext (hu.2.1 z hz) ?_,
    fun z hz hr => hR' z _ hz hr (him z) (hi 0 _), fun z hz hr => hS' z _ hz hr (him z) (hi 1 _)⟩
  · exact congrArg V (by simp [hz])
  · exact congrArg V (by simp [hz])

theorem exists_values (hij : i ≠ j) (ga : C(Ta, Circle)) (gb : C(Tb, Circle)) (ha : x ∈ Ta)
    (hb : x ∈ Tb) : ∃ w : κ → ℂ, (x, w) ∈ lifted ga i ∧ (x, w) ∈ lifted gb j := by
  classical
  obtain ⟨a, ha'⟩ := IsAlgClosed.exists_pow_nat_eq (ga ⟨x, ha⟩ : ℂ) two_pos
  obtain ⟨b, hb'⟩ := IsAlgClosed.exists_pow_nat_eq (gb ⟨x, hb⟩ : ℂ) two_pos
  exact ⟨fun k => if k = i then a else b, ⟨ha, by simpa using ha'⟩,
    ⟨hb, by simpa [hij.symm] using hb'⟩⟩

theorem exists_lowerDisc_stop (he : Function.Injective ![i, j]) (φ : WhitneyClass Ta Tb x y)
    {w : κ → ℂ} (hi : (y, w) ∈ lifted ga i) (hj : (y, w) ∈ lifted gb j) :
    ∃ (w' : κ → ℂ) (φ' : WhitneyClass (lifted ga i) (lifted gb j) (x, w') (y, w)),
      lowerDisc φ' = φ := by
  obtain ⟨u, hu⟩ := φ
  obtain ⟨V, hV, h⟩ := exists_disc_lift (r := 1) (w := w) he hu
    (by rwa [(isEdge_disc true).stop u hu]) (by rwa [(isEdge_disc false).stop u hu])
  exact ⟨V (-1), Quot.mk _ ⟨withHeight u V, hV ▸ h⟩, rfl⟩

theorem exists_lowerDisc_start (he : Function.Injective ![i, j]) (φ : WhitneyClass Ta Tb x y)
    {w : κ → ℂ} (hi : (x, w) ∈ lifted ga i) (hj : (x, w) ∈ lifted gb j) :
    ∃ (w' : κ → ℂ) (φ' : WhitneyClass (lifted ga i) (lifted gb j) (x, w) (y, w')),
      lowerDisc φ' = φ := by
  obtain ⟨u, hu⟩ := φ
  obtain ⟨V, hV, h⟩ := exists_disc_lift (r := -1) (w := w) he hu
    (by rwa [(isEdge_disc true).start u hu]) (by rwa [(isEdge_disc false).start u hu])
  exact ⟨V 1, Quot.mk _ ⟨withHeight u V, hV ▸ h⟩, rfl⟩

/-- The class of triangles beneath one with square roots along the edges. -/
def lowerTriangle : TriangleClass (lifted ga i) (lifted gb j) (lifted gc k) x' y' v' →
    TriangleClass Ta Tb Tc x'.1 y'.1 v'.1 :=
  mapClass (Q := IsWhitneyTriangle Ta Tb Tc x'.1 y'.1 v'.1) ContinuousMap.fst fun _ h =>
    ⟨fun z hz => congrArg Prod.fst (h.1 z hz), fun z hz => congrArg Prod.fst (h.2.1 z hz),
      fun z hz => congrArg Prod.fst (h.2.2.1 z hz), fun z hz hr => (h.2.2.2.1 z hz hr).1,
      fun z hz hr hi => (h.2.2.2.2.1 z hz hr hi).1, fun z hz hr hi => (h.2.2.2.2.2 z hz hr hi).1⟩

theorem triangleSign_lowerTriangle
    (ψ : TriangleClass (lifted ga i) (lifted gb j) (lifted gc k) x' y' v') :
    triangleSign ga gb gc (lowerTriangle ψ) = halfSign (x'.2 i) * halfSign (v'.2 i) *
      (halfSign (x'.2 j) * halfSign (y'.2 j)) * (halfSign (y'.2 k) * halfSign (v'.2 k)) :=
  congrArg₂ _ (congrArg₂ _ (edgeSign_mapClass _ _ isEdge_triangle_right _ ψ)
    (edgeSign_mapClass _ _ isEdge_triangle_lower _ ψ))
    (edgeSign_mapClass _ _ isEdge_triangle_upper _ ψ)

theorem exists_lowerTriangle_stop (he : Function.Injective ![i, j, k])
    (ψ : TriangleClass Ta Tb Tc x y v) {w : κ → ℂ} (hi : (v, w) ∈ lifted ga i)
    (hk : (v, w) ∈ lifted gc k) :
    ∃ (w₁ w₂ : κ → ℂ) (ψ' : TriangleClass (lifted ga i) (lifted gb j) (lifted gc k) (x, w₁) (y, w₂)
      (v, w)), lowerTriangle ψ' = ψ := by
  obtain ⟨u, hu⟩ := ψ
  obtain ⟨R, hR, hR'⟩ := isEdge_triangle_right.exists_root le_rfl (by norm_num) le_rfl ga hu i
    (r := 1) (w := w) fun _ => by rwa [isEdge_triangle_right.stop u hu]
  obtain ⟨S, hS, hS'⟩ := isEdge_triangle_lower.exists_root le_rfl (by norm_num) (by norm_num) gb hu
    j (r := 1) (w := w) fun h => absurd h.2 (by norm_num)
  obtain ⟨M, hM, hM'⟩ := isEdge_triangle_upper.exists_root (by norm_num) (by norm_num) le_rfl gc hu
    k (r := 1) (w := w) fun _ => by rwa [isEdge_triangle_upper.stop u hu]
  obtain ⟨V, hV, hc⟩ := exists_coordinates (R := ![R, S, M]) he (r := 1) (w := w) (by
    intro a
    fin_cases a
    exacts [hR, hS, hM])
  have him : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun z =>
    abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))
  refine ⟨V (-1), V 0, Quot.mk _ ⟨withHeight u V, fun z hz => Prod.ext (hu.1 z hz) ?_,
    fun z hz => Prod.ext (hu.2.1 z hz) ?_, fun z hz => Prod.ext (hu.2.2.1 z hz) ?_,
    fun z hz hr => hR' z _ hz hr (him z) (hc 0 _),
    fun z hz hr hi => hS' z _ hz hr ⟨(him z).1, hi⟩ (hc 1 _),
    fun z hz hr hi => hM' z _ hz hr ⟨hi, (him z).2⟩ (hc 2 _)⟩, rfl⟩
  · exact congrArg V (by simp [hz])
  · exact congrArg V (by simp [hz])
  · exact (congrArg V (by simp [hz])).trans hV

theorem exists_lowerTriangle (he : Function.Injective ![i, j, k]) (ga : C(Ta, Circle))
    (gb : C(Tb, Circle)) (gc : C(Tc, Circle)) (ψ : TriangleClass Ta Tb Tc x y v) :
    ∃ (w₁ w₂ w₃ : κ → ℂ) (ψ' : TriangleClass (lifted ga i) (lifted gb j) (lifted gc k) (x, w₁)
      (y, w₂) (v, w₃)), lowerTriangle ψ' = ψ := by
  obtain ⟨w, hi, hk⟩ := exists_values (he.ne (show (0 : Fin 3) ≠ 2 by decide)) ga gc
    (isEdge_triangle_right.stop_mem ψ) (isEdge_triangle_upper.stop_mem ψ)
  obtain ⟨w₁, w₂, h⟩ := exists_lowerTriangle_stop (gb := gb) he ψ hi hk
  exact ⟨w₁, w₂, w, h⟩

/-- The class of rectangles beneath one with square roots along the edges. -/
def lowerRectangle :
    RectangleClass (lifted ga i) (lifted gb j) (lifted gc k) (lifted gd l) x' y' z' v' →
      RectangleClass Ta Tb Tc Td x'.1 y'.1 z'.1 v'.1 :=
  mapClass (Q := BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x'.1 y'.1 z'.1 v'.1))
    ContinuousMap.fst fun _ h z hz => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h z hz
      exact ⟨fun e => congrArg Prod.fst (h1 e), fun e e' => congrArg Prod.fst (h2 e e'),
        fun e e' => congrArg Prod.fst (h3 e e'), fun e => congrArg Prod.fst (h4 e),
        fun e => (h5 e).1, fun e e' => (h6 e e').1, fun e e' e'' => (h7 e e' e'').1,
        fun e e' => (h8 e e').1⟩

theorem rectangleSign_lowerRectangle
    (R : RectangleClass (lifted ga i) (lifted gb j) (lifted gc k) (lifted gd l) x' y' z' v') :
    rectangleSign ga gb gc gd (lowerRectangle R) = halfSign (x'.2 i) * halfSign (v'.2 i) *
      (halfSign (x'.2 j) * halfSign (y'.2 j)) * (halfSign (y'.2 k) * halfSign (z'.2 k)) *
        (halfSign (z'.2 l) * halfSign (v'.2 l)) :=
  congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (edgeSign_mapClass _ _ isEdge_rectangle_right _ R)
    (edgeSign_mapClass _ _ isEdge_rectangle_lower _ R))
    (edgeSign_mapClass _ _ isEdge_rectangle_middle _ R))
    (edgeSign_mapClass _ _ isEdge_rectangle_upper _ R)

theorem exists_lowerRectangle (he : Function.Injective ![i, j, k, l]) (ga : C(Ta, Circle))
    (gb : C(Tb, Circle)) (gc : C(Tc, Circle)) (gd : C(Td, Circle))
    (R : RectangleClass Ta Tb Tc Td x y z v) :
    ∃ (w₁ w₂ w₃ w₄ : κ → ℂ) (R' : RectangleClass (lifted ga i) (lifted gb j) (lifted gc k)
      (lifted gd l) (x, w₁) (y, w₂) (z, w₃) (v, w₄)), lowerRectangle R' = R := by
  obtain ⟨w, hi, hl⟩ := exists_values (he.ne (show (0 : Fin 4) ≠ 3 by decide)) ga gd
    (isEdge_rectangle_right.stop_mem R) (isEdge_rectangle_upper.stop_mem R)
  obtain ⟨u, hu⟩ := R
  obtain ⟨R, hR, hR'⟩ := isEdge_rectangle_right.exists_root le_rfl (by norm_num) le_rfl ga hu i
    (r := 1) (w := w) fun _ => by rwa [isEdge_rectangle_right.stop u hu]
  obtain ⟨S, hS, hS'⟩ := isEdge_rectangle_lower.exists_root le_rfl (by norm_num) (by norm_num) gb hu
    j (r := 1) (w := w) fun h => absurd h.2 (by norm_num)
  obtain ⟨M, hM, hM'⟩ := isEdge_rectangle_middle.exists_root (by norm_num) (by norm_num)
    (by norm_num) gc hu k (r := 1) (w := w) fun h => absurd h.2 (by norm_num)
  obtain ⟨N, hN, hN'⟩ := isEdge_rectangle_upper.exists_root (by norm_num) (by norm_num) le_rfl gd hu
    l (r := 1) (w := w) fun _ => by rwa [isEdge_rectangle_upper.stop u hu]
  obtain ⟨V, hV, hc⟩ := exists_coordinates (R := ![R, S, M, N]) he (r := 1) (w := w) (by
    intro a
    fin_cases a
    exacts [hR, hS, hM, hN])
  have him : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun z =>
    abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))
  refine ⟨V (-1), V (-1 / 2), V (1 / 2), w, Quot.mk _ ⟨withHeight u V, fun z hz => ?_⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hu z hz
  exact ⟨fun e => Prod.ext (h1 e) (congrArg V (by simp [e])),
    fun e e' => Prod.ext (h2 e e') (congrArg V e'), fun e e' => Prod.ext (h3 e e') (congrArg V e'),
    fun e => Prod.ext (h4 e) ((congrArg V (by simp [e])).trans hV),
    fun e => hR' z _ hz e (him z) (hc 0 _), fun e e' => hS' z _ hz e ⟨(him z).1, e'⟩ (hc 1 _),
    fun e e' e'' => hM' z _ hz e ⟨e', e''⟩ (hc 2 _),
    fun e e' => hN' z _ hz e ⟨e', (him z).2⟩ (hc 3 _)⟩

end RefinedNotions.SignedNaturality.EdgeSigns
