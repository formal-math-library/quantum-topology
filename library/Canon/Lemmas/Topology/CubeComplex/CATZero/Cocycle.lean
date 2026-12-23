/-
Cocycles on the edges of a simply connected cube complex.
-/
import Canon.Lemmas.Topology.CubeComplex.LabelCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cocycles on the edges of a cube complex

A cocycle gives to each oriented edge an element of a group so that the product around each
square is trivial; the labels of opposite sides may differ. It determines a covering space, whose
trivialisations are the small neighbourhoods of the points, so on a simply connected complex a
cocycle has a potential on the vertices.

## Main result

* `CubeComplex.Cocycle.exists_potential`
-/

noncomputable section

universe u w

open Set

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- Group elements on the oriented edges with trivial product around every square. -/
structure Cocycle (G : Type w) [Group G] where
  /-- The element of an oriented edge. -/
  lab : K.End → G
  /-- Reversed edges have inverse elements. -/
  lab_reverse : ∀ a, lab a.reverse = (lab a)⁻¹
  /-- The two ways round a square agree. -/
  lab_square : ∀ {n : ℕ} (e : K.cell n) (c : Fin n → Bool) {i j : Fin n}, i ≠ j →
    lab (K.side e c i) * lab (K.side e (Function.update c i (!c i)) j) =
      lab (K.side e c j) * lab (K.side e (Function.update c j (!c j)) i)

namespace Cocycle

variable {K} {G : Type w} [Group G] (Λ : K.Cocycle G)

/-- A function on the corners of a cube, trivial at the first, that changes along each side by
its element. -/
theorem exists_cornerPotential {n : ℕ} (e : K.cell n) :
    ∃ P : (Fin n → Bool) → G, P (fun _ => false) = 1 ∧
      ∀ c i, P (Function.update c i (!c i)) = P c * Λ.lab (K.side e c i) := by
  suffices key : ∀ s : Finset (Fin n), ∃ P : (Fin n → Bool) → G, P (fun _ => false) = 1 ∧
      ∀ c, ∀ i ∈ s, P (Function.update c i (!c i)) = P c * Λ.lab (K.side e c i) by
    obtain ⟨P, h₀, h⟩ := key Finset.univ
    exact ⟨P, h₀, fun c i => h c i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, rfl, fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨P, h₀, h⟩ := ih
    refine ⟨fun c => if c a then P (Function.update c a false) *
      Λ.lab (K.side e (Function.update c a false) a) else P c, by simpa using h₀, fun c i hi => ?_⟩
    rcases eq_or_ne i a with rfl | hia
    · cases hc : c i
      · simp [← hc]
      · have hu := K.side_update e (Function.update c i false) i
        have hcc : Function.update c i true = c := by rw [← hc, Function.update_eq_self]
        simp only [Function.update_idem, Function.update_self, Bool.not_false, hcc] at hu
        simp [hc, hu, Λ.lab_reverse, mul_assoc]
    · have his : i ∈ s := (Finset.mem_insert.1 hi).resolve_left hia
      cases hc : c a
      · simp [Function.update_of_ne hia.symm, hc, h c i his]
      · have hd := h (Function.update c a false) i his
        have hsq := Λ.lab_square e (Function.update c a false) hia.symm
        rw [Function.update_of_ne hia] at hd hsq
        rw [Function.update_comm hia.symm] at hd
        have hcc : Function.update c a true = c := by rw [← hc, Function.update_eq_self]
        simp only [Function.update_self, Bool.not_false, Function.update_idem, hcc] at hsq
        simp only [Function.update_of_ne hia.symm, hc, if_true, hd]
        rw [mul_assoc, mul_assoc, hsq, Function.update_comm hia.symm]

/-- The element from the first corner of a cube to the corner `c`. -/
def cornerLabel {n : ℕ} (e : K.cell n) (c : Fin n → Bool) : G :=
  (Λ.exists_cornerPotential e).choose c

/-- The first corner has the trivial element. -/
@[simp]
theorem cornerLabel_zero {n : ℕ} (e : K.cell n) : Λ.cornerLabel e (fun _ => false) = 1 :=
  (Λ.exists_cornerPotential e).choose_spec.1

/-- Along a side the element of the side is multiplied. -/
theorem cornerLabel_update {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    Λ.cornerLabel e (Function.update c i (!c i)) = Λ.cornerLabel e c * Λ.lab (K.side e c i) :=
  (Λ.exists_cornerPotential e).choose_spec.2 c i

/-- The element of a corner of a face splits at the first corner of the face. -/
theorem cornerLabel_face {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}
    (h : K.IsFace e φ e') (c : Fin m → Bool) :
    Λ.cornerLabel e (φ.applyCorner c) =
      Λ.cornerLabel e (φ.applyCorner fun _ => false) * Λ.cornerLabel e' c := by
  have key : ∀ s : Finset (Fin m), ∀ c : Fin m → Bool, (∀ i, c i = true → i ∈ s) →
      Λ.cornerLabel e (φ.applyCorner c) =
        Λ.cornerLabel e (φ.applyCorner fun _ => false) * Λ.cornerLabel e' c := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro c hc
      obtain rfl : c = fun _ => false :=
        funext fun i => by simpa using mt (hc i) (Finset.notMem_empty i)
      simp
    | @insert a s ha ih =>
      intro c hc
      cases hca : c a
      · refine ih c fun i hi => (Finset.mem_insert.1 (hc i hi)).resolve_left ?_
        rintro rfl
        simp [hca] at hi
      · have h₀ := ih (Function.update c a false) fun i hi => by
          rcases eq_or_ne i a with rfl | hia
          · simp at hi
          · rw [Function.update_of_ne hia] at hi
            exact (Finset.mem_insert.1 (hc i hi)).resolve_left hia
        have hu : c = Function.update (Function.update c a false) a
            (!Function.update c a false a) := by
          rw [Function.update_self, Function.update_idem, Bool.not_false, ← hca,
            Function.update_eq_self]
        have hf : xor (φ.flip a) (!Function.update c a false a) =
            !(φ.applyCorner (Function.update c a false) (φ.free a)) := by
          rw [Subcube.applyCorner_free, Bool.xor_not]
        rw [hu, Subcube.applyCorner_update, hf, cornerLabel_update, cornerLabel_update, h₀,
          h.side_eq, mul_assoc]
  exact key Finset.univ c fun i _ => Finset.mem_univ i

/-- The element of the first corner of the face in whose interior the point lies. -/
def offset {n : ℕ} (e : K.cell n) (q : Cube n) : G :=
  Λ.cornerLabel e ((K.exists_rep e q).choose_spec.choose.applyCorner fun _ => false)

/-- The offset read in any representation of the point. -/
theorem offset_eq {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m} {w : Cube m}
    {q : Cube n} (hw : IsInterior w) (hq : φ.apply w = q) (h : K.IsFace e φ e') :
    Λ.offset e q = Λ.cornerLabel e (φ.applyCorner fun _ => false) := by
  obtain ⟨e₁, w₁, hw₁, hq₁, h₁⟩ := (K.exists_rep e q).choose_spec.choose_spec
  exact congrArg (Λ.cornerLabel e) (K.rep_unique hw₁ hw (hq₁.trans hq.symm) h₁ h).2

/-- The offset of a point of a face. -/
theorem offset_face {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}
    (h : K.IsFace e φ e') (u : Cube m) :
    Λ.offset e (φ.apply u) =
      Λ.cornerLabel e (φ.applyCorner fun _ => false) * Λ.offset e' u := by
  obtain ⟨k, ψ, e'', w, hw, hu, hψ⟩ := K.exists_rep e' u
  rw [Λ.offset_eq hw hu hψ, Λ.offset_eq hw (by rw [Subcube.comp_apply, hu]) (h.comp hψ),
    Subcube.comp_applyCorner, Λ.cornerLabel_face h]

/-- The offset of a corner. -/
theorem offset_corner {n : ℕ} (e : K.cell n) (c : Fin n → Bool) :
    Λ.offset e (corner c) = Λ.cornerLabel e c := by
  let φ₀ : Subcube 0 n := ⟨⟨Fin.elim0, fun a => a.elim0⟩, Fin.elim0, c⟩
  obtain ⟨e', ψ, -, hv, hψ⟩ := K.exists_face_of e φ₀
  have hnr : ∀ {φ : Subcube 0 n} (j : Fin n), j ∉ Set.range φ.free := fun j ⟨a, _⟩ => a.elim0
  have hc : ψ.applyCorner (fun _ => false) = c := funext fun j => by
    rw [ψ.applyCorner_fixed _ (hnr j), hv j (hnr j)]
  have hq : ψ.apply (corner fun _ => false) = corner c := by rw [Subcube.apply_corner, hc]
  rw [Λ.offset_eq (fun i => i.elim0) hq hψ, hc]

/-- The change from the centre `x` to a nearby point. -/
def sheetLabel (x y : X) : G := by
  classical
  exact if h : ∃ p : Σ m, K.cell m × Cube m × Cube m,
      IsInterior p.2.2.1 ∧ K.map p.2.1 p.2.2.1 = y ∧ K.Near x p.2.1 p.2.2.1 p.2.2.2 then
    (Λ.offset h.choose.2.1 h.choose.2.2.2)⁻¹ else 1

/-- The offset near a preimage of `x`. -/
theorem offset_eq_mul_sheetLabel {x : X} {n : ℕ} {e : K.cell n} {z q : Cube n}
    (h : K.Near x e z q) : Λ.offset e z = Λ.offset e q * Λ.sheetLabel x (K.map e z) := by
  obtain ⟨k, φ, e', w', hw', hφw, hφ⟩ := K.exists_rep e z
  rw [← hφw] at h
  obtain ⟨hpq, hp⟩ := h.pull hφ
  have hy : ∃ p : Σ m, K.cell m × Cube m × Cube m, IsInterior p.2.2.1 ∧
      K.map p.2.1 p.2.2.1 = K.map e z ∧ K.Near x p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨⟨k, e', w', φ.pull q⟩, hw', by rw [← hφw, hφ], hp⟩
  rw [sheetLabel, dif_pos hy]
  obtain ⟨hw, hwz, hq⟩ := hy.choose_spec
  generalize hy.choose = p at hw hwz hq ⊢
  obtain ⟨m, e₁, w, q₁⟩ := p
  dsimp only at hw hwz hq ⊢
  have hm := K.eq_of_interior_eq hw' hw (by rw [← hφ, hφw, hwz])
  simp only [Sigma.mk.injEq] at hm
  obtain ⟨rfl, hm⟩ := hm
  simp only [heq_eq_eq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain rfl := hq.unique hp
  nth_rw 1 [← hpq]
  rw [Λ.offset_face hφ, mul_inv_cancel_right, Λ.offset_eq hw' hφw hφ]

/-- A point is near itself. -/
theorem near_self {n : ℕ} (e : K.cell n) (z : Cube n) : K.Near (K.map e z) e z z :=
  ⟨rfl, fun _ => by simpa [mesh] using (K.exists_mesh (K.map e z)).choose_spec.1⟩

/-- The centre has no change. -/
theorem sheetLabel_self (x : X) : Λ.sheetLabel x x = 1 := by
  obtain ⟨n, e, z, -, rfl⟩ := K.exists_interior x
  simpa using Λ.offset_eq_mul_sheetLabel (near_self e z)

/-- The points of a cube near one preimage form an open set. -/
theorem isOpen_near (x : X) {n : ℕ} (q : Cube n) :
    IsOpen {z : Cube n | ∀ j, |(z j : ℝ) - q j| < K.mesh x} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

/-- The change between the coordinates around two points. -/
def transition (x y z : X) : G :=
  Λ.sheetLabel x z * (Λ.sheetLabel y z)⁻¹

/-- The change of coordinates is locally constant. -/
theorem isOpen_transition_eq (x y : X) (g : G) :
    IsOpen {z | z ∈ K.starNhd x ∩ K.starNhd y ∧ Λ.transition x y z = g} := by
  rw [← isClosed_compl_iff]
  refine K.isClosed_of_preimage _ fun n e => ?_
  rw [preimage_compl, isClosed_compl_iff, isOpen_iff_forall_mem_open]
  rintro z ⟨⟨hx, hy⟩, hg⟩
  obtain ⟨q, hq⟩ := (K.map_mem_starNhd_iff e z).1 hx
  obtain ⟨q', hq'⟩ := (K.map_mem_starNhd_iff e z).1 hy
  refine ⟨{w | ∀ j, |(w j : ℝ) - q j| < K.mesh x} ∩ {w | ∀ j, |(w j : ℝ) - q' j| < K.mesh y},
    fun w hw => ?_, (isOpen_near x q).inter (isOpen_near y q'), hq.2, hq'.2⟩
  have hwq : K.Near x e w q := ⟨hq.1, hw.1⟩
  have hwq' : K.Near y e w q' := ⟨hq'.1, hw.2⟩
  refine ⟨⟨(K.map_mem_starNhd_iff e w).2 ⟨q, hwq⟩, (K.map_mem_starNhd_iff e w).2 ⟨q', hwq'⟩⟩, ?_⟩
  have hkey : ∀ {v : Cube n}, K.Near x e v q → K.Near y e v q' →
      Λ.transition x y (K.map e v) = (Λ.offset e q)⁻¹ * Λ.offset e q' := by
    intro v h h'
    have h₁ := Λ.offset_eq_mul_sheetLabel h
    have h₂ := Λ.offset_eq_mul_sheetLabel h'
    rw [transition, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h₁, h₂, mul_inv_cancel_right]
  rw [hkey hwq hwq', ← hg, hkey hq hq']

variable [TopologicalSpace G] [DiscreteTopology G]

/-- The covering space of a cocycle, as a bundle with discrete fibre. -/
def bundle : FiberBundleCore X X G where
  baseSet x := K.starNhd x
  isOpen_baseSet := K.isOpen_starNhd
  indexAt := id
  mem_baseSet_at := K.mem_starNhd
  coordChange x y z g := g * Λ.transition x y z
  coordChange_self x z _ g := by simp [transition]
  continuousOn_coordChange x y := by
    rintro ⟨z, g⟩ ⟨hz, -⟩
    refine ((continuousAt_const (y := g * Λ.transition x y z)).congr ?_).continuousWithinAt
    have hU : IsOpen ({w | w ∈ K.starNhd x ∩ K.starNhd y ∧
        Λ.transition x y w = Λ.transition x y z} ×ˢ ({g} : Set G)) :=
      (Λ.isOpen_transition_eq x y _).prod (isOpen_discrete _)
    filter_upwards [hU.mem_nhds ⟨⟨hz, rfl⟩, rfl⟩] with p hp
    rw [hp.1.2, show p.2 = g from hp.2]
  coordChange_comp x y z p _ g := by simp [transition, mul_assoc]

/-- The cube `e` in the sheet `h`. -/
def cubePoint {n : ℕ} (e : K.cell n) (h : G) (z : Cube n) : Λ.bundle.TotalSpace :=
  ⟨K.map e z, h * Λ.offset e z⟩

/-- The cubes of the covering space are continuous. -/
theorem continuous_cubePoint {n : ℕ} (e : K.cell n) (h : G) :
    Continuous (Λ.cubePoint e h) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(K.map e).continuous.continuousAt,
    (continuousAt_const (y := h * Λ.offset e z)).congr ?_⟩
  filter_upwards [(isOpen_near (K.map e z) z).mem_nhds (near_self (K := K) e z).2] with w hw
  change h * Λ.offset e z = h * Λ.offset e w * Λ.transition (K.map e w) (K.map e z) (K.map e w)
  rw [Λ.offset_eq_mul_sheetLabel (x := K.map e z) (q := z) ⟨rfl, hw⟩, transition,
    Λ.sheetLabel_self]
  simp [mul_assoc]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The side of an edge at one of its two corners is the end there. -/
theorem side_edge (a : K.End) : K.side a.1 (fun _ => a.2) 0 = a := by
  refine (IsEdgeAt.eq_side fun t => ?_).symm
  congr 1
  funext j
  rw [Subsingleton.elim j 0, Function.update_self]

/-- **Cocycles on a simply connected complex have potentials.** -/
theorem exists_potential [SimplyConnectedSpace X] :
    ∃ δ : X → G, ∀ a : K.End, δ a.reverse.origin = δ a.origin * Λ.lab a := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let p : Λ.bundle.TotalSpace → X := Λ.bundle.proj
  have cov : IsCoveringMap p := FiberBundle.isCoveringMap
  let b : Λ.bundle.TotalSpace := ⟨x₀, (1 : G)⟩
  let γ : ∀ x, Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  let σ : X → Λ.bundle.TotalSpace := fun x => cov.liftPath (γ x) b (γ x).source 1
  have hσ : ∀ x, (σ x).1 = x := fun x =>
    (congrFun (cov.liftPath_lifts (γ x) b (γ x).source) 1).trans (γ x).target
  refine ⟨fun x => (σ x).2, fun a => ?_⟩
  -- the lift of the edge that starts at the lift of its start
  let v : G := (σ a.origin).2
  let t : C(unitInterval, Cube 1) :=
    ⟨fun t _ => if a.2 then unitInterval.symm t else t, by
      cases a.2 <;> simp only [if_false, if_true, Bool.false_eq_true] <;> fun_prop⟩
  have ht₀ : t 0 = corner fun _ => a.2 := by
    funext j
    cases h : a.2 <;> simp [t, corner, endPoint, h]
  have ht₁ : t 1 = corner fun _ => !a.2 := by
    funext j
    cases h : a.2 <;> simp [t, corner, endPoint, h]
  let h : G := v * (Λ.offset a.1 (t 0))⁻¹
  have hstart : Λ.cubePoint a.1 h (t 0) = σ a.origin := by
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq (inv_mul_cancel_right v _))
    rw [hσ, ht₀]
    rfl
  let edge : Path (σ a.origin) (Λ.cubePoint a.1 h (t 1)) :=
    ⟨⟨fun s => Λ.cubePoint a.1 h (t s), (Λ.continuous_cubePoint _ _).comp t.continuous⟩,
      hstart, rfl⟩
  let lift : Path b (σ a.origin) :=
    ⟨cov.liftPath (γ a.origin) b (γ a.origin).source, cov.liftPath_zero _ _ _, rfl⟩
  let whole := lift.trans edge
  have hend : p (Λ.cubePoint a.1 h (t 1)) = a.reverse.origin := by
    change K.map a.1 (t 1) = _
    rw [ht₁]
    rfl
  let below : Path x₀ a.reverse.origin :=
    (whole.map cov.continuous).cast rfl hend.symm
  have hhom : ContinuousMap.HomotopicRel (γ a.reverse.origin : C(unitInterval, X)) below {0, 1} :=
    SimplyConnectedSpace.paths_homotopic (γ a.reverse.origin) below
  have hlift : (whole : C(unitInterval, Λ.bundle.TotalSpace)) =
      cov.liftPath below b below.source :=
    (cov.eq_liftPath_iff' (γ := (below : C(unitInterval, X))) (γ_0 := below.source)).2
      ⟨rfl, whole.source⟩
  have heq : σ a.reverse.origin = Λ.cubePoint a.1 h (t 1) := by
    refine (cov.liftPath_apply_one_eq_of_homotopicRel hhom b (γ _).source below.source).trans ?_
    rw [← hlift]
    exact whole.target
  change (σ a.reverse.origin).2 = v * Λ.lab a
  rw [heq]
  change v * (Λ.offset a.1 (t 0))⁻¹ * Λ.offset a.1 (t 1) = v * Λ.lab a
  have hu : Λ.cornerLabel a.1 (fun _ => !a.2) =
      Λ.cornerLabel a.1 (fun _ => a.2) * Λ.lab a := by
    have := Λ.cornerLabel_update a.1 (fun _ => a.2) 0
    rw [side_edge] at this
    rw [← this]
    congr 1
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
  rw [ht₀, ht₁, Λ.offset_corner, Λ.offset_corner, hu, mul_assoc, inv_mul_cancel_left]

end Cocycle

end CubeComplex
