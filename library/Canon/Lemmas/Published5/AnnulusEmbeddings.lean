/-
The embeddings of annuli and a marked disc in each other, and the isotopy between the two ways to
put two annuli around the disc.
-/
import Canon.Lemmas.Published5.RadialMap
import Canon.Published5.AnnulusAction

/-!
# Annuli around a marked disc

The embeddings that enter the action of annuli on a marked disc exist, and each is determined by the
maps of the plane that give it.

* `Published5.IsGivenBy.unique`, `Published5.IsGivenBy.comp`, `Published5.IsGivenBy.coversMarks`:
  morphisms given by maps of the plane.
* `Published5.exists_stack`, `Published5.exists_attachFirst`, `Published5.exists_attach`: the
  embeddings of the action.
* `Published5.exists_around`: the isotopy of its associativity.
-/

universe u

open scoped ContDiff
open CategoryTheory FactorizationHomology FactorizationHomology.MarkedPointSurface
open InfinityCat.OperadicNerve

noncomputable section

namespace Published5

theorem isRadial_shrink : IsRadial shrink := by
  refine ⟨fun s => (√(1 + s))⁻¹, fun s hs => ?_, fun _ => rfl⟩
  have h0 : 0 < 1 + s := by linarith
  have h1 : 0 < √(1 + s) := Real.sqrt_pos.2 h0
  have hd : HasDerivAt (fun s => (√(1 + s))⁻¹) _ s :=
    (((hasDerivAt_id s).const_add 1).sqrt h0.ne').inv h1.ne'
  refine ⟨((contDiffAt_const.add contDiffAt_id).sqrt h0.ne').inv h1.ne', inv_pos.2 h1, ?_⟩
  rw [hd.deriv]
  have h2 : √(1 + s) ^ 2 = 1 + s := Real.sq_sqrt h0.le
  have h3 : (√(1 + s))⁻¹ + 2 * s * (-(1 / (2 * √(1 + s))) / √(1 + s) ^ 2) =
      (√(1 + s) * √(1 + s) ^ 2)⁻¹ := by
    field_simp
    rw [h2]
    ring
  exact (inv_pos.2 (by positivity)).trans_eq h3.symm

theorem isRadial_push : IsRadial push := by
  refine ⟨fun s => 1 + (√s)⁻¹, fun s hs => ?_, fun p => ?_⟩
  · have h1 : 0 < √s := Real.sqrt_pos.2 hs
    have hd : HasDerivAt (fun s => 1 + (√s)⁻¹) _ s :=
      (((hasDerivAt_id s).sqrt hs.ne').inv h1.ne').const_add 1
    refine ⟨contDiffAt_const.add ((contDiffAt_id.sqrt hs.ne').inv h1.ne'), by positivity, ?_⟩
    rw [hd.deriv]
    have h2 : √s ^ 2 = s := Real.sq_sqrt hs.le
    have h3 : 1 + (√s)⁻¹ + 2 * s * (-(1 / (2 * √s)) / √s ^ 2) = 1 := by
      rw [h2]
      field_simp
      ring
    exact one_pos.trans_eq h3.symm
  · exact congrArg (fun r : ℝ => (1 + r⁻¹) • p) (Real.sqrt_sq (norm_nonneg p)).symm

/-- The map `u` of the plane *is central*: near the origin it is smooth, with a positive multiple of
the identity as derivative at the origin. -/
def IsCentral (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiffAt ℝ ∞ u 0 ∧
    ∃ c : ℝ, 0 < c ∧ HasFDerivAt u (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0

namespace IsCentral

variable {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

protected theorem id : IsCentral id :=
  ⟨contDiffAt_id, 1, one_pos, (hasFDerivAt_id 0).congr_fderiv (one_smul _ _).symm⟩

theorem comp (hv : IsCentral v) (hu : IsCentral u) (h : u 0 = 0) : IsCentral (v ∘ u) := by
  obtain ⟨hd, c, hc, hf⟩ := hu
  obtain ⟨hd', c', hc', hf'⟩ := hv
  rw [← h] at hd' hf'
  refine ⟨hd'.comp 0 hd, c' * c, mul_pos hc' hc, (hf'.comp 0 hf).congr_fderiv ?_⟩
  ext v
  simp
  ring

theorem lineMap (hu : IsCentral u) (hv : IsCentral v) (t : unitInterval) :
    IsCentral fun p => AffineMap.lineMap (u p) (v p) t.1 := by
  obtain ⟨hd, c, hc, hf⟩ := hu
  obtain ⟨hd', c', hc', hf'⟩ := hv
  refine ⟨(contDiffAt_const.smul (hd'.sub hd)).add hd, AffineMap.lineMap c c' t.1,
    (convex_Ioi (0 : ℝ)).lineMap_mem hc hc' t.2,
    (((hf'.sub hf).const_smul t.1).add hf).congr_fderiv ?_⟩
  ext v
  simp [AffineMap.lineMap_apply_ring]
  ring

theorem det_fderiv_pos (hu : IsCentral u) :
    0 < LinearMap.det (fderiv ℝ u 0 :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨-, c, hc, hf⟩ := hu
  rw [hf.fderiv]
  simpa using pow_pos hc 2

end IsCentral

theorem isCentral_shrink : IsCentral shrink := by
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => (√(1 + ‖p‖ ^ 2))⁻¹ :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun p => by positivity).inv
      fun p => by positivity
  refine ⟨(h.smul contDiff_id).contDiffAt, 1, one_pos,
    ((h.differentiable (by simp) 0).hasFDerivAt.smul (hasFDerivAt_id 0)).congr_fderiv ?_⟩
  ext v
  simp

/-- The embedding of the annulus in itself by a radial map. -/
def ringMap {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : IsRadial u) :
    annulus.{u} ⟶ annulus.{u} :=
  opensHom u (fun _ hx => hu.contDiffAt hx) (fun _ hx => hu.det_fderiv_pos hx) hu.injective
    (fun _ hx => hu.ne_zero hx)

/-- The embedding of the marked disc in itself by a radial map that is smooth at the origin. -/
def core {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : IsRadial u)
    (hu' : IsCentral u) : markedPlane.{u} ⟶ markedPlane :=
  ⟨Surface.planeHom u
      (contDiff_iff_contDiffAt.2 fun p => if h : p = 0 then h ▸ hu'.1 else hu.contDiffAt h)
      hu.injective fun p => if h : p = 0 then h ▸ hu'.det_fderiv_pos else hu.det_fderiv_pos h,
    fun p => by
      refine Finset.mem_singleton.trans (Iff.trans ?_ Finset.mem_singleton.symm)
      constructor
      · intro h
        by_contra hp
        exact hu.ne_zero (fun h => hp (congrArg ModelDisk.ofPlane h)) (congrArg ModelDisk.toPlane h)
      · rintro rfl
        exact congrArg ModelDisk.ofPlane hu.map_zero⟩

/-- The embedding of one piece in another by a radial map.  The marked disc can only be embedded in
the marked disc, and by a map that is smooth at the origin. -/
def radialHom {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : IsRadial u) :
    ∀ {i j : ℕ}, (i = 0 → j = 0 ∧ IsCentral u) → (piece.{u} i ⟶ piece j)
  | 0, 0, h => core hu (h rfl).2
  | 0, _ + 1, h => absurd (h rfl).1 (Nat.succ_ne_zero _)
  | _ + 1, 0, _ => ⟨ringMap hu ≫ (Surface.plane.{u} false).ofRestrict _,
      fun p => iff_of_false (fun h => (ringMap hu |>.1 p).2
        (congrArg ModelDisk.toPlane (Finset.mem_singleton.1 h))) (Finset.notMem_empty _)⟩
  | _ + 1, _ + 1, _ => unmarkedFunctor.map (ringMap hu)

theorem position_radialHom {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : IsRadial u) : ∀ {i j : ℕ} (h : i = 0 → j = 0 ∧ IsCentral u) (x : (piece.{u} i).surface),
      position (MarkedPointSurface.forget.map (radialHom (j := j) hu h) x) = u (position x)
  | 0, 0, _, _ => rfl
  | 0, _ + 1, h, _ => absurd (h rfl).1 (Nat.succ_ne_zero _)
  | _ + 1, 0, _, _ => rfl
  | _ + 1, _ + 1, _, _ => rfl

theorem position_injective : ∀ i, Function.Injective (position.{u} (i := i))
  | 0 => fun _ _ h => congrArg ModelDisk.ofPlane h
  | _ + 1 => fun _ _ h => Subtype.ext (congrArg ModelDisk.ofPlane h)

theorem position_ne_zero : ∀ {i : ℕ}, i ≠ 0 → ∀ x : (piece.{u} i).surface, position x ≠ 0
  | 0, h, _ => absurd rfl h
  | _ + 1, _, x => x.2

/-- An embedding of one piece in another is determined by the positions of its values. -/
theorem hom_ext_position {i j : ℕ} {f g : piece.{u} i ⟶ piece j}
    (h : ∀ x, position (MarkedPointSurface.forget.map f x) =
      position (MarkedPointSurface.forget.map g x)) : f = g :=
  Subtype.ext (Subtype.ext (ContinuousMap.ext fun x => position_injective j (h x)))

theorem continuous_ringMap {T : Type*} [TopologicalSpace T]
    {u : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : ∀ t, IsRadial (u t))
    (hc : ∀ q : T × EuclideanSpace ℝ (Fin 2), q.2 ≠ 0 →
      ContinuousAt (fun q : T × EuclideanSpace ℝ (Fin 2) => u q.1 q.2) q) :
    Continuous fun t => ringMap.{u} (hu t) :=
  continuous_opensHom u _ _ _ _ hc

/-- Embeddings of pieces by radial maps that depend continuously on a parameter depend continuously
on it. -/
theorem continuous_radialHom {T : Type*} [TopologicalSpace T]
    {u : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : ∀ t, IsRadial (u t))
    (hc : ∀ q : T × EuclideanSpace ℝ (Fin 2), q.2 ≠ 0 →
      ContinuousAt (fun q : T × EuclideanSpace ℝ (Fin 2) => u q.1 q.2) q) :
    ∀ {i j : ℕ} (h : ∀ t, i = 0 → j = 0 ∧ IsCentral (u t))
      (_ : i = 0 → Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => u q.1 q.2),
      Continuous fun t => radialHom.{u} (hu t) (i := i) (j := j) (h t)
  | 0, 0, _, h' => Continuous.subtype_mk (Surface.continuous_planeHom _ _ _ _ (h' rfl)) _
  | 0, _ + 1, h, _ => continuous_iff_continuousAt.2 fun t => absurd (h t rfl).1 (Nat.succ_ne_zero _)
  | _ + 1, 0, _, _ => Continuous.subtype_mk ((Surface.continuous_comp false _ _ _).comp
      ((continuous_ringMap hu hc).prodMk continuous_const)) _
  | _ + 1, _ + 1, _, _ => Continuous.subtype_mk (continuous_ringMap hu hc) _

variable {m n : ℕ}
  {f : Fin (m + 1) → Fin (n + 1) × (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}

/-- The maps `(f i).2` of the plane *nest* the `i`-th piece in the piece of number `(f i).1`: they
are radial, the marked disc is put in the marked disc smoothly, and of two pieces put in the same
one the later lies outside. -/
def IsNesting
    (f : Fin (m + 1) → Fin (n + 1) × (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) :
    Prop :=
  (∀ i, IsRadial (f i).2) ∧ ((f 0).1 = 0 ∧ IsCentral (f 0).2) ∧
    ∀ i i', i < i' → (f i).1 = (f i').1 → ∀ p q, q ≠ 0 → ‖(f i).2 p‖ < ‖(f i').2 q‖

theorem IsNesting.side (h : IsNesting f) (i : Fin (m + 1)) (hi : (i : ℕ) = 0) :
    ((f i).1 : ℕ) = 0 ∧ IsCentral (f i).2 := by
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨congrArg Fin.val h.2.1.1, h.2.1.2⟩

/-- The morphism that nests the pieces. -/
def nestedHom (h : IsNesting f) : discRings.{u} m ⟶ discRings n :=
  Fam.Hom.ofIndexed (X := discRings m) (Y := discRings n) (fun i => (f i).1)
    (fun i => radialHom (h.1 i) (h.side i)) (fun _ => Surface.injective_forget_false_map _)
    fun i i' hi x x' e => by
      refine (h.2.2 i i' hi (congrArg Sigma.fst e) (position x) (position x')
        (position_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hi)) x')).ne (congrArg norm ?_)
      exact ((position_radialHom (h.1 i) (h.side i) x).symm.trans
        (congrArg (fun z : Σ j : Fin (n + 1), (piece.{u} j).surface => position z.2) e)).trans
          (position_radialHom (h.1 i') (h.side i') x')

theorem isGivenBy_nestedHom (h : IsNesting f) : IsGivenBy (nestedHom.{u} h) f :=
  fun i => ⟨radialHom (h.1 i) (h.side i), rfl, position_radialHom _ _⟩

/-- Nested pieces depend continuously on a parameter when the maps of the plane do. -/
theorem continuous_nestedHom {T : Type*} [TopologicalSpace T] (α : Fin (m + 1) → Fin (n + 1))
    {u : T → Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ t, IsNesting fun i => (α i, u t i))
    (hc : ∀ i, ∀ q : T × EuclideanSpace ℝ (Fin 2), q.2 ≠ 0 →
      ContinuousAt (fun q : T × EuclideanSpace ℝ (Fin 2) => u q.1 i q.2) q)
    (h0 : Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => u q.1 0 q.2) :
    Continuous fun t => nestedHom.{u} (h t) :=
  Fam.Hom.continuous_ofIndexed (X := discRings m) (Y := discRings n) α
    (fun t i => radialHom ((h t).1 i) ((h t).side i)) _ _ fun i =>
      continuous_radialHom (fun t => (h t).1 i) (hc i) (fun t => (h t).side i) fun hi =>
        (Fin.ext hi : i = (0 : Fin (m + 1))) ▸ h0

theorem IsGivenBy.index_eq {F : discRings.{u} m ⟶ discRings n} (hF : IsGivenBy F f) :
    Fam.Hom.index F = fun i => some (f i).1 := by
  refine funext fun i => ?_
  obtain ⟨e, he, -⟩ := hF i
  exact congrArg (Sum.elim (fun _ => none) fun p => some p.1) he

theorem IsGivenBy.unique {F F' : discRings.{u} m ⟶ discRings n} (hF : IsGivenBy F f)
    (hF' : IsGivenBy F' f) : F = F' :=
  Subtype.ext (funext fun i => by
    obtain ⟨e, he, h⟩ := hF i
    obtain ⟨e', he', h'⟩ := hF' i
    rw [hom_ext_position fun x => (h x).trans (h' x).symm] at he
    exact he.trans he'.symm)

theorem IsGivenBy.comp {l : ℕ} {F : discRings.{u} l ⟶ discRings m} {G : discRings m ⟶ discRings n}
    {f : Fin (l + 1) → Fin (m + 1) × (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {g : Fin (m + 1) → Fin (n + 1) × (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    (hF : IsGivenBy F f) (hG : IsGivenBy G g) :
    IsGivenBy (F ≫ G) fun i => ((g (f i).1).1, (g (f i).1).2 ∘ (f i).2) := fun i => by
  obtain ⟨e, he, h⟩ := hF i
  obtain ⟨e', he', h'⟩ := hG (f i).1
  exact ⟨e ≫ e', (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨_, e, e', he, he', rfl⟩,
    fun x => (h' _).trans (congrArg _ (h x))⟩

theorem mem_marks_piece_iff : ∀ {i : ℕ} {x : (piece.{u} i).surface},
    x ∈ (piece i).marks ↔ i = 0 ∧ position x = 0
  | 0, _ => Finset.mem_singleton.trans ⟨fun h => ⟨rfl, congrArg ModelDisk.toPlane h⟩,
      fun h => congrArg ModelDisk.ofPlane h.2⟩
  | _ + 1, _ => iff_of_false (Finset.notMem_empty _) fun h => Nat.succ_ne_zero _ h.1

/-- A morphism given by maps of the plane covers the marked points. -/
theorem IsGivenBy.coversMarks {F : discRings.{u} m ⟶ discRings n} (hF : IsGivenBy F f) :
    CoversMarks F := fun j q hq => by
  obtain ⟨e, he, -⟩ := hF 0
  have hx : (ModelDisk.ofPlane 0 : (piece.{u} 0).surface) ∈ (piece 0).marks :=
    mem_marks_piece_iff.2 ⟨rfl, rfl⟩
  obtain ⟨h0, h1⟩ := mem_marks_piece_iff.1 ((e.2 _).2 hx)
  obtain ⟨h0', h1'⟩ := mem_marks_piece_iff.1 hq
  obtain rfl : (f 0).1 = j := Fin.ext (h0.trans h0'.symm)
  exact ⟨(0 : Fin (m + 1)), e, he, _, position_injective _ (h1.trans h1'.symm)⟩

theorem norm_shrink_lt (p : EuclideanSpace ℝ (Fin 2)) : ‖shrink p‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (Set.mem_univ p))

theorem norm_push {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) : ‖push p‖ = ‖p‖ + 1 := by
  have h0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  rw [push, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, inv_mul_cancel₀ h0.ne',
    one_mul]

theorem norm_shrink_lt_norm_push (p : EuclideanSpace ℝ (Fin 2)) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ≠ 0) : ‖shrink p‖ < ‖push q‖ := by
  rw [norm_push hq]
  exact (norm_shrink_lt p).trans (lt_add_of_pos_left _ (norm_pos_iff.2 hq))

/-- Two annuli beside a marked disc can be put in each other. -/
theorem exists_stack : ∃ F : discRings.{u} 2 ⟶ discRings 1,
    IsGivenBy F ![(0, id), (1, shrink), (1, push)] := by
  refine ⟨nestedHom ⟨fun i => ?_, ⟨rfl, IsCentral.id⟩, fun i i' hi hα p q hq => ?_⟩,
    isGivenBy_nestedHom _⟩
  · fin_cases i
    exacts [IsRadial.id, isRadial_shrink, isRadial_push]
  · fin_cases i <;> fin_cases i' <;>
      first | exact absurd hi (by decide) | exact absurd hα (by decide) | skip
    exact norm_shrink_lt_norm_push p hq

/-- The first of two annuli beside a marked disc can be put around it. -/
theorem exists_attachFirst : ∃ F : discRings.{u} 2 ⟶ discRings 1,
    IsGivenBy F ![(0, shrink), (0, push), (1, id)] := by
  refine ⟨nestedHom ⟨fun i => ?_, ⟨rfl, isCentral_shrink⟩, fun i i' hi hα p q hq => ?_⟩,
    isGivenBy_nestedHom _⟩
  · fin_cases i
    exacts [isRadial_shrink, isRadial_push, IsRadial.id]
  · fin_cases i <;> fin_cases i' <;>
      first | exact absurd hi (by decide) | exact absurd hα (by decide) | skip
    exact norm_shrink_lt_norm_push p hq

/-- An annulus beside a marked disc can be put around it. -/
theorem exists_attach : ∃ G : discRings.{u} 1 ⟶ discRings 0,
    IsGivenBy G ![(0, shrink), (0, push)] := by
  refine ⟨nestedHom ⟨fun i => ?_, ⟨rfl, isCentral_shrink⟩, fun i i' hi hα p q hq => ?_⟩,
    isGivenBy_nestedHom _⟩
  · fin_cases i
    exacts [isRadial_shrink, isRadial_push]
  · fin_cases i <;> fin_cases i' <;> first | exact absurd hi (by decide) | skip
    exact norm_shrink_lt_norm_push p hq

/-- The maps of the plane on the way from one way to put two annuli around the marked disc to the
other. -/
def aroundMaps (t : unitInterval) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ![fun p => AffineMap.lineMap (shrink p) (shrink (shrink p)) t.1,
    fun p => AffineMap.lineMap (push (shrink p)) (shrink (push p)) t.1,
    fun p => AffineMap.lineMap (push (push p)) (push p) t.1]

theorem isNesting_aroundMaps (t : unitInterval) :
    IsNesting fun i => ((0 : Fin 1), aroundMaps t i) := by
  have h01 : ∀ p q, q ≠ 0 → ‖aroundMaps t 0 p‖ < ‖aroundMaps t 1 q‖ := fun p q hq =>
    isRadial_shrink.norm_lineMap_lt (isRadial_shrink.comp isRadial_shrink)
      (isRadial_push.comp isRadial_shrink) (isRadial_shrink.comp isRadial_push) t
      (norm_shrink_lt_norm_push p (isRadial_shrink.ne_zero hq))
      (isRadial_shrink.norm_lt_norm (norm_shrink_lt_norm_push p hq))
  have h12 : ∀ p q, q ≠ 0 → ‖aroundMaps t 1 p‖ < ‖aroundMaps t 2 q‖ := fun p q hq =>
    (isRadial_push.comp isRadial_shrink).norm_lineMap_lt (isRadial_shrink.comp isRadial_push)
      (isRadial_push.comp isRadial_push) isRadial_push t
      (isRadial_push.norm_lt_norm (norm_shrink_lt_norm_push p hq)) (norm_shrink_lt_norm_push _ hq)
  refine ⟨fun i => ?_, ⟨rfl, isCentral_shrink.lineMap (isCentral_shrink.comp isCentral_shrink
    isRadial_shrink.map_zero) t⟩, fun i i' hi _ p q hq => ?_⟩
  · fin_cases i
    · exact isRadial_shrink.lineMap (isRadial_shrink.comp isRadial_shrink) t
    · exact (isRadial_push.comp isRadial_shrink).lineMap (isRadial_shrink.comp isRadial_push) t
    · exact (isRadial_push.comp isRadial_push).lineMap isRadial_push t
  · fin_cases i <;> fin_cases i' <;> first | exact absurd hi (by decide) | skip
    · exact h01 p q hq
    · exact (h01 p q hq).trans (h12 q q hq)
    · exact h12 p q hq

theorem continuousAt_push {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) : ContinuousAt push p :=
  (isRadial_push.contDiffAt hp).continuousAt

theorem continuous_shrink : Continuous shrink :=
  continuousOn_univ.1 OpenPartialHomeomorph.univUnitBall.continuousOn

theorem continuousAt_lineMap {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (q : unitInterval × EuclideanSpace ℝ (Fin 2)) (hu : ContinuousAt u q.2)
    (hv : ContinuousAt v q.2) :
    ContinuousAt (fun q : unitInterval × EuclideanSpace ℝ (Fin 2) =>
      AffineMap.lineMap (u q.2) (v q.2) q.1.1) q :=
  have hu := ContinuousAt.comp (f := Prod.snd) hu continuousAt_snd
  have hv := ContinuousAt.comp (f := Prod.snd) hv continuousAt_snd
  ((continuous_subtype_val.comp continuous_fst).continuousAt.smul (hv.sub hu)).add hu

theorem continuousAt_aroundMaps (i : Fin 3) {q : unitInterval × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) :
    ContinuousAt (fun q : unitInterval × EuclideanSpace ℝ (Fin 2) => aroundMaps q.1 i q.2) q := by
  have hs := continuous_shrink.continuousAt (x := q.2)
  have hp := continuousAt_push hq
  fin_cases i
  · exact continuousAt_lineMap (u := shrink) (v := shrink ∘ shrink) q hs
      (continuous_shrink.comp continuous_shrink).continuousAt
  · exact continuousAt_lineMap (u := push ∘ shrink) (v := shrink ∘ push) q
      ((continuousAt_push (isRadial_shrink.ne_zero hq)).comp hs)
      (continuous_shrink.continuousAt.comp hp)
  · exact continuousAt_lineMap (u := push ∘ push) (v := push) q
      ((continuousAt_push (isRadial_push.ne_zero hq)).comp hp) hp

theorem continuous_nestedHom_aroundMaps :
    Continuous fun t => nestedHom.{u} (isNesting_aroundMaps t) :=
  continuous_nestedHom _ _ (fun i _ hq => continuousAt_aroundMaps i hq)
    (continuous_iff_continuousAt.2 fun q => continuousAt_lineMap (u := shrink)
      (v := shrink ∘ shrink) q continuous_shrink.continuousAt
      (continuous_shrink.comp continuous_shrink).continuousAt)

/-- Along straight lines one way to put two annuli around the marked disc is isotopic to the other.
-/
theorem exists_around {F F' : discRings.{u} 2 ⟶ discRings 1} {G : discRings 1 ⟶ discRings 0}
    (hF : IsGivenBy F ![(0, id), (1, shrink), (1, push)])
    (hF' : IsGivenBy F' ![(0, shrink), (0, push), (1, id)])
    (hG : IsGivenBy G ![(0, shrink), (0, push)]) :
    ∃ γ : Path (F ≫ G) (F' ≫ G), ∀ t : unitInterval, IsGivenBy (γ t)
      ![(0, fun p => AffineMap.lineMap (shrink p) (shrink (shrink p)) t.1),
        (0, fun p => AffineMap.lineMap (push (shrink p)) (shrink (push p)) t.1),
        (0, fun p => AffineMap.lineMap (push (push p)) (push p) t.1)] := by
  refine ⟨⟨⟨fun t => nestedHom (isNesting_aroundMaps t), continuous_nestedHom_aroundMaps⟩,
    (isGivenBy_nestedHom (isNesting_aroundMaps 0)).unique fun i => ?_,
    (isGivenBy_nestedHom (isNesting_aroundMaps 1)).unique fun i => ?_⟩, fun t i => ?_⟩
  · obtain ⟨e, he, h⟩ := hF.comp hG i
    fin_cases i <;> exact ⟨e, he, fun x => (h x).trans (AffineMap.lineMap_apply_zero _ _).symm⟩
  · obtain ⟨e, he, h⟩ := hF'.comp hG i
    fin_cases i <;> exact ⟨e, he, fun x => (h x).trans (AffineMap.lineMap_apply_one _ _).symm⟩
  · have h := isGivenBy_nestedHom.{u} (isNesting_aroundMaps t) i
    fin_cases i <;> exact h

end Published5
