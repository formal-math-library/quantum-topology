/-
The complex trivialisations of a stabilised tangent bundle are the lifts of its classifying map.
-/
import Canon.Lemmas.Manifold.P1Lift.Classifier
import Canon.Lemmas.Manifold.P1Structure

/-!
# Complex trivialisations as lifts of the classifying map

Let `c` be a classifying map of the oriented bundle `ℝᵏ ⊕ TM`, of rank three.  The trivialisations
of the complexified bundle, `Manifold.P1Lift`, are the same as the lifts of `c` to the space of the
oriented planes with a complex frame, and the homotopies of trivialisations relative to the boundary
are the same as the vertical homotopies of these lifts relative to the boundary.

## Main definitions and results

* `Manifold.P1Fibre.TangentClassifier.ofLift`: the trivialisation of a lift.
* `Manifold.P1Fibre.TangentClassifier.lift_ofLift`, `ofLift_lift`: the two constructions are inverse
  to each other.
* `Manifold.P1Fibre.TangentClassifier.homotopic_iff`: the homotopies correspond.
-/

open Bundle CobordismProgram Module TopCat
open scoped Manifold

noncomputable section

namespace Manifold.P1Fibre

/-- The linear map of a framed plane `X`, on the subspace beneath an oriented plane `W` which is
known to be that of `X`. -/
def FramedPlane.mapOn (X : FramedPlane) {W : infiniteOrientedGrassmannian 3} (h : X.plane = W) :
    subspace W →ₗ[ℝ] (Fin 3 → ℂ) :=
  X.map ∘ₗ (LinearEquiv.ofEq _ _ (congrArg subspace h.symm)).toLinearMap

/-- The images of a basis have a real determinant with the sign of the basis. -/
theorem FramedPlane.exists_det_mapOn (X : FramedPlane) {W : infiniteOrientedGrassmannian 3}
    (h : X.plane = W) {b : Basis (Fin 3) ℝ (subspace W)} {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : ∀ i j, B i j = X.mapOn h (b j) i) : ∃ r : ℝ, r ≠ 0 ∧
      (0 < r ↔ b.orientation (M := subspace W) = orientation W) ∧ B.det = (r : ℂ) := by
  subst h
  exact X.exists_det hB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {k : ℕ}

namespace TangentClassifier

variable (c : TangentClassifier o k)

omit [FiniteDimensional ℝ E] in
/-- The maps of a continuous family of lifts are jointly continuous. -/
theorem continuous_mapOn_iso {T : Type*} [TopologicalSpace T] {s : T × M → FramedPlane}
    (hs : Continuous s) (h : ∀ p, (s p).plane = c.toMap p.2) :
    Continuous fun q : T × (Fin k → ℝ) × TangentBundle I M =>
      (s (q.1, q.2.2.proj)).mapOn (h (q.1, q.2.2.proj)) (c.iso q.2.2.proj (q.2.1, q.2.2.2)) := by
  have hπ : Continuous fun q : T × (Fin k → ℝ) × TangentBundle I M => (q.1, q.2.2.proj) :=
    continuous_fst.prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp (continuous_snd.comp continuous_snd))
  exact continuous_eval (hs.comp hπ)
    (v := fun q => (c.iso q.2.2.proj (q.2.1, q.2.2.2) : ℕ →₀ ℝ)) (fun m => (continuous_apply m).comp
      ((TangentialFibre.continuous_vec _).comp (c.continuous_iso.comp continuous_snd))) fun q =>
        (congrArg subspace (h (q.1, q.2.2.proj))).ge (c.iso q.2.2.proj (q.2.1, q.2.2.2)).2

/-- The **trivialisation of a lift** of the classifying map. -/
def ofLift (s : C(M, FramedPlane)) (h : ∀ x, (s x).plane = c.toMap x) : P1Lift o k where
  toFun x := (s x).mapOn (h x) ∘ₗ (c.iso x).toLinearMap
  continuous_toFun :=
    (c.continuous_mapOn_iso (T := Unit) (s := fun p => s p.2) (s.continuous.comp continuous_snd)
      fun p => h p.2).comp (Continuous.prodMk_right ())
  add_finrank := c.add_finrank
  det_sign x b := by
    obtain ⟨a, ha, ho⟩ := c.orientation_iff x b
    obtain ⟨r, h0, hr, hd⟩ := (s x).exists_det_mapOn (h x) (b := a)
      (B := .of fun i j => (s x).mapOn (h x) (c.iso x (stabilizedFrame c.add_finrank b j)) i)
      fun i j => by rw [ha]; rfl
    exact ⟨r, h0, hr.trans ho, hd⟩

/-- The trivialisation of a lift gives back the lift. -/
theorem lift_ofLift (s : C(M, FramedPlane)) (h : ∀ x, (s x).plane = c.toMap x) :
    c.lift (c.ofLift s h) = s := by
  refine ContinuousMap.ext fun x => FramedPlane.eq_iff.2 ⟨(h x).symm, fun v hv hv' => ?_⟩
  change (s x).mapOn (h x) (c.iso x ((c.iso x).symm ⟨v, hv⟩)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The framed plane of a trivialisation gives back its linear map. -/
theorem mapOn_comp_iso {φ : P1Lift o k} {x : M} {X : FramedPlane} (hX : X = c.lift φ x)
    (h : X.plane = c.toMap x) : X.mapOn h ∘ₗ (c.iso x).toLinearMap = φ.toFun x := by
  subst hX
  refine LinearMap.ext fun v => ?_
  change φ.toFun x ((c.iso x).symm (c.iso x v)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The lift of a trivialisation gives back the trivialisation. -/
theorem ofLift_lift (φ : P1Lift o k) : c.ofLift (c.lift φ) (fun _ => rfl) = φ :=
  P1Lift.ext_toFun (funext fun _ => c.mapOn_comp_iso rfl _)

/-- **The homotopies of trivialisations are the vertical homotopies of lifts**, in both cases
relative to the boundary. -/
theorem homotopic_iff {φ ψ : P1Lift o k} : φ.Homotopic ψ ↔
    (c.lift φ).HomotopicWith (c.lift ψ) fun h =>
      (∀ x, (h x).plane = c.toMap x) ∧ ∀ x ∈ I.boundary M, h x = c.lift φ x := by
  constructor
  · rintro ⟨F, rfl, rfl, hF, hb⟩
    refine ⟨⟨⟨⟨fun p => c.liftFun (F p.1) p.2, c.continuous_liftFun_family hF⟩,
      fun _ => rfl, fun _ => rfl⟩, fun t => ⟨fun _ => rfl, fun x hx => ?_⟩⟩⟩
    refine FramedPlane.eq_iff.2 ⟨rfl, fun v hv _ => ?_⟩
    exact LinearMap.congr_fun (hb t x hx) ((c.iso x).symm ⟨v, hv⟩)
  · rintro ⟨G⟩
    have hG (p : unitInterval × M) : (G p).plane = c.toMap p.2 := (G.prop p.1).1 p.2
    exact ⟨fun t => c.ofLift (G.toHomotopy.curry t) fun x => hG (t, x),
      P1Lift.ext_toFun (funext fun x => c.mapOn_comp_iso (G.apply_zero x) _),
      P1Lift.ext_toFun (funext fun x => c.mapOn_comp_iso (G.apply_one x) _),
      c.continuous_mapOn_iso G.continuous hG,
      fun t x hx => c.mapOn_comp_iso ((G.prop t).2 x hx) _⟩

end TangentClassifier

end Manifold.P1Fibre
