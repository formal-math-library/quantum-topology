/-
Smooth curves with a nonzero tangent vector at every mark.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Family
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The space of framed curves

A framed curve is a smooth curve with a nonzero tangent vector at every mark.  The space of their
classes has the finest topology for which every holomorphic family of curves over a ball, with
tangent vectors continuous along its sections, gives a continuous map.  Forgetting the vectors is
continuous, and the torus of scalars at the marks acts.

## Main definitions

* `StableMappingClass.Recon.FramedCurve g n`, `StableMappingClass.Recon.FramedModuli g n`.
* `StableMappingClass.Recon.Framing B`: continuous vectors along the sections of a family.
* `StableMappingClass.Recon.FramedModuli.forget`: the class of the curve.

## Main results

* `StableMappingClass.Recon.FramedModuli.mk_eq_mk_iff`.
* `StableMappingClass.Recon.FramedModuli.continuous_iff`: maps out of the space.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- The differential of a map of curves at a point, as a map of `ℂ`: both tangent lines are read
in the preferred charts. -/
def curveDeriv {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (f : X → Y) (x : X) : ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ) f x

/-- The differential of the identity. -/
theorem curveDeriv_id {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (x : X) :
    curveDeriv (id : X → X) x = ContinuousLinearMap.id ℂ ℂ :=
  mfderiv_id

/-- The differential of a composite. -/
theorem curveDeriv_comp {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {f : X → Y} {f' : Y → Z} (hf' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f')
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : X) :
    curveDeriv (f' ∘ f) x = (curveDeriv f' (f x)).comp (curveDeriv f x) :=
  mfderiv_comp x (hf' (f x)) (hf x)

/-- The differential of an isomorphism of curves kills no vector but zero. -/
theorem curveDeriv_biholomorph_ne_zero {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    (e : RiemannSurface.Biholomorph X Y) (x : X) {v : ℂ} (hv : v ≠ 0) :
    curveDeriv e.toEquiv x v ≠ 0 := fun h => hv <| by
  have hc : (curveDeriv e.toEquiv.symm (e.toEquiv x)).comp (curveDeriv e.toEquiv x) =
      curveDeriv (e.toEquiv.symm ∘ e.toEquiv) x :=
    (curveDeriv_comp e.mdifferentiable_invFun e.mdifferentiable_toFun _).symm
  rw [e.toEquiv.symm_comp_self, curveDeriv_id] at hc
  have := DFunLike.congr_fun hc v
  rw [ContinuousLinearMap.comp_apply, h, map_zero] at this
  exact this.symm

/-- A smooth curve with a nonzero tangent vector at every mark. -/
structure FramedCurve (g n : ℕ) where
  /-- The curve. -/
  curve : StableNodalCurve g n
  nodes_eq : curve.nodes = 0
  /-- The vectors, read in the preferred charts at the marks. -/
  vector : Fin n → ℂ
  vector_ne : ∀ j, vector j ≠ 0

/-- An isomorphism of curves carrying the vectors to the vectors. -/
def IsFramedIso (X Y : FramedCurve g n)
    (e : RiemannSurface.Biholomorph X.curve.carrier Y.curve.carrier) : Prop :=
  IsNodalIso X.curve Y.curve e ∧
    ∀ j, curveDeriv e.toEquiv (X.curve.mark j) (X.vector j) = Y.vector j

/-- The identity is an isomorphism of framed curves. -/
theorem isFramedIso_refl (X : FramedCurve g n) :
    IsFramedIso X X (biholRefl X.curve.carrier) :=
  ⟨isNodalIso_refl _, fun j => by
    change curveDeriv id (X.curve.mark j) (X.vector j) = X.vector j
    rw [curveDeriv_id]; rfl⟩

/-- A composite of isomorphisms of framed curves is one. -/
theorem IsFramedIso.trans {X Y Z : FramedCurve g n}
    {e : RiemannSurface.Biholomorph X.curve.carrier Y.curve.carrier}
    {e' : RiemannSurface.Biholomorph Y.curve.carrier Z.curve.carrier}
    (h : IsFramedIso X Y e) (h' : IsFramedIso Y Z e') : IsFramedIso X Z (biholTrans e e') :=
  ⟨h.1.trans h'.1, fun j => by
    change curveDeriv (e'.toEquiv ∘ e.toEquiv) (X.curve.mark j) (X.vector j) = Z.vector j
    have hc : curveDeriv (e'.toEquiv ∘ e.toEquiv) (X.curve.mark j) =
        (curveDeriv e'.toEquiv (e.toEquiv (X.curve.mark j))).comp
          (curveDeriv e.toEquiv (X.curve.mark j)) :=
      curveDeriv_comp e'.mdifferentiable_toFun e.mdifferentiable_toFun _
    rw [hc, ContinuousLinearMap.comp_apply, h.2 j, ← h.1.2 j, h'.2 j]⟩

/-- The inverse of an isomorphism of framed curves is one. -/
theorem IsFramedIso.symm {X Y : FramedCurve g n}
    {e : RiemannSurface.Biholomorph X.curve.carrier Y.curve.carrier} (h : IsFramedIso X Y e) :
    IsFramedIso Y X (biholSymm e) :=
  ⟨h.1.symm, fun j => by
    change curveDeriv e.toEquiv.symm (Y.curve.mark j) (Y.vector j) = X.vector j
    have hc : (curveDeriv e.toEquiv.symm (e.toEquiv (X.curve.mark j))).comp
        (curveDeriv e.toEquiv (X.curve.mark j)) =
          curveDeriv (e.toEquiv.symm ∘ e.toEquiv) (X.curve.mark j) :=
      (curveDeriv_comp e.mdifferentiable_invFun e.mdifferentiable_toFun _).symm
    rw [← h.2 j, h.1.2 j, ← ContinuousLinearMap.comp_apply, hc, e.toEquiv.symm_comp_self,
      curveDeriv_id]
    rfl⟩

/-- Framed curves up to isomorphism. -/
instance framedSetoid : Setoid (FramedCurve g n) where
  r X Y := ∃ e, IsFramedIso X Y e
  iseqv := ⟨fun X => ⟨_, isFramedIso_refl X⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩

/-- The space of classes of framed curves. -/
def FramedModuli (g n : ℕ) : Type 1 :=
  Quotient (framedSetoid (g := g) (n := n))

/-- The class of a framed curve. -/
def FramedModuli.mk (X : FramedCurve g n) : FramedModuli g n :=
  Quotient.mk _ X

/-- Two framed curves have the same class exactly when they are isomorphic. -/
theorem FramedModuli.mk_eq_mk_iff {X Y : FramedCurve g n} :
    FramedModuli.mk X = FramedModuli.mk Y ↔ ∃ e, IsFramedIso X Y e :=
  Quotient.eq

/-- A framing of a family: nonzero tangent vectors at the marks, continuous in the total space. -/
structure Framing (B : BallFamilyData g n d) where
  /-- The vectors, read in the preferred charts of the curves. -/
  vector : ∀ _ : BallBase d, Fin n → ℂ
  vector_ne : ∀ b j, vector b j ≠ 0
  continuous_vector : ∀ j, Continuous fun b : BallBase d =>
    (⟨B.incl b ((B.curve b).mark j), mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b)
      ((B.curve b).mark j) (vector b j)⟩ : TangentBundle 𝓘(ℂ, Fin (d + 1) → ℂ) B.total)

/-- The framed curves of a framed family. -/
def Framing.framedCurve {B : BallFamilyData g n d} (v : Framing B) (b : BallBase d) :
    FramedCurve g n :=
  ⟨B.curve b, B.nodes_eq b, v.vector b, v.vector_ne b⟩

/-- The map of a framed family into the space of framed curves. -/
def Framing.classMap {B : BallFamilyData g n d} (v : Framing B) (b : BallBase d) :
    FramedModuli g n :=
  FramedModuli.mk (v.framedCurve b)

/-- The finest topology for which every framed family gives a continuous map. -/
instance : TopologicalSpace (FramedModuli g n) :=
  ⨆ (d : ℕ) (B : BallFamilyData g n d) (v : Framing B),
    TopologicalSpace.coinduced v.classMap inferInstance

namespace FramedModuli

/-- A set is open exactly when it is open in every framed family. -/
theorem isOpen_iff {s : Set (FramedModuli g n)} :
    IsOpen s ↔ ∀ (d : ℕ) (B : BallFamilyData g n d) (v : Framing B),
      IsOpen (v.classMap ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A map out of the space is continuous exactly when it is so along every framed family. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : FramedModuli g n → Z} :
    Continuous f ↔ ∀ (d : ℕ) (B : BallFamilyData g n d) (v : Framing B),
      Continuous (f ∘ v.classMap) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

/-- Framed families give continuous maps. -/
theorem continuous_classMap {B : BallFamilyData g n d} (v : Framing B) :
    Continuous v.classMap :=
  continuous_def.2 fun _ hs => isOpen_iff.1 hs d B v

/-- The class of the curve of a framed curve. -/
def forget (x : FramedModuli g n) : StableNodalCurve.Moduli g n :=
  Quotient.liftOn x (fun X => StableNodalCurve.Moduli.mk X.curve)
    fun _ _ ⟨e, he⟩ => Moduli.mk_eq_mk_iff.2 ⟨e, he.1⟩

@[simp] theorem forget_mk (X : FramedCurve g n) :
    forget (mk X) = StableNodalCurve.Moduli.mk X.curve :=
  rfl

/-- Scaling of the vectors. -/
def scale (t : Fin n → ℂˣ) (X : FramedCurve g n) : FramedCurve g n :=
  ⟨X.curve, X.nodes_eq, fun j => t j * X.vector j,
    fun j => mul_ne_zero (t j).ne_zero (X.vector_ne j)⟩

/-- The torus acts by scaling the vectors. -/
instance : MulAction (Fin n → ℂˣ) (FramedModuli g n) where
  smul t x := Quotient.liftOn x (fun X => mk (scale t X)) fun X Y ⟨e, he⟩ =>
    mk_eq_mk_iff.2 ⟨e, he.1, fun j => by
      change curveDeriv e.toEquiv (X.curve.mark j) ((t j : ℂ) • X.vector j) = (t j : ℂ) * Y.vector j
      rw [map_smul, he.2 j, smul_eq_mul]⟩
  one_smul x := Quotient.inductionOn x fun X => congrArg mk (by simp [scale])
  mul_smul s t x := Quotient.inductionOn x fun X => congrArg mk (by simp [scale, mul_assoc])

@[simp] theorem smul_mk (t : Fin n → ℂˣ) (X : FramedCurve g n) : t • mk X = mk (scale t X) :=
  rfl

@[simp] theorem forget_smul (t : Fin n → ℂˣ) (x : FramedModuli g n) :
    forget (t • x) = forget x :=
  Quotient.inductionOn x fun _ => rfl

end FramedModuli

end StableMappingClass.Recon
