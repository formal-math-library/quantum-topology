/-
Retracts and homotopy: loops of a retract that die in the ambient space die in the retract.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Retracts, null-homotopic loops and injectivity on fundamental groups

Let `i : S → M` be a continuous map with a continuous left inverse `r : M → S` (so `S` is a
retract of `M`).  Then

* a map `γ : Y → S` is null-homotopic as soon as `i ∘ γ` is null-homotopic in `M`
  (`ContinuousMap.Nullhomotopic.of_comp_of_leftInverse`);
* two paths of `S` with the same end points are homotopic relative to the end points as soon
  as their images in `M` are (`Path.Homotopic.of_map_of_leftInverse`);
* `i` is injective on fundamental groups at every base point
  (`FundamentalGroup.map_injective_of_leftInverse`).

Conversely `FundamentalGroup.not_injective_map_of_path` shows that a map is not injective on
fundamental groups by exhibiting a loop which is essential in the source and dies in the target.
Injectivity on fundamental groups passes from one end of a path to the other
(`FundamentalGroup.map_injective_of_path`), so in a path-connected space it needs to be checked
at one base point only; and injectivity on fundamental groups of the inclusion of a subset is
carried along homeomorphisms of the ambient space
(`FundamentalGroup.map_subtypeVal_injective_image`).

These are the facts behind the standard examples of incompressible surfaces: a level surface
`F × {t}` in a product `F × [0, 1]`, or a boundary component of such a product.  The file also
records that a map of the circle which extends over the closed unit disc is null-homotopic.
-/

open Topology

namespace ContinuousMap

variable {S M Y : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace Y]

/-- If `i : S → M` has a continuous left inverse `r`, then a map `γ : Y → S` whose composite
with `i` is null-homotopic in `M` is null-homotopic in `S`. -/
theorem Nullhomotopic.of_comp_of_leftInverse (i : C(S, M)) (r : C(M, S))
    (hr : ∀ s, r (i s) = s) {γ : C(Y, S)} (h : (i.comp γ).Nullhomotopic) : γ.Nullhomotopic := by
  have h' := h.comp_right r
  have e : r.comp (i.comp γ) = γ := by
    ext y
    exact hr (γ y)
  rwa [e] at h'

/-- A continuous map out of the unit circle of `ℂ` which extends continuously over the closed
unit disc is null-homotopic. -/
theorem nullhomotopic_of_extends_closedBall (γ : C(Circle, M))
    (d : C(Metric.closedBall (0 : ℂ) 1, M))
    (h : ∀ u : Circle, d ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ = γ u) :
    γ.Nullhomotopic := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  let j : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have hid : (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1)).Nullhomotopic :=
    id_nullhomotopic _
  have h1 : ((ContinuousMap.id (Metric.closedBall (0 : ℂ) 1)).comp j).Nullhomotopic :=
    hid.comp_left j
  have h2 := h1.comp_right d
  have e : d.comp ((ContinuousMap.id (Metric.closedBall (0 : ℂ) 1)).comp j) = γ := by
    ext u
    exact h u
  rwa [e] at h2

end ContinuousMap

namespace Path

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

/-- Let `i : S → M` and `r : M → S` be continuous, and let `p`, `q` be two paths of `S` with the
same end points along which `r ∘ i` is the identity.  If the images of `p` and `q` under `i` are
homotopic relative to the end points in `M`, then `p` and `q` are homotopic relative to the end
points in `S`. -/
theorem Homotopic.of_map_of_apply_eq (i : C(S, M)) (r : C(M, S))
    {x y : S} {p q : Path x y} (hp : ∀ t, r (i (p t)) = p t) (hq : ∀ t, r (i (q t)) = q t)
    (h : (p.map i.continuous).Homotopic (q.map i.continuous)) : p.Homotopic q := by
  obtain ⟨F⟩ := h
  have hF0 : ∀ t, F (0, t) = i (p t) := fun t => by simp
  have hF1 : ∀ t, F (1, t) = i (q t) := fun t => by simp
  refine ⟨⟨⟨⟨fun z => r (F z), r.continuous.comp F.continuous⟩, ?_, ?_⟩, ?_⟩⟩
  · intro t
    change r (F (0, t)) = p t
    rw [hF0, hp]
  · intro t
    change r (F (1, t)) = q t
    rw [hF1, hq]
  · intro s t ht
    change r (F (s, t)) = p t
    have h1 : F (s, t) = i (p t) := F.prop s t ht
    rw [h1]
    exact hp t

/-- If `i : S → M` has a continuous left inverse `r`, then two paths of `S` with the same end
points whose images under `i` are homotopic relative to the end points in `M` are homotopic
relative to the end points in `S`. -/
theorem Homotopic.of_map_of_leftInverse (i : C(S, M)) (r : C(M, S)) (hr : ∀ s, r (i s) = s)
    {x y : S} {p q : Path x y} (h : (p.map i.continuous).Homotopic (q.map i.continuous)) :
    p.Homotopic q :=
  Homotopic.of_map_of_apply_eq i r (fun _ => hr _) (fun _ => hr _) h

end Path

namespace FundamentalGroup

open CategoryTheory

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

/-- If `i : S → M` has a continuous left inverse, then the homomorphism induced by `i` on
fundamental groups is injective at every base point. -/
theorem map_injective_of_leftInverse (i : C(S, M)) (r : C(M, S)) (hr : ∀ s, r (i s) = s)
    (x : S) : Function.Injective (FundamentalGroup.map i x) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      have h : (p.map i.continuous).Homotopic (q.map i.continuous) := Quotient.exact hab
      exact Quotient.sound (Path.Homotopic.of_map_of_leftInverse i r hr h)

/-- A loop of `S` that is not homotopic to the constant loop in `S`, while its image under
`i : S → M` is homotopic to the constant loop in `M`, shows that `i` is not injective on
fundamental groups at its base point. -/
theorem not_injective_map_of_path (i : C(S, M)) {x : S} (p : Path x x)
    (hp : ¬ p.Homotopic (Path.refl x))
    (hM : (p.map i.continuous).Homotopic (Path.refl (i x))) :
    ¬ Function.Injective (FundamentalGroup.map i x) := by
  intro hinj
  have h : FundamentalGroup.map i x (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.map i x (FundamentalGroup.fromPath ⟦Path.refl x⟧) := Quotient.sound hM
  exact hp (Quotient.exact (hinj h))

/-- If a continuous map is injective on fundamental groups at one end of a path, it is injective
on fundamental groups at the other end. -/
theorem map_injective_of_path {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x₀ x : X} (γ : Path x₀ x)
    (h : Function.Injective (FundamentalGroup.map f x₀)) :
    Function.Injective (FundamentalGroup.map f x) := by
  rw [injective_iff_map_eq_one] at h ⊢
  intro a ha
  let g : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x := ⟦γ⟧
  have ha' : (FundamentalGroupoid.map f).map (FundamentalGroup.toArrow a) = 𝟙 _ := ha
  have key : FundamentalGroup.fromArrow (g ≫ FundamentalGroup.toArrow a ≫ inv g) = 1 := by
    apply h
    change (FundamentalGroupoid.map f).map (g ≫ FundamentalGroup.toArrow a ≫ inv g) = 𝟙 _
    rw [Functor.map_comp, Functor.map_comp, ha', Functor.map_inv, Category.id_comp,
      IsIso.hom_inv_id]
  have key' : g ≫ FundamentalGroup.toArrow a ≫ inv g = 𝟙 _ := key
  have e : FundamentalGroup.toArrow a = inv g ≫ (g ≫ FundamentalGroup.toArrow a ≫ inv g) ≫ g := by
    simp
  change FundamentalGroup.toArrow a = 𝟙 _
  rw [e, key']
  simp

variable {N : Type*} [TopologicalSpace N]

/-- Injectivity on fundamental groups of the inclusion of a subset is carried along a
homeomorphism of the ambient space: if the inclusion of `S` is injective on fundamental groups at
the point `e⁻¹ x`, then the inclusion of `e '' S` is injective on fundamental groups at `x`. -/
theorem map_subtypeVal_injective_image (e : M ≃ₜ N) (S : Set M) (x : e '' S)
    (h : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ((e.image S).symm x))) :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(e '' S, N)) x) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      have hpq : (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val) :=
        Quotient.exact hab
      have h1 := hpq.map (e.symm : C(N, M))
      have h2 : ((p.map (e.image S).symm.continuous).map continuous_subtype_val).Homotopic
          ((q.map (e.image S).symm.continuous).map continuous_subtype_val) := h1
      have h3 : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))
            ((e.image S).symm x) (FundamentalGroup.fromPath ⟦p.map (e.image S).symm.continuous⟧) =
          FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))
            ((e.image S).symm x) (FundamentalGroup.fromPath ⟦q.map (e.image S).symm.continuous⟧) :=
        Quotient.sound h2
      have h4 : (p.map (e.image S).symm.continuous).Homotopic
          (q.map (e.image S).symm.continuous) := Quotient.exact (h h3)
      exact Quotient.sound (Path.Homotopic.of_map_of_leftInverse
        ((e.image S).symm : C(e '' S, S)) ((e.image S) : C(S, e '' S))
        (fun y => (e.image S).apply_symm_apply y) h4)

end FundamentalGroup
