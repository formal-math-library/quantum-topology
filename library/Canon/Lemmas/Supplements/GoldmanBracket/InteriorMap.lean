/-
A compact surface moved into its interior, and its fundamental group there.
-/
import Canon.Lemmas.Goldman.Loops.InteriorComponent
import Canon.Lemmas.Goldman.Loops.SmoothPush
import Canon.Lemmas.Goldman.Loops.Transfer
import Canon.Lemmas.Goldman.Product.CoverPairing
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# A compact surface in its interior

A compact surface with boundary has an embedding into its interior that is homotopic to the
identity.  It carries loops, free classes and singular edges of the surface to a surface without
boundary, and back.

## Main results

* `Supplements.exists_interiorMap`: the embedding.
* `Supplements.exists_leftInverse_fundamentalGroup`: the way back on fundamental groups.
* `Supplements.edgeLoop_singularSimplexMap`: loops of singular edges.
-/

open Goldman
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Surface

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]

/-- **A compact surface and its interior.**  A compact connected oriented surface has a smooth
injective map into its interior that preserves orientation and is, in the surface, homotopic to the
identity. -/
theorem exists_interiorMap [CompactSpace F] [PathConnectedSpace F] (o : Manifold.Orientation J F) :
    ∃ (x₀ : F) (f : C^∞⟮J, F; 𝓡 2, ComponentSurface J x₀⟯), J.IsInteriorPoint x₀ ∧
      Function.Injective f ∧
      (∀ y, o.PreservesAt (componentOrientation o x₀) f y) ∧
      (ContinuousMap.id F).Homotopic
        ((⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩ :
          C(ComponentSurface J x₀, F)).comp ⟨f, f.contMDiff.continuous⟩) := by
  obtain ⟨h, hinj, hor, hint, G, -⟩ := Manifold.exists_orientedPush o (isCompact_univ (X := F))
  let x₀ : F := h (Classical.arbitrary F)
  have hmem : ∀ y, h y ∈ interiorComponent J x₀ := fun y =>
    (mem_interiorComponent J).2 ⟨PathConnectedSpace.joined _ _, hint y (Set.mem_univ _)⟩
  have hsm : ContMDiff J J ∞ (fun y => (⟨h y, hmem y⟩ : interiorComponent J x₀)) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 h.contMDiff
  let f : C^∞⟮J, F; 𝓡 2, ComponentSurface J x₀⟯ :=
    ⟨_, (Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).contMDiff.comp hsm⟩
  have hf : ∀ y, componentMap J x₀ (f y) = h y := fun y => congrArg Subtype.val
    ((Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).symm_apply_apply _)
  refine ⟨x₀, f, hint _ (Set.mem_univ _), fun a b hab => hinj ?_, fun y => ?_, ?_⟩
  · rw [← hf, ← hf, hab]
  · refine Manifold.Orientation.PreservesAt.of_comp_left (componentMap_preservesAt o x₀ (f y)) ?_
      ((componentMap J x₀).contMDiff.mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp))
    rw [show (componentMap J x₀ : ComponentSurface J x₀ → F) ∘ f = h from funext hf]
    exact hor y
  · rw [show (⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩ :
        C(ComponentSurface J x₀, F)).comp ⟨f, f.contMDiff.continuous⟩ =
      ⟨h, h.contMDiff.continuous⟩ from ContinuousMap.ext hf]
    exact ⟨G⟩

end Surface

/-- The free class of the image of a loop. -/
theorem freeClassOf_map {F T : Type*} [TopologicalSpace F] [TopologicalSpace T] (g : C(T, F))
    {y : T} (a : Path.Homotopic.Quotient y y) :
    freeClassOf (a.map g) = FreeLoopClass.map g (freeClassOf a) := by
  induction a using Quotient.ind with | _ l =>
  show FreeLoopClass.mk (circleMapOfLoop (l.map g.continuous)) =
    FreeLoopClass.mk (g.comp (circleMapOfLoop l))
  rw [circleMapOfLoop_map]

/-- A map with a left inverse up to homotopy has a left inverse on fundamental groups, which acts on
free classes as the left inverse does. -/
theorem exists_leftInverse_fundamentalGroup {F T : Type*} [TopologicalSpace F] [TopologicalSpace T]
    {f : C(F, T)} {g : C(T, F)} (h : (ContinuousMap.id F).Homotopic (g.comp f)) (x : F) :
    ∃ θ : (FundamentalGroup T (f x))ᵐᵒᵖ →* (FundamentalGroup F x)ᵐᵒᵖ,
      (∀ a : Path.Homotopic.Quotient x x, θ (classElem (a.map f)) = classElem a) ∧
      ∀ δ, freeClassOf (loopClassOf (θ δ)) = FreeLoopClass.map g (freeClassOf (loopClassOf δ)) := by
  obtain ⟨G⟩ := h
  let p : Path.Homotopic.Quotient x (g (f x)) := Path.Homotopic.Quotient.mk (G.evalAt x)
  have hmul : ∀ a b : Path.Homotopic.Quotient (f x) (f x),
      (a.trans b).map g = (a.map g).trans (b.map g) := fun a b => by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    show Path.Homotopic.Quotient.mk ((a.trans b).map g.continuous) =
      Path.Homotopic.Quotient.mk ((a.map g.continuous).trans (b.map g.continuous))
    rw [Path.map_trans]
  refine ⟨MonoidHom.mk' (fun δ => classElem ((p.trans ((loopClassOf δ).map g)).trans p.symm))
    fun a b => ?_, fun a => ?_, fun δ => ?_⟩
  · rw [← classElem_trans, loopClassOf_mul, hmul]
    refine congrArg classElem ?_
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc p.symm p, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  · refine congrArg classElem ?_
    show (p.trans ((a.map f).map g)).trans p.symm = a
    induction a using Quotient.ind with | _ l =>
    have h1 := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt G l)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h1
    have h2 : ((Path.Homotopic.Quotient.mk l).trans p).trans p.symm =
        (p.trans (((Path.Homotopic.Quotient.mk l).map f).map g)).trans p.symm :=
      congrArg (fun Q => Q.trans p.symm) h1
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h2
    exact h2.symm
  · show freeClassOf ((p.trans ((loopClassOf δ).map g)).trans p.symm) = _
    rw [freeClassOf_conj, freeClassOf_map]

section Edges

open AlgebraicTopology CategoryTheory Simplicial

variable {F T : Type} [TopologicalSpace F] [TopologicalSpace T] {x : F}

/-- Paths from a point to all others can be chosen in the target of an injective map so that they
extend the images of given ones. -/
theorem exists_forall_eq_map (f : C(F, T)) [PathConnectedSpace T] (hf : Function.Injective f)
    (q : ∀ y, Path x y) : ∃ q' : ∀ y, Path (f x) y, ∀ y, q' (f y) = (q y).map f.continuous := by
  classical
  refine ⟨fun y => if h : ∃ y₀, f y₀ = y then ((q h.choose).map f.continuous).cast rfl
    h.choose_spec.symm else PathConnectedSpace.somePath (f x) y, fun y => ?_⟩
  have h : ∃ y₀, f y₀ = f y := ⟨y, rfl⟩
  have key : ∀ y₀ (e : f y₀ = f y),
      ((q y₀).map f.continuous).cast rfl e.symm = (q y).map f.continuous := by
    intro y₀ e
    obtain rfl := hf e
    rfl
  exact (dif_pos h).trans (key _ h.choose_spec)

/-- The loop of the image of a singular edge is the image of its loop. -/
theorem edgeLoop_singularSimplexMap {f : C(F, T)} {q : ∀ y, Path x y} {q' : ∀ y, Path (f x) y}
    (hq : ∀ y, q' (f y) = (q y).map f.continuous)
    (e : (TopCat.toSSet.obj (TopCat.of F)) _⦋1⦌) :
    edgeLoop q' (singularSimplexMap 1 f e) = classElem ((loopClassOf (edgeLoop q e)).map f) := by
  have h1 : edgeLoop q' (singularSimplexMap 1 f e) =
      closedElem q' ((Hurewicz.simplexPath e).map f.continuous) :=
    closedElem_congr q' _ _ fun t => rfl
  rw [h1, closedElem, hq, hq, Path.map_symm, ← Path.map_trans, ← Path.map_trans]
  rfl

end Edges

end Supplements
