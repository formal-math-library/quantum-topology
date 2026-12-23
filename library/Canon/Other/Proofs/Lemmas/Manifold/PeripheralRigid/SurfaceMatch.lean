import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Labelling
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Classes of two surfaces with corresponding edges

When two π₁-injective surfaces are labelled by edges, equally along a correspondence of boundary
path classes, and classes with one edge of the second differ by a path in it, the classes of the
first surface between boundary points go injectively to those of the second. If they also go onto,
classes with one edge of the first differ by a path in it.

## Main results

* `Canon.exists_surfaceClassMap`
* `Canon.Labelling.exists_path_of_edge_eq_of_surjective`
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)

namespace Canon

variable {A A' M M' V : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace M]
  [TopologicalSpace M'] {i : C(A, M)} {i' : C(A', M')} {b : A ≃ₜ A'} {S : Set M} {S' : Set M'}

/-- The inclusion of a set. -/
private def setIncl (S : Set M) : C(S, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The boundary points in a surface, in the surface. -/
def traceIncl (i : C(A, M)) (S : Set M) : C({a // i a ∈ S}, S) :=
  ⟨fun a => ⟨i a.1, a.2⟩, by fun_prop⟩

/-- In a π₁-injective set classes between two points inject. -/
theorem IsPi1Injective.quotient_map_injective (hS : IsPi1Injective S) (x y : S) :
    Injective fun γ : Quotient x y => γ.map (setIncl S) := fun γ δ h => by
  have h1 : FundamentalGroup.fromPath (γ.trans δ.symm) = 1 := by
    refine hS x ?_
    rw [map_one]
    show (γ.trans δ.symm).map (setIncl S) = Quotient.refl _
    rw [quotient_map_trans, quotient_map_symm, show γ.map (setIncl S) = δ.map (setIncl S) from h,
      Path.Homotopic.Quotient.trans_symm]
  have h2 : γ.trans δ.symm = Quotient.refl x := h1
  have h3 := congrArg (fun r => Quotient.trans r δ) h2
  simpa [Path.Homotopic.Quotient.trans_assoc] using h3

variable {a₀ : A} {act : FundamentalGroup M (i a₀) → V × V → V × V}
  {act' : FundamentalGroup M' (i' (b a₀)) → V × V → V × V}

/-- Classes between boundary points of the first surface go injectively to classes of the second,
as the correspondence carries them. -/
theorem exists_surfaceClassMap [PathConnectedSpace M] (Θ : BoundaryPathIso i i' (b : C(A, A')))
    (hS : IsPi1Injective S) (hS' : IsPi1Injective S') (Ls : Labelling act S)
    (Ls' : Labelling act' S') (htrace : ∀ a, i a ∈ S ↔ i' (b a) ∈ S')
    (hlab : ∀ a (ha : i a ∈ S) (ha' : i' (b a) ∈ S') p,
      s((Ls.toFun (i a) ha p).1, (Ls.toFun (i a) ha p).2) =
        s((Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).1,
          (Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).2))
    (hfibre' : ∀ x (hx : x ∈ S') q y (hy : y ∈ S') q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S') ∧ q' = q.trans (.mk η)) :
    ∃ φ : ∀ x y, Quotient (traceIncl i S x) (traceIncl i S y) →
        Quotient (traceIncl i' S' (b.subtype htrace x)) (traceIncl i' S' (b.subtype htrace y)),
      (∀ x y z γ δ, φ x z (γ.trans δ) = (φ x y γ).trans (φ y z δ)) ∧
      (∀ x y (α : Quotient x y), φ x y (α.map (traceIncl i S)) =
        (α.map ⟨b.subtype htrace, (b.subtype htrace).continuous⟩).map (traceIncl i' S')) ∧
      (∀ x y, Injective (φ x y)) ∧
      ∀ (x y : {a // i a ∈ S}) (γ : Quotient (traceIncl i S x) (traceIncl i S y)),
        Θ.toEquiv x.1 y.1 (γ.map ⟨Subtype.val, continuous_subtype_val⟩) =
          (φ x y γ).map ⟨Subtype.val, continuous_subtype_val⟩ := by
  let bS : {a // i a ∈ S} ≃ₜ {a // i' a ∈ S'} := b.subtype htrace
  have hex : ∀ x y (γ : Quotient (traceIncl i S x) (traceIncl i S y)),
      ∃ δ : Quotient (traceIncl i' S' (bS x)) (traceIncl i' S' (bS y)),
        δ.map (setIncl S') = Θ.toEquiv x.1 y.1 (γ.map (setIncl S)) := by
    intro x y γ
    induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
    let p : Quotient (i a₀) (i x.1) := .mk (PathConnectedSpace.somePath _ _)
    have hx' : i' (b x.1) ∈ S' := (htrace _).1 x.2
    have hy' : i' (b y.1) ∈ S' := (htrace _).1 y.2
    have hp : Ls.toFun (i y.1) y.2 (p.trans (.mk (c.map continuous_subtype_val))) =
        Ls.toFun (i x.1) x.2 p := Ls.map_path _ _ x.2 y.2 p _ fun t => (c t).2
    obtain ⟨η, hη, he⟩ := hfibre' _ hx' (Θ.toEquiv a₀ x.1 p) _ hy'
      (Θ.toEquiv a₀ y.1 (p.trans (.mk (c.map continuous_subtype_val))))
      (by rw [← hlab _ y.2, hp, hlab])
    refine ⟨.mk ⟨⟨fun t => ⟨η t, hη t⟩, by fun_prop⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩, ?_⟩
    rw [Θ.map_trans] at he
    have h := congrArg (fun r => (Θ.toEquiv a₀ x.1 p).symm.trans r) he
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h
    exact (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans h.symm
  choose φ hφ using hex
  have hinj' : ∀ x y, Injective fun δ : Quotient (traceIncl i' S' (bS x))
    (traceIncl i' S' (bS y)) =>
      δ.map (setIncl S') := fun x y => hS'.quotient_map_injective _ _
  refine ⟨φ, fun x y z γ δ => hinj' x z ?_, fun x y α => hinj' x y ?_,
    fun x y γ δ h => hS.quotient_map_injective _ _
      ((Θ.toEquiv x.1 y.1).injective ((hφ x y γ).symm.trans
        ((congrArg (fun r => r.map (setIncl S')) h).trans (hφ x y δ)))),
    fun x y γ => (hφ x y γ).symm⟩
  · show (φ x z (γ.trans δ)).map (setIncl S') = ((φ x y γ).trans (φ y z δ)).map (setIncl S')
    rw [hφ, quotient_map_trans (setIncl S'), quotient_map_trans (setIncl S)]
    exact (Θ.map_trans _ _ _ _ _).trans (congrArg₂ Quotient.trans (hφ x y γ).symm (hφ y z δ).symm)
  · show (φ x y (α.map (traceIncl i S))).map (setIncl S') = _
    rw [hφ]
    induction α using Path.Homotopic.Quotient.ind with | mk c => ?_
    exact (Θ.map_boundary x.1 y.1 (.mk (c.map continuous_subtype_val))).trans
      (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))

/-- When the classes of the surface go onto, classes with one edge differ by a path in it. -/
theorem Labelling.exists_path_of_edge_eq_of_surjective (Θ : BoundaryPathIso i i' (b : C(A, A')))
    (Ls : Labelling act S) (Ls' : Labelling act' S') (htrace : ∀ a, i a ∈ S ↔ i' (b a) ∈ S')
    (hlab : ∀ a (ha : i a ∈ S) (ha' : i' (b a) ∈ S') p,
      s((Ls.toFun (i a) ha p).1, (Ls.toFun (i a) ha p).2) =
        s((Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).1,
          (Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).2))
    (hfibre' : ∀ x (hx : x ∈ S') q y (hy : y ∈ S') q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S') ∧ q' = q.trans (.mk η))
    (hmeet : ∀ x ∈ S, ∃ a, ∃ η : Path x (i a), ∀ t, η t ∈ S)
    (honto : ∀ a c, i a ∈ S → i c ∈ S → ∀ η : Path (i' (b a)) (i' (b c)), (∀ t, η t ∈ S') →
      ∃ ζ : Path (i a) (i c), (∀ t, ζ t ∈ S) ∧ Θ.toEquiv a c (.mk ζ) = .mk η)
    (x : M) (hx : x ∈ S) (q : Quotient (i a₀) x) (y : M) (hy : y ∈ S) (q' : Quotient (i a₀) y)
    (he : s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
      s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2)) :
    ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (.mk η) := by
  obtain ⟨a, α, hα⟩ := hmeet x hx
  obtain ⟨c, γ, hγ⟩ := hmeet y hy
  have ha : i a ∈ S := α.target ▸ hα 1
  have hc : i c ∈ S := γ.target ▸ hγ 1
  obtain ⟨η, hη, h⟩ := hfibre' _ ((htrace a).1 ha) (Θ.toEquiv a₀ a (q.trans (.mk α))) _
    ((htrace c).1 hc) (Θ.toEquiv a₀ c (q'.trans (.mk γ))) (by
      rw [← hlab c hc, ← hlab a ha, Ls.map_path y _ hy hc q' γ hγ,
        Ls.map_path x _ hx ha q α hα, he])
  obtain ⟨ζ, hζ, hζe⟩ := honto a c ha hc η hη
  rw [← hζe, ← Θ.map_trans] at h
  have h' := (Θ.toEquiv a₀ c).injective h
  refine ⟨α.trans (ζ.trans γ.symm), fun t => ?_, ?_⟩
  · have ht : (α.trans (ζ.trans γ.symm)) t ∈ range (α.trans (ζ.trans γ.symm)) := mem_range_self t
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
    rcases ht with ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    exacts [hα r, hζ r, hγ r]
  · have := congrArg (fun r => r.trans (Quotient.symm (.mk γ))) h'
    simpa [Path.Homotopic.Quotient.trans_assoc] using this

end Canon

end
