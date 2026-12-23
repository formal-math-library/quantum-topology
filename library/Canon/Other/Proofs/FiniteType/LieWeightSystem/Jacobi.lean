import Canon.Other.Proofs.FiniteType.Vogel.Lambda
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.JacobiInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.Vogel.Insertion

/-!
# Lie weight systems on Jacobi diagrams

Metrised Lie superalgebras and their representations give linear functionals on closed Jacobi
diagrams, and metrised Lie superalgebras give tensors on diagrams with three fixed legs. The
Mercedes-Benz diagram carries elements of Vogel's algebra to closed diagrams.

## Main definitions

* `Canon.FiniteType.closedLieWeightSystem`: the weight system of a representation on closed
  diagrams.
* `Canon.FiniteType.LieSuperalgebra.Representation.IsClosedScalarWeightSystem`: the scalar by which
  a representation sends closed diagrams to multiples of the identity.
* `Canon.FiniteType.threePointLieWeight`: the weight system on three-point diagrams.
* `Canon.FiniteType.LieSuperalgebra.Kills`: all weight systems of the algebra vanish on an element.
* `Canon.FiniteType.JacobiDiagram.mercedesBenz`: the closed diagram with one vertex and three
  points.
-/

namespace Canon.FiniteType

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L}

/-- The weight system of a representation of a metrised Lie superalgebra on closed Jacobi diagrams
on the circle: the structure tensor at each vertex, the Casimir tensor at each edge, the supertrace
of the product along the circle, and Koszul signs for rearranging the factors.


-/
noncomputable def closedLieWeightSystem {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {G : SuperGrading K V} (hB : g.IsMetric B)
    (ρ : g.Representation G) : ClosedJacobiSpace K Skeleton.circle →ₗ[K] K :=
  JacobiModule.lift (fun D => D.1.closedLieValue hB (ρ.supertraceForm _))
    (linearCombination_closedValue_eq_zero hB ρ)

/-- `W` is the scalar weight system of a representation of a metrised Lie superalgebra on closed
diagrams: on every diagram the product along the circle, with the structure tensor at the vertices
and the Casimir tensor at the edges, is `W` times the identity of a non-zero space. Supertraces are
its multiples by the superdimension and so lose it when that is zero.


-/
def LieSuperalgebra.Representation.IsClosedScalarWeightSystem {V : Type*} [AddCommGroup V]
    [Module K V] {G : SuperGrading K V} (ρ : g.Representation G) (B : LinearMap.BilinForm K L)
    (W : ClosedJacobiSpace K Skeleton.circle →ₗ[K] K) : Prop :=
  ∃ hB : g.IsMetric B, Nontrivial V ∧
    ∀ (D : JacobiDiagram Skeleton.circle Empty) (h : D.HasNoClosedComponent)
      (φ : Module.End K V →ₗ[K] K),
      D.closedLieValue hB (ρ.coefficientForm φ _) = W (JacobiModule.mk D h) * φ 1

/-- The weight system of a metrised Lie superalgebra on diagrams with three fixed points, evaluated
on a trilinear form: the tensor in the three copies of the algebra paired with the form, the points
`0`, `1`, `2` giving its three arguments.


-/
noncomputable def threePointLieWeight (hB : g.IsMetric B)
    (Ψ : MultilinearMap K (fun _ : Fin 3 => L) K) : ThreePointSpace K →ₗ[K] K :=
  JacobiModule.lift (fun P => P.1.lieValue g B (P.1.legsEquiv P.2.2) Ψ)
    (linearCombination_threePointValue_eq_zero hB Ψ)

/-- A Lie superalgebra kills an element of the space of diagrams with three fixed points if, for
every metric on it, the weight system sends the element to the zero tensor; otherwise it detects
the element.


-/
def LieSuperalgebra.Kills (g : LieSuperalgebra K L) (u : ThreePointSpace K) : Prop :=
  ∀ (B : LinearMap.BilinForm K L) (hB : g.IsMetric B)
    (Ψ : MultilinearMap K (fun _ : Fin 3 => L) K), threePointLieWeight hB Ψ u = 0

namespace JacobiDiagram

/-- The Mercedes-Benz diagram `t₁`: one internal vertex joined to three points of the circle.


-/
def mercedesBenz : JacobiDiagram Skeleton.circle Empty where
  numVertices := 1
  numPoints := fun _ => 3
  numLegs := 0
  colour := Fin.elim0
  mate
    | .inl (_, i) => .inr (.inl ⟨.inl 0, i⟩)
    | .inr (.inl x) => .inl (0, x.2)
    | .inr (.inr j) => j.elim0
  mate_involutive := by
    rintro (⟨w, i⟩ | ⟨(x | x), q⟩ | j)
    · exact congrArg (fun w => Sum.inl (w, i)) (Subsingleton.elim _ _)
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      rfl
    · exact x.elim0
    · exact j.elim0
  mate_ne := by
    rintro (⟨w, i⟩ | ⟨x, q⟩ | j) h
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact j.elim0

theorem isConnected_mercedesBenz : mercedesBenz.IsConnected := by
  refine ⟨⟨vertexEnd (0 : Fin 1) 0⟩, ?_⟩
  have h : ∀ a : mercedesBenz.Ends, mercedesBenz.Reach a (vertexEnd (0 : Fin 1) 0) := by
    rintro (⟨w, i⟩ | ⟨x, q⟩ | j)
    · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact reach_vertexEnd _ _ _
    · exact (reach_mate _).trans (reach_vertexEnd (D := mercedesBenz) (0 : Fin 1) _ 0)
    · exact j.elim0
  exact fun a b => (h a).trans (h b).symm

theorem hasNoClosedComponent_mercedesBenz : mercedesBenz.HasNoClosedComponent := fun _ =>
  ⟨.inl ⟨.inl 0, (0 : Fin 3)⟩, isConnected_mercedesBenz.2 _ _⟩

theorem hasNoClosedComponent_insert_mercedesBenz
    (P : JacobiDiagram (Skeleton.circles 0) (Fin 3)) (hP : P.IsThreePointDiagram) :
    (mercedesBenz.insert (0 : Fin 1) P hP).HasNoClosedComponent := fun _ =>
  ⟨.inl ⟨.inl 0, (0 : Fin 3)⟩, (isConnected_mercedesBenz.insert (0 : Fin 1) hP).2 _ _⟩

end JacobiDiagram

/-- The class of the Mercedes-Benz diagram in the space of closed diagrams.

-/
noncomputable def mercedesBenzClass (K : Type*) [Field K] : ClosedJacobiSpace K Skeleton.circle :=
  JacobiModule.mk JacobiDiagram.mercedesBenz JacobiDiagram.hasNoClosedComponent_mercedesBenz

/-- The vertex action on the Mercedes-Benz diagram: a combination of three-point diagrams is put in
place of its vertex.


-/
noncomputable def insertMercedesBenz (K : Type*) [Field K] :
    ThreePointSpace K →ₗ[K] ClosedJacobiSpace K Skeleton.circle :=
  insertion JacobiDiagram.mercedesBenz (0 : Fin 1)
    JacobiDiagram.hasNoClosedComponent_insert_mercedesBenz

end Canon.FiniteType
