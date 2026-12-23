import Canon.Skein.SLnWeb.Trace
import Canon.Skein.SLnWeb.CharacterRing
import Canon.Lemmas.Skein.SLnWeb.TraceHom
import Canon.Lemmas.Skein.GraphResolution.Generation

/-!
# The trace of a web and the trace homomorphism

The trace of a web computed with any chosen paths to its vertices and circles is its value for
chosen paths to all points of the space, so it does not depend on the paths. The trace
homomorphism of the skein algebra of graphs takes its values in the invariant regular functions,
and, since the classes of graphs are closed under products, its image is the span of the traces of
webs.

## Main results

* `Skein.SLnWeb.webTrace_eq_evalMap`: the trace of a web is its value.
* `Skein.SLnWeb.traceHom`: the trace homomorphism to the invariant regular functions.
* `Skein.SLnWeb.range_graphHom`: its image is the span of the traces of webs.
-/

universe u v

open unitInterval
open scoped MatrixGroups

noncomputable section

namespace Skein.SLnWeb

open SikoraGraph

section

variable {K : Type v} [CommRing K] {n : ℕ} {X : Type u} [TopologicalSpace X] {x₀ : X}
  (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- The trace of a web, for any chosen paths to its vertices and circles, is its value for chosen
paths to all points. -/
theorem webTrace_eq_evalMap (D : GraphRep X n) (α : D.BasePaths x₀)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    D.webTrace α ρ = evalMap c D.graph D.map ρ := by
  let h : ∀ {x : X}, Path x₀ x → FundamentalGroup.Concat X x₀ := fun {x} p =>
    MulOpposite.op (FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk p).trans (c x).symm))
  have key : ∀ {a b : X} (p : Path x₀ a) (p' : Path x₀ b) (q : Path a b),
      FundamentalGroup.Concat.mk ((p.trans q).trans p'.symm) =
        h p * curveClass c q.toContinuousMap * (h p')⁻¹ := fun p p' q => by
    rw [curveClass_of_path, ← op_trans_trans_symm]
    rfl
  exact evalClasses_gauge D.graph D.isGn (fun v => h (α.vertex v)) (fun l => h (α.circle l))
    (fun e => key (α.vertex _) (α.vertex _) (D.edgePath e))
    (fun l => key (α.circle l) (α.circle l) (D.circlePath l)) ρ

variable (X K n) in
/-- The classes of graphs span the skein algebra of graphs as a module. -/
theorem span_range_graphSkeinAlgebra_of :
    Submodule.span K (Set.range (GraphSkeinAlgebra.of X K n)) = ⊤ := by
  rw [← Algebra.top_toSubmodule, ← adjoin_range_graphSkeinAlgebra_of, Algebra.adjoin_eq_span]
  refine le_antisymm (Submodule.span_mono Submonoid.subset_closure) (Submodule.span_mono ?_)
  intro a ha
  induction ha using Submonoid.closure_induction with
  | mem x hx => exact hx
  | one =>
    have : IsEmpty (GraphRep.empty (X := X) (n := n)).graph.V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (GraphRep.empty (X := X) (n := n)).graph.L := inferInstanceAs (IsEmpty Empty)
    exact ⟨_, GraphSkeinAlgebra.of_eq_one K GraphRep.empty⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    induction a using Quot.ind with
    | mk f =>
      induction b using Quot.ind with
      | mk g => exact ⟨_, GraphSkeinAlgebra.of_union K f g⟩

/-- The image of the trace homomorphism is the span of the traces of webs. -/
theorem range_graphHom [PathConnectedSpace X] :
    Subalgebra.toSubmodule (graphHom (K := K) (n := n) c).range =
      Submodule.span K (Set.range fun p : Σ D : GraphRep X n, D.BasePaths x₀ =>
        (p.1.webTrace p.2 : (FundamentalGroup.Concat X x₀ →* SL(n, K)) → K)) := by
  have h : (Set.range fun p : Σ D : GraphRep X n, D.BasePaths x₀ =>
      (p.1.webTrace p.2 : (FundamentalGroup.Concat X x₀ →* SL(n, K)) → K)) =
      graphHom c '' Set.range (GraphSkeinAlgebra.of X K n) := by
    ext f
    constructor
    · rintro ⟨⟨D, α⟩, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, (graphHom_of c (Quot.mk _ D)).trans
        (funext fun ρ => (webTrace_eq_evalMap c D α ρ).symm)⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      induction a using Quot.ind with
      | mk D =>
        exact ⟨⟨D, ⟨fun _ => PathConnectedSpace.somePath _ _,
          fun _ => PathConnectedSpace.somePath _ _⟩⟩,
          (funext fun ρ => webTrace_eq_evalMap c D _ ρ).trans (graphHom_of c (Quot.mk _ D)).symm⟩
  rw [h]
  exact (LinearMap.range_eq_map (graphHom c).toLinearMap).trans
    ((congrArg _ (span_range_graphSkeinAlgebra_of K n X).symm).trans
      (Submodule.map_span (graphHom c).toLinearMap _))

end

section TraceHom

variable {K : Type v} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} {X : Type u}
  [TopologicalSpace X] {x₀ : X} [Group.FG (FundamentalGroup.Concat X x₀)]
  (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

variable (K n) in
/-- The trace homomorphism, with values in the invariant regular functions. -/
def traceHom : GraphSkeinAlgebra X K n →ₐ[K] characterRing K n (FundamentalGroup.Concat X x₀) :=
  (graphHom c).codRestrict _ fun a => ⟨graphHom_mem c _
    (fun g i j => Algebra.subset_adjoin (Set.mem_range_self (g, i, j))) a,
    fun A ρ => graphHom_conj c a A ρ⟩

/-- The trace homomorphism at the class of a web is its trace. -/
theorem traceHom_of (D : GraphRep X n) (α : D.BasePaths x₀)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    (traceHom K n c (GraphSkeinAlgebra.of X K n (Quot.mk _ D))).1 ρ = D.webTrace α ρ :=
  (congrFun (graphHom_of c (Quot.mk _ D)) ρ).trans (webTrace_eq_evalMap c D α ρ).symm

/-- The trace homomorphism at the loop of a group element is its trace function. -/
theorem traceHom_loop (g : FundamentalGroup.Concat X x₀) :
    traceHom K n c (GraphSkeinAlgebra.loop X K n g) = traceFun K n g :=
  Subtype.ext ((graphHom_of c _).trans (funext fun ρ => graphValue_loopGraph c g ρ))

end TraceHom

end Skein.SLnWeb
