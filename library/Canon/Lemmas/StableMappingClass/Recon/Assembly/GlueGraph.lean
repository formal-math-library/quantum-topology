/-
The gluing map of a stable graph without edges.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph
import Canon.Lemmas.StableMappingClass.Recon.Assembly.SmoothGraph

/-!
# The gluing map of the graph without edges

A curve is glued from itself with no pair joined, so on Deligne–Mumford data the gluing map of a
graph without edges is the identity.

## Main results

* `StableMappingClass.Recon.glueGraph_heq_of_noEdge`: the map is the identity.
-/

open Function Set ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- A curve is glued from itself. -/
theorem isGluing_self (C : StableNodalCurve g n) :
    C.IsGluing (ι := Fin 1) (fun _ => C) ∅ (fun j => ⟨0, j⟩) := by
  refine ⟨fun p => Or.inl ⟨p.2, ?_⟩, fun _ => id,
    fun _ => ⟨mdifferentiable_id, Topology.IsOpenEmbedding.id⟩, ?_, ?_, fun j => rfl⟩
  · obtain ⟨v, a⟩ := p
    obtain rfl := Subsingleton.elim (0 : Fin 1) v
    rfl
  · refine ⟨fun p q h => ?_, fun x => ⟨⟨0, x⟩, rfl⟩⟩
    obtain ⟨v, a⟩ := p
    obtain ⟨w, b⟩ := q
    obtain rfl := Subsingleton.elim v w
    exact congrArg _ h
  · simp [Set.iUnion_const]

/-- The gluing map of one curve along no pair is the identity. -/
theorem heq_of_isGluing_one {M : ModuliIntersectionData.{1}}
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n) {gs ns : Fin 1 → ℕ}
    (hg : ∀ v, gs v = g) (hn : ∀ v, ns v = n) (leg : Fin n → Σ v, Fin (ns v))
    (hleg : ∀ j, ((leg j).2 : ℕ) = j) (f : C(∀ v, M.space (gs v) (ns v), M.space g n))
    (hf : ∀ (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) (C : StableNodalCurve g n),
      C.IsGluing Cs ∅ leg → e g n (f fun v => (e _ _).symm (.mk (Cs v))) = .mk C)
    (x : ∀ v, M.space (gs v) (ns v)) : HEq (f x) (x 0) := by
  obtain rfl : gs = fun _ => g := funext hg
  obtain rfl : ns = fun _ => n := funext hn
  obtain rfl : leg = fun j => ⟨0, j⟩ := funext fun j =>
    Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (Fin.ext (hleg j)))
  obtain ⟨C, hC⟩ := Quot.exists_rep (e g n (x 0))
  have hx : x = fun _ => (e g n).symm (.mk C) := funext fun v => by
    rw [Subsingleton.elim v 0]
    exact ((e g n).symm_apply_eq.2 hC).symm
  rw [hx]
  exact heq_of_eq ((e g n).eq_symm_apply.2 (hf (fun _ => C) C (isGluing_self C)))

/-- **The gluing map of a graph without edges is the identity.** -/
theorem glueGraph_heq_of_noEdge {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (Γ : StableGraph g n) (hΓ : Γ.numEdges = 0) (x : ∀ v, M.space (Γ.genus v) (Γ.valence v)) :
    HEq (M.glueGraph Γ x) (x ⟨0, Γ.numVertices_pos⟩) := by
  obtain ⟨e, -, -, -, hglue, -⟩ := hM
  have h : 2 < 2 * g + n := by
    have := Γ.bounds
    have := Γ.numVertices_pos
    omega
  obtain rfl := eq_smoothGraph h Γ hΓ
  let leg : Fin n → Σ v, Fin ((smoothGraph g n h).valence v) := fun j =>
    ⟨(0 : Fin 1), Fin.cast (valence_smoothGraph h _).symm j⟩
  refine heq_of_isGluing_one e (fun _ => rfl) (valence_smoothGraph h) leg (fun j => rfl)
    (M.glueGraph (smoothGraph g n h))
    (fun Cs C hC => hglue g n (smoothGraph g n h) Cs C leg (fun j => ?_) ?_) x
  · exact slot_smoothGraph h _ _
  · refine (congrArg (fun J => C.IsGluing Cs J leg) (Set.eq_empty_iff_forall_notMem.2 ?_)).mpr hC
    rintro z ⟨k, -⟩
    exact Fin.elim0 (show Fin 0 from k)

end StableMappingClass.Recon
