/-
The structure of the generators through the middles of a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.DistinguishedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedPages
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.ContactVertex

/-!
# The structure of the generators through the middles

A vertex may lead to a contact diagram along a free page.  Then a generator through the middles of
the strips has the structure of the vertex, whether or not the contact class is zero.

## Main results

* `RefinedNotions.OpenBookClass.exists_middle_mem_spinGenerators`
-/

open FloerAnalysis HeegaardFloer OrderDual FurtherProofs.ContactClass Set
open scoped Manifold ContDiff

namespace RefinedNotions.OpenBookClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}
  {s : Manifold.VectorFieldClass (𝓡 3) M} {κ : Type*} [Nonempty κ] {Q : Set M} {G : κ → ℂ → M}
  {v : FloerVertex (reversedBased o w) Flavour.hat s}

/-- **A generator through the middles** of the strips of a free page has the structure of the vertex,
if this leads to a contact diagram along the page. -/
theorem exists_middle_mem_spinGenerators (h : LeadsToContact α Q G v) :
    ∃ x ∈ middles v.diagram G, x ∈ v.diagram.spinGenerators s := by
  -- the identity is isotopic to itself
  obtain ⟨d, hd, hi⟩ : ∃ (d : BasedDiffeomorphism (reversedBased o w) (reversedBased o w))
      (_ : d.PushesForward s s),
      ∃ ψ, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 = d.toDiffeomorph := by
    let d : BasedDiffeomorphism (reversedBased o w) (reversedBased o w) := by
      first
      | exact .refl _
      | exact .refl
      | exact .id _
      | exact .id
      | exact ⟨Diffeomorph.refl _ _ _, rfl, rfl⟩
      | exact ⟨Diffeomorph.refl _ _ _, by simp, rfl⟩
      | exact ⟨Diffeomorph.refl _ _ _, rfl, by simp⟩
      | (refine ⟨Diffeomorph.refl _ _ _, ?_, ?_⟩ <;>
          first
          | rfl
          | exact fun _ => rfl
          | (intros; simp [mfderiv_id]))
    refine ⟨d, ?_, fun _ => Diffeomorph.refl _ _ _, ?_, ?_⟩
    · first
      | exact .refl _
      | exact .refl
      | exact .refl _ _
      | exact BasedDiffeomorphism.pushesForward_refl
      | exact BasedDiffeomorphism.pushesForward_refl _
      | exact BasedDiffeomorphism.pushesForward_refl _ _
      | exact BasedDiffeomorphism.refl_pushesForward _
      | exact BasedDiffeomorphism.pushesForward_id _
      | exact pushesForward_refl _
      | exact pushesForward_refl _ _
      | rfl
      | (obtain ⟨u, hu⟩ := Quot.exists_rep s
         first
         | exact ⟨u, u, hu, hu, fun x => DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := x)) _⟩
         | exact ⟨u, u, hu, hu,
            fun x => (DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := x)) _).symm⟩
         | exact ⟨u, hu, u, hu, fun x => DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := x)) _⟩
         | exact ⟨u, hu, u, hu,
            fun x => (DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := x)) _).symm⟩)
      | simp [BasedDiffeomorphism.PushesForward, d]
    · first
      | exact .refl
      | exact .refl _
      | exact .refl _ _
      | exact Manifold.isCompactlySupportedIsotopy_refl
      | exact Manifold.isCompactlySupportedIsotopy_refl _
      | exact Manifold.IsCompactlySupportedIsotopy.const
      | ((try unfold Manifold.IsCompactlySupportedIsotopy)
         constructor <;> (try and_intros) <;>
          first
          | rfl
          | exact contMDiff_snd
          | exact contMDiff_snd.contMDiffOn
          | exact ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩
          | exact ⟨∅, isCompact_empty, fun _ _ => rfl⟩
          | exact fun _ => rfl
          | exact fun _ _ => rfl
          | exact isClosed_closure.isCompact
          | simp)
    · first
      | rfl
      | exact Diffeomorph.ext fun _ => rfl
  obtain ⟨n, x, hx, hs, hxG, hR⟩ := h w d hd hi
  have h1 := spansWindows_of_isContactDiagram (W := fun k => {(d.toDiffeomorph ∘ G k) (1 / 2)}) hx
    hs hxG
  obtain ⟨o₁⟩ := n.diagram.nonempty_orientations
  obtain ⟨y, hy⟩ := (hR _ followsPage_joinsWindows).1.nonempty o₁ (h1.2 o₁)
  exact ⟨y.1, (middles_carried (d := d) v.diagram).subset fun k => hy ⟨k, trivial⟩,
    (v.spinGenerators_push hd).superset y.2⟩

end RefinedNotions.OpenBookClass
