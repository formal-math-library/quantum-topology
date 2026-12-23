/-
Isotopies of the regular nodes of the proof.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Transport
import Canon.Lemmas.Links5.Proofs.Cerf.Nodes

/-!
# Isotopies of the nodes of the proof

Flows of the manifold, isotopies of the tubes and changes of their parameters keep the regular nodes
of the proof which show attaching links.

## Main definitions

* `Links5.Cerf.IsProofIsotopy`: these isotopies of regular nodes of the proof.

## Main results

* `Links5.Cerf.Shows.isProofIsotopy_shrinkDisc`: thinner solid tori.
* `Links5.Cerf.exists_shows_of_eqvGen`: isotopies keep the nodes which show attaching links.
-/

open Set Filter Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {A B : Node M} {N : Published5.Cerf.AttachingLink M} {n : ℕ}

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Isotopic systems of tubes in the level of two nodes of the proof, in any numbering. -/
theorem isTubeIsotopy_of_areIsotopicTubes {m : ℕ} (hlow : B.low = A.low)
    (hlev : B.level = A.level) (e : Fin m ≃ Fin A.count) (e' : Fin m ≃ Fin B.count)
    (h : AreIsotopicTubes A.level (fun i => A.tube (e i)) fun i => B.tube (e' i)) :
    A.IsTubeIsotopy B := by
  obtain ⟨H, hs, hH, h0, h1⟩ := h
  refine ⟨hlow, hlev, e.symm.trans e', fun u i => H u (e.symm i), fun i => hs _,
    fun u => (hH u).reindex e.symm, funext fun i => ?_, fun i => congrFun h1 _⟩
  exact (congrFun h0 _).trans (congrArg A.tube (e.apply_symm_apply i))

/-- The reflection of the normal plane, or the identity, as a linear map. -/
def reflection (b : Bool) : ℂ ≃L[ℝ] ℂ := bif b then Complex.conjCLE else .refl ℝ ℂ

theorem reflection_apply (b : Bool) (w : ℂ) :
    reflection b w = bif b then starRingEnd ℂ w else w := by
  cases b <;> rfl

theorem norm_reflection (b : Bool) (w : ℂ) : ‖reflection b w‖ = ‖w‖ := by
  cases b <;> simp [reflection_apply]

theorem reflection_eq (b : Bool) : ⇑(reflection b) = id ∨ ⇑(reflection b) = starRingEnd ℂ := by
  cases b
  exacts [.inl rfl, .inr rfl]

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Reflected tubes are tubes. -/
theorem isTubeSystem_reflection {S : Set M} {T : Fin n → ℝ × ℂ → M} (hT : IsTubeSystem S T)
    (σ : Fin n → Bool) : IsTubeSystem S fun i p => T i (p.1, reflection (σ i) p.2) := by
  have h := hT.comp_normals (fun _ => 0) (ε := fun _ => 1) (fun _ => .inl rfl)
    (g := fun i => reflection (σ i)) (fun i => (reflection (σ i)).contDiff)
    (fun i => (reflection (σ i)).injective) fun i w => by
      rw [ContinuousLinearEquiv.fderiv]
      exact (reflection _).injective
  simpa only [zero_add, one_mul] using h

/-- The sign of a reflection of the circle. -/
def sign (b : Bool) : ℝ := bif b then -1 else 1

theorem sign_eq (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b
  exacts [.inl rfl, .inr rfl]

/-- The first regular node of the proof goes over into the second by flows, by an isotopy of the
tubes or by a change of their parameters. -/
def IsProofIsotopy (A B : Node M) : Prop :=
  A.IsRegular ∧ B.IsRegular ∧ (A.IsAmbient B ∨ A.IsTubeIsotopy B ∨ A.IsReparam B)

/-- A node of the proof which shows an attaching link is isotopic to the attaching link with thinner
solid tori. -/
theorem Shows.isProofIsotopy_shrinkDisc (hA : Shows A N) {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 1 / 2) :
    IsProofIsotopy A ⟨N.cut, N.numTubes, fun i p => N.tube i (p.1, shrinkDisc l p.2)⟩ := by
  obtain ⟨a, ha⟩ := hA.exists_equiv
  have hl1 : ∀ _ : Fin N.numTubes, l ∈ Ioc (0 : ℝ) 1 := fun _ => ⟨hl, by linarith⟩
  have key := (hA.isRegular.isTubeSystem.reindex a).areIsotopicTubes_shrinkTubes hl1
  rw [show shrinkTubes (fun _ => l) (fun k => A.tube (a k)) =
      fun i p => N.tube i (p.1, shrinkDisc l p.2) from funext fun k => funext fun p =>
        ha k _ _ ((norm_shrinkDisc_le hl hl2 p.2).trans (by linarith))] at key
  have hs : IsTubeSystem {x | N.cut x = 0} fun i p => N.tube i (p.1, shrinkDisc l p.2) := by
    obtain ⟨H, -, hH, -, h1⟩ := id key
    exact hA.level_eq ▸ h1 ▸ hH 1
  obtain ⟨B, hB, hBN⟩ := exists_shows N
  exact ⟨hA.isRegular, ⟨N.contMDiff_cut, hBN ▸ hB.isRegular.mfderiv_ne_zero, hs⟩, .inr (.inl
    (isTubeIsotopy_of_areIsotopicTubes hA.low_eq.symm hA.level_eq.symm a (Equiv.refl _) key))⟩

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- An isotopy carries the lower side and the level of a node of the proof to those of the other. -/
theorem IsProofIsotopy.exists_diffeomorph (h : IsProofIsotopy A B) :
    ∃ ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, ψ '' A.low = B.low ∧ ψ '' A.level = B.level := by
  have hid : B.low = A.low → B.level = A.level → ∃ ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M,
      ψ '' A.low = B.low ∧ ψ '' A.level = B.level := fun h1 h2 =>
    ⟨.refl _ _ _, (image_id _).trans h1.symm, (image_id _).trans h2.symm⟩
  rcases h.2.2 with ⟨_, -, ⟨Φ, -, -, -, rfl, -⟩, h1, h2, -⟩ | h | h
  exacts [⟨Φ 1, h1, h2⟩, hid h.1 h.2.1, hid h.1 h.2.1]

/-- Isotopies of the nodes of the proof keep those which show an attaching link. -/
theorem exists_shows_of_isProofIsotopy (h : IsProofIsotopy A B) :
    (∃ N : Published5.Cerf.AttachingLink M, Shows A N) ↔
      ∃ N' : Published5.Cerf.AttachingLink M, Shows B N' := by
  obtain ⟨ψ, h1, h2⟩ := h.exists_diffeomorph
  have hinv : ∀ s, ψ.symm '' (ψ '' s) = s := fun s => by simp [image_image]
  exact ⟨fun ⟨N, hN⟩ => (exists_shows_of_image h.2.1 ψ (hN.low_eq ▸ h1) (hN.level_eq ▸ h2)).imp
    fun _ h => h.1, fun ⟨N, hN⟩ => (exists_shows_of_image h.1 ψ.symm
      (by rw [← hN.low_eq, ← h1, hinv]) (by rw [← hN.level_eq, ← h2, hinv])).imp fun _ h => h.1⟩

/-- The same for chains of isotopies. -/
theorem exists_shows_of_eqvGen (h : Relation.EqvGen IsProofIsotopy A B) :
    (∃ N : Published5.Cerf.AttachingLink M, Shows A N) ↔
      ∃ N' : Published5.Cerf.AttachingLink M, Shows B N' := by
  induction h with
  | rel A B h => exact exists_shows_of_isProofIsotopy h
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

end Links5.Cerf
