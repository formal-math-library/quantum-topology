/-
The gluing map of blob complexes is injective.
-/
import Canon.BlobComplex.Action
import Canon.Lemmas.QuantisationTheory.BlobGlue.SignedChains

/-!
# Gluing loses no blob diagram

Images under a gluing determine blobs, also blobs that get glued to themselves, and gluing of
fields is injective, so the gluing map of blob complexes is injective in every degree.

## Main results

* `QuantisationTheory.BlobGlue.pushBlob_injOn`: the blobs of decompositions are determined by their
  images.
* `QuantisationTheory.BlobGlue.blobGlue_injective`: the gluing map is injective in every degree.
-/

open Function BlobComplex BlobComplex.SystemOfFields
  BlobComplex.SystemOfFields.LocalRelations

universe w

noncomputable section

namespace QuantisationTheory.BlobGlue

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- The blobs of the decompositions of `M`. -/
def decompositionBlobs (M : Manifold (n + 1)) : Set (GluedBlob M) :=
  {A | ∃ (M₀ Z P R : Manifold (n + 1)) (h : GluingSequence M₀ M) (d₁ : GluingSequence M₀ Z)
    (d₂ : GluingSequence Z M) (e : P.sum R ≃ₜ Z), IsGluedBlobAt h A d₁ d₂ e}

/-- A blob of a decomposition is determined by its image under a further gluing. -/
theorem pushBlob_injOn {M W : Manifold (n + 1)} (d : GluingSequence M W) :
    Set.InjOn (pushBlob d.proj) (decompositionBlobs M) := by
  suffices key : ∀ A ∈ decompositionBlobs M, ∀ A', pushBlob d.proj A ⊆ pushBlob d.proj A' →
      A ⊆ A' from fun A hA A' hA' h => (key A hA A' h.subset).antisymm (key A' hA' A h.symm.subset)
  rintro A ⟨M₀, Z, P, R, h, d₁, d₂, e, -, hP, hA⟩ A' hsub a ha
  obtain ⟨φ, hφ⟩ : a ∈ parametrisations fun p => d₂.proj (e (Sum.inl p)) := hA ▸ ha
  obtain ⟨b, hb, hba⟩ := hsub ⟨a, ha, rfl⟩
  suffices a = b from this ▸ hb
  refine ContinuousMap.ext fun x => ?_
  have hb' := eq_of_proj_comp_eq d d₂ e hP (b.comp ⟨φ.symm, φ.symm.continuous⟩) (fun p => by
    have h1 := congrArg (fun f => f (φ.symm p)) hba
    simp only [ContinuousMap.comp_apply] at h1
    rw [congrFun hφ, Function.comp_apply, φ.apply_symm_apply] at h1
    exact h1.symm) (φ x)
  rw [congrFun hφ, Function.comp_apply, hb']
  exact congrArg b (φ.symm_apply_apply x)

/-- Only tuples of distinct blobs of decompositions carry labels. -/
theorem injective_and_mem_of_ne_bot {M : Manifold (n + 1)} {c : S.Field M.boundary} {m : ℕ}
    {B : Fin m → GluedBlob M} (hB : U.gluedBlobLabels M c B ≠ ⊥) :
    Injective B ∧ ∀ i, B i ∈ decompositionBlobs M := by
  by_contra h
  refine hB (Submodule.span_eq_bot.2 ?_)
  rintro x ⟨-, hinj, M₀, d, y, hd, -⟩
  refine absurd ⟨hinj, fun i => ?_⟩ h
  obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hd i
  exact ⟨M₀, Z, P, R, d, d₁, d₂, e, hat⟩

/-- Linear gluing has a left inverse on the combinations with a boundary value that glues. -/
theorem exists_leftInverse_glueLinear {X W : Manifold (n + 1)} (g : Gluing X W)
    (c' : S.Field X.boundary) (c : S.Field W.boundary) (hg : S.GluesTo g c' c) :
    ∃ r : S.LinearFields K W →ₗ[K] S.LinearFields K X, ∀ x ∈ S.withBoundary K X c',
      r (S.glueLinear K (.glue g (.homeo (Homeomorph.refl W))) x) = x := by
  classical
  refine ⟨Finsupp.linearCombination K fun w =>
    if h : ∃ a, S.glue g a = some w then Finsupp.single h.choose 1 else 0, fun x hx => ?_⟩
  rw [← x.sum_single]
  simp only [map_finsuppSum]
  refine Finsupp.sum_congr fun a ha => ?_
  obtain ⟨w, hw, -⟩ := hg.exists_glue a (hx ha)
  have h : S.glueAlong (.glue g (.homeo (Homeomorph.refl W))) a = some w :=
    Option.bind_eq_some_iff.2 ⟨w, hw, congrArg some (S.map_refl W w)⟩
  have hex : ∃ b, S.glue g b = some w := ⟨a, hw⟩
  rw [SystemOfFields.glueLinear, Finsupp.linearCombination_single, h, Option.elim_some, map_smul,
    Finsupp.linearCombination_single, one_smul, dif_pos hex,
    ← S.glue_injective g a hex.choose (by rw [hw]; rfl) (hw.trans hex.choose_spec.symm)]
  simp

/-- The gluing map of blob complexes is injective in every degree, also where it glues blobs to
themselves. -/
theorem blobGlue_injective {X W : Manifold (n + 1)} (g : Gluing X W) (c' : S.Field X.boundary)
    (c : S.Field W.boundary) (hg : S.GluesTo g c' c) (m : ℕ) :
    Injective ((U.blobGlue g c' c hg).f m).hom := by
  obtain ⟨r, hr⟩ := exists_leftInverse_glueLinear (K := K) g c' c hg
  refine chainsMap_injective (fun B σ => U.gluedBlobLabels_comp_perm X c' B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm W c B σ)
    (pushBlob (GluingSequence.glue g (.homeo (Homeomorph.refl W))).proj)
    (S.glueLinear K (.glue g (.homeo (Homeomorph.refl W))))
    (fun _ B _ hx => U.glueLinear_mem_gluedBlobLabels _ c' c hg.exists_glueAlong B hx)
    (fun B hB => (injective_and_mem_of_ne_bot U hB).1) r
    (fun B x hx => hr x
      ((Submodule.span_le.2 fun z hz => hz.1 : U.gluedBlobLabels X c' B ≤ _) hx))
    fun B C hB hC h => funext fun i => pushBlob_injOn _ ((injective_and_mem_of_ne_bot U hB).2 i)
      ((injective_and_mem_of_ne_bot U hC).2 i) (congrFun h i)

end QuantisationTheory.BlobGlue

end
