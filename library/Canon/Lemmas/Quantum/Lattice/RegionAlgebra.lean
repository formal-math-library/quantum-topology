/-
The algebra of a set of sites as the quasi-local algebra of those sites.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.TensorMatrix

/-!
# The algebra of a set of sites

The algebra of a set `Γ` of sites, taken inside the quasi-local algebra of all the sites, is the
quasi-local algebra of the lattice system `Γ`: the completed union of the operators of the finite
subsets of `Γ`.

* `Quantum.Lattice.regionOp`: the operators of a finite volume of `Γ` as operators of the whole
  system.
* `Quantum.Lattice.IsQuasiLocalAlgebra.isQuasiLocalAlgebra_regionAlgebra`: the theorem.
-/

noncomputable section

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Γ : Set V}

/-- The configurations of a finite volume of `Γ` are those of the same sites in the whole
system. -/
def regionConfig (X : Finset Γ) :
    (∀ x : X, Fin (d x)) ≃ ∀ y : X.map (.subtype (· ∈ Γ)), Fin (d y) where
  toFun u y := u ⟨⟨y, Finset.property_of_mem_map_subtype X y.2⟩, by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 y.2
    exact (Subtype.ext hxy : x = ⟨y, _⟩) ▸ hx⟩
  invFun w x := w ⟨x.1, Finset.mem_map_of_mem _ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The operators of a finite volume of the lattice system `Γ`, as operators of the same sites in
the whole system. -/
def regionOp (X : Finset Γ) :
    VolumeOp (fun x : Γ => d x) X ≃⋆ₐ[ℂ] VolumeOp d (X.map (.subtype (· ∈ Γ))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (regionConfig X)).conjStarAlgEquiv

/-- The matrix entries are those of the operator, at the configurations of the same sites. -/
theorem opMatrix_regionOp {X : Finset Γ} (a : VolumeOp (fun x : Γ => d x) X)
    (u v : ∀ y : X.map (.subtype (· ∈ Γ)), Fin (d y)) :
    opMatrix (regionOp X a) u v =
      opMatrix a ((regionConfig X).symm u) ((regionConfig X).symm v) := by
  obtain ⟨M, rfl⟩ := EquivLike.surjective (Matrix.toEuclideanCLM (𝕜 := ℂ)) a
  have h : regionOp X (Matrix.toEuclideanCLM (𝕜 := ℂ) M) = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.reindex (regionConfig X) (regionConfig X) M) :=
    conj_piLpCongrLeft_toEuclideanCLM (regionConfig X) M
  rw [h, opMatrix, opMatrix, StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
  rfl

/-- The identification of the operators respects the inclusion of finite volumes. -/
theorem regionOp_includeOp {X Y : Finset Γ} (h : X ⊆ Y) (a : VolumeOp (fun x : Γ => d x) X) :
    regionOp Y (includeOp h a) = includeOp (Finset.map_subset_map.2 h) (regionOp X a) := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [opMatrix_regionOp, opMatrix_includeOp, opMatrix_includeOp, opMatrix_regionOp]
  refine if_congr ⟨fun H y hy => ?_, fun H x hx => ?_⟩ rfl rfl
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 y.2
    have := H ⟨x, hx⟩ fun hX => hy (hxy ▸ Finset.mem_map_of_mem _ hX)
    obtain rfl : y = ⟨x, Finset.mem_map_of_mem _ hx⟩ := Subtype.ext hxy.symm
    exact this
  · exact H _ fun hX => hx ((Finset.mem_map' _).1 hX)

namespace IsQuasiLocalAlgebra

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

attribute [local instance] isClosed_regionAlgebra

/-- The finite volumes of `Γ` inside the algebra of `Γ`. -/
def regionEmbedding (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (X : Finset Γ) :
    VolumeOp (fun x : Γ => d x) X →⋆ₐ[ℂ] hι.regionAlgebra Γ :=
  ((ι (X.map (.subtype (· ∈ Γ)))).comp (regionOp (d := d) X : _ →⋆ₐ[ℂ] _)).codRestrict _ fun _ =>
    hι.apply_mem_regionAlgebra (fun _ hy => Finset.property_of_mem_map_subtype X hy) _

/-- **The algebra of a set of sites is the quasi-local algebra of the lattice system on these
sites.** -/
theorem isQuasiLocalAlgebra_regionAlgebra (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) :
    IsQuasiLocalAlgebra (fun x : Γ => d x) (hι.regionEmbedding Γ) where
  injective X a b h := EquivLike.injective (regionOp X) (hι.injective _ (congrArg Subtype.val h))
  apply_includeOp h a := Subtype.ext <| by
    change ι _ (regionOp (d := d) _ _) = ι _ (regionOp (d := d) _ a)
    rw [regionOp_includeOp, hι.apply_includeOp]
  dense := by
    refine Metric.dense_iff.2 fun x ε hε => ?_
    obtain ⟨X, a, hX, hxa⟩ := hι.exists_norm_sub_apply_lt x.2 hε
    obtain ⟨Y, rfl⟩ : ∃ Y : Finset Γ, Y.map (.subtype (· ∈ Γ)) = X := by
      classical exact ⟨X.subtype (· ∈ Γ), Finset.subtype_map_of_mem fun y hy => hX hy⟩
    refine ⟨hι.regionEmbedding Γ Y ((regionOp Y).symm a), ?_, Set.mem_iUnion.2 ⟨Y, _, rfl⟩⟩
    rw [Metric.mem_ball', dist_eq_norm]
    have h : (hι.regionEmbedding Γ Y ((regionOp Y).symm a) : A) = ι _ a :=
      congrArg (ι _) ((regionOp Y).apply_symm_apply a)
    exact (congrArg (fun y => ‖(x : A) - y‖) h).trans_lt hxa

end IsQuasiLocalAlgebra

end Quantum.Lattice
