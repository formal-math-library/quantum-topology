import Canon.Lemmas.Subfactor.HilbertGraph.Powers
import Canon.Lemmas.Subfactor.HilbertGraph.Simple
import Canon.Lemmas.Subfactor.LabelHom

/-!
# Irreducible bimodules and their algebraic bimodules

Let `N ≤ M` be factors of type II₁ of finite Jones index. The irreducible bimodules of Hilbert
spaces in the relative tensor powers of `L²(M)` correspond to the irreducible sub-bimodules of the
algebraic tensor powers `M ⊗_N ⋯ ⊗_N M`, with the same isomorphisms and the same number of edges.

## Main results

* `VonNeumannAlgebra.Bimodule.exists_isIrreducible_of_subBimodule`,
  `VonNeumannAlgebra.Bimodule.exists_subBimodule_of_isIrreducible`: the correspondence.
* `VonNeumannAlgebra.Bimodule.edges_eq_finrank_homs`,
  `VonNeumannAlgebra.Bimodule.edges_eq_finrank_homs_dual`: the edges.
* `VonNeumannAlgebra.Bimodule.exists_labels_iff_of_correspondence`: labellings along a
  correspondence.
-/

universe u v

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra BimoduleBicategory

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm Subfactor

/-- A correspondence between two families of labels that respects isomorphism and the number of
edges carries a labelling of a graph to another one. -/
theorem exists_labels_of_correspondence {V : Type*} {α β : Type*} {Γ : PointedGraph V}
    {irr : α → Prop} {iso : α → α → Prop} {edges : α → α → ℕ} {a₀ : α}
    {irr' : β → Prop} {iso' : β → β → Prop} {edges' : β → β → ℕ} {b₀ : β} (C : α → β → Prop)
    (h₁ : ∀ a, irr a → ∃ b, irr' b ∧ C a b) (h₂ : ∀ b, irr' b → ∃ a, irr a ∧ C a b)
    (hiso : ∀ a b a' b', C a b → C a' b' → (iso a a' ↔ iso' b b'))
    (hedges : ∀ a b a' b', C a b → C a' b' → edges a a' = edges' b b') (h₀ : C a₀ b₀)
    (h : ∃ X : V → α, (∀ v, irr (X v)) ∧ (∀ v w, iso (X v) (X w) → v = w) ∧
      (∀ a, irr a → ∃ v, iso a (X v)) ∧ (∀ v w, Γ.adj v w = edges (X v) (X w)) ∧
      iso (X Γ.base) a₀) :
    ∃ L : V → β, (∀ v, irr' (L v)) ∧ (∀ v w, iso' (L v) (L w) → v = w) ∧
      (∀ b, irr' b → ∃ v, iso' b (L v)) ∧ (∀ v w, Γ.adj v w = edges' (L v) (L w)) ∧
      iso' (L Γ.base) b₀ := by
  obtain ⟨X, hX, hinj, hex, hadj, hbase⟩ := h
  choose L hL hC using fun v => h₁ (X v) (hX v)
  refine ⟨L, hL, fun v w h => hinj v w ((hiso _ _ _ _ (hC v) (hC w)).2 h), fun b hb => ?_,
    fun v w => (hadj v w).trans (hedges _ _ _ _ (hC v) (hC w)),
    (hiso _ _ _ _ (hC _) h₀).1 hbase⟩
  obtain ⟨a, ha, hab⟩ := h₂ b hb
  obtain ⟨v, hv⟩ := hex a ha
  exact ⟨v, (hiso _ _ _ _ hab (hC v)).1 hv⟩

/-- The same in both directions. -/
theorem exists_labels_iff_of_correspondence {V : Type*} {α β : Type*} {Γ : PointedGraph V}
    {irr : α → Prop} {iso : α → α → Prop} {edges : α → α → ℕ} {a₀ : α}
    {irr' : β → Prop} {iso' : β → β → Prop} {edges' : β → β → ℕ} {b₀ : β} (C : α → β → Prop)
    (h₁ : ∀ a, irr a → ∃ b, irr' b ∧ C a b) (h₂ : ∀ b, irr' b → ∃ a, irr a ∧ C a b)
    (hiso : ∀ a b a' b', C a b → C a' b' → (iso a a' ↔ iso' b b'))
    (hedges : ∀ a b a' b', C a b → C a' b' → edges a a' = edges' b b') (h₀ : C a₀ b₀) :
    (∃ X : V → α, (∀ v, irr (X v)) ∧ (∀ v w, iso (X v) (X w) → v = w) ∧
      (∀ a, irr a → ∃ v, iso a (X v)) ∧ (∀ v w, Γ.adj v w = edges (X v) (X w)) ∧
      iso (X Γ.base) a₀) ↔
    ∃ L : V → β, (∀ v, irr' (L v)) ∧ (∀ v w, iso' (L v) (L w) → v = w) ∧
      (∀ b, irr' b → ∃ v, iso' b (L v)) ∧ (∀ v w, Γ.adj v w = edges' (L v) (L w)) ∧
      iso' (L Γ.base) b₀ :=
  ⟨exists_labels_of_correspondence C h₁ h₂ hiso hedges h₀,
    exists_labels_of_correspondence (fun b a => C a b) h₂ h₁
      (fun b a b' a' h h' => (hiso a b a' b' h h').symm)
      (fun b a b' a' h h' => (hedges a b a' b' h h').symm) h₀⟩

section Family

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  {R : Type u} [Ring R] [Algebra ℂ R] {N₀ P Q : Subalgebra ℂ R}
  {f : P →ₐ[ℂ] M.toStarSubalgebra} {g : Q →ₐ[ℂ] N.toStarSubalgebra} {S : StandardForm N}
  {E : ℕ → Bimodule M N} (hf : Function.Surjective f) (hg : Function.Surjective g)
  (hss : ∀ k, IsSemisimpleModule (P ⊗[ℂ] (Q)ᵐᵒᵖ) (TensorPowerSucc N₀ k))
  (hE : ∀ k, Nonempty (Model f g S (TensorPowerSucc.bimod N₀ P Q k) (E k)))

include hf hg hss hE

/-- An irreducible algebraic sub-bimodule of a tensor power is that of an irreducible bimodule. -/
theorem exists_isIrreducible_of_subBimodule (A : SubBimodule N₀ P Q)
    (hA : IsSimpleModule (P ⊗[ℂ] (Q)ᵐᵒᵖ) A.2) : ∃ Y : Bimodule M N,
      (Y.IsIrreducible ∧ ∃ k, Nonempty (Retract Y (E k))) ∧ Nonempty (Model f g S A.obj Y) := by
  obtain ⟨k, A⟩ := A
  obtain ⟨m⟩ := hE k.natPred
  have : IsSemisimpleModule (P ⊗[ℂ] (Q)ᵐᵒᵖ) (TensorPowerSucc.bimod N₀ P Q k.natPred) :=
    hss k.natPred
  obtain ⟨Y, hY, hr, hm⟩ := m.exists_isIrreducible hf hg A hA
  exact ⟨Y, ⟨hY, _, hr⟩, hm⟩

/-- An irreducible direct summand of a relative tensor power has as its bounded vectors an
irreducible algebraic sub-bimodule. -/
theorem exists_subBimodule_of_isIrreducible {Y : Bimodule M N} (hY : Y.IsIrreducible) {k : ℕ}
    (r : Retract Y (E k)) : ∃ A : SubBimodule N₀ P Q, IsSimpleModule (P ⊗[ℂ] (Q)ᵐᵒᵖ) A.2 ∧
      Nonempty (Model f g S A.obj Y) := by
  obtain ⟨m⟩ := hE k
  have : IsSemisimpleModule (P ⊗[ℂ] (Q)ᵐᵒᵖ) (TensorPowerSucc.bimod N₀ P Q k) := hss k
  obtain ⟨A, hA, hm⟩ := m.exists_isSimpleModule hf hg hY r
  exact ⟨⟨k.succPNat, A⟩, hA, hm⟩

omit hss hE

/-- Isomorphic bimodules have isomorphic algebraic bimodules, and conversely. -/
theorem nonempty_linearEquiv_iff {A A' : SubBimodule N₀ P Q} {Y Y' : Bimodule M N}
    (m : Nonempty (Model f g S A.obj Y)) (m' : Nonempty (Model f g S A'.obj Y')) :
    Nonempty (A.2 ≃ₗ[P ⊗[ℂ] (Q)ᵐᵒᵖ] A'.2) ↔ Nonempty (Y ≅ Y') := by
  obtain ⟨m⟩ := m
  obtain ⟨m'⟩ := m'
  rw [m.nonempty_iso_iff m' hf hg]
  exact ⟨fun ⟨e⟩ => ⟨e.toModuleIso⟩, fun ⟨i⟩ => ⟨i.toLinearEquiv⟩⟩

end Family

/-- There are as many maps from `Y` to `Y'` as from `Y'` to `Y`. -/
theorem finrank_homs_comm {H K : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} (Y Y' : Bimodule M N) :
    Module.finrank ℂ (homs Y Y') = Module.finrank ℂ (homs Y' Y) := by
  let j : homs Y Y' ≃+ homs Y' Y :=
    { toFun := fun F => homsEquiv Y' Y ((homsEquiv Y Y').symm F).adjoint
      invFun := fun F => homsEquiv Y Y' ((homsEquiv Y' Y).symm F).adjoint
      left_inv := fun F => Subtype.ext (ContinuousLinearMap.adjoint_adjoint F.1)
      right_inv := fun F => Subtype.ext (ContinuousLinearMap.adjoint_adjoint F.1)
      map_add' := fun F G => Subtype.ext (map_add ContinuousLinearMap.adjoint F.1 G.1) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) j
    (starRingAut (R := ℂ)).bijective fun c F => Subtype.ext
      (map_smulₛₗ ContinuousLinearMap.adjoint c F.1))

section Edges

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {R : Type u} [Ring R] [Algebra ℂ R] {N₀ P : Subalgebra ℂ R}
  {fN : N₀ →ₐ[ℂ] N.toStarSubalgebra} {fM : (⊤ : Subalgebra ℂ R) →ₐ[ℂ] M.toStarSubalgebra}
  {hle : N ≤ M} {S : StandardForm N} {T : StandardForm M} {W : Obj.{u}}
  {f : P →ₐ[ℂ] W.alg.toStarSubalgebra} (hf : Function.Surjective f)
  (hfN : Function.Surjective fN) (hfM : Function.Bijective fM)
  (hfi : ∀ x, fM (topInclusion N₀ x) = inclusion hle (fN x))
  {E : R →ₗ[ℂ] R} (hEN : ∀ x, E x ∈ N₀)
  (hEl : ∀ n ∈ N₀, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N₀, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → R) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {A : SubBimodule N₀ P ⊤} {B : SubBimodule N₀ P N₀} {Z : W ⟶ of T} {Y : W ⟶ of S}
  (mZ : Model f fM T A.obj Z) (mY : Model f fN S B.obj Y)

include hf hfN hfM hfi hEN hEl hEr hb hbs mZ mY

/-- The edges of the principal graph. -/
theorem edges_eq_finrank_homs : Subfactor.Label.edges (Sum.inr A) (Sum.inl B) =
    Module.finrank ℂ (homs Z (Y ≫ leftInclusion hle S T)) := by
  rw [← finrank_hom_induce hEN hEl hEr b bs hb hbs]
  exact (Model.homEquiv mZ (mY.fusion (Model.ofLeftInclusion S T hfM hfi)
    (BimoduleBicategory.fusion Y (leftInclusion hle S T)) hfN) hf hfM.2).finrank_eq.symm

/-- The edges of the dual principal graph. -/
theorem edges_eq_finrank_homs_dual (hM : M.IsIIOneFactor) (hidx : jonesIndex N M ≠ ⊤) :
    Subfactor.Label.edges (Sum.inr A) (Sum.inl B) =
      Module.finrank ℂ (homs Y (Z ≫ rightInclusion hle S T)) := by
  obtain ⟨n⟩ := Model.nonempty_rightInclusion S T hfM hfi hM hidx
  obtain ⟨e⟩ := nonempty_frobeniusEquiv (P := P) hEN hEl hEr b bs hb hbs A.obj B.obj
  rw [← finrank_hom_induce hEN hEl hEr b bs hb hbs, finrank_homs_comm, ← e.finrank_eq]
  exact (Model.homEquiv (mZ.fusion n (BimoduleBicategory.fusion Z (rightInclusion hle S T)) hfM.2)
    mY hf hfN).finrank_eq.symm

end Edges

end VonNeumannAlgebra.Bimodule
