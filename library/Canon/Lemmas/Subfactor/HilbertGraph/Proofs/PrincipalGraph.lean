import Canon.Lemmas.Subfactor.FiniteIndexModule
import Canon.Lemmas.Subfactor.HilbertGraph.Labels
import Canon.Subfactor.DualPrincipalGraph
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.Witnesses.SchurSemisimple

/-!
# The principal graph by bimodules of Hilbert spaces

Let `N ≤ M` be factors of type II₁ of finite Jones index. The principal graph, which the library
defines by the algebraic tensor powers `M ⊗_N ⋯ ⊗_N M`, is the principal graph of the bimodule
`L²(M)`: its vertices are the irreducible `N`-`N` and `N`-`M` bimodules of Hilbert spaces in the
relative tensor powers `L²(M) ⊠_M L²(M) ⊠_N L²(M) ⊠_M ⋯`, its edges are the multiplicities of the
`N`-`M` bimodules in `Y ⊠_N L²(M)`, and its base is `L²(N)`. The dual principal graph is that of
`L²(M)` as an `M`-`N` bimodule.

## Main results

* `VonNeumannAlgebra.isPrincipalGraph_iff_bimodule`: the principal graph.
* `VonNeumannAlgebra.isDualPrincipalGraph_iff_bimodule`: the dual principal graph.
-/

universe u v

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra BimoduleBicategory

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm Subfactor

section Abstract

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {R : Type u} [Ring R] [Algebra ℂ R] {N₀ : Subalgebra ℂ R}
  {fN : N₀ →ₐ[ℂ] N.toStarSubalgebra} {fM : (⊤ : Subalgebra ℂ R) →ₐ[ℂ] M.toStarSubalgebra}
  {hle : N ≤ M} (S : StandardForm N) (T : StandardForm M)
  (hfN : Function.Bijective fN) (hfM : Function.Bijective fM)
  (hfi : ∀ x, fM (topInclusion N₀ x) = inclusion hle (fN x))
  (hM : M.IsIIOneFactor) (hidx : jonesIndex N M ≠ ⊤)
  {E : R →ₗ[ℂ] R} (hEN : ∀ x, E x ∈ N₀)
  (hEl : ∀ n ∈ N₀, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N₀, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → R) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

/-- The algebraic bimodules of the labels of the principal graph. -/
def Corresponds (S : StandardForm N) (T : StandardForm M) :
    Subfactor.Label N₀ N₀ → Label (of S) (of T) → Prop
  | .inl B, .inl Y => Nonempty (Model fN fN S B.obj Y)
  | .inr A, .inr Z => Nonempty (Model fN fM T A.obj Z)
  | _, _ => False

/-- The algebraic bimodules of the labels of the dual principal graph. -/
def CorrespondsDual (S : StandardForm N) (T : StandardForm M) :
    Subfactor.Label N₀ ⊤ → Label (of T) (of S) → Prop
  | .inr A, .inl Z => Nonempty (Model fM fM T A.obj Z)
  | .inl B, .inr Y => Nonempty (Model fM fN S B.obj Y)
  | _, _ => False

include hfN hfM hfi hM hidx hEN hEl hEr hb hbs

/-- **The principal graph**, for an algebra `R` that is isomorphic to `M`. -/
theorem exists_isLabelling_iff {V : Type v} {Γ : PointedGraph V}
    (h₁ : ∀ k, IsSemisimpleModule (N₀ ⊗[ℂ] (N₀)ᵐᵒᵖ) (TensorPowerSucc N₀ k))
    (h₂ : ∀ k, IsSemisimpleModule (N₀ ⊗[ℂ] (⊤ : Subalgebra ℂ R)ᵐᵒᵖ) (TensorPowerSucc N₀ k)) :
    (∃ X : V → Subfactor.Label N₀ N₀, IsLabelling N₀ N₀ Γ X ∧
        (X Γ.base).Iso (Sum.inl (unitSubBimodule N₀ N₀ N₀))) ↔
      IsPrincipalGraph (leftInclusion hle S T) (rightInclusion hle S T) Γ := by
  have hO := Model.nonempty_oddPower S T hfN.2 hfM hfi hM hidx
  have hE' : ∀ k, Nonempty (Model fN fN S (TensorPowerSucc.bimod N₀ N₀ N₀ k)
      (evenPower (leftInclusion hle S T) (rightInclusion hle S T) (k + 1))) := fun k => by
    obtain ⟨m⟩ := hO k
    exact Model.nonempty_comp_rightInclusion (W := of S) S T hfM hfi hM hidx m
  simp only [IsLabelling, and_assoc]
  refine exists_labels_iff_of_correspondence (Corresponds (fN := fN) (fM := fM) S T) ?_ ?_ ?_ ?_ ?_
  · rintro (B | A) h
    · obtain ⟨Y, ⟨hY, k, r⟩, m⟩ := exists_isIrreducible_of_subBimodule hfN.2 hfN.2 h₁ hE' B h
      exact ⟨.inl Y, ⟨hY, k + 1, r⟩, m⟩
    · obtain ⟨Z, hZ, m⟩ := exists_isIrreducible_of_subBimodule hfN.2 hfM.2 h₂ hO A h
      exact ⟨.inr Z, hZ, m⟩
  · rintro (Y | Z) ⟨hY, k, ⟨r⟩⟩
    · obtain ⟨k, ⟨r⟩⟩ : ∃ k, Nonempty (Retract Y
          (evenPower (leftInclusion hle S T) (rightInclusion hle S T) (k + 1))) := by
        cases k with
        | zero =>
          obtain ⟨m⟩ := hE' 0
          have : IsSemisimpleModule (N₀ ⊗[ℂ] (N₀)ᵐᵒᵖ) (TensorPowerSucc.bimod N₀ N₀ N₀ 0) := h₁ 0
          obtain ⟨Y₀, ⟨r₀⟩, ⟨m₀⟩⟩ := m.exists_retract hfN.2 hfN.2 (unitSubBimodule N₀ N₀ N₀).2
          obtain ⟨i⟩ := ((Model.modelUnit (W := of S) hfN).nonempty_iso_iff m₀ hfN.2 hfN.2).2
            ⟨Iso.refl _⟩
          exact ⟨0, ⟨r.trans ((Retract.ofIso i).trans r₀)⟩⟩
        | succ k => exact ⟨k, ⟨r⟩⟩
      obtain ⟨B, hB, m⟩ := exists_subBimodule_of_isIrreducible hfN.2 hfN.2 h₁ hE' hY r
      exact ⟨.inl B, hB, m⟩
    · obtain ⟨A, hA, m⟩ := exists_subBimodule_of_isIrreducible hfN.2 hfM.2 h₂ hO hY r
      exact ⟨.inr A, hA, m⟩
  · rintro (B | A) (Y | Z) (B' | A') (Y' | Z') h h'
    all_goals first
      | exact h.elim
      | exact h'.elim
      | exact Iff.rfl
      | exact nonempty_linearEquiv_iff hfN.2 hfN.2 h h'
      | exact nonempty_linearEquiv_iff hfN.2 hfM.2 h h'
  · have key : ∀ {A : SubBimodule N₀ N₀ ⊤} {B : SubBimodule N₀ N₀ N₀} {Z : of S ⟶ of T}
        {Y : of S ⟶ of S}, Nonempty (Model fN fM T A.obj Z) → Nonempty (Model fN fN S B.obj Y) →
          Subfactor.Label.edges (Sum.inr A) (Sum.inl B) =
            Module.finrank ℂ (homs Z (Y ≫ leftInclusion hle S T)) := fun ⟨mZ⟩ ⟨mY⟩ =>
      edges_eq_finrank_homs (W := of S) hfN.2 hfN.2 hfM hfi hEN hEl hEr b bs hb hbs mZ mY
    rintro (B | A) (Y | Z) (B' | A') (Y' | Z') h h'
    all_goals first
      | exact h.elim
      | exact h'.elim
      | rfl
      | exact key h h'
      | exact key h' h
  · exact ⟨Model.modelUnit (W := of S) hfN⟩

/-- **The dual principal graph**, for an algebra `R` that is isomorphic to `M`. -/
theorem exists_isLabelling_dual_iff {V : Type v} {Γ : PointedGraph V}
    (h₁ : ∀ k, IsSemisimpleModule ((⊤ : Subalgebra ℂ R) ⊗[ℂ] (N₀)ᵐᵒᵖ) (TensorPowerSucc N₀ k))
    (h₂ : ∀ k, IsSemisimpleModule ((⊤ : Subalgebra ℂ R) ⊗[ℂ] (⊤ : Subalgebra ℂ R)ᵐᵒᵖ)
      (TensorPowerSucc N₀ k)) :
    (∃ X : V → Subfactor.Label N₀ ⊤, IsLabelling N₀ ⊤ Γ X ∧
        (X Γ.base).Iso (Sum.inr (unitSubBimodule N₀ ⊤ ⊤))) ↔
      IsPrincipalGraph (rightInclusion hle S T) (leftInclusion hle S T) Γ := by
  have hE' := Model.nonempty_evenPower S T hfN.2 hfM hfi hM hidx
  have hO : ∀ k, Nonempty (Model fM fN S (TensorPowerSucc.bimod N₀ ⊤ N₀ k)
      (evenPower (rightInclusion hle S T) (leftInclusion hle S T) k ≫
        rightInclusion hle S T)) := fun k => by
    obtain ⟨m⟩ := hE' k
    exact Model.nonempty_comp_rightInclusion (W := of T) S T hfM hfi hM hidx m
  simp only [IsLabelling, and_assoc]
  refine exists_labels_iff_of_correspondence (CorrespondsDual (fN := fN) (fM := fM) S T) ?_ ?_ ?_ ?_
    ?_
  · rintro (B | A) h
    · obtain ⟨Y, hY, m⟩ := exists_isIrreducible_of_subBimodule hfM.2 hfN.2 h₁ hO B h
      exact ⟨.inr Y, hY, m⟩
    · obtain ⟨Z, hZ, m⟩ := exists_isIrreducible_of_subBimodule hfM.2 hfM.2 h₂ hE' A h
      exact ⟨.inl Z, hZ, m⟩
  · rintro (Z | Y) ⟨hY, k, ⟨r⟩⟩
    · obtain ⟨A, hA, m⟩ := exists_subBimodule_of_isIrreducible hfM.2 hfM.2 h₂ hE' hY r
      exact ⟨.inr A, hA, m⟩
    · obtain ⟨B, hB, m⟩ := exists_subBimodule_of_isIrreducible hfM.2 hfN.2 h₁ hO hY r
      exact ⟨.inl B, hB, m⟩
  · rintro (B | A) (Z | Y) (B' | A') (Z' | Y') h h'
    all_goals first
      | exact h.elim
      | exact h'.elim
      | exact Iff.rfl
      | exact nonempty_linearEquiv_iff hfM.2 hfN.2 h h'
      | exact nonempty_linearEquiv_iff hfM.2 hfM.2 h h'
  · have key : ∀ {A : SubBimodule N₀ ⊤ ⊤} {B : SubBimodule N₀ ⊤ N₀} {Z : of T ⟶ of T}
        {Y : of T ⟶ of S}, Nonempty (Model fM fM T A.obj Z) → Nonempty (Model fM fN S B.obj Y) →
          Subfactor.Label.edges (Sum.inr A) (Sum.inl B) =
            Module.finrank ℂ (homs Y (Z ≫ rightInclusion hle S T)) := fun ⟨mZ⟩ ⟨mY⟩ =>
      edges_eq_finrank_homs_dual (W := of T) hfM.2 hfN.2 hfM hfi hEN hEl hEr b bs hb hbs mZ mY hM
        hidx
    rintro (B | A) (Z | Y) (B' | A') (Z' | Y') h h'
    all_goals first
      | exact h.elim
      | exact h'.elim
      | rfl
      | exact key h h'
      | exact key h' h
  · exact ⟨Model.modelUnit (W := of T) hfM⟩

end Abstract

section Embedded

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {R : Type u} [Ring R] [Algebra ℂ R] {N₀ : Subalgebra ℂ R}

/-- An embedding of `R` in the bounded operators, on a subalgebra. -/
def subalgebraHom (ψ : R →ₐ[ℂ] (H →L[ℂ] H)) (P : Subalgebra ℂ R) (L : VonNeumannAlgebra H)
    (h : ∀ x ∈ P, ψ x ∈ L) : P →ₐ[ℂ] L.toStarSubalgebra where
  toFun x := ⟨ψ x, h x x.2⟩
  map_one' := Subtype.ext (map_one ψ)
  map_mul' x y := Subtype.ext (map_mul ψ x.1 y.1)
  map_zero' := Subtype.ext (map_zero ψ)
  map_add' x y := Subtype.ext (map_add ψ x.1 y.1)
  commutes' c := Subtype.ext (ψ.commutes c)

/-- The embedding is bijective onto an algebra that it covers. -/
theorem subalgebraHom_bijective {ψ : R →ₐ[ℂ] (H →L[ℂ] H)} (hψ : Function.Injective ψ)
    {P : Subalgebra ℂ R} {L : VonNeumannAlgebra H} (h : ∀ x ∈ P, ψ x ∈ L)
    (hL : ∀ y ∈ L, ∃ x ∈ P, ψ x = y) : Function.Bijective (subalgebraHom ψ P L h) := by
  refine ⟨fun x y hxy => Subtype.ext (hψ (congrArg Subtype.val hxy)), fun y => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hL y y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

variable {ψ : R →ₐ[ℂ] (H →L[ℂ] H)} (hψ : Function.Injective ψ) (hN₀ : ∀ x, x ∈ N₀ ↔ ψ x ∈ N)
  (hM₀ : ∀ x, ψ x ∈ M) (hs : ∀ y ∈ M, ∃ x, ψ x = y) (hle : N ≤ M) (S : StandardForm N)
  (T : StandardForm M) (hM : M.IsIIOneFactor) (hidx : jonesIndex N M ≠ ⊤)
  {E : R →ₗ[ℂ] R} (hEN : ∀ x, E x ∈ N₀)
  (hEl : ∀ n ∈ N₀, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N₀, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → R) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hψ hN₀ hM₀ hs hM hidx hEN hEl hEr hb hbs

/-- The principal graph, for an embedding of `R` onto `M`. -/
theorem exists_isLabelling_iff_of_embedding {V : Type v} {Γ : PointedGraph V}
    (h₁ : TensorPowerSucc.IsSchurSemisimple N₀ N₀ N₀)
    (h₂ : TensorPowerSucc.IsSchurSemisimple N₀ N₀ ⊤) :
    (∃ X : V → Subfactor.Label N₀ N₀, IsLabelling N₀ N₀ Γ X ∧
        (X Γ.base).Iso (Sum.inl (unitSubBimodule N₀ N₀ N₀))) ↔
      IsPrincipalGraph (leftInclusion hle S T) (rightInclusion hle S T) Γ :=
  exists_isLabelling_iff S T
    (subalgebraHom_bijective hψ (fun x hx => (hN₀ x).1 hx) fun y hy => by
      obtain ⟨x, rfl⟩ := hs y (hle hy)
      exact ⟨x, (hN₀ x).2 hy, rfl⟩)
    (subalgebraHom_bijective hψ (fun x _ => hM₀ x) fun y hy => by
      obtain ⟨x, rfl⟩ := hs y hy
      exact ⟨x, trivial, rfl⟩)
    (fun _ => rfl) hM hidx hEN hEl hEr b bs hb hbs (fun k => (h₁ k).1) fun k => (h₂ k).1

/-- The dual principal graph, for an embedding of `R` onto `M`. -/
theorem exists_isLabelling_dual_iff_of_embedding {V : Type v} {Γ : PointedGraph V}
    (h₁ : TensorPowerSucc.IsSchurSemisimple N₀ ⊤ N₀)
    (h₂ : TensorPowerSucc.IsSchurSemisimple N₀ ⊤ ⊤) :
    (∃ X : V → Subfactor.Label N₀ ⊤, IsLabelling N₀ ⊤ Γ X ∧
        (X Γ.base).Iso (Sum.inr (unitSubBimodule N₀ ⊤ ⊤))) ↔
      IsPrincipalGraph (rightInclusion hle S T) (leftInclusion hle S T) Γ :=
  exists_isLabelling_dual_iff S T
    (subalgebraHom_bijective hψ (fun x hx => (hN₀ x).1 hx) fun y hy => by
      obtain ⟨x, rfl⟩ := hs y (hle hy)
      exact ⟨x, (hN₀ x).2 hy, rfl⟩)
    (subalgebraHom_bijective hψ (fun x _ => hM₀ x) fun y hy => by
      obtain ⟨x, rfl⟩ := hs y hy
      exact ⟨x, trivial, rfl⟩)
    (fun _ => rfl) hM hidx hEN hEl hEr b bs hb hbs (fun k => (h₁ k).1) fun k => (h₂ k).1

end Embedded

end VonNeumannAlgebra.Bimodule

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hle : N ≤ M)
  (hidx : jonesIndex N M ≠ ⊤) (S : StandardForm N) (T : StandardForm M) {V : Type v}
  {Γ : PointedGraph V}

include hN hM hidx

/-- **The principal graph by bimodules of Hilbert spaces.** For factors `N ≤ M` of type II₁ of
finite Jones index the principal graph is that of the `N`-`M` bimodule `L²(M)`, with relative tensor
powers over `N` and `M`, for any standard forms, which exist
(`VonNeumannAlgebra.IsTrace.nonempty_standardForm`). -/
theorem isPrincipalGraph_iff_bimodule : IsPrincipalGraph N M Γ ↔
    Bimodule.IsPrincipalGraph (Bimodule.leftInclusion hle S T) (Bimodule.rightInclusion hle S T)
      Γ := by
  obtain ⟨-, -, n, -, -, -, -, -, -, -, -, E, b, bs, -, -, -, -, -, hEN, hEl, hEr, hb, hbs, -⟩ :=
    Subfactor.exists_algebraic_data N M hN hM hle hidx
  obtain ⟨h₁, h₂, -, -⟩ := Subfactor.isSchurSemisimple_tensorPowerSucc N M hN hM hle hidx
  have key := Bimodule.exists_isLabelling_iff_of_embedding (V := V) (Γ := Γ)
    (R := ↥M.toSubalgebra) (N₀ := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (ψ := M.toSubalgebra.val) Subtype.val_injective (fun _ => Iff.rfl) (fun x => x.2)
    (fun y hy => ⟨⟨y, hy⟩, rfl⟩) hle S T hM hidx hEN hEl hEr b bs hb hbs h₁ h₂
  exact ⟨fun h => key.1 h.2.2.2.2.2, fun h =>
    ⟨hN, hM, hle, hidx, finite_and_projective_comap_of_jonesIndex_ne_top hle hidx, key.2 h⟩⟩

/-- **The dual principal graph by bimodules of Hilbert spaces.** For factors `N ≤ M` of type II₁ of
finite Jones index the dual principal graph is that of the `M`-`N` bimodule `L²(M)`. -/
theorem isDualPrincipalGraph_iff_bimodule : IsDualPrincipalGraph N M Γ ↔
    Bimodule.IsPrincipalGraph (Bimodule.rightInclusion hle S T) (Bimodule.leftInclusion hle S T)
      Γ := by
  obtain ⟨-, -, n, -, -, -, -, -, -, -, -, E, b, bs, -, -, -, -, -, hEN, hEl, hEr, hb, hbs, -⟩ :=
    Subfactor.exists_algebraic_data N M hN hM hle hidx
  obtain ⟨-, -, h₁, h₂⟩ := Subfactor.isSchurSemisimple_tensorPowerSucc N M hN hM hle hidx
  have key := Bimodule.exists_isLabelling_dual_iff_of_embedding (V := V) (Γ := Γ)
    (R := ↥M.toSubalgebra) (N₀ := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (ψ := M.toSubalgebra.val) Subtype.val_injective (fun _ => Iff.rfl) (fun x => x.2)
    (fun y hy => ⟨⟨y, hy⟩, rfl⟩) hle S T hM hidx hEN hEl hEr b bs hb hbs h₁ h₂
  exact ⟨fun h => key.1 h.2.2.2.2.2, fun h =>
    ⟨hN, hM, hle, hidx, finite_and_projective_comap_of_jonesIndex_ne_top hle hidx, key.2 h⟩⟩

end VonNeumannAlgebra
