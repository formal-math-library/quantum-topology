import Canon.Subfactor.PrincipalGraph
import Canon.Lemmas.Subfactor.MatrixInclusion
import Canon.Lemmas.LinearAlgebra.FinrankLinearMap
import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.Subfactor.FiniteGenerators

/-!
# Labellings of the principal graphs

A principal graph or a dual principal graph is a pointed graph whose vertices are labelled by
the irreducible sub-bimodules of the tensor powers, one vertex for each isomorphism class
(`Subfactor.IsLabelling`). This file shows that isomorphism of labels is an equivalence relation
which the numbers of edges respect, and that two labelled graphs are isomorphic by a bijection
that matches isomorphic labels (`Subfactor.IsLabelling.exists_equiv`); so the principal graph and
the dual principal graph are unique up to isomorphism.

It also gives the labelling for the scalars in an algebra with matrix units
(`Subfactor.isLabelling_bot_of_matrixUnits`): the bimodule of the scalars and the right ideal of
a diagonal matrix unit, joined by as many edges as there are indices. For the scalars in the
algebra of all operators on a Hilbert space of finite dimension this is the principal graph
(`Subfactor.isPrincipalGraph_scalarOperators_allOperators`).
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v w

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- Every label is isomorphic to itself. -/
theorem Label.iso_refl {P : Subalgebra ℂ M} (L : Label N P) : L.Iso L := by
  cases L with
  | inl S => exact ⟨LinearEquiv.refl _ _⟩
  | inr S => exact ⟨LinearEquiv.refl _ _⟩

/-- Isomorphism of labels is symmetric. -/
theorem Label.iso_symm {P : Subalgebra ℂ M} {L L' : Label N P} (h : L.Iso L') : L'.Iso L := by
  cases L with
  | inl S =>
    cases L' with
    | inl T => exact ⟨h.some.symm⟩
    | inr T => exact h.elim
  | inr S =>
    cases L' with
    | inl T => exact h.elim
    | inr T => exact ⟨h.some.symm⟩

/-- Isomorphism of labels is transitive. -/
theorem Label.iso_trans {P : Subalgebra ℂ M} {L L' L'' : Label N P} (h : L.Iso L')
    (h' : L'.Iso L'') : L.Iso L'' := by
  cases L with
  | inl S =>
    cases L' with
    | inl T =>
      cases L'' with
      | inl U => exact ⟨h.some.trans h'.some⟩
      | inr U => exact h'.elim
    | inr T => exact h.elim
  | inr S =>
    cases L' with
    | inl T => exact h.elim
    | inr T =>
      cases L'' with
      | inl U => exact h'.elim
      | inr U => exact ⟨h.some.trans h'.some⟩

/-- The number of edges between two labels does not depend on their order. -/
theorem Label.edges_comm {P : Subalgebra ℂ M} (L L' : Label N P) : L.edges L' = L'.edges L := by
  cases L with
  | inl S =>
    cases L' with
    | inl T => rfl
    | inr T => rfl
  | inr S =>
    cases L' with
    | inl T => rfl
    | inr T => rfl

/-- On a tensor power, the action of `P ⊗ Nᵐᵒᵖ` is the action of `P ⊗ Mᵐᵒᵖ` through the inclusion
of `N` in `M`. -/
theorem smul_eq_map_inclusion_smul (P : Subalgebra ℂ M) {k : ℕ+} (e : ↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)
    (x : TensorPower N k) :
    e • x = (Algebra.TensorProduct.map (AlgHom.id ℂ ↥P)
      (AlgHom.op (Subalgebra.inclusion (le_top : N ≤ ⊤))) e) • x := by
  induction e using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact (zero_smul (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) x).trans
      (zero_smul (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) x).symm
  | tmul p q => rfl
  | add a b ha hb =>
    rw [map_add]
    exact (add_smul a b x).trans ((congrArg₂ (· + ·) ha hb).trans (add_smul _ _ x).symm)

/-- An isomorphism of `P`-`M` bimodules is also an isomorphism of `P`-`N` bimodules. -/
theorem nonempty_restrictRight_linearEquiv (P : Subalgebra ℂ M) {k l : ℕ+}
    {S : Submodule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N k)}
    {S' : Submodule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N l)}
    (f : S ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] S') :
    Nonempty (restrictRight N P S ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] restrictRight N P S') := by
  refine ⟨
    { toFun := fun x => ⟨f ⟨x.1, x.2⟩, (f ⟨x.1, x.2⟩).2⟩
      invFun := fun y => ⟨f.symm ⟨y.1, y.2⟩, (f.symm ⟨y.1, y.2⟩).2⟩
      map_add' := fun x y => Subtype.ext (congrArg Subtype.val (f.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_smul' := fun e x => Subtype.ext ?_
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (f.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun y => Subtype.ext (congrArg Subtype.val (f.apply_symm_apply ⟨y.1, y.2⟩)) }⟩
  have h1 : (⟨(e • x).1, (e • x).2⟩ : S) = (Algebra.TensorProduct.map (AlgHom.id ℂ ↥P)
      (AlgHom.op (Subalgebra.inclusion (le_top : N ≤ ⊤))) e) • (⟨x.1, x.2⟩ : S) :=
    Subtype.ext (smul_eq_map_inclusion_smul P e x.1)
  change ((f ⟨(e • x).1, (e • x).2⟩ : S') : TensorPower N l) =
    e • ((f ⟨x.1, x.2⟩ : S') : TensorPower N l)
  rw [h1, map_smul, smul_eq_map_inclusion_smul]
  rfl

/-- Isomorphic labels have the same number of edges to every label. -/
theorem Label.edges_congr {P : Subalgebra ℂ M} {L L' : Label N P} (h : L.Iso L')
    (K : Label N P) : L.edges K = L'.edges K := by
  cases L with
  | inl T =>
    cases L' with
    | inl T' =>
      cases K with
      | inl U => rfl
      | inr S =>
        obtain ⟨f⟩ := h
        exact LinearEquiv.finrank_linearMap_congr (LinearEquiv.refl _ _) f
          (fun c y => f.toLinearMap.map_smul_of_tower c y)
    | inr S' => exact h.elim
  | inr S =>
    cases L' with
    | inl T' => exact h.elim
    | inr S' =>
      cases K with
      | inl U =>
        obtain ⟨f⟩ := h
        obtain ⟨g⟩ := nonempty_restrictRight_linearEquiv P f
        exact LinearEquiv.finrank_linearMap_congr g (LinearEquiv.refl _ _) (fun _ _ => rfl)
      | inr U => rfl

/-- Two graphs labelled by the irreducible sub-bimodules of the tensor powers are isomorphic, by
a bijection that matches isomorphic labels. -/
theorem IsLabelling.exists_equiv {V : Type v} {W : Type w} {P : Subalgebra ℂ M}
    {Γ : PointedGraph V} {Γ' : PointedGraph W} {X : V → Label N P} {X' : W → Label N P}
    (h : IsLabelling N P Γ X) (h' : IsLabelling N P Γ' X') :
    ∃ e : V ≃ W, (∀ v, (X v).Iso (X' (e v))) ∧ ∀ v w, Γ'.adj (e v) (e w) = Γ.adj v w := by
  obtain ⟨hirr, hinj, hsurj, hadj⟩ := h
  obtain ⟨hirr', hinj', hsurj', hadj'⟩ := h'
  choose f hf using fun v => hsurj' (X v) (hirr v)
  choose g hg using fun w => hsurj (X' w) (hirr' w)
  refine ⟨⟨f, g, fun v => ?_, fun w => ?_⟩, hf, fun v w => ?_⟩
  · exact (hinj _ _ (Label.iso_trans (hf v) (hg (f v)))).symm
  · exact (hinj' _ _ (Label.iso_trans (hg w) (hf (g w)))).symm
  · change Γ'.adj (f v) (f w) = Γ.adj v w
    rw [hadj', hadj, ← Label.edges_congr (hf v), Label.edges_comm (X v) (X' (f w)),
      ← Label.edges_congr (hf w), Label.edges_comm]

/-- The labelling of the principal graph of the scalars in an algebra with matrix units `E i j`,
indexed by `ι`, whose corner at `i₀` consists of the multiples of `E i₀ i₀`: two vertices joined
by as many edges as there are indices. The first vertex is the bimodule of the scalars, the other
one is the right ideal of `E i₀ i₀`, with the scalars on the left and the algebra on the
right. -/
theorem isLabelling_bot_of_matrixUnits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ι → M) (i₀ : ι)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0) :
    IsLabelling (⊥ : Subalgebra ℂ M) ⊥
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2))
      (fun v => match v with
        | 0 => Sum.inl (unitSubBimodule ⊥ ⊥ ⊥)
        | 1 => Sum.inr ⟨1, TensorPowerSucc.rightIdealOf (E i₀ i₀)⟩) := by
  have hM : Nontrivial M := nontrivial_of_ne _ _ hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact TensorPowerSucc.isSimpleModule_span_mk_one_bot
    · exact TensorPowerSucc.isSimpleModule_rightIdealOf E i₀ hmul hsum hcorner hne
  · intro v w h
    fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact h.elim
    · rfl
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · exact ⟨0, TensorPowerSucc.nonempty_linearEquiv_span_mk_one_bot S hL⟩
    · exact ⟨1, TensorPowerSucc.nonempty_linearEquiv_rightIdealOf E i₀ hmul hsum hcorner hne S
        hL⟩
  · intro v w
    fin_cases v <;> fin_cases w
    · rfl
    · exact (TensorPowerSucc.finrank_linearMap_rightIdealOf E i₀ hmul hsum hcorner hne _
        fun _ => Iff.rfl).symm
    · exact (TensorPowerSucc.finrank_linearMap_rightIdealOf E i₀ hmul hsum hcorner hne _
        fun _ => Iff.rfl).symm
    · rfl

section Operators

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Seen inside the algebra of all operators, the scalar operators are the scalars. -/
theorem comap_scalarOperators_allOperators :
    Subalgebra.comap (allOperators H).toSubalgebra.val (scalarOperators H).toSubalgebra = ⊥ := by
  ext x
  rw [Subalgebra.mem_comap, Algebra.mem_bot]
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := mem_scalarOperators.1 hx
    refine ⟨c, Subtype.ext ?_⟩
    change algebraMap ℂ (H →L[ℂ] H) c = (x : H →L[ℂ] H)
    rw [show (x : H →L[ℂ] H) = c • 1 from hc, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨c, rfl⟩
    refine mem_scalarOperators.2 ⟨c, ?_⟩
    change algebraMap ℂ (H →L[ℂ] H) c = c • 1
    rw [Algebra.algebraMap_eq_smul_one]

/-- The principal graph of the scalars in the algebra of all operators on a Hilbert space with a
finite orthonormal basis: two vertices joined by as many edges as the dimension of the space. -/
theorem isPrincipalGraph_scalarOperators_allOperators {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (e : OrthonormalBasis ι ℂ H) :
    IsPrincipalGraph
      (Subalgebra.comap (allOperators H).toSubalgebra.val (scalarOperators H).toSubalgebra)
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) := by
  rw [comap_scalarOperators_allOperators]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrank : ∀ i j k l, InnerProductSpace.rankOne ℂ (e i) (e j) *
      InnerProductSpace.rankOne ℂ (e k) (e l) =
      if j = k then InnerProductSpace.rankOne ℂ (e i) (e l) else 0 := by
    intro i j k l
    ext v
    by_cases hjk : j = k
    · subst hjk
      simp [InnerProductSpace.rankOne_apply]
    · simp [InnerProductSpace.rankOne_apply, e.inner_eq_zero hjk, hjk]
  have hfinH : FiniteDimensional ℂ H := Module.Basis.finiteDimensional_of_finite e.toBasis
  have hfin : Module.Finite ℂ ↥(allOperators H).toSubalgebra :=
    Module.Finite.of_injective (allOperators H).toSubalgebra.val.toLinearMap
      Subtype.val_injective
  refine ⟨finite_and_projective_bot, _, isLabelling_bot_of_matrixUnits
    (M := ↥(allOperators H).toSubalgebra)
    (fun i j => ⟨InnerProductSpace.rankOne ℂ (e i) (e j), mem_allOperators _⟩) i₀
    (fun i j k l => Subtype.ext ?_) (Subtype.ext ?_) (fun m => ?_) (fun h => ?_),
    ⟨LinearEquiv.refl _ _⟩⟩
  · change InnerProductSpace.rankOne ℂ (e i) (e j) * InnerProductSpace.rankOne ℂ (e k) (e l) = _
    rw [hrank]
    split_ifs <;> rfl
  · change ((∑ i, (⟨InnerProductSpace.rankOne ℂ (e i) (e i), mem_allOperators _⟩ :
      ↥(allOperators H).toSubalgebra) : ↥(allOperators H).toSubalgebra) : H →L[ℂ] H) = 1
    rw [AddSubmonoidClass.coe_finsetSum]
    ext v
    simp only [sum_apply, InnerProductSpace.rankOne_apply,
      one_apply_eq_self]
    exact e.sum_repr' v
  · refine ⟨inner ℂ (e i₀) ((m : H →L[ℂ] H) (e i₀)), Subtype.ext ?_⟩
    change InnerProductSpace.rankOne ℂ (e i₀) (e i₀) * (m : H →L[ℂ] H) *
      InnerProductSpace.rankOne ℂ (e i₀) (e i₀) =
      inner ℂ (e i₀) ((m : H →L[ℂ] H) (e i₀)) • InnerProductSpace.rankOne ℂ (e i₀) (e i₀)
    ext v
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul,
      smul_apply, smul_smul]
    rw [mul_comm]
  · have h1 : InnerProductSpace.rankOne ℂ (e i₀) (e i₀) = 0 := congrArg Subtype.val h
    have h2 := congrArg (fun T : H →L[ℂ] H => T (e i₀)) h1
    simp only [InnerProductSpace.rankOne_apply, zero_apply,
      inner_self_eq_norm_sq_to_K, e.orthonormal.1 i₀] at h2
    have h3 : e i₀ = 0 := by simpa using h2
    have h4 := e.orthonormal.1 i₀
    rw [h3, norm_zero] at h4
    exact zero_ne_one h4

end Operators

end Subfactor
