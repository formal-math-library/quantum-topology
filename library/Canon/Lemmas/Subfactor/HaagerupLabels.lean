import Canon.Lemmas.Subfactor.BimodulePowers
import Canon.Lemmas.Subfactor.EvenBimodule
import Canon.Lemmas.Subfactor.UnitBimodule
import Canon.PrincipalGraph.Haagerup
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# The labels of the principal graph and the simple even bimodules

Let `N` be a subalgebra of a complex algebra `M` whose tensor powers `M ⊗_N ⋯ ⊗_N M` are
semisimple bimodules over `N`, and let a labelling exhibit a pointed graph as the principal
graph. The bimodules that label the `N`-`N` vertices are then the simple even bimodules, each
exactly once up to isomorphism, and the label of the base vertex is the unit bimodule.

Two vertices joined by an edge carry labels of different kinds, one an `N`-`N` bimodule and the
other an `N`-`M` bimodule. For the first graph of the Haagerup pair this decides the kind of
every label: the vertices `0, 2, 4, 6, 7, 9` carry `N`-`N` bimodules and the vertices
`1, 3, 5, 8` carry `N`-`M` bimodules.

## Main statements

* `Subfactor.IsLabelling.isLeft_eq_not_of_adj_ne_zero`: joined vertices have labels of different
  kinds.
* `Subfactor.isEvenBimodule_subBimoduleObj`, `Subfactor.IsLabelling.simple_obj`,
  `Subfactor.IsLabelling.eq_of_iso_obj`, `Subfactor.IsLabelling.exists_iso_obj`: the `N`-`N`
  labels are the simple even bimodules.
* `Subfactor.nonempty_iso_unit_of_iso_unitSubBimodule`: a label isomorphic to the unit
  sub-bimodule is the unit object.
* `Subfactor.exists_haagerup_even_labels`: the six simple even bimodules of an inclusion whose
  principal graph is the first graph of the Haagerup pair.
-/

namespace Subfactor

open CategoryTheory MonoidalCategory TensorProduct MulOpposite

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-! ### Kinds of labels -/

/-- Two vertices of a graph of bimodules that are joined by an edge carry labels of different
kinds: one of them is a `P`-`N` bimodule and the other one a `P`-`M` bimodule. -/
theorem IsLabelling.isLeft_eq_not_of_adj_ne_zero {V : Type v} {P : Subalgebra ℂ M}
    {Γ : PointedGraph V} {X : V → Label N P} (hX : IsLabelling N P Γ X) {v w : V}
    (h : Γ.adj v w ≠ 0) : (X w).isLeft = !(X v).isLeft := by
  rw [hX.2.2.2 v w] at h
  cases hv : X v with
  | inl S =>
    cases hw : X w with
    | inl T => rw [hv, hw] at h; exact absurd rfl h
    | inr T => rfl
  | inr S =>
    cases hw : X w with
    | inl T => rfl
    | inr T => rw [hv, hw] at h; exact absurd rfl h

/-- A label that is isomorphic to a `P`-`N` bimodule is a `P`-`N` bimodule. -/
theorem Label.isLeft_of_iso_inl {P : Subalgebra ℂ M} {L : Label N P} {S : SubBimodule N P N}
    (h : L.Iso (Sum.inl S)) : L.isLeft = true := by
  cases L with
  | inl T => rfl
  | inr T => exact h.elim

/-! ### The `N`-`N` labels are the simple even bimodules -/

/-- A sub-bimodule over `N` of a tensor power, as a bimodule over `N`, is even when the tensor
powers are semisimple bimodules over `N`. -/
theorem isEvenBimodule_subBimoduleObj
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    (S : SubBimodule N N N) : IsEvenBimodule N (SubBimodule.obj S : BimodCatB ℂ N) :=
  isEvenBimodule_of_submodule N (hss _) S.2

/-- An object of the category of bimodules over `N` is simple exactly when it is a simple module
over the enveloping algebra. -/
theorem simple_bimodCatB_iff (Y : BimodCatB ℂ N) :
    Simple Y ↔ IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y.toModuleCat :=
  simple_iff_isSimpleModule' Y.toModuleCat

/-- The bimodule that labels an `N`-`N` vertex of the principal graph is a simple object of the
category of bimodules over `N`. -/
theorem IsLabelling.simple_obj {V : Type v} {Γ : PointedGraph V} {X : V → Label N N}
    (hX : IsLabelling N N Γ X) {v : V} {S : SubBimodule N N N} (hv : X v = Sum.inl S) :
    Simple (SubBimodule.obj S : BimodCatB ℂ N) := by
  have h := hX.1 v
  rw [hv] at h
  exact (simple_bimodCatB_iff _).2 h

/-- Two `N`-`N` vertices of the principal graph whose labels are isomorphic bimodules are
equal. -/
theorem IsLabelling.eq_of_iso_obj {V : Type v} {Γ : PointedGraph V} {X : V → Label N N}
    (hX : IsLabelling N N Γ X) {v w : V} {S T : SubBimodule N N N} (hv : X v = Sum.inl S)
    (hw : X w = Sum.inl T)
    (e : Nonempty ((SubBimodule.obj S : BimodCatB ℂ N) ≅ SubBimodule.obj T)) : v = w := by
  obtain ⟨e⟩ := e
  refine hX.2.1 v w ?_
  rw [hv, hw]
  exact ⟨Iso.toLinearEquiv (X := SubBimodule.obj S) (Y := SubBimodule.obj T) e⟩

/-- Every simple even bimodule is isomorphic to the label of an `N`-`N` vertex of the principal
graph, when the tensor powers are semisimple bimodules over `N`. -/
theorem IsLabelling.exists_iso_obj {V : Type v} {Γ : PointedGraph V} {X : V → Label N N}
    (hX : IsLabelling N N Γ X)
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    {Y : BimodCatB ℂ N} (hY : IsEvenBimodule N Y) (hs : Simple Y) :
    ∃ (v : V) (S : SubBimodule N N N), X v = Sum.inl S ∧
      Nonempty (Y ≅ (SubBimodule.obj S : BimodCatB ℂ N)) := by
  obtain ⟨j, T, hT, ⟨e⟩⟩ :=
    hY.exists_submodule_of_isSimpleModule hss ((simple_bimodCatB_iff Y).1 hs)
  obtain ⟨v, hv⟩ := hX.2.2.1 (Sum.inl ⟨j.succPNat, T⟩) hT
  cases hS : X v with
  | inl S =>
    rw [hS] at hv
    obtain ⟨e'⟩ := hv
    exact ⟨v, S, hS, ⟨(e.trans e').toModuleIso⟩⟩
  | inr S =>
    rw [hS] at hv
    exact hv.elim

/-! ### The unit sub-bimodule -/

/-- The sub-bimodule over `N` of `M` generated by `1` is the unit bimodule `N`. -/
theorem nonempty_unitSubBimodule_iso_unit :
    Nonempty ((SubBimodule.obj (unitSubBimodule N N N) : BimodCatB ℂ N) ≅ 𝟙_ (BimodCatB ℂ N)) := by
  have hx : ∀ a : N, (a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • powerBimod.equiv N 0 (TensorPowerSucc.mk N 0 1) =
      ((1 : N) ⊗ₜ[ℂ] op a) • powerBimod.equiv N 0 (TensorPowerSucc.mk N 0 1) := fun a => by
    rw [powerBimod.smul_equiv, powerBimod.smul_equiv]
    refine congrArg _ ((TensorPowerSucc.zeroEquiv N).injective ?_)
    have h1 : (a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • TensorPowerSucc.mk N 0 1 =
        ((a : M) ⊗ₜ[ℂ] op (1 : M)) • TensorPowerSucc.mk N 0 1 := rfl
    have h2 : ((1 : N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • TensorPowerSucc.mk N 0 1 =
        ((1 : M) ⊗ₜ[ℂ] op (a : M)) • TensorPowerSucc.mk N 0 1 := rfl
    rw [h1, h2, TensorPowerSucc.zeroEquiv_tmul_smul, TensorPowerSucc.zeroEquiv_tmul_smul,
      TensorPowerSucc.zeroEquiv_mk_one, mul_one, mul_one, one_mul, one_mul]
  let g : regularBimod ℂ N ⟶ (powerBimod N 0).toModuleCat :=
    centralHom (powerBimod.equiv N 0 (TensorPowerSucc.mk N 0 1)) hx
  have key : ∀ c : regularBimod ℂ N,
      TensorPowerSucc.zeroEquiv N ((powerBimod.equiv N 0).symm (g.hom c)) =
        (((regularBimod.equiv ℂ N).symm c : N) : M) := fun c => by
    have h1 : (powerBimod.equiv N 0).symm (g.hom c) =
        ((((regularBimod.equiv ℂ N).symm c : N) : M) ⊗ₜ[ℂ] op (1 : M)) •
          TensorPowerSucc.mk N 0 1 := rfl
    rw [h1, TensorPowerSucc.zeroEquiv_tmul_smul, TensorPowerSucc.zeroEquiv_mk_one, mul_one,
      mul_one]
  have hinj : Function.Injective g.hom := fun c d hcd => by
    have h := congrArg (fun t => TensorPowerSucc.zeroEquiv N ((powerBimod.equiv N 0).symm t)) hcd
    simp only [key] at h
    exact (regularBimod.equiv ℂ N).symm.injective (Subtype.ext h)
  have hrange : LinearMap.range g.hom = (unitSubBimodule N N N).2 := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      refine (TensorPowerSucc.mem_span_mk_one_iff N N _).2 ?_
      have h := key c
      rw [show (powerBimod.equiv N 0).symm (g.hom c) = g.hom c from rfl] at h
      rw [h]
      exact ((regularBimod.equiv ℂ N).symm c).2
    · intro hx'
      have hmem := (TensorPowerSucc.mem_span_mk_one_iff N N x).1 hx'
      refine ⟨regularBimod.equiv ℂ N ⟨_, hmem⟩, (TensorPowerSucc.zeroEquiv N).injective ?_⟩
      have h := key (regularBimod.equiv ℂ N ⟨_, hmem⟩)
      rw [AddEquiv.symm_apply_apply] at h
      exact h
  let e : regularBimod ℂ N ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] (unitSubBimodule N N N).2 :=
    (LinearEquiv.ofInjective g.hom hinj).trans (LinearEquiv.ofEq _ _ hrange)
  exact ⟨e.symm.toModuleIso⟩

/-- An `N`-`N` label that is isomorphic to the unit sub-bimodule is, as a bimodule over `N`,
isomorphic to the unit bimodule `N`. -/
theorem nonempty_iso_unit_of_iso_unitSubBimodule {S : SubBimodule N N N}
    (h : Label.Iso (Sum.inl S : Label N N) (Sum.inl (unitSubBimodule N N N))) :
    Nonempty ((SubBimodule.obj S : BimodCatB ℂ N) ≅ 𝟙_ (BimodCatB ℂ N)) := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := nonempty_unitSubBimodule_iso_unit (N := N)
  exact ⟨e.toModuleIso ≪≫ e'⟩

/-! ### The first graph of the Haagerup pair -/

/-- For a labelling that exhibits the first graph of the Haagerup pair as the principal graph,
the vertices `0, 2, 4, 6, 7, 9` carry `N`-`N` bimodules and the vertices `1, 3, 5, 8` carry
`N`-`M` bimodules. -/
theorem isLeft_haagerup {X : Fin 10 → Label N N}
    (hX : IsLabelling N N PointedGraph.haagerup X)
    (h0 : (X PointedGraph.haagerup.base).Iso (Sum.inl (unitSubBimodule N N N))) (v : Fin 10) :
    (X v).isLeft = decide (v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10))) := by
  have a0 : (X 0).isLeft = true := Label.isLeft_of_iso_inl h0
  have step : ∀ {v w : Fin 10}, PointedGraph.haagerup.adj v w ≠ 0 →
      (X w).isLeft = !(X v).isLeft := fun h => hX.isLeft_eq_not_of_adj_ne_zero h
  have a1 : (X 1).isLeft = false := by rw [step (v := 0) (w := 1) (by decide), a0]; rfl
  have a2 : (X 2).isLeft = true := by rw [step (v := 1) (w := 2) (by decide), a1]; rfl
  have a3 : (X 3).isLeft = false := by rw [step (v := 2) (w := 3) (by decide), a2]; rfl
  have a4 : (X 4).isLeft = true := by rw [step (v := 3) (w := 4) (by decide), a3]; rfl
  have a5 : (X 5).isLeft = false := by rw [step (v := 4) (w := 5) (by decide), a4]; rfl
  have a6 : (X 6).isLeft = true := by rw [step (v := 5) (w := 6) (by decide), a5]; rfl
  have a7 : (X 7).isLeft = true := by rw [step (v := 3) (w := 7) (by decide), a3]; rfl
  have a8 : (X 8).isLeft = false := by rw [step (v := 7) (w := 8) (by decide), a7]; rfl
  have a9 : (X 9).isLeft = true := by rw [step (v := 8) (w := 9) (by decide), a8]; rfl
  fin_cases v
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9

/-- **The simple even bimodules of a Haagerup inclusion.** Let the tensor powers of `M` over `N`
be semisimple bimodules over `N` and let a labelling `X` exhibit the first graph of the Haagerup
pair as the principal graph of `N` in `M`. Then the labels of the vertices `0, 2, 4, 6, 7, 9` are
`N`-`N` sub-bimodules `S v` of tensor powers, the labels of the other vertices are `N`-`M`
bimodules, and the six bimodules `S v` are even and simple, pairwise non-isomorphic, and every
simple even bimodule is isomorphic to one of them; `S 0` is the unit bimodule `N`. -/
theorem exists_haagerup_even_labels
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    (X : Fin 10 → Label N N) (hX : IsLabelling N N PointedGraph.haagerup X)
    (h0 : (X PointedGraph.haagerup.base).Iso (Sum.inl (unitSubBimodule N N N))) :
    ∃ S : Fin 10 → SubBimodule N N N,
      (∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), X v = Sum.inl (S v)) ∧
      (∀ v ∉ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)), ∃ R, X v = Sum.inr R) ∧
      (∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
        IsEvenBimodule N (SubBimodule.obj (S v) : BimodCatB ℂ N) ∧
          Simple (SubBimodule.obj (S v) : BimodCatB ℂ N)) ∧
      (∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
        ∀ v' ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
          Nonempty ((SubBimodule.obj (S v) : BimodCatB ℂ N) ≅ SubBimodule.obj (S v')) → v = v') ∧
      (∀ Y : BimodCatB ℂ N, IsEvenBimodule N Y → Simple Y →
        ∃ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
          Nonempty (Y ≅ (SubBimodule.obj (S v) : BimodCatB ℂ N))) ∧
      Nonempty ((SubBimodule.obj (S 0) : BimodCatB ℂ N) ≅ 𝟙_ (BimodCatB ℂ N)) := by
  have hkind := isLeft_haagerup hX h0
  have hinl : ∀ v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)),
      X v = Sum.inl ((X v).elim id fun _ => unitSubBimodule N N N) := by
    intro v hv
    have h := hkind v
    rw [decide_eq_true hv] at h
    cases hS : X v with
    | inl S => rfl
    | inr R => rw [hS] at h; exact absurd h (by simp)
  refine ⟨fun v => (X v).elim id fun _ => unitSubBimodule N N N, hinl, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h := hkind v
    rw [decide_eq_false hv] at h
    cases hS : X v with
    | inl S => rw [hS] at h; exact absurd h (by simp)
    | inr R => exact ⟨R, rfl⟩
  · exact fun v hv => ⟨isEvenBimodule_subBimoduleObj hss _, hX.simple_obj (hinl v hv)⟩
  · exact fun v hv v' hv' e => hX.eq_of_iso_obj (hinl v hv) (hinl v' hv') e
  · intro Y hY hs
    obtain ⟨v, S, hv, ⟨e⟩⟩ := hX.exists_iso_obj hss hY hs
    have hmem : v ∈ ({0, 2, 4, 6, 7, 9} : Finset (Fin 10)) := by
      have h := hkind v
      rw [hv] at h
      exact of_decide_eq_true h.symm
    refine ⟨v, hmem, ⟨e ≪≫ eqToIso ?_⟩⟩
    show (SubBimodule.obj S : BimodCatB ℂ N) =
      SubBimodule.obj ((X v).elim id fun _ => unitSubBimodule N N N)
    rw [hv]
    rfl
  · have h := hinl 0 (by decide)
    have h0' : (X 0).Iso (Sum.inl (unitSubBimodule N N N)) := h0
    rw [h] at h0'
    exact nonempty_iso_unit_of_iso_unitSubBimodule h0'

end Subfactor
