/-
The Schur family of simple objects behind a fusion graph at level `K`.
-/
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.Ostrik.LevelDiagram
import Canon.Lemmas.Ostrik.SchurFamily
import Canon.Lemmas.Ostrik.Uniqueness.Level
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.QuantumSl2.SpinHalf
import Canon.TensorCat.FusionGraph
import Canon.TensorCat.ModuleEquivalent

/-!
# Fusion graphs from the simple objects

* `TensorCat.Ostrik.finite_of_simples`: a family of pairwise non-isomorphic simple objects of a
  finite linear category has a finite index type.
* `TensorCat.Ostrik.exists_isADEDiagram_isFusionGraph`: the fusion graph of the object of spin
  one half on an indecomposable semisimple module category at level `K` is a simply laced
  diagram of Coxeter number `K + 2`.
* `TensorCat.Ostrik.underlyingIsomorphic_of_isModuleEquivalent`: equivalent module categories
  have isomorphic fusion graphs.
* `TensorCat.Ostrik.isModuleEquivalent_iff_underlyingIsomorphic`: at level `K ≥ 1` the converse
  holds for indecomposable module categories.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ t t'

open CategoryTheory MonoidalCategory MonoidalLeftAction QuantumSl2

namespace TensorCat.Ostrik

section Simples

variable (k : Type w) [Field k] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]

include k in
/-- Pairwise non-isomorphic simple objects of a finite linear category are finitely many. -/
theorem finite_of_simples [IsFiniteAbelian k M] {V : Type t} (L : V → M)
    (hL : ∀ v, Simple (L v)) (hinj : ∀ v w, Nonempty (L v ≅ L w) → v = w) : Finite V := by
  have := SimpleClass.finite_of_isFiniteAbelian k M
  refine Finite.of_injective (fun v => @SimpleClass.mk M _ _ (L v) (hL v)) fun v w h => ?_
  have := hL v
  have := hL w
  exact hinj v w ((SimpleClass.mk_eq_mk_iff _ _).1 h)

end Simples

section Level

variable {K : ℕ} {s : ℂˣ}
  (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2)))
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction (VerlindeCat s) M] [ActionLinear ℂ (VerlindeCat s) M]
  [IsFiniteAbelian ℂ M] [IsSemisimple M]

include hs in
/-- The fusion graph of the object of spin one half on an indecomposable semisimple module
category at level `K` is a simply laced diagram of Coxeter number `K + 2`. -/
theorem exists_isADEDiagram_isFusionGraph
    (hind : IsIndecomposableModuleCategory (VerlindeCat s) M) :
    ∃ (V : Type) (G : PointedGraph V), G.IsADEDiagram (K + 2) ∧
      IsFusionGraph ℂ M (VerlindeCat.spinHalf s) G.adj := by
  have := SimpleClass.finite_of_isFiniteAbelian ℂ M
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass M)
  let L : Fin m → M := fun i => (e.symm i).out
  have hsimple : ∀ i, Simple (L i) := fun i => inferInstanceAs (Simple (e.symm i).out)
  have hinj : ∀ i j, Nonempty (L i ≅ L j) → i = j := fun i j h =>
    e.symm.injective (SimpleClass.eq_of_nonempty_out_iso h)
  have hex : ∀ Z : M, Simple Z → ∃ i, Nonempty (Z ≅ L i) := fun Z hZ => by
    obtain ⟨φ⟩ := @SimpleClass.nonempty_out_mk_iso M _ _ Z hZ
    refine ⟨e (@SimpleClass.mk M _ _ Z hZ), ⟨φ.symm ≪≫ eqToIso ?_⟩⟩
    simp [L]
  have oL := FSymbol.homOrthogonal_of_simple (k := ℂ) L hsimple hinj
  have sL : ∀ i (f : L i ⟶ L i), ∃ r : ℂ, f = r • 𝟙 (L i) := fun i f =>
    haveI := hsimple i
    FSymbol.exists_eq_smul_id_of_simple (L i) f
  have nL : ∀ i, 𝟙 (L i) ≠ 0 := fun i => haveI := hsimple i; id_nonzero (L i)
  have dL := FSymbol.nonempty_decomposition_of_simple (k := ℂ) L hex
  obtain ⟨symm, -, ⟨i₀⟩, -⟩ := exists_levelGraph hs oL sL nL dL hind
  let Γ : PointedGraph (Fin m) :=
    { adj := fun i j => Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j)
      adj_comm := symm
      base := i₀ }
  exact ⟨Fin m, Γ, isADEDiagram_levelGraph hs oL sL nL dL hind Γ (fun _ _ => rfl), inferInstance,
    ⟨fun {_ _ _ _} => ActionLinear.actionHomRight_add (k := ℂ) _ _ _⟩,
    ⟨fun _ r => ActionLinear.actionHomRight_smul r _ _⟩, L, hsimple, hinj, hex,
    ⟨oL, fun i => (finrank_eq_one_iff_of_nonzero' _ (nL i)).2 fun f =>
      (sL i f).imp fun _ h => h.symm⟩, fun _ _ => rfl⟩

end Level

section Invariance

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [IsLocallyFinite k M] [IsSemisimple M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [IsLocallyFinite k N] [IsSemisimple N]

/-- Equivalent semisimple module categories have isomorphic fusion graphs. -/
theorem underlyingIsomorphic_of_isModuleEquivalent (h : IsModuleEquivalent k C M N) (X : C)
    {V : Type t} {W : Type t'} {G : PointedGraph V} {H : PointedGraph W}
    (hG : IsFusionGraph k M X G.adj) (hH : IsFusionGraph k N X H.adj) :
    G.UnderlyingIsomorphic H := by
  obtain ⟨F, hF, hadd, hlin, heq⟩ := h
  obtain ⟨-, -, -, L, hL, hLinj, hLex, -, hLadj⟩ := hG
  obtain ⟨-, -, -, P, hP, hPinj, hPex, -, hPadj⟩ := hH
  obtain ⟨e, he⟩ := exists_equiv_finrank_eq (FSymbol.homOrthogonal_of_simple (k := k) L hL hLinj)
    (fun v f => haveI := hL v; FSymbol.exists_eq_smul_id_of_simple (k := k) (L v) f)
    (fun v => haveI := hL v; id_nonzero (L v))
    (FSymbol.nonempty_decomposition_of_simple (k := k) L hLex)
    (FSymbol.homOrthogonal_of_simple (k := k) P hP hPinj)
    (fun v f => haveI := hP v; FSymbol.exists_eq_smul_id_of_simple (k := k) (P v) f)
    (fun v => haveI := hP v; id_nonzero (P v))
    (FSymbol.nonempty_decomposition_of_simple (k := k) P hPex) F X
  exact ⟨e, fun v w => by rw [← hLadj, ← hPadj, he]⟩

end Invariance

section Classification

variable {K : ℕ} {s : ℂˣ}
  (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2)))
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction (VerlindeCat s) M] [ActionLinear ℂ (VerlindeCat s) M]
  [IsFiniteAbelian ℂ M] [IsSemisimple M]
  {N : Type u₃} [Category.{v₂} N] [Preadditive N] [Linear ℂ N]
  [MonoidalLeftAction (VerlindeCat s) N] [ActionLinear ℂ (VerlindeCat s) N]
  [IsLocallyFinite ℂ N] [IsSemisimple N]

include hs in
/-- At level `K ≥ 1` two indecomposable semisimple module categories are equivalent exactly when
the fusion graphs of the object of spin one half are isomorphic. -/
theorem isModuleEquivalent_iff_underlyingIsomorphic (hK : 1 ≤ K)
    (hind : IsIndecomposableModuleCategory (VerlindeCat s) M) {V : Type t} {W : Type t'}
    {G : PointedGraph V} {H : PointedGraph W}
    (hG : IsFusionGraph ℂ M (VerlindeCat.spinHalf s) G.adj)
    (hH : IsFusionGraph ℂ N (VerlindeCat.spinHalf s) H.adj) :
    IsModuleEquivalent ℂ (VerlindeCat s) M N ↔ G.UnderlyingIsomorphic H := by
  refine ⟨fun h => underlyingIsomorphic_of_isModuleEquivalent h _ hG hH, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨-, -, -, L, hL, hLinj, hLex, -, hLadj⟩ := hG
  obtain ⟨-, -, -, P, hP, hPinj, hPex, -, hPadj⟩ := hH
  have := finite_of_simples ℂ L hL hLinj
  let _ := Fintype.ofFinite V
  have hinj' : ∀ v w, Nonempty (P (e v) ≅ P (e w)) → v = w := fun v w h =>
    e.injective (hPinj _ _ h)
  have hex' : ∀ Z : N, Simple Z → ∃ v, Nonempty (Z ≅ P (e v)) := fun Z hZ => by
    obtain ⟨w, hw⟩ := hPex Z hZ
    exact ⟨e.symm w, by rwa [e.apply_symm_apply]⟩
  obtain ⟨Φ, hΦ, hadd, hlin, heq, -⟩ := exists_equivalence_of_levelGraph hs
    (FSymbol.homOrthogonal_of_simple (k := ℂ) L hL hLinj)
    (fun v f => haveI := hL v; FSymbol.exists_eq_smul_id_of_simple (k := ℂ) (L v) f)
    (fun v => haveI := hL v; id_nonzero (L v))
    (FSymbol.nonempty_decomposition_of_simple (k := ℂ) L hLex) hind
    (L' := fun v => P (e v))
    (FSymbol.homOrthogonal_of_simple (k := ℂ) _ (fun v => hP (e v)) hinj')
    (fun v f => haveI := hP (e v); FSymbol.exists_eq_smul_id_of_simple (k := ℂ) (P (e v)) f)
    (fun v => haveI := hP (e v); id_nonzero (P (e v)))
    (FSymbol.nonempty_decomposition_of_simple (k := ℂ) _ hex') hK
    (fun v w => (hPadj (e v) (e w)).trans ((he v w).trans (hLadj v w).symm))
  exact ⟨Φ, hΦ, hadd, hlin, heq⟩

end Classification

end TensorCat.Ostrik
