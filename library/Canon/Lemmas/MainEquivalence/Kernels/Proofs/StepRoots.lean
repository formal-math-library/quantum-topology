import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AttachedSteps
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadImages
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.RootCover
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorRoot

/-!
# Canonical roots of families

A family of chains with roots is canonical when it has natural maps from the canonical roots of its
chains.  Images of canonical families are canonical, a family of two steps is canonical as soon as
its union and one of its steps are, and a family of one step is canonical when its image is.

## Main results

* `SatakeTheory.MainEquivalence.IsCanonical.map`
* `SatakeTheory.MainEquivalence.IsCanonical.of_stepSpan`
* `SatakeTheory.MainEquivalence.IsCanonical.of_map`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

section General

variable {R C D : Type*} [Category* R] [Category* C] [Category* D] {q : R ⥤ C} {K T : D ⥤ R}

/-- **Natural maps to a functor** whose maps are determined below and by some images. -/
theorem exists_lift_of_images {J : Type*} {V : J → D ⥤ R} {φ : ∀ j, T ⟶ V j}
    (h : ∀ {d d' : D} (ν : q.obj (K.obj d) ⟶ q.obj (T.obj d')) (l : ∀ j, K.obj d ⟶ (V j).obj d'),
      (∀ j, q.map (l j) = ν ≫ q.map ((φ j).app d')) →
        ∃! χ : K.obj d ⟶ T.obj d', q.map χ = ν ∧ ∀ j, χ ≫ (φ j).app d' = l j)
    (n : K ⋙ q ⟶ T ⋙ q) (l : ∀ j, K ⟶ V j)
    (hl : ∀ j d, q.map ((l j).app d) = n.app d ≫ q.map ((φ j).app d)) :
    ∃ χ : K ⟶ T, (∀ d, q.map (χ.app d) = n.app d) ∧ ∀ j, χ ≫ φ j = l j := by
  choose χ hχ _ using fun d => h (n.app d) (fun j => (l j).app d) fun j => hl j d
  refine ⟨⟨χ, fun d d' f => ?_⟩, fun d => (hχ d).1, fun j =>
    NatTrans.ext (funext fun d => (hχ d).2 j)⟩
  have hn : q.map (K.map f) ≫ n.app d' = n.app d ≫ q.map (T.map f) := n.naturality f
  refine (h (q.map (K.map f) ≫ n.app d') (fun j => K.map f ≫ (l j).app d') fun j => ?_).unique
    ⟨by rw [q.map_comp, (hχ d').1], fun j => by rw [Category.assoc, (hχ d').2]⟩
    ⟨by rw [q.map_comp, (hχ d).1, hn], fun j => ?_⟩
  · rw [q.map_comp, hl, Category.assoc]
  · rw [Category.assoc, (φ j).naturality, reassoc_of% (hχ d).2 j, (l j).naturality]

/-- **Natural maps factor** as soon as they do so below. -/
theorem exists_factor_below (hq : FactorsUniquely q) {K' T' : D ⥤ R} (μ : K ⟶ K') (l : K ⟶ T')
    (n : K' ⋙ q ⟶ T' ⋙ q) (hl : ∀ d, q.map (μ.app d) ≫ n.app d = q.map (l.app d)) :
    ∃ χ : K' ⟶ T', (∀ d, q.map (χ.app d) = n.app d) ∧ μ ≫ χ = l := by
  choose χ hχ _ using fun d => hq (μ.app d) (l.app d) (n.app d) (hl d)
  refine ⟨⟨χ, fun d d' f => ?_⟩, fun d => (hχ d).1, NatTrans.ext (funext fun d => (hχ d).2)⟩
  have hn : q.map (K'.map f) ≫ n.app d' = n.app d ≫ q.map (T'.map f) := n.naturality f
  refine (hq (μ.app d) (K.map f ≫ l.app d') (q.map (K'.map f) ≫ n.app d') ?_).unique
    ⟨by rw [q.map_comp, (hχ d').1], ?_⟩ ⟨by rw [q.map_comp, (hχ d).1, hn], ?_⟩
  · rw [← Category.assoc, ← q.map_comp, ← μ.naturality, q.map_comp, Category.assoc, hl, q.map_comp]
  · rw [← μ.naturality_assoc, (hχ d').2]
  · rw [reassoc_of% (hχ d).2, l.naturality]

end General

section Canonical

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  {η : κ ⋙ RootedChainPoint.toChain k H X ≅ G.ι} {D : Type*} [Category* D]
  {T V V' : D ⥤ RootedChainPoint.{u, u + 1} k H X} {hT : ∀ d, G (T.obj d).chain}
  {hV : ∀ d, G (V.obj d).chain} {hV' : ∀ d, G (V'.obj d).chain}

variable (η T hT) in
/-- Chains with roots have natural maps from their canonical roots. -/
def IsCanonical : Prop :=
  ∃ θ : canonicalRoot κ T hT ⟶ T, ∀ d,
    (RootedChainPoint.toChain k H X).map (θ.app d) = (canonicalOver η T hT).app d

/-- The map of canonical roots. -/
def canonicalMap (φ : T ⟶ V) : canonicalRoot κ T hT ⟶ canonicalRoot κ V hV where
  app d := κ.map (G.homMk ((RootedChainPoint.toChain k H X).map (φ.app d)))
  naturality _ _ f := (κ.map_comp _ _).symm.trans ((congrArg κ.map (G.hom_ext
    ((Functor.whiskerRight φ (RootedChainPoint.toChain k H X)).naturality f))).trans
      (κ.map_comp _ _))

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- It lies over the map of chains. -/
theorem map_canonicalMap (φ : T ⟶ V) (d : D) :
    (RootedChainPoint.toChain k H X).map ((canonicalMap (κ := κ) (hT := hT) (hV := hV) φ).app d) ≫
        (canonicalOver η V hV).app d =
      (canonicalOver η T hT).app d ≫ (RootedChainPoint.toChain k H X).map (φ.app d) :=
  η.hom.naturality (G.homMk ((RootedChainPoint.toChain k H X).map (φ.app d)) :
    (⟨_, hT d⟩ : G.FullSubcategory) ⟶ ⟨_, hV d⟩)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem map_canonicalMap_comp (φ : T ⟶ V) {θ : canonicalRoot κ V hV ⟶ V}
    (hθ : ∀ d, (RootedChainPoint.toChain k H X).map (θ.app d) = (canonicalOver η V hV).app d)
    (d : D) : (RootedChainPoint.toChain k H X).map
        ((canonicalMap (κ := κ) (hT := hT) (hV := hV) φ ≫ θ).app d) =
      (canonicalOver η T hT).app d ≫ (RootedChainPoint.toChain k H X).map (φ.app d) :=
  (CategoryTheory.Functor.map_comp _ _ _).trans
    ((congrArg (_ ≫ ·) (hθ d)).trans (map_canonicalMap φ d))

include hH in
/-- **The images of canonical roots** are canonical. -/
theorem IsCanonical.map (h : IsCanonical η T hT) (φ : T ⟶ V) : IsCanonical η V hV := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨χ, hχ, -⟩ := exists_factor_below (factorsUniquely_toChain hH)
    (canonicalMap (κ := κ) (hT := hT) (hV := hV) φ) (θ ≫ φ) (canonicalOver η V hV) fun d => by
      rw [NatTrans.comp_app, CategoryTheory.Functor.map_comp, hθ]
      exact map_canonicalMap φ d
  exact ⟨χ, hχ⟩

include hH in
/-- **Roots of two steps are canonical** when those of their union and of one of them are. -/
theorem IsCanonical.of_stepSpan {τ σ σ' : FactorisationOperation.{u + 1}} {g : τ ⟶ σ} {g' : τ ⟶ σ'}
    (hs : IsStepSpan g g') {φ : T ⟶ V} {ψ : T ⟶ V'}
    (hφ : ∀ d, IsMapOver (RootedChainPoint.toBase k H X) g (φ.app d))
    (hψ : ∀ d, IsMapOver (RootedChainPoint.toBase k H X) g' (ψ.app d))
    (h : IsCanonical η V hV) (h' : IsCanonical η V' hV') : IsCanonical η T hT := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  obtain ⟨χ, hχ, -⟩ := exists_lift_of_images (q := RootedChainPoint.toChain k H X)
    (K := canonicalRoot κ T hT) (T := T) (J := Bool) (V := fun j => Bool.rec V V' j)
    (φ := fun j => Bool.rec φ ψ j) (fun ν l hl => by
      obtain ⟨χ, ⟨h, h₀, h₁⟩, hu⟩ := existsUnique_hom_of_isMapOver hH hs ν (hφ _) (hψ _)
        (hl false) (hl true)
      exact ⟨χ, ⟨h, Bool.forall_bool.2 ⟨h₀, h₁⟩⟩, fun χ' h' => hu χ' ⟨h'.1, h'.2 false, h'.2 true⟩⟩)
    (canonicalOver η T hT) (fun j => Bool.rec (canonicalMap φ ≫ θ) (canonicalMap ψ ≫ θ') j)
    (Bool.forall_bool.2 ⟨map_canonicalMap_comp φ hθ, map_canonicalMap_comp ψ hθ'⟩)
  exact ⟨χ, hχ⟩

include hH in
/-- **A root of one step is canonical** when its image is. -/
theorem IsCanonical.of_map {τ σ : FactorisationOperation.{u + 1}} {g : τ ⟶ σ}
    (hτ : ∀ E E' : RootSet τ, E = E') (hσ : ∀ E E' : RootSet σ, E = E') (E : RootSet σ)
    {φ : T ⟶ V} (hφ : ∀ d, IsMapOver (RootedChainPoint.toBase k H X) g (φ.app d))
    (h : IsCanonical η V hV) : IsCanonical η T hT := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨χ, hχ, -⟩ := exists_lift_of_images (q := RootedChainPoint.toChain k H X)
    (K := canonicalRoot κ T hT) (T := T) (J := Unit) (V := fun _ => V) (φ := fun _ => φ)
    (fun {_ d} ν l hl => by
      obtain ⟨(e₁ : (T.obj d).chain.operation = τ), (e₂ : (V.obj d).chain.operation = σ), -⟩ := hφ d
      have hT : ∀ E E' : RootSet (T.obj d).chain.operation, E = E' := e₁ ▸ hτ
      have hV : ∀ E E' : RootSet (V.obj d).chain.operation, E = E' := e₂ ▸ hσ
      have E : RootSet (V.obj d).chain.operation := e₂ ▸ E
      have : IsIso (RootedChainPoint.Hom.chain (φ.app d)).map := isIso_map_of_isMapOver (hφ d)
      obtain ⟨χ, ⟨h, h'⟩, hu⟩ := existsUnique_hom_of_image (invertible_runDet_chainPoint hH)
        (fun {_ _} f {_ _} h => exists_runPushMap hH f h) ν (fun _ => hT _ _) (φ.app d)
        (fun _ => hV _ E) (RootSet.isComap_comap _ E) (l ()) (hl ()).symm
      exact ⟨χ, ⟨h, fun _ => h'⟩, fun χ' h' => hu χ' ⟨h'.1, h'.2 ()⟩⟩)
    (canonicalOver η T hT) (fun _ => canonicalMap φ ≫ θ) fun _ => map_canonicalMap_comp φ hθ
  exact ⟨χ, hχ⟩

end Canonical

end SatakeTheory.MainEquivalence
