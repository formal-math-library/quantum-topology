import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Coinduced
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.FrobeniusCoverings

/-!
# Weil sheaves that are acyclic for the Frobenius automorphism

The functor of the sections that the Frobenius automorphism fixes is not right exact. It is right
exact on the short exact sequences that start in a Weil sheaf where the difference of the Frobenius
automorphism and the identity is locally surjective. The coinduced Weil sheaves are examples.

## Main definition

* `WebsterWilliamson.QuotientStack.IsFrobeniusAcyclic`

## Main result

* `WebsterWilliamson.QuotientStack.epi_fixedSections_map`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale invariants Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {m : ℕ} {q r : LisseEtale S k}

/-- The maps of schemes over `k` after which a section is the difference of the image of a section
under the Frobenius automorphism and the section itself. -/
def frobeniusSieve (V : WeilSheaf S F R) (s : V.obj.obj (op (q.extend F m))) : Sieve q where
  arrows r e := ∃ x : V.obj.obj (op (r.extend F m)),
    V.obj.map (extendFrobenius F m r 1).op x - x = V.obj.map (extendMap F m e).op s
  downward_closed := by
    rintro r r' e ⟨x, hx⟩ e'
    refine ⟨V.obj.map (extendMap F m e').op x, ?_⟩
    rw [extendMap_comp, op_comp, V.obj.map_comp, ModuleCat.comp_apply, ← hx, map_sub,
      ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← V.obj.map_comp, ← V.obj.map_comp, ← op_comp,
      ← op_comp, extendFrobenius_comp_extendMap]

variable (S F R) in
/-- A Weil sheaf is acyclic for the Frobenius automorphism, if locally over `k` every section is the
difference of the image of a section under the Frobenius automorphism and the section itself. -/
def IsFrobeniusAcyclic : ObjectProperty (WeilSheaf S F R) := fun V ↦
  ∀ (m : ℕ) (q : LisseEtale S k) (s : V.obj.obj (op (q.extend F m))),
    frobeniusSieve V s ∈ lisseEtaleTopology S k q

theorem isFrobeniusAcyclic_coinduced (W : WeilSheaf S F R) :
    IsFrobeniusAcyclic S F R (coinduced W) := fun m q s ↦
  (lisseEtaleTopology S k).superset_covering (S := ⊤) (fun r e _ ↦ exists_map_sub_eq W
    (φ := extendFrobenius F m r 1) (φ' := extendFrobenius F m r (-1)) rfl
      (by rw [← extendFrobenius_add, add_neg_cancel, extendFrobenius_zero])
      (by rw [← extendFrobenius_add, neg_add_cancel, extendFrobenius_zero]) _)
        ((lisseEtaleTopology S k).top_mem q)

variable [S.IsAlgebraic]

instance : (IsFrobeniusAcyclic S F R).IsClosedUnderQuotients where
  prop_of_epi {V W} g _ hV m q s := by
    refine (lisseEtaleTopology S k).transitive (liftSieve_mem g s) _ fun r e ⟨t, ht⟩ ↦
      (lisseEtaleTopology S k).superset_covering ?_ (hV m r t)
    rintro r' e' ⟨x, hx⟩
    refine ⟨g.hom.app _ x, ?_⟩
    rw [extendMap_comp, op_comp, W.obj.map_comp, ModuleCat.comp_apply, ← ht]
    refine Eq.trans ?_ (congr($(g.hom.naturality (extendMap F m e').op) t))
    refine Eq.trans ?_ (congrArg (g.hom.app _) hx)
    refine Eq.trans ?_ (map_sub (g.hom.app _).hom _ _).symm
    exact congrArg (· - _) (congr($(g.hom.naturality (extendFrobenius F m r' 1).op) x)).symm

/-- The functor of the fixed sections is right exact on the short exact sequences that start in an
acyclic Weil sheaf. -/
theorem epi_fixedSections_map {T : ShortComplex (WeilSheaf S F R)} (hT : T.ShortExact)
    (h : IsFrobeniusAcyclic S F R T.X₁) : Epi ((fixedSections S F R).map T.g) := by
  have (m : ℕᵒᵖ) : Epi (((fixedSections S F R).map T.g).app m) := by
    have : (lisseEtaleTopology S k).WEqualsLocallyBijective (ModuleCat.{0} R) :=
      GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
    have := hT.epi_g
    refine (Sheaf.isLocallySurjective_iff_epi' _ _).1 ⟨fun {q} t ↦ ?_⟩
    let t₀ : invariants T.X₃.obj m.unop q := t
    refine (lisseEtaleTopology S k).transitive (liftSieve_mem T.g t₀.1) _ fun r e ⟨t', ht'⟩ ↦ ?_
    have h₁ : T.g.hom.app _ (T.X₂.obj.map (extendFrobenius F m.unop r 1).op t' - t') = 0 := by
      refine (map_sub (T.g.hom.app _).hom _ _).trans (sub_eq_zero.2 ?_)
      refine (congr($(T.g.hom.naturality (extendFrobenius F m.unop r 1).op) t')).trans ?_
      refine (congrArg (T.X₃.obj.map _) ht').trans (Eq.trans ?_ ht'.symm)
      rw [← ModuleCat.comp_apply, ← T.X₃.obj.map_comp, ← op_comp, extendFrobenius_comp_extendMap,
        op_comp, T.X₃.obj.map_comp, ModuleCat.comp_apply, t₀.2 1]
    have h₂ := (ShortComplex.moduleCat_exact_iff _).1 (hT.exact.map_of_mono_of_preservesKernel
      (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (r.extend F m.unop))) hT.mono_f inferInstance)
    obtain ⟨v, hv⟩ := h₂ _ h₁
    refine (lisseEtaleTopology S k).superset_covering ?_ (h m.unop r v)
    rintro r' e' ⟨x, hx⟩
    refine ⟨⟨T.X₂.obj.map (extendMap F m.unop e').op t' - T.f.hom.app _ x, ?_⟩, ?_⟩
    · rw [mem_iff, map_sub, sub_eq_sub_iff_sub_eq_sub]
      have h₃ : T.X₂.obj.map (extendMap F m.unop e').op (T.f.hom.app _ v) =
          T.f.hom.app _ (T.X₁.obj.map (extendMap F m.unop e').op v) :=
        congr($(T.f.hom.naturality (extendMap F m.unop e').op) v).symm
      have h₄ : T.f.hom.app _ (T.X₁.obj.map (extendFrobenius F m.unop r' 1).op x) =
          T.X₂.obj.map (extendFrobenius F m.unop r' 1).op (T.f.hom.app _ x) :=
        congr($(T.f.hom.naturality (extendFrobenius F m.unop r' 1).op) x)
      rw [← h₄, ← map_sub, hx, ← h₃]
      refine Eq.trans ?_ (congrArg (T.X₂.obj.map (extendMap F m.unop e').op) hv).symm
      rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← T.X₂.obj.map_comp,
        ← T.X₂.obj.map_comp, ← op_comp, ← op_comp, extendFrobenius_comp_extendMap]
    · refine Subtype.ext ?_
      change T.g.hom.app _ (T.X₂.obj.map (extendMap F m.unop e').op t' - T.f.hom.app _ x) =
        T.X₃.obj.map (extendMap F m.unop (e' ≫ e)).op t₀.1
      have h₅ : T.g.hom.app _ (T.f.hom.app _ x) = 0 :=
        congr(($(T.zero)).hom.app (op (r'.extend F m.unop)) x)
      refine (map_sub (T.g.hom.app _).hom _ _).trans ((congrArg (_ - ·) h₅).trans ?_)
      rw [sub_zero, extendMap_comp, op_comp, T.X₃.obj.map_comp, ModuleCat.comp_apply, ← ht']
      exact congr($(T.g.hom.naturality (extendMap F m.unop e').op) t')
  exact NatTrans.epi_of_epi_app _

end WebsterWilliamson.QuotientStack
