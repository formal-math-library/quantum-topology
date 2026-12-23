import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.FibreTotalisations
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeFamily
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CompositeLimits
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyRealisations
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingDetection
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# The arrows of a Morita category and their underlying objects

The underlying objects of the arrows between two algebras detect invertible maps.  The arrows have
the totalisations that the symmetric monoidal infinity-category has, and these are computed on
underlying objects.

## Main results

* `Supplements.PointedMorita.isConservative_underlyingObjects`
* `Supplements.PointedMorita.hasColimitsOfShape_op_arrowsBetween`
* `Supplements.PointedMorita.preservesColimitsOfShape_op_underlyingObjects`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat
open SSet (opFunctor)

noncomputable section

namespace Supplements

/-- The shapes `([1], …, [1], [k])` are short for `k ≤ 1`. -/
theorem lastShape_len_le {n k : ℕ} (hk : k ≤ 1) (i : Fin n) :
    ((lastShape n).obj ⦋k⦌ i).len ≤ 1 := by
  have key (G : SimplexCategory ⥤ SimplexCategory)
      (hG : G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌) : (G.obj ⦋k⦌).len ≤ 1 := by
    obtain rfl | rfl := hG
    · exact hk
    · exact le_rfl
  exact key _ (lastShape_comp_eval i)

section Opposites

variable {K A B A' B' C : SSet.{u}}

/-- Maps that agree up to isomorphisms keep the same limits. -/
theorem preservesColimitsOfShape_op_of_iso (e : A ≅ A') (e' : B ≅ B') {f : A ⟶ B} {g : A' ⟶ B'}
    (h : f ≫ e'.hom = e.hom ≫ g) (hg : PreservesColimitsOfShape K (opFunctor.map g)) :
    PreservesColimitsOfShape K (opFunctor.map f) := by
  have := hg.iso_comp_iso (opFunctor.mapIso e) (opFunctor.mapIso e').symm
  rw [Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv, ← Functor.map_comp, ← Functor.map_comp,
    ← Category.assoc, ← h, Category.assoc, e'.hom_inv_id, Category.comp_id] at this
  exact this

/-- A map to a product keeps the limits that both of its components keep. -/
theorem preservesColimitsOfShape_op_lift {f : A ⟶ B} {g : A ⟶ C}
    (hf : PreservesColimitsOfShape K (opFunctor.map f))
    (hg : PreservesColimitsOfShape K (opFunctor.map g)) :
    PreservesColimitsOfShape K (opFunctor.map (lift f g)) := by
  have := (PreservesColimitsOfShape.lift hf hg).iso_comp_iso (Iso.refl _) (asIso (opTensor B C))
  rwa [Iso.refl_hom, Category.id_comp, asIso_hom, lift_opTensor] at this

end Opposites

section Algebras

variable {n : ℕ} {C L : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- **Limits of composite algebras are computed on underlying objects.** -/
theorem preservesColimitsOfShape_op_underlyingObjects (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hlim : HasUnderlyingLimits L p) :
    PreservesColimitsOfShape L.op (opFunctor.map (underlyingObjects p)) := by
  have := hp.isCoCartesianFibration.1
  have : SSet.Quasicategory (NDelta.{u} n) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory
      (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋1⦌) : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : SSet.Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  have : SSet.Quasicategory (opFunctor.obj
      (∏ᶜ fun _ : CrossingLetter.{u} n => (deltaUnderlying n p : SSet.{u}))) :=
    SSet.JoyalHorn.quasicategory_op
  refine preservesColimitsOfShape_of_exists _ (exists_isColimitCocone_op fun d => ?_)
  obtain ⟨h, x, h₁, h₀, hh, hk⟩ :=
    exists_isFinalCone_composites hp hgood (lastShape_len_le le_rfl) hlim d
  refine ⟨h, x, h₁, h₀, hh, ComplementaryLemmas.CochainAlgebras.isFinalCone_of_pi fun c => ?_⟩
  have e : underlyingObjects p ≫ Pi.π _ c =
      compositeValue p _ (ComparisonTheorems.CompositeAlgebra.corollaVertex c.1).1 := Pi.lift_π _ _
  have e' := congrArg (fun φ => φ.app _ x) e
  rw [Category.assoc, e]
  exact e' ▸ hk _

end Algebras

namespace PointedMorita

variable {K V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)

include h in
/-- The underlying objects lie in an infinity-category. -/
theorem quasicategory_underlyingObjects : SSet.Quasicategory
    (∏ᶜ fun _ : CrossingLetter.{u} n =>
      (deltaUnderlying n (deltaPower.proj q n (1 : ℕ)) : SSet.{u})) := by
  have := innerFibration_deltaPower_proj (n := n) h.isSymmetricMonoidal (1 : ℕ)
  have : SSet.Quasicategory (deltaUnderlying n (deltaPower.proj q n (1 : ℕ)) : SSet.{u}) :=
    quasicategory_fibre _ _
  infer_instance

/-- **Underlying objects detect invertible maps** of arrows with given ends. -/
theorem isConservative_underlyingObjects (a b : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋0⦌) :
    IsConservative ((arrowsBetween (lastFamily (P.plain.obj (1 : ℕ))) a b).ι ≫
      P.underlyingObjects h hn) := by
  intro x y e he
  have hΦ := P.isSegalFamily h hn
  have : SSet.InnerFibration (segalFamilyEnds (lastFamily (P.plain.obj (1 : ℕ)))) :=
    hΦ.isIsofibration_ends.2.2.1
  have hp := (hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts n).1
  have hab := eq_σ_of_mem_fibre e.edge.2
  let f := e.map (arrowsBetween (lastFamily (P.plain.obj (1 : ℕ))) a b).ι
  refine isInvertibleEdge_subcomplex (segalFamilyEnds _) _ e hab
    (fun z hz _ => (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, hz.symm⟩) ?_
  have key : IsInvertibleEdge (f.map ((P.familyIso h hn).hom.app (op ⦋1⦌))) := by
    refine isInvertibleEdge_of_underlyingObjects hp
      ((exists_predStable_deltaPower h.isSymmetricMonoidal hn
        h.hasGoodRelativeTensorProducts).1 (1 : ℕ)) _ (fun i => ?_) he
    obtain ⟨c, hc⟩ : ∃ c, ((lastFamily (P.plain.obj (1 : ℕ))).δ i).app _ f.edge =
        (lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌).σ 0 c := by
      fin_cases i
      · exact ⟨b, congrArg Prod.snd hab⟩
      · exact ⟨a, congrArg Prod.fst hab⟩
    refine isInvertibleEdge_of_edge_eq
      (f := SSet.Edge.id (((P.familyIso h hn).hom.app (op ⦋0⦌)).app _ c)) ?_ (isInvertibleEdge_id _)
    refine (SSet.σ_naturality_apply ((P.familyIso h hn).hom.app (op ⦋0⦌)) 0 c).symm.trans ?_
    rw [← hc]
    exact congrArg (fun φ => φ.app _ f.edge)
      ((P.familyIso h hn).hom.naturality (SimplexCategory.δ i).op)
  exact isInvertibleEdge_of_edge_eq
    (f := (f.map ((P.familyIso h hn).hom.app (op ⦋1⦌))).map ((P.familyIso h hn).inv.app (op ⦋1⦌)))
    (congrArg (fun φ => φ.app _ f.edge) ((P.familyIso h hn).hom_inv_id_app (op ⦋1⦌))) (key.map _)

include h hn

/-- The levels of the simplicial infinity-category of a Morita category have totalisations. -/
theorem hasColimitsOfShape_op_level
    (hV : HasColimitsOfShape K (opFunctor.obj (underlying q : SSet.{u}))) {k : ℕ} (hk : k ≤ 1) :
    HasColimitsOfShape K (opFunctor.obj (lastFamily (P.plain.obj (1 : ℕ)) _⦋k⦌)) := by
  obtain ⟨L, rfl⟩ : ∃ L : SSet.{u}, K = L.op := ⟨K.op, (SSet.LeftExactCone.op_op K).symm⟩
  have hp := hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts n
  exact (hasColimitsOfShape_op_composites hp.1 hp.2
    (hasUnderlyingLimits_deltaPower_one h.isSymmetricMonoidal hV) (lastShape_len_le hk)).of_iso
      (opFunctor.mapIso ((P.familyIso h hn).app (op ⦋k⦌)).symm)

/-- The ends keep totalisations. -/
theorem preservesColimitsOfShape_op_ends
    (hV : HasColimitsOfShape K (opFunctor.obj (underlying q : SSet.{u}))) :
    PreservesColimitsOfShape K (opFunctor.map (segalFamilyEnds
      (lastFamily (P.plain.obj (1 : ℕ))))) := by
  obtain ⟨L, rfl⟩ : ∃ L : SSet.{u}, K = L.op := ⟨K.op, (SSet.LeftExactCone.op_op K).symm⟩
  have hp := hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts n
  have key (i : Fin 2) : PreservesColimitsOfShape L.op
      (opFunctor.map ((lastFamily (P.plain.obj (1 : ℕ))).δ i)) :=
    preservesColimitsOfShape_op_of_iso ((P.familyIso h hn).app (op ⦋1⦌))
      ((P.familyIso h hn).app (op ⦋0⦌))
      ((P.familyIso h hn).hom.naturality (SimplexCategory.δ i).op)
      (preservesColimitsOfShape_op_restrAlg hp.1 hp.2
        (hasUnderlyingLimits_deltaPower_one h.isSymmetricMonoidal hV)
        ((exists_predStable_deltaPower h.isSymmetricMonoidal hn
          h.hasGoodRelativeTensorProducts).1 (1 : ℕ)) (lastShape_len_le le_rfl)
        ((lastShape n).map (SimplexCategory.δ i)))
  exact preservesColimitsOfShape_op_lift (key 1) (key 0)

/-- **The arrows between two algebras have totalisations.** -/
theorem hasColimitsOfShape_op_arrowsBetween (hK : IsSifted K)
    (hV : HasColimitsOfShape K (opFunctor.obj (underlying q : SSet.{u})))
    (a b : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋0⦌) : HasColimitsOfShape K
      (opFunctor.obj (arrowsBetween (lastFamily (P.plain.obj (1 : ℕ))) a b : SSet.{u})) :=
  hasColimitsOfShape_op_fibre (P.isSegalFamily h hn).isIsofibration_ends hK
    (P.hasColimitsOfShape_op_level h hn hV le_rfl) (P.preservesColimitsOfShape_op_ends h hn hV) _

/-- **Totalisations of arrows are computed on underlying objects.** -/
theorem preservesColimitsOfShape_op_underlyingObjects (hK : IsSifted K)
    (hV : HasColimitsOfShape K (opFunctor.obj (underlying q : SSet.{u})))
    (a b : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋0⦌) : PreservesColimitsOfShape K
      (opFunctor.map ((arrowsBetween (lastFamily (P.plain.obj (1 : ℕ))) a b).ι ≫
        P.underlyingObjects h hn)) := by
  have h₁ := preservesColimitsOfShape_op_fibre_ι (P.isSegalFamily h hn).isIsofibration_ends hK
    (P.hasColimitsOfShape_op_level h hn hV le_rfl) (P.preservesColimitsOfShape_op_ends h hn hV)
    ((a, b) : (lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ ⊗
      lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ : SSet.{u}) _⦋0⦌)
  have h₂ : PreservesColimitsOfShape K (opFunctor.map (P.underlyingObjects h hn)) := by
    obtain ⟨L, rfl⟩ : ∃ L : SSet.{u}, K = L.op := ⟨K.op, (SSet.LeftExactCone.op_op K).symm⟩
    have hp := hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
      h.hasGoodRelativeTensorProducts n
    exact preservesColimitsOfShape_op_of_iso ((P.familyIso h hn).app (op ⦋1⦌)) (Iso.refl _)
      (Category.comp_id _) (Supplements.preservesColimitsOfShape_op_underlyingObjects hp.1 hp.2
        (hasUnderlyingLimits_deltaPower_one h.isSymmetricMonoidal hV))
  intro c x hc
  rw [Functor.map_comp, ← Category.assoc]
  exact h₂ _ _ (h₁ _ _ hc)

end PointedMorita

end Supplements

end
