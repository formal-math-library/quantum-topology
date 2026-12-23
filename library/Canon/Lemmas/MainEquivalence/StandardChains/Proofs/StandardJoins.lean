import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PointSheaves
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.CarriedJoins
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.ImageRanges
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport

/-!
# Joins of half-twisted sheaves at standard chains

A chain with roots is standard if it is glued by a cocharacter `κ` at the equations of the labels of
its steps, one for each; the labels may meet.  Let half-twisted sheaves be joined over the labels,
and let the chains at which their crystals do not vanish have poles of order at most `κ`.  At chains
that are standard at all points over algebraically closed fields the crystal of the join is the
product of those of the sheaves.

## Main results

* `MainEquivalence.IsStandard`: chains glued by a cocharacter.
* `MainEquivalence.pullbackClass_elementsProj_of_isStandard`: near the chain.
* `MainEquivalence.pullbackClass_pointsTo_of_isStandard`: at the chain.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke
open LanglandsTheory hiding hoPullback
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsPrestack elementsProj)
open FactorisationOperation hiding identity

namespace MainEquivalence

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}}

/-- Chains with roots are pulled back along maps of algebras. -/
theorem exists_chain_over (w : (localFibre hL ρ).obj) {A : CommAlgCat.{u} k}
    (g : w.1.chain.algebra ⟶ A) : ∃ (v : (localFibre hL ρ).obj) (n : w ⟶ v)
      (e : v.1.chain.algebra = A), (RootedChainPoint.Hom.chain n.1).map ≫ eqToHom e = g := by
  obtain ⟨v, n, hn⟩ := (localFibre hL ρ).exists_lift w g
  exact ⟨v, n, @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hn,
    ((@IsHomLift.fac _ _ _ _ _ _ _ _ _ _ _ hn).trans (Category.id_comp _)).symm⟩

/-- Maps of images come from maps of chains when they do so after the chain is pulled back to the
algebra of the target. -/
theorem mem_range_chainImage_of_forall {o : ρ ⟶ σ} {w y : (localFibre hL ρ).obj}
    (h : ∀ {v : (localFibre hL ρ).obj} (_ : w ⟶ v), v.1.chain.algebra = y.1.chain.algebra →
      ∀ t : (chainMaps hL ((localTransport hL o).obj v)).obj ((localTransport hL o).obj y),
        t ∈ Set.range ((chainImage hL o v).app y))
    (t : (chainMaps hL ((localTransport hL o).obj w)).obj ((localTransport hL o).obj y)) :
    t ∈ Set.range ((chainImage hL o w).app y) := by
  let q (y : (localFibre hL ρ).obj) := RootedChainPoint.Hom.chain (toImage hL o y)
  have hq (y : (localFibre hL ρ).obj) : IsIso (q y).map := isIso_map_toImage hL o y
  obtain ⟨v, n, hv, hn⟩ := exists_chain_over hL w ((q w).map ≫ t.1.map ≫ inv (q y).map)
  have hc := toImage_naturality hL o n
  let n' := RootedChainPoint.Hom.chain ((localTransport hL o).map n).1
  have h₂ : (q w).map ≫ n'.map = (RootedChainPoint.Hom.chain n.1).map ≫ (q v).map :=
    congrArg ChainPoint.Hom.map hc
  obtain ⟨t', ⟨h₁, -, h₃⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor n' t.1
    (eqToHom (((localTransport hL o).obj v).2.trans ((localTransport hL o).obj y).2.symm))
    (inv (q v).map ≫ eqToHom hv ≫ (q y).map)
    ((congrArg (· ≫ _) (fiber_map_fst (RootedChainPoint.toBase k H X)
      ((localTransport hL o).map n))).trans ((eqToHom_trans _ _).trans t.2.symm)) (by
        rw [← cancel_epi (q w).map, ← Category.assoc, h₂, Category.assoc, IsIso.hom_inv_id_assoc,
          ← Category.assoc, hn, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  obtain ⟨χ, hχ⟩ := h n hv ⟨t', h₁⟩
  have h₄ := comp_chainImage hL o χ
  rw [hχ] at h₄
  refine mem_range_chainImage hL (χ := ChainPoint.Hom.comp (RootedChainPoint.Hom.chain n.1) χ.1)
    ((congrArg₂ (· ≫ ·) (fiber_map_fst (RootedChainPoint.toBase k H X) n) χ.2).trans
      (eqToHom_trans _ _)) ?_
  rw [← h₃]
  have ha {A B C D : ChainPoint.{u, u + 1} X (hopfGroup k H)} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) :=
    Category.assoc a b c
  exact (ha _ _ _).trans ((congrArg (RootedChainPoint.Hom.chain n.1 ≫ ·) h₄.symm).trans
    ((ha _ _ _).symm.trans ((congrArg (· ≫ t') hc.symm).trans (ha _ _ _))))

variable [IsAlgClosed k] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A chain with roots is **standard** of type `κ` if a chain glued by `κ` at the equations of the
labels of its steps maps to it over the identity of the operation. -/
def IsStandard (T : HopfAlgebra.BorelTorus k H Λ) (κ : Λ →+ ℤ)
    (e : Fin ρ.src.index.card → Label ρ → ℤ) (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)
    (w : (localFibre hL ρ).obj) : Prop :=
  ∃ (R : CommAlgCat.{u} k) (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x) (z : LabelFunctions hx)
    (m : ChainPoint.Hom ((z.units e he).chain T κ) w.1.chain), m.operation = eqToHom w.2.symm ∧
      ∀ i (n : ChainNode ρ), n.support = {i} → n.punctured = ∅ →
        graphsFunctionsIdeal (n.disc x) = Ideal.span {z.fn i n}

variable {hL} {T : HopfAlgebra.BorelTorus k H Λ} {κ : Λ →+ ℤ}
  {e : Fin ρ.src.index.card → Label ρ → ℤ} {he : ∀ a j, e a j ≠ 0 → Reaches ρ a j}

/-- Standard chains pull back to standard ones. -/
theorem IsStandard.of_hom {w v : (localFibre hL ρ).obj} (h : IsStandard hL T κ e he w) (n : w ⟶ v) :
    IsStandard hL T κ e he v := by
  obtain ⟨R, x, hx, z, m, hm, hz⟩ := h
  exact ⟨R, x, hx, z, ChainPoint.Hom.comp m (RootedChainPoint.Hom.chain n.1),
    (congrArg₂ (· ≫ ·) hm (fiber_map_fst (RootedChainPoint.toBase k H X) n)).trans
      (eqToHom_trans _ _), hz⟩

end Chains

section Joins

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- Classes at a chain are read off near it. -/
theorem pullbackClass_pointsTo_comp {ρ : FactorisationOperation.{u + 1}} {V : ClassicalPrestack k}
    (w : (localFibre hL ρ).obj) (F : (localFibre hL ρ).toBasedCategory ⥤ᵇ V.toBasedCategory)
    (c : SheafClasses V.deRham) : pullbackClass (deRhamMap ((pointsTo w).comp F)) c =
      pullbackClass (deRhamMap (pointsTo (Z := elementsPrestack _ (chainMaps hL w))
        ⟨w, chainMapId hL w⟩))
          (pullbackClass (deRhamMap ((elementsProj _ (chainMaps hL w)).comp F)) c) := by
  obtain ⟨α⟩ := SatakeTheory.MainEquivalence.nonempty_pointsTo_comp_natTrans
    (elementsProj _ (chainMaps hL w)) (a := ⟨w, chainMapId hL w⟩) (pointsTo w)
    (m := pointLiftHom w ⟨_, 𝟙 _⟩) ((localFibre hL ρ).exists_lift w (𝟙 _)).choose_spec.choose_spec
  have h := DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) (pullbackClass (deRhamMap F) c)
  rw [Hecke.deRhamMap_comp, ← Prestack.pullbackClass_pullbackClass] at h
  rw [Hecke.deRhamMap_comp, Hecke.deRhamMap_comp, ← Prestack.pullbackClass_pullbackClass,
    ← Prestack.pullbackClass_pullbackClass]
  exact h.symm

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {κ : Λ →+ ℤ}
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
  (hc : (Z.colour c).isHecke = true)
  {j : Fin Y.index.card → Label ⟨Y, Z, f, c⟩}
  (hj : ∀ a ∈ heckeInputs ⟨Y, Z, f, c⟩, ∀ i, Reaches ⟨Y, Z, f, c⟩ a i → i = j a)
  {e : Fin Y.index.card → Label ⟨Y, Z, f, c⟩ → ℤ}
  {he : ∀ a j, e a j ≠ 0 → Reaches ⟨Y, Z, f, c⟩ a j} {x y : TwistedHo k H X} {θ : x ⟶ y}
  (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
  (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z)
  {w : (localFibre hL ⟨Y, Z, f, c⟩).obj} (hw : Algebra.FiniteType k w.1.chain.algebra)
  (hw' : _root_.IsReduced w.1.chain.algebra)
  (hst : ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    {v : (localFibre hL ⟨Y, Z, f, c⟩).obj} (_ : w ⟶ v), (v.1.chain.algebra ≅ CommAlgCat.of k K) →
      IsStandard hL T κ e he v)
  (hV : ∀ (a) {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    {v : (localFibre hL (colourIdentity Y a)).obj}, (v.1.chain.algebra ≅ CommAlgCat.of k K) →
      ¬ VanishesAt (pullbackClass (chainsIso hL (colourIdentity Y a)).hom
        (crystalClass hL hx a)) v → HasSmallPoles T κ v.1.chain)

open Classical in
include hH hc hj hθ hw hw' hst hV in
/-- **Joins of half-twisted sheaves near a standard chain** are products, also where labels
meet. -/
theorem pullbackClass_elementsProj_of_isStandard
    (he' : ∀ a ∈ heckeInputs ⟨Y, Z, f, c⟩, ∀ i, e a i = if i = j a then 1 else 0) :
    pullbackClass (deRhamMap ((elementsProj _ (chainMaps hL w)).comp
        (localTransport hL (toOutputIdentity c f))))
        (pullbackClass (chainsIso hL (colourIdentity Z c)).hom (crystalClass hL hy c)) =
      ∏ a, pullbackClass (deRhamMap ((elementsProj _ (chainMaps hL w)).comp
          (localTransport hL (toInputIdentity (h a)))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)) := by
  refine pullbackClass_elementsProj_crystalClass hL hH h hθ hx hy hw hw' ?_
  intro K _ _ _ v hv hv' t
  refine mem_range_chainImage_of_forall hL (fun {v'} n hn t => ?_) t
  obtain ⟨R, p, hp, z, m, hm, hz⟩ := hst n (eqToIso hn ≪≫ hv)
  exact mem_range_chainImage_of_units hH hL hc hj z hz e he he' m hm hv
    (fun a => by
      have := isIso_map_toImage hL (toInputPart a) v
      exact hV a.1 ((asIso (RootedChainPoint.Hom.chain (toImage hL (toInputPart a) v)).map).symm ≪≫
        hv) (hv' a.1)) t

open Classical in
include hH hc hj hθ hw hw' hst hV in
/-- **Joins of half-twisted sheaves at a standard chain** are products, also where labels meet. -/
theorem pullbackClass_pointsTo_of_isStandard
    (he' : ∀ a ∈ heckeInputs ⟨Y, Z, f, c⟩, ∀ i, e a i = if i = j a then 1 else 0) :
    pullbackClass (deRhamMap ((pointsTo w).comp (localTransport hL (toOutputIdentity c f))))
        (pullbackClass (chainsIso hL (colourIdentity Z c)).hom (crystalClass hL hy c)) =
      ∏ a, pullbackClass (deRhamMap ((pointsTo w).comp
          (localTransport hL (toInputIdentity (h a)))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)) := by
  rw [pullbackClass_pointsTo_comp,
    pullbackClass_elementsProj_of_isStandard hL hH h hc hj hθ hx hy hw hw' hst hV he', map_prod]
  exact Finset.prod_congr rfl fun a _ => (pullbackClass_pointsTo_comp hL w _ _).symm

end Joins

end MainEquivalence

end
