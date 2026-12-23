import Canon.Lemmas.MainEquivalence.MovingDivisors.ModificationPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledPairs

/-!
# Pairs of bundles over a base as chains

Let a part of the product of a curve with an affine scheme `S` be the complement of the graphs of
labelled points.  The pairs of bundles with square roots over `S`-algebras that agree on the part
are the chains of one step over `S`.

## Main definitions

* `SatakeTheory.MainEquivalence.labelledPairsOver`: the chain over `S` of a pair.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_labelledPairsOver`
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

/-- A square with inverses of isomorphisms. -/
theorem comp_eq_of_inverses {C : Type*} [Category* C] {a b a' b' : C} {t : a ⟶ b} {s : b ⟶ a}
    {t' : a' ⟶ b'} {s' : b' ⟶ a'} [IsIso t'] {q : a ⟶ a'} {n : b ⟶ b'} (h : t ≫ s = 𝟙 a)
    (h' : t' ≫ s' = 𝟙 a') (w : n ≫ s' = s ≫ q) : q ≫ t' = t ≫ n := by
  have h₁ : s' = inv t' := (IsIso.inv_eq_of_hom_inv_id h').symm
  rw [h₁] at w
  rw [← IsIso.eq_comp_inv, Category.assoc, w, reassoc_of% h]

/-- Every root at the image of a point is that of a root there. -/
theorem exists_root_image {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k} {L : StackLine Z}
    {M : StackLine Y} (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (e : StackLine.Iso M (L.pullback F)) (P : SquareRootPoint L) (y : Y.obj)
    (ν : P.point ⟶ F.obj y) : ∃ (N : ModuleCat.{u} (Y.p.obj y))
      (h : Module.Invertible (Y.p.obj y) N) (q : N →ₗ[Y.p.obj y] N →ₗ[Y.p.obj y] M.module y)
      (hq : Function.Surjective (TensorProduct.lift q))
      (m : P ⟶ SquareRootPoint.image F e ⟨y, N, h, q, hq⟩), m.point = ν := by
  obtain ⟨⟨_, N, h, q, hq⟩, rfl, m, hm⟩ := exists_hom_image F e P y ν
  exact ⟨N, h, q, hq, m, (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (F.map_id _).symm).trans hm)⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
variable {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op S) ⟶ X)}

/-- The map of pairs to the base. -/
abbrev pairsToBase : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory :=
  (fiberProductFst _ _).comp ((squareRootGerbeProj _).comp (fiberProductSnd _ _))

/-- Pairs that agree on a part, as chains of one step over the base. -/
def labelledPairsOver (d : graphsComplement (fun i => z (l i)) ⟶ U)
    (hd : d ≫ lift v p = graphsComplementι fun i => z (l i)) :
    (rootedPairsOff L p v).toBasedCategory ⥤ᵇ
      (fiberProduct (fiberProductSnd (rootedModificationPoints L) (stepTuple X l))
        (pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => z i.down)).toBasedCategory :=
  pairLift (labelledPairs L d hd) (pairsToBase L) (𝟙 _)

omit [IsSmoothProjectiveCurve X.hom] in
/-- Maps of roots over a base are determined by the maps of roots. -/
theorem rootOver_map_injective {P Q : SquareRootPoint (lineOver L S)} {φ ψ : P ⟶ Q}
    (h : (rootOver L).map φ = (rootOver L).map ψ) : φ = ψ := by
  have h₁ := congrArg SquareRootPoint.Hom.point h
  have h₂ := congrArg SquareRootPoint.Hom.root h
  have h₃ (m : P ⟶ Q) : (FiberProductPoint.Hom.snd m.point).val =
      (FiberProductPoint.iso P.point).inv ≫ BunPoint.Hom.map (FiberProductPoint.Hom.fst m.point) ≫
        (FiberProductPoint.iso Q.point).hom :=
    ((Iso.inv_comp_eq _).2 (FiberProductPoint.Hom.w m.point)).symm
  refine SquareRootPoint.Hom.ext (FiberProductPoint.Hom.ext h₁ (CategoryOfElements.ext _ _ _ ?_)) h₂
  refine (h₃ φ).trans (Eq.trans ?_ (h₃ ψ).symm)
  exact congrArg (fun m => (FiberProductPoint.iso P.point).inv ≫ BunPoint.Hom.map m ≫
    (FiberProductPoint.iso Q.point).hom) h₁

/-- Maps of pairs are determined by those of chains. -/
theorem labelledPairsOver_map_injective (d : graphsComplement (fun i => z (l i)) ⟶ U)
    (hd : d ≫ lift v p = graphsComplementι fun i => z (l i)) {y y' : (rootedPairsOff L p v).obj}
    {φ ψ : y ⟶ y'} (h : (labelledPairsOver L d hd).map φ = (labelledPairsOver L d hd).map ψ) :
    φ = ψ := by
  have h₁ := congrArg FiberProductPoint.Hom.fst (congrArg FiberProductPoint.Hom.fst h)
  have h₂ := congrArg FiberProductPoint.Hom.snd h₁
  have h₃ := congrArg FiberProductPoint.Hom.snd (congrArg FiberProductPoint.Hom.fst h₁)
  exact FiberProductPoint.Hom.ext (rootOver_map_injective L h₂) (rootOver_map_injective L h₃)

omit [IsSmoothProjectiveCurve X.hom] in
/-- A map of roots comes from a map over the base if its map of algebras does. -/
theorem exists_rootOver_map_eq {P Q : SquareRootPoint (lineOver L S)}
    (γ : (rootOver L).obj P ⟶ (rootOver L).obj Q)
    (h : (P.point.snd.2 ≫ P.point.iso.inv) ≫ BunPoint.Hom.map (SquareRootPoint.Hom.point γ) =
      Q.point.snd.2 ≫ Q.point.iso.inv) : ∃ m, (rootOver L).map m = γ := by
  let g : P.point ⟶ Q.point := ⟨γ.point, ⟨P.point.iso.inv ≫ BunPoint.Hom.map γ.point ≫
    Q.point.iso.hom, by
      refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Q.point.iso.hom) h).trans ?_))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))⟩, (Iso.hom_inv_id_assoc _ _).symm⟩
  obtain ⟨m, -, hm⟩ := exists_imageMap (fiberProductFst _ _) (StackLine.Iso.refl _) g γ rfl
  exact ⟨m, hm⟩

/-- Maps of chains over the base come from maps of pairs. -/
theorem exists_labelledPairsOver_map_eq (e : graphsComplement (fun i => z (l i)) ≅ U)
    (he : e.hom ≫ lift v p = graphsComplementι fun i => z (l i)) {y y' : (rootedPairsOff L p v).obj}
    (μ : (labelledPairsOver L e.hom he).obj y ⟶ (labelledPairsOver L e.hom he).obj y') :
    ∃ φ, (labelledPairsOver L e.hom he).map φ = μ := by
  obtain ⟨⟨⟨⟨μ, δ, w₁⟩, γ, w₀⟩, τ, w₂⟩, β, w₃⟩ := μ
  let m : PartialBundle.restriction (p := p) v y.snd.point.fst _ ⟶
    PartialBundle.restriction v y.fst.point.fst _ := ((forgetRoots L p v).obj y).iso.inv
  let m' : PartialBundle.restriction (p := p) v y'.snd.point.fst _ ⟶
    PartialBundle.restriction v y'.fst.point.fst _ := ((forgetRoots L p v).obj y').iso.inv
  change heckePointOfPart e.hom he m ⟶ heckePointOfPart e.hom he m' at μ
  change (rootOver L).obj y.fst ⟶ (rootOver L).obj y'.fst at γ
  change (rootOver L).obj y.snd ⟶ (rootOver L).obj y'.snd at δ
  change y.fst.point.snd ⟶ y'.fst.point.snd at β
  have h₁ : (heckeSource X (hopfGroup k H) ι).map μ = γ.point :=
    (Category.comp_id _).symm.trans (w₀.trans (Category.id_comp _))
  have := isIso_toModified e.hom he m'
  have h₂ := comp_eq_of_inverses (toModified_comp_app e.hom he ((forgetRoots L p v).obj y))
    (toModified_comp_app e.hom he ((forgetRoots L p v).obj y')) w₁
  have hτ : (pointsOver _).map β = τ :=
    (Category.id_comp _).symm.trans (w₃.symm.trans (Category.comp_id _))
  have hβ : BunPoint.Hom.map γ.point ≫ y'.fst.point.iso.hom = y.fst.point.iso.hom ≫ β.val :=
    (congrArg (fun w => BunPoint.Hom.map w ≫ y'.fst.point.iso.hom) h₁.symm).trans
      ((congrArg Subtype.val w₂).trans
        (congrArg (fun w => y.fst.point.iso.hom ≫ Subtype.val w) hτ.symm))
  have ha : (y.fst.point.snd.2 ≫ y.fst.point.iso.inv) ≫ BunPoint.Hom.map γ.point =
      y'.fst.point.snd.2 ≫ y'.fst.point.iso.inv := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2
      (((Iso.eq_comp_inv _).2 hβ).trans (Category.assoc _ _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) β.2)
  have hb := comp_map_of_square m m' γ.point ha δ.point ((congrArg BunPoint.Hom.map h₂).trans
    (congrArg (fun w => m.map ≫ BunPoint.Hom.map w) h₁))
  obtain ⟨m₁, rfl⟩ := exists_rootOver_map_eq L γ ha
  obtain ⟨m₂, rfl⟩ := exists_rootOver_map_eq L δ hb
  obtain ⟨h, rfl⟩ := exists_heckeMapOfPart_eq e.hom he m m' m₁.point.fst ha m₂.point.fst hb μ h₁ h₂
  obtain rfl : m₁.point.snd = β := CategoryOfElements.ext _ _ _
    ((cancel_epi y.fst.point.iso.hom).1 (m₁.point.w.symm.trans hβ))
  exact ⟨⟨m₁, m₂, (Iso.inv_comp_eq ((forgetRoots L p v).obj y).iso).1
    ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq ((forgetRoots L p v).obj y').iso).1 h).symm)⟩,
    FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext rfl hτ) rfl⟩

/-- Chains over the base come from pairs. -/
theorem reachesPoints_labelledPairsOver (e : graphsComplement (fun i => z (l i)) ≅ U)
    (he : e.hom ≫ lift v p = graphsComplementι fun i => z (l i)) :
    LanglandsTheory.BunPicard.ReachesPoints (labelledPairsOver L e.hom he) :=
  reachesPoints_of_exists_hom fun w => by
    obtain ⟨⟨⟨⟨D, δ, i₁, h₁⟩, γ, i₀, h₀⟩, ⟨R', x⟩, j, hj⟩, ⟨R'', f⟩, i, hi⟩ := w
    obtain ⟨R, y, P, Q, η⟩ := D
    have hR : R' = R := FiberProductPoint.base_eq
      (F := rootedModificationPoints L) (G := stepTuple X l) ⟨_, ⟨R', x⟩, j, hj⟩
    subst hR
    have hR : R'' = R' := FiberProductPoint.base_eq
      (F := fiberProductSnd (rootedModificationPoints L) (stepTuple X l))
      (G := pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => z i.down) ⟨_, ⟨R'', f⟩, i, hi⟩
    subst hR
    obtain ⟨hv, hy⟩ : j.hom.val = 𝟙 R'' ∧ y = fun i => x ⟨l i⟩ := eq_of_isHomLift_id _ hj
    subst hy
    obtain ⟨hv', hx⟩ : i.hom.val = 𝟙 R'' ∧ x = fun i => (algSpec (.of k)).map f.op ≫ z i.down :=
      eq_of_isHomLift_id _ hi
    subst hx
    change (⟨R'', P⟩ : BunPoint X (hopfGroup k H)) ≅ (γ : SquareRootPoint L).point at i₀
    change (⟨R'', Q⟩ : BunPoint X (hopfGroup k H)) ≅ (δ : SquareRootPoint L).point at i₁
    obtain ⟨m, μ, hm, hμ, hμ'⟩ := exists_hom_heckePointOfPart e.hom he f η
    let b₁ : ((bunStack X (hopfGroup k H)).prod (affineBase S)).obj :=
      ⟨⟨R'', P⟩, ⟨R'', f⟩, Iso.refl _, IsHomLift.id rfl⟩
    let b₂ : ((bunStack X (hopfGroup k H)).prod (affineBase S)).obj :=
      ⟨⟨R'', Q⟩, ⟨R'', f⟩, Iso.refl _, IsHomLift.id rfl⟩
    obtain ⟨N₁, k₁, s₁, t₁, m₁, hm₁⟩ := exists_root_image (fiberProductFst _ _)
      (StackLine.Iso.refl (lineOver L S)) γ b₁ i₀.inv
    obtain ⟨N₂, k₂, s₂, t₂, m₂, hm₂⟩ := exists_root_image (fiberProductFst _ _)
      (StackLine.Iso.refl (lineOver L S)) δ b₂ i₁.inv
    have hm' : (partialBundles p (hopfGroup k H)).p.IsHomLift (𝟙 R'') m :=
      IsHomLift.of_fac' _ _ _ rfl rfl (hm.trans (by simp; rfl))
    have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id (partialBundles p (hopfGroup k H)) m
      (R := R'')
    let y : (rootedPairsOff L p v).obj := ⟨⟨b₁, N₁, k₁, s₁, t₁⟩, ⟨b₂, N₂, k₂, s₂, t₂⟩,
      (asIso m).symm, IsHomLift.lift_id_inv_isIso (partialBundles p (hopfGroup k H)).p R'' m⟩
    have hy : m = ((forgetRoots L p v).obj y).iso.inv :=
      ((Iso.inv_comp_eq _).2 (IsIso.inv_hom_id m).symm).symm.trans (Category.comp_id _)
    have key : ∀ n, m = n → ∃ μ : (⟨R'', _, P, Q, η⟩ : HeckePoint X (hopfGroup k H) ι) ⟶
        heckePointOfPart e.hom he n, (heckeSource X (hopfGroup k H) ι).map μ =
          𝟙 (⟨R'', P⟩ : BunPoint X (hopfGroup k H)) ∧
        (heckeModified X (hopfGroup k H) ι).map μ = toModified e.hom he n := by
      rintro _ rfl
      exact ⟨μ, hμ, hμ'⟩
    obtain ⟨μ, hμ, hμ'⟩ := key _ hy
    refine ⟨y, ⟨⟨⟨⟨μ, m₂, ?_⟩, m₁, ?_⟩, 𝟙 _, ?_⟩, 𝟙 _, ?_⟩, ?_⟩
    · exact (congrArg (· ≫ _) hμ').trans ((toModified_comp_app e.hom he _).trans
        (i₁.hom_inv_id.symm.trans (congrArg (i₁.hom ≫ ·) hm₂.symm)))
    · exact (Category.comp_id _).trans (hμ.trans
        (i₀.hom_inv_id.symm.trans (congrArg (i₀.hom ≫ ·) hm₁.symm)))
    · exact CategoryOfElements.ext _ _ _ ((congrArg (· ≫ 𝟙 R'')
        (congrArg BunPoint.Hom.map hμ)).trans (congrArg (· ≫ 𝟙 R'') hv.symm))
    · exact CategoryOfElements.ext _ _ _ (congrArg (· ≫ 𝟙 R'') hv'.symm)
    · exact IsHomLift.of_fac' _ _ _ rfl rfl ((congrArg BunPoint.Hom.map hμ).trans (by simp; rfl))

/-- **Pairs over a base are the chains over it.** -/
theorem isPointEquivalence_labelledPairsOver (e : graphsComplement (fun i => z (l i)) ≅ U)
    (he : e.hom ≫ lift v p = graphsComplementι fun i => z (l i)) :
    IsPointEquivalence (labelledPairsOver L e.hom he) :=
  ⟨fun _ _ => ⟨fun _ _ h => labelledPairsOver_map_injective L e.hom he h,
    exists_labelledPairsOver_map_eq L e he⟩, reachesPoints_labelledPairsOver L e he⟩

end SatakeTheory.MainEquivalence

end
