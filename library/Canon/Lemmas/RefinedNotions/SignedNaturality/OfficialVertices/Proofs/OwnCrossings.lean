/-
Stabilisations as morphisms of the signed complexes of vertices.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnChanges

/-!
# Adding a crossing to the generators of a vertex

Where `x ↦ x × {c}` is a map of the Floer groups over the integers of two paths, it carries the one
signed complex to the other, with signs at the generators.  The isomorphism of a stabilisation is
this map followed by the isomorphism of the path of the connected sum to that of the vertex.

## Main results

* `RefinedNotions.SignedNaturality.exists_isCarriedBy_comp_circleIso`: matchings of the generators.
* `RefinedNotions.SignedNaturality.exists_isCarriedBy_comp_pathIso`: stabilisations.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FarFloer.ContactIndependence
open FurtherProofs.FloerNaturality hiding circleComplex
open StatementNotions
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Two ways to the path of the connected sum. -/
private theorem comp_eq_of_inverse {C : Type*} [Category C] {A B D F G L : C} {e : A ⟶ D}
    {m : A ⟶ B} {c : B ⟶ D} {i : A ⟶ L} {i' : D ⟶ F} {j : B ⟶ G} {k : L ⟶ G} {p : G ≅ F} {q : F ≅ G}
    {t : G ≅ G} (he : e = m ≫ c) (h₁ : c ≫ i' = j ≫ p.hom) (h₂ : m ≫ j = i ≫ k) (h₃ : p ≪≫ q = t)
    (h₄ : t ≪≫ t = t) : e ≫ i' ≫ q.hom = i ≫ k := by
  have ht : t.hom = 𝟙 G := by
    rw [← cancel_epi t.hom, Category.comp_id]
    exact congrArg Iso.hom h₄
  rw [he, Category.assoc, reassoc_of% h₁, ← Iso.trans_hom, h₃, ht, Category.comp_id, h₂]

section Matching

variable {G G' : Type} {r : G → G' → Prop} {κ : G ≃ G'} (hκ : ∀ x y, r x y ↔ y = κ x)

include hκ

/-- The coefficients of a matching. -/
theorem signedPointCoefficient_eq (x : G) (y : G') :
    signedPointCoefficient r 1 x y 0 = Finsupp.single (κ x) (1 : ℤ) y := by
  classical
  rw [signedPointCoefficient, Finsupp.single_apply]
  exact if_congr ((and_iff_right rfl).trans ((hκ x y).trans eq_comm)) rfl rfl

/-- The matching with signs. -/
theorem signedChains_eq_signedPointCoefficient (ε : G → G' → ℤˣ) (x : G) (y : G') :
    signedChains κ (fun x => ε x (κ x)) (Finsupp.single x 1) y =
      (1 : ℤˣ) * ε x y * signedPointCoefficient r 1 x y 0 := by
  classical
  rw [signedPointCoefficient_eq hκ, signedChains_single, one_mul, Units.val_one, one_mul,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with hxy
  · rw [hxy, mul_one]
  · rw [mul_zero]

/-- **Matchings** that are maps of the hat flavour carry the complexes. -/
theorem isCarriedBy_hatComplex [Finite G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
    {e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (h : InducesOnHomology (levelMap (signedPointCoefficient r 1) Flavour.hat.levels) e) :
    (hatComplex c).IsCarriedBy (hatComplex c') κ 1 := by
  let F : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ) := (hatChains G').toLinearMap ∘ₗ
    levelMap (signedPointCoefficient r 1) Flavour.hat.levels ∘ₗ (hatChains G).symm.toLinearMap
  have hF : ∀ x, F (Finsupp.single x 1) = Finsupp.single (κ x) 1 := fun x => Finsupp.ext fun y =>
    (hatChains_levelMap _ x y).trans (signedPointCoefficient_eq hκ x y)
  have hF' : ∀ t y, F t (κ y) = t y := fun t y => by
    classical
    induction t using Finsupp.induction_linear with
    | zero => rw [map_zero]; rfl
    | add s t hs ht => rw [map_add, Finsupp.add_apply, hs, ht, Finsupp.add_apply]
    | single x a =>
      rw [← Finsupp.smul_single_one, map_smul, hF, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      exact congrArg (a • ·) (if_congr κ.injective.eq_iff rfl rfl)
  refine ⟨κ.injective, iff_of_true trivial trivial, fun {_ v} _ => κ.surjective v, fun x y => ?_⟩
  refine Eq.trans ?_ (show (hatComplex c).differential (Finsupp.single x 1) y = 1 * 1 * _ by
    rw [one_mul, one_mul])
  exact (congrArg (fun t => (hatComplex c').differential t (κ y)) (hF x)).symm.trans
    ((congrArg (· (κ y)) (differential_hatChains_of_inducesOnHomology h _)).trans (hF' _ y))

end Matching

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} {ε : n.diagram.Generator → ℤˣ}
  {ε' : n'.diagram.Generator → ℤˣ} [Fact (1 ≤ (3 : ℝ≥0∞))] {hd : 0 < n.diagram.genus + 1 - 1}
  {hd' : 0 < n'.diagram.genus + 1 - 1} {W : C(n.diagram.Surface, Circle)}
  {W' : C(n'.diagram.Surface, Circle)}
  {j : CirclePath (E := AnalyticBridge.pointed n'.diagram hd') (spinTuples s n'.diagram)
    (FloerAnalysis.Isotopy.isDiagramFamily_lower _) (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
    (AnalyticBridge.pointed n'.diagram hd').crosses (ownSurface n' hd')}
  (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
  (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
  (hj : (AnalyticBridge.data n'.diagram hd').IsPath j.2.1)
  (hlow : IsLowRegular (D := AnalyticBridge.pointed n'.diagram hd') 3 (n'.diagram.spinGenerators s)
    j.2.1)
  {r : n.diagram.SymProduct → n'.diagram.SymProduct → Prop}
  {κ : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s}
  (hκ : ∀ x y, r x.1.1 y.1.1 ↔ y = κ x)
  {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' j.2.1 .hat (n'.diagram.spinGenerators s)}
  (hm : IsInducedBySignedRelation r 1 o o' .hat n.path j.2.1 (n.diagram.spinGenerators s)
    (n'.diagram.spinGenerators s) m)

include hκ hm

/-- **Matchings of the generators** that are maps of Floer groups carry the signed complexes. -/
theorem exists_isCarriedBy_comp_circleIso :
    ∃ k : (ownComplex hd W).IsCarriedBy
        (circleComplex (E := AnalyticBridge.pointed n'.diagram hd') W' (0 : Fin 1) j) κ
          fun x => ε x.1 * ε' (κ x).1,
      SignedGroup.map m.toAddMonoidHom ≫ (circleIso hd' h' hj hlow).hom =
        (ownIso hd h).hom ≫ ClassComplex.hom _ k.isMap := by
  have := finite_spinGenerators (n := n') hd'
  have K := ((h.isCarriedBy hd).symm (κ := fun x => x) (fun _ => rfl) fun _ => rfl).trans
    ((isCarriedBy_hatComplex hκ hm).trans (h'.isCarriedBy_circleComplex hd' hj hlow))
  have key : ∀ {A B : ClassComplex} {ι : A.basis → B.basis} {μ μ' : A.basis → ℤˣ},
      A.IsCarriedBy B ι μ → (∀ x, μ x = μ' x) → A.IsCarriedBy B ι μ' := fun h e => funext e ▸ h
  have k : (ownComplex hd W).IsCarriedBy
      (circleComplex (E := AnalyticBridge.pointed n'.diagram hd') W' (0 : Fin 1) j) κ
        fun x => ε x.1 * ε' (κ x).1 := key K fun x => congrArg (ε x.1 * ·) (one_mul _)
  exact ⟨k, map_comp_circleIso hd (j := ownPath n hd) (j' := j) h h' hm k.isMap 1 fun x y =>
    (signedChains_eq_signedPointCoefficient hκ (fun x y => ε x.1 * ε' y.1) x y).trans
      (congrArg (· * _) (congrArg (_ * ·) (Units.val_mul _ _)))⟩

include hj hlow in
/-- **The isomorphism of a stabilisation**, followed by the isomorphism to the path of the connected
sum, is the matching. -/
theorem exists_isCarriedBy_comp_pathIso
    {c : n'.diagram.integralHomology o' j.2.1 .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
    (hc : IsSignedStripCount o' j.2.1 n'.path c)
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'} (he : e.toLinearMap = c ∘ₗ m)
    (H : HasTranslateIsos (D := ownDiagram n' hd') W' (0 : Fin 1) {x | x.1 ∈ spinTuples s n'.diagram
      (AnalyticBridge.pointed n'.diagram hd').lower (AnalyticBridge.pointed n'.diagram hd').upper})
    (hk hS) :
    ∃ k : (ownComplex hd W).IsCarriedBy
        (circleComplex (E := AnalyticBridge.pointed n'.diagram hd') W' (0 : Fin 1) j) κ
          fun x => ε x.1 * ε' (κ x).1,
      officialHom e ≫ (ownIso hd' h').hom ≫
          ((signedTheory H hk hS).pathIso (ownPath n' hd') j).hom =
        (ownIso hd h).hom ≫ ClassComplex.hom _ k.isMap := by
  obtain ⟨k, hk'⟩ := exists_isCarriedBy_comp_circleIso (W := W) (hd := hd) h h' hj hlow hκ hm
  obtain ⟨N, T, hN, hf, H'⟩ := exists_strips_comp_ownIso_of_isLowRegular hd' h' hj hlow hc
  exact ⟨k, comp_eq_of_inverse (m := SignedGroup.map m.toAddMonoidHom)
    (congrArg (fun f : _ →ₗ[ℤ[X]] _ => SignedGroup.map f.toAddMonoidHom) he)
    (H'.trans (congrArg ((circleIso hd' h' hj hlow).hom ≫ ·)
      (pathIso_own_hom_eq hd' (r' := ownPath n' hd') (hN := hN) (hf := hf) (H := H)
        (hk := hk) (hS := hS)).symm)) hk'
    ((signedTheory H hk hS).pathIso_trans j _ j) ((signedTheory H hk hS).pathIso_trans j j j)⟩

end RefinedNotions.SignedNaturality
