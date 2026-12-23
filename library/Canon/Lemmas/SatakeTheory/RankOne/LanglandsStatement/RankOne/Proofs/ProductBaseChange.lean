import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductPushforward
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperBaseChange

/-!
# Base change for pushforward from products

Let `W` be a perfect Artin stack.  Pushforward from `W × D` to `D` commutes with pullback along
every map `u : A ⟶ D`: along the projection of the path replacement of `u` this is base change to
a left fibration, and the constant paths give equivalences of sheaves on both sides.  For a map
`π : W ⟶ V` of perfect Artin stacks pushforward along `π` commutes with pullback to `V × A`, the
product `W × A` being the fibre product.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `DerivedGeometry.Prestack.areNaturallyEquivalent_pullback_prodSnd`: along `D`.
* `DerivedGeometry.Prestack.exists_pushforward_prodMap`: along the first factor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

/-- Two squares that commute up to an equivalence, side by side. -/
theorem areNaturallyEquivalent_paste {A A' B B' C C' : SSet.{u}} [Quasicategory C'] {f : A ⟶ A'}
    {g : B ⟶ B'} {h : C ⟶ C'} {p : A' ⟶ B'} {q : A ⟶ B} {p' : B' ⟶ C'} {q' : B ⟶ C}
    (h₁ : AreNaturallyEquivalent (f ≫ p) (q ≫ g)) (h₂ : AreNaturallyEquivalent (g ≫ p') (q' ≫ h)) :
    AreNaturallyEquivalent (f ≫ p ≫ p') ((q ≫ q') ≫ h) := by
  have h₁' := h₁.comp_right p'
  have h₂' := h₂.comp_left q
  rw [Category.assoc, Category.assoc] at h₁'
  rw [Category.assoc]
  exact h₁'.trans h₂'

section Products

variable {k : Type u} [CommRing k] {T W V A D : Prestack k}

/-- A map into a product is determined by its components. -/
theorem prod.hom_ext {φ ψ : T ⟶ Prestack.prod W D} (h₁ : φ ≫ Prestack.prod.fst W D = ψ ≫
    Prestack.prod.fst W D)
    (h₂ : φ ≫ Prestack.prod.snd W D = ψ ≫ Prestack.prod.snd W D) : φ = ψ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    (congrArg (fun m : T ⟶ W => Hom.points m) h₁)
    (congrArg (fun m : T ⟶ D => Hom.points m) h₂)))

/-- The first component of a map into a product. -/
theorem prod.lift_fst (a : T ⟶ W) (b : T ⟶ D) : Prestack.prod.lift a b ≫ Prestack.prod.fst W D =
    a :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- The second component of a map into a product. -/
theorem prod.lift_snd (a : T ⟶ W) (b : T ⟶ D) : Prestack.prod.lift a b ≫ Prestack.prod.snd W D =
    b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

/-- The first component of a product of maps. -/
theorem prod.map_fst (π : W ⟶ V) (u : A ⟶ D) :
    Prestack.prod.map π u ≫ Prestack.prod.fst V D = Prestack.prod.fst W A ≫ π :=
  prod.lift_fst _ _

/-- The second component of a product of maps. -/
theorem prod.map_snd (π : W ⟶ V) (u : A ⟶ D) :
    Prestack.prod.map π u ≫ Prestack.prod.snd V D = Prestack.prod.snd W A ≫ u :=
  prod.lift_snd _ _

/-- Maps into a fibre product over the point are determined by their components. -/
theorem fibreProduct.hom_ext_of_point {p : D ⟶ Prestack.point k} {q : W ⟶ Prestack.point k}
    {φ ψ : T ⟶ Prestack.fibreProduct p q} (h₁ : φ ≫ fibreProduct.fst p q = ψ ≫ fibreProduct.fst p q)
    (h₂ : φ ≫ fibreProduct.snd p q = ψ ≫ fibreProduct.snd p q) : φ = ψ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((isPullback_fibreProduct_point p q).hom_ext
    (congrArg (fun m : T ⟶ D => Hom.points m) h₁)
    (congrArg (fun m : T ⟶ W => Hom.points m) h₂)))

/-- The product is the fibre product over the point, with the factors exchanged. -/
theorem exists_iso_fibreProduct_prod (p : D ⟶ Prestack.point k) :
    ∃ c : Prestack.fibreProduct p (toPoint W) ≅ Prestack.prod W D,
      c.hom ≫ Prestack.prod.fst W D = fibreProduct.snd p (toPoint W) ∧
        c.hom ≫ Prestack.prod.snd W D = fibreProduct.fst p (toPoint W) := by
  have h : Prestack.prod.snd W D ≫ p = Prestack.prod.fst W D ≫ toPoint W :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      ((Over.w _).trans ((Over.w _).symm.trans (Category.comp_id _)))))
  refine ⟨⟨Prestack.prod.lift (fibreProduct.snd p (toPoint W)) (fibreProduct.fst p (toPoint W)),
    fibreProduct.lift _ _ h, fibreProduct.hom_ext_of_point ?_ ?_, prod.hom_ext ?_ ?_⟩,
    prod.lift_fst _ _, prod.lift_snd _ _⟩
  all_goals simp only [Category.assoc, Category.id_comp, fibreProduct.lift_fst,
    fibreProduct.lift_snd, prod.lift_fst, prod.lift_snd]

/-- The first projection of a product is a left fibration on points. -/
theorem leftFibrations_points_prodFst (V A : Prestack k) :
    SSet.leftFibrations (Hom.points (Prestack.prod.fst V A)) :=
  MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) V.proj A.proj A.property

/-- The product of a trivial fibration on points with a prestack is one. -/
theorem rlp_points_prodMap {P : Prestack k} (s : P ⟶ A)
    (hs : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points s)) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points (Prestack.prod.map (𝟙 W) s)) := by
  have hP : IsPullback (Hom.points (Prestack.prod.fst W P)) (Hom.points (Prestack.prod.snd W P))
    W.proj P.proj :=
    IsPullback.of_hasPullback W.proj P.proj
  have hA : IsPullback (Hom.points (Prestack.prod.fst W A)) (Hom.points (Prestack.prod.snd W A))
    W.proj A.proj :=
    IsPullback.of_hasPullback W.proj A.proj
  refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (IsPullback.of_bot (h₁₁ := Hom.points (Prestack.prod.snd W P)) (v₁₁ :=
      Hom.points (Prestack.prod.map (𝟙 W) s))
      ?_ ?_ hA.flip).flip.flip hs
  · rw [Hom.points_proj]
    convert hP.flip using 1
    exact congrArg (fun m : Prestack.prod W P ⟶ W => Hom.points m)
      ((prod.map_fst _ _).trans (Category.comp_id _))
  · exact (congrArg (fun m : Prestack.prod W P ⟶ A => Hom.points m) (prod.map_snd (𝟙 W) s)).symm

/-- A product with `W` of a map that factors. -/
theorem prod.map_id_comp {P : Prestack k} (i : A ⟶ P) (r : P ⟶ D) :
    Prestack.prod.map (𝟙 W) i ≫ Prestack.prod.map (𝟙 W) r = Prestack.prod.map (𝟙 W) (i ≫ r) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, prod.map_fst, ← Category.assoc, prod.map_fst,
      Category.comp_id, Category.comp_id]
  · rw [Category.assoc, prod.map_snd, prod.map_snd, ← Category.assoc, prod.map_snd, Category.assoc]

/-- The product with the identity is the identity. -/
theorem prod.map_id_id (W A : Prestack k) : Prestack.prod.map (𝟙 W) (𝟙 A) = 𝟙 (Prestack.prod W A) :=
  prod.hom_ext (by rw [prod.map_fst, Category.comp_id, Category.id_comp])
    (by rw [prod.map_snd, Category.comp_id, Category.id_comp])

end Products

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W V A D : Prestack k}

include hq in
/-- Base change of pushforward from `W × D` along a left fibration into `D`. -/
theorem areNaturallyEquivalent_pullback_prodSnd_of_leftFibration (hW : IsPerfectArtinStack W)
    {P : Prestack k} (r : P ⟶ D) (hr : leftFibrations (dgPointsMap r))
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod W D))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd W D))) G)
    {G' : underlyingQCat (qcohMonoidal hq (Prestack.prod W P)) ⟶ underlyingQCat (qcohMonoidal hq P)}
    (adj' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq P)
      (D := qcohMonoidal hq (Prestack.prod W P))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd W P))) G') :
    AreNaturallyEquivalent (G.hom ≫ underlyingPullback r)
      (underlyingPullback (Prestack.prod.map (𝟙 W) r) ≫ G'.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  -- pushforward from the fibre product over the point
  have key : ∀ {Z : Prestack k} (p : Z ⟶ Prestack.point k)
      {H : underlyingQCat (qcohMonoidal hq (Prestack.prod W Z)) ⟶
         underlyingQCat (qcohMonoidal hq Z)}
      (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq Z)
        (D := qcohMonoidal hq (Prestack.prod W Z))
        (isSymMonFunctor_pullback hq (Prestack.prod.snd W Z))) H)
      (c : Prestack.fibreProduct p (toPoint W) ≅ Prestack.prod W Z),
      c.hom ≫ Prestack.prod.snd W Z = fibreProduct.fst p (toPoint W) →
      ∃ H' : underlyingQCat (qcohMonoidal hq (Prestack.fibreProduct p (toPoint W))) ⟶
          underlyingQCat (qcohMonoidal hq Z),
        Nonempty (InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq Z)
          (D := qcohMonoidal hq (Prestack.fibreProduct p (toPoint W)))
          (isSymMonFunctor_pullback hq (fibreProduct.fst p (toPoint W)))) H') ∧
        AreNaturallyEquivalent H'.hom (underlyingPullback c.inv ≫ H.hom) := by
    intro Z p H adjH c hc
    have := hQ Z
    have := hQ (Prestack.prod W Z)
    have := hQ (Prestack.fibreProduct p (toPoint W))
    have : IsIso (underlyingPullback c.inv) := ⟨underlyingPullback c.hom,
      by rw [← underlyingPullback_comp, c.hom_inv_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, c.inv_hom_id, underlyingPullback_id]⟩
    obtain ⟨H', hH', h⟩ := exists_rightAdjoint_square
      (underlyingFunctor (C := qcohMonoidal hq Z)
        (D := qcohMonoidal hq (Prestack.fibreProduct p (toPoint W)))
        (isSymMonFunctor_pullback hq (fibreProduct.fst p (toPoint W)))) adjH
      (ΦC := 𝟙 _) (ΦD := ObjectProperty.homMk (underlyingPullback c.inv))
      (isEquivalence_of_isIso (𝟙 (QCoh Z : SSet.{u + 1})))
      (isEquivalence_of_isIso (underlyingPullback c.inv)) (by
        change AreNaturallyEquivalent
          (underlyingPullback (fibreProduct.fst p (toPoint W)) ≫ underlyingPullback c.inv)
          (𝟙 _ ≫ underlyingPullback (Prestack.prod.snd W Z))
        rw [Category.id_comp, ← underlyingPullback_comp, ← hc, Iso.inv_hom_id_assoc]
        exact areNaturallyEquivalent_refl _)
    have h' : AreNaturallyEquivalent (H'.hom ≫ 𝟙 _) (underlyingPullback c.inv ≫ H.hom) := h
    exact ⟨H', hH', by rwa [Category.comp_id] at h'⟩
  obtain ⟨c, hc₁, hc₂⟩ := exists_iso_fibreProduct_prod (W := W) (toPoint D)
  obtain ⟨c', hc₁', hc₂'⟩ := exists_iso_fibreProduct_prod (W := W) (r ≫ toPoint D)
  obtain ⟨H, ⟨adjH⟩, eH⟩ := key (toPoint D) adj c hc₂
  obtain ⟨H', ⟨adjH'⟩, eH'⟩ := key (r ≫ toPoint D) adj' c' hc₂'
  have h := areNaturallyEquivalent_pullback_slice hq (toPoint W) hW
    (isPerfectArtinStack_pointPrestack k) (toPoint D) (leftFibrations_dgPointsMap _ D.property)
    r hr adjH adjH'
  have hm : Prestack.prod.map (𝟙 W) r = c'.inv ≫ fibreProduct.mapLeft (g := toPoint W) r rfl ≫
    c.hom := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.map_fst, Category.assoc, Category.assoc, hc₁, fibreProduct.mapLeft_snd, ← hc₁',
        Iso.inv_hom_id_assoc, Category.comp_id]
    · rw [prod.map_snd, Category.assoc, Category.assoc, hc₂, fibreProduct.mapLeft_fst, ← hc₂',
        Category.assoc, Iso.inv_hom_id_assoc]
  have := hQ P
  have := hQ (Prestack.prod W P)
  have := hQ (Prestack.fibreProduct (r ≫ toPoint D) (toPoint W))
  have h' := (((eH.comp_right (underlyingPullback r)).symm.trans h).trans
    (eH'.comp_left _)).comp_left (underlyingPullback c.hom)
  rw [Category.assoc, ← Category.assoc (underlyingPullback c.hom), ← underlyingPullback_comp,
    Iso.inv_hom_id, underlyingPullback_id, Category.id_comp] at h'
  rwa [hm, underlyingPullback_comp, underlyingPullback_comp, Category.assoc, Category.assoc]

include hq in
/-- **Base change of pushforward from `W × D` along any map into `D`.** -/
theorem areNaturallyEquivalent_pullback_prodSnd (hW : IsPerfectArtinStack W) (u : A ⟶ D)
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod W D))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd W D))) G)
    {G' : underlyingQCat (qcohMonoidal hq (Prestack.prod W A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adj' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod W A))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd W A))) G') :
    AreNaturallyEquivalent (G.hom ≫ underlyingPullback u)
      (underlyingPullback (Prestack.prod.map (𝟙 W) u) ≫ G'.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hq.1.1
  have := quasicategory_moduleFamily k
  let P := pathReplacement u
  let i : A ⟶ P := pathReplacement.incl u
  let s : P ⟶ A := fibreProduct.snd (𝟙 D) u
  have := hQ A
  have := hQ P
  have := hQ (Prestack.prod W A)
  have := hQ (Prestack.prod W P)
  have hs : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points s) :=
    InfinityCat.pathFibreProduct.trivialFibrations_snd_id u.hom D.property
  have hi : InfinityCat.IsEquivalence (underlyingPullback (Prestack.prod.map (𝟙 W) i)) :=
    isEquivalence_underlyingPullback_of_retraction
      (r := Prestack.prod.map (𝟙 W) s)
      (by rw [prod.map_id_comp, pathReplacement.incl_snd, prod.map_id_id])
      (isEquivalence_underlyingPullback_of_rlp _ (rlp_points_prodMap s hs))
  obtain ⟨G₁, adj₁, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW P
  have h₁ := areNaturallyEquivalent_pullback_prodSnd_of_leftFibration hq hW
    (pathReplacement.proj u) (pathReplacement.leftFibrations_dgPoints u) adj adj₁
  obtain ⟨G₂, ⟨adj₂⟩, h₂⟩ := exists_rightAdjoint_square
    (underlyingFunctor (C := qcohMonoidal hq P) (D := qcohMonoidal hq (Prestack.prod W P))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd W P))) adj'
    (ΦC := ObjectProperty.homMk (underlyingPullback i))
    (ΦD := ObjectProperty.homMk (underlyingPullback (Prestack.prod.map (𝟙 W) i)))
    (pathReplacement.isEquivalence_underlyingPullback_incl u) hi (by
      change AreNaturallyEquivalent
        (underlyingPullback (Prestack.prod.snd W P) ≫
          underlyingPullback (Prestack.prod.map (𝟙 W) i))
        (underlyingPullback i ≫ underlyingPullback (Prestack.prod.snd W A))
      rw [← underlyingPullback_comp, ← underlyingPullback_comp, prod.map_snd]
      exact areNaturallyEquivalent_refl _)
  have h₃ : AreNaturallyEquivalent (G₁.hom ≫ underlyingPullback i)
      (underlyingPullback (Prestack.prod.map (𝟙 W) i) ≫ G'.hom) :=
    ((adj₁.areNaturallyEquivalent_right adj₂ (areNaturallyEquivalent_refl _)).comp_right _).trans h₂
  have hu : u = i ≫ pathReplacement.proj u := (pathReplacement.incl_proj u).symm
  rw [hu, ← prod.map_id_comp, underlyingPullback_comp, underlyingPullback_comp]
  exact areNaturallyEquivalent_paste h₁ h₃

include hq in
/-- **Pushforward along a map of perfect stacks times `A`** exists, and commutes with pullback
from the stacks. -/
theorem exists_pushforward_prodMap (hW : IsPerfectArtinStack W) (hV : IsPerfectArtinStack V)
    (π : W ⟶ V) (A : Prestack k)
    {G : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq V)
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)) G) :
    ∃ G' : underlyingQCat (qcohMonoidal hq (Prestack.prod W A)) ⟶
        underlyingQCat (qcohMonoidal hq (Prestack.prod V A)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.prod V A))
        (D := qcohMonoidal hq (Prestack.prod W A))
        (isSymMonFunctor_pullback hq (Prestack.prod.map π (𝟙 A)))) G') ∧
      AreNaturallyEquivalent (G.hom ≫ underlyingPullback (Prestack.prod.fst V A))
        (underlyingPullback (Prestack.prod.fst W A) ≫ G'.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hq.1.1
  have := quasicategory_moduleFamily k
  let g := Prestack.prod.fst V A
  let F := Prestack.fibreProduct g π
  have := hQ (Prestack.prod V A)
  have := hQ (Prestack.prod W A)
  have := hQ F
  have w : Prestack.prod.map π (𝟙 A) ≫ g = Prestack.prod.fst W A ≫ π := prod.map_fst _ _
  have hsq : IsPullback (Hom.points (Prestack.prod.map π (𝟙 A)))
    (Hom.points (Prestack.prod.fst W A))
      (Hom.points g) (Hom.points π) := by
    have hA : ∀ U : Prestack k,
        IsPullback (Hom.points (Prestack.prod.snd U A)) (Hom.points (Prestack.prod.fst U A)) A.proj
          U.proj :=
      fun U => (IsPullback.of_hasPullback U.proj A.proj).flip
    refine IsPullback.of_right ?_ (congrArg (fun m : Prestack.prod W A ⟶ V => Hom.points m) w)
      (hA V)
    rw [Hom.points_proj]
    convert hA W using 1
    exact congrArg (fun m : Prestack.prod W A ⟶ A => Hom.points m)
      ((prod.map_snd π (𝟙 A)).trans (Category.comp_id _))
  let l : Prestack.prod W A ⟶ F := fibreProduct.lift _ _ w
  have hl : InfinityCat.IsEquivalence (underlyingPullback l) := by
    obtain ⟨Q, p, q, s, hp, hq', hsp, hsl⟩ := InfinityCat.pathFibreProduct.exists_trivialSpan_left
      (Prestack.prod.map π (𝟙 A)).hom (Prestack.prod.fst W A).hom (Prestack.prod V A).property
      V.property
      (leftFibrations_points_prodFst V A) hsq (congrArg InducedCategory.Hom.hom w)
    have hQ' : SSet.leftFibrations Q.hom := by
      rw [← Over.w p]
      exact leftHornInclusions.rlp.comp_mem _ _
        (fun _ _ i hi => hp i (by
          cases hi; exact MorphismProperty.monomorphisms.infer_property _))
            (Prestack.prod W A).property
    let Q' : Prestack k := ⟨Q, hQ'⟩
    let p' : Q' ⟶ Prestack.prod W A := ObjectProperty.homMk p
    let q' : Q' ⟶ F := ObjectProperty.homMk q
    let s' : Prestack.prod W A ⟶ Q' := ObjectProperty.homMk s
    rw [show l = s' ≫ q' from ObjectProperty.hom_ext _ hsl.symm, underlyingPullback_comp]
    exact (isEquivalence_underlyingPullback_of_rlp q' hq').comp
      (isEquivalence_underlyingPullback_of_retraction (j := s') (r := p')
        (ObjectProperty.hom_ext _ hsp) (isEquivalence_underlyingPullback_of_rlp p' hp))
  obtain ⟨H, ⟨adjH⟩⟩ := exists_adjunction_fibreProduct hq π hW hV g (hQ F) (hQ (Prestack.prod V A))
  obtain ⟨d, ⟨-, -, h₀, h₁, -⟩, hd⟩ := isExchangeEquivalence_of_isPerfectArtinStack hq π hW hV g
    (hY₀ := hQ V) (hX₀ := hQ W) (hY' := hQ (Prestack.prod V A)) (hX' := hQ F) adj adjH
  have hbc : AreNaturallyEquivalent (G.hom ≫ underlyingPullback g)
      (underlyingPullback (fibreProduct.snd g π) ≫ H.hom) := ⟨d, h₀, h₁, hd⟩
  -- the inverse of the comparison
  obtain ⟨-, -, Ψ, hΨ₁, hΨ₂⟩ := id hl
  have hΨ : InfinityCat.IsEquivalence Ψ :=
    ⟨hQ (Prestack.prod W A), hQ F, underlyingPullback l, hΨ₂.symm, hΨ₁.symm⟩
  obtain ⟨G', hG', e⟩ := exists_rightAdjoint_square
    (underlyingFunctor (C := qcohMonoidal hq (Prestack.prod V A)) (D :=
      qcohMonoidal hq (Prestack.prod W A))
      (isSymMonFunctor_pullback hq (Prestack.prod.map π (𝟙 A)))) adjH
    (ΦC := 𝟙 _) (ΦD := ObjectProperty.homMk Ψ)
    (isEquivalence_of_isIso (𝟙 (QCoh (Prestack.prod V A) : SSet.{u + 1}))) hΨ (by
      change AreNaturallyEquivalent (underlyingPullback (Prestack.prod.map π (𝟙 A)) ≫ Ψ)
        (𝟙 _ ≫ underlyingPullback (fibreProduct.fst g π))
      rw [Category.id_comp, ← fibreProduct.lift_fst (Prestack.prod.map π (𝟙 A))
        (Prestack.prod.fst W A) w,
        underlyingPullback_comp, Category.assoc]
      have h := hΨ₁.symm.comp_left (underlyingPullback (fibreProduct.fst g π))
      rwa [Category.comp_id] at h)
  refine ⟨G', hG', hbc.trans ?_⟩
  have e₁ : AreNaturallyEquivalent (G'.hom ≫ 𝟙 _) (Ψ ≫ H.hom) := e
  have e' : AreNaturallyEquivalent G'.hom (Ψ ≫ H.hom) := by rwa [Category.comp_id] at e₁
  have hsnd : underlyingPullback (Prestack.prod.fst W A) =
      underlyingPullback (fibreProduct.snd g π) ≫ underlyingPullback l := by
    rw [← underlyingPullback_comp, fibreProduct.lift_snd]
  rw [hsnd, Category.assoc]
  refine AreNaturallyEquivalent.comp_left ?_ _
  have h := hΨ₁.comp_right H.hom
  rw [Category.id_comp, Category.assoc] at h
  exact h.trans (e'.symm.comp_left _)

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
