import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassWeights
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.MultiplicativeWeights
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PowerWeights

/-!
# Dualisable sheaves detect sheaves on products with powers

Let dualisable sheaves on a perfect stack `B` detect zero.  On the product of a prestack `D` with a
finite power of `B` zero is then detected by the pullbacks from `D`, tensored with the exterior
products of these sheaves.

## Main definition

* `SatakeTheory.CoarseFunctor.DetectZero Φ`: left adjoints whose values detect zero objects.

## Main results

* `SatakeTheory.CoarseFunctor.exists_dualisable_family`: such sheaves exist;
* `SatakeTheory.CoarseFunctor.detectZero_of_isPerfectArtinStack`: products with `B`;
* `SatakeTheory.CoarseFunctor.detectZero_power`: products with a power of `B`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.24.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.Tori
open Limits (IsZero HasZeroObject Fan IsLimit)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Families

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {I J : Type*}

/-- The functors `Φ i` **detect zero**: they are left adjoints, and an object that receives at most
one map from every object of their images is zero. -/
structure DetectZero (Φ : I → A ⥤ B) : Prop where
  isLeftAdjoint (i : I) : (Φ i).IsLeftAdjoint
  isZero (N : B) (h : ∀ i M, Subsingleton ((Φ i).obj M ⟶ N)) : IsZero N

namespace DetectZero

variable {Φ : I → A ⥤ B} {Ψ : J → B ⥤ C}

/-- Functors isomorphic to those of a family that detects zero detect zero. -/
theorem of_iso (hΦ : DetectZero Φ) {Φ' : J → A ⥤ B} (e : J ≃ I)
    (h : ∀ j, Nonempty (Φ (e j) ≅ Φ' j)) : DetectZero Φ' where
  isLeftAdjoint j :=
    have := hΦ.isLeftAdjoint (e j)
    Functor.isLeftAdjoint_of_iso (h j).some
  isZero N hN := hΦ.isZero N fun i M => by
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (((h j).some.app M).homCongr (Iso.refl N)).subsingleton_congr.2 (hN j M)

/-- **Composites of two families that detect zero** detect zero. -/
theorem comp (hΦ : DetectZero Φ) (hΨ : DetectZero Ψ) :
    DetectZero fun p : I × J => Φ p.1 ⋙ Ψ p.2 where
  isLeftAdjoint p :=
    have := hΦ.isLeftAdjoint p.1
    have := hΨ.isLeftAdjoint p.2
    inferInstance
  isZero N h := hΨ.isZero N fun j M => by
    have := hΨ.isLeftAdjoint j
    let adj := Adjunction.ofIsLeftAdjoint (Ψ j)
    have hR : IsZero ((Ψ j).rightAdjoint.obj N) := hΦ.isZero _ fun i M =>
      (adj.homEquiv _ _).subsingleton_congr.1 (h (i, j) M)
    exact (adj.homEquiv _ _).subsingleton_congr.2 ⟨fun a b => hR.eq_of_tgt a b⟩

end DetectZero

/-- A single equivalence detects zero. -/
theorem detectZero_of_isEquivalence [HasZeroObject B] [Unique I] (F : A ⥤ B) [F.IsEquivalence] :
    DetectZero fun _ : I => F where
  isLeftAdjoint _ := inferInstance
  isZero N h := (isSplitFamily_of_isEquivalence (I := I) F).isZero N h

end Families

variable {k : Type u} [Field k] [CharZero k] {B D Y : Prestack k} {L : Type*}

/-- **A perfect stack has a small family of dualisable sheaves that detects zero** and contains the
structure sheaf. -/
theorem exists_dualisable_family (hB : IsPerfectArtinStack B) :
    ∃ (L : Type u) (x : L → sheafColours B) (l₀ : L), toSkeleton (x l₀) = 1 ∧
      (∀ l, ∃ A, Nonempty (ExactPairing (x l) A)) ∧
        ∀ W, (∀ l, Subsingleton (x l ⟶ W)) → IsZero W := by
  have := quasicategory_dgAlgebra k
  obtain ⟨κ, n, hn, hdet⟩ := hB.exists_dualisable_detecting (isCoCartesianFamily_moduleFamilyProj k)
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
  exact ⟨Option κ, fun l => l.elim (𝟙_ _) n, none, rfl, fun l => match l with
    | none => ⟨𝟙_ _, ⟨exactPairingUnit (C := sheafColours B)⟩⟩
    | some i => hn i, fun W hW => hdet W fun i => hW (some i)⟩

/-- **Sheaves on the product with a perfect stack**: if dualisable sheaves on `B` detect zero, so do
the pullbacks from the other factor, tensored with them. -/
theorem detectZero_of_isPerfectArtinStack (hB : IsPerfectArtinStack B) {x : L → sheafColours B}
    (hx : ∀ l, ∃ A, Nonempty (ExactPairing (x l) A))
    (hdet : ∀ W, (∀ l, Subsingleton (x l ⟶ W)) → IsZero W) {q : Y ⟶ B} {p : Y ⟶ D}
    (h : IsPointwiseEquivalence (prod.lift q p)) {o : L → sheafColours Y}
    (ho : ∀ l, toSkeleton (o l) = pullbackClass q (toSkeleton (x l))) :
    DetectZero fun l => colourPullback p ⋙ tensorRight (o l) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hP := isPerfectArtinStack_pointPrestack k
  let f := toPoint B
  let π := toPoint D
  have hπl : leftFibrations (dgPointsMap π) := leftFibrations_dgPointsMap _ D.property
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_fst hq f hB hP π hπl
  obtain ⟨R, ⟨adjR⟩, -⟩ := exists_adjunction_homotopyColours
    (isSymMonFunctor_pullback hq (fibreProduct.fst π f)) adj
  let adjF : colourPullback (fibreProduct.fst π f) ⊣ R := adjR
  have hF : DetectZero fun l => colourPullback (fibreProduct.fst π f) ⋙
      tensorRight ((colourPullback (fibreProduct.snd π f)).obj (x l)) :=
    { isLeftAdjoint := fun l => by
        obtain ⟨A, ⟨i⟩⟩ := hx l
        let F := colourPullback (fibreProduct.snd π f)
        let _ := Functor.Monoidal.mapExactPairing F (x l) A
        exact (adjF.comp (tensorRightAdjunction (F.obj (x l)) (F.obj A))).isLeftAdjoint
      isZero := fun W hW => by
        have := hasZeroObject_sheafColours D
        exact fibreProduct.isZero_of_exterior_products_leftFibration hq f hB hP π hπl
          (fun M : sheafColours D => M) x hx (fun V hV => RK1.isZero_of_forall_subsingleton hV)
          hdet W fun M l => hW l M }
  obtain ⟨c, hc₁, hc₂⟩ := exists_iso_fibreProduct_prod (W := B) π
  let e := prod.lift q p ≫ c.inv
  have hp : e ≫ fibreProduct.fst π f = p := by
    rw [← hc₂, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_snd]
  have hq' : e ≫ fibreProduct.snd π f = q := by
    rw [← hc₁, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_fst]
  have := isEquivalence_colourPullback (h.comp (isPointwiseEquivalence_of_isIso c.inv))
  have := hasZeroObject_sheafColours Y
  have : (tensorRight (𝟙_ (sheafColours Y))).IsEquivalence :=
    Functor.isEquivalence_of_iso (rightUnitorNatIso _).symm
  refine (hF.comp (detectZero_of_isEquivalence (I := Unit)
    (colourPullback e ⋙ tensorRight (𝟙_ (sheafColours Y))))).of_iso (Equiv.prodPUnit L).symm
      fun l => ?_
  rw [← hp]
  refine nonempty_comp_tensorRight_iso ?_
  rw [ho, toSkeleton_colourPullback, pullbackClass_pullbackClass, hq']
  exact (mul_one _).symm

omit [CharZero k] in
/-- A power with one more factor is a product. -/
theorem exists_iso_prod_of_option {J : Type*} {P Q : Prestack k} {π : Option J → (P ⟶ B)}
    (h : IsLimit (Fan.mk P π)) {ρ : J → (Q ⟶ B)} (hQ : IsLimit (Fan.mk Q ρ)) :
    ∃ e : P ≅ Prestack.prod B Q, e.hom ≫ prod.fst B Q = π none ∧
      ∀ j, e.hom ≫ prod.snd B Q ≫ ρ j = π (some j) := by
  let c : Fan fun _ : Option J => B := Fan.mk (Prestack.prod B Q) fun j =>
    j.elim (prod.fst B Q) fun j => prod.snd B Q ≫ ρ j
  have hρ : ∀ {T : Prestack k} (t : J → (T ⟶ B)) j, Fan.IsLimit.lift hQ t ≫ ρ j = t j :=
    fun t j => Fan.IsLimit.fac hQ t j
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun s => prod.lift (s.proj none) (Fan.IsLimit.lift hQ fun j => s.proj (some j)))
    (fun s j => match j with
      | none => prod.lift_fst _ _
      | some j => by
        change _ ≫ prod.snd B Q ≫ _ = _
        rw [← Category.assoc, prod.lift_snd, hρ])
    fun s m hm => prod.hom_ext ((hm none).trans (prod.lift_fst _ _).symm)
      (Fan.IsLimit.hom_ext hQ _ _ fun j => ((Category.assoc _ _ _).trans (hm (some j))).trans (by
        change _ = _ ≫ ρ j
        rw [prod.lift_snd, hρ]))
  exact ⟨h.conePointUniqueUpToIso hc, h.conePointUniqueUpToIso_hom_comp hc ⟨none⟩,
    fun j => h.conePointUniqueUpToIso_hom_comp hc ⟨some j⟩⟩

/-- **Sheaves on the product with a power of a perfect stack**: if dualisable sheaves on `B` detect
zero, so do the pullbacks from the other factor, tensored with their exterior products. -/
theorem detectZero_power (hB : IsPerfectArtinStack B) {x : L → sheafColours B}
    (hx : ∀ l, ∃ A, Nonempty (ExactPairing (x l) A))
    (hdet : ∀ W, (∀ l, Subsingleton (x l ⟶ W)) → IsZero W) (J : Type*) [Fintype J] :
    ∀ {P : Prestack k} {π : J → (P ⟶ B)} (_ : IsLimit (Fan.mk P π)) {Y D : Prestack k} {q : Y ⟶ P}
      {p : Y ⟶ D} (_ : IsPointwiseEquivalence (prod.lift q p)) {o : (J → L) → sheafColours Y}
      (_ : ∀ l, toSkeleton (o l) = ∏ j, pullbackClass (q ≫ π j) (toSkeleton (x (l j)))),
      DetectZero fun l => colourPullback p ⋙ tensorRight (o l) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ {P : Prestack k} {π : J → (P ⟶ B)}
    (_ : IsLimit (Fan.mk P π)) {Y D : Prestack k} {q : Y ⟶ P} {p : Y ⟶ D}
    (_ : IsPointwiseEquivalence (prod.lift q p)) {o : (J → L) → sheafColours Y}
    (_ : ∀ l, toSkeleton (o l) = ∏ j, pullbackClass (q ≫ π j) (toSkeleton (x (l j)))),
    DetectZero fun l => colourPullback p ⋙ tensorRight (o l)) (fun J J' _ e ih P π h Y D q p hp o
      ho => ?_) (fun {P π} h Y D q p hp o ho => ?_) (fun J _ ih P π h Y D q p hp o ho => ?_) J
  · let _ := Fintype.ofEquiv J' e.symm
    let E : (J' → L) ≃ (J → L) := e.symm.arrowCongr (Equiv.refl L)
    refine (ih (Fan.isLimitEquivOfEquiv e _ h) hp (o := fun l => o (E.symm l)) fun l => ?_).of_iso E
      fun l => ⟨eqToIso (by rw [E.symm_apply_apply])⟩
    rw [ho, ← e.prod_comp]
    exact Finset.prod_congr rfl fun i _ => by simp [E]
  · have : IsIso (toPoint P) := ⟨Fan.IsLimit.lift h fun j => j.elim,
      Fan.IsLimit.hom_ext h _ _ fun j => j.elim, toPoint_ext _ _⟩
    have hs := hasWeights_of_isPointwiseEquivalence_toPoint (L := PEmpty → L)
      (isPointwiseEquivalence_of_isIso (toPoint P)) q p hp o fun l => (ho l).trans (map_one _).symm
    exact ⟨hs.isLeftAdjoint, hs.isZero⟩
  · have := hasFiniteProducts_prestack k
    have hQ := Limits.productIsProduct fun _ : J => B
    obtain ⟨e, h₁, h₂⟩ := exists_iso_prod_of_option h hQ
    have he : prod.lift (q ≫ e.hom) p = prod.lift q p ≫ prod.map e.hom (𝟙 D) := prod.hom_ext
      (by rw [Category.assoc, prod.map_fst, prod.lift_fst, ← Category.assoc, prod.lift_fst])
      (by rw [Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id, prod.lift_snd])
    have hf : IsPointwiseEquivalence (prod.lift (q ≫ e.hom) p) :=
      he ▸ hp.comp ((isPointwiseEquivalence_of_isIso e.hom).prodMap D)
    let f := prod.lift ((q ≫ e.hom) ≫ prod.snd B _) p
    obtain ⟨y, hy⟩ := exists_toSkeleton_eq fun l : L => pullbackClass ((q ≫ e.hom) ≫ prod.fst B _)
      (toSkeleton (x l))
    obtain ⟨z, hz⟩ := exists_toSkeleton_eq fun l : J → L => ∏ j,
      pullbackClass (prod.fst _ D ≫ Limits.Pi.π (fun _ : J => B) j) (toSkeleton (x (l j)))
    have h₃ := ih hQ (q := prod.fst _ D) (p := prod.snd _ D) (by
      rw [show prod.lift (prod.fst _ D) (prod.snd _ D) = 𝟙 _ from
        prod.hom_ext (by rw [prod.lift_fst, Category.id_comp])
          (by rw [prod.lift_snd, Category.id_comp])]
      exact isPointwiseEquivalence_id _) hz
    refine (h₃.comp (detectZero_of_isPerfectArtinStack hB hx hdet hf.lift_assoc hy)).of_iso
      ((Equiv.piOptionEquivProd (β := fun _ => L)).trans (Equiv.prodComm _ _)) fun l => ?_
    have h₄ := nonempty_comp_tensorRight_iso (f := f) (p := prod.snd _ D) (c := o l)
      (a := z fun j => l (some j)) (b := y (l none)) (by
        rw [ho, hz, hy, Fintype.prod_option, map_prod, mul_comm]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) ?_
        · rw [pullbackClass_pullbackClass, ← h₂ j, ← Category.assoc f,
            show f ≫ prod.fst _ D = _ from prod.lift_fst _ _]
          simp only [Category.assoc]
        · rw [Category.assoc, h₁])
    rwa [show f ≫ prod.snd _ D = p from prod.lift_snd _ _] at h₄

/-- Detection in the monoidal homotopy categories of sheaves is detection in the homotopy categories
of sheaves. -/
theorem detectZero_sheafPullback {p : Y ⟶ D} {o : L → sheafColours Y} {c : L → SheafClasses Y}
    (h : DetectZero fun l => colourPullback p ⋙ tensorRight (o l))
    (ho : ∀ l, toSkeleton (o l) = c l) :
    DetectZero fun l => sheafPullback p ⋙ tensorClass (c l) := by
  have hz := hasZeroObject_sheafColours D
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (isStableCategory_qcoh Y).quasicategory
  have : HasZeroObject (qcohHo.obj (op Y)) :=
    hasZeroObject_hoFunctor (C := (QCoh Y : SSet.{u + 1})) (isStableCategory_qcoh Y).exists_zero
  have : (toSheafColours D).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor D)
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  refine (((detectZero_of_isEquivalence (I := Unit) (toSheafColours D)).comp h).comp
    (detectZero_of_isEquivalence (I := Unit) (toSheafColours Y).inv)).of_iso
      ((Equiv.punitProd L).symm.trans (Equiv.prodPUnit _).symm) fun l => ?_
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso (o l)
  rw [ho] at i
  let e : toSheafColours D ⋙ colourPullback p ⋙ tensorRight (o l) ≅
      (sheafPullback p ⋙ tensorClass (c l)) ⋙ toSheafColours Y :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback p)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (sheafPullback p) i ≪≫
        (Functor.associator _ _ _).symm
  exact ⟨Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (toSheafColours Y).asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _⟩

end SatakeTheory.CoarseFunctor

end
