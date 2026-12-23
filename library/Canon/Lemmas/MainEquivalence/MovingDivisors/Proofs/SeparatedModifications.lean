import Canon.Lemmas.MainEquivalence.MovingDivisors.MapLoci
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DensePart
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedFunctions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ModificationMaps
import Canon.Lemmas.MainEquivalence.MovingDivisors.RestrictedMaps
import Canon.Lemmas.MainEquivalence.Torsors.ExtendedMaps
import Canon.Lemmas.MainEquivalence.Zeros.AffineExtension
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Modifications are separated

Let `s` be a section of a line over a family with finitely many zeros. Two families of modifications
of a bundle at the zeros of `s` are isomorphic over a closed part of the parameters: there the map
between them, which is given where `s` has no zeros, extends.

## Main results

* `MainEquivalence.SectionOfLine.HasDegree.exists_finset_mapOver`: maps of torsors extend over a
  closed part.
* `MainEquivalence.SectionOfLine.HasDegree.cutOut_modifications`: modifications are separated.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open LanglandsTheory.Kashiwara (CutOut avoiding)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {m : ℕ} (hs : s.HasDegree m)

include hs

/-- Maps to an affine scheme of finite type extend over a closed part of the base. -/
theorem SectionOfLine.HasDegree.exists_finset_affine {H : Type u} [CommRing H] [Algebra k H]
    [Algebra.FiniteType k H] {Γ : Over (Spec (CommRingCat.of k))} [GrpObj Γ] [IsAffineHom Γ.hom]
    {A : CommAlgCat.{u} k} (f : S ⟶ A)
    (T : SchemeTorsor Γ (X ⊗ (algSpec (.of k)).obj (op A)))
    (γ : (T.pullback (s.partMap f)).tot ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :
    ∃ t : Finset A, ∀ {A' : CommAlgCat.{u} k} (φ : A ⟶ A'),
      (∃ γ' : (T.pullback (X ◁ (algSpec (.of k)).map φ.op)).tot ⟶
          (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)),
        ∀ {W : Over (Spec (CommRingCat.of k))} (x : W ⟶ _) (y : W ⟶ _),
          x ≫ T.pullbackFst (X ◁ (algSpec (.of k)).map φ.op) = y ≫ T.pullbackFst (s.partMap f) →
            x ≫ γ' = y ≫ γ) ↔ ∀ a ∈ t, φ a = 0 := by
  classical
  obtain ⟨t₀, ht₀⟩ := ‹Algebra.FiniteType k H›.out
  choose c hc using fun a : H => exists_coordinateOfMap_eq
    (Z := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    ((Scheme.ΓSpecIso (.of H)).inv a)
  choose t ht using fun a => hs.exists_finset_extends f T (γ ≫ c a)
  refine ⟨t₀.biUnion t, fun {A'} φ => ?_⟩
  have h₁ : (∀ a ∈ t₀.biUnion t, φ a = 0) ↔ ∀ b ∈ t₀, ∀ a ∈ t b, φ a = 0 := by
    simp only [Finset.mem_biUnion]
    exact ⟨fun h b hb a ha => h a ⟨b, hb, ha⟩, fun h a ⟨b, hb, ha⟩ => h b hb a ha⟩
  rw [h₁]
  refine ⟨fun ⟨γ', h⟩ b _ => (ht b φ).1 ⟨γ' ≫ c b, fun x y hxy => ?_⟩, fun h => ?_⟩
  · rw [← Category.assoc, h x y hxy, Category.assoc]
  · let Q := T.pullback (X ◁ (algSpec (.of k)).map φ.op)
    let j : Limits.pullback (T.pullbackFst (X ◁ (algSpec (.of k)).map φ.op))
      (T.pullbackFst (s.partMap f)) ⟶ Q.tot := Limits.pullback.fst _ _
    have := Q.flat
    have hj : Function.Injective j.left.appTop := fun a b hab => by
      obtain ⟨α, rfl⟩ := exists_coordinateOfMap_eq a
      obtain ⟨β, rfl⟩ := exists_coordinateOfMap_eq b
      have e : j ≫ α = j ≫ β := coordinateOfMap_injective hab
      have : IsAffine (lineMonoid k).left := inferInstanceAs (IsAffine (Spec _))
      refine congrArg coordinateOfMap (hs.hom_ext (f ≫ φ) (q := Q.proj) fun {V} z x hzx => ?_)
      have hy : (z ≫ T.pullbackFst _) ≫ T.proj =
          (x ≫ familyPullbackMap s.partToBase φ rfl) ≫ s.partMap f := by
        rw [Category.assoc, T.pullbackFst_proj, Category.assoc, familyPullbackMap_toCurve]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hzx).trans (Category.assoc _ _ _))
      have hz : Limits.pullback.lift z ((T.isPullback_pullbackFst _).lift _ _ hy)
          ((T.isPullback_pullbackFst _).lift_fst _ _ hy).symm ≫ j = z :=
        Limits.pullback.lift_fst _ _ _
      rw [← hz, Category.assoc, e, Category.assoc]
    obtain ⟨γ', hγ'⟩ := exists_comp_eq_of_functions hj ht₀ (Limits.pullback.snd _ _ ≫ γ)
      fun b hb => by
        obtain ⟨h', hh'⟩ := (ht b φ).2 (h b hb)
        refine ⟨h', ?_⟩
        rw [hh' j _ Limits.pullback.condition, ← Category.assoc, coordinateOfMap_comp, hc]
    refine ⟨γ', fun x y hxy => ?_⟩
    have hx : Limits.pullback.lift x y hxy ≫ j = x := Limits.pullback.lift_fst _ _ _
    rw [← hx, Category.assoc, hγ', Limits.pullback.lift_snd_assoc]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

attribute [local instance] StatementNotions.isAffineHom_asOver

/-- **Maps of torsors extend over a closed part of the base.** -/
theorem SectionOfLine.HasDegree.exists_finset_mapOver {A : CommAlgCat.{u} k} (f : S ⟶ A)
    {Y₀ : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
    {P₀ : SchemeTorsor (hopfGroup k H) Y₀} {w : X ⊗ (algSpec (.of k)).obj (op A) ⟶ Y₀}
    (θ : MapOver (s.partMap f ≫ w) (P.pullback (s.partMap f)) P₀) :
    ∃ t : Finset A, ∀ {A' : CommAlgCat.{u} k} (φ : A ⟶ A')
      {Q : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A'))}
      (n : MapOver (X ◁ (algSpec (.of k)).map φ.op) Q P),
      (∃ θ' : MapOver (X ◁ (algSpec (.of k)).map φ.op ≫ w) Q P₀,
        ∀ {W : Over (Spec (CommRingCat.of k))} (z : W ⟶ Q.tot)
          (x : W ⟶ (P.pullback (s.partMap f)).tot), z ≫ n.hom = x ≫ P.pullbackFst _ →
            z ≫ θ'.hom = x ≫ θ.hom) ↔ ∀ a ∈ t, φ a = 0 := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstance
  have : IsAffineHom (Limits.pullback.fst (hopfGroup k H).hom (hopfGroup k H).hom) := inferInstance
  have : IsAffineHom (hopfGroup k H ⊗ hopfGroup k H).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  obtain ⟨γ, hγ⟩ := SchemeTorsor.exists_extendedTranslation θ
  obtain ⟨t, ht⟩ := hs.exists_finset_affine (H := H) f (P.prod (P₀.pullback w)) γ
  refine ⟨t, fun {A'} φ {Q} n => (hγ n fun {Z} q _ {a b} hab h => ?_).trans (ht φ)⟩
  refine hs.torsor_hom_ext (f ≫ φ) (q := q) hab fun {V} z x hzx =>
    h z (x ≫ familyPullbackMap s.partToBase φ rfl) ?_
  rw [Category.assoc, familyPullbackMap_toCurve]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hzx).trans (Category.assoc _ _ _))

variable {E : BunPoint X (hopfGroup k H)} {g : E.algebra ⟶ S} {a b : (s.modifications E g).obj}

/-- The locus where one modification is mapped to another one, over a map of algebras over `S`. -/
theorem SectionOfLine.HasDegree.exists_finset_hom_of_base
    {i : a.fst.fst.algebra ⟶ b.fst.fst.algebra}
    (hi : modificationBase a ≫ i = modificationBase b) :
    ∃ t : Finset b.fst.fst.algebra, ∀ {b' : (s.modifications E g).obj} (β : b ⟶ b'),
      (∃ f : a ⟶ b', f.fst.fst.map = i ≫ β.fst.fst.map) ↔ ∀ x ∈ t, β.fst.fst.map x = 0 := by
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := (partialBundles s.partToBase (hopfGroup k H)).existsUnique_factor
    (modificationArrow a) (modificationArrow b) i
      ((congrArg (· ≫ i) (map_modificationArrow a)).trans (hi.trans (map_modificationArrow b).symm))
  replace hχ : χ.map = i := hχ
  have hw : familyPullbackMap s.partToBase χ.map χ.base_map ≫ s.partMap (modificationBase a) =
      s.partMap (modificationBase b) ≫ X ◁ (algSpec (.of k)).map i.op := by
    subst hχ
    exact familyPullbackMap_toCurve _ _ _
  obtain ⟨t, ht⟩ := hs.exists_finset_mapOver (modificationBase b)
    (χ.torsor.compOver (.ofPullback a.fst.fst.torsor _) hw)
  refine ⟨t, fun {b'} β => Iff.trans ?_ ((PartialBundle.exists_map_iff
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ PartialBundle.restrictionMap s.partToCurve
      β.fst.fst (modificationBase_comp β)) hχ').trans (modificationArrow_comp β))) hχ).trans
        (ht β.fst.fst.map β.fst.fst.torsor))⟩
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.fst.fst, modificationBase_comp f, hf, modificationArrow_comp f⟩
  · rintro ⟨l, hl, e, h⟩
    obtain ⟨f, hf⟩ := exists_modificationHom l hl h
    exact ⟨f, (congrArg BunPoint.Hom.map hf).trans e⟩

variable (E g) in
/-- **Modifications are separated**: the locus where two families of modifications are isomorphic is
closed. -/
theorem SectionOfLine.HasDegree.cutOut_modifications [Algebra.FiniteType k S]
    {W : ClassicalPrestack k}
    (u v : W.toBasedCategory ⥤ᵇ (s.modifications E g).toBasedCategory) :
    CutOut W {w | ∃ f : u.obj w ⟶ v.obj w,
        (s.modifications E g).p.IsHomLift (𝟙 (W.p.obj w)) f}
      (avoiding W {w | ∃ f : u.obj w ⟶ v.obj w,
        (s.modifications E g).p.IsHomLift (𝟙 (W.p.obj w)) f}) := by
  classical
  obtain ⟨t, ht⟩ := ‹Algebra.FiniteType k S›.out
  refine cutOut_avoiding_hom u v fun a b (i : a.fst.fst.algebra ⟶ b.fst.fst.algebra) => ?_
  let r (c : S) : b.fst.fst.algebra := (modificationBase a ≫ i).hom c - (modificationBase b).hom c
  refine exists_finset_hom_of_closed (Z := s.modifications E g) (a := a) (b := b) i (t.image r)
    (fun {b'} β f hf => ?_) fun {c} ψ hψ => ?_
  · have h : modificationBase a ≫ i ≫ β.fst.fst.map = modificationBase b ≫ β.fst.fst.map :=
      (congrArg (modificationBase a ≫ ·) hf.symm).trans
        ((modificationBase_comp f).trans (modificationBase_comp β).symm)
    refine Finset.forall_mem_image.2 fun c _ => ?_
    refine (map_sub β.fst.fst.map.hom _ _).trans (sub_eq_zero.2 ?_)
    exact congrArg (fun f => f.hom c) h
  · refine hs.exists_finset_hom_of_base (a := a) (b := c) (i := i ≫ ψ.fst.fst.map) ?_
    have h : modificationBase a ≫ i ≫ ψ.fst.fst.map = modificationBase b ≫ ψ.fst.fst.map := by
      refine CommAlgCat.hom_ext (AlgHom.ext_of_adjoin_eq_top ht fun x hx => ?_)
      have h := hψ _ (Finset.mem_image_of_mem r hx)
      exact sub_eq_zero.1 ((map_sub ψ.fst.fst.map.hom _ _).symm.trans h)
    exact h.trans (modificationBase_comp ψ)

end MainEquivalence

end
