/-
Braided functors that carry a Habiro Hopf algebra to a BP Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.FactorizableModel
import Canon.Lemmas.FurtherTheory.HabiroHopf.Automorphisms
import Canon.Lemmas.FurtherTheory.HabiroHopf.Squares

/-!
# Functors that carry a Habiro Hopf algebra to a BP Hopf algebra

A braided functor carries a Habiro Hopf algebra to a BP Hopf algebra along an isomorphism if the
structure morphisms correspond in the squares `Sq`, the ribbon element to the image of the unit
under the inverse ribbon morphism.

## Main definitions

* `StatementNotions.CarriesToBP F e A B`: the functor `F` carries the Habiro Hopf algebra `A` to the
  BP Hopf algebra `B`.

## Main results

* `StatementNotions.CarriesToBP.comp`: composites.
* `StatementNotions.CarriesToBP.exists_pairing`: the image of the pairing is inverse to the copairing.
* `StatementNotions.CarriesToBP.change`: the BP Hopf algebra may be exchanged for an isomorphic one.
* `StatementNotions.CarriesToBP.exists_conj`, `exists_crossed`: so may the Habiro Hopf algebra, for
  example for one whose pairing crosses its factors.
* `StatementNotions.CarriesBP.isFactorizable_iff`, `isAnomalyFree_iff`: when the image of a BP Hopf
  algebra is factorizable and anomaly-free.
* `StatementNotions.exists_carriesBP_pairs`: a functor that carries the generating BP Hopf algebra of
  the quotient to the pairs of elements of a group.
-/

universe v u v' u' v'' u''

open CategoryTheory MonoidalCategory BPHopfObj.Transfer
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

section Squares

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {E : Type u''}
  [Category.{v''} E] {F : C ⥤ D} {A B A₂ B₂ : C} {A' B' : D} {a : F.obj A ≅ A'} {b : F.obj B ≅ B'}
  {f : A ⟶ B} {g : A' ⟶ B'}

/-- A morphism that `G` carries to one image of `f` under `F` is carried to each of them. -/
theorem sq_change {G : E ⥤ D} {M N : E} {A'' B'' : D} {a' : F.obj A ≅ A''} {b' : F.obj B ≅ B''}
    {c : G.obj M ≅ A'} {d : G.obj N ≅ B'} {g' : A'' ⟶ B''} {k : M ⟶ N} (h : Sq F a b f g)
    (h' : Sq F a' b' f g') (hk : Sq G c d k g) :
    Sq G (c ≪≫ a.symm ≪≫ a') (d ≪≫ b.symm ≪≫ b') k g' := by
  rw [Sq] at h h' hk ⊢
  have i : g ≫ b.inv = a.inv ≫ F.map f := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hk, reassoc_of% i, h']

/-- A morphism read through isomorphisms of its source and target has the same image. -/
theorem sq_conj (h : Sq F a b f g) (p : A ≅ A₂) (q : B ≅ B₂) :
    Sq F (F.mapIso p.symm ≪≫ a) (F.mapIso q.symm ≪≫ b) (p.inv ≫ f ≫ q.hom) g := by
  rw [Sq] at h ⊢
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, Functor.map_comp, ← h]
  rw [← F.map_comp_assoc q.hom, q.hom_inv_id, F.map_id, Category.id_comp]

end Squares

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E] [BraidedCategory E]
  (F : C ⥤ D) [F.Braided] {X : C} {Y Y' : D} (e : F.obj X ≅ Y)

/-- The functor `F` carries the Habiro Hopf algebra `A` to the BP Hopf algebra `B`. -/
structure CarriesToBP (A : HabiroHopfObj X) (B : BPHopfObj Y) : Prop where
  hopf : letI := A.hopf; letI := B.hopf; CarriesHopf F e
  copairing : Sq F (unitIso F) (tensorIso' F e e) A.copairing B.copairing
  ribbon : letI := B.hopf; Sq F (unitIso F) e A.ribbon (η[Y] ≫ B.ribbon.inv)
  ribbonInv : letI := B.hopf; Sq F (unitIso F) e A.ribbonInv (η[Y] ≫ B.ribbon.hom)

variable {F e} {e' : F.obj X ≅ Y'} {A : HabiroHopfObj X} {B : BPHopfObj Y}

/-- A functor that carries on the image. -/
theorem CarriesToBP.comp {G : D ⥤ E} [G.Braided] {Z : E} {i : G.obj Y ≅ Z} {K : BPHopfObj Z}
    (h : CarriesToBP F e A B) (h' : CarriesBP G i B K) :
    CarriesToBP (F ⋙ G) (G.mapIso e ≪≫ i) A K := by
  let := A.hopf
  let := B.hopf
  let := K.hopf
  refine ⟨h.hopf.comp h'.hopf, ?_, ?_, ?_⟩
  · rw [unitIso_comp, tensorIso'_comp]
    exact sq_comp h.copairing h'.copairing
  · rw [unitIso_comp]
    exact sq_comp h.ribbon (Sq.comp G h'.hopf.one (Sq.symm G h'.ribbon))
  · rw [unitIso_comp]
    exact sq_comp h.ribbonInv (Sq.comp G h'.hopf.one h'.ribbon)

/-- The copairing of the image has an inverse pairing, the image of the pairing. -/
theorem CarriesToBP.exists_pairing (h : CarriesToBP F e A B) : ∃ p : Y ⊗ Y ⟶ 𝟙_ D,
    (λ_ Y).inv ≫ B.copairing ▷ Y ≫ (α_ Y Y Y).hom ≫ Y ◁ p ≫ (ρ_ Y).hom = 𝟙 Y ∧
      (ρ_ Y).inv ≫ Y ◁ B.copairing ≫ (α_ Y Y Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom = 𝟙 Y ∧
        Sq F (tensorIso' F e e) (unitIso F) A.pairing p := by
  have hp : Sq F (tensorIso' F e e) (unitIso F) A.pairing _ := Sq.mk F _
  exact ⟨_, Sq.eq F (Sq.comp F (Sq.leftUnitorInv F) (Sq.comp F
      (Sq.whiskerRight F (a₁ := e) h.copairing) (Sq.comp F (Sq.associator F) (Sq.comp F
        (Sq.whiskerLeft F (a := e) hp) (Sq.rightUnitor F))))) (Sq.id F) A.copairing_pairing,
    Sq.eq F (Sq.comp F (Sq.rightUnitorInv F) (Sq.comp F
      (Sq.whiskerLeft F (a := e) h.copairing) (Sq.comp F (Sq.associatorInv F) (Sq.comp F
        (Sq.whiskerRight F (a₁ := e) hp) (Sq.leftUnitor F))))) (Sq.id F) A.pairing_copairing, hp⟩

section Change

variable {G : E ⥤ D} [G.Braided] {Z : E} {H : BPHopfObj X} {K : BPHopfObj Y} {L : BPHopfObj Y'}

/-- The image of a BP Hopf algebra is factorizable if the functor identifies the sides of `(f)`. -/
theorem CarriesBP.isFactorizable_iff (h : CarriesBP F e H K) : K.IsFactorizable ↔
    F.map (H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom) = F.map H.cointegral := by
  have k : Sq F (unitIso F) e (H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom)
      (K.copairing ≫ K.integral ▷ Y ≫ (λ_ Y).hom) :=
    Sq.comp F h.copairing (Sq.comp F (Sq.whiskerRight F h.integral) (Sq.leftUnitor F))
  rw [BPHopfObj.IsFactorizable, ← cancel_epi (unitIso F).hom, ← k, ← h.cointegral, cancel_mono]

/-- The image of a BP Hopf algebra is anomaly-free if the functor identifies the sides of `(n)`. -/
theorem CarriesBP.isAnomalyFree_iff (h : CarriesBP F e H K) : K.IsAnomalyFree ↔
    F.map (H.hopf.toBimonObj.toMonObj.one ≫ H.ribbon.hom ≫ H.integral) = F.map (𝟙 (𝟙_ C)) := by
  let := H.hopf
  let := K.hopf
  have k : Sq F (unitIso F) (unitIso F) (η[X] ≫ H.ribbon.hom ≫ H.integral)
      (η[Y] ≫ K.ribbon.hom ≫ K.integral) :=
    Sq.comp F h.hopf.one (Sq.comp F h.ribbon h.integral)
  have i : Sq F (unitIso F) (unitIso F) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ D)) := Sq.id F
  rw [BPHopfObj.IsAnomalyFree, ← cancel_epi (unitIso F).hom, ← k, ← i, cancel_mono]

/-- A functor that carries a Habiro Hopf algebra to one image of a BP Hopf algebra carries it to
each of them. -/
theorem CarriesToBP.change {A : HabiroHopfObj Z} {g : G.obj Z ≅ Y} (h : CarriesBP F e H K)
    (h' : CarriesBP F e' H L) (k : CarriesToBP G g A K) :
    CarriesToBP G (g ≪≫ e.symm ≪≫ e') A L := by
  let := H.hopf
  let := K.hopf
  let := L.hopf
  let := A.hopf
  have u : unitIso G = unitIso G ≪≫ (unitIso F).symm ≪≫ unitIso F := by ext; simp
  have t : tensorIso' G (g ≪≫ e.symm ≪≫ e') (g ≪≫ e.symm ≪≫ e') =
      tensorIso' G g g ≪≫ (tensorIso' F e e).symm ≪≫ tensorIso' F e' e' := by
    ext
    simp [tensorIso']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [t]
    exact sq_change h.hopf.mul h'.hopf.mul k.hopf.mul
  · rw [u]
    exact sq_change h.hopf.one h'.hopf.one k.hopf.one
  · rw [t]
    exact sq_change h.hopf.comul h'.hopf.comul k.hopf.comul
  · rw [u]
    exact sq_change h.hopf.counit h'.hopf.counit k.hopf.counit
  · exact sq_change h.hopf.antipode h'.hopf.antipode k.hopf.antipode
  · rw [u, t]
    exact sq_change h.copairing h'.copairing k.copairing
  · rw [u]
    exact sq_change (Sq.comp F h.hopf.one (Sq.symm F h.ribbon))
      (Sq.comp F h'.hopf.one (Sq.symm F h'.ribbon)) k.ribbon
  · rw [u]
    exact sq_change (Sq.comp F h.hopf.one h.ribbon) (Sq.comp F h'.hopf.one h'.ribbon) k.ribbonInv

end Change

/-- A functor that carries a Habiro Hopf algebra carries as well the isomorphic one whose structure
morphisms are read through an automorphism of the object. -/
theorem CarriesToBP.exists_conj (h : CarriesToBP F e A B) (u : X ≅ X) : letI := A.hopf
    ∃ A' : HabiroHopfObj X, A'.HasStructureMaps ((u.inv ⊗ₘ u.inv) ≫ μ[X] ≫ u.hom) (η[X] ≫ u.hom)
      (u.inv ≫ Δ[X] ≫ (u.hom ⊗ₘ u.hom)) (u.inv ≫ ε[X]) (u.inv ≫ 𝒮[X] ≫ u.hom)
      (u.inv ≫ A.antipodeInv ≫ u.hom) (A.copairing ≫ (u.hom ⊗ₘ u.hom))
      ((u.inv ⊗ₘ u.inv) ≫ A.pairing) (A.ribbon ≫ u.hom) (A.ribbonInv ≫ u.hom) ∧
        CarriesToBP F (F.mapIso u.symm ≪≫ e) A' B := by
  obtain ⟨A', hA'⟩ := A.exists_conj u
  refine ⟨A', hA', ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -, h₇, -, h₉, h₁₀⟩ := hA'
  have i : unitIso F = F.mapIso (Iso.refl (𝟙_ C)).symm ≪≫ unitIso F := by ext; simp
  have t : tensorIso' F (F.mapIso u.symm ≪≫ e) (F.mapIso u.symm ≪≫ e) =
      F.mapIso (u ⊗ᵢ u).symm ≪≫ tensorIso' F e e := by
    ext
    simp [tensorIso', ← tensorHom_comp_tensorHom, Functor.OplaxMonoidal.δ_natural_assoc]
  have l {f g : 𝟙_ C ⟶ X} (h : f = g ≫ u.hom) : f = (Iso.refl (𝟙_ C)).inv ≫ g ≫ u.hom := by simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := h.hopf
    let := A'.hopf
    let := B.hopf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [t, h₁]
      exact sq_conj m₁ (u ⊗ᵢ u) u
    · rw [i, l h₂]
      exact sq_conj m₂ (Iso.refl _) u
    · rw [t, h₃]
      exact sq_conj m₃ u (u ⊗ᵢ u)
    · have k := sq_conj m₄ u (Iso.refl _)
      rw [← i, Iso.refl_hom, Category.comp_id, ← h₄] at k
      exact k
    · rw [h₅]
      exact sq_conj m₅ u u
  · have k := sq_conj h.copairing (Iso.refl _) (u ⊗ᵢ u)
    rw [← i, ← t, Iso.refl_inv, Category.id_comp, tensorIso_hom, ← h₇] at k
    exact k
  · rw [i, l h₉]
    exact sq_conj h.ribbon (Iso.refl _) u
  · rw [i, l h₁₀]
    exact sq_conj h.ribbonInv (Iso.refl _) u

/-- The antipode makes an isomorphic Habiro Hopf algebra whose pairing crosses its factors. -/
theorem CarriesToBP.exists_crossed (h : CarriesToBP F e A B) :
    ∃ (A' : HabiroHopfObj X) (e' : F.obj X ≅ Y), A'.pairing = (β_ X X).hom ≫ A.pairing ∧
      CarriesToBP F e' A' B := by
  let := A.hopf
  obtain ⟨A', ⟨-, -, -, -, -, -, -, hp, -⟩, k⟩ := h.exists_conj A.antipodeIso
  refine ⟨A', _, hp.trans ?_, k⟩
  nth_rw 1 [← A.pairing_reversal]
  simp [A.antipodeInv_antipode]

/-- Some functor carries the generating BP Hopf algebra of the quotient by `(f)` and `(n)` to the
pairs of elements of a group. -/
theorem exists_carriesBP_pairs {K : BPHopfObj FreeFactorizableBPHopfCat.gen}
    (hK : FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K)
    (G : Type) [Group G] : ∃ (Ψ : FreeFactorizableBPHopfCat ⥤ CrossedSetRel G) (_ : Ψ.Braided)
      (i : Ψ.obj FreeFactorizableBPHopfCat.gen ≅ CrossedSetRel.pairs G),
      CarriesBP Ψ i K (CrossedSetRel.pairBP G) := by
  obtain ⟨Ψ, _, hΨ⟩ := FreeFactorizableBPHopfCat.exists_isMappedTo (CrossedSetRel.pairBP G)
    (CrossedSetRel.pairBP_isFactorizable G) (CrossedSetRel.pairBP_isAnomalyFree G)
  obtain ⟨_, h₁⟩ := (isMappedTo_iff _).1 hK
  obtain ⟨_, h₂⟩ := (isMappedTo_iff _).1 hΨ
  exact ⟨Ψ, inferInstance, _, h₁.of_comp h₂⟩

end StatementNotions
