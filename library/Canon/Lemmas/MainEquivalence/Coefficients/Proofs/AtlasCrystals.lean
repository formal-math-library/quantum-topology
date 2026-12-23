import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineTorsors
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.MainEquivalence.FreeAtlas

/-!
# Crystals on a free atlas

The maps from a free atlas to the objects of a prestack in groupoids are a torsor under an affine
space: the coordinates of a map are those of the coproduct of two copies of the atlas. So pullback
of crystals to the atlas is fully faithful.

## Main definitions

* `MainEquivalence.sliceToPointsProj`: the maps out of an object and the points of its algebra.

## Main results

* `MainEquivalence.IsFreeAtlas.exists_coordinates`: the coordinates.
* `MainEquivalence.IsFreeAtlas.full_and_faithful_pullbackCrystals`: the theorem.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite DerivedGeometry SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsPrestack elementsProj)
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp)
open LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {Q : ClassicalPrestack k} {z : Q.obj}

/-- The coproduct of an object and a free atlas. -/
theorem IsFreeAtlas.exists_coproduct (hz : IsFreeAtlas Q.p z) (a : Q.obj) :
    ∃ (c : Q.obj) (i : a ⟶ c) (j : z ⟶ c) (n : ℕ) (x : Fin n → Q.p.obj c),
      (∀ {b : Q.obj} (f : a ⟶ b) (m : z ⟶ b), ∃! χ : c ⟶ b, i ≫ χ = f ∧ j ≫ χ = m) ∧
        BunUnipotent.IsFreeExtension (Q.p.map i) x := by
  obtain ⟨c, hc, n, x, hx⟩ := hz a
  exact ⟨c.pt, c.inl, c.inr, n, x, fun f m => ⟨hc.desc (BinaryCofan.mk f m),
    ⟨hc.fac _ ⟨WalkingPair.left⟩, hc.fac _ ⟨WalkingPair.right⟩⟩, fun χ hχ =>
      BinaryCofan.IsColimit.hom_ext hc (hχ.1.trans
        (hc.fac (BinaryCofan.mk f m) ⟨WalkingPair.left⟩).symm)
          (hχ.2.trans (hc.fac (BinaryCofan.mk f m) ⟨WalkingPair.right⟩).symm)⟩, hx⟩

/-- Every object receives a map from a free atlas. -/
theorem IsFreeAtlas.nonempty_hom (hz : IsFreeAtlas Q.p z) (a : Q.obj) : Nonempty (z ⟶ a) := by
  obtain ⟨c, i, j, n, x, -, hx⟩ := hz.exists_coproduct a
  obtain ⟨h, ⟨hh, -⟩, -⟩ := hx (Q.p.obj a) (𝟙 _) 0
  obtain ⟨χ, -⟩ := ClassicalPrestack.existsUnique_factor Q i (𝟙 a) h
    (hh.trans (Q.p.map_id a).symm)
  exact ⟨j ≫ χ⟩

/-- The maps from a free atlas are a torsor under an affine space. -/
theorem IsFreeAtlas.exists_coordinates (hz : IsFreeAtlas Q.p z) :
    ∃ n : ℕ, Nonempty ((elementsPrestack Q (coyoneda.obj (op z))).p ⋙
      coyoneda.obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))) ≅
        CategoryOfElements.π (coyoneda.obj (op z)) ⋙ coyoneda.obj (op z)) := by
  obtain ⟨c, i, j, n, x, hc, hx⟩ := hz.exists_coproduct z
  choose d hd hu using fun (a : Q.obj) (f m : z ⟶ a) => hc f m
  let C := CommAlgCat.of k (MvPolynomial (Fin n) k)
  let τ {a : Q.obj} (f m : z ⟶ a) : C ⟶ Q.p.obj a :=
    CommAlgCat.ofHom (MvPolynomial.aeval fun t => (Q.p.map (d a f m)).hom (x t))
  have hτ {a : Q.obj} (f m : z ⟶ a) (t : Fin n) :
      (τ f m).hom (MvPolynomial.X t) = (Q.p.map (d a f m)).hom (x t) := MvPolynomial.aeval_X _ t
  have hτ' {a b : Q.obj} (f m : z ⟶ a) (g : a ⟶ b) :
      τ (f ≫ g) (m ≫ g) = τ f m ≫ Q.p.map g := by
    refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun t => ?_)
    rw [hτ, ← hu b _ _ (d a f m ≫ g) ⟨by rw [← Category.assoc, (hd a f m).1],
      by rw [← Category.assoc, (hd a f m).2]⟩, Q.p.map_comp]
    exact (congrArg (Q.p.map g).hom (hτ f m t)).symm
  have hb {a : Q.obj} (f : z ⟶ a) : Function.Bijective (τ f) := by
    refine ⟨fun m m' h => ?_, fun φ => ?_⟩
    · have hm (m : z ⟶ a) : Q.p.map i ≫ Q.p.map (d a f m) = Q.p.map f := by
        rw [← Q.p.map_comp, (hd a f m).1]
      have h₂ : Q.p.map (d a f m) = Q.p.map (d a f m') :=
        (hx _ (Q.p.map f) fun t => (Q.p.map (d a f m')).hom (x t)).unique
          ⟨hm m, fun t => (hτ f m t).symm.trans (h ▸ hτ f m' t)⟩ ⟨hm m', fun _ => rfl⟩
      rw [← (hd a f m).2, (ClassicalPrestack.existsUnique_factor Q i f (Q.p.map (d a f m'))
        (hm m')).unique ⟨h₂, (hd a f m).1⟩ ⟨rfl, (hd a f m').1⟩, (hd a f m').2]
    · obtain ⟨h, ⟨hh, hh'⟩, -⟩ := hx (Q.p.obj a) (Q.p.map f) fun t => φ.hom (MvPolynomial.X t)
      obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := ClassicalPrestack.existsUnique_factor Q i f h hh
      refine ⟨j ≫ χ, CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun t => ?_)⟩
      rw [hτ, ← hu a _ _ χ ⟨hχ', rfl⟩, hχ]
      exact hh' t
  let t : CategoryOfElements.π (coyoneda.obj (op z)) ⋙ coyoneda.obj (op z) ⟶
      (elementsPrestack Q (coyoneda.obj (op z))).p ⋙ coyoneda.obj (op C) :=
    { app e := TypeCat.ofHom (τ e.2)
      naturality e e' f := ConcreteCategory.hom_ext _ _ fun m =>
        (congrArg (τ · _) f.2.symm).trans (hτ' e.2 m f.1) }
  have (e : (coyoneda.obj (op z)).Elements) : IsIso (t.app e) :=
    (isIso_iff_bijective _).2 (hb e.2)
  have := NatIso.isIso_of_isIso_app t
  exact ⟨n, ⟨(asIso t).symm⟩⟩

/-- A map out of `z` factors through the pushforward of `z` to the algebra of its end. -/
theorem existsUnique_hom_pointLift {a : Q.obj} (f : z ⟶ a) :
    ∃! χ : pointLift z ⟨Q.p.obj a, Q.p.map f⟩ ⟶ a,
      Q.p.map χ = eqToHom (obj_pointLift z _) ∧ pointLiftHom z _ ≫ χ = f :=
  ClassicalPrestack.existsUnique_factor Q _ _ _
    ((congrArg (· ≫ eqToHom _) (map_pointLiftHom z _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (Q.p.map f ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))))

/-- Two maps out of the pushforward of `z` agree if they do so on algebras and on `z`. -/
theorem hom_ext_pointLift {a : (coyoneda.obj (op (Q.p.obj z))).Elements} {b : Q.obj}
    {χ χ' : pointLift z a ⟶ b} (h : Q.p.map χ = Q.p.map χ')
    (h' : pointLiftHom z a ≫ χ = pointLiftHom z a ≫ χ') : χ = χ' :=
  (ClassicalPrestack.existsUnique_factor Q (pointLiftHom z a) _ (Q.p.map χ')
    (Q.p.map_comp _ _).symm).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- The points of the algebra of `z` carry the maps out of `z` to their ends. -/
def sliceToPointsProj (z : Q.obj) : (sliceToPoints z).comp (pointsTo z) ⟶
    elementsProj Q (coyoneda.obj (op z)) where
  app s := (existsUnique_hom_pointLift s.2).choose
  naturality s s' f := by
    obtain ⟨h₁, h₂⟩ := (existsUnique_hom_pointLift s.2).choose_spec.1
    obtain ⟨h₁', h₂'⟩ := (existsUnique_hom_pointLift s'.2).choose_spec.1
    obtain ⟨h₃, h₄⟩ := (existsUnique_pointLiftMap z ((sliceToPoints z).map f)).choose_spec.1
    refine hom_ext_pointLift ((Q.p.map_comp _ _).trans ?_) ?_
    · refine (congrArg₂ (· ≫ ·) h₃ h₁').trans (Eq.trans ?_ ((Q.p.map_comp _ _).trans
        (congrArg (· ≫ Q.p.map f.1) h₁)).symm)
      refine (Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (Q.p.map f.1 ≫ ·) (eqToHom_trans _ _)).trans
        (Category.comp_id _))
    · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans h₂')).trans
        (f.2.symm.trans ((congrArg (· ≫ f.1) h₂).symm.trans (Category.assoc _ _ _)))
  isHomLift' s := isHomLift_id_of_map_eq _ (obj_pointLift z _) rfl
    (existsUnique_hom_pointLift s.2).choose_spec.1.1

/-- **Pullback of crystals to a free atlas** is fully faithful. -/
theorem IsFreeAtlas.full_and_faithful_pullbackCrystals [CharZero k] (hz : IsFreeAtlas Q.p z) :
    (pullbackCrystals (pointsTo z)).Full ∧ (pullbackCrystals (pointsTo z)).Faithful := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := Prestack.quasicategory_qcoh Q.deRham
  have := Prestack.quasicategory_qcoh (sliceBase z).deRham
  let p := elementsProj Q (coyoneda.obj (op z))
  let F := sheafPullback (deRhamMap (pointsTo z))
  let G := sheafPullback (deRhamMap (sliceToPoints z))
  have : G.IsEquivalence :=
    (isPointwiseEquivalence_deRhamMap_sliceToPoints z).isEquivalence_qcohHo_map
  obtain ⟨i⟩ : Nonempty (sheafPullback (deRhamMap ((sliceToPoints z).comp (pointsTo z))) ≅
      sheafPullback (deRhamMap p)) :=
    (LanglandsTheory.areNaturallyEquivalent_underlyingPullback_deRhamMap
      (sliceToPointsProj z)).nonempty_iso_hoFunctor
  rw [LanglandsTheory.Hecke.deRhamMap_comp, sheafPullback_comp] at i
  obtain ⟨n, ⟨η⟩⟩ := hz.exists_coordinates
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_elementsProj hz.nonempty_hom η
  have : (F ⋙ G).Full := .of_iso i.symm
  have : (F ⋙ G).Faithful := .of_iso i.symm
  exact ⟨Functor.Full.of_comp_faithful F G, Functor.Faithful.of_comp F G⟩

end MainEquivalence

end
