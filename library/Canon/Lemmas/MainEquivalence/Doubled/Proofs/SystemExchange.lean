import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.MainEquivalence.Doubled.ClassifyingHomotopies
import Canon.Lemmas.MainEquivalence.Doubled.Exchange
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.SystemWeights
import Canon.Lemmas.StatementNotions.HopfHomomorphism

/-!
# The exchange of local systems

Let `L` be a functor to derived stacks that makes prestacks universally into stacks.  A homomorphism
of groups gives a map of their local systems, and the homotopy of a point that conjugates two
homomorphisms gives one of their maps.

Let `M → G` be a homomorphism, `s` an automorphism of `M` that becomes conjugation by a point `w` of
`G`, and `M' → M` a homomorphism whose image `s` fixes.  Suppose that `w = g z g⁻¹` for a central
point `z` of `M` and a point `g` that commutes with `M'`.  Then `s` exchanges the inverse images of
sheaves along retractions to the local systems of `M'`, after the direct image to the local systems
of `G` and up to a conjugate of the action of `z`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.systemCylinder`: cylinders of local systems.
* `SatakeTheory.MainEquivalence.exists_systemExchange`: the exchange.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement HopfAlgebra PositiveGradedBialgebra
  _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {L : Over (animatedAlgebras k) ⥤ Prestack k} {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _}

/-- The stack of a group in the model `L`. -/
abbrev stackOf (L : Over (animatedAlgebras k) ⥤ Prestack k) (A : Type u) [CommRing A]
    [HopfAlgebra k A] : Prestack k :=
  L.obj (classifyingPoints k A)

/-- The map of local systems of a homomorphism, in the model `L`. -/
abbrev systemMap (L : Over (animatedAlgebras k) ⥤ Prestack k) {A B : Type u} [CommRing A]
    [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B) :
    localSystems X (stackOf L B) ⟶ localSystems X (stackOf L A) :=
  localSystemsMap X (L.map (classifyingPointsMap φ))

/-- Functoriality of the local systems in the model `L`. -/
theorem localSystemsMap_map_comp {A B C : Over (animatedAlgebras k)} {f : A ⟶ B} {g : B ⟶ C}
    {h : A ⟶ C} (e : f ≫ g = h) :
    localSystemsMap X (L.map f) ≫ localSystemsMap X (L.map g) = localSystemsMap X (L.map h) := by
  rw [← e, L.map_comp, localSystemsMap_comp]

theorem localSystemsMap_map_id (A : Over (animatedAlgebras k)) :
    localSystemsMap X (L.map (𝟙 A)) = 𝟙 _ := by
  rw [L.map_id, localSystemsMap_id]

/-- The stack of a cylinder contracts onto its first end. -/
theorem areNaturallyEquivalentOver_stack (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A))
    (A : Over (animatedAlgebras k)) :
    AreNaturallyEquivalentOver (L.obj ((cylinder _).obj A)).proj
      (Hom.points (L.map (cylinder.π.app A) ≫ L.map (cylinder.ι₀.app A)))
      (Hom.points (𝟙 (L.obj ((cylinder _).obj A)))) := by
  have := animatedAlgebras.quasicategory k
  rw [← L.map_comp, ← L.map_id]
  refine (hη _).areNaturallyEquivalentOver (L.obj _).property (hη _).2.1
    (f := (L.map (cylinder.π.app A ≫ cylinder.ι₀.app A)).hom)
    (f' := (L.map (𝟙 ((cylinder _).obj A))).hom) ?_
  have h₁ : η.app ((cylinder _).obj A) ≫ (L.map (cylinder.π.app A ≫ cylinder.ι₀.app A)).hom =
      cylinder.π.app A ≫ cylinder.ι₀.app A ≫ η.app _ :=
    (η.naturality _).symm.trans (Category.assoc _ _ _)
  have h₂ : η.app ((cylinder _).obj A) ≫ (L.map (𝟙 ((cylinder _).obj A))).hom =
      η.app _ := (η.naturality _).symm.trans (Category.id_comp _)
  rw [h₁, h₂]
  exact cylinder.areNaturallyEquivalentOver (L.obj _).property _

variable {H A B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]

theorem classifyingPointsMap_comp (φ : H →ₐc[k] A) (ψ : A →ₐc[k] B) :
    classifyingPointsMap ψ ≫ classifyingPointsMap φ = classifyingPointsMap (ψ.comp φ) :=
  rfl

theorem classifyingHomotopy_congr {π₁ π₁' π₂ π₂' : H →ₐc[k] A} {p₁ p₂ : H →ₐ[k] k}
    (h₁ : π₁.comp (pointConjugationHom p₁) = π₁') (h₂ : π₂.comp (pointConjugationHom p₂) = π₂')
    (hπ : π₁ = π₂) (hπ' : π₁' = π₂') (hp : p₁ = p₂) :
    classifyingHomotopy p₁ h₁ = classifyingHomotopy p₂ h₂ := by
  subst hπ hp hπ'
  rfl

end

variable {k : Type u} [Field k] [CharZero k]

/-- A space that contracts onto `A` is a cylinder on `A`. -/
def Cylinder.ofContraction {A C : Prestack k} (i₀ i₁ : A ⟶ C) (p : C ⟶ A) (h₀ : i₀ ≫ p = 𝟙 A)
    (h₁ : i₁ ≫ p = 𝟙 A)
    (h : AreNaturallyEquivalentOver C.proj (Hom.points (p ≫ i₀)) (Hom.points (𝟙 C))) :
    Cylinder (qcohHo (k := k)) A C where
  i₀ := i₀
  i₁ := i₁
  p := p
  i₀_p := h₀
  i₁_p := h₁
  isEquivalence := by
    obtain ⟨i⟩ := nonempty_inverseImage_iso h
    have i : pull qcohHo (p ≫ i₀) ≅ pull qcohHo (𝟙 C) := i
    exact (CategoryTheory.Equivalence.mk (pull qcohHo p) (pull qcohHo i₀)
      (eqToIso (by rw [← pull_comp, h₀, pull_id])) (eqToIso (pull_comp qcohHo _ _).symm ≪≫ i ≪≫
        eqToIso (pull_id qcohHo _))).isEquivalence_functor

variable {L : Over (animatedAlgebras k) ⥤ Prestack k} {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _}
  (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A)) (X : Over (Spec (CommRingCat.of k)))

/-- The cylinder of the local systems with values in the stack of `A`. -/
def systemCylinder (A : Over (animatedAlgebras k)) : Cylinder (qcohHo (k := k))
    (localSystems X (L.obj A)) (localSystems X (L.obj ((cylinder _).obj A))) :=
  .ofContraction (localSystemsMap X (L.map (cylinder.ι₀.app A)))
    (localSystemsMap X (L.map (cylinder.ι₁.app A))) (localSystemsMap X (L.map (cylinder.π.app A)))
    ((localSystemsMap_map_comp X (cylinder.ι₀_π A)).trans (localSystemsMap_map_id X A))
    ((localSystemsMap_map_comp X (cylinder.ι₁_π A)).trans (localSystemsMap_map_id X A))
    (by
      rw [← localSystemsMap_comp, ← localSystemsMap_id]
      exact areNaturallyEquivalentOver_localSystemsMap X (areNaturallyEquivalentOver_stack hη A))

variable {H A B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {ι : H →ₐc[k] B} {s : B →ₐc[k] B} {δ : B →ₐc[k] A}
  {w g : H →ₐ[k] k} {z : B →ₐ[k] k}

/-- **The exchange of local systems.** -/
theorem exists_systemExchange (hs : ι.comp (pointConjugationHom w) = s.comp ι)
    (hz : (BialgHom.id k B).comp (pointConjugationHom z) = BialgHom.id k B)
    (hw : z.comp ((ι.comp (pointConjugationHom g) : H →ₐc[k] B) : H →ₐ[k] B) = w)
    (hg : (δ.comp ι).comp (pointConjugationHom g) = δ.comp ι) (hδ : δ.comp s = δ)
    {R : qcohHo.obj (op (localSystems X (stackOf L B))) ⥤
      qcohHo.obj (op (localSystems X (stackOf L H)))} (a : pull qcohHo (systemMap X L ι) ⊣ R)
    {T : qcohHo.obj (op (localSystems X (stackOf L A))) ⥤
      qcohHo.obj (op (localSystems X (stackOf L B)))} (b : pull qcohHo (systemMap X L δ) ⊣ T) :
    ∃ α : 𝟭 (qcohHo.obj (op (localSystems X (stackOf L B)))) ⟶ 𝟭 _,
      (∀ E, HEq (α.app E) ((systemCylinder hη X (classifyingPoints k B)).transport.hom.app
        ((pull qcohHo (localSystemsMap X (L.map (classifyingHomotopy z hz)))).obj E))) ∧
      ∀ N, ∃ g : R.obj (T.obj N) ≅ R.obj (T.obj N), ∀ (q q' : localSystems X (stackOf L B) ⟶
        localSystems X (stackOf L A)) (hq : systemMap X L δ ≫ q = 𝟙 _)
        (hq' : systemMap X L δ ≫ q' = 𝟙 _), systemMap X L s ≫ q = q' →
          ∃ Θ : R.obj ((pull qcohHo q).obj N) ⟶ R.obj ((pull qcohHo q').obj N),
            Θ ≫ R.map (toDirectImage b hq' N) =
              R.map (toDirectImage b hq N) ≫ g.hom ≫ R.map (α.app (T.obj N)) ≫ g.inv := by
  obtain ⟨j, hj⟩ : ∃ j, j = ι.comp (pointConjugationHom g) := ⟨_, rfl⟩
  have e₁ : classifyingPointsMap δ ≫ classifyingPointsMap ι =
      classifyingPointsMap δ ≫ classifyingPointsMap j := by
    rw [classifyingPointsMap_comp, classifyingPointsMap_comp, hj, ← BialgHom.comp_assoc, hg]
  have e₂ : (cylinder _).map (classifyingPointsMap δ) ≫ classifyingHomotopy w hs =
      (cylinder _).map (classifyingPointsMap δ) ≫ classifyingHomotopy z hz ≫
        classifyingPointsMap j := by
    have h' : ((BialgHom.id k B).comp j).comp (pointConjugationHom (z.comp (j : H →ₐ[k] B))) =
        (BialgHom.id k B).comp j :=
      BialgHom.ext fun f => (StatementNotions.apply_pointConjugation j z f).trans
        (DFunLike.congr_fun hz (j f))
    rw [classifyingHomotopy_comp z hz j h', map_classifyingHomotopy, map_classifyingHomotopy]
    refine classifyingHomotopy_congr _ _ ?_ ?_ ?_
    · rw [hj, BialgHom.id_comp, ← BialgHom.comp_assoc, hg]
    · rw [hj, BialgHom.id_comp, ← BialgHom.comp_assoc, ← BialgHom.comp_assoc, hδ, hg]
    · rw [hj, hw]
  refine exists_exchange (systemCylinder hη X (classifyingPoints k B))
    (systemCylinder hη X (classifyingPoints k A)) (d := systemMap X L δ)
    (d' := localSystemsMap X (L.map ((cylinder _).map (classifyingPointsMap δ))))
    (s := systemMap X L s) (i := systemMap X L ι)
    (m := localSystemsMap X (L.map (classifyingHomotopy z hz)))
    (j := systemMap X L j) (h := localSystemsMap X (L.map (classifyingHomotopy w hs)))
    (f := localSystemsMap X (L.map (classifyingHomotopy (π := ι) g hj.symm)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
  · exact (localSystemsMap_map_comp X (cylinder.ι₀.naturality _).symm).trans
      (localSystemsMap_map_comp X rfl).symm
  · exact (localSystemsMap_map_comp X (cylinder.ι₁.naturality _).symm).trans
      (localSystemsMap_map_comp X rfl).symm
  · exact (localSystemsMap_map_comp X (cylinder.π.naturality _)).trans
      (localSystemsMap_map_comp X rfl).symm
  · exact localSystemsMap_map_comp X (ι₀_classifyingHomotopy w hs)
  · exact (localSystemsMap_map_comp X (ι₁_classifyingHomotopy w hs)).trans
      (localSystemsMap_map_comp X (classifyingPointsMap_comp ι s)).symm
  · exact localSystemsMap_map_comp X (ι₀_classifyingHomotopy g hj.symm)
  · exact localSystemsMap_map_comp X (ι₁_classifyingHomotopy g hj.symm)
  · exact (localSystemsMap_map_comp X (ι₀_classifyingHomotopy z hz)).trans
      (localSystemsMap_map_id X _)
  · exact (localSystemsMap_map_comp X (ι₁_classifyingHomotopy z hz)).trans
      (localSystemsMap_map_id X _)
  · exact localSystemsMap_map_comp X
      ((classifyingPointsMap_comp s δ).trans (congrArg classifyingPointsMap hδ))
  · exact (localSystemsMap_map_comp X e₁).trans (localSystemsMap_map_comp X rfl).symm
  · exact (localSystemsMap_map_comp X e₂).trans ((localSystemsMap_map_comp X rfl).symm.trans
      (congrArg _ (localSystemsMap_map_comp X rfl).symm))

end SatakeTheory.MainEquivalence

end
