import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.Hopf.GeometricPoints

/-!
# Groups whose points are pairs of points

If the points of an affine group over every algebra are the pairs of points of two others, through
two homomorphisms, then the pair of the homomorphisms is an isomorphism of schemes.

## Main results

* `SatakeTheory.Tori.isIso_lift_algHomEquivSpec`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  DerivedGeometry HopfAlgebra

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  {π₁ : H₁ →ₐc[k] H} {π₂ : H₂ →ₐc[k] H}

/-- Pairs of maps of algebras from pairs of points. -/
theorem bijective_algHom_pair
    (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : Points k H R =>
      (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p)) (R : CommAlgCat.{u} k) :
    Function.Bijective fun f : H →ₐ[k] R =>
      (f.comp (π₁ : H₁ →ₐ[k] H), f.comp (π₂ : H₂ →ₐ[k] H)) := by
  constructor
  · intro f g h
    have h' : HopfPoint.ofAlgHom f = HopfPoint.ofAlgHom g := (hπ R).1 (Prod.ext
      (HopfPoint.ext fun a => AlgHom.congr_fun (congrArg Prod.fst h) a)
      (HopfPoint.ext fun a => AlgHom.congr_fun (congrArg Prod.snd h) a))
    exact congrArg (fun p => p.1.ofConv) h'
  · rintro ⟨f₁, f₂⟩
    obtain ⟨p, hp⟩ := (hπ R).2 (HopfPoint.ofAlgHom f₁, HopfPoint.ofAlgHom f₂)
    exact ⟨p.1.ofConv, Prod.ext (congrArg (fun q => q.1.1.ofConv) hp)
      (congrArg (fun q => q.2.1.ofConv) hp)⟩

/-- Maps of a scheme to the spectra of algebras are maps of algebras to its functions. -/
theorem exists_hom_spec (T : Over (Spec (CommRingCat.of k))) :
    ∃ (R : CommAlgCat.{u} k) (t : ∀ (A : Type u) [CommRing A] [HopfAlgebra k A], (A →ₐ[k] R) →
        (T ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)))),
      (∀ (A : Type u) [CommRing A] [HopfAlgebra k A], Function.Bijective (t A)) ∧
      ∀ (A B : Type u) [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
        (π : A →ₐ[k] B) (f : B →ₐ[k] R), t B f ≫ algHomEquivSpec π = t A (f.comp π) := by
  let adj := algΓAlgSpecAdjunction (CommRingCat.of k)
  refine ⟨((algΓ (CommRingCat.of k)).obj T).unop, fun A _ _ f =>
    adj.homEquiv T (op (CommAlgCat.of k A)) (CommAlgCat.ofHom f).op, fun A _ _ =>
    ⟨fun f g h => congrArg (fun t => t.unop.hom) ((adj.homEquiv T _).injective h), fun x =>
      ⟨((adj.homEquiv T (op (CommAlgCat.of k A))).symm x).unop.hom,
        (adj.homEquiv T (op (CommAlgCat.of k A))).apply_symm_apply x⟩⟩,
    fun A B _ _ _ _ π f => ?_⟩
  exact (adj.homEquiv_naturality_right (CommAlgCat.ofHom f).op (CommAlgCat.ofHom π).op).symm

/-- **The pair of two homomorphisms is an isomorphism** when it is one on points. -/
theorem isIso_lift_algHomEquivSpec
    (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : Points k H R =>
      (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p)) :
    IsIso (lift (algHomEquivSpec (π₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (π₂ : H₂ →ₐ[k] H))) := by
  refine isIso_of_yoneda_map_bijective _ fun T => ?_
  obtain ⟨R, t, ht, hn⟩ := exists_hom_spec T
  constructor
  · intro x y h
    obtain ⟨f, rfl⟩ := (ht H).2 x
    obtain ⟨g, rfl⟩ := (ht H).2 y
    have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ := congrArg (· ≫ snd _ _) h
    simp only [Category.assoc, lift_fst, lift_snd, hn] at h₁ h₂
    exact congrArg (t H) ((bijective_algHom_pair hπ R).1 (Prod.ext ((ht H₁).1 h₁) ((ht H₂).1 h₂)))
  · intro y
    obtain ⟨f₁, h₁⟩ := (ht H₁).2 (y ≫ fst _ _)
    obtain ⟨f₂, h₂⟩ := (ht H₂).2 (y ≫ snd _ _)
    obtain ⟨f, hf⟩ := (bijective_algHom_pair hπ R).2 (f₁, f₂)
    refine ⟨t H f, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · simp only [Category.assoc, lift_fst, hn, ← h₁]
      exact congrArg (t H₁) (congrArg Prod.fst hf)
    · simp only [Category.assoc, lift_snd, hn, ← h₂]
      exact congrArg (t H₂) (congrArg Prod.snd hf)

end SatakeTheory.Tori

end
