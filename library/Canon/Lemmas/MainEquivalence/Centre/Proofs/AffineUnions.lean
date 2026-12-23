import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DModCoproduct
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.Homotopy

/-!
# Crystals on a finite disjoint union of affine spaces

Crystals on a finite disjoint union are families of crystals, and inverse image along a contraction
is fully faithful.  So maps between two crystals on a finite disjoint union of affine spaces that
come from the point are families of maps, read at one point of each component.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_pieces`: prestacks covered by disjoint pieces.
* `SatakeTheory.MainEquivalence.bijective_map_evalAlgHom`: finite products of algebras.
* `SatakeTheory.MainEquivalence.full_and_faithful_algHomPullback_of_contraction`: contractions.
* `SatakeTheory.MainEquivalence.bijective_map_affineSpaces`: finite disjoint unions of affine spaces.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

/-- A homomorphism out of a product that takes one of the idempotents to one comes from this
factor. -/
theorem exists_comp_evalAlgHom_eq {k Γ R : Type*} [CommRing k] [DecidableEq Γ] {A : Γ → Type*}
    [∀ γ, CommRing (A γ)] [∀ γ, Algebra k (A γ)] [CommRing R] [Algebra k R]
    (f : (∀ γ, A γ) →ₐ[k] R) {γ : Γ} (h : f (Pi.single γ 1) = 1) :
    ∃ g : A γ →ₐ[k] R, g.comp (Pi.evalAlgHom k A γ) = f := by
  have hf (x : ∀ γ, A γ) : f (Pi.single γ (x γ)) = f x := by
    rw [← mul_one (f x), ← h, ← map_mul, ← Pi.single_mul_right, mul_one]
  refine ⟨AlgHom.ofLinearMap (f.toLinearMap ∘ₗ LinearMap.single k A γ) h fun a b => ?_,
    AlgHom.ext hf⟩
  exact (congrArg f (Pi.single_mul γ a b)).trans (map_mul f _ _)

variable {k : Type u} [Field k] [CharZero k]

/-- **Inverse image of crystals along a contraction** is fully faithful. -/
theorem full_and_faithful_algHomPullback_of_contraction {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {g : A →ₐ[k] B} {s : B →ₐ[k] A} {h : B →ₐ[k] Polynomial B}
    (hs : s.comp g = AlgHom.id k A)
    (hg : h.comp g = (IsScalarTower.toAlgHom k B (Polynomial B)).comp g)
    (h₁ : ((Polynomial.aeval (1 : B)).restrictScalars k).comp h = AlgHom.id k B)
    (h₀ : ((Polynomial.aeval (0 : B)).restrictScalars k).comp h = g.comp s) :
    (algHomPullback (deRhamSpec k) g).Full ∧ (algHomPullback (deRhamSpec k) g).Faithful := by
  have : (algHomPullback (deRhamSpec k) (IsScalarTower.toAlgHom k B (Polynomial B))).Full :=
    ⟨(bijective_algHomPullback_polynomial _ _).2⟩
  have hp (b : B) : ((Polynomial.aeval b).restrictScalars k).comp
      (IsScalarTower.toAlgHom k B (Polynomial B)) = AlgHom.id k B :=
    AlgHom.ext fun a => Polynomial.aeval_C b a
  exact Functor.full_and_faithful_of_homotopy (eqToIso (algHomPullback_retraction _ hs))
    (eqToIso (algHomPullback_comm _ hg)) (eqToIso (algHomPullback_comm _ h₀))
    (eqToIso (algHomPullback_retraction _ (hp 0))) (eqToIso (algHomPullback_retraction _ h₁))
    (eqToIso (algHomPullback_retraction _ (hp 1)))

variable (k) in
/-- **Crystals on affine space** that are pulled back from the point are complexes of vector
spaces. -/
theorem full_and_faithful_algHomPullback_mvPolynomial (r : ℕ) :
    (algHomPullback (deRhamSpec k) (Algebra.ofId k (MvPolynomial (Fin r) k))).Full ∧
      (algHomPullback (deRhamSpec k) (Algebra.ofId k (MvPolynomial (Fin r) k))).Faithful := by
  refine full_and_faithful_algHomPullback_of_contraction (s := MvPolynomial.aeval 0)
    (h := MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) ?_ ?_
  · exact MvPolynomial.algHom_ext fun i => by simp
  · exact MvPolynomial.algHom_ext fun i => by simp

variable {Γ : Type u} [Finite Γ]

/-- **Maps of crystals on a prestack covered by finitely many disjoint pieces** are families of maps
on the pieces. -/
theorem bijective_map_pieces {X' : Γ → ClassicalPrestack k} {X : ClassicalPrestack k}
    (F : ∀ γ, (X' γ).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (hff : ∀ i (z z' : (X' i).obj), Nontrivial ((X' i).p.obj z') →
      Function.Bijective ((F i).map : (z ⟶ z') → ((F i).obj z ⟶ (F i).obj z')))
    (hdisj : ∀ i j (z : (X' i).obj) (z' : (X' j).obj),
      Nontrivial ((X' j).p.obj z') → Nonempty ((F i).obj z ⟶ (F j).obj z') → i = j)
    (hcov : ∀ a : X.obj, ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (l : Fin n) (b : X.obj) (φ : a ⟶ b),
        (X.p.map φ).hom (e l) = 1 → ∃ i z, Nonempty ((F i).obj z ⟶ b))
    (M N : Prestack.qcohHo.obj (op X.deRham)) :
    Function.Bijective fun (f : M ⟶ N) (γ : Γ) =>
      (Prestack.sheafPullback (deRhamMap (F γ))).map f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
  have := fun W : Prestack k => Prestack.quasicategory_qcoh W
  have h := isEquivalence_piLift_dmodPullback (fun i : ULift.{u + 1} (Fin n) => F (e.symm i.down))
    (fun i z z' _ => hff _ z z')
    (fun i j z z' _ h h' => ULift.down_injective (e.symm.injective (hdisj _ _ z z' h h')))
    fun a _ => by
      obtain ⟨m, d, hd, hb⟩ := hcov a
      refine ⟨m, d, hd, fun l b φ _ h => ?_⟩
      obtain ⟨i, z, hz⟩ := hb l b φ h
      obtain ⟨j, rfl⟩ := e.symm.surjective i
      exact ⟨⟨j⟩, z, hz⟩
  let Q (i : Fin n) : SSet.{u + 1} := (Prestack.QCoh (X' (e.symm i)).deRham : SSet.{u + 1})
  let r : (∏ᶜ fun i : ULift.{u + 1} (Fin n) => Q i.down) ⟶ ∏ᶜ Q :=
    Pi.lift fun i => Pi.π (fun i : ULift.{u + 1} (Fin n) => Q i.down) (ULift.up i)
  have : IsIso r := ⟨Pi.lift fun i => Pi.π _ i.down, Pi.hom_ext _ _ fun _ => by simp [r],
    Pi.hom_ext _ _ fun _ => by simp [r]⟩
  have hr : (Pi.lift fun i : ULift.{u + 1} (Fin n) =>
      ClassicalPrestack.dmodPullback (F (e.symm i.down))) ≫ r =
      Pi.lift fun i => ClassicalPrestack.dmodPullback (F (e.symm i)) :=
    Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π]
  let P := CategoryTheory.Functor.pi' fun i => Prestack.sheafPullback (deRhamMap (F (e.symm i)))
  have hP : P.IsEquivalence := InfinityCat.isEquivalence_pi'_of_isEquivalence_pi_lift
    (hr ▸ h.comp (InfinityCat.isEquivalence_of_isIso r))
  refine ⟨fun f g h => P.map_injective (funext fun i => congrFun h (e.symm i)), fun w => ?_⟩
  obtain ⟨f, hf⟩ := P.map_surjective (X := M) (Y := N) fun i => w (e.symm i)
  refine ⟨f, funext fun γ => ?_⟩
  obtain ⟨i, rfl⟩ := e.symm.surjective γ
  exact congrFun hf i

/-- **Crystals on a finite disjoint union of affine schemes** have families of maps. -/
theorem bijective_map_evalAlgHom (A : Γ → Type u) [∀ γ, CommRing (A γ)] [∀ γ, Algebra k (A γ)]
    (M N : AlgSheaves (deRhamSpec k) (∀ γ, A γ)) : Function.Bijective fun (f : M ⟶ N) (γ : Γ) =>
      (algHomPullback (deRhamSpec k) (Pi.evalAlgHom k A γ)).map f := by
  classical
  have := Fintype.ofFinite Γ
  let S := algSpec (CommRingCat.of k)
  let q (γ : Γ) : CommAlgCat.of k (∀ γ, A γ) ⟶ CommAlgCat.of k (A γ) :=
    CommAlgCat.ofHom (Pi.evalAlgHom k A γ)
  have hlift {R B : CommAlgCat.{u} k} (x : S.obj (op R) ⟶ S.obj (op B)) :
      ∃ f : B →ₐ[k] R, S.map (CommAlgCat.ofHom f).op = x :=
    let ⟨f, hf⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_surjective x
    ⟨f.unop.hom, hf⟩
  have heq {R R' B B' C : CommAlgCat.{u} k} {f : R ⟶ R'} {x : B →ₐ[k] R} {x' : B' →ₐ[k] R'}
      {p : C ⟶ B} {p' : C ⟶ B'}
      (h : S.map f.op ≫ S.map (CommAlgCat.ofHom x).op ≫ S.map p.op =
        S.map (CommAlgCat.ofHom x').op ≫ S.map p'.op) (c : C) :
      f.hom (x (p.hom c)) = x' (p'.hom c) := by
    rw [← S.map_comp, ← S.map_comp, ← S.map_comp] at h
    exact congrArg (fun t => t.unop.hom c)
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective h)
  have hcomp {R R' B : CommAlgCat.{u} k} {f : R ⟶ R'} {x : B →ₐ[k] R} {x' : B →ₐ[k] R'}
      (h : x' = f.hom.comp x) :
      S.map f.op ≫ S.map (CommAlgCat.ofHom x).op = S.map (CommAlgCat.ofHom x').op := by
    rw [← S.map_comp, h]
    rfl
  have hfac {R R' : CommAlgCat.{u} k} (x : (∀ γ, A γ) →ₐ[k] R) (f : R ⟶ R') {i : Γ}
      (h : f.hom (x (Pi.single i 1)) = 1) :
      ∃ y, y ≫ S.map (q i).op = S.map f.op ≫ S.map (CommAlgCat.ofHom x).op := by
    obtain ⟨g, hg⟩ := exists_comp_evalAlgHom_eq (f.hom.comp x) h
    refine ⟨S.map (CommAlgCat.ofHom g).op, ?_⟩
    rw [← S.map_comp, ← S.map_comp]
    exact congrArg (fun t => S.map (CommAlgCat.ofHom t).op) hg
  refine bijective_map_pieces (fun γ => ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
    (S.map (q γ).op))) ?_ ?_ ?_ M N
  · rintro i ⟨R, x⟩ ⟨R', x'⟩ -
    refine ⟨fun f g h => CategoryOfElements.ext _ _ _ ?_, fun f => ⟨⟨f.1, ?_⟩, rfl⟩⟩
    · have h' := congrArg Subtype.val h
      exact h'
    · obtain ⟨x, rfl⟩ := hlift x
      obtain ⟨x', rfl⟩ := hlift x'
      have h : x' = f.1.hom.comp x := AlgHom.ext fun a =>
        (congrArg x' (Pi.single_eq_same i a)).symm.trans ((heq f.2 (Pi.single i a)).symm.trans
          (congrArg (fun a => f.1.hom (x a)) (Pi.single_eq_same i a)))
      exact hcomp h
  · rintro i j ⟨R, x⟩ ⟨R', x'⟩ hz ⟨f⟩
    obtain ⟨x, rfl⟩ := hlift x
    obtain ⟨x', rfl⟩ := hlift x'
    have h : f.1.hom (x (Pi.single i 1 i)) = x' (Pi.single i 1 j) := heq f.2 (Pi.single i 1)
    by_contra hij
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' hij, map_zero, map_one] at h
    have : Nontrivial R' := hz
    exact (one_ne_zero : (1 : R') ≠ 0) ((map_one f.1.hom).symm.trans h)
  · rintro ⟨R, x⟩
    obtain ⟨x, rfl⟩ := hlift x
    refine ⟨_, fun l => x (Pi.single ((Fintype.equivFin Γ).symm l) 1), ?_, ?_⟩
    · exact ((CompleteOrthogonalIdempotents.equiv (Fintype.equivFin Γ).symm).2
        (CompleteOrthogonalIdempotents.single A)).map x.toRingHom
    · rintro l ⟨R', x'⟩ φ h
      let f : R ⟶ R' := φ.1
      have hf : S.map f.op ≫ S.map (CommAlgCat.ofHom x).op = x' := φ.2
      obtain ⟨y, hy⟩ := hfac x f h
      exact ⟨_, ⟨R', y⟩, ⟨eqToHom (congrArg (Sigma.mk R') (hy.trans hf))⟩⟩

/-- **Crystals on a finite disjoint union of affine spaces**: maps between two of them that come
from the point are families of maps, read at one point of each component. -/
theorem bijective_map_affineSpaces [DecidableEq Γ] {r : ℕ}
    {i : Γ → ((Γ → MvPolynomial (Fin r) k) →ₐ[k] k)} (hi : ∀ γ, i γ (Pi.single γ 1) = 1)
    (M N : AlgSheaves (deRhamSpec k) k) : Function.Bijective fun
      (f : (algHomPullback (deRhamSpec k) (Algebra.ofId k (Γ → MvPolynomial (Fin r) k))).obj M ⟶
        (algHomPullback (deRhamSpec k) (Algebra.ofId k (Γ → MvPolynomial (Fin r) k))).obj N) γ =>
      (algHomPullback (deRhamSpec k) (i γ)).map f := by
  let J := algHomPullback (deRhamSpec k) (Algebra.ofId k (Γ → MvPolynomial (Fin r) k))
  let P (γ : Γ) := algHomPullback (deRhamSpec k)
    (Pi.evalAlgHom k (fun _ : Γ => MvPolynomial (Fin r) k) γ)
  choose g hg using fun γ => exists_comp_evalAlgHom_eq (i γ) (hi γ)
  let Q (γ : Γ) := algHomPullback (deRhamSpec k) (g γ)
  obtain ⟨h₁, h₂⟩ := full_and_faithful_algHomPullback_mvPolynomial k r
  have hP (γ : Γ) : J ⋙ P γ =
      algHomPullback (deRhamSpec k) (Algebra.ofId k (MvPolynomial (Fin r) k)) :=
    (algHomPullback_comp _ _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))
  have hQ (γ : Γ) : (J ⋙ P γ) ⋙ Q γ = 𝟭 _ := by
    rw [hP]
    exact algHomPullback_retraction _ (Subsingleton.elim _ _)
  have key (E : ∀ _ : Γ, AlgSheaves (deRhamSpec k) (Γ → MvPolynomial (Fin r) k) ⥤
      AlgSheaves (deRhamSpec k) k) (hE : ∀ γ, E γ = P γ ⋙ Q γ) :
      Function.Bijective fun (f : J.obj M ⟶ J.obj N) γ => (E γ).map f := by
    obtain rfl : E = fun γ => P γ ⋙ Q γ := funext hE
    have hb (γ : Γ) : Function.Bijective fun f : (P γ).obj (J.obj M) ⟶ (P γ).obj (J.obj N) =>
        (Q γ).map f := by
      have : (J ⋙ P γ).Full := hP γ ▸ h₁
      have : (J ⋙ P γ).Faithful := hP γ ▸ h₂
      have : ((J ⋙ P γ) ⋙ Q γ).Full := hQ γ ▸ inferInstance
      have : ((J ⋙ P γ) ⋙ Q γ).Faithful := hQ γ ▸ inferInstance
      have h : Function.Bijective fun f : M ⟶ N => (J ⋙ P γ).map f :=
        ⟨(J ⋙ P γ).map_injective, (J ⋙ P γ).map_surjective⟩
      have h' : Function.Bijective fun f : M ⟶ N => ((J ⋙ P γ) ⋙ Q γ).map f :=
        ⟨((J ⋙ P γ) ⋙ Q γ).map_injective, ((J ⋙ P γ) ⋙ Q γ).map_surjective⟩
      exact (Function.Bijective.of_comp_iff _ h).1 h'
    exact (Equiv.piCongrRight fun γ => Equiv.ofBijective _ (hb γ)).bijective.comp
      (bijective_map_evalAlgHom _ _ _)
  exact key _ fun γ => (congrArg _ (hg γ).symm).trans (algHomPullback_comp _ _ _)

end SatakeTheory.MainEquivalence

end
