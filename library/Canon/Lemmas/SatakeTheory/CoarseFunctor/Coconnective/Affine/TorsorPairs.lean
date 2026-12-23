import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.IndAffine

/-!
# Pairs of maps from two torsors on products with an affine scheme

Let `P` and `Q` be torsors over `B ⊗ O` and `C ⊗ O`.  For an algebra `A` consider torsors over
`A ⊗ O` with maps from `P` and `Q` over maps `B → A` and `C → A`, that is, isomorphisms of the base
changes of `P` and `Q`.  Their classes are an ind-affine functor of `A`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_pairClasses`: the functor of classes.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory
open HopfAlgebra (AffineTorsor)
open HopfAlgebra.AffineTorsor (isom pairing)

namespace SatakeTheory.CoarseFunctor

variable {k H O B C : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing O] [Algebra k O]
  [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- The map of products with the spectrum of `O` of a map of algebras. -/
abbrev mapTimes (O : Type u) [CommRing O] [Algebra k O] {A A' : Type u} [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] (f : A →ₐ[k] A') : A ⊗[k] O →ₐ[k] A' ⊗[k] O :=
  Algebra.TensorProduct.map f (AlgHom.id k O)

/-- Maps of products compose. -/
theorem mapTimes_apply_apply {A A' A'' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] [CommRing A''] [Algebra k A''] {f : A →ₐ[k] A'} {g : A' →ₐ[k] A''}
    {h : A →ₐ[k] A''} (e : g.comp f = h) (x : A ⊗[k] O) :
    mapTimes O h x = mapTimes O g (mapTimes O f x) := by
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, e, AlgHom.comp_id]

section Classes

variable {P : AffineTorsor k H (B ⊗[k] O)} {Q : AffineTorsor k H (C ⊗[k] O)}
  {P₁ Q₁ : AffineTorsor k H ((B ⊗[k] C) ⊗[k] O)}
  (i : AffineTorsor.Hom (mapTimes O Algebra.TensorProduct.includeLeft) P P₁)
  (j : AffineTorsor.Hom (mapTimes O Algebra.TensorProduct.includeRight) Q Q₁)
  {A : Type u} [CommRing A] [Algebra k A] {f : B →ₐ[k] A} {g : C →ₐ[k] A}
  {T : AffineTorsor k H (A ⊗[k] O)}

include i in
/-- A map from the first torsor extends to the product of the bases. -/
theorem existsUnique_extendLeft (g : C →ₐ[k] A) (u : AffineTorsor.Hom (mapTimes O f) P T) :
    ∃! u₁ : AffineTorsor.Hom (mapTimes O (Algebra.TensorProduct.productMap f g)) P₁ T,
      u₁.toAlgHom.comp i.toAlgHom = u.toAlgHom :=
  i.existsUnique_extend (mapTimes_apply_apply (Algebra.TensorProduct.productMap_left f g)) u

include j in
/-- A map from the second torsor extends to the product of the bases. -/
theorem existsUnique_extendRight (f : B →ₐ[k] A) (v : AffineTorsor.Hom (mapTimes O g) Q T) :
    ∃! v₁ : AffineTorsor.Hom (mapTimes O (Algebra.TensorProduct.productMap f g)) Q₁ T,
      v₁.toAlgHom.comp j.toAlgHom = v.toAlgHom :=
  j.existsUnique_extend (mapTimes_apply_apply (Algebra.TensorProduct.productMap_right f g)) v

/-- The point of two maps into one torsor: that of their extensions. -/
theorem exists_pairClass (u : AffineTorsor.Hom (mapTimes O f) P T)
    (v : AffineTorsor.Hom (mapTimes O g) Q T) :
    ∃ p : (pointsAlong k (B ⊗[k] C) O (isom P₁ Q₁)).obj (CommAlgCat.of k A),
      p.1.1 = Algebra.TensorProduct.productMap f g ∧
      ∀ (u₁ : AffineTorsor.Hom (mapTimes O (Algebra.TensorProduct.productMap f g)) P₁ T)
        (v₁ : AffineTorsor.Hom (mapTimes O (Algebra.TensorProduct.productMap f g)) Q₁ T),
        u₁.toAlgHom.comp i.toAlgHom = u.toAlgHom → v₁.toAlgHom.comp j.toAlgHom = v.toAlgHom →
        ∀ b, algebraMap (A ⊗[k] O) T.A (p.1.2 b) =
          pairing u₁.toAlgHom v₁.toAlgHom (u₁.algebraMap_eq v₁) b := by
  obtain ⟨u₁, -, hu₁⟩ := existsUnique_extendLeft i g u
  obtain ⟨v₁, -, hv₁⟩ := existsUnique_extendRight j f v
  obtain ⟨φ, hφ, -⟩ := AffineTorsor.existsUnique_point u₁ v₁
  have h := AffineTorsor.point_algebraMap u₁ v₁ hφ
  let p : (pointsAlong k (B ⊗[k] C) O (isom P₁ Q₁)).obj (CommAlgCat.of k A) :=
    ⟨(Algebra.TensorProduct.productMap f g, φ.toRingHom), h⟩
  refine ⟨p, rfl, fun u₂ v₂ hu₂ hv₂ b => ?_⟩
  have e := hu₁ u₂ hu₂
  have e' := hv₁ v₂ hv₂
  subst e e'
  exact hφ b

end Classes

variable [Algebra.FinitePresentation k H] [Algebra.FiniteType k O] [Algebra.FiniteType k B]
  [Algebra.FiniteType k C]

/-- **The classes of torsors with maps from two given ones** are an ind-affine functor: they are
natural, they determine the maps of algebras and, with the map from the first torsor, that from the
second, and every class occurs for every map from the first torsor. -/
theorem exists_pairClasses (P : AffineTorsor k H (B ⊗[k] O)) (Q : AffineTorsor k H (C ⊗[k] O)) :
    ∃ (F : CommAlgCat.{u} k ⥤ Type u) (cl : ∀ (A : CommAlgCat.{u} k) (f : B →ₐ[k] A) (g : C →ₐ[k] A)
        (T : AffineTorsor k H (A ⊗[k] O)), AffineTorsor.Hom (mapTimes O f) P T →
          AffineTorsor.Hom (mapTimes O g) Q T → F.obj A),
      IsIndAffine F ∧
      (∀ {A A' : CommAlgCat.{u} k} (a : A ⟶ A') {f g T f' g' T'} (u : AffineTorsor.Hom _ P T)
        (v : AffineTorsor.Hom _ Q T) (u' : AffineTorsor.Hom _ P T') (v' : AffineTorsor.Hom _ Q T')
        (t : AffineTorsor.Hom (mapTimes O a.hom) T T'), a.hom.comp f = f' → a.hom.comp g = g' →
          t.toAlgHom.comp u.toAlgHom = u'.toAlgHom → t.toAlgHom.comp v.toAlgHom = v'.toAlgHom →
          F.map a (cl A f g T u v) = cl A' f' g' T' u' v') ∧
      (∀ {A : CommAlgCat.{u} k} {f g T f' g' T'} (u : AffineTorsor.Hom _ P T)
        (v : AffineTorsor.Hom _ Q T) (u' : AffineTorsor.Hom _ P T') (v' : AffineTorsor.Hom _ Q T'),
          cl A f g T u v = cl A f' g' T' u' v' → f = f' ∧ g = g') ∧
      (∀ {A : CommAlgCat.{u} k} {f g T} (u : AffineTorsor.Hom _ P T)
        (v v' : AffineTorsor.Hom _ Q T), cl A f g T u v = cl A f g T u v' → v = v') ∧
      ∀ {A : CommAlgCat.{u} k} (p : F.obj A), ∃ (f : B →ₐ[k] A) (g : C →ₐ[k] A), ∀ T
        (u : AffineTorsor.Hom _ P T), ∃ v : AffineTorsor.Hom _ Q T, cl A f g T u v = p := by
  obtain ⟨P₁, ⟨i⟩⟩ : ∃ P₁, Nonempty (AffineTorsor.Hom
      (mapTimes O (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] C)) P P₁) :=
    ⟨_, ⟨P.baseChangeHom _⟩⟩
  obtain ⟨Q₁, ⟨j⟩⟩ : ∃ Q₁, Nonempty (AffineTorsor.Hom
      (mapTimes O (Algebra.TensorProduct.includeRight : C →ₐ[k] B ⊗[k] C)) Q Q₁) :=
    ⟨_, ⟨Q.baseChangeHom _⟩⟩
  have : Algebra.FinitePresentation ((B ⊗[k] C) ⊗[k] O) (isom P₁ Q₁) :=
    P₁.isTorsor.finitePresentation_isomAlgebra Q₁.isTorsor
  have : Algebra.FiniteType k (B ⊗[k] C) := .trans (S := B) inferInstance inferInstance
  have key (A : CommAlgCat.{u} k) (f : B →ₐ[k] A) (g : C →ₐ[k] A) (T : AffineTorsor k H (A ⊗[k] O))
    (u : AffineTorsor.Hom (mapTimes O f) P T) (v : AffineTorsor.Hom (mapTimes O g) Q T) :=
    exists_pairClass i j u v
  choose cl hcl hcl' using key
  refine ⟨pointsAlong k (B ⊗[k] C) O (isom P₁ Q₁), cl, isIndAffine_pointsAlong k _ O _, ?_, ?_, ?_,
    ?_⟩
  · intro A A' a f g T f' g' T' u v u' v' t hf' hg' hu' hv'
    obtain ⟨u₁, hu₁, -⟩ := existsUnique_extendLeft i g u
    obtain ⟨v₁, hv₁, -⟩ := existsUnique_extendRight j f v
    have e : a.hom.comp (Algebra.TensorProduct.productMap f g) =
        Algebra.TensorProduct.productMap f' g' := by
      subst hf' hg'
      ext <;> simp
    let u₁' : AffineTorsor.Hom (mapTimes O (Algebra.TensorProduct.productMap f' g')) P₁ T' :=
      t.comp u₁ (mapTimes_apply_apply e)
    let v₁' : AffineTorsor.Hom (mapTimes O (Algebra.TensorProduct.productMap f' g')) Q₁ T' :=
      t.comp v₁ (mapTimes_apply_apply e)
    obtain ⟨φ, hφ, -⟩ := AffineTorsor.existsUnique_point u₁ v₁
    refine Subtype.ext (Prod.ext ?_ (RingHom.ext fun b => AffineTorsor.injective_algebraMap T' ?_))
    · exact (congrArg a.hom.comp (hcl A f g T u v)).trans (e.trans (hcl A' f' g' T' u' v').symm)
    · refine Eq.trans ?_ (hcl' A' f' g' T' u' v' u₁' v₁' ?_ ?_ b).symm
      · have hb : (cl A f g T u v).1.2 b = φ b := AffineTorsor.injective_algebraMap T
          ((hcl' A f g T u v u₁ v₁ hu₁ hv₁ b).trans (hφ b).symm)
        exact (congrArg (fun x => algebraMap _ T'.A (mapTimes O a.hom x)) hb).trans
          (AffineTorsor.point_comp hφ t (g := u₁') (g' := v₁') rfl rfl b)
      · exact (AlgHom.comp_assoc ..).trans ((congrArg t.toAlgHom.comp hu₁).trans hu')
      · exact (AlgHom.comp_assoc ..).trans ((congrArg t.toAlgHom.comp hv₁).trans hv')
  · intro A f g T f' g' T' u v u' v' h
    have e : Algebra.TensorProduct.productMap f g = Algebra.TensorProduct.productMap f' g' :=
      (hcl A f g T u v).symm.trans ((congrArg (fun p => p.1.1) h).trans (hcl A f' g' T' u' v'))
    exact ⟨(Algebra.TensorProduct.productMap_left f g).symm.trans
      ((congrArg (AlgHom.comp · _) e).trans (Algebra.TensorProduct.productMap_left f' g')),
      (Algebra.TensorProduct.productMap_right f g).symm.trans
        ((congrArg (AlgHom.comp · _) e).trans (Algebra.TensorProduct.productMap_right f' g'))⟩
  · intro A f g T u v v' h
    obtain ⟨u₁, hu₁, -⟩ := existsUnique_extendLeft i g u
    obtain ⟨v₁, hv₁, -⟩ := existsUnique_extendRight j f v
    obtain ⟨v₂, hv₂, -⟩ := existsUnique_extendRight j f v'
    have hv : v₁ = v₂ := AffineTorsor.Hom.eq_of_point_eq (h := u₁) fun b =>
      (hcl' A f g T u v u₁ v₁ hu₁ hv₁ b).symm.trans
        ((congrArg (fun p => algebraMap _ T.A (p.1.2 b)) h).trans
          (hcl' A f g T u v' u₁ v₂ hu₁ hv₂ b))
    exact AffineTorsor.Hom.ext (hv₁.symm.trans
      ((congrArg (fun w => w.toAlgHom.comp j.toAlgHom) hv).trans hv₂))
  · intro A p
    let f : B →ₐ[k] A := p.1.1.comp Algebra.TensorProduct.includeLeft
    let g : C →ₐ[k] A := p.1.1.comp Algebra.TensorProduct.includeRight
    have e : Algebra.TensorProduct.productMap f g = p.1.1 :=
      Algebra.TensorProduct.ext' fun b c => by simp [f, g, ← map_mul]
    let φ : isom P₁ Q₁ →ₐ[k] A ⊗[k] O :=
      { p.1.2 with
        commutes' := fun c => by
          show p.1.2 (algebraMap k (isom P₁ Q₁) c) = _
          rw [IsScalarTower.algebraMap_apply k ((B ⊗[k] C) ⊗[k] O), p.2, AlgHom.commutes] }
    refine ⟨f, g, fun T u => ?_⟩
    obtain ⟨u₁, hu₁, -⟩ := existsUnique_extendLeft i g u
    obtain ⟨v₁, hv₁⟩ := AffineTorsor.exists_hom_of_point u₁ φ fun b =>
      (p.2 b).trans (congrArg (fun q => mapTimes O q b) e.symm)
    refine ⟨v₁.comp j (mapTimes_apply_apply (Algebra.TensorProduct.productMap_right f g)),
      Subtype.ext (Prod.ext ((hcl A f g T u _).trans e)
        (RingHom.ext fun b => AffineTorsor.injective_algebraMap T ?_))⟩
    exact (hcl' A f g T u _ u₁ v₁ hu₁ rfl b).trans (hv₁ b).symm

end SatakeTheory.CoarseFunctor
