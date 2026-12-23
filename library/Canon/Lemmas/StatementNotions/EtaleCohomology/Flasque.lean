/-
Constructions of flasque functors on algebras.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.FilteredColimits
import Canon.Lemmas.StatementNotions.EtaleCohomology.Framework
import Canon.Lemmas.StatementNotions.EtaleCohomology.FunctorComplex
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Constructions of flasque functors

Products and torsion subgroups of flasque functors on algebras are flasque, and so are the functors
that first restrict or extend the scalars.
-/

universe u v

open CategoryTheory Limits TensorProduct

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k] {F F' : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}}

lemma map_map_of_cocone {D : Type*} [Category* D] (F : D ⥤ AddCommGrpCat.{v}) {J : Type*}
    [Category* J] {K : J ⥤ D} (c : Cocone K) {i j : J} (f : i ⟶ j) (y : F.obj (K.obj i)) :
    F.map (c.ι.app j) (F.map (K.map f) y) = F.map (c.ι.app i) y := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, c.w]

/-- Products of flasque functors are flasque. -/
theorem IsFlasque.prod (hF : IsFlasque F) (hF' : IsFlasque F') : IsFlasque (prodFunctor F F') where
  preservesFilteredColimits := by
    have := hF.preservesFilteredColimits
    have := hF'.preservesFilteredColimits
    refine preservesFilteredColimits_of_elements fun {J _ _ K c} hc ↦ ⟨fun ⟨x, x'⟩ ↦ ?_, ?_⟩
    · obtain ⟨i, a, rfl⟩ := exists_map_eq_of_isColimit hc x
      obtain ⟨j, b, rfl⟩ := exists_map_eq_of_isColimit hc x'
      refine ⟨IsFiltered.max i j, (F.map (K.map (IsFiltered.leftToMax i j)) a,
        F'.map (K.map (IsFiltered.rightToMax i j)) b), ?_⟩
      rw [← map_map_of_cocone F c (IsFiltered.leftToMax i j) a,
        ← map_map_of_cocone F' c (IsFiltered.rightToMax i j) b]
      rfl
    · rintro j ⟨y, y'⟩ hy
      have hy1 : F.map (c.ι.app j) y = 0 := congr_arg Prod.fst hy
      have hy2 : F'.map (c.ι.app j) y' = 0 := congr_arg Prod.snd hy
      obtain ⟨i, f, hf⟩ := exists_map_eq_zero_of_isColimit hc hy1
      obtain ⟨i', f', hf'⟩ := exists_map_eq_zero_of_isColimit hc hy2
      obtain ⟨m, g, g', h⟩ := IsFiltered.span f f'
      have h1 : F.map (K.map (f ≫ g)) y = 0 := by
        rw [K.map_comp, F.map_comp, ConcreteCategory.comp_apply, hf, map_zero]
      have h2 : F'.map (K.map (f ≫ g)) y' = 0 := by
        rw [h, K.map_comp, F'.map_comp, ConcreteCategory.comp_apply, hf', map_zero]
      exact ⟨m, f ≫ g, Prod.ext h1 h2⟩
  bijective_prod R S _ _ _ _ := by
    have h := (hF.bijective_prod R S).prodMap (hF'.bijective_prod R S)
    exact (Equiv.prodProdProdComm _ _ _ _).bijective.comp h
  exists_retraction A B _ _ _ _ _ _ := by
    obtain ⟨ρ, h1, h2⟩ := hF.exists_retraction A B
    obtain ⟨ρ', h1', h2'⟩ := hF'.exists_retraction A B
    exact ⟨fun E _ _ _ _ ↦ (ρ E).prodMap (ρ' E), fun E _ _ _ _ x ↦ Prod.ext (h1 E x.1) (h1' E x.2),
      fun E E' _ _ _ _ _ _ _ _ f x ↦ Prod.ext (h2 E E' f x.1) (h2' E E' f x.2)⟩

/-- The map on elements killed by `N` of a homomorphism of abelian groups. -/
def torsionMap (N : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (nsmulAddMonoidHom N : A →+ A).ker →+ (nsmulAddMonoidHom N : B →+ B).ker :=
  (f.comp (nsmulAddMonoidHom N : A →+ A).ker.subtype).codRestrict _ fun x ↦ by
    have hx : N • (x : A) = 0 := x.2
    change N • f x = 0
    rw [← map_nsmul, hx, map_zero]

/-- The subfunctor of the elements killed by `N`. -/
def torsionFunctor {C : Type*} [Category* C] (F : C ⥤ AddCommGrpCat.{v}) (N : ℕ) :
    C ⥤ AddCommGrpCat.{v} where
  obj E := .of (nsmulAddMonoidHom N : F.obj E →+ F.obj E).ker
  map f := AddCommGrpCat.ofHom (torsionMap N (F.map f).hom)
  map_id E := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (F.map_id E) x.1)
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (F.map_comp f g) x.1)

/-- The elements of a flasque functor killed by `N` form a flasque functor. -/
theorem IsFlasque.torsion (hF : IsFlasque F) (N : ℕ) : IsFlasque (torsionFunctor F N) where
  preservesFilteredColimits := by
    have := hF.preservesFilteredColimits
    refine preservesFilteredColimits_of_elements fun {J _ _ K c} hc ↦ ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
    · obtain ⟨i, a, rfl⟩ := exists_map_eq_of_isColimit hc x
      obtain ⟨j, f, hf⟩ := exists_map_eq_zero_of_isColimit hc (F := F) (y := N • a)
        ((map_nsmul _ _ _).trans hx)
      exact ⟨j, ⟨F.map (K.map f) a, (map_nsmul _ _ _).symm.trans hf⟩,
        Subtype.ext (map_map_of_cocone F c f a)⟩
    · rintro j ⟨y, hy⟩ h
      obtain ⟨i, f, hf⟩ := exists_map_eq_zero_of_isColimit hc (F := F) (congr_arg Subtype.val h)
      exact ⟨i, f, Subtype.ext hf⟩
  bijective_prod R S _ _ _ _ := by
    have h := hF.bijective_prod R S
    refine ⟨fun x y hxy ↦ Subtype.ext (h.1 (Prod.ext ?_ ?_)), fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ ?_⟩
    · exact congr_arg (·.1.1) hxy
    · exact congr_arg (·.2.1) hxy
    · obtain ⟨a, ha⟩ := h.2 (y, z)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ha
      refine ⟨⟨a, h.1 (Prod.ext ?_ ?_)⟩, rfl⟩
      · exact (map_nsmul _ _ _).trans (hy.trans (map_zero _).symm)
      · exact (map_nsmul _ _ _).trans (hz.trans (map_zero _).symm)
  exists_retraction A B _ _ _ _ _ _ := by
    obtain ⟨ρ, h1, h2⟩ := hF.exists_retraction A B
    exact ⟨fun E _ _ _ _ ↦ torsionMap N (ρ E), fun E _ _ _ _ x ↦ Subtype.ext (h1 E x.1),
      fun E E' _ _ _ _ _ _ _ _ f x ↦ Subtype.ext (h2 E E' f x.1)⟩

section RestrictScalars

variable (R : Type u) [CommRing R] [Algebra k R]

/-- Restriction of scalars does not change the ring. -/
def restrictScalarsIso (A : Type u) [CommRing A] [Algebra R A] [Algebra k A]
    [IsScalarTower k R A] : (restrictScalars k R).obj (.of R A) ≅ .of k A where
  hom := CommAlgCat.ofHom (X := (restrictScalars k R).obj (.of R A))
    { RingHom.id A with commutes' := fun r ↦ (IsScalarTower.algebraMap_apply k R A r).symm }
  inv := CommAlgCat.ofHom (Y := (restrictScalars k R).obj (.of R A))
    { RingHom.id A with commutes' := IsScalarTower.algebraMap_apply k R A }

/-- Restriction of scalars preserves flasque functors. -/
theorem IsFlasque.restrictScalars (hF : IsFlasque F) :
    IsFlasque (restrictScalars k R ⋙ F) where
  preservesFilteredColimits := by
    have := hF.preservesFilteredColimits
    refine preservesFilteredColimits_of_elements fun {J _ _ K c} hc ↦ ?_
    have hc' := isColimitOfPreserves (EtaleCohomology.restrictScalars k R) hc
    exact ⟨exists_map_eq_of_isColimit (F := F) hc', fun _ _ ↦
      exists_map_eq_zero_of_isColimit (F := F) hc'⟩
  bijective_prod S T _ _ _ _ := by
    let := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let := ((algebraMap R T).comp (algebraMap k R)).toAlgebra
    exact hF.bijective_prod S T
  exists_retraction A B _ _ _ _ _ _ := by
    let := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
    obtain ⟨ρ, h1, h2⟩ := hF.exists_retraction A B
    have htower (E : Type u) [CommRing E] [Algebra R E] [Algebra A E] [IsScalarTower R A E] :
        letI := ((algebraMap R E).comp (algebraMap k R)).toAlgebra
        IsScalarTower k A E :=
      letI := ((algebraMap R E).comp (algebraMap k R)).toAlgebra
      .of_algebraMap_eq fun c ↦ IsScalarTower.algebraMap_apply R A E (algebraMap k R c)
    refine ⟨fun E _ _ _ _ ↦
      letI := ((algebraMap R E).comp (algebraMap k R)).toAlgebra
      haveI := htower E
      haveI : IsScalarTower k R E := .of_algebraMap_eq' rfl
      haveI : IsScalarTower k R (E ⊗[A] B) := .of_algebraMap_eq' rfl
      (ρ E).comp (F.map (restrictScalarsIso R (E ⊗[A] B)).hom).hom, fun E _ _ _ _ x ↦ ?_, ?_⟩
    · let := ((algebraMap R E).comp (algebraMap k R)).toAlgebra
      have := htower E
      exact (congr_arg (ρ E) (ConcreteCategory.congr_hom (F.map_comp _ _).symm x)).trans (h1 E x)
    · intro E E' _ _ _ _ _ _ _ _ f x
      let := ((algebraMap R E).comp (algebraMap k R)).toAlgebra
      let := ((algebraMap R E').comp (algebraMap k R)).toAlgebra
      have := htower E
      have := htower E'
      have : IsScalarTower k R E' := .of_algebraMap_eq' rfl
      have : IsScalarTower k R (E' ⊗[A] B) := .of_algebraMap_eq' rfl
      refine (h2 E E' f _).trans (congr_arg (ρ E') ?_)
      exact (ConcreteCategory.congr_hom (F.map_comp _ _).symm x).trans (ConcreteCategory.congr_hom
        (F.map_comp ((EtaleCohomology.restrictScalars k R).map (CommAlgCat.ofHom
          ((Algebra.TensorProduct.map f (AlgHom.id A B)).restrictScalars R)))
          (restrictScalarsIso R (E' ⊗[A] B)).hom) x)

end RestrictScalars

section TensorProduct

open MonoidalCategory Algebra.TensorProduct

variable (A : CommAlgCat.{u} k)

/-- The extension of scalars preserves filtered colimits. -/
instance preservesFilteredColimits_tensorRight :
    PreservesFilteredColimitsOfSize.{u, u} (tensorRight A) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
    let inl (E : CommAlgCat.{u} k) : E ⟶ E ⊗ A := CommAlgCat.ofHom includeLeft
    let inr (E : CommAlgCat.{u} k) : A ⟶ E ⊗ A := CommAlgCat.ofHom includeRight
    have hl {E E' : CommAlgCat.{u} k} (f : E ⟶ E') : inl E ≫ f ▷ A = f ≫ inl E' := by
      ext x
      simp [inl]
    have hr {E E' : CommAlgCat.{u} k} (f : E ⟶ E') : inr E ≫ f ▷ A = inr E' := by
      ext x
      simp [inr]
    have hext {E X : CommAlgCat.{u} k} {f g : E ⊗ A ⟶ X} (h1 : inl E ≫ f = inl E ≫ g)
        (h2 : inr E ≫ f = inr E ≫ g) : f = g :=
      CommAlgCat.hom_ext (Algebra.TensorProduct.ext (congr_arg CommAlgCat.Hom.hom h1)
        (congr_arg CommAlgCat.Hom.hom h2))
    let lft {E X : CommAlgCat.{u} k} (f : E ⟶ X) (g : A ⟶ X) : E ⊗ A ⟶ X :=
      CommAlgCat.ofHom (Algebra.TensorProduct.lift f.hom g.hom fun _ _ ↦ .all _ _)
    have hinl {E X : CommAlgCat.{u} k} (f : E ⟶ X) (g : A ⟶ X) : inl E ≫ lft f g = f := by
      ext x
      simp [inl, lft]
    have hinr {E X : CommAlgCat.{u} k} (f : E ⟶ X) (g : A ⟶ X) : inr E ≫ lft f g = g := by
      ext x
      simp [inr, lft]
    have j₀ : J := (IsFiltered.nonempty (C := J)).some
    have hv (s : Cocone (K ⋙ tensorRight A)) (i j : J) :
        inr (K.obj i) ≫ s.ι.app i = inr (K.obj j) ≫ s.ι.app j := by
      have key {i j : J} (f : i ⟶ j) : inr (K.obj i) ≫ s.ι.app i = inr (K.obj j) ≫ s.ι.app j := by
        rw [← s.w f, ← hr (K.map f), Category.assoc]
        rfl
      exact (key (IsFiltered.leftToMax i j)).trans (key (IsFiltered.rightToMax i j)).symm
    let s' (s : Cocone (K ⋙ tensorRight A)) : Cocone K :=
      { pt := s.pt
        ι :=
          { app j := inl (K.obj j) ≫ s.ι.app j
            naturality i j f := by
              have h := hl (K.map f) =≫ s.ι.app j
              rw [Category.assoc, Category.assoc] at h
              exact h.symm.trans ((congr_arg (inl _ ≫ ·) (s.w f)).trans
                (Category.comp_id _).symm) } }
    exact
      { desc s := lft (hc.desc (s' s)) (inr _ ≫ s.ι.app j₀)
        fac s j := hext (by
          change inl _ ≫ c.ι.app j ▷ A ≫ _ = _
          rw [reassoc_of% hl, hinl, hc.fac]) (by
          change inr _ ≫ c.ι.app j ▷ A ≫ _ = _
          rw [reassoc_of% hr, hinr]
          exact hv s _ _)
        uniq s m hm := hext (hc.hom_ext fun j ↦ by
          rw [hinl, hc.fac, ← reassoc_of% hl]
          exact congr_arg (inl _ ≫ ·) (hm j)) (by
          rw [hinr, ← hr (c.ι.app j₀), Category.assoc]
          exact congr_arg (inr _ ≫ ·) (hm j₀)) }⟩⟩⟩

/-- Extension of scalars preserves flasque functors. -/
theorem IsFlasque.tensorRight (hF : IsFlasque F) : IsFlasque (tensorRight A ⋙ F) where
  preservesFilteredColimits := by
    have := hF.preservesFilteredColimits
    refine preservesFilteredColimits_of_elements fun {J _ _ K c} hc ↦ ?_
    have hc' := isColimitOfPreserves (MonoidalCategory.tensorRight A) hc
    exact ⟨exists_map_eq_of_isColimit (F := F) hc', fun _ _ ↦
      exists_map_eq_zero_of_isColimit (F := F) hc'⟩
  bijective_prod S T _ _ _ _ := by
    let φ : (S × T) ⊗[k] A →ₐ[k] (S ⊗[k] A) × (T ⊗[k] A) :=
      (Algebra.TensorProduct.map (AlgHom.fst k S T) (AlgHom.id k A)).prod
        (Algebra.TensorProduct.map (AlgHom.snd k S T) (AlgHom.id k A))
    have hφ : Function.Bijective φ := by
      have h : (φ : (S × T) ⊗[k] A → (S ⊗[k] A) × (T ⊗[k] A)) =
          TensorProduct.prodLeft k k S T A := by
        refine funext fun x ↦ ?_
        induction x with
        | zero => simp
        | add x y hx hy => simp [hx, hy]
        | tmul x a => exact (TensorProduct.prodLeft_tmul k k S T A x.1 x.2 a).symm
      rw [h]
      exact (TensorProduct.prodLeft k k S T A).bijective
    have he : Function.Bijective (F.map (CommAlgCat.ofHom φ)) :=
      ConcreteCategory.bijective_of_isIso
        (F.mapIso (CommAlgCat.isoMk (AlgEquiv.ofBijective φ hφ))).hom
    have h := (hF.bijective_prod (S ⊗[k] A) (T ⊗[k] A)).comp he
    refine (congr_arg Function.Bijective (funext fun x ↦ Prod.ext ?_ ?_)).mp h
    · exact ConcreteCategory.congr_hom (F.map_comp (CommAlgCat.ofHom φ)
        (CommAlgCat.ofHom (AlgHom.fst k _ _))).symm x
    · exact ConcreteCategory.congr_hom (F.map_comp (CommAlgCat.ofHom φ)
        (CommAlgCat.ofHom (AlgHom.snd k _ _))).symm x
  exists_retraction B C _ _ _ _ _ _ := by
    obtain ⟨ρ, h1, h2⟩ := hF.exists_retraction B C
    let φ (E : Type u) [CommRing E] [Algebra k E] [Algebra B E] [IsScalarTower k B E] :
        (E ⊗[B] C) ⊗[k] A →ₐ[k] (E ⊗[k] A) ⊗[B] C :=
      Algebra.TensorProduct.lift ((Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : E →ₐ[B] E ⊗[k] A) (AlgHom.id B C)).restrictScalars k)
        (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
        fun _ _ ↦ .all _ _
    refine ⟨fun E _ _ _ _ ↦ (ρ (E ⊗[k] A)).comp (F.map (CommAlgCat.ofHom (φ E))).hom,
      fun E _ _ _ _ x ↦ (congr_arg (ρ (E ⊗[k] A)) ?_).trans (h1 (E ⊗[k] A) x),
      fun E E' _ _ _ _ _ _ _ _ f x ↦ ?_⟩
    · refine (ConcreteCategory.congr_hom (F.map_comp _ _).symm x).trans
        (ConcreteCategory.congr_hom (congr_arg F.map ?_) x)
      exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext (AlgHom.ext fun e ↦ by simp [φ])
        (AlgHom.ext fun a ↦ by simp [φ]))
    · refine (h2 (E ⊗[k] A) (E' ⊗[k] A) (Algebra.TensorProduct.map f (AlgHom.id k A)) _).trans
        (congr_arg (ρ (E' ⊗[k] A)) ?_)
      refine ((ConcreteCategory.congr_hom (F.map_comp _ _).symm x).trans
        (ConcreteCategory.congr_hom (congr_arg F.map ?_) x)).trans
        (ConcreteCategory.congr_hom (F.map_comp ((MonoidalCategory.tensorRight A).map
          (CommAlgCat.ofHom ((Algebra.TensorProduct.map f (AlgHom.id B C)).restrictScalars k)))
          (CommAlgCat.ofHom (φ E'))) x)
      refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext (AlgHom.ext fun (e : E ⊗[B] C) ↦ ?_)
        (AlgHom.ext fun a ↦ ?_))
      · induction e with
        | zero => simp
        | add x y hx hy => rw [map_add, hx, hy, map_add]
        | tmul e c => simp [φ]
      · simp [φ]

end TensorProduct

/-- The zero functor is flasque. -/
theorem isFlasque_zero :
    IsFlasque ((Functor.const (CommAlgCat.{u} k)).obj (AddCommGrpCat.of PUnit.{v + 1})) where
  preservesFilteredColimits := preservesFilteredColimits_of_elements fun {J _ _ _ _} _ ↦
    ⟨fun _ ↦ ⟨(IsFiltered.nonempty (C := J)).some, 0, rfl⟩, fun j _ _ ↦ ⟨j, 𝟙 j, rfl⟩⟩
  bijective_prod _ _ _ _ _ _ := ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨0, rfl⟩⟩
  exists_retraction _ _ _ _ _ _ _ _ := ⟨fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl⟩

end StatementNotions.EtaleCohomology
