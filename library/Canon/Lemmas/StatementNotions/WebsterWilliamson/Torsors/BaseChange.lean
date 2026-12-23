import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.StatementNotions.WebsterWilliamson.LisseEtale
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# The base change of a quotient stack to an extension field

Let `F` be an extension of the base field `k`. The points of the base change of a quotient stack
with values in an algebra over `F` are the points of the quotient stack. If the extension is
algebraic and separable, then the schemes over the quotient stack that the site
`WebsterWilliamson.QuotientStack.LisseEtale S F` has are the schemes over the base change.

## Main definitions

* `WebsterWilliamson.QuotientStack.baseChange S F`: the base change, a quotient stack over `F`.

## Main results

* `WebsterWilliamson.QuotientStack.isSmooth_baseChange_iff`: a map to the base change is smooth if
  and only if the map to the quotient stack is formally smooth.
* `WebsterWilliamson.QuotientStack.LisseEtale.ofBaseChange`: the lisse-étale site of the base change
  is the site `LisseEtale S F`.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- An algebra over a ring as an algebra over another ring, along a map of rings. -/
def restrictScalars {k F : Type} [CommRing k] [CommRing F] (f : k →+* F) :
    CommAlgCat.{0} F ⥤ CommAlgCat.{0} k where
  obj A := letI := Algebra.compHom A f; .of k A
  map {A B} g :=
    letI := Algebra.compHom A f
    letI := Algebra.compHom B f
    CommAlgCat.ofHom ⟨g.hom.toRingHom, fun c ↦ g.hom.commutes (f c)⟩

variable {k : Type} [Field k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]

/-- The base change of a quotient stack to an extension field of the base field: its points with
values in an algebra over the extension field are those of the quotient stack. -/
def baseChange : QuotientStack F :=
  .mk (restrictScalars (algebraMap k F) ⋙ S.group) (restrictScalars (algebraMap k F) ⋙ S.space)
    (fun A ↦ S.2.2.2.1 ((restrictScalars (algebraMap k F)).obj A)) fun f ↦
      S.space_map_smul ((restrictScalars (algebraMap k F)).map f)

section Schemes

variable (k) in
/-- The map of the spectra of the two fields. -/
abbrev fieldMap : Spec (.of F) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k F))

theorem spec_algebraMap_restrictScalars (A : CommAlgCat.{0} F) :
    Spec.map (CommRingCat.ofHom (algebraMap k ((restrictScalars (algebraMap k F)).obj A))) =
      Spec.map (CommRingCat.ofHom (algebraMap F A)) ≫ fieldMap k F :=
  Spec.map_comp (CommRingCat.ofHom (algebraMap k F)) (CommRingCat.ofHom (algebraMap F A))

variable (k) in
/-- The points of the base change of a scheme are the points of the scheme. -/
def overPullbackEquiv (X : Over (Spec (.of k))) (A : CommAlgCat.{0} F) :
    ((algSpec (.of k)).obj (op ((restrictScalars (algebraMap k F)).obj A)) ⟶ X) ≃
      ((algSpec (.of F)).obj (op A) ⟶ (Over.pullback (fieldMap k F)).obj X) where
  toFun f := Over.homMk (pullback.lift (f := X.hom) (g := fieldMap k F) (W := Spec (.of A)) f.left
    (Spec.map (CommRingCat.ofHom (algebraMap F A)))
    ((Over.w f).trans (spec_algebraMap_restrictScalars (k := k) F A))) (pullback.lift_snd _ _ _)
  invFun g :=
    let a : Spec (.of A) ⟶ pullback X.hom (fieldMap k F) := g.left
    have h : a ≫ pullback.snd X.hom (fieldMap k F) =
      Spec.map (CommRingCat.ofHom (algebraMap F A)) := Over.w g
    have h' : (a ≫ pullback.fst X.hom (fieldMap k F)) ≫ X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap F A)) ≫ fieldMap k F := by
      rw [Category.assoc, pullback.condition, reassoc_of% h]
    Over.homMk (a ≫ pullback.fst X.hom (fieldMap k F))
      (h'.trans (spec_algebraMap_restrictScalars (k := k) F A).symm)
  left_inv f := by
    ext1
    exact pullback.lift_fst _ _ _
  right_inv g := by
    ext1
    refine pullback.hom_ext ?_ ?_
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w g).symm

variable (k) in
theorem overPullbackEquiv_naturality (X : Over (Spec (.of k))) {A B : CommAlgCat.{0} F} (f : A ⟶ B)
    (g : (algSpec (.of k)).obj (op ((restrictScalars (algebraMap k F)).obj A)) ⟶ X) :
    overPullbackEquiv k F X B ((algSpec (.of k)).map ((restrictScalars (algebraMap k F)).map f).op ≫
      g) = (algSpec (.of F)).map f.op ≫ overPullbackEquiv k F X A g := by
  ext1
  let a : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom f.hom.toRingHom)
  refine pullback.hom_ext ?_ ?_
  · exact (pullback.lift_fst _ _ _).trans
      ((Category.assoc ..).trans (congrArg (a ≫ ·) (pullback.lift_fst _ _ _))).symm
  · exact (pullback.lift_snd _ _ _).trans ((Over.w ((algSpec (.of F)).map f.op)).symm.trans
      ((Category.assoc ..).trans (congrArg (a ≫ ·) (pullback.lift_snd _ _ _))).symm)

/-- The functor of points of the base change of a scheme. -/
def pointsBaseChange {P : CommAlgCat.{0} k ⥤ Type} {X : Over (Spec (.of k))}
    (e : P ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X) : restrictScalars (algebraMap k F) ⋙ P ≅
      (algSpec (.of F)).rightOp ⋙ yoneda.obj ((Over.pullback (fieldMap k F)).obj X) :=
  Functor.isoWhiskerLeft (restrictScalars (algebraMap k F)) e ≪≫
    NatIso.ofComponents (fun A ↦ (overPullbackEquiv k F X A).toIso) fun {A B} f ↦ by
      ext g
      exact overPullbackEquiv_naturality k F X f g

/-- The base change of the quotient of a variety by an affine algebraic group is the quotient of the
base changes. -/
instance [S.IsAlgebraic] : (S.baseChange F).IsAlgebraic where
  exists_group := by
    obtain ⟨G, h₁, h₂, ⟨e⟩⟩ := IsAlgebraic.exists_group (S := S)
    exact ⟨_, inferInstanceAs (IsAffine (pullback G.hom (fieldMap k F))),
      inferInstanceAs (Smooth (pullback.snd G.hom (fieldMap k F))), ⟨pointsBaseChange F e⟩⟩
  exists_space := by
    obtain ⟨X, h₁, h₂, h₃, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
    exact ⟨_, inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom (fieldMap k F))),
      inferInstanceAs (QuasiCompact (pullback.snd X.hom (fieldMap k F))),
      inferInstanceAs (IsSeparated (pullback.snd X.hom (fieldMap k F))), ⟨pointsBaseChange F e⟩⟩

end Schemes

variable {S F}

/-- For a separable algebraic extension, a point of the base change of a quotient stack is smooth
over the base change if and only if it is smooth over the quotient stack. -/
theorem isSmooth_baseChange_iff [Algebra.IsSeparable k F] {A : Type} [CommRing A] [Algebra F A]
    (x : (S.baseChange F).Points A) : IsSmooth x ↔
      letI := Algebra.compHom A (algebraMap k F)
      IsSmooth (S := S) (A := A) x := by
  let := Algebra.compHom A (algebraMap k F)
  have : IsScalarTower k F A := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  refine ⟨fun h B _ inst I hI y f g hg ↦ ?_, fun h B _ inst I hI y f g hg ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := (Algebra.FormallyEtale.comp_bijective (R := k) (A := F) I hI).2
      (f.comp (IsScalarTower.toAlgHom k F A))
    have h₁ : ψ.toRingHom.comp (algebraMap k F) = algebraMap k B := ψ.comp_algebraMap
    have h₂ (c : F) : f (algebraMap F A c) = Ideal.Quotient.mk I (ψ.toRingHom c) :=
      congr($hψ c).symm
    generalize ψ.toRingHom = φ at h₁ h₂
    clear hψ ψ
    let : Algebra F B := φ.toAlgebra
    obtain rfl : inst = Algebra.compHom B (algebraMap k F) :=
      Algebra.algebra_ext _ _ fun c ↦ congr($h₁ c).symm
    let : Algebra k B := Algebra.compHom B (algebraMap k F)
    have : IsScalarTower k F B := .of_algebraMap_eq fun _ ↦ rfl
    let f₁ : A →ₐ[F] B ⧸ I := ⟨f.toRingHom, h₂⟩
    obtain ⟨f', g', e₁, e₂, e₃⟩ := h B I hI y f₁ g hg
    exact ⟨f'.restrictScalars k, g', AlgHom.ext fun a ↦ congr($e₁ a), e₂, e₃⟩
  · let : Algebra k B := Algebra.compHom B (algebraMap k F)
    have : IsScalarTower k F B := .of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨f', g', e₁, e₂, e₃⟩ := h B I hI y (f.restrictScalars k) g hg
    have e₄ : f'.comp (IsScalarTower.toAlgHom k F A) = IsScalarTower.toAlgHom k F B :=
      (Algebra.FormallyEtale.comp_bijective (R := k) (A := F) I hI).1 (AlgHom.ext fun c ↦
        (congr($e₁ (algebraMap F A c))).trans (f.commutes c))
    exact ⟨⟨f'.toRingHom, fun c ↦ congr($e₄ c)⟩, g', AlgHom.ext fun a ↦ congr($e₁ a), e₂, e₃⟩

namespace LisseEtale

variable [Algebra.IsSeparable k F]

variable (S F) in
/-- A scheme over the base change of a quotient stack is a scheme over the quotient stack. -/
def ofBaseChange : LisseEtale (S.baseChange F) F ⥤ LisseEtale S F where
  obj p :=
    letI := Algebra.compHom p.ring (algebraMap k F)
    haveI : IsScalarTower k F p.ring := .of_algebraMap_eq fun _ ↦ rfl
    ⟨⟨.of k p.ring, p.structureMap.restrictScalars k, p.point⟩, p.finiteType,
      (isSmooth_baseChange_iff p.point).1 p.isSmooth⟩
  map {p q} f :=
    letI := Algebra.compHom p.ring (algebraMap k F)
    letI := Algebra.compHom q.ring (algebraMap k F)
    haveI : IsScalarTower k F p.ring := .of_algebraMap_eq fun _ ↦ rfl
    haveI : IsScalarTower k F q.ring := .of_algebraMap_eq fun _ ↦ rfl
    .mk (f.algHom.restrictScalars k) (AlgHom.ext fun c ↦ congr($(f.comp_structureMap) c))
      f.translation f.translation_smul

instance : (ofBaseChange S F).Faithful where
  map_injective h := Hom.ext (AlgHom.ext fun a ↦ congr(($h).algHom a)) congr(($h).translation)

instance : (ofBaseChange S F).Full where
  map_surjective {p q} f := by
    have h (p : LisseEtale (S.baseChange F) F) (c : F) : p.structureMap c = algebraMap F p.ring c :=
      p.structureMap.commutes c
    let a : q.ring →ₐ[F] p.ring := ⟨f.algHom.toRingHom, fun c ↦
      (congrArg f.algHom (h q c).symm).trans ((congr($(f.comp_structureMap) c)).trans (h p c))⟩
    exact ⟨.mk a (Subsingleton.elim _ _) f.translation f.translation_smul, rfl⟩

/-- Every scheme over a quotient stack comes from one over the base change. -/
theorem exists_ofBaseChange_obj_eq (p : LisseEtale S F) :
    ∃ q : LisseEtale (S.baseChange F) F, (ofBaseChange S F).obj q = p := by
  obtain ⟨⟨A, s, x⟩, h, h'⟩ := p
  obtain @⟨A, _, inst⟩ := A
  have h₁ : s.toRingHom.comp (algebraMap k F) = algebraMap k A := s.comp_algebraMap
  obtain ⟨φ, hφ⟩ : ∃ φ : F →+* A, φ = s.toRingHom := ⟨_, rfl⟩
  rw [← hφ] at h h₁
  let : Algebra F A := φ.toAlgebra
  obtain rfl : inst = Algebra.compHom A (algebraMap k F) :=
    Algebra.algebra_ext _ _ fun c ↦ congr($h₁ c).symm
  let : Algebra k A := Algebra.compHom A (algebraMap k F)
  refine ⟨⟨⟨.of F A, Algebra.ofId F A, x⟩, h, (isSmooth_baseChange_iff (F := F) x).2 h'⟩, ?_⟩
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext (AlgHom.ext fun c ↦ ?_) rfl)))
  exact congr($hφ c)

instance : (ofBaseChange S F).IsEquivalence where
  essSurj := ⟨fun p ↦ have ⟨q, h⟩ := exists_ofBaseChange_obj_eq p; ⟨q, ⟨eqToIso h⟩⟩⟩

/-- The étale coverings in the two sites are the same. -/
instance : (ofBaseChange S F).IsDenseSubsite (lisseEtaleTopology (S.baseChange F) F)
    (lisseEtaleTopology S F) where
  functorPushforward_mem_iff {p R} := by
    refine ⟨fun h P ↦ ?_, fun h P ↦ ?_⟩
    · obtain ⟨q, f, ⟨r, g, a, hg, e⟩, hf, hP⟩ := h P
      obtain ⟨q, rfl⟩ := exists_ofBaseChange_obj_eq q
      obtain ⟨a, rfl⟩ := (ofBaseChange S F).map_surjective a
      rw [← Functor.map_comp] at e
      subst e
      exact ⟨q, a ≫ g, R.downward_closed hg a, hf, hP⟩
    · obtain ⟨q, f, hR, hf, hP⟩ := h P
      exact ⟨_, (ofBaseChange S F).map f, Sieve.image_mem_functorPushforward _ _ hR, hf, hP⟩

end LisseEtale

end WebsterWilliamson.QuotientStack
