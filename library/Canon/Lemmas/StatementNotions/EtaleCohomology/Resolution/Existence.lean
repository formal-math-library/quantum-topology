import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.InjectiveFunctor
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Existence of resolutions of the units

An injective resolution of the étale sheaf of units on algebras of finite type over a Noetherian
ring extends to all algebras, and gives a resolution as in `UnitsResolution`.
-/

universe u

open CategoryTheory Opposite Limits TensorProduct

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k]

section

variable {X : Type u} [CommRing X] [Algebra k X]

lemma exists_units_map (a : Xˣ) : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
    (_ : Algebra.FiniteType k S) (φ : S →ₐ[k] X) (u : Sˣ), Units.map (φ : S →* X) u = a := by
  let S := Algebra.adjoin k {(a : X), ((a⁻¹ : Xˣ) : X)}
  have : Algebra.FiniteType k S :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩)
  refine ⟨S, inferInstance, inferInstance, this, S.val,
    ⟨⟨a, Algebra.subset_adjoin (by simp)⟩, ⟨((a⁻¹ : Xˣ) : X), Algebra.subset_adjoin (by simp)⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩, Units.ext rfl⟩

end

/-- The extension of the functor of units on algebras of finite type is the functor of units. -/
noncomputable def extensionUnits :
    extension (FGAlgCat.ι k ⋙ unitsFunctor k) ⟶ unitsFunctor k :=
  extension.desc (𝟙 _)

lemma extensionUnits_mk {S X : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    [CommRing X] [Algebra k X] (φ : S →ₐ[k] X) (u : Sˣ) :
    extensionUnits.app (.of k X) (extension.mk (FGAlgCat.ι k ⋙ unitsFunctor k) φ (.ofMul u)) =
      .ofMul (Units.map (φ : S →* X) u) :=
  extension.desc_mk _ _ _

lemma bijective_extensionUnits (X : CommAlgCat.{u} k) :
    Function.Bijective (extensionUnits.app X) := by
  constructor
  · refine (injective_iff_map_eq_zero (extensionUnits.app X).hom).2 fun x hx ↦ ?_
    obtain ⟨S, _, _, _, φ, u, rfl⟩ := extension.exists_mk (X := X) x
    have h : Units.map (φ : S →* X) u.toMul = 1 := (extensionUnits_mk φ u.toMul).symm.trans hx
    have : Algebra.FiniteType k φ.range := .of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
    have h1 : Units.map (φ.rangeRestrict : S →* φ.range) u.toMul = 1 :=
      Units.ext (Subtype.ext (congr_arg Units.val h))
    refine (extension.mk_map (F := FGAlgCat.ι k ⋙ unitsFunctor k) φ.rangeRestrict φ.range.val
      u).symm.trans ?_
    exact (congr_arg (extension.mk (FGAlgCat.ι k ⋙ unitsFunctor k) φ.range.val)
      (congr_arg Additive.ofMul h1)).trans (map_zero _)
  · intro a
    obtain ⟨S, _, _, _, φ, u, hu⟩ := exists_units_map (k := k) (Additive.toMul a)
    exact ⟨_, (extensionUnits_mk φ u).trans (congr_arg Additive.ofMul hu)⟩

variable (k) in
/-- The étale sheaf of units. -/
abbrev unitsSheaf : EtaleSheaf k := ⟨unitsPresheaf k, isSheaf_unitsPresheaf k⟩

/-- A map of sheaves on algebras of finite type. -/
abbrev EtaleSheaf.functorMap {F G : EtaleSheaf k} (α : F ⟶ G) : F.functor ⟶ G.functor :=
  Functor.whiskerLeft (opOp _) α.hom

instance : IsIso (extensionUnits (k := k)) :=
  have (X : CommAlgCat.{u} k) : IsIso (extensionUnits.app X) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_extensionUnits X)
  NatIso.isIso_of_isIso_app _

section

variable (I : InjectiveResolution (unitsSheaf k))

/-- The units in an injective resolution. -/
abbrev toResolution : unitsSheaf k ⟶ I.cocomplex.X 0 := I.ι.f 0

/-- The units of an algebra in the extension of an injective resolution. -/
noncomputable def augmentation : unitsFunctor k ⟶ extension (I.cocomplex.X 0).functor :=
  inv extensionUnits ≫ extension.map (EtaleSheaf.functorMap (toResolution I))

lemma augmentation_app {S X : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    [CommRing X] [Algebra k X] (φ : S →ₐ[k] X) (u : Sˣ) :
    (augmentation I).app (.of k X) (.ofMul (Units.map (φ : S →* X) u)) =
      extension.mk _ φ ((toResolution I).hom.app (op (op (FGAlgCat.of k S))) (.ofMul u)) := by
  have h := ConcreteCategory.congr_hom (congr_app
    (IsIso.hom_inv_id_assoc extensionUnits (extension.map (EtaleSheaf.functorMap (toResolution I))))
    (.of k X)) (extension.mk (FGAlgCat.ι k ⋙ unitsFunctor k) φ (.ofMul u))
  refine Eq.trans ?_ (h.trans (extension.map_app_mk _ φ _))
  exact congr_arg ((augmentation I).app (.of k X)) (extensionUnits_mk φ u).symm

/-- The differential of an injective resolution on algebras of finite type. -/
abbrev differentialOnFiniteType (n : ℕ) :
    EtaleSheaf.functor (I.cocomplex.X n) ⟶ EtaleSheaf.functor (I.cocomplex.X (n + 1)) :=
  EtaleSheaf.functorMap (I.cocomplex.d n (n + 1))

lemma exists_differential_eq {A : FGAlgCat.{u} k} {n : ℕ}
    (s : (I.cocomplex.X (n + 1)).functor.obj A)
    (hs : (differentialOnFiniteType I (n + 1)).app A s = 0) :
    ∃ (B : FGAlgCat.{u} k) (f : A ⟶ B),
      (∃ t, (differentialOnFiniteType I n).app B t = (I.cocomplex.X (n + 1)).functor.map f s) ∧
      f.hom.hom.toRingHom.Etale ∧ f.hom.hom.toRingHom.FaithfullyFlat := by
  refine exists_faithfullyFlat (imageSieve_mem_of_exact (I.exact_succ n) s hs) _ (fun B f h ↦ h)
    (fun B f h ↦ ⟨0, (subsingleton_functor (I.cocomplex.X (n + 1)) B).elim _ _⟩) ?_
  rintro B C f g ⟨t, ht⟩ ⟨t', ht'⟩
  let F (m : ℕ) := (I.cocomplex.X m).functor
  let δ := differentialOnFiniteType I n
  let p : FGAlgCat.of k (B.obj × C.obj) ⟶ B := FGAlgCat.ofHom (AlgHom.fst k B.obj C.obj)
  let q : FGAlgCat.of k (B.obj × C.obj) ⟶ C := FGAlgCat.ofHom (AlgHom.snd k B.obj C.obj)
  let h : A ⟶ FGAlgCat.of k (B.obj × C.obj) :=
    ObjectProperty.homMk (CommAlgCat.ofHom (f.hom.hom.prod g.hom.hom))
  obtain ⟨T, hT⟩ := (bijective_prod_functor (I.cocomplex.X n) B.obj C.obj).2 (t, t')
  have hp : (F (n + 1)).map p (δ.app _ T) = (F (n + 1)).map p ((F (n + 1)).map h s) :=
    (NatTrans.naturality_apply δ p T).symm.trans
      ((congr_arg (δ.app B) (congr_arg Prod.fst hT)).trans
      (ht.trans (ConcreteCategory.congr_hom ((F (n + 1)).map_comp h p) s)))
  have hq : (F (n + 1)).map q (δ.app _ T) = (F (n + 1)).map q ((F (n + 1)).map h s) :=
    (NatTrans.naturality_apply δ q T).symm.trans
      ((congr_arg (δ.app C) (congr_arg Prod.snd hT)).trans
      (ht'.trans (ConcreteCategory.congr_hom ((F (n + 1)).map_comp h q) s)))
  exact ⟨T, (bijective_prod_functor (I.cocomplex.X (n + 1)) B.obj C.obj).1 (Prod.ext hp hq)⟩

variable [IsNoetherianRing k]

/-- The complex of extensions of an injective resolution. -/
noncomputable def extensionComplex : FlasqueComplex k where
  X n := extension (I.cocomplex.X n).functor
  differential n := extension.map (differentialOnFiniteType I n)
  differential_comp n := by
    refine NatTrans.ext (funext fun X ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_))
    obtain ⟨S, _, _, _, φ, s, rfl⟩ := extension.exists_mk (X := X) x
    refine (congr_arg ((extension.map (differentialOnFiniteType I (n + 1))).app (.of k X))
      (extension.map_app_mk (differentialOnFiniteType I n) φ s)).trans ?_
    refine (extension.map_app_mk _ φ _).trans ?_
    have h := ConcreteCategory.congr_hom (congr_app (Sheaf.hom_ext_iff.1
      (I.cocomplex.d_comp_d n (n + 1) (n + 2))) (op (op (FGAlgCat.of k S)))) s
    exact (congr_arg (extension.mk _ φ) h).trans (map_zero _)
  isFlasque n := (isFlasqueOnFiniteType_functor (I.cocomplex.X n)).isFlasque_extension

lemma d_mk {S X : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    [CommRing X] [Algebra k X] (φ : S →ₐ[k] X) {n : ℕ}
    (s : (I.cocomplex.X n).functor.obj (FGAlgCat.of k S)) :
    (extensionComplex I).d n X (extension.mk _ φ s) =
      extension.mk _ φ ((differentialOnFiniteType I n).app _ s) :=
  extension.map_app_mk _ φ s

/-- A cocycle of the extension comes from a cocycle on an algebra of finite type. -/
lemma exists_mk_of_d_eq_zero {X : Type u} [CommRing X] [Algebra k X] {n : ℕ}
    {x : (extensionComplex I).obj n X} (hx : (extensionComplex I).d n X x = 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.FiniteType k S) (φ : S →ₐ[k] X)
      (s : (I.cocomplex.X n).functor.obj (FGAlgCat.of k S)),
      (differentialOnFiniteType I n).app _ s = 0 ∧ extension.mk _ φ s = x := by
  obtain ⟨S, _, _, _, φ, s, rfl⟩ := extension.exists_mk x
  obtain ⟨S', _, _, _, f, φ', h, h'⟩ := extension.exists_map_eq_zero ((d_mk I φ s).symm.trans hx)
  refine ⟨S', _, _, _, φ', (I.cocomplex.X n).functor.map (FGAlgCat.ofHom f) s, ?_, ?_⟩
  · exact (NatTrans.naturality_apply (differentialOnFiniteType I n) (FGAlgCat.ofHom f) s).trans h'
  · rw [extension.mk_map, h]

/-- The resolution of the units that belongs to an injective resolution. -/
noncomputable def extensionResolution : UnitsResolution k where
  __ := extensionComplex I
  ε R _ _ := ((augmentation I).app (.of k R)).hom
  map_ε f a := (NatTrans.naturality_apply (augmentation I) (CommAlgCat.ofHom f) (.ofMul a)).symm
  ε_injective R _ _ := by
    refine (injective_iff_map_eq_zero ((augmentation I).app (.of k R)).hom).2 fun a ha ↦ ?_
    obtain ⟨S, _, _, _, φ, u, hu⟩ := exists_units_map (k := k) (Additive.toMul a)
    obtain rfl : .ofMul (Units.map (φ : S →* R) u) = a := hu
    obtain ⟨S', _, _, _, f, φ', rfl, hf⟩ :=
      extension.exists_map_eq_zero ((augmentation_app I φ u).symm.trans ha)
    have h : (toResolution I).hom.app (op (op (FGAlgCat.of k S')))
        (.ofMul (Units.map (f : S →* S') u)) = 0 :=
      (NatTrans.naturality_apply (EtaleSheaf.functorMap (toResolution I)) (FGAlgCat.ofHom f)
        (.ofMul u)).trans hf
    have : Mono (toResolution I) := inferInstanceAs (Mono (I.ι.f 0))
    have h' := hom_app_injective (toResolution I) _ (h.trans (map_zero _).symm)
    exact (congr_arg (fun v : Additive S'ˣ ↦ Additive.ofMul (Units.map (φ' : S' →* R) v.toMul))
      h').trans (congr_arg Additive.ofMul (map_one _))
  d_eq_zero_iff {R} _ _ x := by
    constructor
    · intro hx
      obtain ⟨S, _, _, _, φ, s, hs, rfl⟩ := exists_mk_of_d_eq_zero I hx
      obtain ⟨u, rfl⟩ := exists_hom_app_eq I.exact₀ inferInstance s hs
      exact ⟨.ofMul (Units.map (φ : S →* R) u.toMul), augmentation_app I φ u.toMul⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨S, _, _, _, φ, u, hu⟩ := exists_units_map (k := k) (Additive.toMul a)
      obtain rfl : .ofMul (Units.map (φ : S →* R) u) = a := hu
      refine (congr_arg ((extensionComplex I).d 0 R) (augmentation_app I φ u)).trans ?_
      refine (d_mk I φ _).trans ((congr_arg (extension.mk _ φ) ?_).trans (map_zero _))
      exact ConcreteCategory.congr_hom (congr_app (Sheaf.hom_ext_iff.1 I.ι_f_zero_comp_complex_d)
        (op (op (FGAlgCat.of k S)))) (.ofMul u)
  exists_cover {n R} _ _ x hx := by
    obtain ⟨S, _, _, _, φ, s, hs, rfl⟩ := exists_mk_of_d_eq_zero I hx
    obtain ⟨B, f, ⟨t, ht⟩, hf, hf'⟩ := exists_differential_eq I s hs
    algebraize [f.hom.hom.toRingHom, φ.toRingHom]
    have : IsScalarTower k S R := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    have : IsScalarTower k S B.obj := .of_algebraMap_eq fun x ↦ (f.hom.hom.commutes x).symm
    have : Module.FaithfullyFlat S B.obj := hf'
    have : Algebra.Etale S B.obj := hf
    let ψ : B.obj →ₐ[k] R ⊗[S] B.obj :=
      (Algebra.TensorProduct.includeRight (R := S) (A := R) (B := B.obj)).restrictScalars k
    refine ⟨R ⊗[S] B.obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, extension.mk _ ψ t, ?_⟩
    refine (d_mk I ψ t).trans ((congr_arg (extension.mk _ ψ) ht).trans ?_)
    refine (extension.mk_map f.hom.hom ψ s).trans (Eq.trans ?_ (extension.map_mk _ φ s).symm)
    exact congr_arg (extension.mk _ · s) (AlgHom.ext fun x ↦
      (Algebra.TensorProduct.includeRight (R := S) (A := R) (B := B.obj)).commutes x)
  exists_nsmul_eq {N} hN {n R} _ _ x := by
    obtain ⟨S, _, _, _, φ, s, rfl⟩ := extension.exists_mk x
    obtain ⟨t, rfl⟩ := exists_nsmul_eq_of_injective (I := (I.cocomplex.X n).functor) hN s
    exact ⟨extension.mk _ φ t, (map_nsmul (extension.mk _ φ) N t).symm⟩

end

/-- Over a Noetherian ring, the functor of units has a resolution as in `UnitsResolution`. -/
theorem exists_unitsResolution (k : Type u) [CommRing k] [IsNoetherianRing k] :
    Nonempty (UnitsResolution.{u, u} k) :=
  ⟨extensionResolution (InjectiveResolution.of (unitsSheaf k))⟩

end StatementNotions.EtaleCohomology
