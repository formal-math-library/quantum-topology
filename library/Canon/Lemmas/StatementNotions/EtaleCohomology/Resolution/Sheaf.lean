import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.BaseChange
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Flasque
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Topology
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Étale sheaves on algebras of finite type

The functor of units is a sheaf for the étale topology, and injective sheaves have natural
retractions for étale covers.
-/

universe w v u

open CategoryTheory Opposite Limits TensorProduct

namespace StatementNotions.EtaleCohomology

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

lemma hom_app_injective {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) [Mono f] (U : C) :
    Function.Injective (f.hom.app (op U)) :=
  have : PreservesFiniteLimits ((sheafSections J AddCommGrpCat.{w}).obj (op U)) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J _ ⋙ (evaluation _ _).obj (op U)))
  (AddCommGrpCat.mono_iff_injective _).1
    (inferInstanceAs (Mono (((sheafSections J AddCommGrpCat.{w}).obj (op U)).map f)))

variable [HasSheafify J AddCommGrpCat.{w}]

/-- Sections of an exact sequence of sheaves that starts with an injection. -/
lemma exists_hom_app_eq {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.Exact) (h : Mono S.f)
    {U : C} (x : S.X₂.obj.obj (op U)) (hx : S.g.hom.app (op U) x = 0) :
    ∃ y, S.f.hom.app (op U) y = x :=
  have : PreservesFiniteLimits ((sheafSections J AddCommGrpCat.{w}).obj (op U)) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J _ ⋙ (evaluation _ _).obj (op U)))
  (ShortComplex.ab_exact_iff _).1 (hS.map_of_mono_of_preservesKernel
    ((sheafSections J AddCommGrpCat.{w}).obj (op U)) h inferInstance) x hx

/-- In an exact sequence of sheaves of abelian groups, a section that dies is locally an image. -/
lemma imageSieve_mem_of_exact [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.Exact) {U : C} (x : S.X₂.obj.obj (op U)) (hx : S.g.hom.app (op U) x = 0) :
    Presheaf.imageSieve S.f.hom x ∈ J U := by
  have : Epi S.toCycles := S.exact_iff_epi_toCycles.1 hS
  have : Sheaf.IsLocallySurjective S.toCycles :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  obtain ⟨y, hy⟩ := exists_hom_app_eq (S := .mk S.iCycles S.g S.iCycles_g)
    (ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel) inferInstance x hx
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J S.toCycles.hom y)
  rintro V i ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have h : S.toCycles.hom ≫ S.iCycles.hom = S.f.hom := Sheaf.hom_ext_iff.1 S.toCycles_i
  rw [← h, NatTrans.comp_app, ConcreteCategory.comp_apply, ht, NatTrans.naturality_apply]
  exact congr_arg (S.X₂.obj.map i.op) hy

end

variable (k : Type u) [CommRing k]

/-- The functor of units. -/
def unitsFunctor : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} where
  obj R := .of (Additive Rˣ)
  map f := AddCommGrpCat.ofHom (Units.map f.hom).toAdditive

/-- The functor of units as a presheaf on the algebras of finite type. -/
abbrev unitsPresheaf : ((FGAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  unopUnop _ ⋙ FGAlgCat.ι k ⋙ unitsFunctor k

lemma isSheaf_unitsPresheaf : Presheaf.IsSheaf (etaleTopology k) (unitsPresheaf k) := by
  intro E X S hS x hx
  let x' ⦃B : FGAlgCat.{u} k⦄ (f : X.unop ⟶ B) (hf : S f.op) : E →+ Additive B.objˣ :=
    AddCommGrpCat.Hom.hom (x f.op hf)
  have hx' ⦃B C : FGAlgCat.{u} k⦄ (f : X.unop ⟶ B) (hf : S f.op) (g : B ⟶ C) (e : E) :
      Units.map (g.hom.hom : B.obj →* C.obj) (x' f hf e).toMul =
        (x' (f ≫ g) (S.downward_closed hf g.op) e).toMul := by
    have h := (Presieve.compatible_iff_sieveCompatible x).1 hx f.op g.op hf
    exact congr_arg (fun y : E ⟶ (unitsPresheaf k).obj (op (op C)) ↦ (y e).toMul) h.symm
  choose a ha using fun e ↦ exists_units (A := X.unop) hS (fun B f hf ↦ (x' f hf e).toMul)
    fun B C f hf g ↦ hx' f hf g e
  have ha' {b b' : X.unop.objˣ} (h : ∀ ⦃B⦄ (f : X.unop ⟶ B), S f.op →
      Units.map (f.hom.hom : X.unop.obj →* B.obj) b = Units.map (f.hom.hom : _ →* B.obj) b') :
      b = b' :=
    Units.ext (eq_of_forall_eq hS fun B f hf ↦ congr_arg Units.val (h f hf))
  refine ⟨AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun e ↦ .ofMul (a e)) fun e e' ↦ ?_), ?_, ?_⟩
  · refine congr_arg Additive.ofMul (ha' fun B f hf ↦ ?_)
    exact (ha (e + e') f hf).trans ((congr_arg Additive.toMul (map_add (x' f hf) e e')).trans
      ((congr_arg₂ (· * ·) (ha e f hf).symm (ha e' f hf).symm).trans (map_mul _ _ _).symm))
  · intro Y f hf
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun e ↦ congr_arg Additive.ofMul (ha e f.unop hf))
  · intro y hy
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun e ↦ congr_arg Additive.ofMul
      (ha' (b := (AddCommGrpCat.Hom.hom y e).toMul) fun B f hf ↦ ?_))
    refine Eq.trans ?_ (ha e f hf).symm
    exact congr_arg (fun y : E ⟶ (unitsPresheaf k).obj (op (op B)) ↦ (y e).toMul) (hy f.op hf)

instance : HasSheafify (etaleTopology k) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

instance : (etaleTopology k).WEqualsLocallyBijective AddCommGrpCat.{u} := .ofEssentiallySmall _

/-- Sheaves of abelian groups for the étale topology on algebras of finite type. -/
abbrev EtaleSheaf := Sheaf (etaleTopology k) AddCommGrpCat.{u}

noncomputable instance : Abelian (EtaleSheaf k) := inferInstance

instance : IsGrothendieckAbelian.{u} (EtaleSheaf k) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

variable {k}

/-- A sheaf as a functor on algebras of finite type. -/
abbrev EtaleSheaf.functor (I : EtaleSheaf k) : FGAlgCat.{u} k ⥤ AddCommGrpCat.{u} :=
  opOp _ ⋙ I.obj

instance (I : EtaleSheaf k) [Injective I] : Injective I.functor := by
  have : Injective I.obj := Injective.injective_of_adjoint (sheafificationAdjunction _ _) I
  exact ((opOpEquivalence (FGAlgCat.{u} k)).congrLeft.map_injective_iff I.obj).2 this

variable (F : EtaleSheaf k)

lemma isSheaf_forget : Presieve.IsSheaf (etaleTopology k) (F.obj ⋙ forget AddCommGrpCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose (etaleTopology k) (forget AddCommGrpCat.{u})).obj F).property

variable {F} in
lemma eq_of_forall_map_eq {A : FGAlgCat.{u} k} {S : Sieve (op A)}
    (hS : S ∈ etaleTopology k (op A)) {x y : F.functor.obj A}
    (h : ∀ ⦃B⦄ (f : A ⟶ B), S f.op → F.functor.map f x = F.functor.map f y) : x = y :=
  (isSheaf_forget F S hS).isSeparatedFor.ext fun _ f hf ↦ h f.unop hf

lemma subsingleton_functor (A : FGAlgCat.{u} k) [Subsingleton A.obj] :
    Subsingleton (F.functor.obj A) where
  allEq x y := by
    refine eq_of_forall_map_eq (S := ⊥) (fun K _ _ _ φ ↦ ?_) fun B f h ↦ h.elim
    have h := congr_arg φ (Subsingleton.elim (0 : A.obj) 1)
    simp at h

lemma functor_map_injective {A B : FGAlgCat.{u} k} {f : A ⟶ B} (h : f.hom.hom.toRingHom.Etale)
    (h' : f.hom.hom.toRingHom.FaithfullyFlat) : Function.Injective (F.functor.map f) := by
  intro x y hxy
  refine eq_of_forall_map_eq (S := Sieve.generate (Presieve.singleton f.op))
    (mem_etaleTopology_of_faithfullyFlat (Sieve.le_generate _ _ _ (Presieve.singleton_self _)) h h')
    fun C g hg ↦ ?_
  obtain ⟨Y, h, _, ⟨⟩, hg⟩ := hg
  have hg' : g = f ≫ h.unop := Quiver.Hom.op_inj hg.symm
  rw [hg', F.functor.map_comp]
  exact congr_arg (F.functor.map h.unop) hxy

section

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

variable {R S} in
lemma exists_comp_fst {K : Type*} [CommRing K] [Algebra k K] (φ : R × S →ₐ[k] K)
    (h : φ (0, 1) = 0) : ∃ ψ : R →ₐ[k] K, ψ.comp (AlgHom.fst k R S) = φ := by
  have h0 (r : R) (s : S) : φ (r, s) = φ (r, 0) := by
    have h1 : ((r, s) : R × S) = (r, 0) + (0, s) * (0, 1) := by simp
    rw [h1, map_add, map_mul, h, mul_zero, add_zero]
  refine ⟨.ofLinearMap (φ.toLinearMap ∘ₗ LinearMap.inl k R S) ?_ fun x y ↦ ?_, ?_⟩
  · exact (h0 1 1).symm.trans (map_one φ)
  · change φ (x * y, 0) = φ (x, 0) * φ (y, 0)
    rw [← map_mul, Prod.mk_mul_mk, mul_zero]
  · exact AlgHom.ext fun x ↦ (h0 x.1 x.2).symm

variable {R S} in
lemma exists_comp_snd {K : Type*} [CommRing K] [Algebra k K] (φ : R × S →ₐ[k] K)
    (h : φ (1, 0) = 0) : ∃ ψ : S →ₐ[k] K, ψ.comp (AlgHom.snd k R S) = φ := by
  have h0 (r : R) (s : S) : φ (r, s) = φ (0, s) := by
    have h1 : ((r, s) : R × S) = (0, s) + (r, 0) * (1, 0) := by simp
    rw [h1, map_add, map_mul, h, mul_zero, add_zero]
  refine ⟨.ofLinearMap (φ.toLinearMap ∘ₗ LinearMap.inr k R S) ?_ fun x y ↦ ?_, ?_⟩
  · exact (h0 1 1).symm.trans (map_one φ)
  · change φ (0, x * y) = φ (0, x) * φ (0, y)
    rw [← map_mul, Prod.mk_mul_mk, mul_zero]
  · exact AlgHom.ext fun x ↦ (h0 x.1 x.2).symm

omit [Algebra k R] [Algebra k S] in
lemma etale_fst : (RingHom.fst R S).Etale := by
  algebraize [RingHom.fst R S]
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (1, 0))

omit [Algebra k R] [Algebra k S] in
lemma etale_snd : (RingHom.snd R S).Etale := by
  algebraize [RingHom.snd R S]
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (0, 1))

variable [Algebra.FiniteType k R] [Algebra.FiniteType k S]

/-- The factors of a product. -/
abbrev factor (b : Bool) : (FGAlgCat.{u} k)ᵒᵖ :=
  Bool.rec (op (FGAlgCat.of k S)) (op (FGAlgCat.of k R)) b

/-- The projections of a product to its factors. -/
abbrev toFactor (b : Bool) : factor (k := k) R S b ⟶ op (FGAlgCat.of k (R × S)) :=
  Bool.rec (FGAlgCat.ofHom (AlgHom.snd k R S)).op (FGAlgCat.ofHom (AlgHom.fst k R S)).op b

lemma generate_toFactor_mem :
    Sieve.generate (Presieve.ofArrows _ (toFactor R S)) ∈
      etaleTopology k (op (FGAlgCat.of k (R × S))) := by
  intro K _ _ _ (φ : R × S →ₐ[k] K)
  have h : φ (1, 0) * φ (0, 1) = 0 := by
    rw [← map_mul, Prod.mk_mul_mk, mul_zero, zero_mul]
    exact map_zero φ
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨ψ, hψ⟩ := exists_comp_snd φ h
    exact ⟨_, toFactor R S false, ψ, Sieve.le_generate _ _ _ ⟨false⟩, etale_snd R S, hψ⟩
  · obtain ⟨ψ, hψ⟩ := exists_comp_fst φ h
    exact ⟨_, toFactor R S true, ψ, Sieve.le_generate _ _ _ ⟨true⟩, etale_fst R S, hψ⟩

lemma bijective_prod_functor :
    Function.Bijective fun x : F.functor.obj (FGAlgCat.of k (R × S)) ↦
      (F.functor.map (FGAlgCat.ofHom (AlgHom.fst k R S)) x,
        F.functor.map (FGAlgCat.ofHom (AlgHom.snd k R S)) x) := by
  have h := (Presieve.isSheafFor_arrows_iff _ _).1 ((Presieve.isSheafFor_iff_generate _).2
    (isSheaf_forget F _ (generate_toFactor_mem (k := k) R S)))
  constructor
  · intro x y hxy
    refine eq_of_forall_map_eq (generate_toFactor_mem (k := k) R S) fun C g hg ↦ ?_
    obtain ⟨Y, g', _, ⟨b⟩, hg⟩ := hg
    have hg' : g = (toFactor R S b).unop ≫ g'.unop := Quiver.Hom.op_inj hg.symm
    rw [hg', F.functor.map_comp]
    refine congr_arg (F.functor.map g'.unop) ?_
    cases b
    · exact congr_arg Prod.snd hxy
    · exact congr_arg Prod.fst hxy
  · rintro ⟨a, b⟩
    have hab : Presieve.Arrows.Compatible (F.obj ⋙ forget AddCommGrpCat) (toFactor R S)
        (fun i ↦ Bool.rec b a i) := by
      intro i j Z f g hfg
      have h1 (x : R × S) : f.unop.hom.hom ((toFactor R S i).unop.hom.hom x) =
          g.unop.hom.hom ((toFactor R S j).unop.hom.hom x) :=
        congr_arg (fun f : Z ⟶ op (FGAlgCat.of k (R × S)) ↦ f.unop.hom.hom x) hfg
      have h2 (h : (0 : Z.unop.obj) = 1) (x y : F.obj.obj (op Z)) : x = y :=
        have := subsingleton_of_zero_eq_one h
        (subsingleton_functor F Z.unop).elim x y
      cases i <;> cases j
      · have h3 : f = g := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext
          (AlgHom.ext fun s ↦ h1 (0, s))))
        rw [h3]
      · refine h2 ?_ _ _
        exact (map_zero f.unop.hom.hom).symm.trans ((h1 (1, 0)).trans (map_one g.unop.hom.hom))
      · refine h2 ?_ _ _
        exact (map_zero f.unop.hom.hom).symm.trans ((h1 (0, 1)).trans (map_one g.unop.hom.hom))
      · have h3 : f = g := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext
          (AlgHom.ext fun r ↦ h1 (r, 0))))
        rw [h3]
    obtain ⟨t, ht, -⟩ := h _ hab
    exact ⟨t, Prod.ext (ht true) (ht false)⟩

end

lemma isFlasqueOnFiniteType_functor (I : EtaleSheaf k) [Injective I] :
    IsFlasqueOnFiniteType I.functor where
  bijective_prod R S := bijective_prod_functor I R S
  exists_retraction A B := exists_retraction_of_injective A B I.functor
    fun R S _ _ _ _ _ _ _ _ _ _ ↦ functor_map_injective I
      (f := FGAlgCat.ofHom (IsScalarTower.toAlgHom k R S))
      (RingHom.etale_algebraMap.2 inferInstance)
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)

end StatementNotions.EtaleCohomology
