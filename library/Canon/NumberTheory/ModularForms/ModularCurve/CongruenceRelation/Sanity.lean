import Canon.Lemmas.ComplementaryLemmas.EtalePush.ConstantRank
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Frobenius
import Canon.Lemmas.ComplementaryLemmas.EtalePush.TorsionBaseChange
import Canon.Lemmas.ComplementaryLemmas.EtalePush.TraceSystem
import Canon.Lemmas.ComplementaryLemmas.UniversalLevelCurve
import Canon.NumberTheory.ModularForms.ModularCurve.CongruenceRelation

namespace ModularCurveCongruenceRelationSanity

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open MonoidalCategory MonObj

universe u

section Ordinary

variable {S : Scheme.{u}}

/-- A point under a supersingular geometric fibre (`E_x[p](K) = 0`, Hasse invariant
zero) lies outside the ordinary locus.
Catalogue: nt-def-ordinary-locus-of-a-modular-curve-hasse-invariant. -/
theorem notMem_ordinaryLocus_of_supersingular (E : Scheme.EllipticCurve S) (p : ℕ)
    (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ S)
    (hx : torsionPoints E.obj p (Over.mk x) = ⊥) (s : S) (hs : s ∈ Set.range x) :
    s ∉ E.ordinaryLocus p := fun h => interior_subset h K x hs hx

/-- Every point of the ordinary locus has only ordinary geometric fibres: each has a nonzero
`K`-point of order `p`.
Catalogue: nt-def-ordinary-locus-of-a-modular-curve-hasse-invariant. -/
theorem ne_bot_of_mem_ordinaryLocus (E : Scheme.EllipticCurve S) (p : ℕ) {s : S}
    (hs : s ∈ E.ordinaryLocus p) (K : Type u) [Field K] [IsAlgClosed K]
    (x : Spec (.of K) ⟶ S) (hx : s ∈ Set.range x) :
    torsionPoints E.obj p (Over.mk x) ≠ ⊥ :=
  interior_subset hs K x hx

/-- If every geometric fibre of `E` is ordinary, the ordinary locus is all of `S`.
Catalogue: nt-def-ordinary-locus-of-a-modular-curve-hasse-invariant. -/
theorem ordinaryLocus_eq_top (E : Scheme.EllipticCurve S) (p : ℕ)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ S),
      torsionPoints E.obj p (Over.mk x) ≠ ⊥) :
    E.ordinaryLocus p = ⊤ := by
  have hset : E.ordinaryPoints p = Set.univ := by
    refine Set.eq_univ_of_forall fun s => ?_
    intro K _ _ x _
    exact h K x
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_top, Scheme.EllipticCurve.ordinaryLocus,
    TopologicalSpace.Opens.coe_interior, hset, interior_univ]

/-- On `M_n ⊗ 𝔽_p`: a point under a supersingular geometric fibre of the universal curve
`E_n ⊗ 𝔽_p` is not in `H_n`.
Catalogue: nt-def-ordinary-locus-of-a-modular-curve-hasse-invariant. -/
theorem notMem_levelOrdinaryLocus_of_supersingular {n : ℕ}
    (X : UniversalLevelCurve.{u} n) (p : ℕ) (K : Type u) [Field K] [IsAlgClosed K]
    (x : Spec (.of K) ⟶ modPFibre X.M p)
    (hx : torsionPoints ((Scheme.EllipticCurve.pullback (prod.fst : modPFibre X.M p ⟶ X.M)).obj
      X.E).obj p (Over.mk x) = ⊥) (s : modPFibre X.M p) (hs : s ∈ Set.range x) :
    s ∉ X.ordinaryLocus p :=
  notMem_ordinaryLocus_of_supersingular _ p K x hx s hs

end Ordinary

section Coefficients

open scoped TensorProduct

/-- The stalks of `Sym^k R¹f_* ℤ/N` are `Sym^k (ℤ/N)²`, for `N = ℓ^m` and an elliptic curve `f` with
a level structure. -/
theorem nonempty_stalk_equiv {S : Scheme.{0}} (E : Scheme.EllipticCurve S) (ℓ k m : ℕ)
    [NeZero (ℓ ^ m)] [IsFinite (torsionScheme E.obj (ℓ ^ m)).hom]
    [AlgebraicGeometry.Etale (torsionScheme E.obj (ℓ ^ m)).hom] {P Q : 𝟙_ (Over S) ⟶ E.obj.X}
    (h : IsLevelStructure E.obj (ℓ ^ m) P Q) {K : Type} [Field K] [IsAlgClosed K]
    (x : Spec (.of K) ⟶ S) :
    Nonempty (((pointSmallEtale x).sheafFiber.obj
      ((symCohomology E.obj ℓ k).obj (.op m)) : AddCommGrpCat) ≃+
        ZMod (ℓ ^ m) ⊗[ℤ] Sym[ℤ]^k (ZMod (ℓ ^ m) × ZMod (ℓ ^ m))) := by
  obtain ⟨e⟩ := TorsionValues.nonempty_equiv h x
  let i := (pointSmallEtale x).presheafFiber.map
    (toSheafify S.smallEtaleTopology (torsionSym E.obj (ℓ ^ m) k))
  have hi : IsIso i := GrothendieckTopology.Point.W_isInvertedBy_presheafFiber _ _
    (GrothendieckTopology.W_toSheafify _ _)
  exact ⟨(asIso i).addCommGroupIsoToAddEquiv.symm.trans
    ((AddEquiv.ofBijective _ (TorsionStalk.bijective_value E.obj (ℓ ^ m) k x)).trans
      (AddEquiv.ofBijective _ (bijective_symModMap k _ e.toAddMonoidHom e.bijective)))⟩

end Coefficients

section HeckeCurve

variable {n p : ℕ} (C : HeckeCurve.{u} n p) {B Z : Scheme.{u}} {f : Z ⟶ C.Mp} {b : Z ⟶ B} {ℓ : ℕ}

/-- If `f : Z → M_{n,p}` classifies a `p`-isogeny, then `q₁f` classifies its source. -/
theorem map_classify_q₁ (D : HeckeDiagram n p Z) :
    LevelModuli.map (C.classify (Quot.mk _ D) ≫ C.q₁)
      (Quot.mk _ ⟨C.X.E, C.X.P, C.X.Q, C.X.isLevelStructure⟩) = Quot.mk _ D.source := by
  let f : Z ⟶ C.Mp := C.classify (Quot.mk _ D)
  let x : HeckeModuli n p C.Mp := Quot.mk _ C.isogeny
  let ξ : LevelModuli n C.X.M := Quot.mk _ ⟨C.X.E, C.X.P, C.X.Q, C.X.isLevelStructure⟩
  have e₁ : HeckeModuli.sourceProj x = LevelModuli.map C.q₁ ξ :=
    Quot.sound ⟨C.sourceIso, C.sourceIso_P, C.sourceIso_Q⟩
  have e₂ : HeckeModuli.map f x = Quot.mk _ D := (C.universal Z (Quot.mk _ D)).choose_spec.1
  have e₃ : LevelModuli.map f (HeckeModuli.sourceProj x) = Quot.mk _ D.source := by
    rw [← HeckeModuli.sourceProj_map, e₂]
    rfl
  rwa [e₁, LevelModuli.map_map] at e₃

/-- If `f : Z → M_{n,p}` classifies a `p`-isogeny, then `q₂f` classifies its target. -/
theorem map_classify_q₂ (D : HeckeDiagram n p Z) :
    LevelModuli.map (C.classify (Quot.mk _ D) ≫ C.q₂)
      (Quot.mk _ ⟨C.X.E, C.X.P, C.X.Q, C.X.isLevelStructure⟩) = Quot.mk _ D.target := by
  let f : Z ⟶ C.Mp := C.classify (Quot.mk _ D)
  let x : HeckeModuli n p C.Mp := Quot.mk _ C.isogeny
  let ξ : LevelModuli n C.X.M := Quot.mk _ ⟨C.X.E, C.X.P, C.X.Q, C.X.isLevelStructure⟩
  have e₁ : HeckeModuli.targetProj x = LevelModuli.map C.q₂ ξ :=
    Quot.sound ⟨C.targetIso, C.targetIso_P, C.targetIso_Q⟩
  have e₂ : HeckeModuli.map f x = Quot.mk _ D := (C.universal Z (Quot.mk _ D)).choose_spec.1
  have e₃ : LevelModuli.map f (HeckeModuli.targetProj x) = Quot.mk _ D.target := by
    rw [← HeckeModuli.targetProj_map, e₂]
    rfl
  rwa [e₁, LevelModuli.map_map] at e₃

/-- Let the torsion `E[ℓ^m]` of the universal curve be finite étale over `M_n × B`, as it is for
invertible `ℓ`. If `q₁f` is finite and flat of constant degree, then it has exactly one trace on
coefficients. So this part of an action is determined by the family of isogenies. -/
theorem existsUnique_coeffTrace (k : ℕ) [IsFinite (C.proj₁ f b)] [Flat (C.proj₁ f b)] {d : ℕ}
    (hd : ∀ y, (C.proj₁ f b).finrank y = d)
    (hf : ∀ m, IsFinite (torsionScheme (C.curve B).obj (ℓ ^ m)).hom)
    (he : ∀ m, AlgebraicGeometry.Etale (torsionScheme (C.curve B).obj (ℓ ^ m)).hom) :
    ∃! t : C.sheaf' f ℓ k ⋙ etalePush (C.proj₁ f b) ⟶ C.sheaf B ℓ k,
      ∀ m, IsTrace (C.proj₁ f b) ((C.pull₁ f b ℓ k).app m) (t.app m) := by
  have := locallyOfFinitePresentation_of_finrank_eq _ hd
  refine existsUnique_forall_isTrace _ fun m ↦ ?_
  let e := pullbackSquareHom C.sourceIso.hom f prod.fst _ (prod.lift_fst (f ≫ C.q₁) b)
  have : IsIso e := by
    dsimp only [e, pullbackSquareHom]
    infer_instance
  let e' : (C.source f).obj ≅ (Over.pullback (C.proj₁ f b)).mapCommGrp.obj (C.curve B).obj :=
    (IsEllipticCurve Z).ι.mapIso (asIso e)
  have := hf m.unop
  have := he m.unop
  have h := symCohomology.isIso_comap e' ℓ k m
  exact h

/-- If `q₁f` has degree `d`, then `(q₁f)_* (q₁f)^*` is multiplication by `d`. -/
theorem pullback₁_trace₁ {K : CurveCompactification (prod.snd : C.X.M ⨯ B ⟶ B)}
    (A : C.Action f b ℓ K) [IsFinite (C.proj₁ f b)] [Flat (C.proj₁ f b)] {d : ℕ}
    (hd : ∀ y, (C.proj₁ f b).finrank y = d) (k : ℕ) :
    A.pullback₁ k ≫ A.trace₁ k = d • 𝟙 (K.cohomology 1 (C.sheaf B ℓ k)) := by
  have h : C.pull₁ f b ℓ k ≫ A.coeffTrace k = d • 𝟙 _ := by
    ext m : 2
    rw [NatTrans.app_nsmul]
    exact (A.isTrace k m).comp_eq hd
  have := A.extend₁.isFinite_r
  refine (higherPullback_higherTrace _ _ _ _ _ _ _).trans ?_
  rw [extendPullback_extendTrace, h, whiskerRight_nsmul_id, whiskerRight_nsmul_id]
  rfl

/-- The map `q₁ : M_{n,p} × B → M_n × B` is finite and flat of degree `p + 1`. -/
theorem finrank_proj₁ (B : Scheme.{u}) :
    IsFinite (C.proj₁ prod.fst (prod.snd : C.Mp ⨯ B ⟶ B)) ∧
      Flat (C.proj₁ prod.fst (prod.snd : C.Mp ⨯ B ⟶ B)) ∧
        ∀ y, (C.proj₁ prod.fst (prod.snd : C.Mp ⨯ B ⟶ B)).finrank y = p + 1 := by
  have := C.isFinite_q₁
  have := C.flat_q₁
  have sq : IsPullback prod.fst (C.proj₁ prod.fst (prod.snd : C.Mp ⨯ B ⟶ B)) C.q₁ prod.fst := by
    have h := IsPullback.of_prod_fst_with_id C.q₁ B
    rwa [show prod.map C.q₁ (𝟙 B) = C.proj₁ prod.fst prod.snd from
      prod.hom_ext ((prod.map_fst _ _).trans (prod.lift_fst _ _).symm)
        ((prod.map_snd _ _).trans ((Category.comp_id _).trans (prod.lift_snd _ _).symm))] at h
  exact ⟨MorphismProperty.of_isPullback sq ‹_›, MorphismProperty.of_isPullback sq ‹_›,
    fun y ↦ (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq y).trans (C.finrank_q₁ _)⟩

end HeckeCurve

section HeckeCorrespondence

variable {ℓ n p : ℕ} (C : HeckeCorrespondence.{u} ℓ n p) (k : ℕ)

/-- `q_{1*} q_1^*` is multiplication by the degree `p + 1` of `q₁`. -/
theorem pullback₁_trace₁_eq : C.action.pullback₁ k ≫ C.action.trace₁ k = (p + 1) • 𝟙 (C.H k) := by
  obtain ⟨_, _, hd⟩ := finrank_proj₁ C.toHeckeCurve (integralBase.{u} n ℓ)
  exact pullback₁_trace₁ C.toHeckeCurve C.action hd k

/-- If the torsion `E[ℓ^m]` of the universal curve is finite étale over `M_n × ℤ[1/nℓ]`, then the
coefficients have no other trace than that of the Hecke correspondence. -/
theorem coeffTrace_eq
    (hf : ∀ m, IsFinite (torsionScheme (C.curve (integralBase.{u} n ℓ)).obj (ℓ ^ m)).hom)
    (he : ∀ m, AlgebraicGeometry.Etale
      (torsionScheme (C.curve (integralBase.{u} n ℓ)).obj (ℓ ^ m)).hom)
    (t : C.sheaf' prod.fst ℓ k ⋙ etalePush (C.proj₁ prod.fst prod.snd) ⟶ C.sheaf _ ℓ k)
    (ht : ∀ m, IsTrace (C.proj₁ prod.fst prod.snd) ((C.pull₁ prod.fst prod.snd ℓ k).app m)
      (t.app m)) : t = C.action.coeffTrace k := by
  obtain ⟨_, _, hd⟩ := finrank_proj₁ C.toHeckeCurve (integralBase.{u} n ℓ)
  exact (existsUnique_coeffTrace C.toHeckeCurve k hd hf he).unique ht (C.action.isTrace k)

/-- If `q₂^* = q₁^*`, then `T_p` is multiplication by the degree `p + 1`. -/
theorem heckeT_eq_of_pullback₂_eq (h : C.action.pullback₂ k = C.action.pullback₁ k) :
    C.heckeT k = (p + 1) • 𝟙 (C.H k) :=
  (congrArg (· ≫ C.action.trace₁ k) h).trans (pullback₁_trace₁_eq C k)

/-- `T_p ⊗ 𝔽_p` is made from the restrictions of `q_2^*` and `q_{1*}` to `Spec 𝔽_p`. -/
theorem modP_heckeT_eq_comp : HeckeCorrespondence.ModP.heckeT C k =
    Functor.whiskerRight (C.action.pullback₂ k)
        ((modPPoint C.coprime).etaleBaseChange.sheafPullback AddCommGrpCat.{u} _ _) ≫
      Functor.whiskerRight (C.action.trace₁ k) _ :=
  Functor.whiskerRight_comp _ _ _

/-- There is no Hecke correspondence at level `n = 0`: `p ∤ 0` forces `p = 1`, not prime. -/
theorem isEmpty_heckeCorrespondence_levelZero (ℓ p : ℕ) :
    IsEmpty (HeckeCorrespondence.{u} ℓ 0 p) :=
  ⟨fun C ↦ C.prime.ne_one (by simpa using C.coprime)⟩

variable [Fact p.Prime] {C} (D : C.ModP)

/-- `φ₁ : M_n ⊗ 𝔽_p → M_{n,p} ⊗ 𝔽_p` is a section of `q₁`. -/
theorem proj₁_phi₁ : C.proj₁ (C.classify D.isogenies.phi₁) prod.snd = 𝟙 (modPFibre C.X.M p) :=
  prod.hom_ext ((prod.lift_fst _ _).trans ((UniversalLevelCurve.hom_ext C.X
      (map_classify_q₁ C.toHeckeCurve D.isogenies.frobeniusDiagram)).trans
        (Category.id_comp _).symm))
    ((prod.lift_snd _ _).trans (Category.id_comp _).symm)

/-- The push-forward in `F_p` is inverse to the pull-back along `q₁φ₁ = id`. -/
theorem frobenius_pullback₁_trace₁ :
    D.frobenius.pullback₁ k ≫ D.frobenius.trace₁ k = 𝟙 (D.H k) := by
  have h := proj₁_phi₁ D
  have : IsIso (C.proj₁ (C.classify D.isogenies.phi₁) prod.snd) := h ▸ inferInstance
  have := pullback₁_trace₁ C.toHeckeCurve D.frobenius (d := 1)
    (fun y ↦ congrFun (Scheme.Hom.finrank_eq_one_of_isIso _) y) k
  rwa [one_smul] at this

/-- `q₂φ₁ = q₁φ₂`, as `F` ends at the curve where `V` begins. -/
theorem proj₂_phi₁ : C.proj₂ (C.classify D.isogenies.phi₁) (prod.snd : modPFibre C.X.M p ⟶ _) =
    C.proj₁ (C.classify D.isogenies.phi₂) prod.snd :=
  prod.hom_ext ((prod.lift_fst _ _).trans ((UniversalLevelCurve.hom_ext C.X
      ((map_classify_q₂ C.toHeckeCurve D.isogenies.frobeniusDiagram).trans
        (map_classify_q₁ C.toHeckeCurve D.isogenies.verschiebungDiagram).symm)).trans
        (prod.lift_fst _ _).symm))
    ((prod.lift_snd _ _).trans (prod.lift_snd _ _).symm)

/-- The Frobenius `E → E^(p)` takes a section of `E` to its base change. -/
theorem section_comp_frobenius {S : Scheme.{u}} {hS : (p : Γ(S, ⊤)) = 0} {A : LevelCurve n S}
    (D : A.FrobeniusVerschiebung p hS) (P : 𝟙_ (Over S) ⟶ A.E.obj.X) :
    P ≫ (CommGrp.forget _).map D.frobenius.hom =
      EllipticCurve.pullbackSection (S.absoluteFrobenius p hS) P := by
  have h : (P ≫ (CommGrp.forget _).map D.frobenius.hom).left =
      P.left ≫ Hom.relativeFrobenius p A.E.obj.X.hom hS :=
    congrArg (P.left ≫ ·) D.frobenius_left
  refine Over.OverMorphism.ext (h.trans (pullback.hom_ext ?_ ?_))
  · refine (Category.assoc _ _ _).trans
      ((congrArg (P.left ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (EtaleFrobenius.absoluteFrobenius_comp p P.left hS _).symm.trans
      (pullbackSection_left_fst _ P).symm
  · refine (Category.assoc _ _ _).trans
      ((congrArg (P.left ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (Over.w P).trans (Over.w (EllipticCurve.pullbackSection _ P)).symm

/-- `q₂φ₁` is the absolute Frobenius of `M_n ⊗ 𝔽_p`. -/
theorem proj₂_phi₁_eq_absoluteFrobenius :
    C.proj₂ (C.classify D.isogenies.phi₁) prod.snd =
      (modPFibre C.X.M p).absoluteFrobenius p (HeckeCorrespondence.natCast_modPFibre _ _) := by
  refine prod.hom_ext ((prod.lift_fst _ _).trans (UniversalLevelCurve.hom_ext C.X
    ((map_classify_q₂ C.toHeckeCurve D.isogenies.frobeniusDiagram).trans
      (Eq.trans ?_ (LevelModuli.map_map _ _ _))))) ((subsingleton_hom_zmod p).elim _ _)
  exact Quot.sound ⟨Iso.refl _, (Category.comp_id _).trans (section_comp_frobenius D.isogenies _),
    (Category.comp_id _).trans (section_comp_frobenius D.isogenies _)⟩

/-- The map `q₁φ₂`, along which `V_p` pushes forward, is finite. The direct image along it is the
identity on étale sheaves, as for every Frobenius. -/
theorem isFinite_proj₁_phi₂ :
    IsFinite (C.proj₁ (C.classify D.isogenies.phi₂) (prod.snd : modPFibre C.X.M p ⟶ _)) ∧
      Nonempty (etalePush (C.proj₁ (C.classify D.isogenies.phi₂) prod.snd) ≅ 𝟭 _) := by
  rw [← proj₂_phi₁ D, proj₂_phi₁_eq_absoluteFrobenius D]
  have := D.compact.isProper_a
  have := D.compact.isOpenImmersion_j
  have : LocallyOfFiniteType (prod.snd : modPFibre C.X.M p ⟶ modPBase p) := by
    rw [← D.compact.j_a]
    infer_instance
  exact ⟨isFinite_absoluteFrobenius p prod.snd _, ⟨etalePushFrobeniusIso p _⟩⟩

end HeckeCorrespondence

end ModularCurveCongruenceRelationSanity
