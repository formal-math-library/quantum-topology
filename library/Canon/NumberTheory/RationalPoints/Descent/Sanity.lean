import Canon.NumberTheory.RationalPoints.Descent
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite NumberField
  IsDedekindDomain Relation
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- `Spec A` as an object of `Over (Spec R)`. -/
local notation "𝒮[" R ", " A "]" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The structure morphism `Spec L ⟶ Spec k` in `Over (Spec k)`. -/
local notation "ρ[" k ", " L "]" => Over.homMk (U := 𝒮[k, L]) (V := 𝒮[k, k])
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) (Eq.symm (Spec.map_comp
    (CommRingCat.ofHom (algebraMap k k)) (CommRingCat.ofHom (algebraMap k L))))

set_option quotPrecheck false in
/-- `Spec φ : Spec B ⟶ Spec A` over `Spec R`, for `φ : A →ₐ[R] B`. -/
local notation "σ[" R ", " A ", " B ", " φ "]" => Over.homMk (U := 𝒮[R, B]) (V := 𝒮[R, A])
  (Spec.map (CommRingCat.ofHom (φ : A →+* B)))
  (by simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

/-- Two factorisations `A → B → C`, `A → B' → C` of the same `R`-algebra map give the same
composite `Spec C ⟶ Spec A` over `Spec R`. -/
theorem homMk_spec_comp_homMk_spec {R A B B' C : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing B'] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R B'] [Algebra R C]
    (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (φ' : A →ₐ[R] B') (ψ' : B' →ₐ[R] C)
    (h : ψ.comp φ = ψ'.comp φ') :
    σ[R, B, C, ψ] ≫ σ[R, A, B, φ] = σ[R, B', C, ψ'] ≫ σ[R, A, B', φ'] :=
  Over.OverMorphism.ext (by
    simp only [Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← AlgHom.comp_toRingHom, h])

/-- `Spec φ` followed by the structure morphism of `Spec A` is the structure morphism of
`Spec B`, for a `K`-algebra map `φ : A → B`. -/
theorem homMk_spec_comp_structure {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (w) :
    Over.homMk (U := 𝒮[K, B]) (V := 𝒮[K, A])
      (Spec.map (CommRingCat.ofHom (φ : A →+* B))) w ≫ ρ[K, A] = ρ[K, B] :=
  Over.OverMorphism.ext (by
    simp only [Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      AlgHom.comp_algebraMap])

section Torsor

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- Local triviality has content: the projection `P ⟶ T` of every `G`-torsor is an
epimorphism of schemes (fppf coverings are effective epimorphic, the topology being
subcanonical). Catches a `Torsor` whose local-triviality field is vacuous.
Catalogue: nt-not-convention-g-torsor-means-fppf-torsor-h-1-x-g-abbreviates-fp. -/
theorem RightTorsor.epi_proj_left {T : Over S} (P : RightTorsor G T) : Epi P.proj.left :=
  ⟨fun {Y} a b hab =>
    ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := fppfTopology)
      (yoneda.obj Y)) _ P.generate_mem_fppfTopology).isSeparatedFor.ext
      fun Z f ⟨W, c, d, hd, hcd⟩ => by
        cases hd
        simp only [yoneda_obj_obj, ← hcd, op_comp, yoneda_obj_map, unop_comp, Quiver.Hom.unop_op,
          Category.assoc, TypeCat.ofHom_apply, hab]⟩

/-- Two torsors have the same class in `H¹(T, G)` iff they are joined by a chain of
`G`-equivariant maps over `T`. Catches a quotient by maps that need not be equivariant (which
collapses `H¹` to a point, every torsor mapping to the trivial one over `T`).
Catalogue: nt-not-convention-g-torsor-means-fppf-torsor-h-1-x-g-abbreviates-fp. -/
theorem torsorClass_mk_eq_iff {T : Over S} (P Q : RightTorsor G T) :
    (Quot.mk _ P : TorsorClass G T) = Quot.mk _ Q ↔
      EqvGen (fun P Q : RightTorsor G T => ∃ e : P.obj ⟶ Q.obj, e ≫ Q.proj = P.proj ∧
        ∀ {W : Over S} (x : W ⟶ P.obj) (a : W ⟶ G),
          lift x a ≫ RightActObj.act ≫ e = lift (x ≫ e) a ≫ RightActObj.act) P Q :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- Comparison with `IsTorsor` (ht-def-torsor-for-a-group-scheme): a `RightTorsor` over the base
itself (`T = S`, the terminal object `Over.mk (𝟙 S)`) is a `G`-torsor in the sense of
`Canon.AlgebraicGeometry.Group.Torsor`. The shear map `P ×_S G ⟶ P ×_S P` is an isomorphism (its
inverse is `(p, q) ↦ (p, p⁻¹q)`, from simple transitivity on points) and the fppf covering is an
fpqc covering. Catches a covering condition in a topology finer than fpqc.
Catalogue: nt-not-convention-g-torsor-means-fppf-torsor-h-1-x-g-abbreviates-fp. -/
theorem RightTorsor.isTorsor (P : RightTorsor G (Over.mk (𝟙 S))) : IsTorsor G P.obj where
  isIso_shear := by
    obtain ⟨g, hg, -⟩ := P.existsUnique_act (fst P.obj P.obj) (snd P.obj P.obj)
      (Over.mkIdTerminal.hom_ext _ _)
    obtain ⟨g₀, -, hu⟩ := P.existsUnique_act (fst P.obj G) RightActObj.act
      (Over.mkIdTerminal.hom_ext _ _)
    refine ⟨⟨lift (fst P.obj P.obj) g, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
      CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩
    · simp only [Category.assoc, lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      refine (hu _ ?_).trans (hu _ ?_).symm
      · dsimp only
        have e : lift (fst P.obj G) (lift (fst P.obj G) RightActObj.act ≫ g) =
            lift (fst P.obj G) (RightActObj.act (M := G)) ≫ lift (fst P.obj P.obj) g := by
          rw [comp_lift, lift_fst]
        rw [e, Category.assoc, hg, lift_snd]
      · dsimp only
        rw [lift_fst_snd, Category.id_comp]
    · simp only [Category.assoc, lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, hg, Category.id_comp]
  generate_mem_fpqcTopology := by
    have h : P.obj.hom = P.proj.left := by
      simpa only [Over.mk_left, Over.mk_hom, Category.comp_id] using (Over.w P.proj).symm
    rw [h]
    exact GrothendieckTopology.le_def.1 fppfTopology_le_fpqcTopology _
      P.generate_mem_fppfTopology

/-- Characterisation item 2 (one direction): a `G`-torsor over `T` with a section `s : T ⟶ P`
has the trivial class, the base point of `H¹(T, G)`; `(t, g) ↦ s(t) g` is an equivariant map
over `T` from the trivial torsor. Catches a trivial torsor whose action is not right
multiplication on the `G` factor.
Catalogue: nt-not-convention-g-torsor-means-fppf-torsor-h-1-x-g-abbreviates-fp. -/
theorem RightTorsor.toClass_eq_default_of_section {T : Over S} (P : RightTorsor G T)
    (s : T ⟶ P.obj) (hs : s ≫ P.proj = 𝟙 T) : P.toClass = default :=
  (Quot.sound ⟨(lift (fst T G ≫ s) (snd T G) ≫ RightActObj.act : T ⊗ G ⟶ P.obj), by
      show (lift (fst T G ≫ s) (snd T G) ≫ RightActObj.act) ≫ P.proj = fst T G
      rw [Category.assoc, P.act_proj, lift_fst_assoc, Category.assoc, hs, Category.comp_id],
    fun {W} x a => by
      change W ⟶ T ⊗ G at x
      show lift x a ≫ lift (fst (T ⊗ G) G ≫ fst T G) ((fst (T ⊗ G) G ≫ snd T G) * snd (T ⊗ G) G) ≫
          lift (fst T G ≫ s) (snd T G) ≫ RightActObj.act =
        lift (x ≫ lift (fst T G ≫ s) (snd T G) ≫ RightActObj.act) a ≫ RightActObj.act
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, MonObj.comp_mul, Category.assoc,
        RightActObj.act_mul]⟩).symm

/-- The class map is the quotient map onto `H¹(T, G)`: `[P]` is the class of `P` itself, not of a
fixed torsor. Catches a class map constant at the base point.
Catalogue: nt-not-convention-g-torsor-means-fppf-torsor-h-1-x-g-abbreviates-fp. -/
theorem RightTorsor.toClass_eq_quot_mk {T : Over S} (P : RightTorsor G T) :
    P.toClass = Quot.mk _ P :=
  rfl

/-- `T ↦ H¹(T, G)` acts on classes by pulling back a representative. Catches a functor whose
maps send every class to the base point.
Catalogue: nt-not-convention-g-torsor-means-fppf-torsor-h-1-x-g-abbreviates-fp. -/
theorem torsorClassFunctor_map_mk {T T' : Over S} (g : T' ⟶ T) (P : RightTorsor G T) :
    (torsorClassFunctor G).map g.op (Quot.mk _ P) = Quot.mk _ (P.pullback g) :=
  rfl

/-- `H¹` is pointed and pullback is a pointed map: the pullback of the trivial torsor along
`g : T' ⟶ T` is the trivial torsor over `T'`. Catches a pullback whose action forgets the
`G`-action of `P`.
Catalogue: nt-not-convention-g-torsor-means-fppf-torsor-h-1-x-g-abbreviates-fp. -/
theorem torsorClassFunctor_map_trivial {T T' : Over S} (g : op T ⟶ op T') :
    (torsorClassFunctor G).map g (Quot.mk _ (RightTorsor.trivial G T)) =
      Quot.mk _ (RightTorsor.trivial G T') :=
  Quot.sound ⟨lift (pullback.snd _ _) (pullback.fst _ _ ≫ snd T G), lift_fst _ _, fun x a => by
    delta RightTorsor.pullback RightTorsor.trivial at x ⊢
    dsimp only [RightActObj.act] at x ⊢
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [comp_lift, lift_fst_assoc, Category.assoc, MonObj.comp_mul, lift_snd, lift_fst]
    · erw [pullback.lift_snd]
      simp only [lift_fst_assoc]
    · erw [pullback.lift_fst_assoc]
      simp only [lift_snd, MonObj.comp_mul, lift_fst_assoc]⟩

end Torsor

/-- `𝔾_m = Spec ℤ[T, T⁻¹]` over `Spec ℤ`, with Mathlib's group-object structure. -/
abbrev gmOverSpecInt : Over (Spec (.of ℤ)) :=
  (Spec (.of (LaurentPolynomial ℤ))).asOver (Spec (.of ℤ))

/-- The trivial `𝔾_m`-torsor `𝔾_m ⟶ Spec ℤ` over `Spec ℤ`. -/
def gmTrivialTorsor : RightTorsor gmOverSpecInt (Over.mk (𝟙 (Spec (.of ℤ)))) :=
  RightTorsor.trivial gmOverSpecInt _

section Unramified

variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] (G : Over (Spec (.of R))) [GrpObj G]

/-- The trivial class of `H¹(K, G)` is unramified at every `v`.
Catalogue: nt-def-unramified-torsor-class. -/
theorem isUnramifiedAt_trivial (v : HeightOneSpectrum R) :
    TorsorClass.IsUnramifiedAt (R := R) (K := K) (G := G) (Quot.mk _ (RightTorsor.trivial G _)) v :=
  ⟨Quot.mk _ (RightTorsor.trivial G _), (torsorClassFunctor_map_trivial G _).trans
    (torsorClassFunctor_map_trivial G _).symm⟩

/-- The easy half of the characterisation: the restriction to `K` of a class `σ₁ ∈ H¹(R, G)` is
unramified at every `v`, with witness the restriction of `σ₁` to `𝒪_v` (the squares
`R → K → K_v`, `R → 𝒪_v → K_v` commute).
Catalogue: nt-def-unramified-torsor-class. -/
theorem isUnramifiedAt_restrict (σ₁ : TorsorClass G 𝒮[R, R]) (v : HeightOneSpectrum R) :
    TorsorClass.IsUnramifiedAt (K := K)
      ((torsorClassFunctor G).map (σ[R, R, K, Algebra.ofId R K]).op σ₁) v := by
  refine ⟨(torsorClassFunctor G).map
    (σ[R, R, v.adicCompletionIntegers K, Algebra.ofId R (v.adicCompletionIntegers K)]).op σ₁, ?_⟩
  refine (FunctorToTypes.map_comp_apply (torsorClassFunctor G) _ _ σ₁).symm.trans
    (Eq.trans ?_ (FunctorToTypes.map_comp_apply (torsorClassFunctor G) _ _ σ₁))
  exact congrArg (fun g => (torsorClassFunctor G).map g σ₁) (by
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (homMk_spec_comp_homMk_spec _ _ _ _ (Subsingleton.elim _ _)))

/-- The restriction to `K` of a class of `H¹(R, G)` is unramified outside `S`. This holds at
every place `v`, not only when `R` has no height-one primes.
Catalogue: nt-def-unramified-outside-s. -/
theorem isUnramifiedOutside_restrict (σ₁ : TorsorClass G 𝒮[R, R]) :
    TorsorClass.IsUnramifiedOutside (K := K)
      ((torsorClassFunctor G).map (σ[R, R, K, Algebra.ofId R K]).op σ₁) :=
  fun v => isUnramifiedAt_restrict G σ₁ v

/-- With no places outside `S` (no height-one primes of `R`), every class is unramified
outside `S`. The statement is vacuous here: there is no place `v` to check.
Catalogue: nt-def-unramified-outside-s. -/
theorem isUnramifiedOutside_of_isEmpty [IsEmpty (HeightOneSpectrum R)]
    (τ : TorsorClass G 𝒮[R, K]) : τ.IsUnramifiedOutside :=
  fun v => isEmptyElim v

/-- The trivial class lies in `H¹_S(K, G)`. Catches the set of ramified classes.
Catalogue: nt-def-set-of-torsor-classes-unramified-outside-s. -/
theorem trivial_mem_unramifiedTorsorClasses :
    Quot.mk _ (RightTorsor.trivial G 𝒮[R, K]) ∈ unramifiedTorsorClasses K G :=
  fun v => isUnramifiedAt_trivial G v

/-- With no places outside `S`, `H¹_S(K, G) = H¹(K, G)`. Catches the set of ramified classes. Catalogue: nt-def-set-of-torsor-classes-unramified-outside-s. -/
theorem unramifiedTorsorClasses_eq_univ_of_isEmpty [IsEmpty (HeightOneSpectrum R)] :
    unramifiedTorsorClasses K G = Set.univ :=
  Set.eq_univ_of_forall fun τ => isUnramifiedOutside_of_isEmpty G τ

end Unramified

end AlgebraicGeometry.Scheme

end
