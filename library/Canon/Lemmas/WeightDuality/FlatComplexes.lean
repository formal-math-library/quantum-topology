import Canon.Lemmas.Supplements.WebsterWilliamson.AdicFlatSystems
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# Complexes of adic systems of flat modules

The members of a complex of adic systems of flat modules over the rings `ℤ / ℓ ^ m` are iterated
extensions of the first members. If the cohomology sheaves of the first members are constructible,
and zero in high degrees, then the complex is a constructible complex of `ℓ`-adic sheaves.

## Main result

* `WeightDuality.constructibleComplex_of_isAdicFlat`
-/

open CategoryTheory DerivedCategory Limits Opposite FurtherNotions.WebsterWilliamson WebsterWilliamson
  Supplements.WebsterWilliamson Supplements.ModuleSystem

noncomputable section

namespace WeightDuality

section Abelian

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {ℓ : ℕ}

theorem isZero_obj_zero {H : ℕᵒᵖ ⥤ B} (h : IsAdicSystem ℓ H) : IsZero (H.obj (op 0)) := by
  obtain ⟨w, -⟩ := h 0
  rw [pow_zero, one_smul, Category.id_comp] at w
  have := epi_map_of_le h (Nat.le_succ 0)
  exact IsZero.of_epi_eq_zero _ w

theorem isAdicFlat_of_isZero {H : ℕᵒᵖ ⥤ B} (hH : IsZero H) : IsAdicFlat ℓ H := by
  have h m : IsZero (H.obj m) := ((evaluation _ _).obj m).map_isZero hH
  exact ⟨fun m ↦ ⟨(h _).eq_of_tgt _ _, ⟨CokernelCofork.IsColimit.ofπ _ _ (fun _ _ ↦ 0)
    (fun _ _ ↦ (h _).eq_of_src _ _) fun _ _ _ _ ↦ (h _).eq_of_src _ _⟩⟩,
      fun m X x _ ↦ ⟨X, 𝟙 X, inferInstance, 0, (h _).eq_of_tgt _ _⟩⟩

/-- A map of complexes that is the cokernel of the multiplication by `c` in every degree. -/
theorem exists_isIso_cokernelDesc {K L : CochainComplex B ℤ} {c : ℕ} {f : K ⟶ L}
    (hf : ∀ i, ∃ w : (c • 𝟙 (K.X i)) ≫ f.f i = 0, Nonempty (IsColimit (CokernelCofork.ofπ _ w))) :
    ∃ h : (c • 𝟙 K) ≫ f = 0, IsIso (cokernel.desc _ _ h) := by
  have h : (c • 𝟙 K) ≫ f = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ (hf i).choose
  let hc : IsColimit (CokernelCofork.ofπ f h) := HomologicalComplex.isColimitOfEval _ _ fun i ↦
    (CokernelCofork.isColimitMapCoconeEquiv _ _).symm (hf i).choose_spec.some
  have e : cokernel.desc _ _ h = ((cokernelIsCokernel _).coconePointUniqueUpToIso hc).hom := by
    rw [← cancel_epi (cokernel.π _), cokernel.π_desc]
    exact ((cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom hc .one).symm
  exact ⟨h, e ▸ inferInstance⟩

variable (G : A ⥤ ℕᵒᵖ ⥤ B) [G.Additive]

/-- The `m`-th members of a complex, for a functor `G` with projective systems as values. -/
abbrev members (m : ℕ) : CochainComplex A ℤ ⥤ CochainComplex B ℤ :=
  (G ⋙ (evaluation _ _).obj (op m)).mapHomologicalComplex _

variable {G} {P : CochainComplex A ℤ} (hP : ∀ i, IsAdicFlat ℓ (G.obj (P.X i)))

include hP

/-- The first members of a complex of adic systems of flat modules are the kernels of the transition
maps. -/
theorem exists_shortExact_members (m : ℕ) :
    ∃ (i : (members G 1).obj P ⟶ (members G (m + 1)).obj P)
      (p : (members G (m + 1)).obj P ⟶ (members G m).obj P) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).ShortExact := by
  choose ν hν₁ hν₂ hν₃ hν₄ using fun i ↦ (hP i).exists_mono m
  let i : (members G 1).obj P ⟶ (members G (m + 1)).obj P :=
    { f := ν
      comm' n n' _ := comp_app_of_comp_eq_smul (hP n) (G.map (P.d n n')) (hν₂ n) (hν₂ n') }
  let p : (members G (m + 1)).obj P ⟶ (members G m).obj P :=
    { f n := (G.obj (P.X n)).map (homOfLE m.le_succ).op
      comm' n n' _ := (G.map (P.d n n')).naturality _ }
  exact ⟨i, p, HomologicalComplex.hom_ext _ _ hν₃,
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
      { exact := hν₄ n, mono_f := hν₁ n, epi_g := epi_map_of_le (hP n).1 m.le_succ }⟩

theorem isZero_homology_zero (j : ℤ) : IsZero (((members G 0).obj P).homology j) :=
  (HomologicalComplex.ExactAt.of_isZero (isZero_obj_zero (hP j).1)).isZero_homology

/-- The cohomology of the members vanishes where that of the first members does. -/
theorem isZero_homology_members {j : ℤ} (h : IsZero (((members G 1).obj P).homology j)) (m : ℕ) :
    IsZero (((members G m).obj P).homology j) := by
  induction m with
  | zero => exact isZero_homology_zero hP j
  | succ m ih =>
    obtain ⟨i, p, w, hT⟩ := exists_shortExact_members hP m
    exact (hT.homology_exact₂ j).isZero_of_both_zeros (h.eq_of_src _ _) (ih.eq_of_tgt _ _)

/-- The cohomology of the members lies in a class of objects that is closed under kernels, cokernels
and extensions, if that of the first members does. -/
theorem prop_homology_members {Q : ObjectProperty B} [IsClosedUnderExact Q]
    (hQ : ∀ X, IsZero X → Q X) (h : ∀ j, Q (((members G 1).obj P).homology j)) (m : ℕ) (j : ℤ) :
    Q (((members G m).obj P).homology j) := by
  induction m generalizing j with
  | zero => exact hQ _ (isZero_homology_zero hP j)
  | succ m ih =>
    obtain ⟨i, p, w, hT⟩ := exists_shortExact_members hP m
    exact IsClosedUnderExact.prop_of_exact (hT.homology_exact₁ (j - 1) j (by simp))
      (hT.homology_exact₂ j) (hT.homology_exact₃ j (j + 1) rfl) (ih _) (h j) (ih j) (h _)

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The truncation of a complex of adic systems of flat modules in degrees at most `n` consists of
adic systems of flat modules, if the first members have no cohomology in degree `n + 1`. -/
theorem isAdicFlat_truncLE {n : ℤ} (hn : ((members G 1).obj P).ExactAt (n + 1)) (i : ℤ) :
    IsAdicFlat ℓ (G.obj ((P.truncLE n).X i)) := by
  obtain hi | rfl | hi := lt_trichotomy i n
  · exact (hP i).of_iso (G.mapIso (P.truncLEXIso n i hi).symm)
  · have h : (ShortComplex.mk (P.iCycles i) (P.d i (i + 1)) (P.iCycles_d _ _)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (P.cyclesIsKernel i (i + 1) (by simp))
    refine .of_iso (G.mapIso (P.truncLEXIsoCycles i).symm) (isAdicFlat_of_exact
      (i := G.map (P.iCycles i)) (f := G.map (P.d i (i + 1))) (g := G.map (P.d (i + 1) (i + 2)))
        (hP _) (hP _) (hP _) (fun m ↦ inferInstance)
          (fun m ↦ ⟨_, h.map (G ⋙ (evaluation _ _).obj m)⟩) (fun m ↦ ?_)
            ((HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 2) (by simp) (by simp; lia)).1 hn))
    rw [← NatTrans.comp_app, ← G.map_comp, P.d_comp_d, G.map_zero, zero_app]
  · exact isAdicFlat_of_isZero (G.map_isZero ((P.truncLE n).isZero_of_isStrictlyLE n i hi))

omit hP in
variable (G P) in
/-- The members of the cohomology of a complex. -/
def homologyMemberIso (m : ℕ) (j : ℤ) :
    (G.obj (P.homology j)).obj (op m) ≅ ((members G m).obj P).homology j :=
  ((P.sc j).mapHomologyIso (G ⋙ (evaluation _ _).obj (op m))).symm

/-- The cohomology of a complex of adic systems of flat modules vanishes where that of its first
members does. -/
theorem isZero_homology [G.Faithful] {j : ℤ} (h : IsZero (((members G 1).obj P).homology j)) :
    IsZero (P.homology j) := by
  have h' : IsZero (G.obj (P.homology j)) := Functor.isZero _ fun m ↦
    (isZero_homology_members hP h m.unop).of_iso (homologyMemberIso G P m.unop j)
  exact (IsZero.iff_id_eq_zero _).2 (G.map_injective (h'.eq_of_src _ _))

end Abelian

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  {ℓ : ℕ} {G : A ⥤ ℕᵒᵖ ⥤ B} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {P : CochainComplex.Plus A} (hP : ∀ i, IsAdicFlat ℓ (G.obj (P.obj.X i)))

include hP

/-- The members of the cohomology of a complex in the derived category lie in a class of objects
closed under kernels, cokernels and extensions, if the cohomology of the first members does. -/
theorem prop_homologyFunctor_members {Q : ObjectProperty B} [IsClosedUnderExact Q]
    [Q.IsClosedUnderIsomorphisms] (hQ : ∀ X, IsZero X → Q X)
    (h : ∀ j, Q (((members G 1).obj P.obj).homology j)) (m : ℕ) (j : ℤ) :
    Q ((G.obj ((Plus.homologyFunctor A j).obj (Plus.Q.obj P))).obj (op m)) :=
  let i : (Plus.homologyFunctor A j).obj (Plus.Q.obj P) ≅ P.obj.homology j :=
    (homologyFunctorFactors A j).app P.obj
  Q.prop_of_iso ((G ⋙ (evaluation _ _).obj (op m)).mapIso i ≪≫ homologyMemberIso G P.obj m j).symm
    (prop_homology_members hP hQ h m j)

/-- A bounded below complex of adic systems of flat modules is isomorphic to a bounded one in the
derived category, if the cohomology of its first members is zero in degrees above `b`. -/
theorem exists_isStrictlyLE_isAdicFlat [G.Faithful] {b : ℤ}
    (hb : ∀ j, b < j → IsZero (((members G 1).obj P.obj).homology j)) :
    ∃ P' : CochainComplex.Plus A, P'.obj.IsStrictlyLE b ∧
      (∀ i, IsAdicFlat ℓ (G.obj (P'.obj.X i))) ∧ Nonempty (Plus.Q.obj P' ≅ Plus.Q.obj P) := by
  have : P.obj.IsLE b := (P.obj.isLE_iff b).2 fun j hj ↦
    (P.obj.exactAt_iff_isZero_homology j).2 (isZero_homology hP (hb j hj))
  obtain ⟨a, ha⟩ := P.property
  have (i : ℤ) : Mono ((P.obj.ιTruncLE b).f i) := inferInstanceAs
    (Mono ((HomologicalComplex.ιTruncLE P.obj (ComplexShape.embeddingUpIntLE b)).f i))
  let P' : CochainComplex.Plus A := ⟨P.obj.truncLE b, a, (CochainComplex.isStrictlyGE_iff _ _).2
    fun i hi ↦ .of_mono ((P.obj.ιTruncLE b).f i) (P.obj.isZero_of_isStrictlyGE a i hi)⟩
  let f : P' ⟶ P := ObjectProperty.homMk (P.obj.ιTruncLE b)
  have : IsIso (Plus.ι.map (Plus.Q.map f)) := inferInstanceAs (IsIso (Q.map (P.obj.ιTruncLE b)))
  have := isIso_of_fully_faithful Plus.ι (Plus.Q.map f)
  exact ⟨P', inferInstanceAs ((P.obj.truncLE b).IsStrictlyLE b), isAdicFlat_truncLE hP
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hb _ (lt_add_one b))),
      ⟨asIso (Plus.Q.map f)⟩⟩

end Plus

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- A complex of adic systems is normalised. -/
theorem isNormalised_of_isAdicSystem {P : CochainComplex (Adic.ModuleSystem S F E) ℤ}
    (hP : ∀ i, IsAdicSystem ℓ (P.X i).obj.obj.a) : IsNormalised P := fun m ↦ by
  obtain ⟨h, h'⟩ := exists_isIso_cokernelDesc
    (f := (NatTrans.mapHomologicalComplex (transition S F E m) (.up ℤ)).app P) fun i ↦ hP i m
  exact ⟨h, inferInstance⟩

/-- A complex of adic systems of flat modules is a constructible complex, if the cohomology sheaves
of its first members are constructible, and zero in degrees above `b`. -/
theorem constructibleComplex_of_isAdicFlat [S.IsAlgebraic] [FiniteDimensional ℚ_[ℓ] E]
    [NeZero (ℓ : k)] {P : CochainComplex.Plus (Adic.ModuleSystem S F E)}
    (hP : ∀ i, IsAdicFlat ℓ (P.obj.X i).obj.obj.a) (h : ∀ j, constructibleSheaf S F _
      ((((member S F E 1).mapHomologicalComplex _).obj P.obj).homology j)) {b : ℤ}
    (hb : ∀ j, b < j →
      IsZero ((((member S F E 1).mapHomologicalComplex _).obj P.obj).homology j)) :
    Adic.constructibleComplex S F E (Plus.Q.obj P) := by
  let G : Adic.ModuleSystem S F E ⥤ ℕᵒᵖ ⥤ _ := ObjectProperty.ι _ ⋙ forgetSystem S F _
  obtain ⟨P', hb', hP', e⟩ := exists_isStrictlyLE_isAdicFlat (G := G) hP hb
  exact triangEnvelope_iff.2 ⟨fun j m ↦ prop_homologyFunctor_members (G := G) hP
    (fun _ ↦ constructibleSheaf_of_isZero) h m.unop j, P', ⟨b, hb'⟩, fun i ↦ (hP' i).2,
      isNormalised_of_isAdicSystem fun i ↦ (hP' i).1, e⟩

end WeightDuality
