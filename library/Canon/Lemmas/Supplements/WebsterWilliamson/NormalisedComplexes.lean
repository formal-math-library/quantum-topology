import Canon.Lemmas.Supplements.WebsterWilliamson.DerivedUnits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Generated

/-!
# Complexes with an invertible counit

Let `D` be an exact functor with a left adjoint `R` and a transformation `τ` from the identity to
`D`. The example to keep in mind is the category of towers of modules `M m` over `ℤ / ℓ ^ m`, where
`D` moves every member one step up, `R` takes the tower of the reductions of `M (m + 1)` modulo
`ℓ ^ m`, and `τ` consists of the transitions. The transformation corresponds to a map from the
complex `R F` to `F`, and this file compares two properties of a bounded complex `F` of flat
objects: that this map is a quasi-isomorphism, and that `F` has no maps to the complexes whose
cohomology is built from the kernels and the cokernels of `τ`.

## Main definition

* `Supplements.IsInvertible τ adj F`: the map from `R F` to `F` is a quasi-isomorphism.

## Main results

* `Supplements.eq_zero_of_comp_singleFunctor_map`: if the map is a quasi-isomorphism, then `τ` is
  injective on the maps from `F` to an object.
* `Supplements.exists_isInvertible`: a complex without maps of the second kind is isomorphic to a
  complex of flat objects for which the map is a quasi-isomorphism.
-/

open CategoryTheory Limits Abelian DerivedCategory FurtherNotions.WebsterWilliamson WebsterWilliamson
open HomologicalComplex (single singleMapHomologicalComplex)

universe w w' v u

noncomputable section

namespace Supplements

variable {A : Type u} [Category.{v} A] [Abelian A]

variable {D : A ⥤ A} [D.Additive] (τ : 𝟭 A ⟶ D)

/-- A transformation from the identity, applied to complexes. -/
@[simps]
def mapComplexes : 𝟭 (CochainComplex A ℤ) ⟶ D.mapHomologicalComplex (.up ℤ) where
  app K := { f i := τ.app (K.X i), comm' _ _ _ := (τ.naturality _).symm }
  naturality _ _ f := by ext i; exact τ.naturality (f.f i)

/-- On a complex in one degree, the transformation is given by its value at the object. -/
theorem mapComplexes_single (W : A) (i : ℤ) :
    (mapComplexes τ).app ((single A (.up ℤ) i).obj W) ≫
      (singleMapHomologicalComplex D (.up ℤ) i).hom.app W = (single A (.up ℤ) i).map (τ.app W) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.single_map_f_self, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, mapComplexes_app_f]
  exact (τ.naturality_assoc _ _).symm

section Null

variable {P : ObjectProperty A} [IsClosedUnderExact P] [P.ContainsZero]

/-- The middle object of an exact sequence of five objects lies in `P`, if the cokernel of the first
map and the kernel of the last one do. -/
theorem prop_of_exact_of_cokernel {X₁ X₂ X₃ X₄ X₅ : A} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄}
    {f₄ : X₄ ⟶ X₅} {w₁ : f₁ ≫ f₂ = 0} {w₂ : f₂ ≫ f₃ = 0} {w₃ : f₃ ≫ f₄ = 0}
    (h₁ : (ShortComplex.mk f₁ f₂ w₁).Exact) (h₂ : (ShortComplex.mk f₂ f₃ w₂).Exact)
    (h₃ : (ShortComplex.mk f₃ f₄ w₃).Exact) (hc : P (cokernel f₁)) (hk : P (kernel f₄)) : P X₃ := by
  obtain ⟨Z, hZ, hZ'⟩ := P.exists_prop_of_containsZero
  have w : cokernel.desc f₁ f₂ w₁ ≫ kernel.lift f₄ f₃ w₃ = 0 := by
    simp [← cancel_epi (cokernel.π f₁), ← cancel_mono (kernel.ι f₄), w₂]
  let φ : ShortComplex.mk f₂ f₃ w₂ ⟶ ShortComplex.mk (cokernel.desc f₁ f₂ w₁) f₃
      (by simp [← cancel_epi (cokernel.π f₁), w₂]) := ⟨cokernel.π f₁, 𝟙 _, 𝟙 _, by simp, by simp⟩
  let ψ : ShortComplex.mk _ _ w ⟶ ShortComplex.mk (cokernel.desc f₁ f₂ w₁) f₃
      (by simp [← cancel_epi (cokernel.π f₁), w₂]) := ⟨𝟙 _, 𝟙 _, kernel.ι f₄, by simp, by simp⟩
  have : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π f₁))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 X₃))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 X₄))
  have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 (cokernel f₁)))
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 X₃))
  have : Mono ψ.τ₃ := inferInstanceAs (Mono (kernel.ι f₄))
  exact IsClosedUnderExact.prop_of_exact (f₁ := (0 : Z ⟶ _)) (f₄ := (0 : _ ⟶ Z)) (w₁ := zero_comp)
    (w₃ := comp_zero) ((ShortComplex.exact_iff_mono _ rfl).2 h₁.mono_cokernelDesc)
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h₂))
    ((ShortComplex.exact_iff_epi _ rfl).2 h₃.epi_kernelLift) hZ' hc hk hZ'

variable [PreservesFiniteLimits D] [PreservesFiniteColimits D]

/-- On the cohomology of a complex, the transformation is given by its value at the cohomology. -/
theorem exists_homologyMap_mapComplexes (L : CochainComplex A ℤ) (i : ℤ) :
    ∃ (e : L.homology i ≅ L.homology i)
      (e' : ((D.mapHomologicalComplex _).obj L).homology i ≅ D.obj (L.homology i)),
      HomologicalComplex.homologyMap ((mapComplexes τ).app L) i ≫ e'.hom =
        e.hom ≫ τ.app (L.homology i) :=
  ⟨(L.sc i).mapHomologyIso (𝟭 A), (L.sc i).mapHomologyIso D,
    (Iso.eq_comp_inv _).1 ((ShortComplex.homologyMap_mapNatTrans (L.sc i) τ).trans
      (Category.assoc _ _ _).symm)⟩

variable [HasDerivedCategory.{w} A]

/-- The cohomology of the cone of `τ` on a complex is built from a cokernel and a kernel of `τ`. -/
theorem prop_homology_mappingCone (hk : ∀ X, P (kernel (τ.app X)))
    (hc : ∀ X, P (cokernel (τ.app X))) (L : CochainComplex A ℤ) (i : ℤ) :
    P ((CochainComplex.mappingCone ((mapComplexes τ).app L)).homology i) := by
  have hT := mappingCone_triangle_distinguished ((mapComplexes τ).app L)
  refine prop_of_exact_of_cokernel (CochainComplex.homologyMap_exact₂_of_distTriang _ hT i)
    (CochainComplex.homologyMap_exact₃_of_distTriang _ hT i (i + 1))
    (CochainComplex.homologyMap_exact₁_of_distTriang _ hT i (i + 1)) ?_ ?_
  · obtain ⟨e, e', he⟩ := exists_homologyMap_mapComplexes τ L i
    exact P.prop_of_iso (cokernel.mapIso _ _ e e' he).symm (hc _)
  · obtain ⟨e, e', he⟩ := exists_homologyMap_mapComplexes τ L (i + 1)
    exact P.prop_of_iso (kernel.mapIso _ _ e e' he).symm (hk _)

/-- For an object without maps to the bounded below complexes with cohomology in `P`, the
transformation is bijective on the maps to a bounded below complex. -/
theorem bijective_comp_mapComplexes (hk : ∀ X, P (kernel (τ.app X)))
    (hc : ∀ X, P (cokernel (τ.app X))) {K : DerivedCategory A}
    (hK : ∀ (N : DerivedCategory A) (c : ℤ), N.IsGE c →
      (∀ i, P ((homologyFunctor A i).obj N)) → ∀ f : K ⟶ N, f = 0)
    {L : CochainComplex A ℤ} (c : ℤ) [L.IsStrictlyGE c] :
    Function.Bijective fun f : K ⟶ Q.obj L ↦ f ≫ Q.map ((mapComplexes τ).app L) := by
  have hT := mappingCone_triangle_distinguished ((mapComplexes τ).app L)
  have := CochainComplex.isStrictlyGE_mappingCone (K := L) (L := (D.mapHomologicalComplex _).obj L)
    ((mapComplexes τ).app L) c c (c - 1)
  let N : DerivedCategory A := Q.obj (CochainComplex.mappingCone ((mapComplexes τ).app L))
  have hN (i : ℤ) : P ((homologyFunctor A i).obj N) :=
    P.prop_of_iso ((homologyFunctorFactors A i).app _).symm (prop_homology_mappingCone τ hk hc L i)
  refine ⟨fun f g hfg ↦ sub_eq_zero.1 ?_, fun g ↦ ?_⟩
  · obtain ⟨h, hh⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
      (Pretriangulated.inv_rot_of_distTriang _ hT) (f - g)
        ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 hfg))
    have : h = 0 := hK (N⟦(-1 : ℤ)⟧) c (TStructure.t.isGE_shift N (c - 1) (-1) c (by lia)) (fun i ↦
      P.prop_of_iso (((homologyFunctor A 0).shiftIso (-1) i (-1 + i) rfl).app N).symm (hN _)) h
    exact hh.trans ((congrArg (· ≫ _) this).trans zero_comp)
  · obtain ⟨f, hf⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT g
      (hK N (c - 1) inferInstance hN _)
    exact ⟨f, hf.symm⟩

end Null

variable [HasExt.{w'} A] [EnoughInjectives A] [HasDerivedCategory.{w} A] {Φ : ObjectProperty A}
  (hΦ : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ Φ V) {R : A ⥤ A} [R.Additive] (adj : R ⊣ D)
  (hD : ∀ (J : A) [Injective J], extAcyclic Φ (D.obj J))

/-- The map from `R F` to the complex `F` that corresponds to `τ`. -/
abbrev counitMap (F : CochainComplex A ℤ) : (R.mapHomologicalComplex (.up ℤ)).obj F ⟶ F :=
  (adj.mapComplexes.homEquiv F F).symm ((mapComplexes τ).app F)

/-- The map from `R F` to the complex `F` that corresponds to `τ` is a quasi-isomorphism. -/
def IsInvertible (F : CochainComplex A ℤ) : Prop :=
  QuasiIso (counitMap τ adj F)

section Flat

variable {F : CochainComplex A ℤ} {a b : ℤ} (ha : F.IsStrictlyGE a) (hb : F.IsStrictlyLE b)
  (hF : ∀ i, Φ (F.X i))

include hΦ hD ha hb hF

/-- If the map from `R F` to `F` is a quasi-isomorphism, then `τ` is injective on the maps from `F`
to a bounded below complex. -/
theorem eq_zero_of_comp_mapComplexes (h : IsInvertible τ adj F) {L : CochainComplex A ℤ} (c : ℤ)
    [L.IsStrictlyGE c] (f : Q.obj F ⟶ Q.obj L) (hf : f ≫ Q.map ((mapComplexes τ).app L) = 0) :
    f = 0 := by
  have : QuasiIso (counitMap τ adj F) := h
  obtain ⟨I, i, hi, hI, hIc⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K := L) c
  have := CochainComplex.isKInjective_of_injective I c
  obtain ⟨φ, hφ⟩ := Q_map_surjective_of_isKInjective F I (f ≫ Q.map i)
  dsimp only at hφ
  have h₁ := Q_map_eq_zero_of_homEquiv hΦ adj hD ha hb hF c (f := counitMap τ adj F ≫ φ) (by
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, ← (mapComplexes τ).naturality,
      Functor.id_map, Functor.map_comp, hφ, Category.assoc, ← Functor.map_comp, ← Functor.id_map i,
      (mapComplexes τ).naturality, Functor.map_comp, reassoc_of% hf, zero_comp])
  rw [Functor.map_comp] at h₁
  have h₂ := (cancel_epi _).1 (h₁.trans comp_zero.symm)
  exact (cancel_mono (Q.map i)).1 (hφ.symm.trans (h₂.trans zero_comp.symm))

/-- The map from `R F` to `F` is a quasi-isomorphism, if `τ` is injective on the maps from `F` to
itself and the unit at `F` factors through `τ`. -/
theorem isInvertible_of_comp_eq
    {v : Q.obj F ⟶ Q.obj ((R.mapHomologicalComplex _).obj F)}
    (hv : v ≫ Q.map ((mapComplexes τ).app ((R.mapHomologicalComplex _).obj F)) =
      Q.map (adj.mapComplexes.unit.app F))
    (h : ∀ f : Q.obj F ⟶ Q.obj F, f ≫ Q.map ((mapComplexes τ).app F) = 0 → f = 0) :
    IsInvertible τ adj F := by
  obtain ⟨I, i, hi, hI, hIc⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    (K := (R.mapHomologicalComplex _).obj F) a
  have := CochainComplex.isKInjective_of_injective I a
  obtain ⟨φ, hφ⟩ := Q_map_surjective_of_isKInjective F I (v ≫ Q.map i)
  dsimp only at hφ
  have hu : adj.mapComplexes.unit.app F ≫ (D.mapHomologicalComplex _).map (counitMap τ adj F) =
      (mapComplexes τ).app F :=
    (adj.mapComplexes.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hτ {K L : CochainComplex A ℤ} (f : K ⟶ L) :
      Q.map f ≫ Q.map ((mapComplexes τ).app L) =
        Q.map ((mapComplexes τ).app K) ≫ Q.map ((D.mapHomologicalComplex _).map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((mapComplexes τ).naturality f)
  have h₁ := Q_map_eq_zero_of_homEquiv hΦ adj hD ha hb hF a (f := counitMap τ adj F ≫ φ - i) (by
    rw [Adjunction.homEquiv_unit, Functor.map_sub, Preadditive.comp_sub, Functor.map_comp,
      reassoc_of% hu, Functor.map_sub, Functor.map_comp, ← hτ, hφ, Category.assoc, hτ,
      reassoc_of% hv, Functor.map_comp, sub_self])
  have h₂ : Q.map (counitMap τ adj F) ≫ v = 𝟙 _ := by
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, hφ] at h₁
    exact (cancel_mono (Q.map i)).1
      ((Category.assoc _ _ _).trans (h₁.trans (Category.id_comp _).symm))
  have h₃ : v ≫ Q.map (counitMap τ adj F) = 𝟙 _ := by
    refine sub_eq_zero.1 (h _ ?_)
    rw [Preadditive.sub_comp, Category.assoc, hτ, reassoc_of% hv, ← Functor.map_comp, hu,
      Category.id_comp, sub_self]
  exact (isIso_Q_map_iff_quasiIso _ _).1 ⟨v, h₂, h₃⟩

/-- If the map from `R F` to `F` is a quasi-isomorphism, then `τ` is injective on the maps from `F`
to an object in one degree. -/
theorem eq_zero_of_comp_singleFunctor_map (h : IsInvertible τ adj F) {W : A} {i : ℤ}
    (f : Q.obj F ⟶ (singleFunctor A i).obj W) (hf : f ≫ (singleFunctor A i).map (τ.app W) = 0) :
    f = 0 := by
  refine eq_zero_of_comp_mapComplexes τ hΦ adj hD ha hb hF h (L := (single A _ i).obj W) i f ?_
  refine (cancel_mono (Q.map ((singleMapHomologicalComplex D (.up ℤ) i).hom.app W))).1 ?_
  have := congr(Q.map $(mapComplexes_single τ W i))
  rw [Functor.map_comp] at this
  exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) this).trans (hf.trans zero_comp.symm))

end Flat

include hΦ hD in
/-- Let `K` be a bounded complex without maps to the complexes with cohomology in `P`, and let `P`
contain the kernels and the cokernels of `τ`. Then `K` is isomorphic to a bounded complex `F` of
objects in `Φ` for which the map from `R F` to `F` is a quasi-isomorphism. -/
theorem exists_isInvertible [Φ.IsClosedUnderIsomorphisms] [Φ.ContainsZero]
    (hb : ∀ {X Y : A}, Φ X → Φ Y → Φ (X ⊞ Y))
    (hΦ' : ∀ {V}, (∀ (J : A) [Injective J] (x : Ext V (D.obj J) 1), x = 0) → Φ V)
    {P : ObjectProperty A} [IsClosedUnderExact P] [P.ContainsZero]
    [PreservesFiniteLimits D] [PreservesFiniteColimits D]
    (hk : ∀ X, P (kernel (τ.app X))) (hc : ∀ X, P (cokernel (τ.app X))) {K : Plus A}
    (hK : (cohomologyProperty P).leftOrthogonal K) {b : ℤ} (hKb : K.IsLE b) :
    ∃ F : CochainComplex.Plus A, (∃ n, F.obj.IsStrictlyLE n) ∧ (∀ i, Φ (F.obj.X i)) ∧
      IsInvertible τ adj F.obj ∧ Nonempty (Plus.Q.obj F ≅ K) := by
  obtain ⟨a, ha⟩ := K.property
  have : K.obj.IsLE b := (K.isLE_ι_obj_iff b).2 hKb
  have : K.obj.IsLE (a + (b - a).toNat) := TStructure.t.isLE_of_le K.obj b _ (by lia)
  have hK' (N : DerivedCategory A) (c : ℤ) (hc : N.IsGE c)
      (hN : ∀ i, P ((homologyFunctor A i).obj N)) (f : K.obj ⟶ N) : f = 0 :=
    congr(($(hK (Y := ⟨N, c, hc⟩) (ObjectProperty.homMk f) hN)).hom)
  obtain ⟨F, ha', hb', hF, ⟨e⟩⟩ := exists_iso_Q_obj (T := fun W ↦ ∃ J, Injective J ∧ D.obj J = W) hb
    hΦ (fun {V} hV {W} ⟨J, _, hJ⟩ {i j} hij ↦ by
      subst hJ
      exact (forall_ext_eq_zero_iff (n := (j - i).toNat) (by lia)).1 (by
        obtain ⟨n, hn⟩ : ∃ n, (j - i).toNat = n + 1 := ⟨(j - i).toNat - 1, by lia⟩
        rw [hn]
        exact hD J hV n))
    (fun {V} j h ↦ hΦ' fun J _ ↦ (forall_ext_eq_zero_iff (by simp)).2 (h _ ⟨J, ‹_›, rfl⟩)) a
    (b - a).toNat K.obj (by
      rintro _ ⟨J, _, rfl⟩ i hi f
      let e := (singleMapHomologicalComplex D (.up ℤ) i).app J
      obtain ⟨f', hf'⟩ := (bijective_comp_mapComplexes τ hk hc hK' (L := (single A _ i).obj J) i).2
        (f ≫ Q.map e.inv)
      have h₀ : f' = 0 := eq_zero_of_injective K.obj hi f'
      exact (cancel_mono (Q.map e.inv)).1 (hf'.symm.trans ((congrArg (· ≫ _) h₀).trans
        (zero_comp.trans zero_comp.symm))))
  have hF' (N : DerivedCategory A) (c : ℤ) (hN : N.IsGE c)
      (h : ∀ i, P ((homologyFunctor A i).obj N)) (f : Q.obj F ⟶ N) : f = 0 :=
    (cancel_epi e.hom).1 ((hK' N c hN h _).trans comp_zero.symm)
  obtain ⟨v, hv⟩ := (bijective_comp_mapComplexes τ hk hc hF'
    (L := (R.mapHomologicalComplex _).obj F) a).2 (Q.map (adj.mapComplexes.unit.app F))
  exact ⟨⟨F, a, ha'⟩, ⟨_, hb'⟩, hF, isInvertible_of_comp_eq τ hΦ adj hD ha' hb' hF hv fun f hf ↦
    (bijective_comp_mapComplexes τ hk hc hF' a).1 (hf.trans zero_comp.symm),
      ⟨Plus.ι.preimageIso e.symm⟩⟩

end Supplements
