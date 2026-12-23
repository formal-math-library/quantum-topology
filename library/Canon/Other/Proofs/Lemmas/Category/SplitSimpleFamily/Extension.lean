import Canon.Other.Proofs.Lemmas.Category.SplitSimpleFamily
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Cocontinuous linear functors out of a split semisimple category

Cocontinuous linear functors out of the ind-completion of a finite semisimple category with a
split family of simple objects are the same as families of objects indexed by the simples: every
family extends to such a functor, and every family of morphisms between the values extends to
exactly one natural transformation.
-/

universe w v u u'

namespace Canon

open CategoryTheory Limits Module

namespace IsSplitSimpleFamily

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [IsIndFiniteSemisimple k M] {ι : Type} {r : ι → M} (hr : IsSplitSimpleFamily k r)
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]

include hr

/-- Prescribed vector spaces occur as the morphisms from the simples into one object. -/
theorem exists_linearEquiv_hom (W : ι → Type v) [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] : ∃ Z : M, ∀ i, Nonempty (W i ≃ₗ[k] (r i ⟶ Z)) := by
  classical
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := IsIndFiniteSemisimple.hasColimits k (M := M)
  let b : ∀ i, Basis (Basis.ofVectorSpaceIndex k (W i)) k (W i) := fun i ↦
    Basis.ofVectorSpace k (W i)
  let f : (Σ i : ι, Basis.ofVectorSpaceIndex k (W i)) → M := fun a ↦ r a.1
  refine ⟨∐ f, fun i ↦ ?_⟩
  let ψ : W i →ₗ[k] (r i ⟶ ∐ f) := (b i).constr k fun x ↦ Sigma.ι f ⟨i, x⟩
  let hc := coproductIsCoproduct f
  refine ⟨LinearEquiv.ofBijective ψ ⟨(injective_iff_map_eq_zero ψ).2 fun w hw ↦ ?_, ?_⟩⟩
  · refine (b i).repr.injective (Finsupp.ext fun x ↦ ?_)
    have := hr.hasScalarEnd i
    have h := hw =≫ cofanProj hc ⟨i, x⟩
    have hx : Sigma.ι f ⟨i, x⟩ ≫ cofanProj hc ⟨i, x⟩ = 𝟙 (r i) := inj_cofanProj_self hc ⟨i, x⟩
    have hz : ∀ y, y ≠ x → Sigma.ι f ⟨i, y⟩ ≫ cofanProj hc ⟨i, x⟩ = 0 := fun y hy ↦
      inj_cofanProj_ne hc (fun e ↦ hy (by simpa using e))
    have hsum : ψ w ≫ cofanProj hc ⟨i, x⟩ = (b i).repr w x • 𝟙 (r i) := by
      rw [show ψ w = _ from Basis.constr_apply _ _ _ _, Finsupp.sum, Preadditive.sum_comp,
        Finset.sum_eq_single x]
      · rw [Linear.smul_comp, hx]
      · intro y _ hy
        rw [Linear.smul_comp, hz y hy, smul_zero]
      · intro hx
        simp [Finsupp.notMem_support_iff.1 hx]
    rw [hsum, zero_comp] at h
    simpa using (HasScalarEnd_o.bijective_smul_id (k := k) (X := r i)).1
      (h.trans (zero_smul k (𝟙 (r i))).symm)
  · intro g
    change g ∈ LinearMap.range ψ
    have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hr.simple i)
    obtain ⟨s, hs⟩ := exists_finset_eq_sum_cofanProj hc g
    rw [hs]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    obtain ⟨j, x⟩ := a
    by_cases h : i = j
    · subst h
      have := hr.hasScalarEnd i
      refine ⟨endScalar k (X := r i) (g ≫ cofanProj hc ⟨i, x⟩) • b i x, ?_⟩
      rw [map_smul, show ψ (b i x) = _ from Basis.constr_basis _ _ _ _, ← Category.assoc]
      conv_rhs => rw [← endScalar_smul_id (k := k) (X := r i) (g ≫ cofanProj hc ⟨i, x⟩),
        Linear.smul_comp]
      exact congrArg _ (Category.id_comp _).symm
    · have h0 : g ≫ cofanProj hc ⟨j, x⟩ = 0 := hr.hom_eq_zero i j h _
      rw [← Category.assoc, h0, zero_comp]
      exact Submodule.zero_mem _

/-- A linear functor whose morphisms out of each value are given by the linear maps on morphisms
out of the simples is cocontinuous. -/
theorem isCocontinuousLinear_of_existsUnique_desc (G : M ⥤ L) [G.Additive] [G.Linear k]
    (hG : ∀ (X : M) (Y : L) (φ : ∀ i, (r i ⟶ X) →ₗ[k] (G.obj (r i) ⟶ Y)),
      ∃! h : G.obj X ⟶ Y, ∀ i g, G.map g ≫ h = φ i g) :
    IsCocontinuousLinear k G := by
  have : G.IsLeftAdjoint := by
    refine isLeftAdjoint_iff_hasTerminal_costructuredArrow.2 fun Y ↦ ?_
    obtain ⟨Z, hZ⟩ := hr.exists_linearEquiv_hom fun i ↦ (G.obj (r i) ⟶ Y)
    let ψ : ∀ i, (G.obj (r i) ⟶ Y) ≃ₗ[k] (r i ⟶ Z) := fun i ↦ (hZ i).some
    obtain ⟨ev, hev, -⟩ := hG Z Y fun i ↦ (ψ i).symm.toLinearMap
    have hid : IsCocontinuousLinear k (𝟭 M) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    let φ : ∀ A : CostructuredArrow G Y, ∀ i,
        (r i ⟶ A.left) →ₗ[k] ((𝟭 M).obj (r i) ⟶ Z) := fun A i ↦
      (ψ i).toLinearMap ∘ₗ Linear.rightComp k (G.obj (r i)) A.hom ∘ₗ G.mapLinearMap k
    have hex := fun A ↦ hr.existsUnique_desc hid A.left Z (φ A)
    refine (IsTerminal.ofUniqueHom (Y := CostructuredArrow.mk ev)
      (fun A ↦ CostructuredArrow.homMk (hex A).choose ?_) fun A m ↦ ?_).hasTerminal
    · obtain ⟨hx, -⟩ := (hex A).choose_spec
      obtain ⟨y, -, hy⟩ := hG A.left Y fun i ↦
        Linear.rightComp k (G.obj (r i)) A.hom ∘ₗ G.mapLinearMap k
      refine (hy _ fun i g ↦ ?_).trans (hy _ fun i g ↦ rfl).symm
      have h := hx i g
      rw [Functor.id_map] at h
      change G.map g ≫ G.map (hex A).choose ≫ ev = G.map g ≫ A.hom
      rw [← G.map_comp_assoc, hev, h]
      simp [φ]
    · refine CostructuredArrow.hom_ext _ _ ((hex A).choose_spec.2 m.left fun i g ↦ ?_)
      change g ≫ m.left = ψ i (G.map g ≫ A.hom)
      rw [← CostructuredArrow.w m, ← G.map_comp_assoc, CostructuredArrow.mk_hom_eq_self, hev]
      simp
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every family of objects indexed by the simples extends to a cocontinuous linear functor. -/
theorem exists_cocontinuousLinear [HasColimitsOfSize.{v, v} L] (Λ : ι → L) :
    ∃ F : M ⥤ L, IsCocontinuousLinear k F ∧ ∀ i, Nonempty (F.obj (r i) ≅ Λ i) := by
  classical
  let b : ∀ (X : M) (i : ι), Basis (Basis.ofVectorSpaceIndex k (r i ⟶ X)) k (r i ⟶ X) :=
    fun X i ↦ Basis.ofVectorSpace k (r i ⟶ X)
  let f : ∀ X : M, (Σ i : ι, Basis.ofVectorSpaceIndex k (r i ⟶ X)) → L := fun _ a ↦ Λ a.1
  let inc : ∀ (X : M) (i : ι), (r i ⟶ X) →ₗ[k] (Λ i ⟶ ∐ f X) := fun X i ↦
    (b X i).constr k fun x ↦ Sigma.ι (f X) ⟨i, x⟩
  let out : ∀ {X : M} {Y : L}, (∀ i, (r i ⟶ X) →ₗ[k] (Λ i ⟶ Y)) → (∐ f X ⟶ Y) :=
    fun {X} {Y} φ ↦ Sigma.desc fun a ↦ φ a.1 (b X a.1 a.2)
  have hout : ∀ {X : M} {Y : L} (φ : ∀ i, (r i ⟶ X) →ₗ[k] (Λ i ⟶ Y)) (i : ι) (g : r i ⟶ X),
      inc X i g ≫ out φ = φ i g := by
    intro X Y φ i g
    have : Linear.rightComp k (Λ i) (out φ) ∘ₗ inc X i = φ i :=
      (b X i).ext fun x ↦ by simp [inc, out, f]
    exact LinearMap.congr_fun this g
  have hext : ∀ {X : M} {Y : L} {h h' : ∐ f X ⟶ Y},
      (∀ i g, inc X i g ≫ h = inc X i g ≫ h') → h = h' := by
    intro X Y h h' e
    refine Sigma.hom_ext _ _ fun a ↦ ?_
    simpa [inc] using e a.1 (b X a.1 a.2)
  let mapF : ∀ {X X' : M}, (X ⟶ X') → (∐ f X ⟶ ∐ f X') := fun {X} {X'} m ↦
    out fun i ↦ inc X' i ∘ₗ Linear.rightComp k (r i) m
  have hmap : ∀ {X X' : M} (m : X ⟶ X') (i : ι) (g : r i ⟶ X),
      inc X i g ≫ mapF m = inc X' i (g ≫ m) := fun {X} {X'} m i g ↦
    hout (fun j ↦ inc X' j ∘ₗ Linear.rightComp k (r j) m) i g
  let F : M ⥤ L :=
    { obj := fun X ↦ ∐ f X
      map := mapF
      map_id := fun X ↦ hext fun i g ↦ by rw [hmap, Category.comp_id, Category.comp_id]
      map_comp := fun m m' ↦ hext fun i g ↦ by
        rw [hmap, reassoc_of% (hmap m i g), hmap, Category.assoc] }
  have hadd : F.Additive := ⟨fun {X X' m m'} ↦ hext fun i g ↦ by
    change inc X i g ≫ mapF (m + m') = inc X i g ≫ (mapF m + mapF m')
    rw [Preadditive.comp_add, hmap, hmap, hmap, Preadditive.comp_add, map_add]⟩
  have hlin : F.Linear k := ⟨fun {X X'} m c ↦ hext fun i g ↦ by
    change inc X i g ≫ mapF (c • m) = inc X i g ≫ (c • mapF m)
    rw [Linear.comp_smul, hmap, hmap, Linear.comp_smul, map_smul]⟩
  have hUP : ∀ (X : M) (Y : L) (φ : ∀ i, (r i ⟶ X) →ₗ[k] (F.obj (r i) ⟶ Y)),
      ∃! h : F.obj X ⟶ Y, ∀ i g, F.map g ≫ h = φ i g := by
    intro X Y φ
    let ψ : ∀ i, (r i ⟶ X) →ₗ[k] (Λ i ⟶ Y) := fun i ↦
      Linear.leftComp k Y (show Λ i ⟶ F.obj (r i) from inc (r i) i (𝟙 (r i))) ∘ₗ φ i
    refine ⟨out ψ, fun i g ↦ hext fun j q ↦ ?_, fun h hh ↦ hext fun i g ↦ ?_⟩
    · change inc (r i) j q ≫ mapF g ≫ out ψ = inc (r i) j q ≫ φ i g
      rw [reassoc_of% (hmap g j q), hout]
      simp only [ψ, LinearMap.comp_apply, Linear.leftComp_apply]
      by_cases h : j = i
      · subst h
        have := hr.hasScalarEnd j
        conv_lhs => rw [← endScalar_smul_id (k := k) q, Linear.smul_comp, Category.id_comp,
          map_smul, Linear.comp_smul]
        conv_rhs => rw [← endScalar_smul_id (k := k) q, map_smul, Linear.smul_comp]
      · simp [hr.hom_eq_zero j i h q]
    · refine Eq.trans ?_ (hout ψ i g).symm
      simp only [ψ, LinearMap.comp_apply, Linear.leftComp_apply]
      rw [← hh i g]
      change inc X i g ≫ h = inc (r i) i (𝟙 (r i)) ≫ mapF g ≫ h
      simp [reassoc_of% (hmap g i (𝟙 (r i)))]
  refine ⟨F, hr.isCocontinuousLinear_of_existsUnique_desc F hUP, fun i ↦ ⟨?_⟩⟩
  have := hr.hasScalarEnd i
  let φ : ∀ j, (r j ⟶ r i) →ₗ[k] (Λ j ⟶ Λ i) := fun j ↦
    if h : j = i then
      { toFun := fun q ↦ endScalar k (eqToHom (congrArg r h.symm) ≫ q) • eqToHom (congrArg Λ h)
        map_add' := fun q q' ↦ by rw [Preadditive.comp_add, endScalar_add, add_smul]
        map_smul' := fun c q ↦ by
          rw [Linear.comp_smul, endScalar_smul, mul_smul, RingHom.id_apply] }
    else 0
  refine ⟨out φ, inc (r i) i (𝟙 (r i)), hext fun j q ↦ ?_, by simp [hout, φ]⟩
  rw [reassoc_of% (hout φ j q)]
  by_cases h : j = i
  · subst h
    simp only [φ, dite_true, LinearMap.coe_mk, AddHom.coe_mk, eqToHom_refl, Category.id_comp,
      Linear.smul_comp, ← map_smul, endScalar_smul_id]
    exact (Category.comp_id _).symm
  · simp [φ, h, hr.hom_eq_zero j i h q]

variable {G G' : M ⥤ L} (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')

include hG in
/-- Natural transformations out of a cocontinuous linear functor agree if they agree on the
simples. -/
theorem natTrans_ext {η η' : G ⟶ G'} (h : ∀ i, η.app (r i) = η'.app (r i)) : η = η' :=
  NatTrans.ext (funext fun X ↦ hr.hom_ext hG fun i g ↦ by
    rw [η.naturality, η'.naturality, h i])

include hG hG' in
/-- A family of morphisms between the values at the simples extends to exactly one natural
transformation. -/
theorem existsUnique_natTrans (θ : ∀ i, G.obj (r i) ⟶ G'.obj (r i)) :
    ∃! η : G ⟶ G', ∀ i, η.app (r i) = θ i := by
  obtain ⟨_, _, _⟩ := hG'
  let φ : ∀ (X : M) (i : ι), (r i ⟶ X) →ₗ[k] (G.obj (r i) ⟶ G'.obj X) := fun X i ↦
    Linear.leftComp k (G'.obj X) (θ i) ∘ₗ G'.mapLinearMap k
  choose η hη using fun X ↦ (hr.existsUnique_desc hG X (G'.obj X) (φ X)).exists
  refine ⟨{ app := η, naturality := fun X X' m ↦ hr.hom_ext hG fun i g ↦ ?_ }, fun i ↦ ?_,
    fun η' h ↦ hr.natTrans_ext hG fun i ↦ (h i).trans ?_⟩
  · rw [← G.map_comp_assoc, hη, reassoc_of% (hη X i g)]
    simp [φ]
  all_goals
    refine hr.hom_ext hG (h := _) (h' := _) fun j q ↦ ?_
    rw [hη]
    by_cases h' : j = i
    · subst h'
      have := hr.hasScalarEnd j
      obtain ⟨_, _, _⟩ := hG
      conv_lhs => rw [← endScalar_smul_id (k := k) q]
      conv_rhs => rw [← endScalar_smul_id (k := k) q]
      simp only [φ, LinearMap.comp_apply, Linear.leftComp_apply, Functor.coe_mapLinearMap,
        Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp,
        Category.id_comp, Category.comp_id]
    · obtain ⟨_, _, _⟩ := hG
      simp [φ, hr.hom_eq_zero j i h' q]

include hG hG' in
/-- A family of isomorphisms between the values at the simples extends to a natural
isomorphism. -/
theorem exists_natIso (e : ∀ i, G.obj (r i) ≅ G'.obj (r i)) :
    ∃ E : G ≅ G', ∀ i, E.hom.app (r i) = (e i).hom := by
  obtain ⟨η, hη, -⟩ := hr.existsUnique_natTrans hG hG' fun i ↦ (e i).hom
  obtain ⟨η', hη', -⟩ := hr.existsUnique_natTrans hG' hG fun i ↦ (e i).inv
  exact ⟨⟨η, η', hr.natTrans_ext hG fun i ↦ by simp [hη, hη'],
    hr.natTrans_ext hG' fun i ↦ by simp [hη, hη']⟩, hη⟩

end IsSplitSimpleFamily

end Canon
