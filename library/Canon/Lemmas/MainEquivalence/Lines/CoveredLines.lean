import Canon.LanglandsStatement.StackLine
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.LanglandsStatement.Whittaker.CoproductPushout
import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Canon.Lemmas.MainEquivalence.Lines.FlatGluing

/-!
# Lines on covers of a point

Points of a prestack under a given point have coproducts, and their algebras are pushouts.  So lines
given on a finite flat cover glue to a module, and elements of a line are elements on the cover that
agree.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_coproduct_under`: the coproducts.
* `LanglandsStatement.exists_glued_module`: lines on a cover glue to a module.
* `LanglandsStatement.StackLine.exists_of_cover`: elements of a line on a cover.
* `LanglandsStatement.exists_finite_smooth_cover`: smooth covers have finite ones.
-/

universe u v w

open CategoryTheory DerivedGeometry TensorProduct

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (Z : ClassicalPrestack k)

/-- Points under a point have coproducts, with pushouts as algebras. -/
theorem exists_coproduct_under {z : Z.obj} (b c : Under z) :
    ∃ (d : Under z) (i : b ⟶ d) (j : c ⟶ d),
      (∀ {e : Under z} (f : b ⟶ e) (g : c ⟶ e), ∃ h : d ⟶ e, i ≫ h = f ∧ j ≫ h = g) ∧
        IsPushout (Z.p.map b.hom) (Z.p.map c.hom) (Z.p.map i.right) (Z.p.map j.right) := by
  obtain ⟨C, i₀, j₀, hC, -⟩ := exists_pushout (Z.p.map b.hom) (Z.p.map c.hom)
  obtain ⟨w, m, ε, hm⟩ := Z.exists_lift_iso b.right i₀
  obtain ⟨n, hn, hcn⟩ := Z.exists_factor c.hom (b.hom ≫ m) (j₀ ≫ ε.hom) (by
    rw [Z.p.map_comp, hm, ← Category.assoc, hC.w, Category.assoc])
  refine ⟨Under.mk (b.hom ≫ m), Under.homMk m, Under.homMk n hcn, fun {e} f g => ?_, ?_⟩
  · have hf : Z.p.map b.hom ≫ Z.p.map f.right = Z.p.map c.hom ≫ Z.p.map g.right := by
      rw [← Z.p.map_comp, ← Z.p.map_comp, Under.w, Under.w]
    obtain ⟨h, hh, hmh⟩ := Z.exists_factor m f.right (ε.inv ≫ hC.desc _ _ hf) (by
      rw [hm, Category.assoc, Iso.hom_inv_id_assoc, hC.inl_desc])
    refine ⟨Under.homMk h ((Category.assoc _ _ _).trans (by rw [hmh, Under.w])), ?_, ?_⟩
    · ext
      exact hmh
    · ext
      refine Z.hom_ext_of_factor c.hom ?_ ?_
      · change Z.p.map (n ≫ h) = _
        rw [Z.p.map_comp, hn, hh, Category.assoc, Iso.hom_inv_id_assoc, hC.inr_desc]
      · change c.hom ≫ n ≫ h = _
        rw [reassoc_of% hcn, hmh, Under.w, Under.w]
  · exact hC.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) ε (by simp) (by simp) (by simp [hm])
      (by simp [hn])

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- A semilinear map of lines whose image spans is a base change. -/
theorem isSemilinearBaseChange_of_span {A R : Type u} [CommRing A] [CommRing R] {φ : A →+* R}
    {M N : Type u} [AddCommGroup M] [Module A M] [Module.Invertible A M] [AddCommGroup N]
    [Module R N] [Module.Invertible R N] {f : M →ₛₗ[φ] N}
    (hf : Submodule.span R (Set.range f) = ⊤) : f.IsSemilinearBaseChange := by
  let _ := φ.toAlgebra
  let _ := Module.compHom N φ
  have : IsScalarTower A R N := .of_algebraMap_smul fun _ _ => rfl
  let f' : M →ₗ[A] N := { toFun := f, map_add' := map_add f, map_smul' := f.map_smulₛₗ }
  have hsurj : Function.Surjective (f'.liftBaseChange R) := LinearMap.range_eq_top.1 <|
    top_unique <| hf ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun x => ⟨1 ⊗ₜ x, by
      simp [f']⟩)
  exact IsBaseChange.of_equiv (f := f') (LinearEquiv.ofBijective (f'.liftBaseChange R)
    (Module.Invertible.bijective_of_surjective hsurj)) fun x => by simp

/-- Lines over a pushout of algebras are base changes. -/
theorem exists_addEquiv_of_isPushout {A B C D : CommAlgCat.{u} k} {f : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (h : IsPushout f g i j) [Algebra A B] [Algebra A C]
    (hf : algebraMap A B = f.hom.toRingHom) (hg : algebraMap A C = g.hom.toRingHom)
    {M N : Type u} [AddCommGroup M] [Module A M] [Module C M] [IsScalarTower A C M]
    [Module.Invertible C M] [AddCommGroup N] [Module D N] [Module.Invertible D N] (u : M →+ N)
    (hu : ∀ (s : C) x, u (s • x) = j.hom s • u x)
    (hspan : Submodule.span D (Set.range u) = ⊤) :
    ∃ E : B ⊗[A] M ≃+ N, ∀ s x, E (s ⊗ₜ x) = i.hom s • u x := by
  let _ : Algebra B D := i.hom.toRingHom.toAlgebra
  let _ : Algebra C D := j.hom.toRingHom.toAlgebra
  let _ : Algebra A D := (f ≫ i).hom.toRingHom.toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq fun a => congrArg i.hom (congr($hf a)).symm
  have : IsScalarTower A C D := .of_algebraMap_eq fun a =>
    (congr(CommAlgCat.Hom.hom $(h.w) a)).trans (congrArg j.hom (congr($hg a)).symm)
  have := CommAlgCat.algebraIsPushout_of_isPushout h hf hg rfl rfl
  let ul : M →ₛₗ[j.hom.toRingHom] N := { toFun := u, map_add' := u.map_add, map_smul' := hu }
  let e := AddEquiv.ofBijective ul.tensorLift ((LinearMap.isSemilinearBaseChange_iff _).1
    (isSemilinearBaseChange_of_span hspan))
  refine ⟨(Algebra.IsPushout.cancelBaseChange A B C D M).symm.toAddEquiv.trans e, fun s x => ?_⟩
  change e ((Algebra.IsPushout.cancelBaseChange A B C D M).symm (s ⊗ₜ x)) = _
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul]
  rfl

/-- **Lines glue along finite flat covers.** -/
theorem exists_glued_module {A : CommAlgCat.{u} k} {J : Type w} [Category.{v} J]
    (S : J ⥤ CommAlgCat.{u} k) (κ : ∀ b, A ⟶ S.obj b)
    (hκ : ∀ {b c : J} (f : b ⟶ c), κ b ≫ S.map f = κ c)
    (hJ : ∀ b c : J, ∃ (d : J) (i : b ⟶ d) (j : c ⟶ d),
      (∀ {e : J} (f : b ⟶ e) (g : c ⟶ e), ∃ h : d ⟶ e, i ≫ h = f ∧ j ≫ h = g) ∧
        IsPushout (κ b) (κ c) (S.map i) (S.map j))
    (M : ∀ b, ModuleCat.{u} (S.obj b)) (hM : ∀ b, Module.Invertible (S.obj b) (M b))
    (μ : ∀ {b c : J}, (b ⟶ c) → M b →+ M c)
    (h₁ : ∀ {b c : J} (f : b ⟶ c) (s : S.obj b) (x : M b), μ f (s • x) = (S.map f).hom s • μ f x)
    (h₂ : ∀ {b c : J} (f : b ⟶ c), Submodule.span (S.obj c) (Set.range (μ f)) = ⊤)
    (h₃ : ∀ (b : J) (x : M b), μ (𝟙 b) x = x)
    (h₄ : ∀ {b c d : J} (f : b ⟶ c) (g : c ⟶ d) (x : M b), μ (f ≫ g) x = μ g (μ f x))
    {ι : Type u} [Finite ι] (a : ι → J) (hflat : ∀ i, (κ (a i)).hom.toRingHom.Flat)
    (hcov : ∀ p : PrimeSpectrum A, ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (κ (a i)).hom.toRingHom)) :
    ∃ (N : ModuleCat.{u} A) (m : ∀ b, N →ₛₗ[(κ b).hom.toRingHom] M b),
      (∀ {b c : J} (f : b ⟶ c) x, μ f (m b x) = m c x) ∧
      (∀ i, (m (a i)).IsSemilinearBaseChange) ∧
      (∀ x : ∀ i, M (a i), (∀ (i j : ι) {c : J} (f : a i ⟶ c) (g : a j ⟶ c),
        μ f (x i) = μ g (x j)) → ∃ n, ∀ i, m (a i) n = x i) ∧
      ∀ {b : J} {y y' : M b}, (∀ (i : ι) {c : J}, (a i ⟶ c) → ∀ g : b ⟶ c, μ g y = μ g y') →
        y = y' := by
  let _ (b : J) : Algebra A (S.obj b) := (κ b).hom.toRingHom.toAlgebra
  let _ (b : J) : Module A (M b) := Module.compHom _ (κ b).hom.toRingHom
  have (b : J) : IsScalarTower A (S.obj b) (M b) := .of_algebraMap_smul fun _ _ => rfl
  have (i : ι) : Module.Flat A (S.obj (a i)) := hflat i
  let μ' {b c : J} (f : b ⟶ c) : M b →ₗ[A] M c :=
    { toFun := μ f
      map_add' := map_add _
      map_smul' := fun r x => (h₁ f _ x).trans
        (congrArg (· • μ f x) (congr(CommAlgCat.Hom.hom $(hκ f) r))) }
  have h : IsCartesianFamily (fun {_ _} f => (S.map f).hom.toRingHom) μ' :=
    { ring_comp := fun f g s => by rw [S.map_comp]; rfl
      map_smul := h₁
      map_id := h₃
      map_comp := h₄
      exists_coproduct := fun b c => by
        obtain ⟨d, i, j, hd, hp⟩ := hJ b c
        exact ⟨d, i, j, hd, exists_addEquiv_of_isPushout hp rfl rfl (μ j) (h₁ j) (h₂ j)⟩ }
  have hB (p : PrimeSpectrum A) :
      ∃ i q, PrimeSpectrum.comap (algebraMap A (S.obj (a i))) q = p := hcov p
  obtain ⟨m, hm, hm'⟩ := h.exists_extension a hB
  refine ⟨ModuleCat.of A (gluedModule μ' a), fun b =>
    { toFun := m b, map_add' := map_add _, map_smul' := map_smul (m b) }, hm', fun i => ?_,
    fun x hx => ⟨⟨x, hx⟩, fun i => hm i _⟩, fun hy => h.eq_of_forall_map_eq a hB hy⟩
  refine (LinearMap.isSemilinearBaseChange_iff _).2 ?_
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp (h.bijective_liftBaseChange a i)
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul s x => exact congrArg (s • ·) (hm i x).symm

variable {Z : ClassicalPrestack k}

/-- Elements of lines glue along finite flat covers. -/
theorem StackLine.exists_of_cover (L : StackLine Z) {z : Z.obj} {ι : Type u} [Finite ι]
    (a : ι → Under z) (hflat : ∀ i, (Z.p.map (a i).hom).hom.toRingHom.Flat)
    (hcov : ∀ p : PrimeSpectrum (Z.p.obj z), ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (Z.p.map (a i).hom).hom.toRingHom)) :
    (∀ x : ∀ i, L.module (a i).right, (∀ (i j : ι) {c : Under z} (f : a i ⟶ c) (g : a j ⟶ c),
      L.map f.right (x i) = L.map g.right (x j)) →
        ∃ y : L.module z, ∀ i, L.map (a i).hom y = x i) ∧
      ∀ {b : Under z} {y y' : L.module b.right},
        (∀ (i : ι) {c : Under z}, (a i ⟶ c) → ∀ g : b ⟶ c, L.map g.right y = L.map g.right y') →
          y = y' := by
  obtain ⟨N, m, hm, -, hN, h⟩ := exists_glued_module (Under.forget z ⋙ Z.p)
    (fun b => Z.p.map b.hom)
    (fun f => (Z.p.map_comp _ _).symm.trans (congrArg Z.p.map (Under.w f)))
    (fun b c => Z.exists_coproduct_under b c) (fun b => L.module b.right)
    (fun b => L.invertible b.right) (fun f => L.map f.right) (fun f => L.map_smul f.right)
    (fun f => L.span_range_map f.right)
    (fun b => L.map_id b.right) (fun f g => L.map_comp f.right g.right) a hflat hcov
  refine ⟨fun x hx => ?_, h⟩
  obtain ⟨n, hn⟩ := hN x hx
  refine ⟨m (Under.mk (𝟙 z)) n, fun i => ?_⟩
  rw [← hn i, ← hm (Under.homMk (a i).hom (Category.id_comp _) : Under.mk (𝟙 z) ⟶ a i)]
  rfl

/-- A smooth cover has a finite part that covers. -/
theorem exists_finite_smooth_cover {A : Type u} [CommRing A] {J : Type w} {S : J → Type u}
    [∀ b, CommRing (S b)] (φ : ∀ b, A →+* S b)
    (h : ∀ p : PrimeSpectrum A, ∃ b, (φ b).Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap (φ b))) :
    ∃ (ι : Type u) (_ : Finite ι) (a : ι → J), (∀ i, (φ (a i)).Flat) ∧
      ∀ p : PrimeSpectrum A, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (φ (a i))) := by
  choose b hb hp using h
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun p => Set.range (PrimeSpectrum.comap (φ (b p)))) fun p => by
      let _ := (φ (b p)).toAlgebra
      have : Algebra.Smooth A (S (b p)) := hb p
      exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := A) (S := S (b p))).isOpen_range.mem_nhds (hp p)
  refine ⟨t, inferInstance, fun p => b p, fun p => ?_, fun p => ?_⟩
  · let _ := (φ (b p)).toAlgebra
    have : Algebra.Smooth A (S (b p)) := hb p
    exact Algebra.Smooth.flat A (S (b p))
  · have hp' : p ∈ ⋃ q ∈ t, Set.range (PrimeSpectrum.comap (φ (b q))) := ht ▸ trivial
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 hp'
    exact ⟨⟨q, hq⟩, hpq⟩

end LanglandsStatement
