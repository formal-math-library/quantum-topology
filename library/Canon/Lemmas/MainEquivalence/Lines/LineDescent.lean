import Canon.Lemmas.Algebra.InvertibleRingEquiv
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SectionDescent
import Canon.Lemmas.DerivedGeometry.FlatDescent.ProductFactors
import Canon.Lemmas.LanglandsSpectral.HK.RootCoordinates
import Canon.Lemmas.MainEquivalence.Lines.CoveredLines
import Canon.Lemmas.RingTheory.InvertibleDescent
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ProductSections
import Canon.MainEquivalence.LinePrestack

/-!
# Lines descend along coverings

Maps of invertible modules glue along finite flat covers, and cosimplicial lines over the conerve of
a faithfully flat map come from lines over its source.  So the prestack of lines has étale descent,
and its points over finite products of algebras are families of points.

## Main results

* `LanglandsStatement.hasHomDescent_linePrestack`, `hasEffectiveDescent_linePrestack`
* `LanglandsStatement.hasProductHoms_linePrestack`, `hasProductPoints_linePrestack`
-/

universe u

open CategoryTheory Simplicial DerivedGeometry TensorProduct
open SimplexCategory (const mkOfLe)

noncomputable section

/-- A module with invertible faithfully flat base change is invertible. -/
theorem Module.Invertible.of_faithfullyFlat (A B M : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M] [Module.Invertible B (B ⊗[A] M)] :
    Module.Invertible A M := by
  have hs := apply_smul_comm_of_faithfullyFlat A B M
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1
    ((Ideal.eq_top_iff_one _).1 (span_dual_apply_eq_top_of_faithfullyFlat A B M))
  have h₁ : ∑ i : c.support, (c i • i.1.1) i.1.2 = 1 :=
    (Finset.sum_coe_sort c.support fun i => c i * i.1 i.2).trans hc
  refine LanglandsSpectral.invertible_of_coordinates (fun i : c.support => i.1.2)
    (fun i => c i • i.1.1) h₁ (fun m => ?_) fun i m m' => hs _ m m'
  simp_rw [fun i : c.support => hs (c i • i.1.1) m i.1.2]
  rw [← Finset.sum_smul, h₁, one_smul]

/-- A finite product of invertible modules is invertible over the product of the rings. -/
theorem Module.Invertible.pi {ι : Type*} [Finite ι] (S M : ι → Type u) [∀ i, CommRing (S i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module (S i) (M i)] [∀ i, Module.Invertible (S i) (M i)] :
    Module.Invertible (∀ i, S i) (∀ i, M i) := by
  classical
  cases nonempty_fintype ι
  choose n e ψ h using fun i =>
    LanglandsSpectral.exists_invertible_coordinates (R := S i) (M := M i)
  refine LanglandsSpectral.invertible_of_coordinates (ι := Σ i, Fin (n i))
    (fun p => Pi.single p.1 (e p.1 p.2)) (fun p =>
      { toFun := fun x => Pi.single p.1 (ψ p.1 p.2 (x p.1))
        map_add' := fun x y => by rw [Pi.add_apply, map_add, Pi.single_add]
        map_smul' := fun r x => ?_ }) ?_ (fun m => ?_) fun i m m' => ?_
  · ext j
    obtain rfl | hj := eq_or_ne j p.1 <;> simp [*]
  · ext j
    rw [Fintype.sum_sigma, Finset.sum_apply, Finset.sum_eq_single j] <;> simp +contextual [h]
  · ext j
    rw [Fintype.sum_sigma, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [LanglandsSpectral.sum_apply_smul_eq (h j)]
    · simp +contextual
    · simp
  · ext j
    obtain rfl | hj := eq_or_ne j i.1
    · simp [Module.Invertible.apply_smul_eq_swap]
    · simp [hj]

namespace LanglandsStatement

/-- A square whose corner has the universal property is a pushout. -/
theorem isPushout_of_existsUnique {C : Type*} [Category* C] {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y}
    {i : X ⟶ Z} {j : Y ⟶ Z} (w : f ≫ i = g ≫ j)
    (h : ∀ {T : C} (a : X ⟶ T) (b : Y ⟶ T), f ≫ a = g ≫ b → ∃! m : Z ⟶ T, i ≫ m = a ∧ j ≫ m = b) :
    IsPushout f g i j :=
  ⟨⟨w⟩, ⟨Limits.PushoutCocone.IsColimit.mk w (fun s => (h s.inl s.inr s.condition).choose)
    (fun s => (h s.inl s.inr s.condition).choose_spec.1.1)
    (fun s => (h s.inl s.inr s.condition).choose_spec.1.2)
    fun s m hm hm' => (h s.inl s.inr s.condition).choose_spec.2 m ⟨hm, hm'⟩⟩⟩

/-- The square over two terms of a conerve, and the one over three, are pushouts. -/
theorem isPushout_conerve {C : Type*} [Category* C] (F : SimplexCategory ⥤ C) {R : C}
    (ε : R ⟶ F.obj ⦋0⦌)
    (hε : ε ≫ F.map (const ⦋0⦌ ⦋1⦌ 0) = ε ≫ F.map (const ⦋0⦌ ⦋1⦌ 1))
    (hu : ∀ (n : ℕ) (T : C) (g : Fin (n + 1) → (F.obj ⦋0⦌ ⟶ T)), (∀ i j, ε ≫ g i = ε ≫ g j) →
      ∃! h : F.obj ⦋n⦌ ⟶ T, ∀ i, F.map (const ⦋0⦌ ⦋n⦌ i) ≫ h = g i) :
    IsPushout ε ε (F.map (const ⦋0⦌ ⦋1⦌ 0)) (F.map (const ⦋0⦌ ⦋1⦌ 1)) ∧
      IsPushout ε (ε ≫ F.map (const ⦋0⦌ ⦋1⦌ 0)) (F.map (const ⦋0⦌ ⦋2⦌ 0))
        (F.map (mkOfLe (n := 2) 1 2 (by decide))) := by
  have hc {m n : ℕ} (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (i : Fin (m + 1)) :
      F.map (const ⦋0⦌ ⦋m⦌ i) ≫ F.map f =
        F.map (const ⦋0⦌ ⦋n⦌ (f.toOrderHom i)) := (F.map_comp _ _).symm
  refine ⟨isPushout_of_existsUnique hε fun a b h => ?_,
    isPushout_of_existsUnique ?_ fun a b h => ?_⟩
  · obtain ⟨m, hm, hm'⟩ := hu 1 _ ![a, b] (by simp [Fin.forall_fin_two, h])
    exact ⟨m, ⟨hm 0, hm 1⟩, fun n hn => hm' n (Fin.forall_fin_two.2 hn)⟩
  · have h₀ := congr($hε ≫ F.map (mkOfLe (n := 2) 0 1 (by decide)))
    rw [Category.assoc, Category.assoc, hc, hc] at h₀
    rw [Category.assoc, hc]
    exact h₀
  · rw [Category.assoc] at h
    have h' : ε ≫ F.map (const ⦋0⦌ ⦋1⦌ 1) ≫ b = ε ≫ a := by
      rw [h, reassoc_of% hε]
    let g : Fin 3 → (F.obj ⦋0⦌ ⟶ _) := ![a, F.map (const ⦋0⦌ ⦋1⦌ 0) ≫ b,
      F.map (const ⦋0⦌ ⦋1⦌ 1) ≫ b]
    have hg (i : Fin 3) : ε ≫ g i = ε ≫ a := by
      fin_cases i
      exacts [rfl, h.symm, h']
    obtain ⟨m, hm, hm'⟩ := hu 2 _ g fun i j => (hg i).trans (hg j).symm
    refine ⟨m, ⟨hm 0, (hu 1 _ (fun i => g i.succ) fun i j => (hg _).trans (hg _).symm).unique
      (fun i => ?_) fun i => ?_⟩, fun n hn => hm' n fun i => ?_⟩
    · rw [← Category.assoc, hc]
      fin_cases i
      exacts [hm 1, hm 2]
    · fin_cases i <;> rfl
    · obtain ⟨h₀, h₁⟩ := hn
      fin_cases i
      · exact h₀
      · exact (congr($(hc (mkOfLe (n := 2) 1 2 (by decide)) 0) ≫ n)).symm.trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁))
      · exact (congr($(hc (mkOfLe (n := 2) 1 2 (by decide)) 1) ≫ n)).symm.trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁))

section Descended

variable {R S M M₁ M₂ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] {v₀ v₁ : M →ₗ[R] M₁} {e₁ e₂ : M₁ →+ M₂}

/-- The elements with equal images in the second term of a descent datum generate the first one
freely over the covering. -/
theorem bijective_liftBaseChange_eqLocus (E : S ⊗[R] M ≃+ M₁) (E' : S ⊗[R] M₁ ≃+ M₂)
    (h : ∀ s x, v₀ x = v₁ x → E (s ⊗ₜ x) = v₀ (s • x))
    (h₁ : ∀ s x, E' (s ⊗ₜ v₀ x) = e₁ (E (s ⊗ₜ x))) (h₂ : ∀ s x, E' (s ⊗ₜ v₁ x) = e₂ (E (s ⊗ₜ x)))
    (h₀ : ∀ x, e₁ (v₀ x) = e₂ (v₀ x)) (hv : Function.Injective v₀) :
    Function.Bijective ((LinearMap.eqLocus v₀ v₁).subtype.liftBaseChange S) := by
  let N := LinearMap.eqLocus v₀ v₁
  let c := N.subtype.liftBaseChange S
  have key (y : S ⊗[R] N) : E (N.subtype.lTensor S y) = v₀ (c y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s x => exact h s x x.2
  refine ⟨(injective_iff_map_eq_zero c).2 fun y hy => ?_, fun m => ?_⟩
  · refine Module.Flat.lTensor_preserves_injective_linearMap (M := S) N.subtype
      N.subtype_injective (E.injective ?_)
    rw [key, hy, map_zero, map_zero, map_zero]
  · have ht (t : S ⊗[R] M) : E' (v₀.lTensor S t) = e₁ (E t) ∧ E' (v₁.lTensor S t) = e₂ (E t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, and_self]
      | add x y hx hy => simp only [map_add, hx, hy, and_self]
      | tmul s x => exact ⟨h₁ s x, h₂ s x⟩
    obtain ⟨t, ht'⟩ := E.surjective (v₀ m)
    have hmem : t ∈ LinearMap.eqLocus (AlgebraTensorModule.lTensor S S v₀)
        (AlgebraTensorModule.lTensor S S v₁) :=
      E'.injective ((ht t).1.trans ((congrArg e₁ ht').trans ((h₀ m).trans
        ((congrArg e₂ ht').symm.trans (ht t).2.symm))))
    rw [Module.Flat.eqLocus_lTensor_eq] at hmem
    obtain ⟨y, rfl⟩ := hmem
    exact ⟨y, hv ((key y).symm.trans ht')⟩

end Descended

variable {k : Type u} [CommRing k]

/-- **Maps of lines glue along finite flat covers.** -/
theorem LinePoint.existsUnique_of_cover {a b : LinePoint k} {ι : Type u} [Finite ι]
    {c : ι → LinePoint k} (j : ∀ i, b ⟶ c i)
    (hflat : ∀ i, (LinePoint.Hom.base (j i)).hom.toRingHom.Flat)
    (hcov : ∀ p : PrimeSpectrum b.base, ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (LinePoint.Hom.base (j i)).hom.toRingHom))
    (w : a.base ⟶ b.base) (g : ∀ i, a ⟶ c i)
    (hg : ∀ i, LinePoint.Hom.base (g i) = w ≫ LinePoint.Hom.base (j i))
    (hc : ∀ (i i' : ι) {e : LinePoint k} (f : c i ⟶ e) (f' : c i' ⟶ e),
      j i ≫ f = j i' ≫ f' → g i ≫ f = g i' ≫ f') :
    ∃! m : a ⟶ b, LinePoint.Hom.base m = w ∧ ∀ i, m ≫ j i = g i := by
  obtain ⟨h, hu⟩ := (tautologicalLine k).exists_of_cover (z := b)
    (fun i => (Under.mk (j i) : Under (b : (linePrestack k).obj))) hflat hcov
  have hinj {y y' : b.module}
      (hy : ∀ i, LinePoint.Hom.map (j i) y = LinePoint.Hom.map (j i) y') : y = y' :=
    hu (b := Under.mk (𝟙 b)) fun i c f f' => by
      have hf : f'.right = j i ≫ f.right :=
        (Category.id_comp f'.right).symm.trans ((Under.w f').trans (Under.w f).symm)
      rw [hf]
      exact congrArg (LinePoint.Hom.map f.right) (hy i)
  obtain ⟨m, hm⟩ : ∃ m : a.module → b.module, ∀ x i,
      LinePoint.Hom.map (j i) (m x) = LinePoint.Hom.map (g i) x :=
    Classical.skolem.1 fun x => h (fun i => LinePoint.Hom.map (g i) x) fun i i' e f f' =>
      congrArg (fun u : LinePoint.Hom a e.right => u.map x)
        (hc i i' f.right f'.right ((Under.w f).trans (Under.w f').symm))
  let m' : a.module →ₛₗ[w.hom.toRingHom] b.module :=
    { toFun := m
      map_add' := fun x y => hinj fun i => by rw [map_add, hm, hm, hm, map_add]
      map_smul' := fun r x => hinj fun i => by
        rw [hm, map_smulₛₗ, map_smulₛₗ, hm]
        exact congr(CommAlgCat.Hom.hom $(hg i) r • LinePoint.Hom.map (g i) x) }
  have hspan : Submodule.span b.base (Set.range m') = ⊤ := by
    let P := Submodule.span b.base (Set.range m')
    let _ (i : ι) : Algebra b.base (c i).base := (LinePoint.Hom.base (j i)).hom.toRingHom.toAlgebra
    let _ (i : ι) : Module b.base (c i).module :=
      Module.compHom _ (LinePoint.Hom.base (j i)).hom.toRingHom
    have (i : ι) : IsScalarTower b.base (c i).base (c i).module :=
      .of_algebraMap_smul fun _ _ => rfl
    have (i : ι) : Module.Flat b.base (c i).base := hflat i
    refine Submodule.eq_top_iff'.2 fun y => (Submodule.Quotient.mk_eq_zero P).1 <|
      eq_zero_of_forall_tmul (B := fun i => (c i).base) hcov fun i => ?_
    let l : b.module →ₗ[b.base] (c i).module :=
      { LinePoint.Hom.map (j i) with map_smul' := (LinePoint.Hom.map (j i)).map_smulₛₗ }
    let L := l.liftBaseChange (c i).base
    have hL (x : b.module) : L (1 ⊗ₜ x) = LinePoint.Hom.map (j i) x := one_smul _ _
    have hL' : Function.Injective L := (Module.Invertible.bijective_of_surjective <|
      LinearMap.range_eq_top.1 <| top_unique <| (LinePoint.Hom.span_range (j i)).ge.trans <|
        Submodule.span_le.2 <| Set.range_subset_iff.2 fun x => ⟨1 ⊗ₜ x, hL x⟩).1
    let K := LinearMap.ker (AlgebraTensorModule.lTensor (c i).base (c i).base P.mkQ)
    have hK : ⊤ ≤ K.map L := (LinePoint.Hom.span_range (g i)).ge.trans <|
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun x => ⟨1 ⊗ₜ m x, ?_, (hL _).trans (hm x i)⟩
    · obtain ⟨t, ht, hty⟩ := hK (Submodule.mem_top (x := LinePoint.Hom.map (j i) y))
      obtain rfl := hL' (hty.trans (hL y).symm)
      exact ht
    · exact (congrArg ((1 : (c i).base) ⊗ₜ[b.base] ·) ((Submodule.Quotient.mk_eq_zero P).2
        (Submodule.subset_span ⟨x, rfl⟩))).trans (TensorProduct.tmul_zero _ _)
  refine ⟨⟨w, m', hspan⟩, ⟨rfl, fun i => LinePoint.Hom.ext_apply (hg i).symm fun x => hm x i⟩, ?_⟩
  rintro n ⟨rfl, hn⟩
  exact LinePoint.Hom.ext_apply rfl fun x => hinj fun i =>
    (congrArg (fun u : LinePoint.Hom a (c i) => u.map x) (hn i)).trans (hm x i).symm

/-- Maps that agree in a weak coproduct agree wherever their restrictions do. -/
theorem comp_eq_comp_of_agree {k : Type u} [CommRing k] (P : ClassicalPrestack k)
    {a b c d e : P.obj} (j : b ⟶ c) {q₀ q₁ : c ⟶ d} (hq : j ≫ q₀ = j ≫ q₁)
    (hd : ∀ (T : CommAlgCat.{u} k) (g₀ g₁ : P.p.obj c ⟶ T), P.p.map j ≫ g₀ = P.p.map j ≫ g₁ →
      ∃ h : P.p.obj d ⟶ T, P.p.map q₀ ≫ h = g₀ ∧ P.p.map q₁ ≫ h = g₁) {g : a ⟶ c}
    (hg : g ≫ q₀ = g ≫ q₁) {f f' : c ⟶ e} (hf : j ≫ f = j ≫ f') : g ≫ f = g ≫ f' := by
  obtain ⟨h, h₀, h₁⟩ := hd (P.p.obj e) (P.p.map f) (P.p.map f')
    (by rw [← P.p.map_comp, hf, P.p.map_comp])
  obtain ⟨χ, ⟨hχ, rfl⟩, -⟩ := P.existsUnique_factor q₀ f h h₀
  have hχ₁ : q₁ ≫ χ = f' := P.hom_ext_of_factor j (by rw [P.p.map_comp, hχ, h₁])
    (by rw [← reassoc_of% hq, hf])
  rw [← hχ₁, reassoc_of% hg]

/-- **Maps of lines descend along étale coverings.** -/
theorem hasHomDescent_linePrestack : (linePrestack k).HasHomDescent := by
  intro a b c d j q₀ q₁ hj hq hd g hg w hw
  obtain ⟨m, hm, hu⟩ := LinePoint.existsUnique_of_cover (ι := PUnit.{u + 1}) (fun _ => j)
    (fun _ => hj.flat)
    (fun p => ⟨⟨⟩, (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hj).2 p⟩) w
    (fun _ => g) (fun _ => hw) fun _ _ _ _ _ => comp_eq_comp_of_agree (linePrestack k) j hq hd hg
  exact ⟨m, ⟨hm.1, hm.2 ⟨⟩⟩, fun n hn => hu n ⟨hn.1, fun _ => hn.2⟩⟩

/-- Maps into a line over a finite product of algebras are families of maps. -/
theorem hasProductHoms_linePrestack :
    SatakeTheory.DerivedFoundations.HasProductHoms (linePrestack k) := by
  intro n a b c j hj w g hg
  let φ (i : ULift.{u} (Fin n)) := ((linePrestack k).p.map (j i.down)).hom.toRingHom
  have hφ : Function.Bijective fun r i => φ i r :=
    ⟨fun r r' h => hj.1 (funext fun i => congrFun h ⟨i⟩), fun y => (hj.2 fun i => y ⟨i⟩).imp
      fun r h => funext fun i => congrFun h i.down⟩
  obtain ⟨m, hm, hu⟩ := LinePoint.existsUnique_of_cover (fun i : ULift.{u} (Fin n) => j i.down)
    (RingHom.flat_of_bijective_pi φ hφ) (RingHom.exists_mem_range_comap_of_bijective_pi φ hφ) w
    (fun i => g i.down) (fun i => hg i.down) fun i i' e f f' hf => by
      have hb (r : b.base) : (LinePoint.Hom.base f).hom (φ i r) =
          (LinePoint.Hom.base f').hom (φ i' r) :=
        congr(CommAlgCat.Hom.hom (LinePoint.Hom.base $hf) r)
      rcases eq_or_ne i i' with rfl | hi
      · refine congrArg (g i.down ≫ ·) ((linePrestack k).hom_ext_of_factor (j i.down)
          (CommAlgCat.hom_ext (AlgHom.ext fun s => ?_)) hf)
        obtain ⟨r, rfl⟩ := RingHom.surjective_of_bijective_pi φ hφ i s
        exact hb r
      · obtain ⟨r, hr, hr'⟩ := RingHom.exists_apply_eq_one φ hφ i
        have := subsingleton_of_zero_eq_one (M₀ := e.base) <|
          (map_zero (LinePoint.Hom.base f').hom).symm.trans <|
            (congrArg (LinePoint.Hom.base f').hom (hr' i' hi.symm)).symm.trans <|
              (hb r).symm.trans <|
              (congrArg (LinePoint.Hom.base f).hom hr).trans (map_one (LinePoint.Hom.base f).hom)
        have := Module.subsingleton e.base e.module
        exact LinePoint.Hom.ext_apply
          (CommAlgCat.hom_ext (AlgHom.ext fun _ => Subsingleton.elim _ _))
            fun _ => Subsingleton.elim _ _
  exact ⟨m, ⟨hm.1, fun i => hm.2 ⟨i⟩⟩, fun n hn => hu n ⟨hn.1, fun i => hn.2 i.down⟩⟩

/-- Families of lines over the factors of a finite product come from a line over it. -/
theorem hasProductPoints_linePrestack :
    SatakeTheory.DerivedFoundations.HasProductPoints (linePrestack k) := by
  intro n R c ε hε
  let c' (i : Fin n) : LinePoint k := c i
  let ε' : R →+* ∀ i, (c' i).base := RingHom.pi fun i => (ε i).hom.toRingHom
  let _ : Module R (∀ i, (c' i).module) := Module.compHom _ ε'
  have hinv : Module.Invertible R (∀ i, (c' i).module) :=
    have := Module.Invertible.pi (fun i => (c' i).base) fun i => (c' i).module
    have hε' : Function.Bijective ε' := hε
    .of_ringEquiv (RingEquiv.ofBijective ε' hε') fun _ _ => rfl
  let a : LinePoint k := ⟨R, ModuleCat.of R (∀ i, (c' i).module), hinv⟩
  let j (i : Fin n) : a ⟶ c' i := show LinePoint.Hom a (c' i) from
    { base := ε i
      map := { toFun := fun x => x i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      span_range := top_unique fun x _ => Submodule.subset_span
        ⟨(Pi.single i x : ∀ i, (c' i).module),
          Pi.single_eq_same (M := fun i => (c' i).module) i x⟩ }
  exact ⟨a, j, rfl, fun i => (Category.id_comp (ε i)).symm⟩

/-- Lines over a conerve come from a line over its base. -/
theorem LinePoint.exists_of_conerve (t : SimplexCategory ⥤ LinePoint k) {R : CommAlgCat.{u} k}
    (ε : R ⟶ (t.obj ⦋0⦌).base) (hff : ε.hom.toRingHom.FaithfullyFlat)
    (hε : ε ≫ LinePoint.Hom.base (t.map (const ⦋0⦌ ⦋1⦌ 0)) =
      ε ≫ LinePoint.Hom.base (t.map (const ⦋0⦌ ⦋1⦌ 1)))
    (hu : ∀ (n : ℕ) (T : CommAlgCat.{u} k) (g : Fin (n + 1) → ((t.obj ⦋0⦌).base ⟶ T)),
      (∀ i j, ε ≫ g i = ε ≫ g j) → ∃! h : (t.obj ⦋n⦌).base ⟶ T,
        ∀ i, LinePoint.Hom.base (t.map (const ⦋0⦌ ⦋n⦌ i)) ≫ h = g i) :
    ∃ (a : LinePoint k) (j : a ⟶ t.obj ⦋0⦌) (q : a.base = R),
      LinePoint.Hom.base j = eqToHom q ≫ ε ∧
        j ≫ t.map (const ⦋0⦌ ⦋1⦌ 0) = j ≫ t.map (const ⦋0⦌ ⦋1⦌ 1) := by
  have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  have h₀₂ : (0 : Fin 3) ≤ 2 := by decide
  let v (n : ℕ) (i : Fin (n + 1)) : LinePoint.Hom (t.obj ⦋0⦌) (t.obj ⦋n⦌) :=
    t.map (const ⦋0⦌ ⦋n⦌ i)
  let e {i j : Fin 3} (h : i ≤ j) : LinePoint.Hom (t.obj ⦋1⦌) (t.obj ⦋2⦌) :=
    t.map (mkOfLe i j h)
  have hv {i j : Fin 3} (h : i ≤ j) (l : Fin 2) :
      t.map (const ⦋0⦌ ⦋1⦌ l) ≫ t.map (mkOfLe i j h) =
        t.map (const ⦋0⦌ ⦋2⦌ ((mkOfLe i j h).toOrderHom l)) :=
    (t.map_comp _ _).symm
  have hp := isPushout_conerve (t ⋙ LinePoint.forget k) ε hε hu
  have hp₁ : IsPushout ε ε (v 1 0).base (v 1 1).base := hp.1
  have hp₂ : IsPushout ε (ε ≫ (v 1 0).base) (v 2 0).base (e h₁₂).base := hp.2
  let _ : Algebra R (t.obj ⦋0⦌).base := ε.hom.toRingHom.toAlgebra
  let _ : Algebra R (t.obj ⦋1⦌).base := (ε ≫ (v 1 0).base).hom.toRingHom.toAlgebra
  let _ : Module R (t.obj ⦋0⦌).module := Module.compHom _ ε.hom.toRingHom
  let _ : Module R (t.obj ⦋1⦌).module := Module.compHom _ (ε ≫ (v 1 0).base).hom.toRingHom
  have : IsScalarTower R (t.obj ⦋0⦌).base (t.obj ⦋0⦌).module := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R (t.obj ⦋1⦌).base (t.obj ⦋1⦌).module := .of_algebraMap_smul fun _ _ => rfl
  have : Module.FaithfullyFlat R (t.obj ⦋0⦌).base := hff
  obtain ⟨E, hE⟩ := exists_addEquiv_of_isPushout hp₁ rfl rfl (v 1 1).map.toAddMonoidHom
    (v 1 1).map.map_smulₛₗ (v 1 1).span_range
  obtain ⟨E', hE'⟩ := exists_addEquiv_of_isPushout hp₂ rfl rfl (e h₁₂).map.toAddMonoidHom
    (e h₁₂).map.map_smulₛₗ (e h₁₂).span_range
  let f₀ : (t.obj ⦋0⦌).module →ₗ[R] (t.obj ⦋1⦌).module :=
    { (v 1 0).map with map_smul' := fun r x => (v 1 0).map.map_smulₛₗ (ε.hom r) x }
  let f₁ : (t.obj ⦋0⦌).module →ₗ[R] (t.obj ⦋1⦌).module :=
    { (v 1 1).map with
      map_smul' := fun r x => ((v 1 1).map.map_smulₛₗ (ε.hom r) x).trans
        (congrArg (· • (v 1 1).map x) congr(CommAlgCat.Hom.hom $hε.symm r)) }
  have hm {i j : Fin 3} (h : i ≤ j) (l : Fin 2) (x) :
      (e h).map ((v 1 l).map x) = (v 2 ((mkOfLe i j h).toOrderHom l)).map x :=
    congrArg (fun u : LinePoint.Hom (t.obj ⦋0⦌) (t.obj ⦋2⦌) => u.map x) (hv h l)
  have hb {i j : Fin 3} (h : i ≤ j) (l : Fin 2) (s) :
      (e h).base.hom ((v 1 l).base.hom s) = (v 2 ((mkOfLe i j h).toOrderHom l)).base.hom s :=
    congrArg (fun u : LinePoint.Hom (t.obj ⦋0⦌) (t.obj ⦋2⦌) => u.base.hom s) (hv h l)
  have hN := bijective_liftBaseChange_eqLocus (v₀ := f₀) (v₁ := f₁)
    (e₁ := (e h₀₁).map.toAddMonoidHom) (e₂ := (e h₀₂).map.toAddMonoidHom) E E'
    (fun s x hx => (hE s x).trans ((congrArg ((v 1 0).base.hom s • ·) hx.symm).trans
      ((v 1 0).map.map_smulₛₗ s x).symm))
    (fun s x => (hE' s _).trans <| .trans (congrArg₂ (· • ·) (hb h₀₁ 0 s).symm
      ((hm h₁₂ 0 x).trans (hm h₀₁ 1 x).symm)) <|
        ((e h₀₁).map.map_smulₛₗ _ _).symm.trans (congrArg _ (hE s x).symm))
    (fun s x => (hE' s _).trans <| .trans (congrArg₂ (· • ·) (hb h₀₂ 0 s).symm
      ((hm h₁₂ 1 x).trans (hm h₀₂ 1 x).symm)) <|
        ((e h₀₂).map.map_smulₛₗ _ _).symm.trans (congrArg _ (hE s x).symm))
    (fun x => (hm h₀₁ 0 x).trans (hm h₀₂ 0 x).symm) fun x y h => ?_
  · let N := LinearMap.eqLocus f₀ f₁
    let L := N.subtype.liftBaseChange (t.obj ⦋0⦌).base
    have := Module.Invertible.congr (LinearEquiv.ofBijective _ hN).symm
    let a : LinePoint k := ⟨R, ModuleCat.of R N, .of_faithfullyFlat R (t.obj ⦋0⦌).base N⟩
    let j : a ⟶ t.obj ⦋0⦌ := show LinePoint.Hom a (t.obj ⦋0⦌) from
      { base := ε
        map := { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        span_range := top_unique fun x _ => by
          obtain ⟨y, rfl⟩ := hN.2 x
          induction y using TensorProduct.induction_on with
          | zero => exact (map_zero L).symm ▸ zero_mem _
          | add y z hy hz => exact (map_add L y z).symm ▸ add_mem (hy trivial) (hz trivial)
          | tmul s x => exact Submodule.smul_mem _ s (Submodule.subset_span ⟨x, rfl⟩) }
    exact ⟨a, j, rfl, (Category.id_comp ε).symm, LinePoint.Hom.ext_apply hε fun x => x.2⟩
  · have hσ : t.map (const ⦋0⦌ ⦋1⦌ 0) ≫ t.map (const ⦋1⦌ ⦋0⦌ 0) = 𝟙 _ := by
      rw [← t.map_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), t.map_id]
    have h₀ (x) : LinePoint.Hom.map (t.map (const ⦋1⦌ ⦋0⦌ 0)) ((v 1 0).map x) = x :=
      congrArg (fun u : LinePoint.Hom (t.obj ⦋0⦌) (t.obj ⦋0⦌) => u.map x) hσ
    exact (h₀ x).symm.trans ((congrArg (LinePoint.Hom.map _) h).trans (h₀ y))

/-- **Cosimplicial lines over the conerve of an étale covering come from lines.** -/
theorem hasEffectiveDescent_linePrestack : (linePrestack k).HasEffectiveDescent :=
  fun t _ ε _ hff hε hu => LinePoint.exists_of_conerve t ε hff hε hu

end LanglandsStatement

end
