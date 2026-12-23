/-
The alpha-inductions of invertible module categories are equivalences.
-/
import Canon.Lemmas.DrinfeldCenter.BraidedEquivalentFPdim
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.KongZheng.DualMultifusion
import Canon.Lemmas.TensorCat.Picard.AlphaFull
import Canon.Lemmas.TensorCat.Picard.CentreTransportIso
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful

/-!
# The alpha-inductions of invertible module categories are equivalences

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero
and `M` a module category. If `α₋` of `M` is fully faithful then the dual category is fusion,
and its centre is that of `C`, so it has the Frobenius–Perron dimension of `C` and `α₋` is
an equivalence. When `C` is non-degenerate so is `α₊`: the comparison of the two is a braided
endofunctor of `C`, hence full. If `M ⊠_C N` is `C` then `α₋` of `M` is full, because that of
`C` is.

* `TensorCat.SemisimpleModuleCat.isEquivalence_alphaMinus_of_full`,
  `TensorCat.SemisimpleModuleCat.isEquivalence_alphaPlus`: the two steps.
* `TensorCat.SemisimpleModuleCat.IsInvertible.isEquivalence_alpha`: both inductions of an
  invertible module category are equivalences.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

/-- A natural family `x ⊗ - ⟶ y ⊗ -` that commutes with tensoring by `c` through the braiding is
determined by its component at the unit. -/
theorem whiskerRight_eq_of_commutes {A : Type*} [Category A] [MonoidalCategory A]
    [BraidedCategory A] {x y c : A} (u : x ⊗ (c ⊗ 𝟙_ A) ⟶ y ⊗ (c ⊗ 𝟙_ A))
    (v : x ⊗ 𝟙_ A ⟶ y ⊗ 𝟙_ A) (t : x ⊗ c ⟶ y ⊗ c)
    (hn : x ◁ (ρ_ c).hom ≫ t = u ≫ y ◁ (ρ_ c).hom)
    (h : ((α_ x c (𝟙_ A)).inv ≫ (β_ x c).hom ▷ 𝟙_ A ≫ (α_ c x (𝟙_ A)).hom) ≫ c ◁ v =
      u ≫ (α_ y c (𝟙_ A)).inv ≫ (β_ y c).hom ▷ 𝟙_ A ≫ (α_ c y (𝟙_ A)).hom) :
    ((ρ_ x).inv ≫ v ≫ (ρ_ y).hom) ▷ c = t := by
  rw [← cancel_epi (x ◁ (ρ_ c).hom), hn, ← cancel_mono (β_ y c).hom, Category.assoc,
    BraidedCategory.braiding_naturality_left]
  have e : ∀ z : A, z ◁ (ρ_ c).hom ≫ (β_ z c).hom =
      ((α_ z c (𝟙_ A)).inv ≫ (β_ z c).hom ▷ 𝟙_ A ≫ (α_ c z (𝟙_ A)).hom) ≫
        c ◁ (ρ_ z).hom := fun z => by
    simp [whiskerLeft_rightUnitor]
  rw [reassoc_of% e x, Category.assoc, e y]
  simp only [Category.assoc] at h ⊢
  rw [← reassoc_of% h]
  simp

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsFusion k C.carrier] {M N P : SemisimpleModuleCat k C}

omit [IsFusion k C.carrier] in
/-- Alpha-induction of `C` by the reversed braiding is full. -/
theorem full_alphaMinus_self [IsSemisimple C.carrier] : (self C).alphaMinus.Full :=
  ⟨fun {x y} ζ => ⟨(ρ_ x).inv ≫ (ModuleEnd.natTrans ζ).app (𝟙_ C.carrier) ≫ (ρ_ y).hom,
    ModuleEnd.hom_ext fun (c : C.carrier) => whiskerRight_eq_of_commutes
      ((ModuleEnd.natTrans ζ).app (c ⊗ 𝟙_ C.carrier)) _ _
      ((ModuleEnd.natTrans ζ).naturality (ρ_ c).hom) (ζ.2 c (𝟙_ C.carrier))⟩⟩

/-- The factors of `C` as a product are not zero. -/
theorem exists_not_isZero_of_product_self [IsSemisimple C.carrier]
    (c : Product M N (self C)) :
    (∃ m : M.toBimod.carrier, ¬ IsZero m) ∧ ∃ n : N.toBimod.carrier, ¬ IsZero n := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  obtain ⟨m, n, π₀, hπ₀⟩ := c.1.isRelativeDeligneProduct.exists_epi C.rigid
    M.toBimod.rightAction_bilinear N.toBimod.leftAction_bilinear (𝟙_ C.carrier)
  have hq : ¬ IsZero ((c.1.functor.functor.obj m).obj n) := fun h =>
    Simple.not_isZero (𝟙_ C.carrier) (@IsZero.of_epi _ _ _ _ _ π₀ hπ₀ h)
  obtain ⟨hm, -, -⟩ := c.1.functor.isRightExactBilinear.1 m
  obtain ⟨hn, -, -⟩ := c.1.functor.isRightExactBilinear.2 n
  exact ⟨⟨m, fun h => hq ((c.1.functor.functor.flip.obj n).map_isZero h)⟩,
    ⟨n, fun h => hq ((c.1.functor.functor.obj m).map_isZero h)⟩⟩

/-- A product of nonzero objects is not zero. -/
theorem not_isZero_obj_obj (c : Product M N P) {m : M.toBimod.carrier} (hm : ¬ IsZero m)
    {n : N.toBimod.carrier} (hn : ¬ IsZero n) :
    ¬ IsZero ((c.1.functor.functor.obj m).obj n) := fun h =>
  hm ((IsZero.iff_id_eq_zero m).2 (eq_of_map_app_eq c hn (h.eq_of_src _ _)))

/-- Alpha-induction by the reversed braiding of a nonzero module category is faithful. -/
theorem faithful_alphaMinus [IsAlgClosed k] {m : M.carrier} (hm : ¬ IsZero m) :
    M.alphaMinus.Faithful :=
  faithful_of_monoidal k M.alphaMinus fun h =>
    hm ((IsZero.iff_id_eq_zero m).2 (congrArg (fun f => (ModuleEnd.natTrans f).app m) h))

variable [IsAlgClosed k] [CharZero k]

/-- The dual category is a fusion category when alpha-induction by the reversed braiding is fully
faithful. -/
theorem isFusion_moduleEnd [M.alphaMinus.Full] [M.alphaMinus.Faithful] :
    IsFusion k (ModuleEnd k C.carrier M.carrier) := by
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  refine { toIsMultifusion := isMultifusion_moduleEnd k, unit_end := ⟨fun a b h => ?_, fun f => ?_⟩ }
  · have h' : a • 𝟙 (𝟙_ (ModuleEnd k C.carrier M.carrier)) = b • 𝟙 (𝟙_ _) := by
      simpa only [Algebra.algebraMap_eq_smul_one, End.one_def] using h
    apply (IsFusion.unit_end (k := k) (C := C.carrier)).1
    simp only [Algebra.algebraMap_eq_smul_one, End.one_def]
    apply M.alphaMinus.map_injective
    rw [M.alphaMinus.map_smul, M.alphaMinus.map_smul, CategoryTheory.Functor.map_id,
      ← Functor.Monoidal.η_ε M.alphaMinus, ← Linear.comp_smul, ← Linear.comp_smul,
      ← Category.id_comp (Functor.LaxMonoidal.ε M.alphaMinus), ← Linear.smul_comp,
      ← Linear.smul_comp, h']
  · obtain ⟨g, hg⟩ := M.alphaMinus.map_surjective
      (Functor.OplaxMonoidal.η M.alphaMinus ≫ f ≫ Functor.LaxMonoidal.ε M.alphaMinus)
    obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := C.carrier)).2 g
    refine ⟨a, ?_⟩
    have hg' : f = Functor.LaxMonoidal.ε M.alphaMinus ≫ M.alphaMinus.map g ≫
        Functor.OplaxMonoidal.η M.alphaMinus := by
      rw [hg]
      simp
    rw [Algebra.algebraMap_eq_smul_one, End.one_def] at ha ⊢
    rw [hg', ← ha, M.alphaMinus.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

/-- **A fully faithful alpha-induction by the reversed braiding is an equivalence.** -/
theorem isEquivalence_alphaMinus_of_full [M.alphaMinus.Full] [M.alphaMinus.Faithful] :
    M.alphaMinus.IsEquivalence := by
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  have hfus : IsFusion k (ModuleEnd k C.carrier M.carrier) := isFusion_moduleEnd
  let E := (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ
  have : MonoidalPreadditive E :=
    DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C.carrier M.carrier
  have : MonoidalLinear k E :=
    DoubleCentralizer.monoidalLinear_moduleEnd_mop k C.carrier M.carrier
  obtain ⟨g, hg⟩ := exists_generator_of_isFiniteAbelian k (C := C.carrier) (M := M.carrier)
  obtain ⟨R⟩ := Ostrik.nonempty_retractGenerator k g hg
  have hE : IsFusion k E := R.isFusion_moduleEnd_mop hfus.unit_end
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  obtain ⟨m, hm⟩ : ∃ m : M.carrier, ¬ IsZero m := by
    by_contra! h0
    refine Simple.not_isZero (𝟙_ C.carrier) ((IsZero.iff_id_eq_zero _).2 ?_)
    exact M.alphaMinus.map_injective (ModuleEnd.hom_ext fun m => (h0 _).eq_of_src _ _)
  have hdim : FPdimCat k C.carrier = FPdimCat k E :=
    DrinfeldCenter.FPdimCat_eq_of_isBraidedEquivalent k
      (DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop k C.carrier M.carrier m hm)
  have : M.centreMinus.Additive := ⟨fun {X Y f g} => Quiver.Hom.unmop_inj
    (ModuleEnd.hom_ext fun n => ActionLinear.add_actionHomLeft (k := k) f g n)⟩
  have : M.centreMinus.Linear k := ⟨fun {X Y} f r => Quiver.Hom.unmop_inj
    (ModuleEnd.hom_ext fun n => ActionLinear.smul_actionHomLeft (k := k) r f n)⟩
  have : (M.centreMinus ⋙ unmopFunctor _).Full :=
    Functor.Full.of_iso M.alphaMinusIsoCentreMinus
  have : (M.centreMinus ⋙ unmopFunctor _).Faithful :=
    Functor.Faithful.of_iso M.alphaMinusIsoCentreMinus
  have : (unmopFunctor (ModuleEnd k C.carrier M.carrier)).IsEquivalence :=
    (unmopEquiv (ModuleEnd k C.carrier M.carrier)).isEquivalence_functor
  have : M.centreMinus.Full := Functor.Full.of_comp_faithful M.centreMinus (unmopFunctor _)
  have : M.centreMinus.Faithful := Functor.Faithful.of_comp M.centreMinus (unmopFunctor _)
  have : M.centreMinus.EssSurj :=
    essSurj_of_FPdimCat_le k M.centreMinus hdim.ge
  have : M.centreMinus.IsEquivalence := {}
  exact Functor.isEquivalence_of_iso M.alphaMinusIsoCentreMinus.symm

variable (M) in
/-- **Over a non-degenerate category `α₊` is an equivalence once `α₋` is.** -/
theorem isEquivalence_alphaPlus (hC : HasTrivialMugerCenter C.carrier)
    [M.alphaMinus.IsEquivalence] : M.alphaPlus.IsEquivalence := by
  obtain ⟨L, hL, hadd, hlin, -, ⟨e⟩⟩ := exists_transportIso M
  let : L.Braided := { hL with braided := e.braided }
  have hE : Function.Surjective (algebraMap k (End (𝟙_ C.carrier))) :=
    (IsFusion.unit_end (k := k) (C := C.carrier)).2
  have : L.Full := full_of_hasTrivialMugerCenter k L hC hE
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  have : L.Faithful := faithful_of_monoidal k L (id_nonzero _)
  have : L.EssSurj := essSurj_of_FPdimCat_le k L le_rfl
  have : L.IsEquivalence := {}
  exact Functor.isEquivalence_of_iso e.iso.symm

variable [IsSemisimple C.carrier]

/-- **Both alpha-inductions of an invertible module category over a non-degenerate braided
fusion category are equivalences.** -/
theorem IsInvertible.isEquivalence_alpha (hC : HasTrivialMugerCenter C.carrier)
    (h : M.IsInvertible) : M.alphaPlus.IsEquivalence ∧ M.alphaMinus.IsEquivalence := by
  obtain ⟨N, ⟨c⟩⟩ := h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := exists_not_isZero_of_product_self c
  have := full_alphaMinus_self (C := C)
  have := full_alphaMinus_of_product c hn
  have := faithful_alphaMinus (M := M) hm
  have hminus := isEquivalence_alphaMinus_of_full (M := M)
  exact ⟨isEquivalence_alphaPlus M hC, hminus⟩

end SemisimpleModuleCat

end TensorCat
