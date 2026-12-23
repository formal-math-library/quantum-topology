import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.TrivialBundles
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares

/-!
# Splittings of vector bundles

A splitting of a vector bundle of rank `r + 1` into the multiples of a vector and a complement is
given by the complement, a vector bundle of rank `r`.  A basis of the bundle is a splitting with a
basis of the complement.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.splitBundles k r`: vector bundles with splittings.
* `DerivedGeometry.ClassicalPrestack.complement k r`: the complements.

## Main results

* `SatakeTheory.Transforms.isPointEquivalence_complement`
* `SatakeTheory.Transforms.exists_isCartesian_bundleFrames`: bases.
* `SatakeTheory.Transforms.exists_trivialSplitting`: the splittings of trivial bundles.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace DerivedGeometry.ClassicalPrestack

section Algebra

/-- Elements of a submodule that generate it in the module. -/
private theorem span_range_eq_top {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {K : Submodule R M} {g : ι → K} (h : Submodule.span R (Set.range fun i => (g i : M)) = K) :
    Submodule.span R (Set.range g) = ⊤ :=
  Submodule.map_injective_of_injective K.injective_subtype (by
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    exact h)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : M} {K : Submodule R M}
  (hv : Function.Injective fun s : R => s • v) (hK : IsCompl (Submodule.span R {v}) K)

/-- A module with a splitting is the sum of the ring and the complement. -/
private noncomputable def splittingEquiv : (R × K) ≃ₗ[R] M :=
  ((LinearEquiv.ofInjective (LinearMap.toSpanSingleton R M v) hv ≪≫ₗ
    LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton v)).prodCongr (.refl R K)) ≪≫ₗ
      Submodule.prodEquivOfIsCompl _ _ hK

include hv hK in
/-- The complement in a splitting of a vector bundle is a vector bundle. -/
private theorem finite_and_projective [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R K ∧ Module.Projective R K ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = Module.rankAtStalk K p + 1 := by
  let e := splittingEquiv hv hK
  have h : (LinearMap.snd R R K ∘ₗ e.symm.toLinearMap) ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inr R R K) =
      .id := LinearMap.ext fun x => congrArg Prod.snd (e.symm_apply_apply (0, x))
  have h₁ : Module.Finite R K := .of_surjective _ (LinearMap.surjective_of_comp_eq_id _ _ h)
  have h₂ : Module.Projective R K := .of_split _ _ h
  refine ⟨h₁, h₂, fun p => ?_⟩
  have := p.nontrivial
  rw [← Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod, Module.rankAtStalk_self,
    Pi.add_apply, Pi.one_apply, add_comm]

include hv hK in
/-- **A map of complements extends** to a map of splittings. -/
private theorem exists_extension {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N] {w : N}
    {L : Submodule S N} (hw : Function.Injective fun s : S => s • w)
    (hL : IsCompl (Submodule.span S {w}) L) {φ : R →+* S} {γ : K →+ L}
    (hγ : ∀ s y, γ (s • y) = φ s • γ y) (h : Submodule.span S (Set.range γ) = ⊤) :
    ∃ F : M →+ N, (∀ s x, F (s • x) = φ s • F x) ∧ Submodule.span S (Set.range F) = ⊤ ∧
      F v = w ∧ Submodule.span S (F '' K) = L ∧ ∀ y : K, F y = γ y := by
  let e := splittingEquiv hv hK
  let F : M →+ N := (splittingEquiv hw hL : S × L →+ N).comp
    ((φ.toAddMonoidHom.prodMap γ).comp (e.symm : M →+ R × K))
  have hF (s : R) (y : K) : F (s • v + y) = φ s • w + γ y :=
    congrArg (fun p : R × K => splittingEquiv hw hL (φ p.1, γ p.2)) (e.symm_apply_apply (s, y))
  have h₁ : F v = w := by simpa using hF 1 0
  have h₂ (y : K) : F y = γ y := by simpa using hF 0 y
  have h₃ : Submodule.span S (F '' K) = L := by
    rw [Set.image_eq_range, ← L.map_subtype_top, ← h, Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span S) (congrArg Set.range (funext h₂))
  refine ⟨F, fun t x => ?_, ?_, h₁, h₃, h₂⟩
  · obtain ⟨⟨s, y⟩, rfl⟩ := e.surjective x
    have h₄ := hF (t * s) (t • y)
    rw [map_mul, hγ, mul_smul, mul_smul, Submodule.coe_smul, Submodule.coe_smul, ← smul_add,
      ← smul_add, ← hF] at h₄
    exact h₄
  · rw [eq_top_iff, ← hL.sup_eq_top, ← h₃]
    refine sup_le ?_ (Submodule.span_mono (Set.image_subset_range F K))
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨v, h₁⟩

/-- The change of base of the span of vectors. -/
private theorem span_image_span {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    {φ : R →+* S} (f : M →ₛₗ[φ] N) (s : Set M) :
    Submodule.span S (f '' Submodule.span R s) = Submodule.span S (f '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono
    (Set.image_mono Submodule.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  exact (Submodule.span_le (p := (Submodule.span S (f '' s)).comap f)).2
    (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) hx

/-- Families of vectors that are bases. -/
private theorem bijective_iff_exists_basis {r : ℕ} {b : Fin r → M} :
    Function.Bijective (fun s : Fin r → R => ∑ i, s i • b i) ↔
      ∃ B : Module.Basis (Fin r) R M, ⇑B = b := by
  refine ⟨fun h => ⟨.ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination R b) h).symm,
    funext fun i => ?_⟩, ?_⟩
  · rw [Module.Basis.coe_ofEquivFun]
    exact (Fintype.linearCombination_apply_single R b i 1).trans (one_smul R _)
  · rintro ⟨B, rfl⟩
    exact (funext B.equivFun_symm_apply) ▸ B.equivFun.symm.bijective

/-- A basis is a splitting with a basis of the complement. -/
private theorem isCompl_of_bijective {r : ℕ} {b : Fin (r + 1) → M}
    (h : Function.Bijective fun s : Fin (r + 1) → R => ∑ i, s i • b i) :
    (Function.Injective fun s : R => s • b 0) ∧
      IsCompl (Submodule.span R {b 0}) (Submodule.span R (Set.range fun i : Fin r => b i.succ)) ∧
      Function.Bijective fun s : Fin r → R => ∑ i, s i •
        (⟨b i.succ, Submodule.subset_span ⟨i, rfl⟩⟩ :
          Submodule.span R (Set.range fun i : Fin r => b i.succ)) := by
  obtain ⟨B, rfl⟩ := bijective_iff_exists_basis.1 h
  refine ⟨B.linearIndependent.smul_left_injective 0, ?_, bijective_iff_exists_basis.2
    ⟨.span (B.linearIndependent.comp _ (Fin.succ_injective r)), funext fun i =>
      Module.Basis.span_apply _ i⟩⟩
  have h₁ := B.linearIndependent.isCompl_span_image B.span_eq (s := {0}) (t := Set.range Fin.succ)
    (by rw [Fin.range_succ]; exact isCompl_compl)
  rwa [Set.image_singleton, ← Set.range_comp] at h₁

include hv hK in
/-- A splitting with a basis of the complement is a basis. -/
private theorem bijective_cons {r : ℕ} {b : Fin r → K}
    (h : Function.Bijective fun s : Fin r → R => ∑ i, s i • b i) :
    Submodule.span R (Set.range fun i => (b i : M)) = K ∧
      Function.Bijective fun s : Fin (r + 1) → R =>
        ∑ i, s i • (Fin.cons v fun i => (b i : M) : Fin (r + 1) → M) i := by
  obtain ⟨B, rfl⟩ := bijective_iff_exists_basis.1 h
  refine ⟨?_, bijective_iff_exists_basis.2 ⟨.mkFinCons v B (fun c x hx h₁ => ?_) fun z => ?_,
    Module.Basis.coe_mkFinCons v B _ _⟩⟩
  · have h₁ := congrArg (Submodule.map K.subtype) B.span_eq
    rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h₁
  · exact congrArg Prod.fst ((splittingEquiv hv hK).injective (a₁ := (c, ⟨x, hx⟩)) (a₂ := 0)
      (h₁.trans (map_zero _).symm))
  · obtain ⟨⟨s, y⟩, rfl⟩ := (splittingEquiv hv hK).surjective z
    refine ⟨-s, ?_⟩
    change s • v + y + -s • v ∈ K
    rw [neg_smul, add_comm, neg_add_cancel_left]
    exact y.2

end Algebra

variable (k : Type u) [CommRing k] (r : ℕ)

/-- The prestack of vector bundles with splittings. -/
abbrev splitBundles : ClassicalPrestack k :=
  elementsPrestack (vectorBundles k r) (splittings k r)

/-- The complements in splittings of vector bundles. -/
def complement :
    (splitBundles k (r + 1)).toBasedCategory ⥤ᵇ (vectorBundles k r).toBasedCategory where
  obj a := show BundlePoint k r from
    let c : BundlePoint k (r + 1) := a.1
    have := c.finite
    have := c.projective
    have h := finite_and_projective a.2.2.1 a.2.2.2
    { base := c.base
      module := ModuleCat.of c.base a.2.1.2
      finite := h.1
      projective := h.2.1
      rankAtStalk_eq := fun p => Nat.add_right_cancel ((h.2.2 p).symm.trans (c.rankAtStalk_eq p)) }
  map {a b} m := show BundlePoint.Hom _ _ from
    let f : BundlePoint.Hom a.1 b.1 := m.1
    have h : Submodule.span b.1.base (f.map '' a.2.1.2) = b.2.1.2 :=
      congrArg (fun p => p.1.2) m.2
    { base := f.base
      map := { toFun := fun x => ⟨f.map x.1, h.le (Submodule.subset_span ⟨x, x.2, rfl⟩)⟩
               map_zero' := Subtype.ext (map_zero f.map)
               map_add' := fun x y => Subtype.ext (map_add f.map x.1 y.1) }
      map_smul := fun s x => Subtype.ext (f.map_smul s x.1)
      span_range_map :=
        span_range_eq_top ((congrArg _ (Set.image_eq_range f.map a.2.1.2).symm).trans h) }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable (k : Type u) [CommRing k] (r : ℕ)

/-- **Splittings are given by the complements.** -/
theorem isPointEquivalence_complement : IsPointEquivalence (complement k r) := by
  let c {a b : (splitBundles k (r + 1)).obj} (m : a ⟶ b) :
    BundlePoint.Hom ((complement k r).obj a) ((complement k r).obj b) := (complement k r).map m
  refine ⟨fun a b => ⟨fun m m' (h : c m = c m') => ?_, fun g => ?_⟩, fun N => ?_⟩
  · let f : BundlePoint.Hom a.1 b.1 := m.1
    let f' : BundlePoint.Hom a.1 b.1 := m'.1
    have hf : f.map a.2.1.1 = f'.map a.2.1.1 := congrArg (fun p => p.1.1) (m.2.trans m'.2.symm)
    have h₁ : f.base = f'.base := show (c m).base = (c m').base from congrArg _ h
    refine CategoryOfElements.ext _ _ _ (BundlePoint.Hom.ext h₁ (AddMonoidHom.ext fun x => ?_))
    obtain ⟨⟨s, y⟩, rfl⟩ := (splittingEquiv a.2.2.1 a.2.2.2).surjective x
    have h₂ : f.map y = f'.map y :=
      congrArg Subtype.val (show (c m).map y = (c m').map y by rw [h])
    change f.map (s • a.2.1.1 + y) = f'.map (s • a.2.1.1 + y)
    rw [map_add, map_add, f.map_smul, f'.map_smul, hf, h₁, h₂]
  · let g' : BundlePoint.Hom ((complement k r).obj a) ((complement k r).obj b) := g
    obtain ⟨F, h₁, h₂, h₃, h₄, h₅⟩ := exists_extension a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2
      (φ := g'.base.hom.toRingHom) (γ := g'.map) g'.map_smul g'.span_range_map
    exact ⟨CategoryOfElements.homMk a b (show BundlePoint.Hom a.1 b.1 from ⟨g'.base, F, h₁, h₂⟩)
      (Subtype.ext (Prod.ext h₃ h₄)), BundlePoint.Hom.ext rfl
        (AddMonoidHom.ext fun y => Subtype.ext (h₅ y))⟩
  · let N : BundlePoint k r := N
    have := N.finite
    have := N.projective
    let E : BundlePoint k (r + 1) :=
      { base := N.base
        module := ModuleCat.of N.base (N.base × N.module)
        finite := inferInstanceAs (Module.Finite N.base (N.base × N.module))
        projective := inferInstanceAs (Module.Projective N.base (N.base × N.module))
        rankAtStalk_eq := fun p => by
          have := p.nontrivial
          refine (congrFun (Module.rankAtStalk_prod N.base N.module) p).trans ?_
          rw [Module.rankAtStalk_self, Pi.add_apply, Pi.one_apply, N.rankAtStalk_eq, add_comm] }
    have h : LinearMap.toSpanSingleton N.base (N.base × N.module) (1, 0) = .inl _ _ _ :=
      LinearMap.ext_ring (one_smul _ _)
    let a : (splitBundles k (r + 1)).obj :=
      ⟨E, ⟨((1, 0), LinearMap.range (.inr N.base N.base N.module)),
        fun s t e => LinearMap.inl_injective (by rw [← h]; exact e), by
          rw [← LinearMap.range_toSpanSingleton]
          exact h ▸ LinearMap.isCompl_range_inl_inr⟩⟩
    let φ : BundlePoint.Hom ((complement k r).obj a) N :=
      { base := 𝟙 _
        map := (AddMonoidHom.snd N.base N.module).comp (Submodule.subtype a.2.1.2).toAddMonoidHom
        map_smul := fun _ _ => rfl
        span_range_map := eq_top_iff.2 fun x _ => Submodule.subset_span ⟨⟨(0, x), x, rfl⟩, rfl⟩ }
    exact ⟨a, φ, IsHomLift.map (vectorBundles k r).p φ⟩

/-- **Bases of a vector bundle** are splittings with bases of the complements. -/
theorem exists_isCartesian_bundleFrames :
    ∃ (t : (elementsPrestack _ (bundleFrames k (r + 1))).toBasedCategory ⥤ᵇ
        (elementsPrestack _ (bundleFrames k r)).toBasedCategory)
      (a : (elementsPrestack _ (bundleFrames k (r + 1))).toBasedCategory ⥤ᵇ
        (splitBundles k (r + 1)).toBasedCategory),
      a.comp (elementsProj _ _) = elementsProj _ _ ∧
        IsCartesian t a (elementsProj _ (bundleFrames k r)) (complement k r) := by
  let D := elementsPrestack _ (bundleFrames k (r + 1))
  have hf {a b : D.obj} (m : a ⟶ b) (i : Fin (r + 1)) :
      (show BundlePoint.Hom a.1 b.1 from m.1).map (a.2.1 i) = b.2.1 i :=
    congrFun (congrArg Subtype.val m.2) i
  let S (x : D.obj) : (splitBundles k (r + 1)).obj :=
    ⟨x.1, ⟨(x.2.1 0, Submodule.span _ (Set.range fun i : Fin r => x.2.1 i.succ)),
      (isCompl_of_bijective x.2.2).1, (isCompl_of_bijective x.2.2).2.1⟩⟩
  let a : D.toBasedCategory ⥤ᵇ (splitBundles k (r + 1)).toBasedCategory :=
    { obj := S
      map {x y} m := CategoryOfElements.homMk (S x) (S y) m.1 (Subtype.ext (Prod.ext (hf m 0)
        ((span_image_span (show BundlePoint.Hom x.1 y.1 from m.1).semilinearMap _).trans
          (congrArg _ ((Set.range_comp _ _).symm.trans
            (congrArg Set.range (funext fun i : Fin r => hf m i.succ)))))))
      map_id _ := rfl
      map_comp _ _ := rfl
      w := rfl }
  let T (x : D.obj) : (elementsPrestack _ (bundleFrames k r)).obj :=
    ⟨(complement k r).obj (S x), ⟨fun i => ⟨x.2.1 i.succ, Submodule.subset_span ⟨i, rfl⟩⟩,
      (isCompl_of_bijective x.2.2).2.2⟩⟩
  let t : D.toBasedCategory ⥤ᵇ (elementsPrestack _ (bundleFrames k r)).toBasedCategory :=
    { obj := T
      map {x y} m := CategoryOfElements.homMk (T x) (T y) ((complement k r).map (a.map m))
        (Subtype.ext (funext fun i => Subtype.ext (hf m i.succ)))
      map_id _ := rfl
      map_comp _ _ := rfl
      w := rfl }
  have key {E : BundlePoint k (r + 1)} {q q' : (splittings k (r + 1)).obj E} (hq : q = q')
      (b : (bundleFrames k r).obj ((complement k r).obj ⟨E, q⟩))
      (b' : (bundleFrames k r).obj ((complement k r).obj ⟨E, q'⟩)) :
      (⟨_, b⟩ : (bundleFrames k r).Elements) = ⟨_, b'⟩ ↔ ∀ i, (b.1 i).1 = (b'.1 i).1 := by
    subst hq
    refine ⟨fun h i => ?_, fun h => ?_⟩
    · obtain rfl := eq_of_heq (Sigma.mk.inj h).2
      rfl
    · exact congrArg (Sigma.mk _) (Subtype.ext (funext fun i => Subtype.ext (h i)))
  refine ⟨t, a, rfl, isPullback_nerveMap_of_existsUnique rfl (fun ⟨N, b⟩ p h => ?_)
    fun {x y} m m' h => ?_⟩
  · obtain rfl : N = (complement k r).obj p := h
    have hb := bijective_cons p.2.2.1 p.2.2.2 b.2
    let d : D.obj := ⟨p.1, ⟨Fin.cons p.2.1.1 fun i => (b.1 i).1, hb.2⟩⟩
    have hd : (S d).2 = p.2 := Subtype.ext (Prod.ext rfl hb.1)
    refine ⟨d, ⟨(key hd (T d).2 b).2 fun i => rfl, congrArg (Sigma.mk p.1) hd⟩, ?_⟩
    rintro ⟨E, c⟩ ⟨h₁, rfl⟩
    exact congrArg (Sigma.mk E) (Subtype.ext (funext
      (Fin.cases rfl ((key rfl (T ⟨E, c⟩).2 b).1 h₁))))
  · have h' : m.1 = (complement k r).map m' :=
      h.trans ((Category.id_comp _).trans (Category.comp_id _))
    let f : BundlePoint.Hom x.1 y.1 := m'.1
    have h₀ := m.2
    rw [h'] at h₀
    have hx : ∀ i, f.map (x.2.1 i) = y.2.1 i := Fin.cases (congrArg (fun p => p.1.1) m'.2)
      fun i => congrArg Subtype.val (congrFun (congrArg Subtype.val h₀) i)
    refine ⟨CategoryOfElements.homMk x y m'.1 (Subtype.ext (funext hx)),
      ⟨CategoryOfElements.ext _ _ _ h'.symm, CategoryOfElements.ext _ _ _ rfl⟩, fun m₁ h₁ =>
        CategoryOfElements.ext _ _ _ (congrArg (fun g : S x ⟶ S y => g.1) h₁.2)⟩

/-- **Trivial bundles have splittings** with trivial complements. -/
theorem exists_trivialSplitting :
    ∃ s : (base k).toBasedCategory ⥤ᵇ (splitBundles k (r + 1)).toBasedCategory,
      s.comp (elementsProj _ _) = trivialBundle k (r + 1) ∧
        Nonempty (s.comp (complement k r) ⟶ trivialBundle k r) := by
  obtain ⟨c, hc, -⟩ := exists_isPointEquivalence_bundleFrames k (r + 1)
  obtain ⟨c', hc', h⟩ := exists_isPointEquivalence_bundleFrames k r
  obtain ⟨t, a, ha, h'⟩ := exists_isCartesian_bundleFrames k r
  have : c'.toFunctor.Full := ⟨(h.bijective_map _ _).2⟩
  have : c'.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (h.bijective_map _ _).1 e⟩
  obtain ⟨G, -, -, ⟨α⟩⟩ := exists_inverse h.reachesPoints
  have hG : (c.comp t).comp G = BasedFunctor.id _ :=
    eq_of_pointsMap_eq (congrArg nerveMap ((c.comp t).comp G).w)
  have h₁ : a.comp (complement k r) = t.comp (elementsProj _ _) := eq_of_pointsMap_eq h'.w.symm
  have h₂ : ((c.comp t).comp (G.comp c')).comp (elementsProj _ _) = trivialBundle k r :=
    (congrArg (fun F => BasedFunctor.comp (BasedFunctor.comp F c') (elementsProj _ _)) hG).trans hc'
  let β : trivialBundle k r ⟶ (c.comp a).comp (complement k r) := eqToHom h₂.symm ≫
    BasedCategory.whiskerRight (BasedCategory.whiskerLeft (c.comp t) α) (elementsProj _ _) ≫
      eqToHom (congrArg c.comp h₁.symm)
  have (R : (base k).obj) : IsIso (β.toNatTrans.app R) :=
    have := β.isHomLift' R
    LanglandsTheory.BunPicard.isIso_of_isHomLift_id (R := (base k).p.obj R) _ (β.toNatTrans.app R)
  have := NatIso.isIso_of_isIso_app β.toNatTrans
  have := BasedNatIso.isIso_of_toNatTrans_isIso β
  exact ⟨c.comp a, (congrArg c.comp ha).trans hc, ⟨inv β⟩⟩

end SatakeTheory.Transforms
