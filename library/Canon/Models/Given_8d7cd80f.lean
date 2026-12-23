import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Canon.Lemmas.ExtendedSurface.CrossingVanishing


namespace Given_8d7cd80f

namespace GivenExample

end GivenExample


namespace Sol
open CategoryTheory AlgebraicTopology

theorem realH1Map_id (X : Type) [TopologicalSpace X] :
    realH1Map (ContinuousMap.id X) = LinearMap.id := by
  unfold realH1Map
  have : TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) := rfl
  rw [this, CategoryTheory.Functor.map_id]
  rfl

theorem realH1Map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    realH1Map (g.comp f) = (realH1Map g).comp (realH1Map f) := by
  unfold realH1Map
  have : TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g := rfl
  rw [this, CategoryTheory.Functor.map_comp]
  rfl

theorem realH1Map_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : realH1 X) :
    realH1Map (g.comp f) x = realH1Map g (realH1Map f x) := by
  rw [realH1Map_comp]; rfl

theorem realH1Map_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) (H : f.Homotopy g) : realH1Map f = realH1Map g := by
  unfold realH1Map
  have H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  have := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H' (ModuleCat.of ℝ ℝ) 1
  exact congrArg ModuleCat.Hom.hom this

theorem realH1_punit_eq_zero (x : realH1 PUnit) : x = 0 := by
  have h := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℝ) 1
    (ModuleCat.of ℝ ℝ) (TopCat.of PUnit) one_ne_zero
  have := ModuleCat.isZero_iff_subsingleton.mp h
  exact Subsingleton.elim _ _

end Sol
namespace Sol
open CategoryTheory AlgebraicTopology Limits Simplicial

section Chi
variable {C : Type 1} [Category.{0} C] [HasCoproducts.{0} C] [Preadditive C]

noncomputable def descX (S : SSet.{0}) (R : C) (n : ℕ) {A : C} (f : S _⦋n⦌ → (R ⟶ A)) :
    (S.chainComplex R).X n ⟶ A :=
  Cofan.IsColimit.desc (S.isColimitChainComplexXCofan R n) f

theorem ι_descX (S : SSet.{0}) (R : C) (n : ℕ) {A : C} (f : S _⦋n⦌ → (R ⟶ A)) (σ : S _⦋n⦌) :
    S.ιChainComplex σ ≫ descX S R n f = f σ :=
  Cofan.IsColimit.fac (S.isColimitChainComplexXCofan R n) _ σ

theorem ι_descX_assoc (S : SSet.{0}) (R : C) (n : ℕ) {A B : C} (f : S _⦋n⦌ → (R ⟶ A))
    (σ : S _⦋n⦌) (h : A ⟶ B) :
    S.ιChainComplex σ ≫ descX S R n f ≫ h = f σ ≫ h := by
  rw [← Category.assoc, ι_descX]

open Classical in
noncomputable def chi (S : SSet.{0}) (R : C) (P : ∀ n, S _⦋n⦌ → Prop)
    (hP : ∀ n (σ : S _⦋n + 1⦌) (i : Fin (n + 2)), P n (S.δ i σ) ↔ P (n + 1) σ) :
    S.chainComplex R ⟶ S.chainComplex R where
  f n := descX S R n (fun σ => if P n σ then S.ιChainComplex σ else 0)
  comm' := by
    rintro i j (rfl : j + 1 = i)
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [ι_descX_assoc, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    by_cases hσ : P (j + 1) σ
    · rw [if_pos hσ, SSet.ιChainComplex_d]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp, ι_descX, if_pos ((hP j σ i).2 hσ)]
    · rw [if_neg hσ, zero_comp]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Preadditive.zsmul_comp, ι_descX, if_neg (fun h => hσ ((hP j σ i).1 h)), smul_zero]

theorem chi_add_chi (S : SSet.{0}) (R : C) (P : ∀ n, S _⦋n⦌ → Prop)
    (hP : ∀ n (σ : S _⦋n + 1⦌) (i : Fin (n + 2)), P n (S.δ i σ) ↔ P (n + 1) σ)
    (hP' : ∀ n (σ : S _⦋n + 1⦌) (i : Fin (n + 2)), ¬ P n (S.δ i σ) ↔ ¬ P (n + 1) σ) :
    chi S R P hP + chi S R (fun n σ => ¬ P n σ) hP' = 𝟙 _ := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add, chi, ι_descX,
    HomologicalComplex.id_f, Category.comp_id]
  by_cases h : P n σ <;> simp [h]

theorem chi_comp_map (S : SSet.{0}) (R : C) (P : ∀ n, S _⦋n⦌ → Prop)
    (hP : ∀ n (σ : S _⦋n + 1⦌) (i : Fin (n + 2)), P n (S.δ i σ) ↔ P (n + 1) σ)
    (g : S ⟶ S) (hg : ∀ n (σ : S _⦋n⦌), P n σ → g.app _ σ = σ) :
    chi S R P hP ≫ SSet.chainComplexMap g R = chi S R P hP := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [HomologicalComplex.comp_f, chi, ι_descX_assoc, ι_descX]
  by_cases h : P n σ
  · simp only [if_pos h, SSet.ι_chainComplexMap_f, hg n σ h]
  · simp only [if_neg h, zero_comp]

end Chi
end Sol
namespace Sol
open CategoryTheory AlgebraicTopology Limits Simplicial Opposite

section Additivity
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable abbrev SS (Z : Type) [TopologicalSpace Z] : SSet.{0} := TopCat.toSSet.obj (TopCat.of Z)

noncomputable def smap {Z : Type} [TopologicalSpace Z] {n : ℕ} (σ : (SS Z) _⦋n⦌) :
    C(stdSimplex ℝ (Fin (n + 1)), Z) :=
  TopCat.toSSetObjEquiv (TopCat.of Z) (op ⦋n⦌) σ

theorem smap_injective {Z : Type} [TopologicalSpace Z] {n : ℕ} :
    Function.Injective (smap (Z := Z) (n := n)) :=
  (TopCat.toSSetObjEquiv (TopCat.of Z) (op ⦋n⦌)).injective

theorem smap_δ {Z : Type} [TopologicalSpace Z] {n : ℕ} (σ : (SS Z) _⦋n + 1⦌) (i : Fin (n + 2))
    (p : stdSimplex ℝ (Fin (n + 1))) :
    smap ((SS Z).δ i σ) p = smap σ (stdSimplex.map i.succAbove p) := rfl

theorem smap_map {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] (f : C(Z, Z')) {n : ℕ}
    (σ : (SS Z) _⦋n⦌) (p : stdSimplex ℝ (Fin (n + 1))) :
    smap ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) σ) p = f (smap σ p) := rfl

theorem isLeft_const {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X ⊕ Y))
    (p q : stdSimplex ℝ (Fin (n + 1))) : (f p).isLeft = (f q).isLeft := by
  have hc : Continuous (fun s : X ⊕ Y => s.isLeft) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  exact PreconnectedSpace.constant inferInstance (hc.comp f.continuous)

def isL (n : ℕ) (σ : (SS (X ⊕ Y)) _⦋n⦌) : Prop := ∀ p, (smap σ p).isLeft = true

theorem isL_δ (n : ℕ) (σ : (SS (X ⊕ Y)) _⦋n + 1⦌) (i : Fin (n + 2)) :
    isL n ((SS (X ⊕ Y)).δ i σ) ↔ isL (n + 1) σ := by
  constructor
  · intro h p
    obtain ⟨p₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
    have := h p₀
    rw [smap_δ] at this
    rw [← this]
    exact isLeft_const _ _ _
  · intro h p
    rw [smap_δ]
    exact h _

theorem realH1_sum_decomp [Nonempty X] [Nonempty Y] (z : realH1 (X ⊕ Y)) :
    ∃ a b, z = realH1Map ⟨Sum.inl, continuous_inl⟩ a + realH1Map ⟨Sum.inr, continuous_inr⟩ b := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let R : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let ρ₁ : C(X ⊕ Y, X) := ⟨Sum.elim id (fun _ => x₀), continuous_sum_dom.2 ⟨continuous_id, continuous_const⟩⟩
  let ρ₂ : C(X ⊕ Y, Y) := ⟨Sum.elim (fun _ => y₀) id, continuous_sum_dom.2 ⟨continuous_const, continuous_id⟩⟩
  let i₁ : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩
  let i₂ : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩
  have hP' : ∀ n (σ : (SS (X ⊕ Y)) _⦋n + 1⦌) (i : Fin (n + 2)),
      ¬ isL n ((SS (X ⊕ Y)).δ i σ) ↔ ¬ isL (n + 1) σ := fun n σ i => not_congr (isL_δ n σ i)
  have h1 := chi_comp_map (SS (X ⊕ Y)) R isL isL_δ
    (TopCat.toSSet.map (TopCat.ofHom (i₁.comp ρ₁))) (by
      intro n σ hσ
      apply smap_injective
      ext p
      rw [smap_map]
      have := hσ p
      rcases h : smap σ p with x | y
      · rfl
      · rw [h] at this; simp at this)
  have h2 := chi_comp_map (SS (X ⊕ Y)) R (fun n σ => ¬ isL n σ) hP'
    (TopCat.toSSet.map (TopCat.ofHom (i₂.comp ρ₂))) (by
      intro n σ hσ
      apply smap_injective
      ext p
      rw [smap_map]
      have : (smap σ p).isLeft = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        exact hσ fun q => by rw [← hc]; exact isLeft_const _ _ _
      rcases h : smap σ p with x | y
      · rw [h] at this; simp at this
      · rfl)
  have h3 := chi_add_chi (SS (X ⊕ Y)) R isL isL_δ hP'
  rw [← h1, ← h2] at h3
  have h4 := congrArg (fun φ => HomologicalComplex.homologyMap φ 1) h3
  simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_id] at h4
  have h5 := congrArg (fun φ => (ModuleCat.Hom.hom φ) z) h4
  let a' : realH1 (X ⊕ Y) := (HomologicalComplex.homologyMap (chi (SS (X ⊕ Y)) R isL isL_δ) 1).hom z
  let b' : realH1 (X ⊕ Y) := (HomologicalComplex.homologyMap
      (chi (SS (X ⊕ Y)) R (fun n σ => ¬ isL n σ) hP') 1).hom z
  refine ⟨realH1Map ρ₁ a', realH1Map ρ₂ b', ?_⟩
  have e1 : realH1Map i₁ (realH1Map ρ₁ a') = realH1Map (i₁.comp ρ₁) a' :=
    (realH1Map_comp_apply _ _ _).symm
  have e2 : realH1Map i₂ (realH1Map ρ₂ b') = realH1Map (i₂.comp ρ₂) b' :=
    (realH1Map_comp_apply _ _ _).symm
  show z = realH1Map i₁ (realH1Map ρ₁ a') + realH1Map i₂ (realH1Map ρ₂ b')
  rw [e1, e2]
  exact h5.symm

end Additivity
end Sol
namespace Sol

theorem realH1_eq_zero_of_homotopy_const {Z : Type} [TopologicalSpace Z] (z₀ : Z)
    (H : (ContinuousMap.id Z).Homotopy (ContinuousMap.const Z z₀)) (x : realH1 Z) : x = 0 := by
  have h1 : realH1Map (ContinuousMap.id Z) x = x := by rw [realH1Map_id]; rfl
  have h2 : ContinuousMap.const Z z₀ =
      (ContinuousMap.const PUnit z₀).comp (ContinuousMap.const Z PUnit.unit) := rfl
  rw [← h1, realH1Map_homotopy _ _ H, h2, realH1Map_comp_apply,
    realH1_punit_eq_zero (realH1Map (ContinuousMap.const Z PUnit.unit) x), map_zero]

theorem realH1MapHomeomorph_symm_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (y : realH1 Y) :
    realH1MapHomeomorph e (realH1MapHomeomorph e.symm y) = y := by
  have h : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id Y := by
    ext y; simp
  show realH1Map _ (realH1Map _ y) = y
  rw [← realH1Map_comp_apply, h, realH1Map_id]; rfl

theorem realH1_eq_zero_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : ∀ x : realH1 X, x = 0) (y : realH1 Y) : y = 0 := by
  rw [← realH1MapHomeomorph_symm_apply e y, hX (realH1MapHomeomorph e.symm y), map_zero]

theorem map_realH1MapHomeomorph_top {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : (⊤ : Submodule ℝ (realH1 X)).map (realH1MapHomeomorph e) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  exact ⟨realH1MapHomeomorph e.symm y, Submodule.mem_top, realH1MapHomeomorph_symm_apply e y⟩

theorem disjointUnion_top {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] :
    (⊤ : Submodule ℝ (realH1 X)).map (realH1Map ⟨Sum.inl, continuous_inl⟩) ⊔
      (⊤ : Submodule ℝ (realH1 Y)).map (realH1Map ⟨Sum.inr, continuous_inr⟩) =
    (⊤ : Submodule ℝ (realH1 (X ⊕ Y))) := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, rfl⟩ := realH1_sum_decomp z
  exact Submodule.add_mem_sup ⟨a, Submodule.mem_top, rfl⟩ ⟨b, Submodule.mem_top, rfl⟩

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem mem_convexHull_basis_image {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (s : Set ι) (x : V) :
    x ∈ convexHull ℝ (b '' s) ↔
      (∀ i, 0 ≤ b.repr x i) ∧ ∑ i, b.repr x i = 1 ∧ ∀ i, i ∉ s → b.repr x i = 0 := by
  classical
  constructor
  · intro hx
    have hconv : Convex ℝ {x : V | (∀ i, 0 ≤ b.repr x i) ∧ ∑ i, b.repr x i = 1 ∧
        ∀ i, i ∉ s → b.repr x i = 0} := by
      intro x hx y hy a c ha hc hac
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hy.1 i))
      · simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1, hy.2.1]
        linarith
      · simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi]
        ring
    refine convexHull_min ?_ hconv hx
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num
    · simp only [b.repr_self, Finsupp.single_apply]
      rw [Finset.sum_ite_eq]; simp
    · rw [b.repr_self, Finsupp.single_apply, if_neg]
      rintro rfl; exact hi hj
  · rintro ⟨h0, h1, hs⟩
    rw [← b.sum_repr x]
    have hsum : ∑ i, b.repr x i • b i = ∑ i ∈ Finset.univ.filter (· ∈ s), b.repr x i • b i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [hs i h, zero_smul]
    rw [hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) ?_ fun i hi => ?_
    · rw [Finset.sum_filter, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [hs i h]
    · exact subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩

theorem plEquiv_of_linear {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hL : L.faces.Finite) (Φ : E →ₗ[ℝ] F)
    (hinj : Set.InjOn Φ K.space) (himg : Φ '' K.space = L.space)
    (hg : ∀ s ∈ K.faces, ∃ g : F →ᵃ[ℝ] E, ∀ x ∈ s, g (Φ x) = x) :
    Nonempty (PLEquiv K L) := by
  classical
  have hmaps : ∀ x : K.space, Φ x ∈ L.space := fun x => himg ▸ Set.mem_image_of_mem Φ x.2
  have hbij : Function.Bijective (fun x : K.space => (⟨Φ x, hmaps x⟩ : L.space)) := by
    refine ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ : (y : F) ∈ Φ '' K.space := by rw [himg]; exact y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hloc : ∀ s ∈ K.faces, ∀ g : F →ᵃ[ℝ] E, (∀ x ∈ s, g (Φ x) = x) →
      ∀ x ∈ convexHull ℝ (s : Set E), g (Φ x) = x := by
    intro s _ g hgs
    have hconv : Convex ℝ {x : E | g (Φ x) = x} := by
      intro x hx y hy a c ha hc hac
      show g (Φ (a • x + c • y)) = a • x + c • y
      have h1 : Φ (a • x + c • y) = a • Φ x + c • Φ y := by simp
      rw [h1, Convex.combo_affine_apply hac, hx, hy]
    exact fun x hx => convexHull_min (fun x hx => hgs x hx) hconv hx
  let T : SimplicialComplex ℝ F :=
    { faces := {u | ∃ s ∈ K.faces, u = s.image Φ}
      isRelLowerSet_faces := by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨(K.nonempty_of_mem_faces hs).image _, fun v hv hne => ?_⟩
        obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.1 hv
        exact ⟨s', K.down_closed hs hs' (Finset.image_nonempty.1 hne), rfl⟩
      indep := by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨g, hgs⟩ := hg s hs
        refine AffineIndependent.of_comp g ?_
        have hmem : ∀ y : (s.image Φ : Finset F), g y ∈ s := by
          rintro ⟨y, hy⟩
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          rw [hgs x hx]; exact hx
        have hinj' : Function.Injective (fun y : (s.image Φ : Finset F) => (⟨g y, hmem y⟩ : s)) := by
          rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
          have h' : g (Φ x) = g (Φ x') := congrArg Subtype.val h
          rw [hgs x hx, hgs x' hx'] at h'
          exact Subtype.ext (congrArg Φ h')
        exact (K.indep hs).comp_embedding ⟨_, hinj'⟩
      inter_subset_convexHull := by
        rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
        rw [Finset.coe_image, Finset.coe_image, ← LinearMap.image_convexHull,
          ← LinearMap.image_convexHull]
        rintro _ ⟨⟨x, hx, rfl⟩, x', hx', hxx⟩
        obtain rfl := hinj (K.convexHull_subset_space ht hx') (K.convexHull_subset_space hs hx) hxx
        have h1 := K.inter_subset_convexHull hs ht ⟨hx, hx'⟩
        have h2 : Φ '' convexHull ℝ ((s : Set E) ∩ t) ⊆ convexHull ℝ (Φ '' s ∩ Φ '' t) := by
          rw [LinearMap.image_convexHull]
          exact convexHull_mono (Set.image_inter_subset _ _ _)
        exact h2 ⟨_, h1, rfl⟩ }
  have hTspace : T.space = L.space := by
    rw [← himg]
    ext y
    rw [mem_space_iff]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
      rw [Finset.coe_image, ← LinearMap.image_convexHull] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, K.convexHull_subset_space hs hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hx⟩ := mem_space_iff.1 hx
      refine ⟨s.image Φ, ⟨s, hs, rfl⟩, ?_⟩
      rw [Finset.coe_image, ← LinearMap.image_convexHull]
      exact ⟨x, hx, rfl⟩
  refine ⟨{ toEquiv := Equiv.ofBijective _ hbij
            isPLMap_toFun := ⟨hK, K, hK, rfl, fun s _ => ⟨Φ.toAffineMap, fun x _ => rfl⟩⟩
            isPLMap_invFun := ⟨hL, T, ?_, hTspace, ?_⟩ }⟩
  · exact (hK.image fun s => s.image Φ).subset (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hgs⟩ := hg s hs
    refine ⟨g, fun y hy => ?_⟩
    rw [Finset.coe_image, ← LinearMap.image_convexHull] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hx' : x ∈ K.space := K.convexHull_subset_space hs hx
    have : (Equiv.ofBijective _ hbij).symm y = ⟨x, hx'⟩ := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hxy.symm
    show ((Equiv.ofBijective _ hbij).symm y : E) = g y
    rw [this, ← hxy, hloc s hs g hgs x hx]

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem onFinsupp_faces {n : ℕ} (A : PreAbstractSimplicialComplex (Fin n)) :
    (onFinsupp (𝕜 := ℝ) A).faces =
      (fun s : Finset (Fin n) => s.image (fun i => Finsupp.single i (1 : ℝ))) '' A.faces := rfl

theorem finite_faces_onFinsupp {n : ℕ} (A : PreAbstractSimplicialComplex (Fin n)) :
    (onFinsupp (𝕜 := ℝ) A).faces.Finite := by
  rw [onFinsupp_faces]
  exact (Set.toFinite _).image _

theorem mem_onFinsupp_space {n : ℕ} (A : PreAbstractSimplicialComplex (Fin n))
    (y : Fin n →₀ ℝ) :
    y ∈ (onFinsupp (𝕜 := ℝ) A).space ↔
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ s ∈ A.faces, ∀ i, i ∉ s → y i = 0 := by
  rw [mem_space_iff, onFinsupp_faces]
  have key : ∀ s : Finset (Fin n),
      y ∈ convexHull ℝ ((s.image (fun i => Finsupp.single i (1 : ℝ)) : Finset _) : Set (Fin n →₀ ℝ))
        ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ i, i ∉ s → y i = 0 := by
    intro s
    have := mem_convexHull_basis_image (Finsupp.basisSingleOne (R := ℝ) (ι := Fin n)) (s : Set (Fin n)) y
    rw [Finsupp.coe_basisSingleOne] at this
    rw [Finset.coe_image, this]
    simp only [Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    obtain ⟨h0, h1, h2⟩ := (key s).1 hy
    exact ⟨h0, h1, s, hs, h2⟩
  · rintro ⟨h0, h1, s, hs, h2⟩
    exact ⟨_, ⟨s, hs, rfl⟩, (key s).2 ⟨h0, h1, h2⟩⟩

theorem mem_stdSimplex_one (y : Fin (1 + 1) →₀ ℝ) :
    y ∈ (Geometry.SimplicialComplex.stdSimplex 1).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := by
  unfold Geometry.SimplicialComplex.stdSimplex
  rw [mem_onFinsupp_space]
  constructor
  · rintro ⟨h0, h1, -⟩; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, h1, Finset.univ, Finset.univ_nonempty, fun i hi => absurd (Finset.mem_univ i) hi⟩

theorem mem_stdSimplexBoundary_two (y : Fin (2 + 1) →₀ ℝ) :
    y ∈ (stdSimplexBoundary 2).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ k, y k = 0 := by
  unfold stdSimplexBoundary
  rw [mem_onFinsupp_space]
  constructor
  · rintro ⟨h0, h1, s, ⟨-, hs⟩, h2⟩
    refine ⟨h0, h1, ?_⟩
    by_contra hne
    push Not at hne
    exact hs (Finset.eq_univ_iff_forall.2 fun k => by_contra fun hk => hne k (h2 k hk))
  · rintro ⟨h0, h1, k, hk⟩
    refine ⟨h0, h1, Finset.univ.erase k, ⟨⟨k + 1, ?_⟩, ?_⟩, fun i hi => ?_⟩
    · rw [Finset.mem_erase]; exact ⟨by fin_cases k <;> decide, Finset.mem_univ _⟩
    · intro h
      have := h ▸ Finset.mem_univ k
      exact Finset.notMem_erase k _ this
    · have : i = k := by
        by_contra h
        exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
      rw [this, hk]

theorem finite_faces_stdSimplex (n : ℕ) : (Geometry.SimplicialComplex.stdSimplex n).faces.Finite :=
  finite_faces_onFinsupp _

theorem finite_faces_stdSimplexBoundary (n : ℕ) : (stdSimplexBoundary n).faces.Finite :=
  finite_faces_onFinsupp _

theorem mem_stdSimplexBoundary_two_iff_segment (y : Fin (2 + 1) →₀ ℝ) :
    y ∈ (stdSimplexBoundary 2).space ↔
      ∃ j : Fin (2 + 1), y ∈ segment ℝ (Finsupp.single j (1 : ℝ)) (Finsupp.single (j + 1) 1) := by
  rw [mem_stdSimplexBoundary_two]
  constructor
  · rintro ⟨h0, h1, k, hk⟩
    refine ⟨k + 1, y (k + 1), y (k + 2), h0 _, h0 _, ?_, ?_⟩
    · rw [← h1]; fin_cases k <;> simp [Fin.sum_univ_three] at hk ⊢ <;> linarith
    · ext i
      fin_cases k <;> fin_cases i <;> simp at hk ⊢ <;> simp [hk]
  · rintro ⟨j, a, b, ha, hb, hab, rfl⟩
    refine ⟨fun i => ?_, ?_, j + 2, ?_⟩
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs <;> simp [ha, hb, add_nonneg]
    · fin_cases j <;> simp [Fin.sum_univ_three, Finsupp.single_apply] <;> linarith
    · fin_cases j <;> simp

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

abbrev E (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

noncomputable def e {N : ℕ} (i : Fin N) : E N := EuclideanSpace.single i (1 : ℝ)

noncomputable def bE (N : ℕ) : Module.Basis (Fin N) ℝ (E N) :=
  (EuclideanSpace.basisFun (Fin N) ℝ).toBasis

theorem bE_apply {N : ℕ} (i : Fin N) : bE N i = e i := by
  simp [bE, e]

theorem bE_coe {N : ℕ} : (bE N : Fin N → E N) = e := funext bE_apply

theorem bE_repr {N : ℕ} (x : E N) (i : Fin N) : (bE N).repr x i = x i := rfl

theorem e_apply {N : ℕ} (i j : Fin N) : (e i) j = if j = i then (1 : ℝ) else 0 := by
  simp [e]

theorem e_injective {N : ℕ} : Function.Injective (e (N := N)) := by
  intro i j h
  have := congrArg (fun x : E N => x i) h
  simp only [e_apply, if_true] at this
  by_contra hij
  rw [if_neg hij] at this
  exact one_ne_zero this

theorem mem_hull_iff {N : ℕ} (s : Set (Fin N)) (x : E N) :
    x ∈ convexHull ℝ (e '' s) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, i ∉ s → x i = 0 := by
  have := mem_convexHull_basis_image (bE N) s x
  rw [bE_coe] at this
  exact this

theorem sum_coord_smul_e {N : ℕ} (x : E N) : ∑ i, x i • e i = x := by
  have := (bE N).sum_repr x
  simpa only [bE_repr, bE_apply] using this

noncomputable def linOf {N : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (Q : Fin N → F) :
    E N →ₗ[ℝ] F := (bE N).constr ℝ Q

theorem linOf_e {N : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (Q : Fin N → F) (i : Fin N) :
    linOf Q (e i) = Q i := by
  rw [← bE_apply, linOf, Module.Basis.constr_basis]

def triFaces {N : ℕ} (T : List (Fin 3 → Fin N)) : Set (Finset (E N)) :=
  {s | s.Nonempty ∧ ∃ t ∈ T, ∀ x ∈ s, ∃ j, x = e (t j)}

open Classical in
noncomputable def triComplex {N : ℕ} (T : List (Fin 3 → Fin N)) : SimplicialComplex ℝ (E N) :=
  SimplicialComplex.ofAffineIndependent (𝕜 := ℝ)
    { faces := triFaces T
      isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
        ⟨ht, hs.2.imp fun _ h => ⟨h.1, fun x hx => h.2 x (hts hx)⟩⟩⟩ }
    (by
      refine (bE N).linearIndependent.affineIndependent.range.mono fun x hx => ?_
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨s, ⟨-, t, -, hs⟩, hx⟩ := hx
      obtain ⟨j, rfl⟩ := hs x hx
      exact ⟨t j, bE_apply _⟩)

theorem triComplex_faces {N : ℕ} (T : List (Fin 3 → Fin N)) : (triComplex T).faces = triFaces T :=
  rfl

theorem tri_mem_faces {N : ℕ} [DecidableEq (E N)] (T : List (Fin 3 → Fin N)) {t : Fin 3 → Fin N}
    (ht : t ∈ T) : Finset.univ.image (e ∘ t) ∈ (triComplex T).faces := by
  refine ⟨⟨e (t 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, t, ht, fun x hx => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨j, rfl⟩

theorem mem_triSpace {N : ℕ} (T : List (Fin 3 → Fin N)) (x : E N) :
    x ∈ (triComplex T).space ↔ ∃ t ∈ T, x ∈ convexHull ℝ (Set.range (e ∘ t)) := by
  classical
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, t, ht, hs⟩, hx⟩
    refine ⟨t, ht, convexHull_mono (fun y hy => ?_) hx⟩
    obtain ⟨j, rfl⟩ := hs y hy
    exact ⟨j, rfl⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨_, tri_mem_faces T ht, ?_⟩
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem mem_triSpace_coord {N : ℕ} (T : List (Fin 3 → Fin N)) (x : E N) :
    x ∈ (triComplex T).space ↔
      ∃ t ∈ T, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, (∀ j, t j ≠ i) → x i = 0 := by
  rw [mem_triSpace]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [Set.range_comp, mem_hull_iff]
  simp only [Set.mem_range, not_exists]

theorem triComplex_finite {N : ℕ} (T : List (Fin 3 → Fin N)) : (triComplex T).faces.Finite := by
  classical
  refine (Finset.finite_toSet ((Finset.univ.image (e (N := N))).powerset)).subset ?_
  rintro s ⟨-, t, -, hs⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  obtain ⟨j, rfl⟩ := hs x hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem isCompact_triSpace {N : ℕ} (T : List (Fin 3 → Fin N)) : IsCompact (triComplex T).space := by
  have : (triComplex T).space = ⋃ t ∈ {t | t ∈ T}, convexHull ℝ (Set.range (e ∘ t)) := by
    ext x
    rw [mem_triSpace]
    simp
  rw [this]
  exact (List.finite_toSet T).isCompact_biUnion fun t _ =>
    (Set.finite_range _).isCompact_convexHull ℝ

instance {N : ℕ} (T : List (Fin 3 → Fin N)) : CompactSpace (triComplex T).space :=
  isCompact_iff_compactSpace.1 (isCompact_triSpace T)

theorem sum_coord_of_mem {N : ℕ} {T : List (Fin 3 → Fin N)} {x : E N}
    (hx : x ∈ (triComplex T).space) : ∑ i, x i = 1 := by
  obtain ⟨t, -, -, h, -⟩ := (mem_triSpace_coord T x).1 hx
  exact h

theorem coord_nonneg_of_mem {N : ℕ} {T : List (Fin 3 → Fin N)} {x : E N}
    (hx : x ∈ (triComplex T).space) (i : Fin N) : 0 ≤ x i := by
  obtain ⟨t, -, h, -, -⟩ := (mem_triSpace_coord T x).1 hx
  exact h i

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

def pm {α : Type*} (a b c d : α) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

instance {α : Type*} [DecidableEq α] (a b c d : α) : Decidable (pm a b c d) := by
  unfold pm; infer_instance

theorem fin3_cases (j j' : Fin 3) : j' = j ∨ j' = j + 1 ∨ j' = j + 2 := by
  revert j j'; decide

theorem fin3_add_one_ne (j : Fin 3) : j + 1 ≠ j := by revert j; decide

theorem fin3_add_two_ne (j : Fin 3) : j + 2 ≠ j := by revert j; decide

theorem link_faces {N : ℕ} [DecidableEq (E N)] (T : List (Fin 3 → Fin N))
    (hinj : ∀ t ∈ T, Function.Injective t) (v : Fin N) :
    ((triComplex T).link {e v}).faces = {s | s.Nonempty ∧ ∃ t ∈ T, ∃ j : Fin 3, t j = v ∧
      ∀ x ∈ s, x = e (t (j + 1)) ∨ x = e (t (j + 2))} := by
  ext s
  show (s ∈ (triComplex T).faces ∧ Disjoint {e v} s ∧ {e v} ∪ s ∈ (triComplex T).faces) ↔ _
  constructor
  · rintro ⟨⟨hne, -⟩, hdisj, -, t, ht, hs⟩
    obtain ⟨j, hj⟩ := hs (e v) (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    have hvj : t j = v := (e_injective hj).symm
    refine ⟨hne, t, ht, j, hvj, fun x hx => ?_⟩
    obtain ⟨j', rfl⟩ := hs x (Finset.mem_union_right _ hx)
    rcases fin3_cases j j' with rfl | rfl | rfl
    · exfalso
      rw [hvj] at hx
      exact Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self _) hx
    · left; rfl
    · right; rfl
  · rintro ⟨hne, t, ht, j, hvj, hs⟩
    have h1 : e (t (j + 1)) ≠ e v := by
      rw [← hvj]; intro h
      exact fin3_add_one_ne j (hinj t ht (e_injective h))
    have h2 : e (t (j + 2)) ≠ e v := by
      rw [← hvj]; intro h
      exact fin3_add_two_ne j (hinj t ht (e_injective h))
    refine ⟨⟨hne, t, ht, fun x hx => ?_⟩, ?_,
      ⟨⟨e v, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩, t, ht, fun x hx => ?_⟩⟩
    · rcases hs x hx with rfl | rfl <;> exact ⟨_, rfl⟩
    · rw [Finset.disjoint_singleton_left]
      intro hv
      rcases hs _ hv with h | h
      · exact h1 h.symm
      · exact h2 h.symm
    · rcases Finset.mem_union.1 hx with hx | hx
      · rw [Finset.mem_singleton] at hx
        exact ⟨j, by rw [hx, hvj]⟩
      · rcases hs x hx with rfl | rfl <;> exact ⟨_, rfl⟩

noncomputable def pt {N m : ℕ} (R : Fin (m + 1) → Fin N) (i : Fin m) (b : ℝ) : E N :=
  (1 - b) • e (R i.castSucc) + b • e (R i.succ)

theorem core_inj {N m : ℕ} (R : Fin (m + 1) → Fin N) (i i' : Fin m) (b b' : ℝ) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (hb' : 0 ≤ b') (hb1' : b' ≤ 1) (h : (i : ℝ) + b = (i' : ℝ) + b') :
    pt R i b = pt R i' b' := by
  rcases lt_trichotomy (i : ℕ) (i' : ℕ) with hlt | heq | hgt
  · have h1 : (i : ℝ) + 1 ≤ (i' : ℝ) := by exact_mod_cast hlt
    have hb_ : b = 1 := by linarith
    have hb'_ : b' = 0 := by linarith
    have h2 : (i' : ℝ) = (i : ℝ) + 1 := by linarith
    have h3 : (i' : ℕ) = (i : ℕ) + 1 := by exact_mod_cast h2
    have h4 : i.succ = i'.castSucc := Fin.ext (by simp [h3])
    simp [pt, hb_, hb'_, h4]
  · obtain rfl : i = i' := Fin.ext heq
    obtain rfl : b = b' := by linarith
    rfl
  · have h1 : (i' : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    have hb_ : b = 0 := by linarith
    have hb'_ : b' = 1 := by linarith
    have h2 : (i : ℝ) = (i' : ℝ) + 1 := by linarith
    have h3 : (i : ℕ) = (i' : ℕ) + 1 := by exact_mod_cast h2
    have h4 : i'.succ = i.castSucc := Fin.ext (by simp [h3])
    simp [pt, hb_, hb'_, h4]

theorem core_surj {m : ℕ} (hm : 0 < m) (u : ℝ) (hu0 : 0 ≤ u) (hum : u ≤ m) :
    ∃ (i : Fin m) (b : ℝ), 0 ≤ b ∧ b ≤ 1 ∧ (i : ℝ) + b = u := by
  by_cases h : u < m
  · refine ⟨⟨⌊u⌋₊, (Nat.floor_lt hu0).2 h⟩, u - ⌊u⌋₊, ?_, ?_, ?_⟩
    · linarith [Nat.floor_le hu0]
    · linarith [Nat.lt_floor_add_one u]
    · simp
  · have hu : u = m := le_antisymm hum (not_lt.1 h)
    refine ⟨⟨m - 1, by omega⟩, 1, zero_le_one, le_refl _, ?_⟩
    rw [hu]
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm]; simp
    simp [this]

theorem path_space {N m : ℕ} (R : Fin (m + 1) → Fin N) (K' : SimplicialComplex ℝ (E N))
    (hK' : ∀ s, s ∈ K'.faces ↔ s.Nonempty ∧ ((∃ i : Fin m, ∀ x ∈ s, x = e (R i.castSucc) ∨ x = e (R i.succ))))
    (x : E N) :
    x ∈ K'.space ↔ ∃ (i : Fin m) (b : ℝ), 0 ≤ b ∧ b ≤ 1 ∧ x = pt R i b := by
  classical
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨-, i, hi⟩ := (hK' s).1 hs
    have hsub : (s : Set (E N)) ⊆ {e (R i.castSucc), e (R i.succ)} := fun y hy => hi y hy
    have := convexHull_mono hsub hx
    rw [convexHull_pair] at this
    obtain ⟨a, c, ha, hc, hac, rfl⟩ := this
    exact ⟨i, c, hc, by linarith, by rw [pt, ← hac, add_sub_cancel_right]⟩
  · rintro ⟨i, b, hb, hb1, rfl⟩
    refine ⟨{e (R i.castSucc), e (R i.succ)}, (hK' _).2 ⟨⟨_, Finset.mem_insert_self _ _⟩, i,
      fun x hx => by simpa using hx⟩, ?_⟩
    rw [Finset.coe_pair, convexHull_pair]
    exact ⟨1 - b, b, by linarith, hb, by ring, rfl⟩

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem faces_finite_of_subset_basis {N : ℕ} (K' : SimplicialComplex ℝ (E N))
    (h : ∀ s ∈ K'.faces, ∀ x ∈ s, ∃ i, x = e i) : K'.faces.Finite := by
  classical
  refine (Finset.finite_toSet ((Finset.univ.image (e (N := N))).powerset)).subset ?_
  intro s hs
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  obtain ⟨j, rfl⟩ := h s hs x hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

noncomputable def qq {F : Type*} [AddCommGroup F] [Module ℝ F] (m : ℕ) (A B : F) (j : ℕ) : F :=
  (1 - (j : ℝ) / m) • A + ((j : ℝ) / m) • B

noncomputable def QQ {N m : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (R : Fin (m + 1) → Fin N)
    (A B : F) (n : Fin N) : F :=
  ∑ i : Fin (m + 1), if R i = n then qq m A B i else 0

theorem QQ_R {N m : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (R : Fin (m + 1) → Fin N)
    (hR : Function.Injective R) (A B : F) (i : Fin (m + 1)) : QQ R A B (R i) = qq m A B i := by
  unfold QQ
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg (fun h => hj (hR h))]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem QQ_not_mem {N m : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (R : Fin (m + 1) → Fin N)
    (A B : F) (n : Fin N) (hn : ∀ i, R i ≠ n) : QQ R A B n = 0 := by
  unfold QQ
  exact Finset.sum_eq_zero fun i _ => if_neg (hn i)

theorem map_pt {N m : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (R : Fin (m + 1) → Fin N)
    (Φ : E N →ₗ[ℝ] F) (A B : F) (hm : 0 < m)
    (hΦ : ∀ i : Fin (m + 1), Φ (e (R i)) = qq m A B i) (i : Fin m) (b : ℝ) :
    Φ (pt R i b) = (1 - ((i : ℝ) + b) / m) • A + (((i : ℝ) + b) / m) • B := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [pt, map_add, map_smul, hΦ, qq, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
    Nat.cast_one]
  module

noncomputable def locInv {N : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (f : F →ₗ[ℝ] ℝ)
    (i : ℝ) (P P' : E N) : F →ᵃ[ℝ] E N :=
  (LinearMap.smulRight f (P' - P)).toAffineMap + AffineMap.const ℝ F ((i + 1) • P - i • P')

theorem locInv_apply {N : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (f : F →ₗ[ℝ] ℝ)
    (i : ℝ) (P P' : E N) (y : F) :
    locInv f i P P' y = f y • (P' - P) + ((i + 1) • P - i • P') := by
  simp [locInv]

theorem ball_of_path {N m : ℕ} (hm : 0 < m) (R : Fin (m + 1) → Fin N)
    (hR : Function.Injective R) (K' : SimplicialComplex ℝ (E N))
    (hK' : ∀ s, s ∈ K'.faces ↔ s.Nonempty ∧
      (∃ i : Fin m, ∀ x ∈ s, x = e (R i.castSucc) ∨ x = e (R i.succ))) :
    K'.IsCombinatorialBall 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  let A : Fin (1 + 1) →₀ ℝ := Finsupp.single 0 1
  let B : Fin (1 + 1) →₀ ℝ := Finsupp.single 1 1
  let Φ : E N →ₗ[ℝ] (Fin (1 + 1) →₀ ℝ) := linOf (QQ R A B)
  have hΦ : ∀ i : Fin (m + 1), Φ (e (R i)) = qq m A B i := fun i => by
    rw [linOf_e, QQ_R R hR]
  have hpt := map_pt R Φ A B hm hΦ
  have hcoord : ∀ c : ℝ, ((1 - c) • A + c • B) 1 = c := fun c => by
    simp [A, B]
  have hcoord0 : ∀ c : ℝ, ((1 - c) • A + c • B) 0 = 1 - c := fun c => by
    simp [A, B]
  have hspace := path_space R K' hK'
  have hile : ∀ i : Fin m, (i : ℝ) + 1 ≤ m := fun i => by exact_mod_cast i.2
  refine plEquiv_of_linear K' _ (faces_finite_of_subset_basis K' ?_) (finite_faces_stdSimplex 1) Φ
    ?_ ?_ ?_
  · intro s hs x hx
    obtain ⟨-, i, hi⟩ := (hK' s).1 hs
    rcases hi x hx with rfl | rfl <;> exact ⟨_, rfl⟩
  · intro x hx x' hx' h
    obtain ⟨i, b, hb, hb1, rfl⟩ := (hspace x).1 hx
    obtain ⟨i', b', hb', hb1', rfl⟩ := (hspace x').1 hx'
    rw [hpt, hpt] at h
    have h1 := congrArg (fun y : Fin (1 + 1) →₀ ℝ => y 1) h
    simp only [hcoord] at h1
    refine core_inj R i i' b b' hb hb1 hb' hb1' ?_
    field_simp at h1
    exact h1
  · ext y
    rw [mem_stdSimplex_one]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, b, hb, hb1, rfl⟩ := (hspace x).1 hx
      rw [hpt]
      have hc0 : 0 ≤ ((i : ℝ) + b) / m := div_nonneg (by positivity) hmpos.le
      have hc1 : ((i : ℝ) + b) / m ≤ 1 := by
        rw [div_le_one hmpos]; linarith [hile i]
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k
        · show 0 ≤ ((1 - ((i : ℝ) + b) / m) • A + (((i : ℝ) + b) / m) • B) 0
          rw [hcoord0]; linarith
        · show 0 ≤ ((1 - ((i : ℝ) + b) / m) • A + (((i : ℝ) + b) / m) • B) 1
          rw [hcoord]; exact hc0
      · rw [Fin.sum_univ_two, hcoord0, hcoord]; ring
    · rintro ⟨h0, h1⟩
      rw [Fin.sum_univ_two] at h1
      obtain ⟨i, b, hb, hb1, hib⟩ := core_surj hm (m * y 1) (mul_nonneg hmpos.le (h0 1))
        (by nlinarith [h0 0, h0 1])
      refine ⟨pt R i b, (hspace _).2 ⟨i, b, hb, hb1, rfl⟩, ?_⟩
      rw [hpt, hib]
      have : (m : ℝ) * y 1 / m = y 1 := by field_simp
      rw [this]
      ext k
      fin_cases k
      · show ((1 - y 1) • A + y 1 • B) 0 = y 0
        rw [hcoord0]; linarith
      · show ((1 - y 1) • A + y 1 • B) 1 = y 1
        rw [hcoord]
  · intro s hs
    obtain ⟨-, i, hi⟩ := (hK' s).1 hs
    refine ⟨locInv ((m : ℝ) • Finsupp.lapply 1) i (e (R i.castSucc)) (e (R i.succ)), fun x hx => ?_⟩
    rw [locInv_apply]
    rcases hi x hx with rfl | rfl
    · rw [hΦ]
      have : ((m : ℝ) • Finsupp.lapply (R := ℝ) (M := ℝ) (1 : Fin (1 + 1))) (qq m A B (i.castSucc : Fin (m + 1))) = i := by
        simp only [LinearMap.smul_apply, Finsupp.lapply_apply, qq, hcoord, Fin.val_castSucc, smul_eq_mul]
        field_simp
      rw [this]
      module
    · rw [hΦ]
      have : ((m : ℝ) • Finsupp.lapply (R := ℝ) (M := ℝ) (1 : Fin (1 + 1))) (qq m A B (i.succ : Fin (m + 1))) = (i : ℝ) + 1 := by
        simp only [LinearMap.smul_apply, Finsupp.lapply_apply, qq, hcoord, Fin.val_succ, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp
      rw [this]
      module

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem pt_end0 {N m : ℕ} (R : Fin (m + 1) → Fin N) (i : Fin m) (b : ℝ) (hb : 0 ≤ b)
    (h : (i : ℝ) + b = 0) : pt R i b = e (R 0) := by
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hb0 : b = 0 := by linarith
  have hi : (i : ℝ) = 0 := by linarith
  have hi' : (i : ℕ) = 0 := by exact_mod_cast hi
  have : i.castSucc = 0 := Fin.ext (by simp [hi'])
  simp [pt, hb0, this]

theorem pt_end1 {N m : ℕ} (R : Fin (m + 1) → Fin N) (i : Fin m) (b : ℝ) (hb : b ≤ 1)
    (h : (i : ℝ) + b = m) : pt R i b = e (R (Fin.last m)) := by
  have hi0 : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.2
  have hb1 : b = 1 := by linarith
  have hi : (i : ℝ) + 1 = m := by linarith
  have hi' : (i : ℕ) + 1 = m := by exact_mod_cast hi
  have : i.succ = Fin.last m := Fin.ext (by simp [hi'])
  simp [pt, hb1, this]

theorem sphere_of_cycle {N m : ℕ} (hm : 0 < m) (R : Fin (m + 1) → Fin N) (q : Fin N)
    (hR : Function.Injective R) (hq : ∀ i, R i ≠ q) (K' : SimplicialComplex ℝ (E N))
    (hK' : ∀ s, s ∈ K'.faces ↔ s.Nonempty ∧
      ((∀ x ∈ s, x = e (R (Fin.last m)) ∨ x = e q) ∨ (∀ x ∈ s, x = e q ∨ x = e (R 0)) ∨
        (∃ i : Fin m, ∀ x ∈ s, x = e (R i.castSucc) ∨ x = e (R i.succ)))) :
    K'.IsCombinatorialSphere 1 := by
  classical
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  let A : Fin (2 + 1) →₀ ℝ := Finsupp.single 2 1
  let B : Fin (2 + 1) →₀ ℝ := Finsupp.single 0 1
  let C : Fin (2 + 1) →₀ ℝ := Finsupp.single 1 1
  let Φ : E N →ₗ[ℝ] (Fin (2 + 1) →₀ ℝ) := linOf (fun n => QQ R A B n + if n = q then C else 0)
  have hΦ : ∀ i : Fin (m + 1), Φ (e (R i)) = qq m A B i := fun i => by
    rw [linOf_e, QQ_R R hR, if_neg (hq i), add_zero]
  have hΦq : Φ (e q) = C := by
    rw [linOf_e, QQ_not_mem R A B q hq, if_pos rfl, zero_add]
  have hΦ0 : Φ (e (R 0)) = A := by
    rw [hΦ]; simp [qq]
  have hΦ1 : Φ (e (R (Fin.last m))) = B := by
    rw [hΦ]; simp [qq, hm']
  have hpt := map_pt R Φ A B hm hΦ
  have hile : ∀ i : Fin m, (i : ℝ) + 1 ≤ m := fun i => by exact_mod_cast i.2
  have cA : ∀ a c : ℝ, ((a • B + c • C) 0 = a ∧ (a • B + c • C) 1 = c ∧ (a • B + c • C) 2 = 0) :=
    fun a c => by simp [B, C]
  have cB : ∀ a c : ℝ, ((a • C + c • A) 0 = 0 ∧ (a • C + c • A) 1 = a ∧ (a • C + c • A) 2 = c) :=
    fun a c => by simp [A, C]
  have cC : ∀ w : ℝ, (((1 - w) • A + w • B) 0 = w ∧ ((1 - w) • A + w • B) 1 = 0 ∧
      ((1 - w) • A + w • B) 2 = 1 - w) := fun w => by simp [A, B]
  have imA : ∀ a c : ℝ, Φ (a • e (R (Fin.last m)) + c • e q) = a • B + c • C := fun a c => by
    rw [map_add, map_smul, map_smul, hΦ1, hΦq]
  have imB : ∀ a c : ℝ, Φ (a • e q + c • e (R 0)) = a • C + c • A := fun a c => by
    rw [map_add, map_smul, map_smul, hΦ0, hΦq]
  have hspace : ∀ x, x ∈ K'.space ↔
      (∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c = 1 ∧ x = a • e (R (Fin.last m)) + c • e q) ∨
      (∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c = 1 ∧ x = a • e q + c • e (R 0)) ∨
      (∃ (i : Fin m) (b : ℝ), 0 ≤ b ∧ b ≤ 1 ∧ x = pt R i b) := by
    intro x
    rw [mem_space_iff]
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨-, hi | hi | ⟨i, hi⟩⟩ := (hK' s).1 hs
      · have hsub : (s : Set (E N)) ⊆ {e (R (Fin.last m)), e q} := fun y hy => hi y hy
        have := convexHull_mono hsub hx
        rw [convexHull_pair] at this
        obtain ⟨a, c, ha, hc, hac, rfl⟩ := this
        exact Or.inl ⟨a, c, ha, hc, hac, rfl⟩
      · have hsub : (s : Set (E N)) ⊆ {e q, e (R 0)} := fun y hy => hi y hy
        have := convexHull_mono hsub hx
        rw [convexHull_pair] at this
        obtain ⟨a, c, ha, hc, hac, rfl⟩ := this
        exact Or.inr (Or.inl ⟨a, c, ha, hc, hac, rfl⟩)
      · have hsub : (s : Set (E N)) ⊆ {e (R i.castSucc), e (R i.succ)} := fun y hy => hi y hy
        have := convexHull_mono hsub hx
        rw [convexHull_pair] at this
        obtain ⟨a, c, ha, hc, hac, rfl⟩ := this
        exact Or.inr (Or.inr ⟨i, c, hc, by linarith, by rw [pt, ← hac, add_sub_cancel_right]⟩)
    · rintro (⟨a, c, ha, hc, hac, rfl⟩ | ⟨a, c, ha, hc, hac, rfl⟩ | ⟨i, b, hb, hb1, rfl⟩)
      · refine ⟨{e (R (Fin.last m)), e q}, (hK' _).2 ⟨⟨_, Finset.mem_insert_self _ _⟩, Or.inl
          fun x hx => by simpa using hx⟩, ?_⟩
        rw [Finset.coe_pair, convexHull_pair]
        exact ⟨a, c, ha, hc, hac, rfl⟩
      · refine ⟨{e q, e (R 0)}, (hK' _).2 ⟨⟨_, Finset.mem_insert_self _ _⟩, Or.inr (Or.inl
          fun x hx => by simpa using hx)⟩, ?_⟩
        rw [Finset.coe_pair, convexHull_pair]
        exact ⟨a, c, ha, hc, hac, rfl⟩
      · refine ⟨{e (R i.castSucc), e (R i.succ)}, (hK' _).2 ⟨⟨_, Finset.mem_insert_self _ _⟩,
          Or.inr (Or.inr ⟨i, fun x hx => by simpa using hx⟩)⟩, ?_⟩
        rw [Finset.coe_pair, convexHull_pair]
        exact ⟨1 - b, b, by linarith, hb, by ring, rfl⟩
  have hAB : ∀ a c a' c' : ℝ, a + c = 1 → a' + c' = 1 →
      Φ (a • e (R (Fin.last m)) + c • e q) = Φ (a' • e q + c' • e (R 0)) →
      a • e (R (Fin.last m)) + c • e q = a' • e q + c' • e (R 0) := by
    intro a c a' c' hac hac' h
    rw [imA, imB] at h
    have h0 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 0) h
    have h2 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 2) h
    simp only [(cA a c).1, (cA a c).2.2, (cB a' c').1, (cB a' c').2.2] at h0 h2
    have hc : c = 1 := by linarith
    have ha' : a' = 1 := by linarith
    rw [h0, hc, ha', ← h2]; simp
  have hAC : ∀ (a c : ℝ) (i : Fin m) (b : ℝ), a + c = 1 → b ≤ 1 →
      Φ (a • e (R (Fin.last m)) + c • e q) = Φ (pt R i b) →
      a • e (R (Fin.last m)) + c • e q = pt R i b := by
    intro a c i b hac hb1 h
    rw [imA, hpt] at h
    have h1 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 1) h
    have h2 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 2) h
    simp only [(cA a c).2.1, (cA a c).2.2, (cC _).2.1, (cC _).2.2] at h1 h2
    have hw : ((i : ℝ) + b) / m = 1 := by linarith
    rw [div_eq_one_iff_eq hm'] at hw
    rw [pt_end1 R i b hb1 hw, h1, (by linarith : a = 1)]; simp
  have hBC : ∀ (a c : ℝ) (i : Fin m) (b : ℝ), a + c = 1 → 0 ≤ b →
      Φ (a • e q + c • e (R 0)) = Φ (pt R i b) →
      a • e q + c • e (R 0) = pt R i b := by
    intro a c i b hac hb0 h
    rw [imB, hpt] at h
    have h0 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 0) h
    have h1 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 1) h
    simp only [(cB a c).1, (cB a c).2.1, (cC _).1, (cC _).2.1] at h0 h1
    have hw : (i : ℝ) + b = 0 := by
      have := h0.symm
      rwa [div_eq_zero_iff, or_iff_left hm'] at this
    rw [pt_end0 R i b hb0 hw, h1, (by linarith : c = 1)]; simp
  refine plEquiv_of_linear K' _ (faces_finite_of_subset_basis K' ?_)
    (finite_faces_stdSimplexBoundary (1 + 1)) Φ ?_ ?_ ?_
  · intro s hs x hx
    obtain ⟨-, hi | hi | ⟨i, hi⟩⟩ := (hK' s).1 hs <;>
      rcases hi x hx with rfl | rfl <;> exact ⟨_, rfl⟩
  · intro x hx x' hx' h
    rcases (hspace x).1 hx with ⟨a, c, ha, hc, hac, rfl⟩ | ⟨a, c, ha, hc, hac, rfl⟩ |
      ⟨i, b, hb, hb1, rfl⟩ <;>
    rcases (hspace x').1 hx' with ⟨a', c', ha', hc', hac', rfl⟩ | ⟨a', c', ha', hc', hac', rfl⟩ |
      ⟨i', b', hb', hb1', rfl⟩
    · rw [imA, imA] at h
      have h0 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 0) h
      have h1 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 1) h
      simp only [(cA _ _).1, (cA _ _).2.1] at h0 h1
      rw [h0, h1]
    · exact hAB a c a' c' hac hac' h
    · exact hAC a c i' b' hac hb1' h
    · exact (hAB a' c' a c hac' hac h.symm).symm
    · rw [imB, imB] at h
      have h1 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 1) h
      have h2 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 2) h
      simp only [(cB _ _).2.2, (cB _ _).2.1] at h1 h2
      rw [h1, h2]
    · exact hBC a c i' b' hac hb' h
    · exact (hAC a' c' i b hac' hb1 h.symm).symm
    · exact (hBC a' c' i b hac' hb h.symm).symm
    · rw [hpt, hpt] at h
      have h0 := congrArg (fun y : Fin (2 + 1) →₀ ℝ => y 0) h
      simp only [(cC _).1] at h0
      refine core_inj R i i' b b' hb hb1 hb' hb1' ?_
      field_simp at h0
      exact h0
  · ext y
    rw [mem_stdSimplexBoundary_two]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (hspace x).1 hx with ⟨a, c, ha, hc, hac, rfl⟩ | ⟨a, c, ha, hc, hac, rfl⟩ |
        ⟨i, b, hb, hb1, rfl⟩
      · rw [imA]
        refine ⟨fun k => ?_, ?_, 2, (cA a c).2.2⟩
        · fin_cases k
          · show 0 ≤ (a • B + c • C) 0
            rw [(cA a c).1]; exact ha
          · show 0 ≤ (a • B + c • C) 1
            rw [(cA a c).2.1]; exact hc
          · show 0 ≤ (a • B + c • C) 2
            rw [(cA a c).2.2]
        · rw [Fin.sum_univ_three, (cA a c).1, (cA a c).2.1, (cA a c).2.2]; linarith
      · rw [imB]
        refine ⟨fun k => ?_, ?_, 0, (cB a c).1⟩
        · fin_cases k
          · show 0 ≤ (a • C + c • A) 0
            rw [(cB a c).1]
          · show 0 ≤ (a • C + c • A) 1
            rw [(cB a c).2.1]; exact ha
          · show 0 ≤ (a • C + c • A) 2
            rw [(cB a c).2.2]; exact hc
        · rw [Fin.sum_univ_three, (cB a c).1, (cB a c).2.1, (cB a c).2.2]; linarith
      · rw [hpt]
        have hc0 : 0 ≤ ((i : ℝ) + b) / m := div_nonneg (by positivity) hmpos.le
        have hc1 : ((i : ℝ) + b) / m ≤ 1 := by
          rw [div_le_one hmpos]; linarith [hile i]
        refine ⟨fun k => ?_, ?_, 1, (cC _).2.1⟩
        · fin_cases k
          · show 0 ≤ ((1 - ((i : ℝ) + b) / m) • A + (((i : ℝ) + b) / m) • B) 0
            rw [(cC _).1]; exact hc0
          · show 0 ≤ ((1 - ((i : ℝ) + b) / m) • A + (((i : ℝ) + b) / m) • B) 1
            rw [(cC _).2.1]
          · show 0 ≤ ((1 - ((i : ℝ) + b) / m) • A + (((i : ℝ) + b) / m) • B) 2
            rw [(cC _).2.2]; linarith
        · rw [Fin.sum_univ_three, (cC _).1, (cC _).2.1, (cC _).2.2]; ring
    · rintro ⟨h0, h1, k, hk⟩
      rw [Fin.sum_univ_three] at h1
      fin_cases k
      · replace hk : y 0 = 0 := hk
        refine ⟨y 1 • e q + y 2 • e (R 0), (hspace _).2 (Or.inr (Or.inl
          ⟨y 1, y 2, h0 1, h0 2, by linarith, rfl⟩)), ?_⟩
        rw [imB]
        ext j
        fin_cases j
        · show (y 1 • C + y 2 • A) 0 = y 0
          rw [(cB _ _).1, hk]
        · show (y 1 • C + y 2 • A) 1 = y 1
          rw [(cB _ _).2.1]
        · show (y 1 • C + y 2 • A) 2 = y 2
          rw [(cB _ _).2.2]
      · replace hk : y 1 = 0 := hk
        obtain ⟨i, b, hb, hb1, hib⟩ := core_surj hm (m * y 0) (mul_nonneg hmpos.le (h0 0))
          (by nlinarith [h0 0, h0 2])
        refine ⟨pt R i b, (hspace _).2 (Or.inr (Or.inr ⟨i, b, hb, hb1, rfl⟩)), ?_⟩
        rw [hpt, hib]
        have : (m : ℝ) * y 0 / m = y 0 := by field_simp
        rw [this]
        ext j
        fin_cases j
        · show ((1 - y 0) • A + y 0 • B) 0 = y 0
          rw [(cC _).1]
        · show ((1 - y 0) • A + y 0 • B) 1 = y 1
          rw [(cC _).2.1, hk]
        · show ((1 - y 0) • A + y 0 • B) 2 = y 2
          rw [(cC _).2.2]; linarith
      · replace hk : y 2 = 0 := hk
        refine ⟨y 0 • e (R (Fin.last m)) + y 1 • e q, (hspace _).2 (Or.inl
          ⟨y 0, y 1, h0 0, h0 1, by linarith, rfl⟩), ?_⟩
        rw [imA]
        ext j
        fin_cases j
        · show (y 0 • B + y 1 • C) 0 = y 0
          rw [(cA _ _).1]
        · show (y 0 • B + y 1 • C) 1 = y 1
          rw [(cA _ _).2.1]
        · show (y 0 • B + y 1 • C) 2 = y 2
          rw [(cA _ _).2.2, hk]
  · intro s hs
    obtain ⟨-, hi | hi | ⟨i, hi⟩⟩ := (hK' s).1 hs
    · refine ⟨(LinearMap.smulRight (Finsupp.lapply (R := ℝ) (M := ℝ) (0 : Fin (2 + 1)))
          (e (R (Fin.last m))) +
        LinearMap.smulRight (Finsupp.lapply (R := ℝ) (M := ℝ) (1 : Fin (2 + 1))) (e q)).toAffineMap,
        fun x hx => ?_⟩
      rcases hi x hx with rfl | rfl
      · rw [hΦ1]; simp [B]
      · rw [hΦq]; simp [C]
    · refine ⟨(LinearMap.smulRight (Finsupp.lapply (R := ℝ) (M := ℝ) (1 : Fin (2 + 1))) (e q) +
        LinearMap.smulRight (Finsupp.lapply (R := ℝ) (M := ℝ) (2 : Fin (2 + 1)))
          (e (R 0))).toAffineMap, fun x hx => ?_⟩
      rcases hi x hx with rfl | rfl
      · rw [hΦq]; simp [C]
      · rw [hΦ0]; simp [A]
    · refine ⟨locInv ((m : ℝ) • Finsupp.lapply 0) i (e (R i.castSucc)) (e (R i.succ)),
        fun x hx => ?_⟩
      rw [locInv_apply]
      rcases hi x hx with rfl | rfl
      · rw [hΦ]
        have : ((m : ℝ) • Finsupp.lapply (R := ℝ) (M := ℝ) (0 : Fin (2 + 1)))
            (qq m A B (i.castSucc : Fin (m + 1))) = i := by
          simp only [LinearMap.smul_apply, Finsupp.lapply_apply, qq, (cC _).1, Fin.val_castSucc,
            smul_eq_mul]
          field_simp
        rw [this]
        module
      · rw [hΦ]
        have : ((m : ℝ) • Finsupp.lapply (R := ℝ) (M := ℝ) (0 : Fin (2 + 1)))
            (qq m A B (i.succ : Fin (m + 1))) = (i : ℝ) + 1 := by
          simp only [LinearMap.smul_apply, Finsupp.lapply_apply, qq, (cC _).1, Fin.val_succ,
            smul_eq_mul, Nat.cast_add, Nat.cast_one]
          field_simp
        rw [this]
        module

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem pm_iff {N : ℕ} {a b c d : Fin N} (h : pm a b c d) (x : E N) :
    (x = e a ∨ x = e b) ↔ (x = e c ∨ x = e d) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact or_comm

def LAll {α : Type*} (l : List α) (p : α → Prop) : Prop := ∀ x ∈ l, p x

def LEx {α : Type*} (l : List α) (p : α → Prop) : Prop := ∃ x ∈ l, p x

instance {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] : Decidable (LAll l p) :=
  inferInstanceAs (Decidable (∀ x ∈ l, p x))

instance {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] : Decidable (LEx l p) :=
  inferInstanceAs (Decidable (∃ x ∈ l, p x))

def IsPathLink {N m : ℕ} (T : List (Fin 3 → Fin N)) (v : Fin N) (R : Fin (m + 1) → Fin N) : Prop :=
  LAll T (fun t => ∀ j : Fin 3, t j = v →
    ∃ i : Fin m, pm (t (j + 1)) (t (j + 2)) (R i.castSucc) (R i.succ)) ∧
  (∀ i : Fin m, LEx T fun t => ∃ j : Fin 3, t j = v ∧
    pm (t (j + 1)) (t (j + 2)) (R i.castSucc) (R i.succ))

instance {N m : ℕ} (T : List (Fin 3 → Fin N)) (v : Fin N) (R : Fin (m + 1) → Fin N) :
    Decidable (IsPathLink T v R) := by
  unfold IsPathLink; infer_instance

def IsCycleLink {N m : ℕ} (T : List (Fin 3 → Fin N)) (v : Fin N) (R : Fin (m + 1) → Fin N)
    (q : Fin N) : Prop :=
  LAll T (fun t => ∀ j : Fin 3, t j = v →
    (pm (t (j + 1)) (t (j + 2)) (R (Fin.last m)) q ∨ pm (t (j + 1)) (t (j + 2)) q (R 0) ∨
      ∃ i : Fin m, pm (t (j + 1)) (t (j + 2)) (R i.castSucc) (R i.succ))) ∧
  (LEx T fun t => ∃ j : Fin 3, t j = v ∧ pm (t (j + 1)) (t (j + 2)) (R (Fin.last m)) q) ∧
  (LEx T fun t => ∃ j : Fin 3, t j = v ∧ pm (t (j + 1)) (t (j + 2)) q (R 0)) ∧
  (∀ i : Fin m, LEx T fun t => ∃ j : Fin 3, t j = v ∧
    pm (t (j + 1)) (t (j + 2)) (R i.castSucc) (R i.succ))

instance {N m : ℕ} (T : List (Fin 3 → Fin N)) (v : Fin N) (R : Fin (m + 1) → Fin N) (q : Fin N) :
    Decidable (IsCycleLink T v R q) := by
  unfold IsCycleLink; infer_instance

theorem link_ball {N m : ℕ} [DecidableEq (E N)] (T : List (Fin 3 → Fin N))
    (hinj : ∀ t ∈ T, Function.Injective t) (v : Fin N) (hm : 0 < m) (R : Fin (m + 1) → Fin N)
    (hR : Function.Injective R) (h : IsPathLink T v R) :
    ((triComplex T).link {e v}).IsCombinatorialBall 1 := by
  refine ball_of_path hm R hR _ fun s => ?_
  rw [link_faces T hinj v]
  constructor
  · rintro ⟨hne, t, ht, j, hj, hs⟩
    obtain ⟨i, hpm⟩ := h.1 t ht j hj
    exact ⟨hne, i, fun x hx => (pm_iff hpm x).1 (hs x hx)⟩
  · rintro ⟨hne, i, hs⟩
    obtain ⟨t, ht, j, hj, hpm⟩ := h.2 i
    exact ⟨hne, t, ht, j, hj, fun x hx => (pm_iff hpm x).2 (hs x hx)⟩

theorem link_sphere {N m : ℕ} [DecidableEq (E N)] (T : List (Fin 3 → Fin N))
    (hinj : ∀ t ∈ T, Function.Injective t) (v : Fin N) (hm : 0 < m) (R : Fin (m + 1) → Fin N)
    (q : Fin N) (hR : Function.Injective R) (hq : ∀ i, R i ≠ q) (h : IsCycleLink T v R q) :
    ((triComplex T).link {e v}).IsCombinatorialSphere 1 := by
  refine sphere_of_cycle hm R q hR hq _ fun s => ?_
  rw [link_faces T hinj v]
  constructor
  · rintro ⟨hne, t, ht, j, hj, hs⟩
    refine ⟨hne, ?_⟩
    rcases h.1 t ht j hj with hpm | hpm | ⟨i, hpm⟩
    · exact Or.inl fun x hx => (pm_iff hpm x).1 (hs x hx)
    · exact Or.inr (Or.inl fun x hx => (pm_iff hpm x).1 (hs x hx))
    · exact Or.inr (Or.inr ⟨i, fun x hx => (pm_iff hpm x).1 (hs x hx)⟩)
  · rintro ⟨hne, hs | hs | ⟨i, hs⟩⟩
    · obtain ⟨t, ht, j, hj, hpm⟩ := h.2.1
      exact ⟨hne, t, ht, j, hj, fun x hx => (pm_iff hpm x).2 (hs x hx)⟩
    · obtain ⟨t, ht, j, hj, hpm⟩ := h.2.2.1
      exact ⟨hne, t, ht, j, hj, fun x hx => (pm_iff hpm x).2 (hs x hx)⟩
    · obtain ⟨t, ht, j, hj, hpm⟩ := h.2.2.2 i
      exact ⟨hne, t, ht, j, hj, fun x hx => (pm_iff hpm x).2 (hs x hx)⟩

theorem isCMWB {N : ℕ} [DecidableEq (E N)] (T : List (Fin 3 → Fin N))
    (h : ∀ v : Fin N, (LEx T fun t => ∃ j, t j = v) →
      ((triComplex T).link {e v}).IsCombinatorialSphere 1 ∨
        ((triComplex T).link {e v}).IsCombinatorialBall 1) :
    (triComplex T).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨triComplex_finite T, fun x hx => ?_⟩
  obtain ⟨-, t, ht, hs⟩ := hx
  obtain ⟨j, rfl⟩ := hs x (Finset.mem_singleton_self x)
  exact h (t j) ⟨t, ht, j, rfl⟩

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

def QO {N : ℕ} (T : List (Fin 3 → Fin N)) (f : Fin (2 + 1) → E N) (ε : ℤˣ) : Prop :=
  ∃ t ∈ T, ∃ σ : Equiv.Perm (Fin (2 + 1)), Equiv.Perm.sign σ = ε ∧ f = e ∘ t ∘ σ

open Classical in
noncomputable def oFun {N : ℕ} (T : List (Fin 3 → Fin N)) (f : Fin (2 + 1) → E N) : ℤ :=
  if QO T f 1 then 1 else if QO T f (-1) then -1 else 0

structure OData {N : ℕ} (T : List (Fin 3 → Fin N)) : Prop where
  inj : ∀ t ∈ T, Function.Injective t
  uniq : ∀ t ∈ T, ∀ t' ∈ T, (∀ i, ∃ j, t i = t' j) → t = t'
  coh : ∀ t ∈ T, ∀ t' ∈ T, ∀ i j : Fin 3, t i = t' j → t (i + 1) = t' (j + 1) → t = t'
  cert : ∃ U V, PLIntersection.IsCrossingTable (T.map fun t => Finset.univ.image t)
    (PLIntersection.listSign T) U V

def ODataD {N : ℕ} (T : List (Fin 3 → Fin N)) : Prop :=
  LAll T (fun t => Function.Injective t) ∧
  LAll T (fun t => LAll T fun t' => (∀ i, ∃ j, t i = t' j) → t = t') ∧
  LAll T (fun t => LAll T fun t' => ∀ i j : Fin 3, t i = t' j → t (i + 1) = t' (j + 1) → t = t')

instance {N : ℕ} (T : List (Fin 3 → Fin N)) : Decidable (ODataD T) := by
  unfold ODataD; infer_instance

theorem OData.of_decide {N : ℕ} {T : List (Fin 3 → Fin N)} (h : ODataD T)
    {U V : List (ℕ × ℕ × ℕ × ℤ)}
    (hc : PLIntersection.IsCrossingTable (T.map fun t => Finset.univ.image t)
      (PLIntersection.listSign T) U V) : OData T :=
  ⟨h.1, h.2.1, h.2.2, U, V, hc⟩

theorem isOrderedFace_iff {N : ℕ} [DecidableEq (E N)] {T : List (Fin 3 → Fin N)} (hT : OData T)
    (f : Fin (2 + 1) → E N) :
    (triComplex T).IsOrderedFace f ↔ ∃ t ∈ T, ∃ σ : Equiv.Perm (Fin (2 + 1)), f = e ∘ t ∘ σ := by
  constructor
  · rintro ⟨hinj, -, t, ht, hs⟩
    have hg : ∀ i, ∃ j, f i = e (t j) := fun i =>
      hs (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    choose g hg using hg
    have hginj : Function.Injective g := fun i i' h => hinj (by rw [hg, hg, h])
    refine ⟨t, ht, Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj), funext fun i => ?_⟩
    rw [hg]; rfl
  · rintro ⟨t, ht, σ, rfl⟩
    refine ⟨e_injective.comp ((hT.inj t ht).comp σ.injective),
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, t, ht, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨σ i, rfl⟩

theorem tri_unique {N : ℕ} {T : List (Fin 3 → Fin N)} (hT : OData T) {t t' : Fin 3 → Fin N}
    (ht : t ∈ T) (ht' : t' ∈ T) {σ σ' : Equiv.Perm (Fin (2 + 1))}
    (h : (e ∘ t ∘ σ : Fin (2 + 1) → E N) = e ∘ t' ∘ σ') : t = t' ∧ σ = σ' := by
  have h1 : ∀ i, t (σ i) = t' (σ' i) := fun i => e_injective (congrFun h i)
  have h2 : t = t' := hT.uniq t ht t' ht' fun i => ⟨σ' (σ.symm i), by
    have := h1 (σ.symm i)
    simpa using this⟩
  subst h2
  exact ⟨rfl, Equiv.ext fun i => hT.inj t ht (h1 i)⟩

theorem oFun_eq {N : ℕ} {T : List (Fin 3 → Fin N)} (hT : OData T) {t : Fin 3 → Fin N}
    (ht : t ∈ T) (σ : Equiv.Perm (Fin (2 + 1))) :
    oFun T (e ∘ t ∘ σ) = (Equiv.Perm.sign σ : ℤ) := by
  unfold oFun
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [if_pos ⟨t, ht, σ, h, rfl⟩, h]; rfl
  · have hn : ¬ QO T (e ∘ t ∘ σ) 1 := by
      rintro ⟨t', ht', σ', hσ', heq⟩
      obtain ⟨-, rfl⟩ := tri_unique hT ht ht' heq
      rw [h] at hσ'
      exact absurd hσ' (by decide)
    rw [if_neg hn, if_pos ⟨t, ht, σ, h, rfl⟩, h]; rfl

theorem perm3_even : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 → σ 2 = σ 1 + 1 := by
  decide +kernel

theorem perm3_odd : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = -1 → σ 1 = σ 2 + 1 := by
  decide +kernel

theorem perm3_ext : ∀ σ σ' : Equiv.Perm (Fin 3), σ 1 = σ' 1 → σ 2 = σ' 2 → σ = σ' := by
  decide +kernel

noncomputable def triOrientation {N : ℕ} [DecidableEq (E N)] (T : List (Fin 3 → Fin N))
    (hT : OData T) : (triComplex T).Orientation 2 where
  toFun := oFun T
  toFun_eq_zero f hf := by
    unfold oFun
    rw [if_neg, if_neg]
    · rintro ⟨t, ht, σ, -, rfl⟩
      exact hf ((isOrderedFace_iff hT _).2 ⟨t, ht, σ, rfl⟩)
    · rintro ⟨t, ht, σ, -, rfl⟩
      exact hf ((isOrderedFace_iff hT _).2 ⟨t, ht, σ, rfl⟩)
  toFun_eq_one_or f hf := by
    obtain ⟨t, ht, σ, rfl⟩ := (isOrderedFace_iff hT f).1 hf
    rw [oFun_eq hT ht]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  toFun_comp_perm f ρ := by
    by_cases hf : (triComplex T).IsOrderedFace f
    · obtain ⟨t, ht, σ, rfl⟩ := (isOrderedFace_iff hT f).1 hf
      have : (e ∘ t ∘ σ : Fin (2 + 1) → E N) ∘ ρ = e ∘ t ∘ (σ * ρ : Equiv.Perm (Fin (2 + 1))) := rfl
      rw [this, oFun_eq hT ht, oFun_eq hT ht, Equiv.Perm.sign_mul, Units.val_mul, mul_comm]
    · have hf' : ¬ (triComplex T).IsOrderedFace (f ∘ ρ) := by
        intro h
        obtain ⟨t, ht, σ, hσ⟩ := (isOrderedFace_iff hT _).1 h
        refine hf ((isOrderedFace_iff hT f).2 ⟨t, ht, σ * ρ⁻¹, funext fun i => ?_⟩)
        have := congrFun hσ (ρ⁻¹ i)
        simpa using this
      have h0 : ∀ f : Fin (2 + 1) → E N, ¬ (triComplex T).IsOrderedFace f → oFun T f = 0 := by
        intro f hf
        unfold oFun
        rw [if_neg, if_neg]
        · rintro ⟨t, ht, σ, -, rfl⟩
          exact hf ((isOrderedFace_iff hT _).2 ⟨t, ht, σ, rfl⟩)
        · rintro ⟨t, ht, σ, -, rfl⟩
          exact hf ((isOrderedFace_iff hT _).2 ⟨t, ht, σ, rfl⟩)
      rw [h0 _ hf', h0 _ hf, mul_zero]
  opposite a b g hab _ ha hb := by
    obtain ⟨t, ht, σ, hσ⟩ := (isOrderedFace_iff hT _).1 ha
    obtain ⟨t', ht', σ', hσ'⟩ := (isOrderedFace_iff hT _).1 hb
    rw [hσ, hσ', oFun_eq hT ht, oFun_eq hT ht']
    have ha0 : a = e (t (σ 0)) := congrFun hσ 0
    have hb0 : b = e (t' (σ' 0)) := congrFun hσ' 0
    have h1 : t (σ 1) = t' (σ' 1) := by
      have e1 : g 0 = e (t (σ 1)) := congrFun hσ 1
      have e2 : g 0 = e (t' (σ' 1)) := congrFun hσ' 1
      exact e_injective (e1.symm.trans e2)
    have h2 : t (σ 2) = t' (σ' 2) := by
      have e1 : g 1 = e (t (σ 2)) := congrFun hσ 2
      have e2 : g 1 = e (t' (σ' 2)) := congrFun hσ' 2
      exact e_injective (e1.symm.trans e2)
    have hne : ¬ (t = t' ∧ σ = σ') := by
      rintro ⟨rfl, rfl⟩
      exact hab (ha0.trans hb0.symm)
    have hkey : ∀ i j : Fin 3, t i = t' j → t (i + 1) = t' (j + 1) → σ 1 = σ' 1 → σ 2 = σ' 2 →
        False := by
      intro i j hij hij' e1 e2
      exact hne ⟨hT.coh t ht t' ht' i j hij hij', perm3_ext σ σ' e1 e2⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with hs' | hs'
    · exfalso
      have f1 := perm3_even σ hs
      have f2 := perm3_even σ' hs'
      have htt : t = t' := hT.coh t ht t' ht' (σ 1) (σ' 1) h1 (by rw [← f1, ← f2]; exact h2)
      subst htt
      exact hne ⟨rfl, perm3_ext σ σ' (hT.inj t ht h1) (hT.inj t ht h2)⟩
    · rw [hs, hs']; rfl
    · rw [hs, hs']; rfl
    · exfalso
      have f1 := perm3_odd σ hs
      have f2 := perm3_odd σ' hs'
      have htt : t = t' := hT.coh t ht t' ht' (σ 2) (σ' 2) h2 (by rw [← f1, ← f2]; exact h1)
      subst htt
      exact hne ⟨rfl, perm3_ext σ σ' (hT.inj t ht h1) (hT.inj t ht h2)⟩

theorem triOrientation_toFun {N : ℕ} [DecidableEq (E N)] (T : List (Fin 3 → Fin N))
    (hT : OData T) : (triOrientation T hT).toFun = oFun T := rfl

theorem oFun_eq_one_iff {N : ℕ} {T : List (Fin 3 → Fin N)} (f : Fin (2 + 1) → E N) :
    oFun T f = 1 ↔ QO T f 1 := by
  unfold oFun
  constructor
  · intro h
    by_contra hn
    rw [if_neg hn] at h
    split_ifs at h
    omega
  · intro h
    rw [if_pos h]

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by revert k; decide

noncomputable def Lam {N : ℕ} (c : Fin 3 → Fin N) : (Fin (2 + 1) →₀ ℝ) →ₗ[ℝ] E N :=
  Finsupp.linearCombination ℝ (e ∘ c)

theorem Lam_single {N : ℕ} (c : Fin 3 → Fin N) (j : Fin (2 + 1)) :
    Lam c (Finsupp.single j 1) = e (c j) := by
  simp [Lam]

theorem Lam_apply {N : ℕ} (c : Fin 3 → Fin N) (y : Fin (2 + 1) →₀ ℝ) :
    Lam c y = y 0 • e (c 0) + y 1 • e (c 1) + y 2 • e (c 2) := by
  simp [Lam, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_three]

theorem Lam_coord {N : ℕ} (c : Fin 3 → Fin N) (hc : Function.Injective c) (y : Fin (2 + 1) →₀ ℝ)
    (j : Fin 3) : (Lam c y) (c j) = y j := by
  have h01 : c 0 ≠ c 1 := fun h => absurd (hc h) (by decide)
  have h02 : c 0 ≠ c 2 := fun h => absurd (hc h) (by decide)
  have h12 : c 1 ≠ c 2 := fun h => absurd (hc h) (by decide)
  rw [Lam_apply]
  fin_cases j <;> simp [e_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm]

theorem Lam_coord_not {N : ℕ} (c : Fin 3 → Fin N) (y : Fin (2 + 1) →₀ ℝ) (n : Fin N)
    (hn : ∀ j, c j ≠ n) : (Lam c y) n = 0 := by
  rw [Lam_apply]
  simp [e_apply, (hn 0).symm, (hn 1).symm, (hn 2).symm]

theorem Lam_injective {N : ℕ} (c : Fin 3 → Fin N) (hc : Function.Injective c) :
    Function.Injective (Lam c) := by
  intro y y' h
  ext j
  rw [← Lam_coord c hc y j, ← Lam_coord c hc y' j, h]

theorem Lam_image_segment {N : ℕ} (c : Fin 3 → Fin N) (j : Fin (2 + 1)) :
    Lam c '' segment ℝ (Finsupp.single j (1 : ℝ)) (Finsupp.single (j + 1) 1) =
      segment ℝ (e (c j)) (e (c (j + 1))) := by
  have := image_segment ℝ (Lam c).toAffineMap (Finsupp.single j (1 : ℝ)) (Finsupp.single (j + 1) 1)
  simpa only [LinearMap.coe_toAffineMap, Lam_single] using this

structure BData {N : ℕ} {ι : Type} (T : List (Fin 3 → Fin N)) (c : ι → Fin 3 → Fin N) : Prop where
  cinj : ∀ i, Function.Injective (c i)
  cdisj : ∀ i i', i ≠ i' → ∀ j j', c i j ≠ c i' j'
  bdry1 : ∀ t ∈ T, ∀ k : Fin 3,
    (∀ t' ∈ T, (∃ k', t' k' = t k) → (∃ k', t' k' = t (k + 1)) → t' = t) →
      ∃ i j, pm (t k) (t (k + 1)) (c i j) (c i (j + 1))
  bdry2 : ∀ i j, ∃ t ∈ T, ∃ k, t k = c i j ∧ t (k + 1) = c i (j + 1) ∧
    ∀ t' ∈ T, (∃ k', t' k' = c i j) → (∃ k', t' k' = c i (j + 1)) → t' = t

def BDataD {N : ℕ} {ι : Type} (T : List (Fin 3 → Fin N)) (c : ι → Fin 3 → Fin N) : Prop :=
  (∀ i, Function.Injective (c i)) ∧
  (∀ i i', i ≠ i' → ∀ j j', c i j ≠ c i' j') ∧
  LAll T (fun t => ∀ k : Fin 3,
    (LAll T fun t' => (∃ k', t' k' = t k) → (∃ k', t' k' = t (k + 1)) → t' = t) →
      ∃ i j, pm (t k) (t (k + 1)) (c i j) (c i (j + 1))) ∧
  (∀ i j, LEx T fun t => ∃ k, t k = c i j ∧ t (k + 1) = c i (j + 1) ∧
    LAll T fun t' => (∃ k', t' k' = c i j) → (∃ k', t' k' = c i (j + 1)) → t' = t)

instance {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (T : List (Fin 3 → Fin N))
    (c : ι → Fin 3 → Fin N) : Decidable (BDataD T c) := by
  unfold BDataD; infer_instance

theorem BData.of_decide {N : ℕ} {ι : Type} {T : List (Fin 3 → Fin N)} {c : ι → Fin 3 → Fin N}
    (h : BDataD T c) : BData T c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem segment_subset_tri {N : ℕ} {T : List (Fin 3 → Fin N)} {t : Fin 3 → Fin N} (ht : t ∈ T)
    (k k' : Fin 3) : segment ℝ (e (t k)) (e (t k')) ⊆ (triComplex T).space := by
  intro x hx
  rw [mem_triSpace]
  exact ⟨t, ht, segment_subset_convexHull (Set.mem_range_self k) (Set.mem_range_self k') hx⟩

theorem Lam_mem_space {N : ℕ} {ι : Type} {T : List (Fin 3 → Fin N)} {c : ι → Fin 3 → Fin N}
    (hB : BData T c) (i : ι) {y : Fin (2 + 1) →₀ ℝ} (hy : y ∈ (stdSimplexBoundary 2).space) :
    Lam (c i) y ∈ (triComplex T).space := by
  obtain ⟨j, hj⟩ := (mem_stdSimplexBoundary_two_iff_segment y).1 hy
  obtain ⟨t, ht, k, hk, hk', -⟩ := hB.bdry2 i j
  have := Set.mem_image_of_mem (Lam (c i)) hj
  rw [Lam_image_segment, ← hk, ← hk'] at this
  exact segment_subset_tri ht _ _ this

theorem card_tri {N : ℕ} [DecidableEq (E N)] {t : Fin 3 → Fin N} (ht : Function.Injective t) :
    (Finset.univ.image (e ∘ t)).card = 3 := by
  rw [Finset.card_image_of_injective _ (e_injective.comp ht), Finset.card_univ, Fintype.card_fin]

theorem face_card_three {N : ℕ} [DecidableEq (E N)] {T : List (Fin 3 → Fin N)}
    {w : Finset (E N)} (hw : w ∈ (triComplex T).faces) (hc : w.card = 2 + 1) :
    ∃ t ∈ T, w = Finset.univ.image (e ∘ t) := by
  obtain ⟨-, t, ht, hs⟩ := hw
  refine ⟨t, ht, Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_⟩
  · obtain ⟨j, rfl⟩ := hs x hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · rw [hc]
    exact Finset.card_image_le.trans (by simp)

theorem circle_edge_mem_boundary {N : ℕ} {ι : Type} [DecidableEq (E N)]
    {T : List (Fin 3 → Fin N)} {c : ι → Fin 3 → Fin N} (hT : OData T) (hB : BData T c) (i : ι)
    (j : Fin 3) :
    ({e (c i j), e (c i (j + 1))} : Finset (E N)) ∈ ((triComplex T).boundary 2).faces := by
  obtain ⟨t, ht, k, hk, hk', huniq⟩ := hB.bdry2 i j
  have hface : ({e (c i j), e (c i (j + 1))} : Finset (E N)) ∈ (triComplex T).faces := by
    refine ⟨⟨_, Finset.mem_insert_self _ _⟩, t, ht, fun x hx => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨k, by rw [hk]⟩
    · exact ⟨k + 1, by rw [hk']⟩
  refine ⟨hface, _, hface, subset_rfl, ?_, Finset.univ.image (e ∘ t), ⟨tri_mem_faces T ht, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_pair]
    intro h
    exact fin3_add_one_ne j (hB.cinj i (e_injective h)).symm
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [← hk]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    · rw [← hk']; exact Finset.mem_image_of_mem _ (Finset.mem_univ (k + 1))
  · exact card_tri (hT.inj t ht)
  · rintro w ⟨hw, huw, hwc⟩
    obtain ⟨t', ht', rfl⟩ := face_card_three hw hwc
    have h1 : ∃ k', t' k' = c i j := by
      obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 (huw (Finset.mem_insert_self _ _))
      exact ⟨k', e_injective hk'⟩
    have h2 : ∃ k', t' k' = c i (j + 1) := by
      obtain ⟨k', -, hk'⟩ := Finset.mem_image.1
        (huw (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      exact ⟨k', e_injective hk'⟩
    rw [huniq t' ht' h1 h2]

theorem boundary_space {N : ℕ} {ι : Type} [DecidableEq (E N)] {T : List (Fin 3 → Fin N)}
    {c : ι → Fin 3 → Fin N} (hT : OData T) (hB : BData T c) (x : E N) :
    x ∈ ((triComplex T).boundary 2).space ↔
      ∃ i j, x ∈ segment ℝ (e (c i j)) (e (c i (j + 1))) := by
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, u, hu, hsu, hcard, w, ⟨hw, huw, hwc⟩, hwuniq⟩, hx⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
    obtain ⟨-, t, ht, hs⟩ := id hu
    obtain ⟨k, rfl⟩ := hs a (Finset.mem_insert_self _ _)
    obtain ⟨k', rfl⟩ := hs _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have key : ∀ k : Fin 3, s ⊆ {e (t k), e (t (k + 1))} →
        ({e (t k), e (t (k + 1))} : Finset (E N)) ⊆ w →
        (∀ y, (fun w => w ∈ (triComplex T).faces ∧
          ({e (t k), e (t (k + 1))} : Finset (E N)) ⊆ w ∧ w.card = 2 + 1) y → y = w) →
        ∃ i j, x ∈ segment ℝ (e (c i j)) (e (c i (j + 1))) := by
      intro k hsu huw hwuniq
      have hw0 : Finset.univ.image (e ∘ t) = w := hwuniq _ ⟨tri_mem_faces T ht, fun y hy => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ (k + 1)), card_tri (hT.inj t ht)⟩
      obtain ⟨i, j, hpm⟩ := hB.bdry1 t ht k (by
        rintro t' ht' ⟨k1, hk1⟩ ⟨k2, hk2⟩
        have hw' : Finset.univ.image (e ∘ t') = w := hwuniq _ ⟨tri_mem_faces T ht', fun y hy => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · rw [← hk1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k1)
          · rw [← hk2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k2),
          card_tri (hT.inj t' ht')⟩
        refine hT.uniq t' ht' t ht fun i => ?_
        have : e (t' i) ∈ Finset.univ.image (e ∘ t) := by
          rw [hw0, ← hw']; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
        exact ⟨j, (e_injective hj).symm⟩)
      have hx' : x ∈ segment ℝ (e (t k)) (e (t (k + 1))) := by
        have := convexHull_mono (Finset.coe_subset.2 hsu) hx
        rwa [Finset.coe_pair, convexHull_pair] at this
      refine ⟨i, j, ?_⟩
      rcases hpm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · rw [segment_symm, ← h1, ← h2]; exact hx'
    have hkk : k' ≠ k := fun h => hab (by rw [h])
    rcases fin3_cases k k' with rfl | rfl | rfl
    · exact absurd rfl hkk
    · exact key k hsu huw hwuniq
    · have h3 : k + 2 + 1 = k := fin3_add_two_add_one k
      have hpc : ({e (t k), e (t (k + 2))} : Finset (E N)) = {e (t (k + 2)), e (t (k + 2 + 1))} := by
        rw [h3, Finset.pair_comm]
      rw [hpc] at hsu huw hwuniq
      exact key (k + 2) hsu huw hwuniq
  · rintro ⟨i, j, hx⟩
    refine ⟨_, circle_edge_mem_boundary hT hB i j, ?_⟩
    rwa [Finset.coe_pair, convexHull_pair]

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

noncomputable def vtx (j : Fin (2 + 1)) : stdPLCircle :=
  ⟨Finsupp.single j 1, (mem_stdSimplexBoundary_two_iff_segment _).2 ⟨j, left_mem_segment ℝ _ _⟩⟩

theorem rot_perm : ∀ k : Fin 3, ∃ σ : Equiv.Perm (Fin 3),
    Equiv.Perm.sign σ = 1 ∧ σ 0 = k + 2 ∧ σ 1 = k ∧ σ 2 = k + 1 := by
  decide +kernel

theorem sum_eq_one_of_mem_circle {y : Fin (2 + 1) →₀ ℝ} (hy : y ∈ (stdSimplexBoundary 2).space) :
    y 0 + y 1 + y 2 = 1 := by
  have := ((mem_stdSimplexBoundary_two y).1 hy).2.1
  rwa [Fin.sum_univ_three] at this

open Classical in
noncomputable def mkSurface {N : ℕ} {ι : Type} (T : List (Fin 3 → Fin N))
    (c : ι → Fin 3 → Fin N) (hT : OData T) (hB : BData T c)
    (hM : ∀ [DecidableEq (E N)], (triComplex T).IsCombinatorialManifoldWithBoundary 2) :
    ExtendedSurface where
  carrier := (triComplex T).space
  pl :=
    { N := N
      complex := triComplex T
      isCombinatorialManifoldWithBoundary := hM
      homeo := Homeomorph.refl _ }
  orientation := triOrientation T hT
  boundaryIndex := ι
  param i y := ⟨Lam (c i) y, Lam_mem_space hB i y.2⟩
  param_injective i := fun y y' h =>
    Subtype.ext (Lam_injective (c i) (hB.cinj i) (congrArg Subtype.val h))
  param_isPLMap i := ⟨finite_faces_stdSimplexBoundary 2, stdSimplexBoundary 2,
    finite_faces_stdSimplexBoundary 2, rfl, fun _ _ => ⟨(Lam (c i)).toAffineMap, fun _ _ => rfl⟩⟩
  param_disjoint := by
    intro i i' hne
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    have h' : Lam (c i') y'.1 = Lam (c i) y.1 := congrArg Subtype.val h
    have hz : ∀ j, y.1 j = 0 := fun j => by
      rw [← Lam_coord (c i) (hB.cinj i) y.1 j, ← h']
      exact Lam_coord_not _ _ _ fun j' => hB.cdisj i' i (Ne.symm hne) j' j
    have := sum_eq_one_of_mem_circle y.2
    rw [hz 0, hz 1, hz 2] at this
    norm_num at this
  iUnion_range_param := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, y, rfl⟩
      refine ⟨_, ?_, rfl⟩
      obtain ⟨j, hj⟩ := (mem_stdSimplexBoundary_two_iff_segment _).1 y.2
      refine (boundary_space hT hB _).2 ⟨i, j, ?_⟩
      rw [← Lam_image_segment]
      exact Set.mem_image_of_mem _ hj
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, j, hj⟩ := (boundary_space hT hB _).1 hx
      rw [← Lam_image_segment] at hj
      obtain ⟨y, hy, hyx⟩ := hj
      exact ⟨i, ⟨y, (mem_stdSimplexBoundary_two_iff_segment y).2 ⟨j, hy⟩⟩, Subtype.ext hyx⟩
  param_orientation i := by
    refine ⟨Finset.univ.image (fun j : Fin (2 + 1) => (vtx j, vtx (j + 1))), fun z => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := (mem_stdSimplexBoundary_two_iff_segment _).1 z.2
      exact ⟨(vtx j, vtx (j + 1)), Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
    · intro xy hxy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxy
      refine ⟨⟨j, 0, 1, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩, ?_⟩
      · simp [vtx]
      · simp [vtx]
      · obtain ⟨t, ht, k, hk, hk', -⟩ := hB.bdry2 i j
        obtain ⟨σ, hσ, h0, h1, h2⟩ := rot_perm k
        refine ⟨e (t (k + 2)), e (c i j), e (c i (j + 1)), ?_,
          circle_edge_mem_boundary hT hB i j, 0, 1, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
        · show oFun T _ = 1
          rw [oFun_eq_one_iff]
          refine ⟨t, ht, σ, hσ, funext fun m => ?_⟩
          fin_cases m
          · show e (t (k + 2)) = e (t (σ 0))
            rw [h0]
          · show e (c i j) = e (t (σ 1))
            rw [h1, hk]
          · show e (c i (j + 1)) = e (t (σ 2))
            rw [h2, hk']
        · show Lam (c i) (Finsupp.single j 1) = _
          rw [Lam_single]; simp
        · show Lam (c i) (Finsupp.single (j + 1) 1) = _
          rw [Lam_single]; simp
  form := 0
  form_isAlt := fun _ => rfl
  form_isPLIntersectionForm := (PLIntersection.isPLIntersectionForm_zero_iff _ _).2
    fun p hp d hd => by
      obtain ⟨U, V, hUV⟩ := hT.cert
      refine PLIntersection.crossing_eq_zero_of_table _ _ ⟨e, e_injective⟩ (fun t ht => ?_)
        (fun s hs => ?_) (fun t ht u w a huw hu hw ha => ?_) hUV hp hd
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
        exact Finset.card_image_le.trans (by simp)
      · obtain ⟨-, t, ht, hst⟩ := hs
        refine ⟨_, List.mem_map_of_mem ht, fun x hx => ?_⟩
        obtain ⟨j, rfl⟩ := hst x hx
        exact Finset.mem_map.2 ⟨t j, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
        exact PLIntersection.orientation_eq_listSign _ _ ⟨e, e_injective⟩
          (fun y hy => (oFun_eq hT hy 1).trans (by simp)) hx huw hu hw ha
  lagrangian := ⊤
  maximal_isotropic := ⟨fun _ _ _ _ => rfl, fun _ _ _ => le_top⟩

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

noncomputable def simpMap {N : ℕ} (φ : Fin N → Fin N) : E N →ₗ[ℝ] E N := linOf (e ∘ φ)

theorem simpMap_e {N : ℕ} (φ : Fin N → Fin N) (i : Fin N) : simpMap φ (e i) = e (φ i) :=
  linOf_e _ _

theorem simpMap_apply {N : ℕ} (φ : Fin N → Fin N) (x : E N) :
    simpMap φ x = ∑ i, x i • e (φ i) := by
  conv_lhs => rw [← sum_coord_smul_e x]
  simp only [map_sum, map_smul, simpMap_e]

theorem simpMap_hull {N : ℕ} (φ : Fin N → Fin N) (t : Fin 3 → Fin N) {x : E N}
    (hx : x ∈ convexHull ℝ (Set.range (e ∘ t))) :
    simpMap φ x ∈ convexHull ℝ (Set.range (e ∘ φ ∘ t)) := by
  have : simpMap φ '' convexHull ℝ (Set.range (e ∘ t)) = convexHull ℝ (Set.range (e ∘ φ ∘ t)) := by
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    congr 2
    funext i
    exact simpMap_e φ (t i)
  rw [← this]
  exact Set.mem_image_of_mem _ hx

def Contig {N : ℕ} (T T' : List (Fin 3 → Fin N)) (φ ψ : Fin N → Fin N) : Prop :=
  LAll T fun t => LEx T' fun t' => ∀ i, (∃ j, φ (t i) = t' j) ∧ (∃ j, ψ (t i) = t' j)

instance {N : ℕ} (T T' : List (Fin 3 → Fin N)) (φ ψ : Fin N → Fin N) :
    Decidable (Contig T T' φ ψ) := by
  unfold Contig; infer_instance

theorem contig_mem {N : ℕ} {T T' : List (Fin 3 → Fin N)} {φ ψ : Fin N → Fin N}
    (h : Contig T T' φ ψ) {x : E N} (hx : x ∈ (triComplex T).space) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    a • simpMap φ x + b • simpMap ψ x ∈ (triComplex T').space := by
  obtain ⟨t, ht, hx⟩ := (mem_triSpace T x).1 hx
  obtain ⟨t', ht', h'⟩ := h t ht
  rw [mem_triSpace]
  refine ⟨t', ht', convex_convexHull ℝ _ (convexHull_mono ?_ (simpMap_hull φ t hx))
    (convexHull_mono ?_ (simpMap_hull ψ t hx)) ha hb hab⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (h' i).1
    exact ⟨j, by simp [hj]⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (h' i).2
    exact ⟨j, by simp [hj]⟩

theorem simp_mem {N : ℕ} {T T' : List (Fin 3 → Fin N)} {φ : Fin N → Fin N}
    (h : Contig T T' φ φ) {x : E N} (hx : x ∈ (triComplex T).space) :
    simpMap φ x ∈ (triComplex T').space := by
  have := contig_mem h hx zero_le_one le_rfl (add_zero 1)
  simpa using this

noncomputable def simpC {N : ℕ} {T T' : List (Fin 3 → Fin N)} {φ : Fin N → Fin N}
    (h : Contig T T' φ φ) : C((triComplex T).space, (triComplex T').space) :=
  ⟨fun x => ⟨simpMap φ x, simp_mem h x.2⟩,
    ((LinearMap.continuous_of_finiteDimensional (simpMap φ)).comp continuous_subtype_val).subtype_mk _⟩

theorem simpC_coe {N : ℕ} {T T' : List (Fin 3 → Fin N)} {φ : Fin N → Fin N}
    (h : Contig T T' φ φ) (x : (triComplex T).space) : (simpC h x : E N) = simpMap φ x := rfl

noncomputable def contigHomotopy {N : ℕ} {T T' : List (Fin 3 → Fin N)} {φ ψ : Fin N → Fin N}
    (hφ : Contig T T' φ φ) (hψ : Contig T T' ψ ψ) (h : Contig T T' φ ψ) :
    (simpC hφ).Homotopy (simpC hψ) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • simpMap φ p.2 + (p.1 : ℝ) • simpMap ψ p.2,
    contig_mem h p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : unitInterval × (triComplex T).space => simpMap φ (p.2 : E N) :=
      (LinearMap.continuous_of_finiteDimensional (simpMap φ)).comp
        (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : unitInterval × (triComplex T).space => simpMap ψ (p.2 : E N) :=
      (LinearMap.continuous_of_finiteDimensional (simpMap ψ)).comp
        (continuous_subtype_val.comp continuous_snd)
    have h3 : Continuous fun p : unitInterval × (triComplex T).space => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
  map_zero_left x := Subtype.ext (by simp [simpC])
  map_one_left x := Subtype.ext (by simp [simpC])

theorem simpMap_id {N : ℕ} (x : E N) : simpMap (id : Fin N → Fin N) x = x := by
  rw [simpMap_apply]; exact sum_coord_smul_e x

theorem simpMap_const {N : ℕ} {T : List (Fin 3 → Fin N)} (v : Fin N) {x : E N}
    (hx : x ∈ (triComplex T).space) : simpMap (fun _ => v) x = e v := by
  rw [simpMap_apply, ← Finset.sum_smul, sum_coord_of_mem hx, one_smul]

theorem realH1_eq_zero_of_chain {N : ℕ} {T : List (Fin 3 → Fin N)} (φ₁ φ₂ φ₃ : Fin N → Fin N)
    (v : Fin N) (h0 : Contig T T id id) (h1 : Contig T T φ₁ φ₁) (h2 : Contig T T φ₂ φ₂)
    (h3 : Contig T T φ₃ φ₃) (h4 : Contig T T (fun _ => v) (fun _ => v))
    (h01 : Contig T T id φ₁) (h12 : Contig T T φ₁ φ₂) (h23 : Contig T T φ₂ φ₃)
    (h34 : Contig T T φ₃ (fun _ => v)) (x₀ : (triComplex T).space)
    (x : realH1 (triComplex T).space) : x = 0 := by
  have H := (((contigHomotopy h0 h1 h01).trans (contigHomotopy h1 h2 h12)).trans
    (contigHomotopy h2 h3 h23)).trans (contigHomotopy h3 h4 h34)
  have e0 : simpC h0 = ContinuousMap.id _ := by
    ext y : 1
    exact Subtype.ext (simpMap_id _)
  have e4 : simpC h4 = ContinuousMap.const _ (simpC h4 x₀) := by
    ext y : 1
    refine Subtype.ext ?_
    show simpMap (fun _ => v) (y : E N) = simpMap (fun _ => v) (x₀ : E N)
    rw [simpMap_const v y.2, simpMap_const v x₀.2]
  exact realH1_eq_zero_of_homotopy_const _ (H.cast e0 e4) x

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem triSpace_append {N : ℕ} (T₁ T₂ : List (Fin 3 → Fin N)) :
    (triComplex (T₁ ++ T₂)).space = (triComplex T₁).space ∪ (triComplex T₂).space := by
  ext x
  simp only [Set.mem_union, mem_triSpace, List.mem_append]
  constructor
  · rintro ⟨t, ht | ht, hx⟩
    · exact Or.inl ⟨t, ht, hx⟩
    · exact Or.inr ⟨t, ht, hx⟩
  · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
    · exact ⟨t, Or.inl ht, hx⟩
    · exact ⟨t, Or.inr ht, hx⟩

def VDisj {N : ℕ} (T₁ T₂ : List (Fin 3 → Fin N)) : Prop :=
  LAll T₁ fun t => LAll T₂ fun t' => ∀ i j, t i ≠ t' j

instance {N : ℕ} (T₁ T₂ : List (Fin 3 → Fin N)) : Decidable (VDisj T₁ T₂) := by
  unfold VDisj; infer_instance

theorem triSpace_disjoint {N : ℕ} {T₁ T₂ : List (Fin 3 → Fin N)} (h : VDisj T₁ T₂) {x : E N}
    (h1 : x ∈ (triComplex T₁).space) (h2 : x ∈ (triComplex T₂).space) : False := by
  obtain ⟨t, ht, -, hsum, hz⟩ := (mem_triSpace_coord T₁ x).1 h1
  obtain ⟨t', ht', -, -, hz'⟩ := (mem_triSpace_coord T₂ x).1 h2
  have : ∀ i, x i = 0 := fun i => by
    by_cases hi : ∀ j, t j ≠ i
    · exact hz i hi
    · push Not at hi
      obtain ⟨j, rfl⟩ := hi
      exact hz' _ fun j' => (h t ht t' ht' j j').symm
  rw [Finset.sum_eq_zero fun i _ => this i] at hsum
  exact zero_ne_one hsum

theorem subset_append_left {N : ℕ} (T₁ T₂ : List (Fin 3 → Fin N)) :
    (triComplex T₁).space ⊆ (triComplex (T₁ ++ T₂)).space := by
  rw [triSpace_append]; exact Set.subset_union_left

theorem subset_append_right {N : ℕ} (T₁ T₂ : List (Fin 3 → Fin N)) :
    (triComplex T₂).space ⊆ (triComplex (T₁ ++ T₂)).space := by
  rw [triSpace_append]; exact Set.subset_union_right

def splitFun {N : ℕ} (T₁ T₂ : List (Fin 3 → Fin N)) :
    (triComplex T₁).space ⊕ (triComplex T₂).space → (triComplex (T₁ ++ T₂)).space :=
  Sum.elim (Set.inclusion (subset_append_left T₁ T₂)) (Set.inclusion (subset_append_right T₁ T₂))

theorem splitFun_bijective {N : ℕ} {T₁ T₂ : List (Fin 3 → Fin N)} (h : VDisj T₁ T₂) :
    Function.Bijective (splitFun T₁ T₂) := by
  constructor
  · rintro (x | x) (y | y) hxy
    · have : (x : E N) = y :=
        congrArg (fun z : (triComplex (T₁ ++ T₂)).space => (z : E N)) hxy
      exact congrArg Sum.inl (Subtype.ext this)
    · exfalso
      have : (x : E N) = y :=
        congrArg (fun z : (triComplex (T₁ ++ T₂)).space => (z : E N)) hxy
      exact triSpace_disjoint h x.2 (this ▸ y.2)
    · exfalso
      have : (x : E N) = y :=
        congrArg (fun z : (triComplex (T₁ ++ T₂)).space => (z : E N)) hxy
      exact triSpace_disjoint h y.2 (this ▸ x.2)
    · have : (x : E N) = y :=
        congrArg (fun z : (triComplex (T₁ ++ T₂)).space => (z : E N)) hxy
      exact congrArg Sum.inr (Subtype.ext this)
  · rintro ⟨z, hz⟩
    have hz' := hz
    rw [triSpace_append] at hz'
    rcases hz' with h1 | h2
    · exact ⟨Sum.inl ⟨z, h1⟩, rfl⟩
    · exact ⟨Sum.inr ⟨z, h2⟩, rfl⟩

theorem splitFun_continuous {N : ℕ} (T₁ T₂ : List (Fin 3 → Fin N)) :
    Continuous (splitFun T₁ T₂) :=
  continuous_sum_dom.2 ⟨continuous_inclusion (subset_append_left T₁ T₂),
    continuous_inclusion (subset_append_right T₁ T₂)⟩

noncomputable def splitHomeo {N : ℕ} {T₁ T₂ : List (Fin 3 → Fin N)} (h : VDisj T₁ T₂) :
    (triComplex (T₁ ++ T₂)).space ≃ₜ (triComplex T₁).space ⊕ (triComplex T₂).space :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (splitFun_bijective h))
    (splitFun_continuous T₁ T₂)).symm

theorem splitHomeo_symm_inl {N : ℕ} {T₁ T₂ : List (Fin 3 → Fin N)} (h : VDisj T₁ T₂)
    (x : (triComplex T₁).space) :
    ((splitHomeo h).symm (Sum.inl x) : E N) = x := rfl

theorem splitHomeo_symm_inr {N : ℕ} {T₁ T₂ : List (Fin 3 → Fin N)} (h : VDisj T₁ T₂)
    (x : (triComplex T₂).space) :
    ((splitHomeo h).symm (Sum.inr x) : E N) = x := rfl

theorem splitHomeo_eq_inl {N : ℕ} {T₁ T₂ : List (Fin 3 → Fin N)} (h : VDisj T₁ T₂)
    (z : (triComplex (T₁ ++ T₂)).space) (x : (triComplex T₁).space) (hzx : (z : E N) = x) :
    splitHomeo h z = Sum.inl x := by
  rw [← Homeomorph.eq_symm_apply]
  exact Subtype.ext hzx

theorem splitHomeo_eq_inr {N : ℕ} {T₁ T₂ : List (Fin 3 → Fin N)} (h : VDisj T₁ T₂)
    (z : (triComplex (T₁ ++ T₂)).space) (x : (triComplex T₂).space) (hzx : (z : E N) = x) :
    splitHomeo h z = Sum.inr x := by
  rw [← Homeomorph.eq_symm_apply]
  exact Subtype.ext hzx

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

structure GData {N : ℕ} (TW TZ : List (Fin 3 → Fin N)) (ca cb : Fin 3 → Fin N)
    (π : Fin N → Fin N) : Prop where
  simp : Contig TW TZ π π
  surj : ∀ t' ∈ TZ, ∃ t ∈ TW, ∀ i, t' i = π (t i)
  fold : ∀ j, π (ca j) = cb (Equiv.swap 1 2 j)
  fix : ∀ v, (∀ j, ca j ≠ v) → π v = v
  cainj : Function.Injective ca
  cbinj : Function.Injective cb
  cdisj : ∀ j j', ca j ≠ cb j'
  hA : ∀ t ∈ TW, ∀ k j, t k = ca j → ∀ k', ∃ j', t k' = ca j'
  hB : ∀ t ∈ TW, ∃ j, ∀ k, t k ≠ cb j

def GDataD {N : ℕ} (TW TZ : List (Fin 3 → Fin N)) (ca cb : Fin 3 → Fin N)
    (π : Fin N → Fin N) : Prop :=
  Contig TW TZ π π ∧
  LAll TZ (fun t' => LEx TW fun t => ∀ i, t' i = π (t i)) ∧
  (∀ j, π (ca j) = cb (Equiv.swap 1 2 j)) ∧
  (∀ v, (∀ j, ca j ≠ v) → π v = v) ∧
  Function.Injective ca ∧ Function.Injective cb ∧ (∀ j j', ca j ≠ cb j') ∧
  LAll TW (fun t => ∀ k j, t k = ca j → ∀ k', ∃ j', t k' = ca j') ∧
  LAll TW (fun t => ∃ j, ∀ k, t k ≠ cb j)

instance {N : ℕ} (TW TZ : List (Fin 3 → Fin N)) (ca cb : Fin 3 → Fin N) (π : Fin N → Fin N) :
    Decidable (GDataD TW TZ ca cb π) := by
  unfold GDataD; infer_instance

theorem GData.of_decide {N : ℕ} {TW TZ : List (Fin 3 → Fin N)} {ca cb : Fin 3 → Fin N}
    {π : Fin N → Fin N} (h : GDataD TW TZ ca cb π) : GData TW TZ ca cb π :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem swap12_0 : Equiv.swap (1 : Fin (2 + 1)) 2 0 = 0 := by decide
theorem swap12_1 : Equiv.swap (1 : Fin (2 + 1)) 2 1 = 2 := by decide
theorem swap12_2 : Equiv.swap (1 : Fin (2 + 1)) 2 2 = 1 := by decide

theorem reflect_coords (u : Fin (2 + 1) →₀ ℝ) :
    stdPLCircle.reflectLinear u 0 = u 0 ∧ stdPLCircle.reflectLinear u 1 = u 2 ∧
      stdPLCircle.reflectLinear u 2 = u 1 := by
  rw [stdPLCircle.reflectLinear_apply]
  simp only [Finsupp.equivMapDomain_apply, Equiv.symm_swap, swap12_0, swap12_1, swap12_2,
    and_self]

section
variable {N : ℕ} {TW TZ : List (Fin 3 → Fin N)} {ca cb : Fin 3 → Fin N} {π : Fin N → Fin N}

theorem simpMap_fix (g : GData TW TZ ca cb π) {x : E N} (hx : ∀ j, x (ca j) = 0) :
    simpMap π x = x := by
  rw [simpMap_apply]
  conv_rhs => rw [← sum_coord_smul_e x]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ∀ j, ca j ≠ i
  · rw [g.fix i hi]
  · push Not at hi
    obtain ⟨j, rfl⟩ := hi
    rw [hx j, zero_smul, zero_smul]

theorem simpMap_Lam_fold (g : GData TW TZ ca cb π) (u : Fin (2 + 1) →₀ ℝ) :
    simpMap π (Lam ca u) = Lam cb (stdPLCircle.reflectLinear u) := by
  obtain ⟨h0, h1, h2⟩ := reflect_coords u
  rw [Lam_apply, Lam_apply, h0, h1, h2]
  simp only [map_add, map_smul, simpMap_e]
  have e0 := g.fold 0
  have e1 := g.fold 1
  have e2 := g.fold 2
  rw [swap12_0] at e0
  rw [swap12_1] at e1
  rw [swap12_2] at e2
  rw [e0, e1, e2]
  abel

theorem simpMap_Lam_cb (g : GData TW TZ ca cb π) (u : Fin (2 + 1) →₀ ℝ) :
    simpMap π (Lam cb u) = Lam cb u := by
  rw [Lam_apply]
  simp only [map_add, map_smul, simpMap_e]
  rw [g.fix _ fun j => g.cdisj j 0, g.fix _ fun j => g.cdisj j 1, g.fix _ fun j => g.cdisj j 2]

theorem sum_coord_Lam (c : Fin 3 → Fin N) (y : Fin (2 + 1) →₀ ℝ) :
    ∑ i, (Lam c y) i = y 0 + y 1 + y 2 := by
  rw [Lam_apply]
  simp [Finset.sum_add_distrib, e_apply]

theorem eq_Lam_of_not_vanish (g : GData TW TZ ca cb π) {x : E N} (hx : x ∈ (triComplex TW).space)
    (hnv : ¬ ∀ j, x (ca j) = 0) :
    ∃ u : Fin (2 + 1) →₀ ℝ, x = Lam ca u ∧ (∀ j, 0 ≤ u j) ∧ u 0 + u 1 + u 2 = 1 := by
  obtain ⟨t, ht, h0, h1, hz⟩ := (mem_triSpace_coord TW x).1 hx
  push Not at hnv
  obtain ⟨j₀, hj₀⟩ := hnv
  have hk : ∃ k, t k = ca j₀ := by
    by_contra hc
    push Not at hc
    exact hj₀ (hz _ hc)
  obtain ⟨k, hk⟩ := hk
  have hsub := g.hA t ht k j₀ hk
  have hvan : ∀ n, (∀ j, ca j ≠ n) → x n = 0 := fun n hn => hz n fun k' hk' => by
    obtain ⟨j', hj'⟩ := hsub k'
    exact hn j' (hj'.symm.trans hk')
  let u : Fin (2 + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm fun j => x (ca j)
  have hu : ∀ j, u j = x (ca j) := fun j => rfl
  have hxu : x = Lam ca u := by
    ext n
    by_cases hn : ∀ j, ca j ≠ n
    · rw [hvan n hn, Lam_coord_not ca u n hn]
    · push Not at hn
      obtain ⟨j, rfl⟩ := hn
      rw [Lam_coord ca g.cainj u j, hu]
  refine ⟨u, hxu, fun j => by rw [hu]; exact h0 _, ?_⟩
  rw [← sum_coord_Lam ca u, ← hxu, h1]

end

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem swap_moved {ι : Type} [DecidableEq ι] (ia ib i : ι) (h : Equiv.swap ia ib i ≠ i) :
    i = ia ∨ i = ib := by
  by_contra hc
  push Not at hc
  exact h (Equiv.swap_apply_of_ne_of_ne hc.1 hc.2)

section
variable {N : ℕ} {ι : Type} {TW TZ : List (Fin 3 → Fin N)} {cW : ι → Fin 3 → Fin N}
  {π : Fin N → Fin N} (hT : OData TW) (hB : BData TW cW)
  (hM : ∀ [DecidableEq (E N)], (triComplex TW).IsCombinatorialManifoldWithBoundary 2)
  [DecidableEq ι] (ia ib : ι) (hab : ia ≠ ib) (g : GData TW TZ (cW ia) (cW ib) π)

include g in
theorem glue_rel_eq_aux (i : ι) (hi : Equiv.swap ia ib i ≠ i) (s : Fin (2 + 1) →₀ ℝ) :
    simpMap π (Lam (cW i) s) =
      simpMap π (Lam (cW (Equiv.swap ia ib i)) (stdPLCircle.reflectLinear s)) := by
  rcases swap_moved ia ib i hi with rfl | rfl
  · rw [Equiv.swap_apply_left, simpMap_Lam_fold g, simpMap_Lam_cb g]
  · rw [Equiv.swap_apply_right, simpMap_Lam_fold g, simpMap_Lam_cb g,
      stdPLCircle.reflectLinear_reflectLinear]

include g in
theorem glue_rel_eq (x y : (triComplex TW).space)
    (h : ExtendedSurface.GluingRel (mkSurface TW cW hT hB hM) (Equiv.swap (α := ι) ia ib) x y) :
    simpC g.simp x = simpC g.simp y := by
  obtain ⟨i, hi, s, t, hst, rfl, rfl⟩ := h
  apply Subtype.ext
  show simpMap π (Lam (cW i) s.1) = simpMap π (Lam (cW (Equiv.swap (α := ι) ia ib i)) t.1)
  rw [hst, ← stdPLCircle.reflectLinear_apply]
  exact glue_rel_eq_aux ia ib g i hi.1 s.1

include hab g in
theorem glue_aux (x y : (triComplex TW).space) (hx : ¬ ∀ j, x.1 (cW ia j) = 0)
    (hy : ∀ j, y.1 (cW ia j) = 0) (h' : simpMap π x.1 = simpMap π y.1) :
    ExtendedSurface.GluingRel (mkSurface TW cW hT hB hM) (Equiv.swap (α := ι) ia ib) x y := by
  obtain ⟨u, hxu, hu0, hu1⟩ := eq_Lam_of_not_vanish g x.2 hx
  rw [simpMap_fix g hy, hxu, simpMap_Lam_fold g] at h'
  obtain ⟨t', ht', -, -, hz⟩ := (mem_triSpace_coord TW y.1).1 y.2
  obtain ⟨j, hj⟩ := g.hB t' ht'
  have hyj : y.1 (cW ib j) = 0 := hz _ hj
  rw [← h', Lam_coord _ g.cbinj] at hyj
  obtain ⟨r0, r1, r2⟩ := reflect_coords u
  have hmem : stdPLCircle.reflectLinear u ∈ (stdSimplexBoundary 2).space := by
    refine (mem_stdSimplexBoundary_two _).2 ⟨fun k => ?_, ?_, j, hyj⟩
    · fin_cases k
      · show 0 ≤ stdPLCircle.reflectLinear u 0
        rw [r0]; exact hu0 0
      · show 0 ≤ stdPLCircle.reflectLinear u 1
        rw [r1]; exact hu0 2
      · show 0 ≤ stdPLCircle.reflectLinear u 2
        rw [r2]; exact hu0 1
    · rw [Fin.sum_univ_three, r0, r1, r2]; linarith
  have hmem' : u ∈ (stdSimplexBoundary 2).space := by
    have := stdPLCircle.reflectLinear_mem_space hmem
    rwa [stdPLCircle.reflectLinear_reflectLinear] at this
  have e1 : Equiv.swap (α := ι) ia ib ia = ib := Equiv.swap_apply_left ia ib
  refine ⟨ia, ?_, ⟨u, hmem'⟩, ⟨stdPLCircle.reflectLinear u, hmem⟩,
    stdPLCircle.reflectLinear_apply u, Subtype.ext hxu, ?_⟩
  · refine ⟨?_, (congrArg (Equiv.swap (α := ι) ia ib) e1).trans (Equiv.swap_apply_right ia ib)⟩
    show Equiv.swap (α := ι) ia ib ia ≠ ia
    rw [e1]; exact hab.symm
  · refine Subtype.ext ?_
    show y.1 = Lam (cW (Equiv.swap (α := ι) ia ib ia)) (stdPLCircle.reflectLinear u)
    rw [e1]; exact h'.symm

include hab g in
theorem glue_inj (x y : (triComplex TW).space) (h : simpC g.simp x = simpC g.simp y) :
    x = y ∨ ExtendedSurface.GluingRel (mkSurface TW cW hT hB hM) (Equiv.swap (α := ι) ia ib) x y ∨
      ExtendedSurface.GluingRel (mkSurface TW cW hT hB hM) (Equiv.swap (α := ι) ia ib) y x := by
  have h' : simpMap π x.1 = simpMap π y.1 := congrArg Subtype.val h
  by_cases hx : ∀ j, x.1 (cW ia j) = 0 <;> by_cases hy : ∀ j, y.1 (cW ia j) = 0
  · left
    rw [simpMap_fix g hx, simpMap_fix g hy] at h'
    exact Subtype.ext h'
  · exact Or.inr (Or.inr (glue_aux hT hB hM ia ib hab g y x hy hx h'.symm))
  · exact Or.inr (Or.inl (glue_aux hT hB hM ia ib hab g x y hx hy h'))
  · left
    obtain ⟨u, hxu, -, -⟩ := eq_Lam_of_not_vanish g x.2 hx
    obtain ⟨u', hyu', -, -⟩ := eq_Lam_of_not_vanish g y.2 hy
    rw [hxu, hyu', simpMap_Lam_fold g, simpMap_Lam_fold g] at h'
    have := stdPLCircle.reflectLinear.injective (Lam_injective _ g.cbinj h')
    exact Subtype.ext (by rw [hxu, hyu', this])

omit [DecidableEq ι] in
include g in
theorem glue_surj : Function.Surjective (simpC g.simp) := by
  rintro ⟨z, hz⟩
  obtain ⟨t', ht', hz'⟩ := (mem_triSpace TZ z).1 hz
  obtain ⟨t, ht, htt⟩ := g.surj t' ht'
  have himg : simpMap π '' convexHull ℝ (Set.range (e ∘ t)) = convexHull ℝ (Set.range (e ∘ t')) := by
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    congr 2
    funext i
    show simpMap π (e (t i)) = e (t' i)
    rw [simpMap_e, htt]
  rw [← himg] at hz'
  obtain ⟨x, hx, rfl⟩ := hz'
  exact ⟨⟨x, (mem_triSpace TW x).2 ⟨t, ht, hx⟩⟩, rfl⟩

noncomputable def glueFun :
    (mkSurface TW cW hT hB hM).GluedSpace (Equiv.swap (α := ι) ia ib) → (triComplex TZ).space :=
  Quot.lift (simpC g.simp) (glue_rel_eq hT hB hM ia ib g)

include hab in
theorem glueFun_bijective : Function.Bijective (glueFun hT hB hM ia ib g) := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    rcases glue_inj hT hB hM ia ib hab g x y h with rfl | h | h
    · rfl
    · exact Quot.sound h
    · exact (Quot.sound h).symm
  · intro z
    obtain ⟨x, rfl⟩ := glue_surj ia ib g z
    exact ⟨Quot.mk _ x, rfl⟩

theorem glueFun_continuous : Continuous (glueFun hT hB hM ia ib g) :=
  continuous_quot_lift _ (simpC g.simp).continuous

noncomputable def glueHomeo :
    (triComplex TZ).space ≃ₜ (mkSurface TW cW hT hB hM).GluedSpace (Equiv.swap (α := ι) ia ib) :=
  haveI : CompactSpace (mkSurface TW cW hT hB hM).carrier :=
    inferInstanceAs (CompactSpace (triComplex TW).space)
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (glueFun_bijective hT hB hM ia ib hab g))
    (glueFun_continuous hT hB hM ia ib g)).symm

theorem glueHomeo_symm_mk (x : (triComplex TW).space) :
    (glueHomeo hT hB hM ia ib hab g).symm (Quot.mk _ x) = simpC g.simp x := rfl

theorem glueHomeo_apply (x : (triComplex TW).space) :
    glueHomeo hT hB hM ia ib hab g (simpC g.simp x) = Quot.mk _ x :=
  Homeomorph.apply_symm_apply (glueHomeo hT hB hM ia ib hab g) (Quot.mk _ x)

end

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem sum_smul_e_coord {N : ℕ} (w : Fin 3 → Fin N) (hw : Function.Injective w)
    (a : Fin (2 + 1) → ℝ) (j : Fin 3) : (∑ i, a i • e (w i)) (w j) = a j := by
  have h : ∑ i, a i • e (w i) = Lam w (Finsupp.equivFunOnFinite.symm a) := by
    rw [Lam_apply, Fin.sum_univ_three]; rfl
  rw [h, Lam_coord w hw]; rfl

theorem orientationPreserving_inl {N : ℕ} {ι₁ ιW : Type} {T₁ T₂ : List (Fin 3 → Fin N)}
    {c₁ : ι₁ → Fin 3 → Fin N} {cW : ιW → Fin 3 → Fin N} (hT₁ : OData T₁) (hB₁ : BData T₁ c₁)
    (hM₁ : ∀ [DecidableEq (E N)], (triComplex T₁).IsCombinatorialManifoldWithBoundary 2)
    (hTW : OData (T₁ ++ T₂)) (hBW : BData (T₁ ++ T₂) cW)
    (hMW : ∀ [DecidableEq (E N)], (triComplex (T₁ ++ T₂)).IsCombinatorialManifoldWithBoundary 2)
    (hdisj : VDisj T₁ T₂)
    (hcont : Continuous ((splitHomeo hdisj).symm ∘ Sum.inl)) :
    ExtendedSurface.IsOrientationPreserving (mkSurface T₁ c₁ hT₁ hB₁ hM₁)
      (mkSurface (T₁ ++ T₂) cW hTW hBW hMW) ⟨(splitHomeo hdisj).symm ∘ Sum.inl, hcont⟩ := by
  rintro ch ⟨v, hv, hch⟩
  refine ⟨_, ⟨v, ?_, fun x => ?_⟩, Relation.ReflTransGen.refl⟩
  · obtain ⟨t, ht, σ, hσ, hvt⟩ := (oFun_eq_one_iff (T := T₁) v).1 hv
    exact (oFun_eq_one_iff (T := T₁ ++ T₂) v).2 ⟨t, List.mem_append_left _ ht, σ, hσ, hvt⟩
  · exact hch x

theorem orientationPreserving_inr {N : ℕ} {ι₂ ιW : Type} {T₁ T₂ : List (Fin 3 → Fin N)}
    {c₂ : ι₂ → Fin 3 → Fin N} {cW : ιW → Fin 3 → Fin N} (hT₂ : OData T₂) (hB₂ : BData T₂ c₂)
    (hM₂ : ∀ [DecidableEq (E N)], (triComplex T₂).IsCombinatorialManifoldWithBoundary 2)
    (hTW : OData (T₁ ++ T₂)) (hBW : BData (T₁ ++ T₂) cW)
    (hMW : ∀ [DecidableEq (E N)], (triComplex (T₁ ++ T₂)).IsCombinatorialManifoldWithBoundary 2)
    (hdisj : VDisj T₁ T₂)
    (hcont : Continuous ((splitHomeo hdisj).symm ∘ Sum.inr)) :
    ExtendedSurface.IsOrientationPreserving (mkSurface T₂ c₂ hT₂ hB₂ hM₂)
      (mkSurface (T₁ ++ T₂) cW hTW hBW hMW) ⟨(splitHomeo hdisj).symm ∘ Sum.inr, hcont⟩ := by
  rintro ch ⟨v, hv, hch⟩
  refine ⟨_, ⟨v, ?_, fun x => ?_⟩, Relation.ReflTransGen.refl⟩
  · obtain ⟨t, ht, σ, hσ, hvt⟩ := (oFun_eq_one_iff (T := T₂) v).1 hv
    exact (oFun_eq_one_iff (T := T₁ ++ T₂) v).2 ⟨t, List.mem_append_right _ ht, σ, hσ, hvt⟩
  · exact hch x

def homot (p : stdPLTriangle) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : stdPLTriangle) :
    stdPLTriangle :=
  ⟨(1 - r) • (p : Fin (2 + 1) → ℝ) + r • (x : Fin (2 + 1) → ℝ),
    convex_stdSimplex ℝ _ p.2 x.2 (sub_nonneg.2 hr1) hr0 (sub_add_cancel _ _)⟩

theorem homot_injective (p : stdPLTriangle) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Function.Injective (homot p r hr0.le hr1) := by
  intro x y h
  have h' : (1 - r) • (p : Fin (2 + 1) → ℝ) + r • (x : Fin (2 + 1) → ℝ) =
      (1 - r) • (p : Fin (2 + 1) → ℝ) + r • (y : Fin (2 + 1) → ℝ) := congrArg Subtype.val h
  have h2 : r • (x : Fin (2 + 1) → ℝ) = r • (y : Fin (2 + 1) → ℝ) := add_left_cancel h'
  exact Subtype.ext (smul_right_injective _ hr0.ne' h2)

theorem glue_chart {N : ℕ} {ι ιZ : Type} {TW TZ : List (Fin 3 → Fin N)}
    {cW : ι → Fin 3 → Fin N} {cZ : ιZ → Fin 3 → Fin N} {π : Fin N → Fin N}
    (hT : OData TW) (hB : BData TW cW)
    (hM : ∀ [DecidableEq (E N)], (triComplex TW).IsCombinatorialManifoldWithBoundary 2)
    (hTZ : OData TZ) (hBZ : BData TZ cZ)
    (hMZ : ∀ [DecidableEq (E N)], (triComplex TZ).IsCombinatorialManifoldWithBoundary 2)
    (hs : Contig TW TZ π π) (hπ : ∀ t ∈ TW, π ∘ t ∈ TZ)
    (c : C(stdPLTriangle, (triComplex TW).space))
    (hc : (mkSurface TW cW hT hB hM).IsPositiveSubchart c) :
    ∃ c' : C(stdPLTriangle, (triComplex TZ).space),
      (mkSurface TZ cZ hTZ hBZ hMZ).IsPositiveChart c' ∧
      Relation.ReflTransGen (IsotopicThroughEmbeddings (X := (triComplex TZ).space))
        ((simpC hs).comp c) c' := by
  obtain ⟨c₀, ⟨v, hv, hc₀⟩, p, s, hs0, hs1, hsub⟩ := hc
  obtain ⟨t, ht, σ, hσ, rfl⟩ := (oFun_eq_one_iff (T := TW) v).1 hv
  have hc₀' : ∀ x : stdPLTriangle,
      Subtype.val (c₀ x) = ∑ i, (x : Fin (2 + 1) → ℝ) i • e (t (σ i)) := hc₀
  let c' : C(stdPLTriangle, (triComplex TZ).space) := (simpC hs).comp c₀
  have hc' : ∀ x : stdPLTriangle,
      (c' x : E N) = ∑ i, (x : Fin (2 + 1) → ℝ) i • e ((π ∘ t ∘ σ) i) := by
    intro x
    show simpMap π (Subtype.val (c₀ x)) = _
    rw [hc₀' x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, simpMap_e]; rfl
  have hwinj : Function.Injective (π ∘ t ∘ σ) :=
    (hTZ.inj _ (hπ t ht)).comp σ.injective
  have hc'inj : Function.Injective c' := by
    intro x y hxy
    refine Subtype.ext (funext fun j => ?_)
    have := congrArg (fun z : (triComplex TZ).space => (z : E N) ((π ∘ t ∘ σ) j)) hxy
    simp only [hc'] at this
    rwa [sum_smul_e_coord _ hwinj, sum_smul_e_coord _ hwinj] at this
  refine ⟨c', ⟨e ∘ (π ∘ t) ∘ σ, ?_, hc'⟩, Relation.ReflTransGen.single ?_⟩
  · exact (oFun_eq_one_iff (T := TZ) _).2 ⟨π ∘ t, hπ t ht, σ, hσ, rfl⟩
  ·
    have hr0 : ∀ u : unitInterval, 0 < s + (u : ℝ) * (1 - s) := fun u => by
      have := u.2.1; nlinarith
    have hr1 : ∀ u : unitInterval, s + (u : ℝ) * (1 - s) ≤ 1 := fun u => by
      have := u.2.2; have := u.2.1; nlinarith
    let G : unitInterval × stdPLTriangle → stdPLTriangle := fun q =>
      homot p (s + (q.1 : ℝ) * (1 - s)) (hr0 q.1).le (hr1 q.1) q.2
    have hG : Continuous G := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun q : unitInterval × stdPLTriangle => s + (q.1 : ℝ) * (1 - s) :=
        continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      have h2 : Continuous fun q : unitInterval × stdPLTriangle => (q.2 : Fin (2 + 1) → ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub h1).smul continuous_const).add (h1.smul h2)
    refine ⟨c'.comp ⟨G, hG⟩, fun u => ?_, fun x => ?_, fun x => ?_⟩
    · have hcont : Continuous fun x => (c'.comp ⟨G, hG⟩) (u, x) :=
        (c'.comp ⟨G, hG⟩).continuous.comp (Continuous.prodMk_right u)
      refine (hcont.isClosedEmbedding ?_).isEmbedding
      intro x y hxy
      exact homot_injective p _ (hr0 u) (hr1 u) (hc'inj hxy)
    · show c' (G (0, x)) = (simpC hs) (c x)
      have h0 : s + ((0 : unitInterval) : ℝ) * (1 - s) = s := by simp
      have : c x = c₀ (G (0, x)) := hsub x (G (0, x)) (by
        show (1 - (s + ((0 : unitInterval) : ℝ) * (1 - s))) • (p : Fin (2 + 1) → ℝ) +
          (s + ((0 : unitInterval) : ℝ) * (1 - s)) • (x : Fin (2 + 1) → ℝ) = _
        rw [h0])
      rw [this]; rfl
    · show c' (G (1, x)) = c' x
      have h1 : s + ((1 : unitInterval) : ℝ) * (1 - s) = 1 := by simp
      have : G (1, x) = x := by
        refine Subtype.ext ?_
        show (1 - (s + ((1 : unitInterval) : ℝ) * (1 - s))) • (p : Fin (2 + 1) → ℝ) +
          (s + ((1 : unitInterval) : ℝ) * (1 - s)) • (x : Fin (2 + 1) → ℝ) = _
        rw [h1, sub_self, zero_smul, zero_add, one_smul]
        rfl
      rw [this]

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

def T1 : List (Fin 3 → Fin 9) := [![0, 1, 2]]

def T2 : List (Fin 3 → Fin 9) :=
  [![3, 5, 6], ![4, 3, 6], ![4, 6, 7], ![5, 4, 7], ![5, 7, 8], ![5, 8, 6]]

def TZ : List (Fin 3 → Fin 9) := ![3, 4, 5] :: T2

def c1 : Unit → Fin 3 → Fin 9 := fun _ => ![0, 1, 2]

def c2 : Bool → Fin 3 → Fin 9 := fun b => if b then ![3, 5, 4] else ![6, 7, 8]

def cW : Unit ⊕ Bool → Fin 3 → Fin 9 := Sum.elim c1 c2

def cZ : Unit → Fin 3 → Fin 9 := fun _ => ![6, 7, 8]

def pi9 : Fin 9 → Fin 9 := ![3, 4, 5, 3, 4, 5, 6, 7, 8]

theorem oT1 : OData T1 :=
  OData.of_decide (by decide +kernel)
    (U := [])
    (V := [])
    (by decide +kernel)
theorem oT2 : OData T2 :=
  OData.of_decide (by decide +kernel)
    (U := [(4,5,6,1), (4,5,7,1), (4,5,8,1), (5,4,6,-1), (5,4,7,-1), (5,4,8,-1)])
    (V := [(3,6,0,-1), (3,6,5,-1), (4,6,2,1), (4,6,3,1), (4,6,4,1), (4,7,3,1), (4,7,4,1), (5,6,5,-1), (5,7,4,1), (6,3,0,1), (6,3,5,1), (6,4,2,-1), (6,4,3,-1), (6,4,4,-1), (6,5,5,1), (7,4,3,-1), (7,4,4,-1), (7,5,4,-1)])
    (by decide +kernel)
theorem oTW : OData (T1 ++ T2) :=
  OData.of_decide (by decide +kernel)
    (U := [(5,6,6,1), (5,6,7,1), (5,6,8,1), (6,5,6,-1), (6,5,7,-1), (6,5,8,-1)])
    (V := [(3,6,1,-1), (3,6,6,-1), (4,6,3,1), (4,6,4,1), (4,6,5,1), (4,7,4,1), (4,7,5,1), (5,6,6,-1), (5,7,5,1), (6,3,1,1), (6,3,6,1), (6,4,3,-1), (6,4,4,-1), (6,4,5,-1), (6,5,6,1), (7,4,4,-1), (7,4,5,-1), (7,5,5,-1)])
    (by decide +kernel)
theorem oTZ : OData TZ :=
  OData.of_decide (by decide +kernel)
    (U := [(1,2,3,-1), (2,1,3,1), (3,4,3,1), (3,4,5,1), (3,4,6,1), (3,4,7,1), (3,4,8,1), (4,3,3,-1), (4,3,5,-1), (4,3,6,-1), (4,3,7,-1), (4,3,8,-1), (5,6,5,-1), (6,5,5,1)])
    (V := [(3,4,2,-1), (3,4,3,-1), (3,5,0,-1), (3,5,2,-1), (3,5,3,-1), (3,5,4,-1), (3,5,5,-1), (4,3,2,1), (4,3,3,1), (4,5,4,-1), (4,5,5,-1), (4,6,3,1), (5,3,0,1), (5,3,2,1), (5,3,3,1), (5,3,4,1), (5,3,5,1), (5,4,4,1), (5,4,5,1), (5,6,6,-1), (5,7,5,1), (6,4,3,-1), (6,5,6,1), (7,5,5,-1)])
    (by decide +kernel)

theorem bT1 : BData T1 c1 := BData.of_decide (by decide +kernel)
theorem bT2 : BData T2 c2 := BData.of_decide (by decide +kernel)
theorem bTW : BData (T1 ++ T2) cW := BData.of_decide (by decide +kernel)
theorem bTZ : BData TZ cZ := BData.of_decide (by decide +kernel)

theorem disj12 : VDisj T1 T2 := by decide +kernel

theorem gTW : GData (T1 ++ T2) TZ (cW (Sum.inl ())) (cW (Sum.inr true)) pi9 :=
  GData.of_decide (by decide +kernel)

theorem piT : LAll (T1 ++ T2) fun t => pi9 ∘ t ∈ TZ := by decide +kernel

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem mfd1 [DecidableEq (E 9)] : (triComplex T1).IsCombinatorialManifoldWithBoundary 2 := by
  refine isCMWB T1 fun v hv => ?_
  fin_cases v
  · exact Or.inr (link_ball (m := 1) T1 oT1.inj 0 (by norm_num) ![1, 2] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 1) T1 oT1.inj 1 (by norm_num) ![2, 0] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 1) T1 oT1.inj 2 (by norm_num) ![0, 1] (by decide +kernel)
      (by decide +kernel))
  all_goals exact absurd hv (by decide +kernel)

theorem mfd2 [DecidableEq (E 9)] : (triComplex T2).IsCombinatorialManifoldWithBoundary 2 := by
  refine isCMWB T2 fun v hv => ?_
  fin_cases v
  · exact absurd hv (by decide +kernel)
  · exact absurd hv (by decide +kernel)
  · exact absurd hv (by decide +kernel)
  · exact Or.inr (link_ball (m := 2) T2 oT2.inj 3 (by norm_num) ![5, 6, 4] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 3) T2 oT2.inj 4 (by norm_num) ![3, 6, 7, 5] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 4) T2 oT2.inj 5 (by norm_num) ![3, 6, 8, 7, 4]
      (by decide +kernel) (by decide +kernel))
  · exact Or.inr (link_ball (m := 4) T2 oT2.inj 6 (by norm_num) ![8, 5, 3, 4, 7]
      (by decide +kernel) (by decide +kernel))
  · exact Or.inr (link_ball (m := 3) T2 oT2.inj 7 (by norm_num) ![6, 4, 5, 8] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 2) T2 oT2.inj 8 (by norm_num) ![7, 5, 6] (by decide +kernel)
      (by decide +kernel))

theorem mfdW [DecidableEq (E 9)] :
    (triComplex (T1 ++ T2)).IsCombinatorialManifoldWithBoundary 2 := by
  refine isCMWB (T1 ++ T2) fun v _ => ?_
  fin_cases v
  · exact Or.inr (link_ball (m := 1) _ oTW.inj 0 (by norm_num) ![1, 2] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 1) _ oTW.inj 1 (by norm_num) ![2, 0] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 1) _ oTW.inj 2 (by norm_num) ![0, 1] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 2) _ oTW.inj 3 (by norm_num) ![5, 6, 4] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 3) _ oTW.inj 4 (by norm_num) ![3, 6, 7, 5] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 4) _ oTW.inj 5 (by norm_num) ![3, 6, 8, 7, 4]
      (by decide +kernel) (by decide +kernel))
  · exact Or.inr (link_ball (m := 4) _ oTW.inj 6 (by norm_num) ![8, 5, 3, 4, 7]
      (by decide +kernel) (by decide +kernel))
  · exact Or.inr (link_ball (m := 3) _ oTW.inj 7 (by norm_num) ![6, 4, 5, 8] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 2) _ oTW.inj 8 (by norm_num) ![7, 5, 6] (by decide +kernel)
      (by decide +kernel))

theorem mfdZ [DecidableEq (E 9)] : (triComplex TZ).IsCombinatorialManifoldWithBoundary 2 := by
  refine isCMWB TZ fun v hv => ?_
  fin_cases v
  · exact absurd hv (by decide +kernel)
  · exact absurd hv (by decide +kernel)
  · exact absurd hv (by decide +kernel)
  · exact Or.inl (link_sphere (m := 1) TZ oTZ.inj 3 (by norm_num) ![6, 4] 5 (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
  · exact Or.inl (link_sphere (m := 2) TZ oTZ.inj 4 (by norm_num) ![6, 7, 5] 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact Or.inl (link_sphere (m := 3) TZ oTZ.inj 5 (by norm_num) ![6, 8, 7, 4] 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact Or.inr (link_ball (m := 4) TZ oTZ.inj 6 (by norm_num) ![8, 5, 3, 4, 7]
      (by decide +kernel) (by decide +kernel))
  · exact Or.inr (link_ball (m := 3) TZ oTZ.inj 7 (by norm_num) ![6, 4, 5, 8] (by decide +kernel)
      (by decide +kernel))
  · exact Or.inr (link_ball (m := 2) TZ oTZ.inj 8 (by norm_num) ![7, 5, 6] (by decide +kernel)
      (by decide +kernel))

theorem realH1_TZ (x : realH1 (triComplex TZ).space) : x = 0 := by
  have hv : e (3 : Fin 9) ∈ (triComplex TZ).space := by
    rw [mem_triSpace]
    exact ⟨![3, 4, 5], by decide +kernel, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  exact realH1_eq_zero_of_chain (T := TZ) ![0, 1, 2, 3, 4, 5, 6, 7, 5] ![0, 1, 2, 3, 4, 5, 6, 4, 5]
    ![0, 1, 2, 3, 4, 5, 3, 4, 5] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨_, hv⟩ x

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem simpMap_Lam_fixed {N : ℕ} (π : Fin N → Fin N) (c : Fin 3 → Fin N)
    (h : ∀ j, π (c j) = c j) (u : Fin (2 + 1) →₀ ℝ) : simpMap π (Lam c u) = Lam c u := by
  rw [Lam_apply]
  simp only [map_add, map_smul, simpMap_e, h]

theorem triSpace_nonempty {N : ℕ} {T : List (Fin 3 → Fin N)} {t : Fin 3 → Fin N} (ht : t ∈ T) :
    Nonempty (triComplex T).space :=
  ⟨⟨e (t 0), (mem_triSpace T _).2 ⟨t, ht, subset_convexHull ℝ _ ⟨0, rfl⟩⟩⟩⟩

noncomputable def Y1 : ExtendedSurface := mkSurface T1 c1 oT1 bT1 mfd1
noncomputable def Y2 : ExtendedSurface := mkSurface T2 c2 oT2 bT2 mfd2
noncomputable def SW : ExtendedSurface := mkSurface (T1 ++ T2) cW oTW bTW mfdW
noncomputable def SZ : ExtendedSurface := mkSurface TZ cZ oTZ bTZ mfdZ

instance labelBool : ModularFunctor.LabelSet Bool := ⟨id, fun _ => rfl, true, rfl⟩

theorem ne_ab : (Sum.inl () : Unit ⊕ Bool) ≠ Sum.inr true := by decide

noncomputable def theEquiv {inst : DecidableEq (Unit ⊕ Bool)} :
    (triComplex TZ).space ≃ₜ SW.GluedSpace (@Equiv.swap (Unit ⊕ Bool) inst (Sum.inl ()) (Sum.inr true)) :=
  @glueHomeo 9 (Unit ⊕ Bool) (T1 ++ T2) TZ cW pi9 oTW bTW mfdW inst (Sum.inl ()) (Sum.inr true)
    ne_ab gTW

theorem theEquiv_param {inst : DecidableEq (Unit ⊕ Bool)} (t : stdPLCircle) :
    theEquiv (inst := inst) (SZ.param () t) = Quot.mk _ (SW.param (Sum.inr false) t) := by
  have h : SZ.param () t = simpC gTW.simp (SW.param (Sum.inr false) t) := by
    refine Subtype.ext ?_
    show Lam (cZ ()) t.1 = simpMap pi9 (Lam (cW (Sum.inr false)) t.1)
    rw [simpMap_Lam_fixed pi9 _ (by decide +kernel)]
    rfl
  rw [h]
  exact @glueHomeo_apply 9 (Unit ⊕ Bool) (T1 ++ T2) TZ cW pi9 oTW bTW mfdW inst (Sum.inl ())
    (Sum.inr true) ne_ab gTW _

theorem split_param_aux (i : Unit ⊕ Bool) (t : stdPLCircle) :
    splitHomeo disj12 (SW.param i t) = Sum.map (Y1.param · t) (Y2.param · t) i := by
  rcases i with u | b
  · exact splitHomeo_eq_inl disj12 _ _ rfl
  · exact splitHomeo_eq_inr disj12 _ _ rfl

end Sol
namespace Sol
open Geometry Geometry.SimplicialComplex

theorem ne_ca : (Sum.inr false : Unit ⊕ Bool) ≠ Sum.inl () := by decide

theorem ne_cb : (Sum.inr false : Unit ⊕ Bool) ≠ Sum.inr true := by decide

end Sol

end Given_8d7cd80f
