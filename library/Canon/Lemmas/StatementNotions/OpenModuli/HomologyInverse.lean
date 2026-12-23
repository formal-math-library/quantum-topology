/-
Inverses of quasi-isomorphisms of categories in homology.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.StatementNotions.OpenModuli.QuasiEquivalence

/-!
# Inverses in homology

Over a field, a monoidal functor of differential graded categories that is a quasi-isomorphism on
complexes of morphisms has an inverse in homology: chain maps that keep degrees and respect
composition and tensor products up to boundaries.

## Main definitions

* `StatementNotions.OpenModuli.AreHomologous`: morphisms that differ by a boundary.

## Main results

* `StatementNotions.OpenModuli.exists_homologyInverse`: the inverse of a quasi-isomorphism.
* `StatementNotions.OpenModuli.IsQuasiFullyFaithful.exists_inverse`: the inverse of a functor.
-/

universe w u u₁ u₂

namespace StatementNotions.OpenModuli

open CategoryTheory ChainFactorization DerivedExtension ClosedSector ChainDGCategory
  DGSymmetricMonoidalCategory

section Complexes

variable {K : Type u} [Field K] {ι : Type u₁} {κ : Type u₂} {M : ComplexFamily.{u, u} K ι} {a : ι}
  {N : ComplexFamily.{u, u} K κ} {b : κ}

/-- Over a field, a quasi-isomorphism that keeps degrees has an inverse up to homology. -/
theorem exists_homologyInverse {g : M.obj a →ₗ[K] N.obj b}
    (hg : ∀ {n x}, x ∈ M.deg a n → g x ∈ N.deg b n) (hq : IsHomologyIso (M.d a) (N.d b) g) :
    ∃ s : N.obj b →ₗ[K] M.obj a, (∀ {n x}, x ∈ N.deg b n → s x ∈ M.deg a n) ∧
      IsHomologyIso (N.d b) (M.d a) s ∧
      ∀ z, N.d b z = 0 → g (s z) - z ∈ LinearMap.range (N.d b) := by
  let Z := LinearMap.ker (N.d b)
  let B : Submodule K Z := (LinearMap.range (N.d b)).comap Z.subtype
  have hgZ (x : LinearMap.ker (M.d a)) : g x.1 ∈ Z :=
    (LinearMap.congr_fun hq.1 x.1).symm.trans ((congrArg g x.2).trans (map_zero g))
  let θ : LinearMap.ker (M.d a) →ₗ[K] Z ⧸ B :=
    B.mkQ ∘ₗ (g ∘ₗ (LinearMap.ker (M.d a)).subtype).codRestrict Z hgZ
  have hθ : Function.Surjective θ := fun c => by
    obtain ⟨z, rfl⟩ := B.mkQ_surjective c
    obtain ⟨x, hx, hz⟩ := hq.2.2 z.1 z.2
    refine ⟨⟨x, hx⟩, ((Submodule.Quotient.eq B).2 ?_).symm⟩
    exact hz
  obtain ⟨σ, hσ⟩ := θ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hθ)
  obtain ⟨ψ, hψ⟩ := (σ ∘ₗ B.mkQ).exists_extend
  have hψZ (z : Z) : ψ z.1 = σ (B.mkQ z) := LinearMap.congr_fun hψ z
  have hψd (y) : ψ (N.d b y) = 0 := by
    refine (hψZ ⟨N.d b y, N.d_d y⟩).trans ?_
    rw [show B.mkQ ⟨N.d b y, N.d_d y⟩ = 0 from (Submodule.Quotient.mk_eq_zero B).2 ⟨y, rfl⟩,
      map_zero]
  have hψg (z) (hz : N.d b z = 0) : g (ψ z).1 - z ∈ LinearMap.range (N.d b) := by
    have h := LinearMap.congr_fun hσ (B.mkQ ⟨z, hz⟩)
    rw [LinearMap.comp_apply, ← hψZ ⟨z, hz⟩] at h
    exact (Submodule.Quotient.eq B).1 h
  let s : N.obj b →ₗ[K] M.obj a := DirectSum.toModule K ℤ _ (fun n => degreePart M a n ∘ₗ
    (LinearMap.ker (M.d a)).subtype ∘ₗ ψ ∘ₗ (N.deg b n).subtype) ∘ₗ (GComplex.ofFamily N b).parts
  have hs {n x} (hx : x ∈ N.deg b n) : s x = degreePart M a n (ψ x).1 := by
    simp [s, (GComplex.ofFamily N b).parts_of_mem hx]
  have hsd : s ∘ₗ N.d b = 0 := (GComplex.ofFamily N b).hom_ext fun n x hx => by
    rw [LinearMap.comp_apply, hs (N.d_mem hx), hψd]
    exact map_zero _
  have hds : M.d a ∘ₗ s = 0 := (GComplex.ofFamily N b).hom_ext fun n x hx => by
    rw [LinearMap.comp_apply, hs hx, ← sub_add_cancel n 1, d_degreePart, (ψ x).2]
    exact map_zero _
  have hgp (n x) : g (degreePart M a n x) = degreePart N b n (g x) := by
    refine LinearMap.congr_fun (f := g ∘ₗ degreePart M a n) (g := degreePart N b n ∘ₗ g)
      ((GComplex.ofFamily M a).hom_ext fun m x hx => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, degreePart_of_mem hx, degreePart_of_mem (hg hx)]
    split_ifs
    · rfl
    · exact map_zero g
  have hsg (z) (hz : N.d b z = 0) : g (s z) - z ∈ LinearMap.range (N.d b) := by
    classical
    let C := GComplex.ofFamily N b
    have hsum : z = ∑ n ∈ (C.parts z).support, degreePart N b n z := by
      conv_lhs => rw [← C.coe_parts z, ← DirectSum.sum_support_of (C.parts z), map_sum]
      exact Finset.sum_congr rfl fun n _ => DirectSum.coeLinearMap_of _ _ _
    rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun n _ => ?_
    have hn : N.d b (degreePart N b n z) = 0 := by
      rw [← sub_add_cancel n 1, d_degreePart, hz, map_zero]
    obtain ⟨w, hw⟩ := hψg _ hn
    refine ⟨degreePart N b (n + 1) w, ?_⟩
    rw [d_degreePart, hw, map_sub, hs (degreePart_mem n z), hgp,
      degreePart_of_mem (degreePart_mem n z), if_pos rfl]
  refine ⟨s, fun hx => hs hx ▸ degreePart_mem _ _, ⟨hsd.trans hds.symm, fun z hz hsz => ?_,
    fun x hx => ⟨g x, ?_, ?_⟩⟩, hsg⟩
  · obtain ⟨w, hw⟩ := hsz
    rw [← sub_sub_cancel (g (s z)) z]
    exact sub_mem ⟨g w, by rw [← hw]; exact (LinearMap.congr_fun hq.1 w).symm⟩ (hsg z hz)
  · exact (LinearMap.congr_fun hq.1 x).symm.trans ((congrArg g hx).trans (map_zero g))
  · refine hq.2.1 _ ?_ ?_
    · rw [map_sub, hx, zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun hds (g x)
    · rw [map_sub, ← neg_sub]
      refine neg_mem (hsg _ ?_)
      exact (LinearMap.congr_fun hq.1 x).symm.trans ((congrArg g hx).trans (map_zero g))

end Complexes

section Products

variable {R : Type w} [CommRing R] {C : Type u₁} [Category.{u₂} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- The morphisms `f` and `g` differ by a boundary. -/
def AreHomologous {X Y : C} (f g : X ⟶ Y) : Prop :=
  f - g ∈ LinearMap.range (ChainDGCategory.d X Y)

namespace AreHomologous

theorem trans {X Y : C} {f g h : X ⟶ Y} (h₁ : AreHomologous f g) (h₂ : AreHomologous g h) :
    AreHomologous f h := by
  rw [AreHomologous, ← sub_add_sub_cancel f g h]
  exact add_mem h₁ h₂

theorem symm {X Y : C} {f g : X ⟶ Y} (h : AreHomologous f g) : AreHomologous g f := by
  rw [AreHomologous, ← neg_sub]
  exact neg_mem h

theorem comp_left {X Y Z : C} {f : X ⟶ Y} {g g' : Y ⟶ Z} (hf : ChainDGCategory.d X Y f = 0)
    (h : AreHomologous g g') : AreHomologous (f ≫ g) (f ≫ g') := by
  have key (k : Y ⟶ Z) : f ≫ ChainDGCategory.d Y Z k = ChainDGCategory.d X Z (f ≫ k) := by
    refine DirectSum.Decomposition.inductionOn (homDeg Y Z) ?_ (fun m => ?_) (fun a b ha hb => ?_) k
    · rw [map_zero, Limits.comp_zero, map_zero]
    · rw [d_comp f m.2, hf, Limits.zero_comp, smul_zero, add_zero]
    · rw [map_add, Preadditive.comp_add, ha, hb, Preadditive.comp_add, map_add]
  obtain ⟨k, hk⟩ := h
  exact ⟨f ≫ k, by rw [← key, hk, Preadditive.comp_sub]⟩

theorem comp_right {X Y Z : C} {f f' : X ⟶ Y} {g : Y ⟶ Z} {q : ℤ} (h : AreHomologous f f')
    (hq : g ∈ homDeg Y Z q) (hg : ChainDGCategory.d Y Z g = 0) :
    AreHomologous (f ≫ g) (f' ≫ g) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨q.negOnePow • (k ≫ g), ?_⟩
  rw [Units.smul_def, map_zsmul, d_comp k hq, hg, Limits.comp_zero, zero_add, ← Units.smul_def,
    smul_smul, Int.units_mul_self, one_smul, hk, Preadditive.sub_comp]

variable [DGSymmetricMonoidalCategory R C]

theorem tensorHom_left {X X' Y Y' : C} {f : X ⟶ X'} {g g' : Y ⟶ Y'} {p : ℤ}
    (hp : f ∈ homDeg X X' p) (hf : ChainDGCategory.d X X' f = 0) (h : AreHomologous g g') :
    AreHomologous (tensorHom f g) (tensorHom f g') := by
  obtain ⟨k, hk⟩ := h
  refine ⟨p.negOnePow • tensorHom f k, ?_⟩
  rw [Units.smul_def, map_zsmul, d_tensorHom k hp, hf, map_zero, LinearMap.zero_apply, zero_add,
    ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul, hk, map_sub]

theorem tensorHom_right {X X' Y Y' : C} {f f' : X ⟶ X'} {g : Y ⟶ Y'} (h : AreHomologous f f')
    (hg : ChainDGCategory.d Y Y' g = 0) : AreHomologous (tensorHom f g) (tensorHom f' g) := by
  have key (k : X ⟶ X') : tensorHom (ChainDGCategory.d X X' k) g =
      ChainDGCategory.d _ _ (tensorHom k g) := by
    refine DirectSum.Decomposition.inductionOn (homDeg X X') ?_ (fun m => ?_)
      (fun a b ha hb => ?_) k
    · rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
    · rw [d_tensorHom g m.2, hg, map_zero, smul_zero, add_zero]
    · rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply, map_add]
  obtain ⟨k, hk⟩ := h
  exact ⟨tensorHom k g, by rw [← key, hk, map_sub, LinearMap.sub_apply]⟩

end AreHomologous

end Products

section Maps

variable {R : Type u} [CommRing R]

theorem d_eq_zero_of_isHomologyIso {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {φ : M →ₗ[R] N} (h : IsHomologyIso dM dN φ)
    {x : M} (hx : dM x = 0) : dN (φ x) = 0 :=
  (LinearMap.congr_fun h.1 x).symm.trans ((congrArg φ hx).trans (map_zero φ))

theorem AreHomologous.of_isHomologyIso {A B : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
    [ChainDGCategory R A] [Category.{u} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
    {X Y : A} {X' Y' : B} {φ : (X ⟶ Y) →ₗ[R] (X' ⟶ Y')}
    (h : IsHomologyIso (ChainDGCategory.d X Y) (ChainDGCategory.d X' Y') φ) {f g : X ⟶ Y}
    (hf : AreHomologous f g) : AreHomologous (φ f) (φ g) :=
  let ⟨k, hk⟩ := hf
  ⟨φ k, (LinearMap.congr_fun h.1 k).symm.trans ((congrArg φ hk).trans (map_sub φ f g))⟩

end Maps

/-- Over a field, a monoidal functor that is a quasi-isomorphism on complexes of morphisms has an
inverse in homology that respects composition and tensor products. -/
theorem IsQuasiFullyFaithful.exists_inverse {K : Type u} [Field K] {A : Type u} [Category.{u} A]
    [Preadditive A] [Linear K A] [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A]
    {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B] [ChainDGCategory K B]
    [DGSymmetricMonoidalCategory K B] {F : DGSymmetricMonoidalFunctor K A B}
    (hF : IsQuasiFullyFaithful F) (u : Splitting F) :
    ∃ s : ∀ X Y : A, (F.obj X ⟶ F.obj Y) →ₗ[K] (X ⟶ Y),
      (∀ X Y, IsHomologyIso (ChainDGCategory.d (F.obj X) (F.obj Y)) (ChainDGCategory.d X Y)
        (s X Y)) ∧
      (∀ X Y n, ∀ f ∈ homDeg (F.obj X) (F.obj Y) n, s X Y f ∈ homDeg X Y n) ∧
      (∀ X Y (f : X ⟶ Y), ChainDGCategory.d X Y f = 0 → AreHomologous (s X Y (F.map f)) f) ∧
      (∀ X Y Z q (f : F.obj X ⟶ F.obj Y) (g : F.obj Y ⟶ F.obj Z), ChainDGCategory.d _ _ f = 0 →
        g ∈ homDeg (F.obj Y) (F.obj Z) q → ChainDGCategory.d _ _ g = 0 →
        AreHomologous (s X Z (f ≫ g)) (s X Y f ≫ s Y Z g)) ∧
      ∀ X X' Y Y' p (f : F.obj X ⟶ F.obj X') (g : F.obj Y ⟶ F.obj Y'),
        f ∈ homDeg (F.obj X) (F.obj X') p → ChainDGCategory.d _ _ f = 0 →
        ChainDGCategory.d _ _ g = 0 →
        AreHomologous (s _ _ (u.ν X Y ≫ tensorHom f g ≫ F.μ X' Y'))
          (tensorHom (s X X' f) (s Y Y' g)) := by
  have key (X Y : A) : ∃ s : (F.obj X ⟶ F.obj Y) →ₗ[K] (X ⟶ Y),
      (∀ {n f}, f ∈ homDeg (F.obj X) (F.obj Y) n → s f ∈ homDeg X Y n) ∧
      IsHomologyIso (ChainDGCategory.d (F.obj X) (F.obj Y)) (ChainDGCategory.d X Y) s ∧
      ∀ z, ChainDGCategory.d (F.obj X) (F.obj Y) z = 0 → AreHomologous (F.map (s z)) z :=
    exists_homologyInverse (M := (Bimodule.diagonal K A).toComplexFamily)
      (N := (Bimodule.diagonal K B).toComplexFamily) (a := (Y, X)) (b := (F.obj Y, F.obj X))
      (g := mapLinear F X Y) (fun h => F.map_mem h) (hF X Y)
  choose s hs hq hz using key
  have hc {X Y : A} {f : F.obj X ⟶ F.obj Y} (hf : ChainDGCategory.d _ _ f = 0) :
      ChainDGCategory.d X Y (s X Y f) = 0 := d_eq_zero_of_isHomologyIso (hq X Y) hf
  have hF0 {X Y : A} {f : X ⟶ Y} (hf : ChainDGCategory.d X Y f = 0) :
      ChainDGCategory.d _ _ (F.map f) = 0 := d_eq_zero_of_isHomologyIso (hF X Y) hf
  have hi {X Y : A} {f g : X ⟶ Y} (hf : ChainDGCategory.d X Y f = 0)
      (hg : ChainDGCategory.d X Y g = 0) (h : AreHomologous (F.map f) (F.map g)) :
      AreHomologous f g :=
    (hF X Y).2.1 _ (by rw [map_sub, hf, hg, sub_zero]) ((map_sub (mapLinear F X Y) f g).symm ▸ h)
  refine ⟨s, hq, fun X Y n f hf => hs X Y hf, fun X Y f hf =>
    hi (hc (hF0 hf)) hf (hz X Y _ (hF0 hf)), fun X Y Z q f g hf hg hg0 => ?_,
      fun X X' Y Y' p f g hf hf0 hg => ?_⟩
  · have h := (closed B).comp_mem f g hf hg0
    refine hi (hc h) ((closed A).comp_mem _ _ (hc hf) (hc hg0)) ((hz X Z _ h).trans ?_)
    rw [F.map_comp]
    exact ((hz Y Z g hg0).symm.comp_left hf).trans
      ((hz X Y f hf).symm.comp_right (F.map_mem (hs Y Z hg)) (hF0 (hc hg0)))
  · have h : ChainDGCategory.d _ _ (tensorHom f g) = 0 := by
      rw [d_tensorHom g hf, hf0, hg, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    have h' : ChainDGCategory.d _ _ (tensorHom (s X X' f) (s Y Y' g)) = 0 := by
      rw [d_tensorHom _ (hs X X' hf), hc hf0, hc hg, map_zero, map_zero, LinearMap.zero_apply,
        smul_zero, add_zero]
    have h₁ := (closed B).comp_mem _ _ h (F.μ_mem X' Y').2
    have h₂ := (closed B).comp_mem _ _ (u.ν_mem X Y).2 h₁
    refine hi (hc h₂) h' ((hz _ _ _ h₂).trans ?_)
    have e : F.map (tensorHom (s X X' f) (s Y Y' g)) =
        u.ν X Y ≫ tensorHom (F.map (s X X' f)) (F.map (s Y Y' g)) ≫ F.μ X' Y' := by
      rw [F.μ_natural, ← Category.assoc, u.ν_μ, Category.id_comp]
    rw [e]
    exact .comp_left (u.ν_mem X Y).2 (.comp_right (((hz Y Y' g hg).symm.tensorHom_left hf hf0).trans
      ((hz X X' f hf0).symm.tensorHom_right (hF0 (hc hg)))) (F.μ_mem X' Y').1
        (F.μ_mem X' Y').2)

end StatementNotions.OpenModuli
