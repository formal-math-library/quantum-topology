/-
The family of Young objects under a change of the field.
-/
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.SUNTrace
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.YoungObject
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar

/-!
# The Young objects under a change of the field

Being non-zero with scalar endomorphisms, orthogonal and dominating, with invertible matrix of
invariants of the Hopf link, are properties of the family of Young objects that pass between a
field and an extension of it in both directions.

## Main definitions and results

* `SkeinStructure.GraphBasis.IsModularFamily`: the properties.
* `SkeinStructure.GraphBasis.IsModularFamily.of_extension`: to the smaller field.
* `SkeinStructure.GraphBasis.IsModularFamily.extend`: to the larger field.
-/

open CategoryTheory MonoidalCategory Homfly Functor.LaxMonoidal Functor.OplaxMonoidal Idempotents

universe w w'

noncomputable section

namespace SkeinStructure.GraphBasis

section Family

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The morphisms that factor through a member of the family of Young objects. -/
def factorSet (Γ : Set YoungDiagram) (A B : purifiedCouponSkein k N x s) : Set (A ⟶ B) :=
  {f | ∃ μ ∈ Γ, ∃ (a : A ⟶ (SUNSkeinCategory.young x s μ).obj)
    (b : (SUNSkeinCategory.young x s μ).obj ⟶ B), f = a ≫ b}

variable (N) in
/-- The Young objects of `Γ` are non-zero, have scalar endomorphisms, admit no non-zero morphisms
between two of them and dominate, and their Hopf links give an invertible matrix. -/
structure IsModularFamily (Γ : Set YoungDiagram) : Prop where
  /-- The empty word is not zero. -/
  unit_ne_zero : 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) ≠ 0
  /-- The members are not zero. -/
  ne_zero : ∀ μ ∈ Γ, 𝟙 ((SUNSkeinCategory.young (N := N) x s μ).obj) ≠ 0
  /-- The members have scalar endomorphisms. -/
  scalar : ∀ μ ∈ Γ,
    ∀ f : (SUNSkeinCategory.young (N := N) x s μ).obj ⟶ (SUNSkeinCategory.young x s μ).obj,
    ∃ c : k, f = c • 𝟙 _
  /-- The members are orthogonal. -/
  orth : ∀ μ ∈ Γ, ∀ ν ∈ Γ, μ ≠ ν →
    ∀ f : (SUNSkeinCategory.young (N := N) x s μ).obj ⟶ (SUNSkeinCategory.young x s ν).obj, f = 0
  /-- The members dominate the purified completion. -/
  dominates : ∀ A : purifiedCouponSkein k N x s, 𝟙 A ∈ Submodule.span k (factorSet x s Γ A A)
  /-- The matrix of Hopf links is invertible. -/
  det_ne_zero : ∀ S : Finset YoungDiagram, (∀ μ, μ ∈ S ↔ μ ∈ Γ) →
    open scoped Classical in
    (Matrix.of fun μ ν : S =>
      SUNSkeinCategory.hopfInvariant (k := k) (N := N) x s μ.1 ν.1).det ≠ 0

end Family

variable {K₁ : Type w} [Field K₁] {K₂ : Type w'} [Field K₂] (φ : K₁ →+* K₂) {N : ℕ}
  {x s : K₁ˣ} {Γ : Set YoungDiagram}
  (hy : ∀ μ ∈ Γ, Nonempty ((sunExtension (N := N) φ x s).obj ((SUNSkeinCategory.young x s μ).obj) ≅
    (SUNSkeinCategory.young (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) μ).obj))

include hy in
/-- The invariants of the Hopf link over the larger field are the images. -/
theorem hopfInvariant_map (hN : 0 < N) (hne : 𝟙 (𝟙_ (CouponSkeinCategory K₁ N x s)) ≠ 0)
    {μ ν : YoungDiagram} (hμ : μ ∈ Γ) (hν : ν ∈ Γ) :
    SUNSkeinCategory.hopfInvariant (k := K₂) (N := N) (Units.map (φ : K₁ →* K₂) x)
        (Units.map (φ : K₁ →* K₂) s) μ ν =
      φ (SUNSkeinCategory.hopfInvariant (k := K₁) (N := N) x s μ ν) := by
  obtain ⟨e⟩ := hy μ hμ
  obtain ⟨e'⟩ := hy ν hν
  obtain ⟨c, hc⟩ := exists_smul_id_sunUnit x s hN (TensorCat.sPairing
    (SUNSkeinCategory.purifiedTwist x s) (SUNSkeinCategory.young x s μ).obj
      (SUNSkeinCategory.young x s ν).obj)
  let _ := φ.toAlgebra
  have hne' : 𝟙 (𝟙_ (ExtendedSkein (N := N) φ x s)) ≠ 0 :=
    id_sunUnit_ne_zero _ _ (id_tensorUnit_ne_zero_of_hom (K₂ := K₂) x s hne)
  rw [SUNSkeinCategory.hopfInvariant_eq, SUNSkeinCategory.hopfInvariant_eq,
    ← TensorCat.sPairing_congr _ e e',
    TensorCat.sPairing_map (sunExtension φ x s) (preservesTwist_sunExtension φ x s), hc,
    map_smul_id_eq, TensorCat.endScalar_smul_id K₂ hne',
    TensorCat.endScalar_smul_id K₁ (id_sunUnit_ne_zero x s hne)]

include hy in
/-- The matrix of Hopf links over the larger field is the image. -/
theorem det_hopfInvariant_map (hN : 0 < N) (hne : 𝟙 (𝟙_ (CouponSkeinCategory K₁ N x s)) ≠ 0)
    (S : Finset YoungDiagram) (hS : ∀ μ, μ ∈ S ↔ μ ∈ Γ) :
    open scoped Classical in
    (Matrix.of fun μ ν : S => SUNSkeinCategory.hopfInvariant (k := K₂) (N := N)
        (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) μ.1 ν.1).det =
      φ (Matrix.of fun μ ν : S =>
        SUNSkeinCategory.hopfInvariant (k := K₁) (N := N) x s μ.1 ν.1).det := by
  classical
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun μ ν =>
    hopfInvariant_map φ hy hN hne ((hS _).1 μ.2) ((hS _).1 ν.2))

/-- Composites of combinations of images are combinations of images of composites. -/
theorem comp_mem_span_image {A B D : purifiedCouponSkein K₁ N x s} (S : Set (A ⟶ D))
    (hS : ∀ (a : A ⟶ B) (b : B ⟶ D), a ≫ b ∈ S)
    (f : (sunExtension φ x s).obj A ⟶ (sunExtension φ x s).obj B)
    (g : (sunExtension φ x s).obj B ⟶ (sunExtension φ x s).obj D) :
    f ≫ g ∈ Submodule.span K₂ ((fun u : A ⟶ D => (sunExtension φ x s).map u) '' S) := by
  have hf := (span_range_sunExtension φ x s A B).symm ▸
    (Submodule.mem_top : f ∈ (⊤ : Submodule K₂ _))
  have hg := (span_range_sunExtension φ x s B D).symm ▸
    (Submodule.mem_top : g ∈ (⊤ : Submodule K₂ _))
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b, rfl⟩ := hg
      exact Submodule.subset_span ⟨a ≫ b, hS a b, Functor.map_comp _ _ _⟩
    | zero => rw [Limits.comp_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [Preadditive.comp_add]; exact add_mem h h'
    | smul r _ _ h => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r h
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add _ _ _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | smul r _ _ h => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r h

include hy in
/-- **The properties pass to the smaller field.** -/
theorem IsModularFamily.of_extension (hN : 0 < N)
    (hne : 𝟙 (𝟙_ (CouponSkeinCategory K₁ N x s)) ≠ 0)
    (h : IsModularFamily N (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) Γ) :
    IsModularFamily N x s Γ where
  unit_ne_zero := hne
  ne_zero μ hμ h0 := by
    obtain ⟨e⟩ := hy μ hμ
    refine h.ne_zero μ hμ ?_
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← (sunExtension φ x s).map_id, h0,
      Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  scalar μ hμ f := by
    obtain ⟨e⟩ := hy μ hμ
    obtain ⟨c, hc⟩ := h.scalar μ hμ (e.inv ≫ (sunExtension φ x s).map f ≫ e.hom)
    have hmem : f ∈ Submodule.span K₁ {𝟙 ((SUNSkeinCategory.young x s μ).obj)} := by
      refine mem_span_of_sunExtension_map_mem_span x s φ hN hne f _ ?_
      rw [Set.image_singleton, Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      have h' := congrArg (fun u => e.hom ≫ u ≫ e.inv) hc
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul] at h'
      rw [h', CategoryTheory.Functor.map_id]
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hmem
    exact ⟨d, hd.symm⟩
  orth μ hμ ν hν hne' f := by
    obtain ⟨e⟩ := hy μ hμ
    obtain ⟨e'⟩ := hy ν hν
    have h0 := h.orth μ hμ ν hν hne' (e.inv ≫ (sunExtension φ x s).map f ≫ e'.hom)
    have := sunExtension_faithful (N := N) φ x s hN hne
    apply (sunExtension φ x s).map_injective
    rw [Functor.map_zero, ← cancel_mono e'.hom, ← cancel_epi e.inv, Limits.zero_comp,
      Limits.comp_zero]
    exact h0
  dominates A := by
    refine mem_span_of_sunExtension_map_mem_span x s φ hN hne _ _ ?_
    rw [CategoryTheory.Functor.map_id]
    refine Submodule.span_le.2 ?_ (h.dominates ((sunExtension φ x s).obj A))
    rintro _ ⟨μ, hμ, a, b, rfl⟩
    obtain ⟨e⟩ := hy μ hμ
    have h' := comp_mem_span_image φ (factorSet x s Γ A A)
      (fun a' b' => ⟨μ, hμ, a', b', rfl⟩) (a ≫ e.inv) (e.hom ≫ b)
    rwa [Category.assoc, Iso.inv_hom_id_assoc] at h'
  det_ne_zero S hS h0 := by
    classical
    refine h.det_ne_zero S hS ?_
    rw [det_hopfInvariant_map φ hy hN hne S hS, h0, map_zero]

include hy in
/-- **The properties pass to the larger field.** -/
theorem IsModularFamily.extend (hN : 0 < N) (h : IsModularFamily N x s Γ) :
    IsModularFamily N (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) Γ where
  unit_ne_zero := by
    let _ := φ.toAlgebra
    exact id_tensorUnit_ne_zero_of_hom (K₂ := K₂) x s h.unit_ne_zero
  ne_zero μ hμ h0 := by
    obtain ⟨e⟩ := hy μ hμ
    have := sunExtension_faithful (N := N) φ x s hN h.unit_ne_zero
    refine h.ne_zero μ hμ ((sunExtension φ x s).map_injective ?_)
    rw [CategoryTheory.Functor.map_id, Functor.map_zero, ← e.hom_inv_id,
      ← Category.comp_id e.hom, h0, Limits.comp_zero, Limits.zero_comp]
  scalar μ hμ f := by
    obtain ⟨e⟩ := hy μ hμ
    suffices h' : ∀ g, g ∈ Submodule.span K₂
        {𝟙 ((sunExtension φ x s).obj ((SUNSkeinCategory.young x s μ).obj))} by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h' (e.hom ≫ f ≫ e.inv))
      refine ⟨c, ?_⟩
      have hc' := congrArg (fun u => e.inv ≫ u ≫ e.hom) hc.symm
      simpa using hc'
    intro g
    have hg := (span_range_sunExtension φ x s _ _).symm ▸
      (Submodule.mem_top : g ∈ (⊤ : Submodule K₂ _))
    refine Submodule.span_le.2 ?_ hg
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := h.scalar μ hμ a
    dsimp only
    rw [sunExtension_map_smul, CategoryTheory.Functor.map_id]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  orth μ hμ ν hν hne' f := by
    obtain ⟨e⟩ := hy μ hμ
    obtain ⟨e'⟩ := hy ν hν
    suffices h' : e.hom ≫ f ≫ e'.inv = 0 by
      rw [← cancel_mono e'.inv, ← cancel_epi e.hom, h', Limits.zero_comp, Limits.comp_zero]
    have hg := (span_range_sunExtension φ x s _ _).symm ▸
      (Submodule.mem_top : e.hom ≫ f ≫ e'.inv ∈ (⊤ : Submodule K₂ _))
    refine Submodule.mem_bot K₂ |>.1 (Submodule.span_le.2 ?_ hg)
    rintro _ ⟨a, rfl⟩
    rw [h.orth μ hμ ν hν hne' a]
    exact (Submodule.mem_bot K₂).2 (Functor.map_zero _ _ _)
  dominates B := by
    obtain ⟨⟨⟨⟨u⟩⟩, p, hp⟩⟩ := B
    let P₂ : ExtendedCompletion (N := N) φ x s :=
      TensorCat.idempotentCompletion.mk ⟨⟨u⟩⟩ p hp
    let A₁ : completedCouponSkein K₁ N x s :=
      TensorCat.idempotentCompletion.mk
        ((CouponSkeinCategory.inclusion x s).obj (TensorCat.WithCoupons.ends u)) (𝟙 _)
        (Category.id_comp _)
    let A : purifiedCouponSkein K₁ N x s := (sunNegligibleIdeal K₁ N x s).quotientFunctor.obj A₁
    let B : ExtendedSkein (N := N) φ x s := (extendedIdeal φ x s).quotientFunctor.obj P₂
    change 𝟙 B ∈ Submodule.span K₂ (factorSet _ _ Γ B B)
    let i₀ : P₂ ⟶ (completedExtension φ x s).obj A₁ :=
      ⟨p, by
        change p ≫ p ≫ ((completedExtension φ x s).obj A₁).p = p
        refine (congrArg (fun q => p ≫ p ≫ q) ((couponExtension φ x s).map_id _)).trans ?_
        exact (congrArg (fun q => p ≫ q) (Category.comp_id p)).trans hp⟩
    let r₀ : (completedExtension φ x s).obj A₁ ⟶ P₂ :=
      ⟨p, by
        change ((completedExtension φ x s).obj A₁).p ≫ p ≫ p = p
        refine (congrArg (fun q => q ≫ p ≫ p) ((couponExtension φ x s).map_id _)).trans ?_
        exact (Category.id_comp (p ≫ p)).trans hp⟩
    let i : B ⟶ (sunExtension φ x s).obj A := (extendedIdeal φ x s).quotientFunctor.map i₀
    let r : (sunExtension φ x s).obj A ⟶ B := (extendedIdeal φ x s).quotientFunctor.map r₀
    have hir : i ≫ (sunExtension φ x s).map (𝟙 A) ≫ r = 𝟙 B := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact ((extendedIdeal φ x s).quotientFunctor.map_comp _ _).symm.trans
        ((congrArg _ (Karoubi.hom_ext _ _ hp : i₀ ≫ r₀ = 𝟙 P₂)).trans
          ((extendedIdeal φ x s).quotientFunctor.map_id _))
    rw [← hir]
    refine Submodule.span_induction (p := fun u _ => i ≫ (sunExtension φ x s).map u ≫ r ∈
      Submodule.span K₂ (factorSet _ _ Γ B B)) ?_ ?_ ?_ ?_ (h.dominates A)
    · rintro _ ⟨μ, hμ, a, b, rfl⟩
      obtain ⟨e⟩ := hy μ hμ
      refine Submodule.subset_span ⟨μ, hμ, i ≫ (sunExtension φ x s).map a ≫ e.hom,
        e.inv ≫ (sunExtension φ x s).map b ≫ r, ?_⟩
      simp
    · rw [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
      exact add_mem ha hb
    · intro c a _ ha
      rw [sunExtension_map_smul, Linear.smul_comp, Linear.comp_smul]
      exact Submodule.smul_mem _ _ ha
  det_ne_zero S hS := by
    classical
    rw [det_hopfInvariant_map φ hy hN h.unit_ne_zero S hS]
    exact (map_ne_zero φ).2 (h.det_ne_zero S hS)

end SkeinStructure.GraphBasis

end
