import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ForgetfulSquare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Kernel functors of twisted pullbacks

If a kernel on `W × A` is the pullback of a dualisable kernel on `V × A` along `π : W ⟶ V`,
twisted by a sheaf `M` on `W`, its functor is tensoring with `M`, pushforward along `π` and the
functor of the kernel on `V × A`.  A kernel functor also restricts along any map of the target,
and along a map of the source that is an equivalence on sheaves.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `LanglandsSpectral.RK1.areNaturallyEquivalent_kernel_twist`: twisted pullbacks.
* `LanglandsSpectral.RK1.areNaturallyEquivalent_kernel_restrict`: restriction.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

/-- Tensoring with `x` and then with `y` is tensoring with their tensor product. -/
theorem areNaturallyEquivalent_tensor_const_mul {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    {x y z : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (e : objColour x ⊗ objColour y ≅ objColour z) :
    AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const x) ≫ T) ≫ lift (𝟙 _) (SSet.const y) ≫ T)
      (lift (𝟙 _) (SSet.const z) ≫ T) := by
  let K : SSet.{u} := (underlying C.proj : SSet.{u})
  let c := Operators.constFunctor C K
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso hT (𝟙 K) (SSet.const x)
  obtain ⟨j⟩ := nonempty_diagramColour_tensor_iso hT (lift (𝟙 K) (SSet.const x) ≫ T)
    (SSet.const y)
  obtain ⟨l⟩ := nonempty_diagramColour_tensor_iso hT (𝟙 K) (SSet.const z)
  rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  refine nonempty_diagramColour_iso_iff.1 ⟨j.symm ≪≫
    (i.symm ≪≫ whiskerLeftIso _ (eqToIso (constFunctor_obj_objColour x).symm) ⊗ᵢ
      eqToIso (constFunctor_obj_objColour y).symm) ≪≫
    α_ (diagramColour (𝟙 K)) (c.obj (objColour x)) (c.obj (objColour y)) ≪≫
    whiskerLeftIso _ (Functor.Monoidal.μIso c _ _ ≪≫ c.mapIso e ≪≫
      eqToIso (constFunctor_obj_objColour z)) ≪≫ l⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- Sheaves of one class are joined by an invertible edge. -/
theorem exists_edge_of_sheafClass_eq {Y : Prestack k} {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass x = sheafClass y) : ∃ e : Edge x y, InfinityCat.IsInvertibleEdge e := by
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y)).property
  obtain ⟨i⟩ := sheafClass_eq_iff.1 h
  exact InfinityCat.exists_isInvertibleEdge_of_iso i

include hq in
/-- Tensoring with the pullback of a sheaf commutes with pullback. -/
theorem areNaturallyEquivalent_pullback_tensor_const {X Y : Prestack k} (f : X ⟶ Y)
    (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {S : (underlying (qcohMonoidal hq Y).proj : SSet.{u + 1}) ⊗
      underlying (qcohMonoidal hq Y).proj ⟶ underlying (qcohMonoidal hq Y).proj}
    (hS : (qcohMonoidal hq Y).IsTensorProduct S)
    {T : (underlying (qcohMonoidal hq X).proj : SSet.{u + 1}) ⊗
      underlying (qcohMonoidal hq X).proj ⟶ underlying (qcohMonoidal hq X).proj}
    (hT : (qcohMonoidal hq X).IsTensorProduct T) :
    AreNaturallyEquivalent
      (underlyingPullback f ≫ lift (𝟙 _) (SSet.const ((underlyingPullback f).app _ x)) ≫ T)
      ((lift (𝟙 _) (SSet.const x) ≫ S) ≫ underlyingPullback f) := by
  have h := areNaturallyEquivalent_lift_comp_tensor (C := qcohMonoidal hq Y)
    (D := qcohMonoidal hq X) (f := Prestack.pullback f) (isSymMonFunctor_pullback hq f) hS hT
    (𝟙 (QCoh Y : SSet.{u + 1})) (SSet.const x)
  rw [← Category.assoc (underlyingPullback f), comp_lift, Category.comp_id, SSet.comp_const]
  rw [Category.id_comp, SSet.const_comp] at h
  exact h

include hq in
/-- **The functor of a twisted pullback** is the twist, pushforward and the functor of the kernel
pulled back. -/
theorem areNaturallyEquivalent_kernel_twist {W V A : Prestack k} (hW : IsPerfectArtinStack W)
    (hV : IsPerfectArtinStack V) (π : W ⟶ V)
    {S : underlyingQCat (qcohMonoidal hq (Prestack.prod W A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod W A)) (isSymMonFunctor_pullback hq (prod.snd W A))) S)
    {S₀ : underlyingQCat (qcohMonoidal hq (Prestack.prod V A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod V A)) (isSymMonFunctor_pullback hq (prod.snd V A))) S₀)
    {P : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adjP : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq V)
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)) P)
    {Tw : (QCoh W : SSet.{u + 1}) ⊗ (QCoh W : SSet.{u + 1}) ⟶ (QCoh W : SSet.{u + 1})}
    (hTw : (qcohMonoidal hq W).IsTensorProduct Tw)
    {T : (QCoh (Prestack.prod W A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod W A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod W A) : SSet.{u + 1})} (hT :
      (qcohMonoidal hq (Prestack.prod W A)).IsTensorProduct T)
    {T₀ : (QCoh (Prestack.prod V A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod V A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod V A) : SSet.{u + 1})} (hT₀ :
      (qcohMonoidal hq (Prestack.prod V A)).IsTensorProduct T₀)
    (M : (QCoh W : SSet.{u + 1}) _⦋0⦌) (K : (QCoh (Prestack.prod W A) : SSet.{u + 1}) _⦋0⦌)
    {K₀ : (QCoh (Prestack.prod V A) : SSet.{u + 1}) _⦋0⦌}
    (hK₀ : IsDualisable (qcohProj (Prestack.prod V A)) K₀)
    (hK : sheafClass K = pullbackClass (prod.fst W A) (sheafClass M) *
      pullbackClass (prod.map π (𝟙 A)) (sheafClass K₀)) :
    AreNaturallyEquivalent
      (underlyingPullback (prod.fst W A) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)
      (((lift (𝟙 _) (SSet.const M) ≫ Tw) ≫ P.hom) ≫ underlyingPullback (prod.fst V A) ≫
        (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ (Prestack.prod W A)
  have := hQ A
  let K₁ := (underlyingPullback (prod.map π (𝟙 A))).app _ K₀
  obtain ⟨e, he⟩ := exists_edge_of_sheafClass_eq hq
    (x := (underlyingPullback (prod.map (𝟙 W) (𝟙 A))).app _ K₁) (y := K₁) (by
      rw [prod.map_id_id W A,
        underlyingPullback_id]
      rfl)
  have h₁ := areNaturallyEquivalent_kernel_forgetful hq hW hV (𝟙 A) π adjS adjS₀ adjP hT hT₀ K₁
    hK₀ e he
  rw [underlyingPullback_id] at h₁
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      ((CategoryTheory.Skeleton.toSkeleton_tensorObj _ _).trans
    (show sheafClass ((underlyingPullback (prod.fst W A)).app _ M) * sheafClass K₁ = sheafClass K by
      rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, ← hK]))
  have h₂ := ((areNaturallyEquivalent_tensor_const_mul (C := qcohMonoidal hq (Prestack.prod W A)) hT
    (x := (underlyingPullback (prod.fst W A)).app _ M) (y := K₁) (z := K) i).symm.comp_left
      (underlyingPullback (prod.fst W A))).comp_right S.hom
  have h₃ := (areNaturallyEquivalent_pullback_tensor_const hq (prod.fst W A) M hTw hT).comp_right
    ((lift (𝟙 _) (SSet.const K₁) ≫ T) ≫ S.hom)
  have h₄ := h₁.comp_left (lift (𝟙 _) (SSet.const M) ≫ Tw)
  simp only [Category.assoc, Category.comp_id] at h₁ h₂ h₃ h₄ ⊢
  exact h₂.trans (h₃.trans h₄)

include hq in
/-- A functor with an inverse equivalence as right adjoint. -/
theorem exists_adjunction_of_isEquivalence_pullback {W V : Prestack k} (π : W ⟶ V)
    (hπ : InfinityCat.IsEquivalence (underlyingPullback π)) :
    ∃ P : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq V),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq V)
        (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)) P) ∧
        AreNaturallyEquivalent (𝟙 (QCoh V : SSet.{u + 1}))
          (underlyingPullback π ≫ P.hom) := by
  obtain ⟨P, ⟨a⟩, -, ⟨i⟩, -⟩ := exists_adjoints_of_isEquivalence
    (Φ := underlyingFunctor (C := qcohMonoidal hq V) (D := qcohMonoidal hq W)
      (isSymMonFunctor_pullback hq π)) hπ
  exact ⟨P, (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩,
    areNaturallyEquivalent_of_isIso i.hom (hm := i.isIso_hom)⟩

include hq in
/-- **Restriction of a kernel functor**: followed by pullback along `u` it is the functor of the
kernel pulled back along `u`, after pullback along an equivalence of sources. -/
theorem areNaturallyEquivalent_kernel_restrict {W V A D : Prestack k}
    (hW : IsPerfectArtinStack W) (hV : IsPerfectArtinStack V) (u : A ⟶ D) (π : W ⟶ V)
    (hπ : InfinityCat.IsEquivalence (underlyingPullback π))
    {S : underlyingQCat (qcohMonoidal hq (Prestack.prod V D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod V D)) (isSymMonFunctor_pullback hq (prod.snd V D))) S)
    {S' : underlyingQCat (qcohMonoidal hq (Prestack.prod W A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod W A)) (isSymMonFunctor_pullback hq (prod.snd W A))) S')
    {T : (QCoh (Prestack.prod V D) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod V D) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod V D) : SSet.{u + 1})} (hT :
      (qcohMonoidal hq (Prestack.prod V D)).IsTensorProduct T)
    {T' : (QCoh (Prestack.prod W A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod W A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod W A) : SSet.{u + 1})} (hT' :
      (qcohMonoidal hq (Prestack.prod W A)).IsTensorProduct T')
    {K : (QCoh (Prestack.prod V D) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle (Prestack.prod V D) K)
    (K' : (QCoh (Prestack.prod W A) : SSet.{u + 1}) _⦋0⦌)
    (hK' : sheafClass K' = pullbackClass (prod.map π u) (sheafClass K)) :
    AreNaturallyEquivalent
      ((underlyingPullback (prod.fst V D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) ≫
        underlyingPullback u)
      (underlyingPullback π ≫ underlyingPullback (prod.fst W A) ≫
        (lift (𝟙 _) (SSet.const K') ≫ T') ≫ S'.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ A
  have := hQ V
  obtain ⟨S₁, adjS₁, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hV A
  obtain ⟨T₁, hT₁⟩ := exists_tensorProduct (qcohMonoidal hq (Prestack.prod V A))
  let K₁ := (underlyingPullback (prod.map (𝟙 V) u)).app _ K
  have hK₁ : IsDualisable (qcohProj (Prestack.prod V A)) K₁ :=
    IsLineBundle.isDualisable (isSymmetricMonoidal_qcoh _)
      (hK.pullback _)
  -- restriction along `u`
  obtain ⟨e, he⟩ := exists_edge_of_sheafClass_eq hq
    (x := (underlyingPullback (prod.map (𝟙 V) u)).app _ K)
    (y := (underlyingPullback (prod.map (𝟙 V) (𝟙 A))).app _ K₁) (by
      rw [prod.map_id_id V A,
        underlyingPullback_id]
      rfl)
  obtain ⟨P₀, ⟨adj₀⟩, hP₀⟩ := exists_adjunction_of_isEquivalence_pullback hq (𝟙 V)
    (by rw [underlyingPullback_id]; exact isEquivalence_of_isIso _)
  have h₁ := areNaturallyEquivalent_kernel_forgetful hq hV hV u (𝟙 V) adjS adjS₁ adj₀ hT hT₁ K
    hK₁ e he
  rw [underlyingPullback_id, Category.id_comp] at hP₀
  -- change of source
  obtain ⟨e', he'⟩ := exists_edge_of_sheafClass_eq hq
    (x := (underlyingPullback (prod.map (𝟙 W) (𝟙 A))).app _ K')
    (y := (underlyingPullback (prod.map π (𝟙 A))).app _ K₁) (by
      rw [prod.map_id_id W A,
        underlyingPullback_id, ← pullbackClass_sheafClass, ← pullbackClass_sheafClass,
        pullbackClass_pullbackClass,
        prod.map_map, Category.comp_id, Category.id_comp]
      exact hK')
  obtain ⟨P₁, ⟨adj₁⟩, hP₁⟩ := exists_adjunction_of_isEquivalence_pullback hq π hπ
  have h₂ := areNaturallyEquivalent_kernel_forgetful hq hW hV (𝟙 A) π adjS' adjS₁ adj₁ hT' hT₁ K'
    hK₁ e' he'
  rw [underlyingPullback_id] at h₂
  have h₃ := h₂.comp_left (underlyingPullback π)
  have h₄ := hP₁.comp_right (underlyingPullback (prod.fst V A) ≫
    (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S₁.hom)
  have h₅ := hP₀.symm.comp_right (underlyingPullback (prod.fst V A) ≫
    (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S₁.hom)
  simp only [Category.assoc, Category.comp_id, Category.id_comp] at h₁ h₃ h₄ h₅ ⊢
  exact h₁.trans (h₅.trans (h₄.trans h₃.symm))

end SatakeTheory.RankOne.LanglandsSpectral.RK1
