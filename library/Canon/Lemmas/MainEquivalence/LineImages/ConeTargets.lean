import Canon.Lemmas.MainEquivalence.ProjectiveLine.PuncturedLine

/-!
# Direct images from the complement of a section of a projective line

Let a functor be like inverse image to a projective line: fully faithful to both charts, and on
their intersection like inverse image to a punctured line.  If a part of the image of `V` has the
universal arrow to it, and the rest has a universal arrow to the image of `E`, then `E` is the
translate of `V` by two degrees.

## Main results

* `CategoryTheory.Triangulated.GluedPair.exists_bijective_add`: the maps between images.
* `CategoryTheory.Triangulated.GluedPair.nonempty_iso_shift`: the target of the universal arrow.
-/

noncomputable section

namespace CategoryTheory

open scoped TensorProduct in
/-- The action on the target of a map. -/
theorem ActionHom.tmul_one_smul {k A D C : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring D]
    [Algebra k D] [Category* C] [Preadditive C] [Linear k C] {X G : C} {ρ : D →ₐ[k] (End X)ᵐᵒᵖ}
    {α : A →ₐ[k] End G} (a : A) (x : ActionHom ρ α) : a ⊗ₜ[k] (1 : D) • x = (x ≫ α a : X ⟶ G) := by
  refine (action_tmul ρ α a 1 x).trans ?_
  rw [map_one]
  exact Category.id_comp _

open Category Limits Pretriangulated

/-- **An object is determined by the maps to one sum**: if the maps from `V` and from `E` to their
sum correspond to each other, compatibly with its endomorphisms, then `V` and `E` are isomorphic. -/
theorem nonempty_iso_of_equivariant {C : Type*} [Category* C] [HasZeroMorphisms C] {V E : C}
    [HasBinaryBiproduct V E] {Φ : (V ⟶ V ⊞ E) → (E ⟶ V ⊞ E)} (hΦ : Function.Bijective Φ)
    (h : ∀ x (t : V ⊞ E ⟶ V ⊞ E), Φ (x ≫ t) = Φ x ≫ t) : Nonempty (V ≅ E) := by
  obtain ⟨g, hg⟩ := hΦ.2 biprod.inr
  let f : E ⟶ V := Φ biprod.inl ≫ biprod.fst
  have h₁ : Φ biprod.inl = f ≫ biprod.inl := by
    have := h biprod.inl (biprod.fst ≫ biprod.inl)
    rw [biprod.inl_fst_assoc] at this
    exact this.trans (assoc _ _ _).symm
  have h₂ : g = (g ≫ biprod.snd) ≫ biprod.inr := hΦ.1 (by
    rw [assoc, h, hg, biprod.inr_snd_assoc])
  refine ⟨g ≫ biprod.snd, f, (cancel_mono (biprod.inl : V ⟶ V ⊞ E)).1 (hΦ.1 ?_),
    (cancel_mono (biprod.inr : E ⟶ V ⊞ E)).1 ?_⟩
  · have h₃ := h g (biprod.snd ≫ f ≫ biprod.inl)
    rw [hg, biprod.inr_snd_assoc, ← h₁] at h₃
    rw [id_comp, ← h₃, assoc, assoc, h₁]
  · have h₃ := h biprod.inl (biprod.fst ≫ g)
    rw [biprod.inl_fst_assoc, hg, h₁, assoc, biprod.inl_fst_assoc] at h₃
    rw [assoc, ← h₂, ← h₃, id_comp]

/-- Universal arrows in a square with two equivalences. -/
theorem Functor.IsUniversalArrowTo.exists_of_equiv {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {G : D ⥤ C} {G' : D' ⥤ C'} {K : C ⥤ C'} {U : D ⥤ D'}
    [K.IsEquivalence] [U.IsEquivalence] (e : G ⋙ K ≅ U ⋙ G') {M : C} {N : D'}
    {η : K.obj M ⟶ G'.obj N} (hη : G'.IsUniversalArrowTo η) {N' : D} (i : N ≅ U.obj N') :
    ∃ ζ : M ⟶ G.obj N', G.IsUniversalArrowTo ζ := by
  obtain ⟨ζ, hζ⟩ := K.map_surjective ((η ≫ G'.map i.hom) ≫ e.inv.app N')
  have h : K.map ζ ≫ e.hom.app N' = η ≫ G'.map i.hom := by
    rw [hζ, assoc, e.inv_hom_id_app]
    exact comp_id _
  refine ⟨ζ, (map_equivalence_iff e ζ).1 ?_⟩
  rw [h]
  exact (postcomp_iff i.hom η).2 hη

section

variable {C S : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* S] [Preadditive S]
  [HasShift S ℤ] {F : S ⥤ C} [F.Additive] [F.CommShift ℤ]

/-- **Maps from the cone of a universal arrow.**  If an object `A` has the universal arrow to the
image of `V`, then every map from this image is uniquely the sum of one from the cone and one in the
image of the functor. -/
theorem Functor.IsUniversalArrowTo.bijective_add {V : S} {A J : C} {a : A ⟶ F.obj V}
    {b : F.obj V ⟶ J} {d : J ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk a b d ∈ distTriang C)
    (ha : F.IsUniversalArrowTo a) (N : S) :
    Function.Bijective fun p : (V ⟶ N) × (J ⟶ F.obj N) => F.map p.1 + b ≫ p.2 := by
  have hab : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hda : d ≫ a⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have h0 {y : V ⟶ N} (hy : a ≫ F.map y = 0) : y = 0 :=
    (ha N).1 (hy.trans (by simp))
  refine ⟨fun p q h => ?_, fun φ => ?_⟩
  · have h₁ : F.map (p.1 - q.1) + b ≫ (p.2 - q.2) = 0 := by
      rw [F.map_sub, Preadditive.comp_sub, sub_add_sub_comm, sub_eq_zero]
      exact h
    have h₂ : p.1 - q.1 = 0 := h0 (by
      have := congrArg (a ≫ ·) h₁
      simpa [reassoc_of% hab] using this)
    rw [h₂, F.map_zero, zero_add] at h₁
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT (p.2 - q.2) h₁
    obtain ⟨y, hy⟩ := (ha.shift 1 N).2 g
    have h₃ : p.2 - q.2 = 0 := hg.trans (by
      change d ≫ g = 0
      rw [← hy]
      simp [reassoc_of% hda])
    exact Prod.ext (sub_eq_zero.1 h₂) (sub_eq_zero.1 h₃)
  · obtain ⟨y, hy⟩ := (ha N).2 (a ≫ φ)
    obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ _ hT (φ - F.map y)
      ((Preadditive.comp_sub ..).trans (sub_eq_zero.2 hy.symm))
    exact ⟨(y, f), (congrArg (F.map y + ·) hf.symm).trans (add_sub_cancel _ _)⟩

end

namespace Triangulated.GluedPair

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  (P : GluedPair R₀ R₁ S₀ S₁) [S₀.Additive] [S₁.Additive] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [R₀.CommShift ℤ] [R₁.CommShift ℤ] [R₀.IsTriangulated] [R₁.IsTriangulated] [R₀.IsLeftAdjoint]
  [R₁.IsLeftAdjoint] {S : Type*} [Category* S] [Preadditive S] [HasShift S ℤ] {F : S ⥤ C}
  [F.Additive] [F.CommShift ℤ] {V : S}

include P

/-- **Maps between pulled back objects** are uniquely the sum of one that is pulled back and of one
from the intersection, if those on the intersection are the sum of those that are pulled back and of
others. -/
theorem exists_bijective_add (h₀ : ∀ N, Function.Surjective fun y : V ⟶ N => R₀.map (F.map y))
    (h₁ : ∀ N, Function.Surjective fun y : V ⟶ N => R₁.map (F.map y)) {N N' : S}
    (h : ∀ y : V ⟶ N'⟦(1 : ℤ)⟧, S₀.map (R₀.map (F.map y)) = 0 → y = 0)
    {i : (V ⟶ N) → (S₀.obj (R₀.obj (F.obj V)) ⟶ S₀.obj (R₀.obj (F.obj N')))}
    (hi : Function.Bijective fun p : (V ⟶ N') × (V ⟶ N) => S₀.map (R₀.map (F.map p.1)) + i p.2) :
    ∃ g : (S₀.obj (R₀.obj (F.obj V)) ⟶ S₀.obj (R₀.obj (F.obj N'))) →
        (F.obj V ⟶ F.obj (N'⟦(1 : ℤ)⟧)),
      (∀ f (b : N' ⟶ N'), g (f ≫ S₀.map (R₀.map (F.map b))) = g f ≫ F.map (b⟦(1 : ℤ)⟧' )) ∧
      Function.Bijective fun p : (V ⟶ N'⟦(1 : ℤ)⟧) × (V ⟶ N) => F.map p.1 + g (i p.2) := by
  obtain ⟨g, -, hgN, hg, hg'⟩ := P.exists_connecting_of_surjective h₀ h₁ N'
  have h2 (y : V ⟶ N'⟦(1 : ℤ)⟧) (hy : ∃ x, g x = F.map y) : y = 0 :=
    h y (by rw [((hg' (F.map y)).2 hy).1, S₀.map_zero])
  refine ⟨g, hgN, fun p q e => ?_, fun φ => ?_⟩
  · have e' : g (i q.2 - i p.2) = F.map (p.1 - q.1) := by
      have e : F.map p.1 + g (i p.2) = F.map q.1 + g (i q.2) := e
      rw [map_sub, F.map_sub, sub_eq_sub_iff_add_eq_add, add_comm, ← e, add_comm]
    have h3 : p.1 = q.1 := sub_eq_zero.1 (h2 _ ⟨_, e'⟩)
    rw [h3, sub_self, F.map_zero] at e'
    obtain ⟨y, hy⟩ := (hg _).1 e'
    refine Prod.ext h3 (congrArg (fun r => r.2) (@hi.1 (y, p.2) (0, q.2) ?_))
    simp [hy]
  · obtain ⟨y, hy⟩ := h₀ _ (R₀.map φ)
    obtain ⟨y', hy'⟩ := h₁ _ (R₁.map φ)
    replace hy : R₀.map (F.map y) = R₀.map φ := hy
    replace hy' : R₁.map (F.map y') = R₁.map φ := hy'
    obtain rfl : y = y' := sub_eq_zero.1 (h _ ((cancel_mono (P.iso _).hom).1 (by
      have h₃ := P.natural (F.map y')
      have h₄ := P.natural φ
      rw [← hy, ← hy', ← h₃] at h₄
      rw [zero_comp, F.map_sub, R₀.map_sub, S₀.map_sub, Preadditive.sub_comp, h₄, sub_self])))
    obtain ⟨f, hf⟩ := (hg' (φ - F.map y)).1
      ⟨by rw [R₀.map_sub, hy, sub_self], by rw [R₁.map_sub, hy', sub_self]⟩
    obtain ⟨⟨z, x⟩, rfl⟩ := hi.2 f
    refine ⟨(y, x), ?_⟩
    have h₅ : g (S₀.map (R₀.map (F.map z))) = 0 := (hg _).2 ⟨z, rfl⟩
    rw [map_add, h₅, zero_add] at hf
    exact (congrArg (F.map y + ·) hf).trans (add_sub_cancel _ _)

/-- **The target of a universal arrow from a cone**: the translate of `V` by two degrees, if the
maps between images on the intersection are those of a punctured line, and `V` has the universal
arrow from the other term of the triangle. -/
theorem nonempty_iso_shift (h₀ : ∀ N, Function.Surjective fun y : V ⟶ N => R₀.map (F.map y))
    (h₁ : ∀ N, Function.Surjective fun y : V ⟶ N => R₁.map (F.map y))
    (hi : ∀ N : S, ∃ i : (V ⟶ N) → (S₀.obj (R₀.obj (F.obj V)) ⟶
        S₀.obj (R₀.obj (F.obj (N⟦(1 : ℤ)⟧)))),
      (∀ x (t : N ⟶ N), i (x ≫ t) = i x ≫ S₀.map (R₀.map (F.map (t⟦(1 : ℤ)⟧' )))) ∧
        Function.Bijective fun p : (V ⟶ N⟦(1 : ℤ)⟧) × (V ⟶ N) =>
          S₀.map (R₀.map (F.map p.1)) + i p.2)
    {A J : C} {a : A ⟶ F.obj V} {b : F.obj V ⟶ J} {d : J ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b d ∈ distTriang C) (ha : F.IsUniversalArrowTo a) [HasBinaryBiproducts S]
    {E : S} {η : J ⟶ F.obj E} (hη : F.IsUniversalArrowTo η) :
    Nonempty (V⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ E) := by
  let σ : S ⥤ S := shiftFunctor S (1 : ℤ) ⋙ shiftFunctor S (1 : ℤ)
  obtain ⟨E', ⟨e⟩⟩ : ∃ E' : S, Nonempty (E'⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ E) := ⟨_, ⟨σ.objObjPreimageIso E⟩⟩
  let N : S := V ⊞ E'
  obtain ⟨i', -, hi'⟩ := hi (N⟦(1 : ℤ)⟧)
  obtain ⟨i, hiN, hi⟩ := hi N
  obtain ⟨g, hgN, hg⟩ := P.exists_bijective_add h₀ h₁ (fun y hy => congrArg (fun r => r.1)
    (@hi'.1 (y, 0) (0, 0) (congrArg (· + i' 0) (by simpa using hy)))) hi
  have hb := ha.bijective_add hT (N⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧)
  -- the maps from the cone to the image of the sum
  let Ψ (x : V ⟶ N) := (Equiv.ofBijective _ hb).symm (g (i x))
  have hΨ (x : V ⟶ N) : F.map (Ψ x).1 + b ≫ (Ψ x).2 = g (i x) :=
    (Equiv.ofBijective _ hb).apply_symm_apply (g (i x))
  have hΨ' {x : V ⟶ N} {y f} (hx : F.map y + b ≫ f = g (i x)) : Ψ x = (y, f) :=
    hb.1 ((hΨ x).trans hx.symm)
  have hΨb : Function.Bijective fun x => (Ψ x).2 := by
    refine ⟨fun x x' (hx : (Ψ x).2 = (Ψ x').2) => ?_, fun f => ?_⟩
    · refine congrArg (fun r => r.2) (@hg.1 (-(Ψ x).1, x) (-(Ψ x').1, x') ?_)
      change F.map (-(Ψ x).1) + g (i x) = F.map (-(Ψ x').1) + g (i x')
      rw [← hΨ, ← hΨ, hx, F.map_neg, F.map_neg, neg_add_cancel_left, neg_add_cancel_left]
    · obtain ⟨⟨y, x⟩, hx⟩ := hg.2 (b ≫ f)
      replace hx : F.map y + g (i x) = b ≫ f := hx
      exact ⟨x, congrArg (fun r => r.2) (hΨ' (y := -y) (f := f) (by
        rw [← hx, F.map_neg, neg_add_cancel_left]))⟩
  let θ (t : E' ⟶ N) : J ⟶ F.obj (N⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) :=
    η ≫ F.map (e.inv ≫ σ.map t)
  have hθ : Function.Bijective θ := (hη _).comp (e.symm.homFromEquiv.symm.bijective.comp
    (Functor.FullyFaithful.map_bijective (.ofFullyFaithful σ) E' N))
  let Φ (x : V ⟶ N) := (Equiv.ofBijective θ hθ).symm (Ψ x).2
  have hΦ (x : V ⟶ N) : θ (Φ x) = (Ψ x).2 := (Equiv.ofBijective θ hθ).apply_symm_apply _
  have hΨt (x : V ⟶ N) (t : N ⟶ N) : (Ψ (x ≫ t)).2 = (Ψ x).2 ≫ F.map (σ.map t) :=
    congrArg (fun r => r.2) (hΨ' (y := (Ψ x).1 ≫ σ.map t) (by
      rw [hiN, F.map_comp, ← assoc, ← Preadditive.add_comp, hΨ]
      exact (hgN _ _).symm))
  obtain ⟨j⟩ := nonempty_iso_of_equivariant (V := V) (E := E') (Φ := Φ)
    ((Equiv.ofBijective θ hθ).symm.bijective.comp hΨb) fun x t => hθ.1 (by
      rw [hΦ, hΨt, ← hΦ]
      simp [θ])
  exact ⟨σ.mapIso j ≪≫ e⟩

end Triangulated.GluedPair

end CategoryTheory

end
