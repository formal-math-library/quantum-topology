import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PointImages

/-!
# The torus step at a point

Let `S = A × L`, and let an arrow `t` of direct images be given by an arrow `α` on `A × W`, an
isomorphism `φ` with a product with a kernel and an arrow `x` to a sheaf from `S`.  If `t` is
bijective on arrows from the unit at a point of `W`, then so is the arrow of sheaves on `S` that the
values of `φ` and `x` at this point give.

## Main results

* `SatakeTheory.MainEquivalence.bijective_comp_kernelAt`: the torus step at a point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral Functor.OplaxMonoidal
open SatakeTheory.CoarseFunctor (atPoint)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Isomorphisms with products, followed by an arrow of the second factor. -/
theorem ActedSheaf.pullbackTensorIso_hom_comp {Q P : Prestack k} {H : Type*} [Group H]
    {t : H → (P ⟶ P)} {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)} {s : H → (Q ⟶ Q)}
    {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {p : Q ⟶ P} {hp : ∀ σ, s σ ≫ p = p ≫ t σ}
    {M N : ActedSheaf ht} {J C K : ActedSheaf hs} (θ : (M.pullback hs p hp).obj ≅ J.obj)
    (φ : (N.pullback hs p hp).obj ≅ (C.tensor K).obj) {N' D D' R : sheafColours Q}
    (x : C.obj ⟶ N') (q : J.obj ⊗ N' ≅ D) (r : D ≅ D') (m : D' ⊗ K.obj ≅ R) :
    (pullbackTensorIso θ φ).hom ≫ ((J.obj ◁ x ≫ q.hom) ≫ r.hom) ▷ K.obj ≫ m.hom =
      δ (colourPullback p) M.obj N.obj ≫ (θ.hom ⊗ₘ φ.hom ≫ x ▷ K.obj) ≫
        ((α_ J.obj N' K.obj).symm ≪≫ whiskerRightIso (q ≪≫ r) K.obj ≪≫ m).hom :=
  (Category.assoc _ _ _).trans (congrArg (δ (colourPullback p) M.obj N.obj ≫ ·)
    (tensorHom_comp_associator_inv_comp θ.hom φ.hom x q.hom r.hom m.hom))

variable {A L S V W : Prestack k} {p : S ⟶ A} {b : S ⟶ L} [IsIso (prod.lift p b)]
  {K : sheafColours (prod L V)} {f : W ⟶ V} {H : Type*} [Group H] {s : H → (W ⟶ W)}
  {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {c : ActedObject (fun σ => sheafPullback (prod.map (𝟙 S) (s σ)))
    fun σ τ => sheafPullback_of_comp (prodMap_of_comp S (hs σ τ))}
  {hf : ∀ σ, s σ ≫ f = f} {E : sheafColours A} {N : qcohHo.obj (op S)} {a : A ⟶ S}

section Values

variable {p₀ : prod A (prod L (point k)) ⟶ S}
  (hp₀ : p₀ = overFactors p b (point k) ≫ prod.fst S (point k))

/-- The arrow to the product with a kernel is a product of arrows, up to an isomorphism of the
target. -/
theorem exists_timesKernelArrow_eq
    {φ : (ActedSheaf.overProduct hs L (ActedSheaf.alongFirst a hs c)).obj ≅
      ((ActedSheaf.overFactors p b hs c).tensor (ActedSheaf.ofKernel hs hf A K)).obj}
    (x : c.obj ⟶ (sheafPullback (prod.fst S W)).obj N) {M : sheafColours W}
    (α : (colourPullback (prod.snd A W)).obj M ⟶
      (ActedSheaf.timesFst hs (ActedSheaf.alongFirst a hs c) E).obj) :
    ∃ (J : sheafColours (prod A (prod L W)))
      (j : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj
        (ActedSheaf.ofBase (ht := fun σ τ => prodMap_of_comp A (hs σ τ))
          (fun σ => prodMap_fst A (s σ)) E).obj ≅ J)
      (m : J ⊗ ((colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (toPoint W)))).obj
        ((colourPullback p₀).obj ((toSheafColours S).obj N)) ⊗
          (ActedSheaf.ofKernel hs hf A K).obj) ≅
        (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
          ((kernelTensorOver (toPoint V) K A).obj
            ((colourPullback (prod.fst A (prod L (point k)))).obj E ⊗
              (colourPullback p₀).obj ((toSheafColours S).obj N)))),
      ActedSheaf.timesKernelArrow hs c hf φ hp₀ x α =
        restrictImage (u := prod.map (𝟙 A) (prod.snd L W)) (p := prod.snd A W)
          (p' := prod.snd A (prod L W) ≫ prod.snd L W) (prod.map_snd _ _) α ≫
            δ (colourPullback (prod.map (𝟙 A) (prod.snd L W))) _ _ ≫
              (j.hom ⊗ₘ (φ.hom ≫ ActedSheaf.overFactorsArrow hs c hp₀ x ▷ _)) ≫ m.hom := by
  have h := ActedSheaf.pullbackTensorIso_hom_comp
    (M := ActedSheaf.ofBase (fun σ => prodMap_fst A (s σ)) E)
    (J := ActedSheaf.ofBase (fun σ => map_map_toPoint (s σ))
      ((colourPullback (prod.fst A (prod L (point k)))).obj E))
    (eqToIso (ActedSheaf.colourPullback_fst_eq (prodMap_fst A _) E)) φ
    (ActedSheaf.overFactorsArrow hs c hp₀ x) (Functor.Monoidal.μIso (colourPullback _) _ _)
    (eqToIso (Functor.congr_obj (colourPullback_of_comp (map_map_toPoint f)) _).symm)
    (Functor.Monoidal.μIso (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))) _ _)
  exact ⟨_, _, _, congrArg (_ ≫ ·) h⟩

/-- The value at a point of an arrow to a sheaf from `S`, by its inverse image. -/
theorem exists_eqToHom_comp_valueOver (τ : point k ⟶ W)
    (x : c.obj ⟶ (sheafPullback (prod.fst S W)).obj N)
    (h : (colourPullback (factorsAt p b τ)).obj (ActedSheaf.overFactors p b hs c).obj =
      (toSheafColours S).obj ((sheafPullback (atPoint S τ)).obj c.obj)) :
    ∃ h', eqToHom h ≫ valueOver τ x = (colourPullback (factorsAt p b τ)).map
      (ActedSheaf.overFactorsArrow hs c hp₀ x) ≫ eqToHom h' := by
  have e : (toSheafColours (prod S W) ⋙ colourPullback (overFactors p b W)) ⋙
      colourPullback (factorsAt p b τ) = sheafPullback (atPoint S τ) ⋙ toSheafColours S := by
    rw [sheafPullback_comp_toSheafColours, Functor.assoc,
      colourPullback_of_comp (factorsAt_overFactors p b τ)]
  exact exists_eqToHom_comp_map_of_square e x (pullback_atPoint_fst τ N) _ h

/-- The value at a point of an arrow to a product with a kernel, followed by an arrow to a sheaf
from `S`. -/
theorem exists_kernelAt_comp_valueOver (τ : point k ⟶ W)
    (φ : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj (ActedSheaf.alongFirst a hs c).obj ⟶
      (ActedSheaf.overFactors p b hs c).obj ⊗ (ActedSheaf.ofKernel hs hf A K).obj)
    (x : c.obj ⟶ (sheafPullback (prod.fst S W)).obj N) :
    ∃ l : (colourPullback (factorsAt p b τ)).obj
        ((colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (toPoint W)))).obj
          ((colourPullback p₀).obj ((toSheafColours S).obj N)) ⊗
            (ActedSheaf.ofKernel hs hf A K).obj) ≅ (toSheafColours S).obj N ⊗
              (colourPullback b).obj ((colourPullback (atPoint L (τ ≫ f))).obj K),
      kernelAt τ φ ≫ valueOver τ x ▷ _ =
        (eqToHom (colourPullback_obj_eq (factorsAt_comp p b τ).symm _) ≫
          (colourPullback (factorsAt p b τ)).map
            (φ ≫ ActedSheaf.overFactorsArrow hs c hp₀ x ▷ _)) ≫ l.hom := by
  obtain ⟨h', hx⟩ := exists_eqToHom_comp_valueOver hp₀ τ x
    (Functor.congr_obj (colourPullback_of_comp (factorsAt_overFactors p b τ)) _)
  have h : (colourPullback (factorsAt p b τ)).obj (ActedSheaf.ofKernel hs hf A K).obj =
      (colourPullback b).obj ((colourPullback (atPoint L (τ ≫ f))).obj K) :=
    (congrArg (colourPullback (factorsAt p b τ)).obj
      (Functor.congr_obj (colourPullback_of_comp rfl) K)).trans
        (colourPullback_obj_eq (factorsAt_kernel p b τ f) K)
  exact ⟨_, comp_whiskerRight_of_comp (colourPullback (factorsAt p b τ)) φ _ _
    (eqToIso h) (eqToIso h') hx⟩

end Values

/-- **The torus step at a point** of `W`. -/
theorem bijective_comp_kernelAt (τ : point k ⟶ W) (hA : IsPerfectArtinStack A)
    (hL : IsPerfectArtinStack L)
    {φ : (ActedSheaf.overProduct hs L (ActedSheaf.alongFirst a hs c)).obj ≅
      ((ActedSheaf.overFactors p b hs c).tensor (ActedSheaf.ofKernel hs hf A K)).obj}
    {p₀ : prod A (prod L (point k)) ⟶ S}
    (hp₀ : p₀ = overFactors p b (point k) ≫ prod.fst S (point k))
    {x : c.obj ⟶ (sheafPullback (prod.fst S W)).obj N} {M : sheafColours W}
    {α : (colourPullback (prod.snd A W)).obj M ⟶
      (ActedSheaf.timesFst hs (ActedSheaf.alongFirst a hs c) E).obj}
    (hα : IsDirectImage _ α) {P : sheafColours V}
    {ε : (colourPullback (prod.snd A (prod L V) ≫ prod.snd L V)).obj P ⟶
      (kernelTensorOver (toPoint V) K A).obj
        ((colourPullback (prod.fst A (prod L (point k)))).obj E ⊗
          (colourPullback p₀).obj ((toSheafColours S).obj N))} (hε : IsDirectImage _ ε)
    {t : M ⟶ (colourPullback f).obj P}
    (ht : (colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).map t ≫
      pullImage (map_map_snd_snd f) ε = ActedSheaf.timesKernelArrow hs c hf φ hp₀ x α)
    (h : Function.Bijective fun g : 𝟙_ _ ⟶ (colourPullback τ).obj M =>
      g ≫ (colourPullback τ).map t) :
    Function.Bijective fun g : 𝟙_ (sheafColours A) ⟶
        (colourPullback (atPoint A τ)).obj (ActedSheaf.alongFirst a hs c).obj ⊗ E =>
      (colourPullback p).map g ≫ δ (colourPullback p) _ _ ≫
        (kernelAt τ φ.hom ≫ valueOver τ x ▷ _) ▷ (colourPullback p).obj E := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square (factorsAt_comp p b τ)
  have he' (X) : e.inv.app X = eqToHom (colourPullback_obj_eq (factorsAt_comp p b τ).symm X) := by
    rw [← cancel_epi (e.hom.app X), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
  obtain ⟨l, hl⟩ := exists_kernelAt_comp_valueOver hp₀ τ φ.hom x
  obtain ⟨J, j, q, hq⟩ := exists_timesKernelArrow_eq hp₀ x α (φ := φ)
  have hE : (colourPullback (atPoint A τ)).obj ((colourPullback (prod.fst A W)).obj E) = E :=
    colourPullback_obj_eq_self (prod.lift_fst _ _) E
  obtain ⟨m, n, hmn⟩ := exists_iso_map_comp_δ e
    (B := (ActedSheaf.ofBase (ht := fun σ τ => prodMap_of_comp A (hs σ τ))
      (fun σ => prodMap_fst A (s σ)) E).obj) (eqToIso hE) j
    (φ.hom ≫ ActedSheaf.overFactorsArrow hs c hp₀ x ▷ _) q
  have key := bijective_map_comp hA τ hL e he' α (hε.pullImage_snd_snd f hA hL) _ (ht.trans hq) h
  refine bijective_of_map_comp (Functor.Monoidal.εIso (colourPullback (toPoint A)))
    (hα.atPoint hA τ _) m n (whiskerRightIso l _) key fun g => ?_
  refine Eq.trans ?_ (congrArg (· ≫ (whiskerRightIso l _).hom) (hmn g))
  simp only [hl, he', whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rfl

end SatakeTheory.MainEquivalence

end
