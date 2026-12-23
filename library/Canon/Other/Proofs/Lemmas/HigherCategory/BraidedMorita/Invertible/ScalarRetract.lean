import Canon.Other.Proofs.Category.Center.Dual
import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Scalars
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductComparisons

/-!
# Retracts of vector spaces in the centre of a product of tensor categories

Let `proj : C × D ⥤ X` be a monoidal functor which is a Deligne–Kelly product, and let
`Z` and `W` be central objects of `C` and `D`. If the images of `Z` and of `W` are isomorphic
compatibly with the crossings, and some cocontinuous functor from `D` to vector spaces is non-zero
at the unit, then `Z` is a retract, in the centre of `C`, of a vector space. Such a retraction
passes to the image of `Z` in the centre of `X`.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  (P : C × D ⥤ T) [P.Monoidal]

/-- The crossing of a pair is natural in the central objects. -/
@[reassoc]
lemma pairCrossing_naturality {Z Z' : DrinfeldCenter C} {W W' : DrinfeldCenter D} (f : Z ⟶ Z')
    (g : W ⟶ W') (p : C × D) :
    P.map (f.f ×ₘ g.f) ▷ P.obj p ≫ pairCrossing P Z' W' p =
      pairCrossing P Z W p ≫ P.obj p ◁ P.map (f.f ×ₘ g.f) := by
  have h : ((f.f ×ₘ g.f) ▷ p) ≫ Prod.mkHom (Z'.2.β p.1).hom (W'.2.β p.2).hom =
      Prod.mkHom (Z.2.β p.1).hom (W.2.β p.2).hom ≫ p ◁ (f.f ×ₘ g.f) :=
    Prod.ext (f.comm p.1) (g.comm p.2)
  rw [pairCrossing, pairCrossing, μ_natural_left_assoc, ← P.map_comp_assoc, h, P.map_comp_assoc,
    Category.assoc, Category.assoc, δ_natural_right]

/-- The crossing of the unit pair is that of the unit. -/
lemma pairCrossing_unit (p : C × D) :
    pairCrossing P (𝟙_ _) (𝟙_ _) p ≫ P.obj p ◁ η P =
      η P ▷ P.obj p ≫ (λ_ (P.obj p)).hom ≫ (ρ_ (P.obj p)).inv := by
  change (μ P (𝟙_ (C × D)) p ≫ P.map ((λ_ p).hom ≫ (ρ_ p).inv) ≫ δ P p (𝟙_ _)) ≫ _ = _
  simp [← Functor.map_comp_assoc]

end

section

variable {T : Type u₁} [Category.{v₁} T] [MonoidalCategory T] {q a b c : T} {σa : a ⊗ q ⟶ q ⊗ a}
  {σb : b ⊗ q ⟶ q ⊗ b} {σc : c ⊗ q ⟶ q ⊗ c}

/-- Morphisms commuting with crossings compose. -/
private lemma crossing_comp {f : a ⟶ b} {g : b ⟶ c} (hf : f ▷ q ≫ σb = σa ≫ q ◁ f)
    (hg : g ▷ q ≫ σc = σb ≫ q ◁ g) : (f ≫ g) ▷ q ≫ σc = σa ≫ q ◁ (f ≫ g) := by
  rw [comp_whiskerRight, Category.assoc, hg, reassoc_of% hf, MonoidalCategory.whiskerLeft_comp]

/-- The inverse of an isomorphism commuting with crossings does so. -/
private lemma crossing_inv (e : a ≅ b) (h : e.hom ▷ q ≫ σb = σa ≫ q ◁ e.hom) :
    e.inv ▷ q ≫ σa = σb ≫ q ◁ e.inv := by
  rw [← cancel_epi (e.hom ▷ q), hom_inv_whiskerRight_assoc, reassoc_of% h, whiskerLeft_hom_inv,
    Category.comp_id]

/-- Crossings followed by a natural morphism are natural. -/
private lemma crossing_natural {a' b' : T} {σa' : a' ⊗ q ⟶ q ⊗ a'} {u : a ⟶ a'} {z : b ⟶ b'}
    {f : a ⟶ b} {f' : a' ⟶ b'} (hu : u ▷ q ≫ σa' = σa ≫ q ◁ u) (h : u ≫ f' = f ≫ z) :
    u ▷ q ≫ σa' ≫ q ◁ f' = (σa ≫ q ◁ f) ≫ q ◁ z := by
  rw [reassoc_of% hu, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, h]

/-- A natural morphism followed by crossings is natural. -/
private lemma natural_crossing {a' b' : T} {σb' : b' ⊗ q ⟶ q ⊗ b'} {u : a ⟶ a'} {z : b ⟶ b'}
    {f : a ⟶ b} {f' : a' ⟶ b'} (hz : z ▷ q ≫ σb' = σb ≫ q ◁ z) (h : u ≫ f' = f ≫ z) :
    u ▷ q ≫ f' ▷ q ≫ σb' = (f ▷ q ≫ σb) ≫ q ◁ z := by
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, hz, Category.assoc]

/-- An isomorphism commutes with a crossing and its conjugate. -/
private lemma crossing_conj (e : a ≅ b) (σ : b ⊗ q ⟶ q ⊗ b) :
    e.hom ▷ q ≫ σ = (e.hom ▷ q ≫ σ ≫ q ◁ e.inv) ≫ q ◁ e.hom := by
  simp

omit [MonoidalCategory T] in
/-- A composite of retractions, conjugated by isomorphisms, is a retraction. -/
private lemma retract_conj {d : T} (l : a ≅ b) (w : c ≅ d) {f : b ⟶ d} {g : d ⟶ b}
    (h : f ≫ g = 𝟙 b) : (l.hom ≫ f ≫ w.inv) ≫ w.hom ≫ g ≫ l.inv = 𝟙 a := by
  simp [reassoc_of% h]

omit [MonoidalCategory T] in
/-- Squares over the two ends of a morphism paste to one. -/
private lemma paste {S₁ S₂ T₁ T₂ U₁ U₂ V₁ V₂ : T} {A : S₁ ⟶ S₂} {t : S₁ ⟶ T₁} {t' : S₂ ⟶ T₂}
    {F : T₁ ⟶ T₂} {K : T₁ ⟶ V₁} {K' : T₂ ⟶ V₂} {c : S₁ ⟶ U₁} {c' : S₂ ⟶ U₂} {B : U₁ ⟶ U₂}
    {l : U₁ ⟶ V₁} {l' : U₂ ⟶ V₂} {g : V₁ ⟶ V₂} (hA : A ≫ t' = t ≫ F)
    (hB : B ≫ l' = l ≫ g) (hc : A ≫ c' = c ≫ B) (h₁ : t ≫ K = c ≫ l) (h₂ : t' ≫ K' = c' ≫ l') :
    t ≫ F ≫ K' = t ≫ K ≫ g := by
  rw [← reassoc_of% hA, h₂, reassoc_of% hc, hB, reassoc_of% h₁]

omit [MonoidalCategory T] in
/-- Two chains of morphisms whose squares commute agree. -/
private lemma chain_eq {X₀ X₁ X₂ X₃ X₄ X₅ X₆ Y₀ Y₁ Y₂ : T} {m : X₀ ⟶ X₁} {e : X₁ ⟶ X₂}
    {r : X₂ ⟶ X₃} {i : X₃ ⟶ X₄} {j : X₄ ⟶ X₃} {f : X₃ ⟶ X₅} {t : X₅ ⟶ X₆} {c : X₀ ⟶ Y₀}
    {m' : Y₀ ⟶ Y₁} {e' : Y₁ ⟶ Y₂} {l : Y₂ ⟶ X₅} {p : X₁ ⟶ Y₁} {s : X₂ ⟶ Y₂}
    (h₁ : c ≫ m' = m ≫ p) (h₂ : p ≫ e' = e ≫ s) (h₃ : r ≫ f = s ≫ l) (h : i ≫ j = 𝟙 _) :
    (m ≫ e ≫ r ≫ i) ≫ j ≫ f ≫ t = c ≫ m' ≫ e' ≫ l ≫ t := by
  simp only [Category.assoc, reassoc_of% h, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃]

end

section

variable {k : Type w} [CommRing k] {C D X : TensorCat.{w, v, u} k}
  {proj : C.carrier × D.carrier ⥤ X.carrier} [proj.Monoidal]

/-- Out of central objects whose crossings on pure tensors are crossings of pairs, a morphism of
central objects of the first factor gives one of central objects of the product. -/
theorem exists_center_hom (hproj : IsDeligneKellyProduct k (Functor.curry.obj proj))
    {L L' : DrinfeldCenter X.carrier} {Z Z' : DrinfeldCenter C.carrier}
    (l : L.1 ≅ proj.obj (Z.1, 𝟙_ D.carrier))
    (hl : ∀ p, (L.2.β (proj.obj p)).hom ≫ proj.obj p ◁ l.hom =
      l.hom ▷ proj.obj p ≫ pairCrossing proj Z (𝟙_ _) p)
    (l' : L'.1 ≅ proj.obj (Z'.1, 𝟙_ D.carrier))
    (hl' : ∀ p, (L'.2.β (proj.obj p)).hom ≫ proj.obj p ◁ l'.hom =
      l'.hom ▷ proj.obj p ≫ pairCrossing proj Z' (𝟙_ _) p)
    (f : Z ⟶ Z') :
    ∃ g : L ⟶ L', g.f = l.hom ≫ proj.map (f.f ×ₘ 𝟙 (𝟙_ D.carrier)) ≫ l'.inv := by
  have := X.isLocallyPresentable
  let g := l.hom ≫ proj.map (f.f ×ₘ 𝟙 (𝟙_ D.carrier)) ≫ l'.inv
  refine ⟨⟨g, fun x ↦ ?_⟩, rfl⟩
  refine hproj.app_eq (X.isCocontinuousLinear_tensorLeft L.1)
    (X.isCocontinuousLinear_tensorRight L'.1) (fun x ↦ g ▷ x ≫ (L'.2.β x).hom)
    (fun x ↦ (L.2.β x).hom ≫ x ◁ g) (fun {x x'} u ↦ ?_) (fun {x x'} u ↦ ?_) (fun p ↦ ?_) x
  · change L.1 ◁ u ≫ g ▷ x' ≫ _ = (g ▷ x ≫ _) ≫ u ▷ L'.1
    rw [whisker_exchange_assoc, HalfBraiding.naturality, Category.assoc]
  · change L.1 ◁ u ≫ _ ≫ x' ◁ g = ((L.2.β x).hom ≫ x ◁ g) ≫ u ▷ L'.1
    rw [HalfBraiding.naturality_assoc, Category.assoc, whisker_exchange]
  · exact crossing_comp (hl p).symm (crossing_comp
      (pairCrossing_naturality proj f (𝟙 (𝟙_ (DrinfeldCenter D.carrier))) p)
      (crossing_inv l' (hl' p).symm))

end

section

variable {k : Type w} [Field k] {C D X : TensorCat.{w, w, u} k}
  {proj : C.carrier × D.carrier ⥤ X.carrier} [proj.Monoidal]
  (hproj : IsDeligneKellyProduct k (Functor.curry.obj proj))
  (RC : ModuleCat.{w} k ⥤ DrinfeldCenter C.carrier) [RC.Monoidal]
  (hRC : IsCocontinuousLinear k (RC ⋙ DrinfeldCenter.forget C.carrier))

include hproj hRC

/-- A retraction onto a vector space passes from the first factor to the product. -/
theorem exists_retract_scalars_image (RX : ModuleCat.{w} k ⥤ DrinfeldCenter X.carrier)
    [RX.Monoidal] (hRX : IsCocontinuousLinear k (RX ⋙ DrinfeldCenter.forget X.carrier))
    {Z : DrinfeldCenter C.carrier} {L : DrinfeldCenter X.carrier}
    (l : L.1 ≅ proj.obj (Z.1, 𝟙_ D.carrier))
    (hl : ∀ p, (L.2.β (proj.obj p)).hom ≫ proj.obj p ◁ l.hom =
      l.hom ▷ proj.obj p ≫ pairCrossing proj Z (𝟙_ _) p)
    {V : ModuleCat.{w} k} (r : Retract Z (RC.obj V)) : Nonempty (Retract L (RX.obj V)) := by
  let F := (RC ⋙ DrinfeldCenter.forget C.carrier) ⋙
    (Functor.curry.obj proj).flip.obj (𝟙_ D.carrier)
  have hF : IsCocontinuousLinear k F :=
    hRC.comp (hproj.isCocontinuousBilinear.cocontinuousLinear_right _)
  let eR : (RX.obj (𝟙_ _)).1 ≅ 𝟙_ X.carrier :=
    (DrinfeldCenter.forget X.carrier).mapIso (Functor.Monoidal.εIso RX).symm
  let eC : F.obj (𝟙_ _) ≅ 𝟙_ X.carrier :=
    ((Functor.curry.obj proj).flip.obj (𝟙_ D.carrier)).mapIso
      ((DrinfeldCenter.forget C.carrier).mapIso (Functor.Monoidal.εIso RC).symm) ≪≫
      (Functor.Monoidal.εIso proj).symm
  let w' := CocontinuousModule.extendIso hRX hF (eR ≪≫ eC.symm)
  have hw : ∀ (V : ModuleCat.{w} k) p,
      ((RX.obj V).2.β (proj.obj p)).hom ≫ proj.obj p ◁ w'.hom.app V =
        w'.hom.app V ▷ proj.obj p ≫ pairCrossing proj (RC.obj V) (𝟙_ _) p := by
    intro V p
    refine congr_app (CocontinuousModule.natTrans_ext
      (G := (RX ⋙ DrinfeldCenter.forget X.carrier) ⋙ tensorRight (proj.obj p))
      (G' := F ⋙ tensorLeft (proj.obj p))
      (η := { app := fun V ↦ ((RX.obj V).2.β (proj.obj p)).hom ≫ proj.obj p ◁ w'.hom.app V
              naturality := fun V V' v ↦ ?_ })
      (θ := { app := fun V ↦ w'.hom.app V ▷ proj.obj p ≫ pairCrossing proj (RC.obj V) (𝟙_ _) p
              naturality := fun V V' v ↦ ?_ })
      (hRX.comp (X.isCocontinuousLinear_tensorRight _)) ?_) V
    · exact crossing_natural ((RX.map v).comm (proj.obj p)) (w'.hom.naturality v)
    · exact natural_crossing
        (pairCrossing_naturality proj (RC.map v) (𝟙 (𝟙_ (DrinfeldCenter D.carrier))) p)
        (w'.hom.naturality v)
    · change ((RX.obj (𝟙_ _)).2.β (proj.obj p)).hom ≫ proj.obj p ◁ w'.hom.app (ModuleCat.of k k) =
        w'.hom.app (ModuleCat.of k k) ▷ proj.obj p ≫ pairCrossing proj (RC.obj (𝟙_ _)) (𝟙_ _) p
      rw [show w'.hom.app (ModuleCat.of k k) = (eR ≪≫ eC.symm).hom from
        CocontinuousModule.extend_app_line hRX hF _]
      have hC : eC.hom ▷ proj.obj p ≫ (λ_ _ ≪≫ (ρ_ _).symm).hom =
          pairCrossing proj (RC.obj (𝟙_ _)) (𝟙_ _) p ≫ proj.obj p ◁ eC.hom :=
        crossing_comp (pairCrossing_naturality proj (Functor.Monoidal.εIso RC).inv
          (𝟙 (𝟙_ (DrinfeldCenter D.carrier))) p) (pairCrossing_unit proj p).symm
      exact (crossing_comp ((Functor.Monoidal.εIso RX).inv.comm (proj.obj p))
        (crossing_inv eC hC)).symm
  obtain ⟨i, hi⟩ := exists_center_hom hproj l hl (w'.app V) (hw V) r.i
  obtain ⟨q, hq⟩ := exists_center_hom hproj (w'.app V) (hw V) l hl r.r
  refine ⟨⟨i, q, DrinfeldCenter.hom_ext ?_⟩⟩
  have h : (r.i.f ×ₘ 𝟙 (𝟙_ D.carrier)) ≫ (r.r.f ×ₘ 𝟙 (𝟙_ D.carrier)) = 𝟙 (Z.1, 𝟙_ D.carrier) :=
    Prod.ext ((congrArg (fun f ↦ f.f) r.retract :)) (Category.comp_id _)
  change i.f ≫ q.f = 𝟙 _
  rw [hi, hq]
  exact retract_conj l (w'.app V) ((proj.map_comp _ _).symm.trans
    ((congrArg proj.map h).trans (proj.map_id _)))

/-- A central object whose image is that of a central object of the other factor is a retract of a
vector space. -/
theorem exists_retract_scalars (lam : D.carrier ⥤ ModuleCat.{w} k)
    (hlam : IsCocontinuousLinear k lam) (r : Retract (𝟙_ (ModuleCat.{w} k)) (lam.obj (𝟙_ _)))
    {Z : DrinfeldCenter C.carrier} {W : DrinfeldCenter D.carrier}
    (φ : proj.obj (Z.1, 𝟙_ D.carrier) ≅ proj.obj (𝟙_ C.carrier, W.1))
    (hφ : ∀ p, pairCrossing proj Z (𝟙_ _) p ≫ proj.obj p ◁ φ.hom =
      φ.hom ▷ proj.obj p ≫ pairCrossing proj (𝟙_ _) W p) :
    Nonempty (Retract Z (RC.obj (lam.obj W.1))) := by
  have := C.isLocallyPresentable
  let S := lam ⋙ RC ⋙ DrinfeldCenter.forget C.carrier
  have hS : IsCocontinuousLinear k S := hlam.comp hRC
  let F : C.carrier × D.carrier ⥤ C.carrier := (𝟭 C.carrier).prod S ⋙ tensor C.carrier
  have hF : IsCocontinuousBilinear k (Functor.curry.obj F) :=
    ⟨fun c ↦ (hS.comp (C.isCocontinuousLinear_tensorLeft c)).of_iso
      (NatIso.ofComponents (fun d ↦ Iso.refl _) fun {d d'} g ↦ by simp [F, S]),
    fun d ↦ (C.isCocontinuousLinear_tensorRight (S.obj d)).of_iso
      (NatIso.ofComponents (fun c ↦ Iso.refl _) fun {c c'} g ↦ by simp [F, S])⟩
  obtain ⟨G, hG, ⟨e⟩⟩ := hproj.exists_functor_pairs F hF
  let E : ∀ a d, G.obj (proj.obj (a, d)) ≅ a ⊗ S.obj d := fun a d ↦ e.app (a, d)
  have he : ∀ {a a' : C.carrier} (g : a ⟶ a') {d d' : D.carrier} (h : d ⟶ d'),
      CommSq (E a d).hom (G.map (proj.map (g ×ₘ h))) (g ⊗ₘ S.map h) (E a' d').hom :=
    fun g _ _ h ↦ ⟨(e.hom.naturality (g ×ₘ h)).symm⟩
  suffices key : ∀ y : C.carrier,
      let ψ := (E Z.1 (𝟙_ _)).inv ≫ G.map φ.hom ≫ (E (𝟙_ _) W.1).hom ≫ (λ_ (S.obj W.1)).hom
      ψ ▷ y ≫ ((RC.obj (lam.obj W.1)).2.β y).hom =
        ((Z ⊗ RC.obj (lam.obj (𝟙_ _))).2.β y).hom ≫ y ◁ ψ by
    let ψ : Z ⊗ RC.obj (lam.obj (𝟙_ _)) ⟶ RC.obj (lam.obj W.1) :=
      ⟨(E Z.1 (𝟙_ _)).inv ≫ G.map φ.hom ≫ (E (𝟙_ _) W.1).hom ≫ (λ_ (S.obj W.1)).hom, key⟩
    have : IsIso ψ.f := inferInstanceAs (IsIso
      ((E Z.1 (𝟙_ _)).inv ≫ G.map φ.hom ≫ (E (𝟙_ _) W.1).hom ≫ (λ_ (S.obj W.1)).hom))
    obtain ⟨Ψ⟩ : Nonempty (Z ⊗ RC.obj (lam.obj (𝟙_ _)) ≅ RC.obj (lam.obj W.1)) :=
      ⟨Center.isoMk ψ⟩
    exact ⟨⟨(ρ_ Z).inv ≫ Z ◁ (ε RC ≫ RC.map r.i) ≫ Ψ.hom,
      Ψ.inv ≫ Z ◁ (RC.map r.r ≫ η RC) ≫ (ρ_ Z).hom, by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← whiskerLeft_comp_assoc, Category.assoc, ← Functor.map_comp_assoc, r.retract,
          CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.ε_η,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]⟩⟩
  intro y ψ
  let σ : ∀ d, S.obj d ⊗ y ≅ y ⊗ S.obj d := fun d ↦ (RC.obj (lam.obj d)).2.β y
  have hσ : ∀ {d d' : D.carrier} (h : d ⟶ d'),
      y ◁ S.map h ≫ (σ d').inv = (σ d).inv ≫ S.map h ▷ y := fun {d d'} h ↦
    ((show CommSq (σ d).hom (S.map h ▷ y) (y ◁ S.map h) (σ d').hom from
      ⟨((RC.map (lam.map h)).comm y).symm⟩).horiz_inv).w.symm
  -- The two ways in which `G` turns tensoring with `proj (y, 𝟙)` into tensoring with `y`.
  let lL : ∀ a d, (y ⊗ a) ⊗ S.obj (𝟙_ _ ⊗ d) ≅ y ⊗ a ⊗ S.obj d := fun a d ↦
    whiskerLeftIso (y ⊗ a) (S.mapIso (λ_ d)) ≪≫ α_ y a (S.obj d)
  let rR : ∀ a d, (a ⊗ y) ⊗ S.obj (d ⊗ 𝟙_ _) ≅ (a ⊗ S.obj d) ⊗ y := fun a d ↦
    whiskerLeftIso (a ⊗ y) (S.mapIso (ρ_ d)) ≪≫ α_ a y (S.obj d) ≪≫
      whiskerLeftIso a (σ d).symm ≪≫ (α_ a (S.obj d) y).symm
  have hlL : ∀ {a a' : C.carrier} (g : a ⟶ a') {d d' : D.carrier} (h : d ⟶ d'),
      CommSq (lL a d).hom ((y ◁ g) ⊗ₘ S.map (𝟙_ D.carrier ◁ h)) (y ◁ (g ⊗ₘ S.map h))
        (lL a' d').hom := fun g _ _ h ↦ ⟨by
    simp only [lL, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom, Category.assoc]
    rw [tensorHom_def (y ◁ g), Category.assoc, ← whiskerLeft_comp_assoc, ← S.map_comp,
      leftUnitor_naturality, S.map_comp, whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    simp [tensorHom_def]⟩
  have hrR : ∀ {a a' : C.carrier} (g : a ⟶ a') {d d' : D.carrier} (h : d ⟶ d'),
      CommSq (rR a d).hom ((g ▷ y) ⊗ₘ S.map (h ▷ 𝟙_ D.carrier)) ((g ⊗ₘ S.map h) ▷ y)
        (rR a' d').hom := fun {a a'} g _ _ h ↦ ⟨by
    simp only [rR, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [tensorHom_def (g ▷ y), Category.assoc, ← whiskerLeft_comp_assoc, ← S.map_comp,
      rightUnitor_naturality, S.map_comp, whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    rw [associator_naturality_right_assoc a' y (S.map h), ← whiskerLeft_comp_assoc a', hσ,
      whiskerLeft_comp_assoc,
      associator_inv_naturality_middle, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, tensorHom_def, comp_whiskerRight]⟩
  let tL : proj ⋙ tensorLeft (proj.obj (y, 𝟙_ _)) ⋙ G ⟶ proj ⋙ G ⋙ tensorLeft y :=
    { app := fun x ↦ G.map (μ proj (y, 𝟙_ _) x) ≫ (E (y ⊗ x.1) (𝟙_ _ ⊗ x.2)).hom ≫
        (lL x.1 x.2).hom ≫ y ◁ (E x.1 x.2).inv
      naturality := fun x x' f ↦
        ((show CommSq (G.map (μ proj (y, 𝟙_ _) x))
            (G.map (proj.obj (y, 𝟙_ _) ◁ proj.map f))
            (G.map (proj.map ((y ◁ f.1) ×ₘ (𝟙_ _ ◁ f.2)))) (G.map (μ proj (y, 𝟙_ _) x'))
            from ⟨by rw [← G.map_comp, ← G.map_comp, μ_natural_right]; rfl⟩).horiz_comp
          ((he (y ◁ f.1) (𝟙_ _ ◁ f.2)).horiz_comp
            ((hlL f.1 f.2).horiz_comp ((he f.1 f.2).horiz_inv.map (tensorLeft y))))).w.symm }
  let tR : proj ⋙ tensorRight (proj.obj (y, 𝟙_ _)) ⋙ G ⟶ proj ⋙ G ⋙ tensorRight y :=
    { app := fun x ↦ G.map (μ proj x (y, 𝟙_ _)) ≫ (E (x.1 ⊗ y) (x.2 ⊗ 𝟙_ _)).hom ≫
        (rR x.1 x.2).hom ≫ (E x.1 x.2).inv ▷ y
      naturality := fun x x' f ↦
        ((show CommSq (G.map (μ proj x (y, 𝟙_ _)))
            (G.map (proj.map f ▷ proj.obj (y, 𝟙_ _)))
            (G.map (proj.map ((f.1 ▷ y) ×ₘ (f.2 ▷ 𝟙_ _)))) (G.map (μ proj x' (y, 𝟙_ _)))
            from ⟨by rw [← G.map_comp, ← G.map_comp, μ_natural_left]; rfl⟩).horiz_comp
          ((he (f.1 ▷ y) (f.2 ▷ 𝟙_ _)).horiz_comp
            ((hrR f.1 f.2).horiz_comp ((he f.1 f.2).horiz_inv.map (tensorRight y))))).w.symm }
  obtain ⟨L, hL⟩ := hproj.exists_natTrans_pairs
    ((X.isCocontinuousLinear_tensorLeft (proj.obj (y, 𝟙_ _))).comp hG)
    (hG.comp (C.isCocontinuousLinear_tensorLeft y)) tL
  obtain ⟨R, hR⟩ := hproj.exists_natTrans_pairs
    ((X.isCocontinuousLinear_tensorRight (proj.obj (y, 𝟙_ _))).comp hG)
    (hG.comp (C.isCocontinuousLinear_tensorRight y)) tR
  let K₁ := (E Z.1 (𝟙_ _)).hom ▷ y ≫ ((Z ⊗ RC.obj (lam.obj (𝟙_ _))).2.β y).hom ≫
    y ◁ (E Z.1 (𝟙_ _)).inv
  let K₂ := (E (𝟙_ _) W.1).hom ▷ y ≫ ((λ_ _).hom ▷ y ≫ (σ W.1).hom ≫ y ◁ (λ_ _).inv) ≫
    y ◁ (E (𝟙_ _) W.1).inv
  have c₁ : (rR Z.1 (𝟙_ _)).hom ≫ ((Z ⊗ RC.obj (lam.obj (𝟙_ _))).2.β y).hom =
      ((Z.2.β y).hom ⊗ₘ S.map ((λ_ (𝟙_ D.carrier)).hom ≫ (ρ_ _).inv)) ≫
        (lL Z.1 (𝟙_ _)).hom := by
    have hu : S.map ((λ_ (𝟙_ D.carrier)).hom ≫ (ρ_ _).inv) ≫ S.map (λ_ (𝟙_ _)).hom =
        S.map (ρ_ (𝟙_ D.carrier)).hom := by
      rw [← S.map_comp]; simp [unitors_equal]
    change _ ≫ ((α_ Z.1 (S.obj (𝟙_ _)) y).hom ≫ Z.1 ◁ (σ (𝟙_ _)).hom ≫
      (α_ Z.1 y (S.obj (𝟙_ _))).inv ≫ (Z.2.β y).hom ▷ S.obj (𝟙_ _) ≫
        (α_ y Z.1 (S.obj (𝟙_ _))).hom) = _
    simp only [rR, lL, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
    rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, hu, whisker_exchange_assoc]
  have c₂ : (rR (𝟙_ _) W.1).hom ≫ (λ_ _).hom ▷ y ≫ (σ W.1).hom ≫ y ◁ (λ_ _).inv =
      (((λ_ y).hom ≫ (ρ_ y).inv) ⊗ₘ S.map (W.2.β (𝟙_ _)).hom) ≫ (lL (𝟙_ _) W.1).hom := by
    have hu : S.map (W.2.β (𝟙_ _)).hom ≫ S.map (λ_ W.1).hom = S.map (ρ_ W.1).hom := by
      rw [← S.map_comp, DrinfeldCenter.halfBraiding_unit]; simp
    simp only [rR, lL, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, hu, ← whisker_exchange_assoc]
    simp
  have hp : ∀ (Z' : DrinfeldCenter C.carrier) (W' : DrinfeldCenter D.carrier),
      G.map (pairCrossing proj Z' W' (y, 𝟙_ _)) ≫ G.map (μ proj (y, 𝟙_ _) (Z'.1, W'.1)) =
        G.map (μ proj (Z'.1, W'.1) (y, 𝟙_ _)) ≫
          G.map (proj.map ((Z'.2.β y).hom ×ₘ (W'.2.β (𝟙_ _)).hom)) := fun Z' W' ↦ by
    rw [← G.map_comp, ← G.map_comp, pairCrossing_comp_μ]
  have h₁ : tR.app (Z.1, 𝟙_ _) ≫ K₁ =
      G.map (pairCrossing proj Z (𝟙_ _) (y, 𝟙_ _)) ≫ tL.app (Z.1, 𝟙_ _) :=
    chain_eq (hp Z (𝟙_ _)) (he _ _).w.symm c₁ ((comp_whiskerRight _ _ y).symm.trans (by simp))
  have h₂ : tR.app (𝟙_ _, W.1) ≫ K₂ =
      G.map (pairCrossing proj (𝟙_ _) W (y, 𝟙_ _)) ≫ tL.app (𝟙_ _, W.1) :=
    chain_eq (hp (𝟙_ _) W) (he _ _).w.symm c₂ ((comp_whiskerRight _ _ y).symm.trans (by simp))
  have hnR : G.map (φ.hom ▷ proj.obj (y, 𝟙_ _)) ≫ tR.app (𝟙_ _, W.1) =
      tR.app (Z.1, 𝟙_ _) ≫ G.map φ.hom ▷ y := by
    rw [← hR, ← hR]; exact R.naturality φ.hom
  have hnL : G.map (proj.obj (y, 𝟙_ _) ◁ φ.hom) ≫ tL.app (𝟙_ _, W.1) =
      tL.app (Z.1, 𝟙_ _) ≫ y ◁ G.map φ.hom := by
    rw [← hL, ← hL]; exact L.naturality φ.hom
  have hc : G.map (φ.hom ▷ proj.obj (y, 𝟙_ _)) ≫
      G.map (pairCrossing proj (𝟙_ _) W (y, 𝟙_ _)) =
        G.map (pairCrossing proj Z (𝟙_ _) (y, 𝟙_ _)) ≫
          G.map (proj.obj (y, 𝟙_ _) ◁ φ.hom) :=
    ((G.map_comp _ _).symm.trans (congrArg G.map (hφ (y, 𝟙_ _)).symm)).trans (G.map_comp _ _)
  have : IsIso (tR.app (Z.1, 𝟙_ _)) := inferInstanceAs (IsIso
    (G.map (μ proj (Z.1, 𝟙_ _) (y, 𝟙_ _)) ≫ (E (Z.1 ⊗ y) (𝟙_ _ ⊗ 𝟙_ _)).hom ≫
      (rR Z.1 (𝟙_ _)).hom ≫ (E Z.1 (𝟙_ _)).inv ▷ y))
  have hK : G.map φ.hom ▷ y ≫ K₂ = K₁ ≫ y ◁ G.map φ.hom :=
    (cancel_epi (tR.app (Z.1, 𝟙_ _))).1 (paste hnR hnL hc h₁ h₂)
  exact crossing_comp (crossing_inv (E Z.1 (𝟙_ _)) (σa := K₁) (crossing_conj _ _))
    (crossing_comp hK (crossing_comp (crossing_conj (E (𝟙_ _) W.1) _)
      (crossing_conj (λ_ (S.obj W.1)) _)))

end

end Canon
