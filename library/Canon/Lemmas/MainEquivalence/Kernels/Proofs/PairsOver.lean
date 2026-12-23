import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Pairs over maps to a factor

Let two morphisms of prestacks in groupoids, with a transformation between their composites to a
third one, make their source the fibre product.  Then its fibre product with a map to the second
factor is that of the first factor with the composite.  If a slice of the factor is the product of
its base with a prestack `G`, this identifies the pairs over a map to the slice with the product of
`G` and its source.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pairOverMap`: the morphism, with
  `SatakeTheory.MainEquivalence.isPointEquivalence_pairOverMap`.
* `SatakeTheory.MainEquivalence.isPointEquivalence_prodLift_fiberProduct`: fibre products of a product
  with a map to one factor.
* `SatakeTheory.MainEquivalence.exists_pairs_over_slice`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd prodLift
  FiberProductPoint)
open LanglandsTheory.BunPicard (isIso_of_isHomLift_id exists_prod_point exists_prod_hom
  isHomLift_prod_hom)
open LanglandsTheory.Hecke (pairTransformation)

namespace SatakeTheory.MainEquivalence

/-- A square over one of images. -/
private theorem comp_eq_comp_map {C D : Type*} [Category* C] [Category* D] (q : C ⥤ D) {x x' : D}
    {b b' c c' : C} {s : x ⟶ q.obj b} {s' : x' ⟶ q.obj b'} {i : b ≅ c} {i' : b' ≅ c'} {n : c ⟶ c'}
    {m : x ⟶ x'} (h : m ≫ s' ≫ q.map i'.hom = (s ≫ q.map i.hom) ≫ q.map n) :
    m ≫ s' = s ≫ q.map (i.hom ≫ n ≫ i'.inv) := by
  rw [← cancel_mono (q.map i'.hom), Category.assoc, h]
  simp

/-- Squares before isomorphisms. -/
private theorem comp_eq_iff_of_squares' {C : Type*} [Category* C] {a b c d c' d' : C}
    {x : c ⟶ c'} {y : d ⟶ d'} [IsIso y] {n : c ⟶ d} {n' : c' ⟶ d'} (h : n ≫ y = x ≫ n')
    {s : a ⟶ c} {t : b ⟶ d} {m : a ⟶ b} :
    m ≫ t ≫ y = (s ≫ x) ≫ n' ↔ m ≫ t = s ≫ n := by
  rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc, cancel_mono]

variable {k : Type u} [CommRing k] {G R R' S T V X Y Z : ClassicalPrestack k}

section Pairs

variable {A : V.toBasedCategory ⥤ᵇ X.toBasedCategory} {B : V.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {p : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {q q' : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}

section Over

variable (θ : A.comp p ⟶ B.comp q) (g : T.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- **The pair of a point over that of the second factor.** -/
def pairOverMap : (fiberProduct B g).toBasedCategory ⥤ᵇ
    (fiberProduct p (g.comp q)).toBasedCategory :=
  pairLift ((fiberProductFst B g).comp A) (fiberProductSnd B g)
    (BasedCategory.whiskerLeft (fiberProductFst B g) θ ≫
      BasedCategory.whiskerRight (pairTransformation B g) q)

variable {θ}

/-- **Fibre products over the second factor** are fibre products with the first one. -/
theorem isPointEquivalence_pairOverMap (h : IsPointEquivalence (pairLift A B θ)) :
    IsPointEquivalence (pairOverMap θ g) := by
  let s (v : V.obj) : p.obj (A.obj v) ⟶ q.obj (B.obj v) := θ.toNatTrans.app v
  refine ⟨fun e e' => ⟨fun m m' hm => ?_, fun m => ?_⟩, fun w => ?_⟩
  · have h₁ : A.map (FiberProductPoint.Hom.fst m) = A.map (FiberProductPoint.Hom.fst m') :=
      congrArg FiberProductPoint.Hom.fst hm
    have h₂ := congrArg FiberProductPoint.Hom.snd hm
    change FiberProductPoint.Hom.snd m = FiberProductPoint.Hom.snd m' at h₂
    have h₃ : B.map (FiberProductPoint.Hom.fst m) = B.map (FiberProductPoint.Hom.fst m') :=
      (cancel_mono (FiberProductPoint.iso e').hom).1 ((FiberProductPoint.Hom.w m).trans
        ((congrArg (fun n => (FiberProductPoint.iso e).hom ≫ g.map n) h₂).trans
          (FiberProductPoint.Hom.w m').symm))
    exact FiberProductPoint.Hom.ext ((h.1 _ _).1 (FiberProductPoint.Hom.ext h₁ h₃)) h₂
  · let a : A.obj (FiberProductPoint.fst e) ⟶ A.obj (FiberProductPoint.fst e') :=
      FiberProductPoint.Hom.fst m
    let n : FiberProductPoint.snd e ⟶ FiberProductPoint.snd e' :=
      FiberProductPoint.Hom.snd (F := p) (G := g.comp q) m
    let i (e : (fiberProduct B g).obj) : B.obj (FiberProductPoint.fst e) ≅
      g.obj (FiberProductPoint.snd e) := FiberProductPoint.iso e
    have hw : p.map a ≫ s _ ≫ q.map (i e').hom = (s _ ≫ q.map (i e).hom) ≫ q.map (g.map n) :=
      FiberProductPoint.Hom.w m
    obtain ⟨φ, hφ⟩ := (h.1 (FiberProductPoint.fst e) (FiberProductPoint.fst e')).2
      ⟨a, (i e).hom ≫ g.map n ≫ (i e').inv, comp_eq_comp_map q.toFunctor hw⟩
    have h₁ : A.map φ = a := congrArg FiberProductPoint.Hom.fst hφ
    have h₂ : B.map φ = (i e).hom ≫ g.map n ≫ (i e').inv := congrArg FiberProductPoint.Hom.snd hφ
    exact ⟨⟨φ, n, (Iso.eq_comp_inv _).1 (h₂.trans (Category.assoc _ _ _).symm)⟩,
      FiberProductPoint.Hom.ext h₁ rfl⟩
  · obtain ⟨x, t, j, hj⟩ := w
    obtain ⟨v, μ, hμ⟩ := h.2 ⟨x, g.obj t, j, hj⟩
    have hμ : (fiberProduct p q).p.IsHomLift (𝟙 (X.p.obj x)) μ := hμ
    let μ₁ : A.obj v ⟶ x := FiberProductPoint.Hom.fst μ
    let μ₂ : B.obj v ⟶ g.obj t := FiberProductPoint.Hom.snd μ
    have hd : X.p.obj (A.obj v) = X.p.obj x :=
      IsHomLift.domain_eq (fiberProduct p q).p (𝟙 (X.p.obj x)) μ
    have hf : X.p.map μ₁ = eqToHom hd ≫ 𝟙 _ ≫ eqToHom rfl :=
      IsHomLift.fac' (fiberProduct p q).p (𝟙 (X.p.obj x)) μ
    have h₂ : Y.p.IsHomLift (X.p.map μ₁) μ₂ := FiberProductPoint.isHomLift_snd μ
    have h₂ : Y.p.IsHomLift (𝟙 (X.p.obj x)) μ₂ := by
      rw [hf, IsHomLift.lift_eqToHom_comp_iff] at h₂
      simpa using h₂
    have : IsIso μ₂ := isIso_of_isHomLift_id Y μ₂ (R := X.p.obj x)
    refine ⟨⟨v, t, asIso μ₂, ((A.w_obj v).symm.trans hd) ▸ h₂⟩, ⟨μ₁, 𝟙 t, ?_⟩, ?_⟩
    · exact (FiberProductPoint.Hom.w μ).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) ((congrArg q.map (g.map_id t)).trans (q.map_id _)).symm))
    · exact IsHomLift.of_fac' (fiberProduct p (g.comp q)).p _ _ hd rfl hf

end Over

/-- Pairs over another morphism of the second prestack that is isomorphic. -/
theorem isPointEquivalence_pairLift_congr_right {θ : A.comp p ⟶ B.comp q}
    (h : IsPointEquivalence (pairLift A B θ)) (ε : q ⟶ q') :
    IsPointEquivalence (pairLift A B (θ ≫ BasedCategory.whiskerLeft B ε)) := by
  let E (y : Y.obj) : q.obj y ⟶ q'.obj y := ε.toNatTrans.app y
  have hE (y : Y.obj) : IsIso (E y) := isIso_transformation_app ε y
  have hn {y y' : Y.obj} (m : y ⟶ y') : q.map m ≫ E y' = E y ≫ q'.map m :=
    ε.toNatTrans.naturality m
  refine ⟨fun a b => ⟨fun m m' e => ?_, fun m => ?_⟩, fun w => ?_⟩
  · have e₁ : A.map m = A.map m' := congrArg FiberProductPoint.Hom.fst e
    have e₂ : B.map m = B.map m' := congrArg FiberProductPoint.Hom.snd e
    exact (h.1 a b).1 (FiberProductPoint.Hom.ext e₁ e₂)
  · let m₁ : A.obj a ⟶ A.obj b := FiberProductPoint.Hom.fst m
    let m₂ : B.obj a ⟶ B.obj b := FiberProductPoint.Hom.snd m
    obtain ⟨φ, hφ⟩ := (h.1 a b).2 ⟨m₁, m₂, (comp_eq_iff_of_squares' (hn m₂)).1
      (FiberProductPoint.Hom.w m)⟩
    have e₁ : A.map φ = m₁ := congrArg FiberProductPoint.Hom.fst hφ
    have e₂ : B.map φ = m₂ := congrArg FiberProductPoint.Hom.snd hφ
    exact ⟨φ, FiberProductPoint.Hom.ext e₁ e₂⟩
  · obtain ⟨x, y, i, hi⟩ := w
    have h₁ : Z.p.IsHomLift (𝟙 (Y.p.obj y)) (inv (E y)) :=
      have := ε.isHomLift' y
      IsHomLift.lift_id_inv_isIso Z.p (Y.p.obj y) (E y)
    obtain ⟨a, μ, hμ⟩ := h.2 ⟨x, y, i.trans (asIso (E y)).symm,
      IsHomLift.comp_lift_id_right' Z.p (𝟙 (X.p.obj x)) i.hom (Y.p.obj y) (inv (E y))⟩
    let μ₁ : A.obj a ⟶ x := FiberProductPoint.Hom.fst μ
    let μ₂ : B.obj a ⟶ y := FiberProductPoint.Hom.snd μ
    have hw := (comp_eq_iff_of_squares' (hn μ₂)).2 (FiberProductPoint.Hom.w μ)
    refine ⟨a, ⟨μ₁, μ₂, (congrArg (p.map μ₁ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) (IsIso.inv_hom_id (E y))).trans
        (Category.comp_id _))).symm).trans hw⟩, ?_⟩
    have hμ : (fiberProduct p q).p.IsHomLift (𝟙 (X.p.obj x)) μ := hμ
    exact IsHomLift.of_fac' (fiberProduct p q').p _ _
      (IsHomLift.domain_eq (fiberProduct p q).p (𝟙 (X.p.obj x)) μ) rfl
      (IsHomLift.fac' (fiberProduct p q).p (𝟙 (X.p.obj x)) μ)

end Pairs

section Slices

variable {B : V.toBasedCategory ⥤ᵇ S.toBasedCategory} {Γ : V.toBasedCategory ⥤ᵇ G.toBasedCategory}

/-- **The fibre product of a product with a map to one factor** is the product with its source. -/
theorem isPointEquivalence_prodLift_fiberProduct (h : T.toBasedCategory ⥤ᵇ S.toBasedCategory)
    (hE : IsPointEquivalence (prodLift B Γ)) :
    IsPointEquivalence (prodLift ((fiberProductFst B h).comp Γ) (fiberProductSnd B h)) := by
  refine ⟨fun e e' => ⟨fun m m' hm => ?_, fun m => ?_⟩, fun w => ?_⟩
  · have h₁ : Γ.map (FiberProductPoint.Hom.fst m) = Γ.map (FiberProductPoint.Hom.fst m') :=
      congrArg FiberProductPoint.Hom.fst hm
    have h₂ := congrArg FiberProductPoint.Hom.snd hm
    change FiberProductPoint.Hom.snd m = FiberProductPoint.Hom.snd m' at h₂
    have h₃ : B.map (FiberProductPoint.Hom.fst m) = B.map (FiberProductPoint.Hom.fst m') :=
      (cancel_mono (FiberProductPoint.iso e').hom).1 ((FiberProductPoint.Hom.w m).trans
        ((congrArg (fun n => (FiberProductPoint.iso e).hom ≫ h.map n) h₂).trans
          (FiberProductPoint.Hom.w m').symm))
    exact FiberProductPoint.Hom.ext ((hE.1 _ _).1 (FiberProductPoint.Hom.ext h₃ h₁)) h₂
  · let γ : Γ.obj (FiberProductPoint.fst e) ⟶ Γ.obj (FiberProductPoint.fst e') :=
      FiberProductPoint.Hom.fst m
    let n : FiberProductPoint.snd e ⟶ FiberProductPoint.snd e' :=
      FiberProductPoint.Hom.snd (F := G.toFinal) (G := T.toFinal) m
    let i (e : (fiberProduct B h).obj) : B.obj (FiberProductPoint.fst e) ≅
      h.obj (FiberProductPoint.snd e) := FiberProductPoint.iso e
    have hn : T.p.IsHomLift (G.p.map γ) n := FiberProductPoint.isHomLift_snd m
    have hi (e : (fiberProduct B h).obj) :
        S.p.IsHomLift (𝟙 (V.p.obj (FiberProductPoint.fst e))) (i e).hom :=
      FiberProductPoint.isHomLift e
    have h₁ : S.p.IsHomLift (G.p.map γ) (h.map n) := (h.isHomLift_iff _ n).2 hn
    have h₂ : S.p.IsHomLift (G.p.map γ) (h.map n ≫ (i e').inv) :=
      have := IsHomLift.lift_id_inv S.p (V.p.obj (FiberProductPoint.fst e')) (i e')
      IsHomLift.comp_lift_id_right' S.p _ _ (V.p.obj (FiberProductPoint.fst e')) _
    have h₃ : S.p.IsHomLift (G.p.map γ) ((i e).hom ≫ h.map n ≫ (i e').inv) :=
      have := hi e
      IsHomLift.comp_lift_id_left' S.p (V.p.obj (FiberProductPoint.fst e)) _ _ _
    obtain ⟨q, hq, hq'⟩ := exists_prod_hom_of_isHomLift
      (P := (prodLift B Γ).obj (FiberProductPoint.fst e))
      (Q := (prodLift B Γ).obj (FiberProductPoint.fst e')) (G.p.map γ)
      ((i e).hom ≫ h.map n ≫ (i e').inv) γ h₃ (IsHomLift.map G.p γ)
    obtain ⟨φ, hφ⟩ := (hE.1 (FiberProductPoint.fst e) (FiberProductPoint.fst e')).2 q
    have e₁ : B.map φ = (i e).hom ≫ h.map n ≫ (i e').inv :=
      (congrArg FiberProductPoint.Hom.fst hφ).trans hq
    have e₂ : Γ.map φ = γ := (congrArg FiberProductPoint.Hom.snd hφ).trans hq'
    exact ⟨⟨φ, n, (Iso.eq_comp_inv _).1 (e₁.trans (Category.assoc _ _ _).symm)⟩,
      FiberProductPoint.Hom.ext e₂ rfl⟩
  · let g : G.obj := FiberProductPoint.fst w
    let t : T.obj := FiberProductPoint.snd w
    have hb : G.p.obj g = S.p.obj (h.obj t) := (FiberProductPoint.base_eq w).symm.trans
      (h.w_obj t).symm
    obtain ⟨P, hP, hP'⟩ := exists_prod_point (X := S) (Y := G) (h.obj t) g hb
    obtain ⟨v, μ, hμ⟩ := hE.2 P
    have hμ : (S.prod G).p.IsHomLift (𝟙 (S.p.obj P.fst)) μ := hμ
    obtain ⟨h₁, h₂⟩ := isHomLift_prod_hom (R := S.p.obj P.fst) μ
    let ν₀ : B.obj v ⟶ P.fst := FiberProductPoint.Hom.fst μ
    let γ₀ : Γ.obj v ⟶ P.snd := FiberProductPoint.Hom.snd μ
    have h₁ : S.p.IsHomLift (𝟙 (S.p.obj P.fst)) ν₀ := h₁
    have h₂ : G.p.IsHomLift (𝟙 (S.p.obj P.fst)) γ₀ := h₂
    let ν : B.obj v ⟶ h.obj t := ν₀ ≫ eqToHom hP
    let γ : Γ.obj v ⟶ g := γ₀ ≫ eqToHom hP'
    have hν : S.p.IsHomLift (𝟙 (S.p.obj P.fst)) ν := inferInstance
    have hγ : G.p.IsHomLift (𝟙 (S.p.obj P.fst)) γ := inferInstance
    have : IsIso ν := isIso_of_isHomLift_id S ν (R := S.p.obj P.fst)
    have hv : S.p.obj P.fst = V.p.obj v :=
      (IsHomLift.domain_eq S.p (𝟙 (S.p.obj P.fst)) ν).symm.trans (B.w_obj v)
    have ht : S.p.obj P.fst = T.p.obj t := (congrArg S.p.obj hP).trans (h.w_obj t)
    let e : (fiberProduct B h).obj := ⟨v, t, asIso ν, hv ▸ hν⟩
    obtain ⟨ρ, hρ, -⟩ := exists_prod_hom (R := S.p.obj P.fst)
      (P := (prodLift ((fiberProductFst B h).comp Γ) (fiberProductSnd B h)).obj e) (Q := w) γ (𝟙 t)
      (hφ := hγ) (hψ := IsHomLift.id ht.symm)
    have hw : S.p.obj P.fst = (G.prod T).p.obj w := ht.trans (FiberProductPoint.base_eq w)
    exact ⟨e, ρ, hw ▸ hρ⟩

/-- **Equivalences can be cancelled.** -/
theorem nonempty_hom_of_comp {F : V.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (hF : IsPointEquivalence F) {A A' : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (α : F.comp A ⟶ F.comp A') : Nonempty (A ⟶ A') := by
  obtain ⟨I, ⟨β⟩⟩ := hF.exists_lift (BasedFunctor.id _)
  exact ⟨invTransformation (BasedCategory.whiskerRight β A) ≫ BasedCategory.whiskerLeft I α ≫
    BasedCategory.whiskerRight β A'⟩

variable {F J : R'.toBasedCategory ⥤ᵇ R.toBasedCategory}
  {p : R.toBasedCategory ⥤ᵇ Z.toBasedCategory} {θ : F.comp p ⟶ J.comp p}
  {A : V.toBasedCategory ⥤ᵇ R.toBasedCategory} {w : S.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {κ : A.comp p ⟶ B.comp w}

/-- **Pairs over a map to a slice** are the points of its source with a point of the other factor of
the slice.  The pair of two points of the slice over one point of its base has the first point and
the source of the second one as components. -/
theorem exists_pairs_over_slice (h : IsPointEquivalence (pairLift F J θ))
    (hκ : IsPointEquivalence (pairLift A B κ)) (hE : IsPointEquivalence (prodLift B Γ))
    (M : T.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    ∃ K : (G.prod T).toBasedCategory ⥤ᵇ (fiberProduct J (M.comp A)).toBasedCategory,
      IsPointEquivalence K ∧ Nonempty (K.comp (fiberProductSnd J (M.comp A)) ⟶
        fiberProductSnd G.toFinal T.toFinal) ∧ ∀ {D : ClassicalPrestack k}
        (a : D.toBasedCategory ⥤ᵇ V.toBasedCategory)
        (t : D.toBasedCategory ⥤ᵇ T.toBasedCategory) (ε : a.comp B ⟶ t.comp (M.comp B))
        (Y : D.toBasedCategory ⥤ᵇ (G.prod T).toBasedCategory) (_ : Y ⟶ prodLift (a.comp Γ) t),
        ∃ (i : ((Y.comp K).comp (fiberProductFst J (M.comp A))).comp F ⟶ a.comp A)
          (j : (Y.comp K).comp (fiberProductSnd J (M.comp A)) ⟶ t), ∀ d : D.obj,
            p.map (i.toNatTrans.app d) ≫ κ.toNatTrans.app (a.obj d) ≫ w.map (ε.toNatTrans.app d) =
              (θ.toNatTrans.app (FiberProductPoint.fst (K.obj (Y.obj d))) ≫
                p.map (FiberProductPoint.iso (K.obj (Y.obj d))).hom) ≫
                  κ.toNatTrans.app (M.obj (FiberProductPoint.snd (K.obj (Y.obj d)))) ≫
                    w.map (B.map (M.map (j.toNatTrans.app d))) := by
  have hΨ := isPointEquivalence_pairLift_congr_right (isPointEquivalence_pairOverMap (M.comp A) h)
    (BasedCategory.whiskerLeft M κ)
  obtain ⟨K₁, hK₁, ⟨ε₁⟩⟩ :=
    (isPointEquivalence_prodLift_fiberProduct (M.comp B) hE).exists_extension
      (isPointEquivalence_pairOverMap (M.comp B) hκ)
  obtain ⟨K, ⟨ε₂⟩⟩ := hΨ.exists_lift K₁
  obtain ⟨ν⟩ := nonempty_hom_of_comp (isPointEquivalence_prodLift_fiberProduct (M.comp B) hE)
    (A := K₁.comp (fiberProductSnd p _)) (A' := fiberProductSnd G.toFinal T.toFinal)
    (BasedCategory.whiskerRight ε₁ (fiberProductSnd p _))
  refine ⟨K, hΨ.of_comp_hom hK₁ ε₂, ⟨BasedCategory.whiskerRight ε₂ (fiberProductSnd p _) ≫ ν⟩,
    fun a t ε Y β => ?_⟩
  let τ := BasedCategory.whiskerLeft Y ε₂ ≫ BasedCategory.whiskerRight β K₁ ≫
    BasedCategory.whiskerLeft (pairLift a t ε) ε₁
  exact ⟨BasedCategory.whiskerRight τ (fiberProductFst p _),
    BasedCategory.whiskerRight τ (fiberProductSnd p _), fun d =>
      (FiberProductPoint.Hom.w (τ.toNatTrans.app d)).trans (Category.assoc _ _ _)⟩

end Slices

end SatakeTheory.MainEquivalence

end
