import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Pairs of points after a base change

Let `T` be a prestack in groupoids over `B`, and `T'`, `B'` their base changes along a map
`A' ⟶ A`.  Then the pairs of points of `T'` that agree in `B'` are the base change of the pairs of
points of `T` that agree in `B`.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_swap`: the factors of a 2-fibre product
  can be exchanged.
* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_pairs`: pairs after a base change.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint)
open LanglandsTheory.BunPicard (isIso_of_isHomLift_id)
open LanglandsTheory.Hecke (pairTransformation)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

section Pairs

variable {V X Y Z : ClassicalPrestack k} {A : V.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {B : V.toBasedCategory ⥤ᵇ Y.toBasedCategory} {p : X.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- The components of a morphism over an identity are over it. -/
theorem isHomLift_fiberProduct_hom {P Q : FiberProductPoint p q} {R : CommAlgCat.{u} k}
    (μ : P ⟶ Q) (h : (fiberProduct p q).p.IsHomLift (𝟙 R) μ) :
    X.p.IsHomLift (𝟙 R) μ.fst ∧ Y.p.IsHomLift (𝟙 R) μ.snd := by
  have hd : X.p.obj P.fst = R := IsHomLift.domain_eq (fiberProduct p q).p (𝟙 R) μ
  have hc : X.p.obj Q.fst = R := IsHomLift.codomain_eq (fiberProduct p q).p (𝟙 R) μ
  have hf : X.p.map μ.fst = eqToHom hd ≫ 𝟙 R ≫ eqToHom hc.symm :=
    IsHomLift.fac' (fiberProduct p q).p (𝟙 R) μ
  have h₂ := FiberProductPoint.isHomLift_snd μ
  rw [hf, IsHomLift.lift_eqToHom_comp_iff, IsHomLift.lift_comp_eqToHom_iff] at h₂
  exact ⟨IsHomLift.of_fac' X.p _ _ hd hc hf, h₂⟩

/-- **The factors of a 2-fibre product can be exchanged.** -/
theorem isPointEquivalence_pairLift_swap {θ : A.comp p ⟶ B.comp q}
    (h : IsPointEquivalence (pairLift A B θ)) :
    IsPointEquivalence (pairLift B A (invTransformation θ)) := by
  let s (v : V.obj) : p.obj (A.obj v) ⟶ q.obj (B.obj v) := θ.toNatTrans.app v
  have is (v : V.obj) : IsIso (s v) := isIso_transformation_app θ v
  let r (v : V.obj) : q.obj (B.obj v) ⟶ p.obj (A.obj v) := inv (s v)
  have hsr (v : V.obj) : s v ≫ r v = 𝟙 _ := IsIso.hom_inv_id _
  have hrs (v : V.obj) : r v ≫ s v = 𝟙 _ := IsIso.inv_hom_id _
  refine ⟨fun v w => ⟨fun m n e => (h.1 v w).1 (FiberProductPoint.Hom.ext
    (congrArg FiberProductPoint.Hom.snd e :) (congrArg FiberProductPoint.Hom.fst e :)),
      fun φ => ?_⟩, fun x => ?_⟩
  · obtain ⟨n, m, hφ⟩ := φ
    change B.obj v ⟶ B.obj w at n
    change A.obj v ⟶ A.obj w at m
    have hφ : q.map n ≫ r w = r v ≫ p.map m := hφ
    obtain ⟨μ, hμ⟩ := (h.1 v w).2 ⟨m, n, by
      change p.map m ≫ s w = s v ≫ q.map n
      rw [← Category.id_comp (p.map m), ← hsr v, Category.assoc, Category.assoc, ← reassoc_of% hφ,
        hrs, Category.comp_id]⟩
    exact ⟨μ, FiberProductPoint.Hom.ext (congrArg FiberProductPoint.Hom.snd hμ)
      (congrArg FiberProductPoint.Hom.fst hμ)⟩
  · obtain ⟨y, x, i, hi⟩ := x
    change q.obj y ≅ p.obj x at i
    have hb : X.p.obj x = Y.p.obj y := FiberProductPoint.base_eq ⟨y, x, i, hi⟩
    have hi : Z.p.IsHomLift (𝟙 (Y.p.obj y)) i.hom := hi
    obtain ⟨v, μ, hμ⟩ := h.2 ⟨x, y, i.symm, hb ▸ IsHomLift.lift_id_inv Z.p (Y.p.obj y) i⟩
    let m : A.obj v ⟶ x := μ.fst
    let n : B.obj v ⟶ y := μ.snd
    have hw : p.map m ≫ i.inv = s v ≫ q.map n := μ.w
    have hn : Y.p.IsHomLift (𝟙 (X.p.obj x)) n :=
      (isHomLift_fiberProduct_hom (R := X.p.obj x) μ hμ).2
    have hn : Y.p.IsHomLift (𝟙 (Y.p.obj y)) n := hb ▸ hn
    have hd := IsHomLift.domain_eq Y.p (𝟙 (Y.p.obj y)) n
    have hf := IsHomLift.fac' Y.p (𝟙 (Y.p.obj y)) n
    refine ⟨v, ⟨n, m, ?_⟩, IsHomLift.of_fac' _ _ _ hd rfl hf⟩
    change q.map n ≫ i.hom = r v ≫ p.map m
    rw [← Category.id_comp (q.map n), ← hrs v, Category.assoc, Category.assoc, ← reassoc_of% hw,
      i.inv_hom_id, Category.comp_id]

/-- **The inverse of an equivalence to a 2-fibre product.** -/
theorem exists_inverse_of_pairLift {θ : A.comp p ⟶ B.comp q}
    (h : IsPointEquivalence (pairLift A B θ)) :
    ∃ E : (fiberProduct p q).toBasedCategory ⥤ᵇ V.toBasedCategory, IsPointEquivalence E ∧
      Nonempty (E.comp A ⟶ fiberProductFst p q) ∧ Nonempty (E.comp B ⟶ fiberProductSnd p q) := by
  obtain ⟨E, ⟨α⟩⟩ := h.exists_lift (BasedFunctor.id _)
  exact ⟨E, h.of_comp_hom ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩ α,
    ⟨BasedCategory.whiskerRight α (fiberProductFst p q)⟩,
      ⟨BasedCategory.whiskerRight α (fiberProductSnd p q)⟩⟩

end Pairs

variable {T T' B B' A A' : ClassicalPrestack k} {a : T.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {a' : T'.toBasedCategory ⥤ᵇ B'.toBasedCategory} {e : T'.toBasedCategory ⥤ᵇ T.toBasedCategory}
  {b : B'.toBasedCategory ⥤ᵇ B.toBasedCategory} {p : B.toBasedCategory ⥤ᵇ A.toBasedCategory}
  {p' : B'.toBasedCategory ⥤ᵇ A'.toBasedCategory} {g : A'.toBasedCategory ⥤ᵇ A.toBasedCategory}
  {β : b.comp p ⟶ p'.comp g} {σ : a'.comp b ⟶ e.comp a} {τ : e.comp a ⟶ a'.comp b}

/-- **Pairs of points after a base change** are a base change. -/
theorem isPointEquivalence_pairLift_pairs (hστ : σ ≫ τ = 𝟙 _) (hτσ : τ ≫ σ = 𝟙 _)
    (hT : IsPointEquivalence (pairLift e a' τ)) (hB : IsPointEquivalence (pairLift b p' β)) :
    IsPointEquivalence (pairLift (p := (fiberProductFst a a).comp (a.comp p)) (q := g)
      (pairLift ((fiberProductFst _ _).comp e) ((fiberProductSnd _ _).comp e)
        (BasedCategory.whiskerLeft (fiberProductFst _ _) τ ≫
          BasedCategory.whiskerRight (pairTransformation a' a') b ≫
            BasedCategory.whiskerLeft (fiberProductSnd _ _) σ))
      ((fiberProductFst a' a').comp (a'.comp p')) (BasedCategory.whiskerLeft (fiberProductFst a' a')
        (BasedCategory.whiskerRight τ p ≫ BasedCategory.whiskerLeft a' β))) := by
  let s (t : T'.obj) : b.obj (a'.obj t) ⟶ a.obj (e.obj t) := σ.toNatTrans.app t
  let r (t : T'.obj) : a.obj (e.obj t) ⟶ b.obj (a'.obj t) := τ.toNatTrans.app t
  let β' (t : B'.obj) : p.obj (b.obj t) ⟶ g.obj (p'.obj t) := β.toNatTrans.app t
  have hs {t t' : T'.obj} (m : t ⟶ t') : b.map (a'.map m) ≫ s t' = s t ≫ a.map (e.map m) :=
    σ.toNatTrans.naturality m
  have hβ {t t' : B'.obj} (m : t ⟶ t') : p.map (b.map m) ≫ β' t' = β' t ≫ g.map (p'.map m) :=
    β.toNatTrans.naturality m
  have is (t : T'.obj) : IsIso (s t) := isIso_transformation_app σ t
  have hsr (t : T'.obj) : s t ≫ r t = 𝟙 _ := congrArg (fun z => z.toNatTrans.app t) hστ
  have hrs (t : T'.obj) : r t ≫ s t = 𝟙 _ := congrArg (fun z => z.toNatTrans.app t) hτσ
  refine ⟨fun y y' => ⟨fun m n h => ?_, fun φ => ?_⟩, fun x => ?_⟩
  · have h₁ : e.map m.fst = e.map n.fst := congrArg (fun z => z.fst.fst) h
    have h₂ : e.map m.snd = e.map n.snd := congrArg (fun z => z.fst.snd) h
    have h₃ : p'.map (a'.map m.fst) = p'.map (a'.map n.fst) := congrArg (fun z => z.snd) h
    have h₄ : b.map (a'.map m.fst) = b.map (a'.map n.fst) :=
      (cancel_mono (s _)).1 (by rw [hs, hs, h₁])
    have h₅ : a'.map m.fst = a'.map n.fst := (hB.1 _ _).1 (FiberProductPoint.Hom.ext h₄ h₃)
    have h₆ : a'.map m.snd = a'.map n.snd := (cancel_epi (FiberProductPoint.iso y).hom).1
      (m.w.symm.trans ((congrArg (· ≫ _) h₅).trans n.w))
    exact FiberProductPoint.Hom.ext ((hT.1 _ _).1 (FiberProductPoint.Hom.ext h₁ h₅))
      ((hT.1 _ _).1 (FiberProductPoint.Hom.ext h₂ h₆))
  · obtain ⟨t₁, t₂, i, hi⟩ := y
    obtain ⟨t₁', t₂', i', hi'⟩ := y'
    obtain ⟨⟨x₁, x₂, hx⟩, z, hz⟩ := φ
    change e.obj t₁ ⟶ e.obj t₁' at x₁
    change e.obj t₂ ⟶ e.obj t₂' at x₂
    change p'.obj (a'.obj t₁) ⟶ p'.obj (a'.obj t₁') at z
    replace hx : a.map x₁ ≫ r t₁' ≫ b.map i'.hom ≫ s t₂' =
      (r t₁ ≫ b.map i.hom ≫ s t₂) ≫ a.map x₂ := hx
    replace hz : p.map (a.map x₁) ≫ p.map (r t₁') ≫ β' (a'.obj t₁') =
      (p.map (r t₁) ≫ β' (a'.obj t₁)) ≫ g.map z := hz
    obtain ⟨ν, hν⟩ := (hB.1 (a'.obj t₁) (a'.obj t₁')).2 ⟨s t₁ ≫ a.map x₁ ≫ r t₁', z, by
      change p.map (s t₁ ≫ a.map x₁ ≫ r t₁') ≫ β' (a'.obj t₁') = β' (a'.obj t₁) ≫ g.map z
      rw [p.map_comp, p.map_comp, Category.assoc, Category.assoc, hz, Category.assoc,
        ← Category.assoc, ← p.map_comp, hsr, p.map_id, Category.id_comp]⟩
    have hν₁ : b.map ν = s t₁ ≫ a.map x₁ ≫ r t₁' := congrArg FiberProductPoint.Hom.fst hν
    have hν₂ : p'.map ν = z := congrArg FiberProductPoint.Hom.snd hν
    obtain ⟨μ₁, hμ₁⟩ := (hT.1 t₁ t₁').2 ⟨x₁, ν, by
      change a.map x₁ ≫ r t₁' = r t₁ ≫ b.map ν
      rw [hν₁, reassoc_of% hrs t₁]⟩
    obtain ⟨μ₂, hμ₂⟩ := (hT.1 t₂ t₂').2 ⟨x₂, i.inv ≫ ν ≫ i'.hom, by
      change a.map x₂ ≫ r t₂' = r t₂ ≫ b.map (i.inv ≫ ν ≫ i'.hom)
      have hb : b.map i.inv ≫ b.map i.hom = 𝟙 _ := by
        rw [← b.map_comp, i.inv_hom_id, b.map_id]
      rw [← cancel_mono (s t₂'), Category.assoc, hrs, Category.comp_id, b.map_comp, b.map_comp, hν₁]
      simp only [Category.assoc] at hx ⊢
      rw [hx, reassoc_of% hsr t₁, reassoc_of% hb, reassoc_of% hrs t₂]⟩
    have h₁ : a'.map μ₁ = ν := congrArg FiberProductPoint.Hom.snd hμ₁
    have h₂ : a'.map μ₂ = i.inv ≫ ν ≫ i'.hom := congrArg FiberProductPoint.Hom.snd hμ₂
    have h₃ : e.map μ₁ = x₁ := congrArg FiberProductPoint.Hom.fst hμ₁
    have h₄ : e.map μ₂ = x₂ := congrArg FiberProductPoint.Hom.fst hμ₂
    refine ⟨⟨μ₁, μ₂, ?_⟩, FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext h₃ h₄)
      ((congrArg p'.map h₁).trans hν₂)⟩
    exact (congrArg (· ≫ i'.hom) h₁).trans ((congrArg (i.hom ≫ ·) h₂).trans
      (i.hom_inv_id_assoc _)).symm
  · obtain ⟨⟨t₁, t₂, i, hi⟩, z, j, hj⟩ := x
    change p.obj (a.obj t₁) ≅ g.obj z at j
    have hj : A.p.IsHomLift (𝟙 (T.p.obj t₁)) j.hom := hj
    have ht : T.p.obj t₂ = T.p.obj t₁ := FiberProductPoint.base_eq ⟨t₁, t₂, i, hi⟩
    obtain ⟨u, ψ, hψ⟩ := hB.2 ⟨a.obj t₁, z, j, (a.w_obj t₁).symm ▸ hj⟩
    let ψ₁ : b.obj u ⟶ a.obj t₁ := ψ.fst
    let ψ₂ : p'.obj u ⟶ z := ψ.snd
    have hw : p.map ψ₁ ≫ j.hom = β' u ≫ g.map ψ₂ := ψ.w
    have hψ₁ : B.p.IsHomLift (𝟙 (B.p.obj (a.obj t₁))) ψ₁ :=
      (isHomLift_fiberProduct_hom (R := B.p.obj (a.obj t₁)) ψ hψ).1
    have hψ₁ : B.p.IsHomLift (𝟙 (T.p.obj t₁)) ψ₁ := a.w_obj t₁ ▸ hψ₁
    have := isIso_of_isHomLift_id B ψ₁ (R := T.p.obj t₁)
    have hψ' := IsHomLift.lift_id_inv_isIso B.p (T.p.obj t₁) ψ₁
    obtain ⟨y₁, χ₁, hχ₁⟩ := hT.2 ⟨t₁, u, (asIso ψ₁).symm, hψ'⟩
    obtain ⟨y₂, χ₂, hχ₂⟩ := hT.2 ⟨t₂, u, i.symm.trans (asIso ψ₁).symm, by
      have := IsHomLift.lift_id_inv B.p (T.p.obj t₁) i
      exact ht ▸ IsHomLift.comp_lift_id_right' B.p (𝟙 (T.p.obj t₁)) i.inv (T.p.obj t₁) (inv ψ₁)⟩
    let m₁ : e.obj y₁ ⟶ t₁ := χ₁.fst
    let m₂ : e.obj y₂ ⟶ t₂ := χ₂.fst
    let n₁ : a'.obj y₁ ⟶ u := χ₁.snd
    let n₂ : a'.obj y₂ ⟶ u := χ₂.snd
    obtain ⟨h₁, h₁'⟩ := isHomLift_fiberProduct_hom (R := T.p.obj t₁) χ₁ hχ₁
    have h₁ : T.p.IsHomLift (𝟙 (T.p.obj t₁)) m₁ := h₁
    have h₂' := (isHomLift_fiberProduct_hom (R := T.p.obj t₂) χ₂ hχ₂).2
    have h₁' : B'.p.IsHomLift (𝟙 (T.p.obj t₁)) n₁ := h₁'
    have h₂' : B'.p.IsHomLift (𝟙 (T.p.obj t₁)) n₂ := ht ▸ h₂'
    have := isIso_of_isHomLift_id B' n₁ (R := T.p.obj t₁)
    have := isIso_of_isHomLift_id B' n₂ (R := T.p.obj t₁)
    have h₃ := IsHomLift.lift_id_inv_isIso B'.p (T.p.obj t₁) n₂
    have hm := IsHomLift.domain_eq T.p (𝟙 (T.p.obj t₁)) m₁
    have hm' := IsHomLift.fac' T.p (𝟙 (T.p.obj t₁)) m₁
    have w₁ : a.map m₁ = r y₁ ≫ b.map n₁ ≫ ψ₁ := by
      have : a.map m₁ ≫ inv ψ₁ = r y₁ ≫ b.map n₁ := χ₁.w
      rw [← Category.assoc, ← this, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have w₂ : a.map m₂ = r y₂ ≫ b.map n₂ ≫ ψ₁ ≫ i.hom := by
      have : a.map m₂ ≫ i.inv ≫ inv ψ₁ = r y₂ ≫ b.map n₂ := χ₂.w
      rw [← reassoc_of% this, IsIso.inv_hom_id_assoc, i.inv_hom_id, Category.comp_id]
    have w₃ : b.map (inv n₂) ≫ b.map n₂ = 𝟙 _ := by
      rw [← b.map_comp, IsIso.inv_hom_id, b.map_id]
    refine ⟨⟨y₁, y₂, (asIso n₁).trans (asIso n₂).symm, ?_⟩, ⟨⟨m₁, m₂, ?_⟩, p'.map n₁ ≫ ψ₂, ?_⟩, ?_⟩
    · exact ((e.w_obj y₁).symm.trans hm) ▸
        IsHomLift.comp_lift_id_right' B'.p (𝟙 (T.p.obj t₁)) n₁ (T.p.obj t₁) (inv n₂)
    · change a.map m₁ ≫ i.hom = (r y₁ ≫ b.map (n₁ ≫ inv n₂) ≫ s y₂) ≫ a.map m₂
      simp only [w₁, w₂, b.map_comp, Category.assoc, reassoc_of% hsr y₂, reassoc_of% w₃]
    · change p.map (a.map m₁) ≫ j.hom = (p.map (r y₁) ≫ β' (a'.obj y₁)) ≫ g.map (p'.map n₁ ≫ ψ₂)
      simp only [w₁, g.map_comp, p.map_comp, Category.assoc, hw]
      rw [reassoc_of% hβ n₁]
    · exact IsHomLift.of_fac' _ _ _ hm rfl hm'

end SatakeTheory.MainEquivalence

end
