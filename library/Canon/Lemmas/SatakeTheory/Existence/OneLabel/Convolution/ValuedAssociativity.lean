/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.SystemValues

/-!
# Associativity of products of values

If two sums of composites of classes on a threefold product are associated up to a constant, then
so are the sums of the composites of the products of values that belong to the classes, up to a
constant that does not depend on the modules.

## Main results

* `SatakeTheory.SystemValues.exists_unit_assoc`
-/

noncomputable section

universe w v v' u u' v₂ u₂

open CategoryTheory Limits Abelian LanglandsSatake MonoidalCategory Functor.LaxMonoidal
  Functor.Monoidal

namespace SatakeTheory.SystemValues

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {𝒞 : V → Type u₂} [∀ P, Category.{v₂} (𝒞 P)] [∀ P, MonoidalCategory (𝒞 P)]
  [∀ P, Preadditive (𝒞 P)] {pull : ∀ {P Q : V}, (P ⟶ Q) → 𝒞 Q ⥤ 𝒞 P} (S : SystemValues E pull)
  {k : Type*} [Field k] [∀ P, Linear k (M P)] [∀ {P Q : V} (f : P ⟶ Q), (Φ.pull f).Linear k]
  [∀ {P Q : V} (f : P ⟶ Q), (pull f).Monoidal] (κ : PullbackComp pull)
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  (N : AssociatorSystem E) [∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)]
  {P Q R U V' W : V} (hP : S.good P) (hQ : S.good Q) (hR : S.good R) (hU : S.good U)
  (hV : S.good V') (hW : S.good W) {μPQ : (E.tensor.obj P).obj Q ⟶ U}
  {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ V'}
  {μPV : (E.tensor.obj P).obj V' ⟶ W}
  (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPV = E.tmap μPQ (𝟙 R) ≫ μUR)

/-- Composites with equal parts. -/
theorem comp_replace_mid' {C : Type*} [Category* C] {x y a b c a' c' : C} {i : x ⟶ a} {p : a ⟶ b}
    {f : b ⟶ c} {o : c ⟶ y} {i' : x ⟶ a'} {q : a' ⟶ a} {p' : a ⟶ b} {f' : b ⟶ c'} {o' : c' ⟶ y}
    {c₀ : b ⟶ b} {c₃ : a ⟶ a} (k₀ : f ≫ o = c₀ ≫ f' ≫ o') (k₃ : i' ≫ q = i ≫ c₃)
    (e : p ≫ c₀ = c₃ ≫ p') : i ≫ (p ≫ f) ≫ o = i' ≫ (q ≫ p' ≫ f') ≫ o' := by
  simp only [Category.assoc, k₀, reassoc_of% e, reassoc_of% k₃]

/-- Isomorphisms whose inverses differ by a map. -/
theorem hom_eq_comp_of_inv_eq {C : Type*} [Category* C] {X Y : C} {p p' : X ≅ Y} {c : X ⟶ X}
    (h : p'.inv = p.inv ≫ c) : p.hom = c ≫ p'.hom := by
  rw [← cancel_mono p'.inv, Category.assoc, Iso.hom_inv_id, h, Iso.hom_inv_id_assoc,
    Category.comp_id]

/-- The two threefold products of modules agree. -/
def tripleIso (P Q R : V) :
    S.triple' P Q R ⋙ restrictFunctor (S.prop_pull (N.assocV P Q R)) ≅ S.triple P Q R :=
  let e (A : M P) (B : M Q) (C : M R) := asIso (N.assocM A B C)
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (e X.1.1.obj X.1.2.obj X.2.obj)) fun f =>
    ObjectProperty.hom_ext _ (by
      have h := N.assocM_naturality f.1.1.hom f.1.2.hom f.2.hom
      refine Eq.trans ?_ (h.trans ?_)
      · rfl
      · rfl)

/-- The inverse image along a composite. -/
def compIso {P Q W : V} (g : P ⟶ Q) (f : Q ⟶ W) (h : P ⟶ W) (e : g ≫ f = h) :
    restrictFunctor (S.prop_pull h) ≅
      restrictFunctor (S.prop_pull f) ⋙ restrictFunctor (S.prop_pull g) :=
  let i (A : M W) := asIso ((Φ.compMap g f h e).app A)
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (i X.obj)) fun a =>
    ObjectProperty.hom_ext _ ((Φ.compMap g f h e).naturality a.hom)

omit [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
  IsIso ((Φ.compMap g f h e).app K)] in
/-- Multiples of the second class of a composite. -/
theorem dualFirstComp_smul {A : M P} {B : M Q} {C : M R} {D : M W} {T : M U} {m n l : ℕ}
    (h : m + n = l) (x : Ext (((E.ext P Q).obj A).obj B) ((Φ.pull μPQ).obj T) m)
    (y : Ext (((E.ext U R).obj T).obj C) ((Φ.pull μUR).obj D) n) (c : k) :
    AssociatorSystem.dualFirstComp h x (c • y) = c • AssociatorSystem.dualFirstComp h x y := by
  have e := ((Φ.pull (E.tmap μPQ (𝟙 R))).mapExtLinearMap k _ _ n).map_smul c y
  rw [Functor.mapExtLinearMap_apply, Functor.mapExtLinearMap_apply] at e
  simp only [AssociatorSystem.dualFirstComp, e, Ext.comp_smul]

variable (a₁ : N.assocV P Q R ≫ S.fst P ((E.tensor.obj Q).obj R) =
    S.fst ((E.tensor.obj P).obj Q) R ≫ S.fst P Q)
  (a₂ : N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ S.fst Q R =
    S.fst ((E.tensor.obj P).obj Q) R ≫ S.snd P Q)
  (a₃ : N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ S.snd Q R =
    S.snd ((E.tensor.obj P).obj Q) R)

/-- **Classes that are associated up to a constant give products of values that are associated up
to a constant.** -/
theorem exists_unit_assoc (h₁ : HasScalarEndomorphisms k (S.firstMid' (R := R) μPQ))
    (h₂ : HasScalarEndomorphisms k (S.lastMid' μQR P))
    (h₃ : HasScalarEndomorphisms k (S.triple P Q R))
    (h₀ : HasScalarEndomorphisms k (restrictFunctor (S.prop_pull (E.tmap μPQ (𝟙 R) ≫ μUR))))
    {r₁ r₂ r₃ r s a b r' s' a' : ℤ} {m n m' n' l : ℕ} (e : r₁ + r₂ = r) (hm : m + r = s)
    (d : s + r₃ = a) (hn : n + a = b) (hl : m + n = l) (e' : r₂ + r₃ = r') (hm' : m' + r' = s')
    (d' : r₁ + s' = a') (hn' : n' + a' = b) (hl' : m' + n' = l) :
    ∃ ζ : kˣ, ∀ {A : (S.prop P).FullSubcategory} {B : (S.prop Q).FullSubcategory}
      {C : (S.prop R).FullSubcategory} {D : (S.prop W).FullSubcategory} {ι ι' : Type} [Fintype ι]
      [Fintype ι'] {T : ι → (S.prop U).FullSubcategory} {T' : ι' → (S.prop V').FullSubcategory}
      (x : ∀ i, Ext (((E.ext P Q).obj A.obj).obj B.obj) ((Φ.pull μPQ).obj (T i).obj) m)
      (y : ∀ i, Ext (((E.ext U R).obj (T i).obj).obj C.obj) ((Φ.pull μUR).obj D.obj) n)
      (x' : ∀ i, Ext (((E.ext Q R).obj B.obj).obj C.obj) ((Φ.pull μQR).obj (T' i).obj) m')
      (y' : ∀ i, Ext (((E.ext P V').obj A.obj).obj (T' i).obj) ((Φ.pull μPV).obj D.obj) n') (t : k),
      N.AreDualAssociated hμ (t • ∑ i, AssociatorSystem.dualFirstComp hl (x i) (y i))
        (∑ i, AssociatorSystem.dualLastComp hl' (x' i) (y' i)) →
      ∑ i, κ.pullMul rfl rfl rfl (S.mul hP hQ hU μPQ e hm (x i)) ▷
          (pull (S.snd ((E.tensor.obj P).obj Q) R)).obj (((S.value hR).obj r₃).obj C) ≫
        κ.pullMul (S.tmap_fst μPQ (𝟙 R)) (S.tmap_id_snd μPQ R) rfl
          (S.mul hU hR hW μUR d hn (((ζ : k) * t) • y i)) =
      ∑ i, κ.pullTriple a₁ a₂ a₃ hμ ((α_ _ _ _).hom ≫
        (pull (S.fst P ((E.tensor.obj Q).obj R))).obj (((S.value hP).obj r₁).obj A) ◁
            κ.pullMul rfl rfl rfl (S.mul hQ hR hV μQR e' hm' (x' i)) ≫
          κ.pullMul (S.tmap_id_fst μQR P) (S.tmap_snd (𝟙 P) μQR) rfl
            (S.mul hP hV hW μPV d' hn' (y' i))) := by
  have hPQ := S.good_tensor hP hQ
  have hQR := S.good_tensor hQ hR
  have hZ := S.good_tensor hPQ hR
  have hZ' := S.good_tensor hP hQR
  let v := S.value hZ
  obtain ⟨u, i, o, H⟩ := S.exists_first (k := k) hP hQ hU κ hR hW μPQ μUR h₁ e hm d hn
    (c := r + r₃) rfl hl (by omega)
  obtain ⟨u', i₁, o₁, H₁⟩ := S.exists_last (k := k) hP hQ hV κ hR hW μQR μPV h₂ e' hm' d' hn'
    (c := r + r₃) (by omega) hl' (by omega)
  obtain ⟨i', o', H'⟩ := exists_pullTriple κ a₁ a₂ a₃ hμ (S.lift hZ hZ' (N.assocV P Q R)) i₁ o₁
  let f := S.compIso (E.tmap μPQ (𝟙 R)) μUR _ rfl
  let f' := S.compIso (N.assocV P Q R) _ _ hμ ≪≫ Functor.isoWhiskerRight
    (S.compIso (E.tmap (𝟙 P) μQR) μPV _ rfl) (restrictFunctor (S.prop_pull (N.assocV P Q R)))
  obtain ⟨c₃, hc₃⟩ := h₃.exists_hom_eq (v.obj (r + r₃)) i
    (i' ≪≫ Functor.isoWhiskerRight (S.tripleIso N P Q R) (v.obj (r + r₃)))
  obtain ⟨c₀, hc₀⟩ := h₀.exists_hom_eq (v.obj b) (Functor.isoWhiskerRight f (v.obj b) ≪≫ o).symm
    (Functor.isoWhiskerRight f' (v.obj b) ≪≫ o').symm
  refine ⟨c₃ * u' * (u * c₀)⁻¹, fun {A B C D ι ι' _ _ T T'} x y x' y' t ⟨z, hz, hz'⟩ => ?_⟩
  have hb : l + (r + r₃) = b := by omega
  let X := S.triple P Q R |>.obj ((A, B), C)
  let Y := (restrictFunctor (S.prop_pull (E.tmap μPQ (𝟙 R) ≫ μUR))).obj D
  have k₃ : i'.hom.app ((A, B), C) ≫
      (v.obj (r + r₃)).map ((S.tripleIso N P Q R).hom.app ((A, B), C)) =
      i.hom.app ((A, B), C) ≫ (v.obj (r + r₃)).map ((c₃ : k) • 𝟙 X) := hc₃ ((A, B), C)
  have k₀ : (v.obj b).map (f.hom.app D) ≫ o.hom.app D =
      (v.obj b).map ((c₀ : k) • 𝟙 Y) ≫ (v.obj b).map (f'.hom.app D) ≫ o'.hom.app D := by
    let p := Functor.isoWhiskerRight f (v.obj b) ≪≫ o
    let p' := Functor.isoWhiskerRight f' (v.obj b) ≪≫ o'
    have h : p'.inv.app D = p.inv.app D ≫ (v.obj b).map ((c₀ : k) • 𝟙 Y) := hc₀ D
    exact hom_eq_comp_of_inv_eq (p := p.app D) (p' := p'.app D) h
  have hL : ∀ c : k, ∑ j, (u : k) • AssociatorSystem.dualFirstComp hl (x j) ((c * t) • y j) =
      ((u : k) * c) • z.comp (Ext.mk₀ (f.hom.app D).hom) (add_zero l) := fun c => by
    refine Eq.trans ?_ (congrArg (((u : k) * c) • ·) hz.symm)
    refine Eq.trans ?_ (mul_smul _ t _)
    simp only [dualFirstComp_smul, ← Finset.smul_sum, smul_smul, mul_assoc]
  have hR' : ∑ j, ((u' : k) • AssociatorSystem.dualLastComp hl' (x' j) (y' j)).mapExactFunctor
      (Φ.pull (N.assocV P Q R)) =
      (u' : k) • (Ext.mk₀ ((S.tripleIso N P Q R).hom.app ((A, B), C)).hom).comp
        (z.comp (Ext.mk₀ (f'.hom.app D).hom) (add_zero l)) (zero_add l) := by
    refine Eq.trans ?_ (congrArg ((u' : k) • ·) hz'.symm)
    let L := (Φ.pull (N.assocV P Q R)).mapExtLinearMap k (((E.ext P _).obj A.obj).obj
      (((E.ext Q R).obj B.obj).obj C.obj))
      ((Φ.pull (E.tmap (𝟙 P) μQR)).obj ((Φ.pull μPV).obj D.obj)) l
    refine Eq.trans (b := L (∑ j, (u' : k) • AssociatorSystem.dualLastComp hl' (x' j) (y' j))) ?_ ?_
    · exact (map_sum L _ _).symm
    · rw [← Finset.smul_sum, L.map_smul]
      rfl
  have hv (c : k) := v.map_smul_comp_mk₀ (X := X) (Y := Y) ((u : k) * c) z (f.hom.app D) hb
  have hv' := v.map_smul_mk₀_comp (X := (restrictFunctor (S.prop_pull (N.assocV P Q R))).obj
    ((S.triple' P Q R).obj ((A, B), C))) (X' := X) (Y := Y) (u' : k)
    ((S.tripleIso N P Q R).hom.app ((A, B), C)) z (f'.hom.app D) hb
  let ζ : k := (c₃ * u' * (u * c₀)⁻¹ : kˣ)
  have hF := (Finset.sum_congr rfl fun j _ => H (x j) ((ζ * t) • y j)).trans
    ((v.sum_comp_map_comp hb (i.hom.app ((A, B), C)) (o.hom.app D) _).trans
      (congrArg (fun g => i.hom.app ((A, B), C) ≫ g ≫ o.hom.app D)
        ((congrArg (v.map hb) (hL ζ)).trans (hv ζ))))
  have hG := (Finset.sum_congr rfl fun j _ => (congrArg (κ.pullTriple a₁ a₂ a₃ hμ)
    (H₁ (x' j) (y' j))).trans (H' ((A, B), C) D (by omega) _)).trans
      ((v.sum_comp_map_comp hb (i'.hom.app ((A, B), C)) (o'.hom.app D) _).trans
        (congrArg (fun g => i'.hom.app ((A, B), C) ≫ g ≫ o'.hom.app D)
          ((congrArg (v.map hb) hR').trans hv')))
  refine hF.trans (Eq.trans ?_ hG.symm)
  have e₁ := v.map_smul' (X := X) (Y := Y) (c₀ : k) (((u : k) * ζ) • z) hb
  have e₂ := v.map_smul (X := X) (Y := Y) (c₃ : k) ((u' : k) • z) hb
  have e₃ : (c₀ : k) • ((u : k) * ζ) • z = (c₃ : k) • (u' : k) • z := by
    rw [smul_smul, smul_smul]
    congr 1
    have h : c₀ * (u * (c₃ * u' * (u * c₀)⁻¹)) = c₃ * u' := by
      rw [← mul_assoc, mul_comm c₀ u, mul_comm, inv_mul_cancel_right]
    exact congrArg Units.val h
  exact comp_replace_mid' k₀ k₃
    (e₁.symm.trans ((congrArg (v.map (X := X) (Y := Y) hb) e₃).trans e₂))

end SatakeTheory.SystemValues
