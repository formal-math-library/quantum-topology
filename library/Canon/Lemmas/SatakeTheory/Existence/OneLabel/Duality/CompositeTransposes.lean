import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductDuality

/-!
# Transposes of composites over products of maps

A class `x` out of the inverse image of `N` along `μ` and a class `y` with values in the product of
`N` and `C` have a composite over `μ × 1`, by the comparison of the inverse image of a product with
the product of the inverse images.  Its transpose is the composite of the transposes, up to a
constant that depends on the spaces alone; likewise over `1 × μ`.

## Main results

* `LanglandsSatake.ExternalSystem.thetaLeftObj`, `LanglandsSatake.ExternalSystem.thetaRightObj`: the
  comparisons in the other variable.
* `SatakeTheory.ProductDuality.exists_map_comp_thetaLeft`,
  `SatakeTheory.ProductDuality.exists_map_comp_thetaRight`: the transposes.
-/

noncomputable section

universe t t₁ w v v' u u'

open CategoryTheory Limits Abelian LanglandsSatake ExtExternal

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]

namespace LanglandsSatake.ExternalSystem

variable {P U Q : V} (μ : P ⟶ U)

instance isIso_thetaLeft (C : M Q) (A : M U) : IsIso ((E.thetaLeft μ C).app A) := by
  have : IsIso (E.theta μ (𝟙 Q) A C ≫ ((E.ext P Q).obj _).map ((Φ.idMap Q).app C)) := inferInstance
  exact this

instance isIso_thetaRight (A : M Q) (C : M U) : IsIso ((E.thetaRight μ A).app C) := by
  have : IsIso (E.theta (𝟙 Q) μ A C ≫ ((E.ext Q P).map ((Φ.idMap Q).app A)).app _) := inferInstance
  exact this

omit [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)] in
/-- The comparison along `μ × 1` is natural in the second variable. -/
theorem thetaLeft_naturality_right (A : M U) {C C' : M Q} (c : C ⟶ C') :
    (Φ.pull (E.tmap μ (𝟙 Q))).map (((E.ext U Q).obj A).map c) ≫ (E.thetaLeft μ C').app A =
      (E.thetaLeft μ C).app A ≫ ((E.ext P Q).obj ((Φ.pull μ).obj A)).map c := by
  have h := (Φ.idMap Q).naturality c
  dsimp [thetaLeft] at h ⊢
  rw [reassoc_of% E.theta_naturality_right μ (𝟙 Q) A c, Category.assoc,
    ← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_comp]

omit [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)] in
/-- The comparison along `1 × μ` is natural in the first variable. -/
theorem thetaRight_naturality_left (C : M U) {A A' : M Q} (a : A ⟶ A') :
    (Φ.pull (E.tmap (𝟙 Q) μ)).map (((E.ext Q U).map a).app C) ≫ (E.thetaRight μ A').app C =
      (E.thetaRight μ A).app C ≫ ((E.ext Q P).map a).app ((Φ.pull μ).obj C) := by
  have h := congrArg (fun b => ((E.ext Q P).map b).app ((Φ.pull μ).obj C))
    ((Φ.idMap Q).naturality a)
  dsimp [thetaRight] at h ⊢
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app,
    NatTrans.comp_app] at h
  rw [reassoc_of% E.theta_naturality_left (𝟙 Q) μ a C, Category.assoc, h]

/-- The comparison along `μ × 1` as an isomorphism, natural in the second variable. -/
def thetaLeftObj (A : M U) :
    (E.ext U Q).obj A ⋙ Φ.pull (E.tmap μ (𝟙 Q)) ≅ (E.ext P Q).obj ((Φ.pull μ).obj A) :=
  NatIso.ofComponents (fun C => asIso ((E.thetaLeft μ C).app A))
    fun c => E.thetaLeft_naturality_right μ A c

/-- The comparison along `1 × μ` as an isomorphism, natural in the first variable. -/
def thetaRightObj (C : M U) :
    (E.ext Q U).flip.obj C ⋙ Φ.pull (E.tmap (𝟙 Q) μ) ≅ (E.ext Q P).flip.obj ((Φ.pull μ).obj C) :=
  NatIso.ofComponents (fun A => asIso ((E.thetaRight μ A).app C))
    fun a => E.thetaRight_naturality_left μ C a

/-- The comparison along `μ × 1` as an isomorphism of functors. -/
def thetaLeftIso (C : M Q) :
    (E.ext U Q).flip.obj C ⋙ Φ.pull (E.tmap μ (𝟙 Q)) ≅ Φ.pull μ ⋙ (E.ext P Q).flip.obj C :=
  NatIso.ofComponents (fun A => asIso ((E.thetaLeft μ C).app A)) fun a =>
    (E.thetaLeft μ C).naturality a

/-- The comparison along `1 × μ` as an isomorphism of functors. -/
def thetaRightIso (A : M Q) :
    (E.ext Q U).obj A ⋙ Φ.pull (E.tmap (𝟙 Q) μ) ≅ Φ.pull μ ⋙ (E.ext Q P).obj A :=
  NatIso.ofComponents (fun C => asIso ((E.thetaRight μ A).app C)) fun c =>
    (E.thetaRight μ A).naturality c

end LanglandsSatake.ExternalSystem

namespace SatakeTheory.ProductDuality

variable [∀ P, HasExt.{w} (M P)] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), ((E.ext P Q).obj A).Linear k]
  [∀ {P Q : V} (B : M Q), ((E.ext P Q).flip.obj B).Linear k]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [∀ P, EnoughInjectives (M P)] (D : ProductDuality.{t, t₁} E k) {P Q R U W : V}

/-- The transposes of the comparison along `μ × 1` at the unit. -/
theorem exists_map_thetaLeft (hP : D.good P) (hU : D.good U) (hR : D.good R) (μ : P ⟶ U) :
    ∃ r : k, r ≠ 0 ∧ ∀ {N : M U} (_ : D.cell N) (ν : (D.trans U).Dual N),
      (D.trans _).map ((D.fstLift hP hR).dual ((D.lift hP μ).dual ν))
        ((D.lift (D.good_tensor hP hR) (E.tmap μ (𝟙 R))).dual ((D.fstLift hU hR).dual ν))
          (Ext.mk₀ (inv ((E.thetaLeft μ (D.one R)).app N))) =
        r • Ext.mk₀ ((E.thetaLeft μ (D.one R)).app N) := by
  have : IsIso (Φ.compMap (D.fst P R) μ _ rfl) := NatIso.isIso_of_isIso_app _
  obtain ⟨r, hr, h⟩ := exists_smul_of_iso (D.good_tensor hP hR) hU
    ((D.lift hP μ).comp (D.fstLift hP hR))
    ((D.fstLift hU hR).comp (D.lift (D.good_tensor hP hR) (E.tmap μ (𝟙 R))))
    (E.thetaLeftIso μ (D.one R)).symm
    (Functor.isoWhiskerLeft (Φ.pull μ) (D.fstIso P R) ≪≫
      (asIso (Φ.compMap (D.fst P R) μ _ rfl)).symm)
  exact ⟨r, hr, h⟩

/-- The transposes of the comparison along `1 × μ` at the unit. -/
theorem exists_map_thetaRight (hP : D.good P) (hU : D.good U) (hR : D.good R) (μ : P ⟶ U) :
    ∃ r : k, r ≠ 0 ∧ ∀ {N : M U} (_ : D.cell N) (ν : (D.trans U).Dual N),
      (D.trans _).map ((D.sndLift hR hP).dual ((D.lift hP μ).dual ν))
        ((D.lift (D.good_tensor hR hP) (E.tmap (𝟙 R) μ)).dual ((D.sndLift hR hU).dual ν))
          (Ext.mk₀ (inv ((E.thetaRight μ (D.one R)).app N))) =
        r • Ext.mk₀ ((E.thetaRight μ (D.one R)).app N) := by
  have : IsIso (Φ.compMap (D.snd R P) μ _ rfl) := NatIso.isIso_of_isIso_app _
  obtain ⟨r, hr, h⟩ := exists_smul_of_iso (D.good_tensor hR hP) hU
    ((D.lift hP μ).comp (D.sndLift hR hP))
    ((D.sndLift hR hU).comp (D.lift (D.good_tensor hR hP) (E.tmap (𝟙 R) μ)))
    (E.thetaRightIso μ (D.one R)).symm
    (Functor.isoWhiskerLeft (Φ.pull μ) (D.sndIso R P) ≪≫
      (asIso (Φ.compMap (D.snd R P) μ _ rfl)).symm)
  exact ⟨r, hr, h⟩

variable [∀ {P Q : V} (f : P ⟶ Q), (Φ.pull f).Linear k]

/-- **The transpose of a composite over `μ × 1`.** -/
theorem exists_map_comp_thetaLeft (hP : D.good P) (hU : D.good U) (hR : D.good R) (μ : P ⟶ U) :
    ∃ r : k, r ≠ 0 ∧ ∀ {N : M U} (hN : D.cell N) (ν : (D.trans U).Dual N) {Z : M P} (hZ : D.cell Z)
      (ζ : (D.trans P).Dual Z) {C : M R} (hC : D.cell C) (γ : (D.trans R).Dual C)
      {Y : M ((E.tensor.obj U).obj R)} (υ : (D.trans _).Dual Y) {m n l : ℕ} (h : m + n = l)
      (h' : n + m = l) (x : Ext.{w} ((Φ.pull μ).obj N) Z n)
      (_ : ∀ q < n, Subsingleton (Ext.{w} ((Φ.pull μ).obj N) Z q))
      (y : Ext.{w} Y (((E.ext U R).obj N).obj C) m),
      (D.trans _).map ((D.lift (D.good_tensor hP hR) (E.tmap μ (𝟙 R))).dual υ)
          (prodDual hP hR hZ hC ζ γ) ((y.mapExactFunctor (Φ.pull (E.tmap μ (𝟙 R)))).comp
            ((Ext.mk₀ ((E.thetaLeft μ C).app N)).comp
              (x.mapExactFunctor ((E.ext P R).flip.obj C)) (zero_add n)) h) =
        r • (((D.trans P).map ((D.lift hP μ).dual ν) ζ x).mapExactFunctor
          ((E.ext P R).flip.obj C)).comp ((Ext.mk₀ (inv ((E.thetaLeft μ C).app N))).comp
            (((D.trans _).map υ (prodDual hU hR hN hC ν γ) y).mapExactFunctor
              (Φ.pull (E.tmap μ (𝟙 R)))) (zero_add m)) h' := by
  obtain ⟨s, hs, H⟩ := D.exists_map_thetaLeft hP hU hR μ
  refine ⟨(s * 1)⁻¹ * 1, by simpa using hs,
    fun {N} hN ν {Z} hZ ζ {C} hC γ {Y} υ {m n l} h h' x hn y => ?_⟩
  obtain ⟨c, z, hz, hc, -⟩ := D.exists_class hR hC
  have h₁ := D.tame_of_cell hR (D.cell_one hR)
  have h₂ := D.tame_pull hP μ (D.tame_of_cell hU hN)
  have h₃ := D.tame_of_cell hR hC
  have h₄ := D.tame_of_cell hP hZ
  exact (isLeft_prodDual hU hR hN hC ν γ).map_comp_eq
    (D.lift (D.good_tensor hP hR) (E.tmap μ (𝟙 R))) (E.thetaLeftObj μ N) one_ne_zero (H hN ν) hs
    (isLeft_prodDual hP hR hZ hC ζ γ) hz hc
    (D.exists_smul_id hR hC) (fun n => (D.bijective_product hP hR h₄ h₂ h₃ h₃ n).2)
    (fun n => (D.bijective_product hP hR h₄ h₂ h₃ h₁ n).1) υ hn x y h h'

/-- **The transpose of a composite over `1 × μ`.** -/
theorem exists_map_comp_thetaRight (hP : D.good P) (hU : D.good U) (hR : D.good R) (μ : P ⟶ U) :
    ∃ r : k, r ≠ 0 ∧ ∀ {N : M U} (hN : D.cell N) (ν : (D.trans U).Dual N) {Z : M P} (hZ : D.cell Z)
      (ζ : (D.trans P).Dual Z) {A : M R} (hA : D.cell A) (α : (D.trans R).Dual A)
      {Y : M ((E.tensor.obj R).obj U)} (υ : (D.trans _).Dual Y) {m n l : ℕ} (h : m + n = l)
      (h' : n + m = l) (x : Ext.{w} ((Φ.pull μ).obj N) Z n)
      (_ : ∀ q < n, Subsingleton (Ext.{w} ((Φ.pull μ).obj N) Z q))
      (y : Ext.{w} Y (((E.ext R U).obj A).obj N) m),
      (D.trans _).map ((D.lift (D.good_tensor hR hP) (E.tmap (𝟙 R) μ)).dual υ)
          (prodDual hR hP hA hZ α ζ) ((y.mapExactFunctor (Φ.pull (E.tmap (𝟙 R) μ))).comp
            ((Ext.mk₀ ((E.thetaRight μ A).app N)).comp
              (x.mapExactFunctor ((E.ext R P).obj A)) (zero_add n)) h) =
        r • (((D.trans P).map ((D.lift hP μ).dual ν) ζ x).mapExactFunctor
          ((E.ext R P).obj A)).comp ((Ext.mk₀ (inv ((E.thetaRight μ A).app N))).comp
            (((D.trans _).map υ (prodDual hR hU hA hN α ν) y).mapExactFunctor
              (Φ.pull (E.tmap (𝟙 R) μ))) (zero_add m)) h' := by
  obtain ⟨s, hs, H⟩ := D.exists_map_thetaRight hP hU hR μ
  obtain ⟨r₀, hr₀, h₀⟩ := D.exists_isLeft_flip hR hU
  obtain ⟨r₁, hr₁, h₁⟩ := D.exists_isLeft_flip hR hP
  refine ⟨(s * r₀)⁻¹ * r₁, mul_ne_zero (inv_ne_zero (mul_ne_zero hs hr₀)) hr₁,
    fun {N} hN ν {Z} hZ ζ {A} hA α {Y} υ {m n l} h h' x hn y => ?_⟩
  obtain ⟨c, z, hz, hc, -⟩ := D.exists_class hR hA
  have t₁ := D.tame_of_cell hR (D.cell_one hR)
  have t₂ := D.tame_pull hP μ (D.tame_of_cell hU hN)
  have t₃ := D.tame_of_cell hR hA
  have t₄ := D.tame_of_cell hP hZ
  exact (h₀ hA hN α ν).map_comp_eq (D.lift (D.good_tensor hR hP) (E.tmap (𝟙 R) μ))
    (E.thetaRightObj μ N) hr₀ (H hN ν) hs (h₁ hA hZ α ζ) hz hc
    (D.exists_smul_id hR hA)
    (fun n => ((bijective_product_flip _ _ _ _ _ n).2 (D.bijective_product hR hP t₃ t₃ t₄ t₂ n)).2)
    (fun n => ((bijective_product_flip _ _ _ _ _ n).2 (D.bijective_product hR hP t₃ t₁ t₄ t₂ n)).1)
    υ hn x y h h'

end SatakeTheory.ProductDuality
