import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.AssociatedTransposes
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.CompositeTransposes

/-!
# Transposes of associated classes

Classes `μ^*N ⟶ A ⊠ B` for compositions `μ` of spaces have composites over the threefold products,
in two ways.  If two sums of such composites agree, then so do the sums of the composites of the
transposes `A ⊠ B ⟶ μ^*N`, up to a constant that depends on the spaces alone.

## Main definitions

* `LanglandsSatake.AssociatorSystem.firstComp`, `LanglandsSatake.AssociatorSystem.lastComp`: the two
  composites; `dualFirstComp`, `dualLastComp`: those of classes in the other direction.
* `LanglandsSatake.AssociatorSystem.AreAssociated`,
  `LanglandsSatake.AssociatorSystem.AreDualAssociated`: agreement on the threefold product.
* `SatakeTheory.ProductDuality.transpose`: the transpose of a class with values in a product.

## Main results

* `SatakeTheory.ProductDuality.exists_areDualAssociated`: transposes of associated classes.
-/

noncomputable section

universe t t₁ w v v' u u'

open CategoryTheory Limits Abelian LanglandsSatake ExtExternal

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {P Q R U V' W : V}

namespace LanglandsSatake.AssociatorSystem

section

variable {μ : (E.tensor.obj P).obj Q ⟶ U} {ν : (E.tensor.obj U).obj R ⟶ W} {A : M P} {B : M Q}
  {C : M R} {D : M W} {N : M U} {m n l : ℕ}

/-- The composite `(μ × 1)^*ν^*D ⟶ μ^*N ⊠ C ⟶ (A ⊠ B) ⊠ C` of two classes. -/
def firstComp (h : n + m = l) (x : Ext ((Φ.pull μ).obj N) (((E.ext P Q).obj A).obj B) m)
    (y : Ext ((Φ.pull ν).obj D) (((E.ext U R).obj N).obj C) n) :
    Ext ((Φ.pull (E.tmap μ (𝟙 R))).obj ((Φ.pull ν).obj D))
      (((E.ext _ R).obj (((E.ext P Q).obj A).obj B)).obj C) l :=
  (y.mapExactFunctor (Φ.pull (E.tmap μ (𝟙 R)))).comp ((Ext.mk₀ ((E.thetaLeft μ C).app N)).comp
    (x.mapExactFunctor ((E.ext _ R).flip.obj C)) (zero_add m)) h

/-- The composite `(A ⊠ B) ⊠ C ⟶ μ^*N ⊠ C ⟶ (μ × 1)^*ν^*D` of two classes. -/
def dualFirstComp [IsIso ((E.thetaLeft μ C).app N)] (h : m + n = l)
    (x : Ext (((E.ext P Q).obj A).obj B) ((Φ.pull μ).obj N) m)
    (y : Ext (((E.ext U R).obj N).obj C) ((Φ.pull ν).obj D) n) :
    Ext (((E.ext _ R).obj (((E.ext P Q).obj A).obj B)).obj C)
      ((Φ.pull (E.tmap μ (𝟙 R))).obj ((Φ.pull ν).obj D)) l :=
  (x.mapExactFunctor ((E.ext _ R).flip.obj C)).comp
    ((Ext.mk₀ (inv ((E.thetaLeft μ C).app N))).comp
      (y.mapExactFunctor (Φ.pull (E.tmap μ (𝟙 R)))) (zero_add n)) h

end

section

variable {μ : (E.tensor.obj Q).obj R ⟶ V'} {ν : (E.tensor.obj P).obj V' ⟶ W} {A : M P} {B : M Q}
  {C : M R} {D : M W} {N : M V'} {m n l : ℕ}

/-- The composite `(1 × μ)^*ν^*D ⟶ A ⊠ μ^*N ⟶ A ⊠ (B ⊠ C)` of two classes. -/
def lastComp (h : n + m = l) (x : Ext ((Φ.pull μ).obj N) (((E.ext Q R).obj B).obj C) m)
    (y : Ext ((Φ.pull ν).obj D) (((E.ext P V').obj A).obj N) n) :
    Ext ((Φ.pull (E.tmap (𝟙 P) μ)).obj ((Φ.pull ν).obj D))
      (((E.ext P _).obj A).obj (((E.ext Q R).obj B).obj C)) l :=
  (y.mapExactFunctor (Φ.pull (E.tmap (𝟙 P) μ))).comp ((Ext.mk₀ ((E.thetaRight μ A).app N)).comp
    (x.mapExactFunctor ((E.ext P _).obj A)) (zero_add m)) h

/-- The composite `A ⊠ (B ⊠ C) ⟶ A ⊠ μ^*N ⟶ (1 × μ)^*ν^*D` of two classes. -/
def dualLastComp [IsIso ((E.thetaRight μ A).app N)] (h : m + n = l)
    (x : Ext (((E.ext Q R).obj B).obj C) ((Φ.pull μ).obj N) m)
    (y : Ext (((E.ext P V').obj A).obj N) ((Φ.pull ν).obj D) n) :
    Ext (((E.ext P _).obj A).obj (((E.ext Q R).obj B).obj C))
      ((Φ.pull (E.tmap (𝟙 P) μ)).obj ((Φ.pull ν).obj D)) l :=
  (x.mapExactFunctor ((E.ext P _).obj A)).comp
    ((Ext.mk₀ (inv ((E.thetaRight μ A).app N))).comp
      (y.mapExactFunctor (Φ.pull (E.tmap (𝟙 P) μ))) (zero_add n)) h

end

variable (N : AssociatorSystem E) {μPQ : (E.tensor.obj P).obj Q ⟶ U}
  {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ V'}
  {μPV : (E.tensor.obj P).obj V' ⟶ W}
  (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPV = E.tmap μPQ (𝟙 R) ≫ μUR)
  {A : M P} {B : M Q} {C : M R} {D : M W} {l : ℕ}

/-- Classes out of the two ways to pull back agree on the threefold product. -/
def AreAssociated
    (z : Ext ((Φ.pull (E.tmap μPQ (𝟙 R))).obj ((Φ.pull μUR).obj D))
      (((E.ext _ R).obj (((E.ext P Q).obj A).obj B)).obj C) l)
    (z' : Ext ((Φ.pull (E.tmap (𝟙 P) μQR)).obj ((Φ.pull μPV).obj D))
      (((E.ext P _).obj A).obj (((E.ext Q R).obj B).obj C)) l) : Prop :=
  (Ext.mk₀ ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app D)).comp z (zero_add l) =
    (Ext.mk₀ ((Φ.compMap (N.assocV P Q R) _ _ hμ).app D ≫
      (Φ.pull (N.assocV P Q R)).map ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app D))).comp
        ((z'.mapExactFunctor (Φ.pull (N.assocV P Q R))).comp (Ext.mk₀ (N.assocM A B C))
          (add_zero l)) (zero_add l)

/-- Classes with values in the two ways to pull back agree on the threefold product. -/
def AreDualAssociated
    (z : Ext (((E.ext _ R).obj (((E.ext P Q).obj A).obj B)).obj C)
      ((Φ.pull (E.tmap μPQ (𝟙 R))).obj ((Φ.pull μUR).obj D)) l)
    (z' : Ext (((E.ext P _).obj A).obj (((E.ext Q R).obj B).obj C))
      ((Φ.pull (E.tmap (𝟙 P) μQR)).obj ((Φ.pull μPV).obj D)) l) : Prop :=
  ∃ x : Ext (((E.ext _ R).obj (((E.ext P Q).obj A).obj B)).obj C)
      ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).obj D) l,
    x.comp (Ext.mk₀ ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app D)) (add_zero l) = z ∧
    (Ext.mk₀ (N.assocM A B C)).comp (x.comp (Ext.mk₀ ((Φ.compMap (N.assocV P Q R) _ _ hμ).app D ≫
      (Φ.pull (N.assocV P Q R)).map ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app D))) (add_zero l))
        (zero_add l) = z'.mapExactFunctor (Φ.pull (N.assocV P Q R))

end LanglandsSatake.AssociatorSystem

namespace SatakeTheory.ProductDuality

open AssociatorSystem

variable {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), ((E.ext P Q).obj A).Linear k]
  [∀ {P Q : V} (B : M Q), ((E.ext P Q).flip.obj B).Linear k]
  [∀ {P Q : V} (f : P ⟶ Q), (Φ.pull f).Linear k] [∀ P, EnoughInjectives (M P)]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  (N : AssociatorSystem E) [∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)]
  (D : ProductDuality.{t, t₁} E k) (hP : D.good P) (hQ : D.good Q) (hR : D.good R) (hU : D.good U)
  (hV : D.good V') (hW : D.good W) {μPQ : (E.tensor.obj P).obj Q ⟶ U}
  {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ V'}
  {μPV : (E.tensor.obj P).obj V' ⟶ W}
  (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPV = E.tmap μPQ (𝟙 R) ≫ μUR)

/-- The transpose of a class with values in a product. -/
def transpose {A : M P} {B : M Q} {S : M U} (hA : D.cell A) (hB : D.cell B) (α : (D.trans P).Dual A)
    (β : (D.trans Q).Dual B) (σ : (D.trans U).Dual S) (μ : (E.tensor.obj P).obj Q ⟶ U) {n : ℕ} :
    Ext ((Φ.pull μ).obj S) (((E.ext P Q).obj A).obj B) n →ₗ[k]
      Ext (((E.ext P Q).obj A).obj B) ((Φ.pull μ).obj S) n :=
  (D.trans _).map ((D.lift (D.good_tensor hP hQ) μ).dual σ) (prodDual hP hQ hA hB α β)

include hW in
/-- **Transposes of associated classes are associated**, up to a constant that depends on the spaces
alone. -/
theorem exists_areDualAssociated : ∃ r : k, r ≠ 0 ∧ ∀ {A : M P} {B : M Q} {C : M R} {Z : M W}
    (hA : D.cell A) (hB : D.cell B) (hC : D.cell C) (_ : D.cell Z) (α : (D.trans P).Dual A)
    (β : (D.trans Q).Dual B) (γ : (D.trans R).Dual C) (ζ : (D.trans W).Dual Z) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] {S : κ → M U} {S' : κ' → M V'} (hS : ∀ i, D.cell (S i))
    (hS' : ∀ i, D.cell (S' i)) (σ : ∀ i, (D.trans U).Dual (S i))
    (σ' : ∀ i, (D.trans V').Dual (S' i)) {m n m' n' l : ℕ} (h₁ : n + m = l) (h₂ : m + n = l)
    (h₁' : n' + m' = l) (h₂' : m' + n' = l)
    (x : ∀ i, Ext ((Φ.pull μPQ).obj (S i)) (((E.ext P Q).obj A).obj B) m)
    (_ : ∀ i, ∀ q < m, Subsingleton (Ext ((Φ.pull μPQ).obj (S i)) (((E.ext P Q).obj A).obj B) q))
    (y : ∀ i, Ext ((Φ.pull μUR).obj Z) (((E.ext U R).obj (S i)).obj C) n)
    (x' : ∀ i, Ext ((Φ.pull μQR).obj (S' i)) (((E.ext Q R).obj B).obj C) m')
    (_ : ∀ i, ∀ q < m', Subsingleton (Ext ((Φ.pull μQR).obj (S' i)) (((E.ext Q R).obj B).obj C) q))
    (y' : ∀ i, Ext ((Φ.pull μPV).obj Z) (((E.ext P V').obj A).obj (S' i)) n'),
    N.AreAssociated hμ (∑ i, firstComp h₁ (x i) (y i)) (∑ i, lastComp h₁' (x' i) (y' i)) →
      N.AreDualAssociated hμ
        (r • ∑ i, dualFirstComp h₂ (D.transpose hP hQ hA hB α β (σ i) μPQ (x i))
          (D.transpose hU hR (hS i) hC (σ i) γ ζ μUR (y i)))
        (∑ i, dualLastComp h₂' (D.transpose hQ hR hB hC β γ (σ' i) μQR (x' i))
          (D.transpose hP hV hA (hS' i) α (σ' i) ζ μPV (y' i))) := by
  have hPQ := D.good_tensor hP hQ
  have hQR := D.good_tensor hQ hR
  have hPQR := D.good_tensor hPQ hR
  have hPQR' := D.good_tensor hP hQR
  have hUR := D.good_tensor hU hR
  have hPV := D.good_tensor hP hV
  obtain ⟨r₁, hr₁, H₁⟩ := D.exists_map_comp_thetaLeft hPQ hU hR μPQ
  obtain ⟨r₂, hr₂, H₂⟩ := D.exists_map_comp_thetaRight hQR hV hP μQR
  obtain ⟨s₃, hs₃, H₃⟩ := D.exists_map_assocM N hP hQ hR
  have : IsIso (Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl) := NatIso.isIso_of_isIso_app _
  have : IsIso (Φ.compMap (N.assocV P Q R) _ _ hμ) := NatIso.isIso_of_isIso_app _
  have : IsIso (Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl) := NatIso.isIso_of_isIso_app _
  obtain ⟨s₁, hs₁, K₁⟩ := exists_smul_of_iso hPQR hW (D.lift hPQR (E.tmap μPQ (𝟙 R) ≫ μUR))
    ((D.lift hUR μUR).comp (D.lift hPQR (E.tmap μPQ (𝟙 R))))
    (asIso (Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl)) (Iso.refl _)
  obtain ⟨s₂, hs₂, K₂⟩ := exists_smul_of_iso hPQR hW (D.lift hPQR (E.tmap μPQ (𝟙 R) ≫ μUR))
    (((D.lift hPV μPV).comp (D.lift hPQR' (E.tmap (𝟙 P) μQR))).comp
      (D.lift hPQR (N.assocV P Q R)))
    (asIso (Φ.compMap (N.assocV P Q R) _ _ hμ) ≪≫ Functor.isoWhiskerRight
      (asIso (Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl)) (Φ.pull (N.assocV P Q R))) (Iso.refl _)
  refine ⟨(s₂ * (s₃ * r₂))⁻¹ * (s₁ * r₁), mul_ne_zero (inv_ne_zero (mul_ne_zero hs₂
    (mul_ne_zero hs₃ hr₂))) (mul_ne_zero hs₁ hr₁), ?_⟩
  intro A B C Z hA hB hC hZ α β γ ζ κ κ' _ _ S S' hS hS' σ σ' m n m' n' l h₁ h₂ h₁' h₂' x hx y
    x' hx' y' h
  let T := D.trans ((E.tensor.obj ((E.tensor.obj P).obj Q)).obj R)
  let ξ := (D.lift hPQR (E.tmap μPQ (𝟙 R) ≫ μUR)).dual ζ
  let η := D.assocDual hP hQ hR hA hB hC α β γ
  have hF : T.map ((D.lift hPQR (E.tmap μPQ (𝟙 R))).dual ((D.lift hUR μUR).dual ζ)) η
      (∑ i, firstComp h₁ (x i) (y i)) = r₁ • ∑ i, dualFirstComp h₂
        (D.transpose hP hQ hA hB α β (σ i) μPQ (x i))
          (D.transpose hU hR (hS i) hC (σ i) γ ζ μUR (y i)) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => H₁ (hS i) (σ i) (D.cell_ext hP hQ hA hB)
      (prodDual hP hQ hA hB α β) hC γ ((D.lift hUR μUR).dual ζ) h₁ h₂ (x i) (hx i) (y i)
  have hL : (D.trans _).map ((D.lift hPQR' (E.tmap (𝟙 P) μQR)).dual ((D.lift hPV μPV).dual ζ))
      (prodDual hP hQR hA (D.cell_ext hQ hR hB hC) α (prodDual hQ hR hB hC β γ))
      (∑ i, lastComp h₁' (x' i) (y' i)) = r₂ • ∑ i, dualLastComp h₂'
        (D.transpose hQ hR hB hC β γ (σ' i) μQR (x' i))
          (D.transpose hP hV hA (hS' i) α (σ' i) ζ μPV (y' i)) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => H₂ (hS' i) (σ' i) (D.cell_ext hQ hR hB hC)
      (prodDual hQ hR hB hC β γ) hA α ((D.lift hPV μPV).dual ζ) h₁' h₂' (x' i) (hx' i) (y' i)
  refine ⟨(s₂ * (s₃ * r₂))⁻¹ • T.map ξ η ((Ext.mk₀ ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app
    Z)).comp (∑ i, firstComp h₁ (x i) (y i)) (zero_add l)), ?_, ?_⟩
  · have e := T.map_comp ξ ((D.lift hPQR (E.tmap μPQ (𝟙 R))).dual ((D.lift hUR μUR).dual ζ)) η
      (Ext.mk₀ ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app Z)) (∑ i, firstComp h₁ (x i) (y i))
      (zero_add l)
    have e' : T.map ξ ((D.lift hPQR (E.tmap μPQ (𝟙 R))).dual ((D.lift hUR μUR).dual ζ))
      (Ext.mk₀ ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app Z)) =
        s₁ • Ext.mk₀ (inv ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app Z)) := by
      refine (K₁ hZ ζ).trans (congrArg (fun f => s₁ • Ext.mk₀ f) ?_)
      exact IsIso.eq_inv_of_hom_inv_id (by simp)
    rw [e, hF, e']
    simp only [Ext.smul_comp, Ext.comp_smul, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      IsIso.inv_hom_id, Ext.comp_mk₀_id, smul_smul, mul_comm s₁]
  · let ξ₂ := (D.lift hPQR (N.assocV P Q R)).dual
      ((D.lift hPQR' (E.tmap (𝟙 P) μQR)).dual ((D.lift hPV μPV).dual ζ))
    let c := (Φ.compMap (N.assocV P Q R) _ _ hμ).app Z ≫
      (Φ.pull (N.assocV P Q R)).map ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app Z)
    have e : T.map ξ ξ₂ (Ext.mk₀ c) = s₂ • Ext.mk₀ (inv c) := by
      refine (K₂ hZ ζ).trans (congrArg (fun f => s₂ • Ext.mk₀ f) ?_)
      exact IsIso.eq_inv_of_hom_inv_id (by simp [c])
    have e' := (D.lift hPQR (N.assocV P Q R)).map_dual
      ((D.lift hPQR' (E.tmap (𝟙 P) μQR)).dual ((D.lift hPV μPV).dual ζ))
      (prodDual hP hQR hA (D.cell_ext hQ hR hB hC) α (prodDual hQ hR hB hC β γ))
      (∑ i, lastComp h₁' (x' i) (y' i))
    rw [h, T.map_comp ξ ξ₂ η, T.map_comp ξ₂ (D.assocDual' N hP hQ hR hA hB hC α β γ) η, e', hL,
      H₃ hA hB hC α β γ, e]
    have e'' := ((Φ.pull (N.assocV P Q R)).mapExtLinearMap k _ _ l).map_smul r₂
      (∑ i, dualLastComp h₂' (D.transpose hQ hR hB hC β γ (σ' i) μQR (x' i))
        (D.transpose hP hV hA (hS' i) α (σ' i) ζ μPV (y' i)))
    rw [Functor.mapExtLinearMap_apply, Functor.mapExtLinearMap_apply] at e''
    rw [e'']
    simp only [Ext.smul_comp, Ext.comp_smul, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      smul_smul, Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, Ext.mk₀_id_comp]
    refine (congrArg₂ (· • ·) ?_ ((congrArg (fun f => Ext.comp _ (Ext.mk₀ f) (add_zero l))
      (IsIso.inv_hom_id c)).trans (Ext.comp_mk₀_id _))).trans (one_smul k _)
    rw [mul_comm r₂, inv_mul_cancel₀ (mul_ne_zero hs₂ (mul_ne_zero hs₃ hr₂))]

end SatakeTheory.ProductDuality
