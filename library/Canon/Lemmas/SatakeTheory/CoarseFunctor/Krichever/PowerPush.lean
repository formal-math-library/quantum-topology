import Canon.Lemmas.CategoryTheory.Monoidal.PushCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PlacedPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerValues

/-!
# Tensor powers of pushforwards

Let `D` have the convolution product of the objects over a commutative monoid object `U`, and let an
object over `E` have a pushforward in `D`.  The tensor powers of the pushforward are pushforwards of
the exterior powers on the powers of `E`, with the products of the maps from the unit.

## Main results

* `SatakeTheory.CoarseFunctor.unitPow_comp_tensorPowIso`: products of maps from the unit under
  monoidal functors.
* `SatakeTheory.CoarseFunctor.exists_tensorPow_iso`: tensor powers of pushforwards.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal GradedSystem ObjectProperty

/-- Monoidal functors carry products of maps from the unit to products. -/
theorem unitPow_comp_tensorPowIso {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (G : C ⥤ D) [G.Monoidal] {X : C} (n : ℕ) (x : Fin n → (𝟙_ C ⟶ X)) :
    ε G ≫ G.map (unitPow n x) ≫ (tensorPowIso G X n).inv =
      unitPow n fun a => ε G ≫ G.map (x a) := by
  induction n with
  | zero =>
    change ε G ≫ G.map (𝟙 _) ≫ η G = 𝟙 _
    simp
  | succ n ih =>
    have h := leftUnitor_inv_comp_map G (x 0) (unitPow n (Fin.tail x)) (𝟙 _)
      (tensorPowIso G X n).inv
    rw [ih, Category.comp_id, id_tensorHom] at h
    exact h.symm

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E Z : S} {d : E ⟶ U} {c : 𝒜 E} [CartesianMonoidalCategory S] [MonObj U]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **A represented system** is given by a universal index and an object that is isomorphic to its
object. -/
def placedIsoOfIndex {Y : GradedSystem F U} {j : Y.index E} (hj : Y.IsUniversal j)
    (hd : Y.degree j = d) (φ : c ≅ Y.obj j) : placed F d c ≅ Y :=
  isoMk (fun A => Equiv.ofBijective (fun s : A ⟶ E => Y.restrict s j)
      ⟨fun _ _ h => (hj _).unique rfl h.symm, fun i => (hj i).exists⟩)
    (fun f s => (Y.restrict_comp f s j).symm)
    (fun s => (Y.degree_restrict s j).trans (congrArg (s ≫ ·) hd))
    (fun s => (F.map s).mapIso φ ≪≫ Y.iso s rfl) fun f _ _ h h' => map_iso_naturality φ.hom f h h'

theorem degree_powIndex_eq_prod [BraidedCategory S] [IsCommMonObj U] (n : ℕ) (v : Fin n → (Z ⟶ E)) :
    (tensorPow (placed F d c) n).degree (powIndex F d c n v) = ∏ a, v a ≫ d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact congrArg (v 0 ≫ d * ·) (ih _)

section Vectors

variable {p : 𝟙_ S ⟶ E}

variable (d) in
/-- Products of vectors at a point, as a vector of the tensor power of a graded system. -/
def powVector : {n : ℕ} → (Fin n → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)) →
    (𝟙_ (𝒜 (𝟙_ S)) ⟶ (tensorPow (placed F d c) n).obj (powIndex F d c n fun _ => p))
  | 0, _ => 𝟙 _
  | _ + 1, u => (λ_ _).inv ≫ (u 0 ⊗ₘ powVector (Fin.tail u))

theorem degree_powIndex_point (hp : p ≫ d = 1) (n : ℕ) :
    (tensorPow (placed F d c) n).degree (powIndex F d c n fun _ => p) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg₂ (· * ·) hp ih).trans (one_mul 1)

theorem unitPow_ofUnit (hp : p ≫ d = 1) {n : ℕ}
    (u : Fin n → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)) :
    unitPow n (fun a => ofUnit (Y := placed F d c) p hp (u a)) =
      ofUnit (Y := tensorPow (placed F d c) n) _ (degree_powIndex_point hp n) (powVector d u) := by
  induction n with
  | zero =>
    refine GradedSystem.hom_ext (fun _ => rfl) fun {A} _ => heq_of_eq ?_
    change 𝟙 _ = ε (F.map (toUnit A)) ≫ (F.map (toUnit A)).map (𝟙 _) ≫ η (F.map (toUnit A))
    simp
  | succ n ih =>
    exact (congrArg (fun f => (λ_ (𝟙_ _)).inv ≫ (ofUnit (Y := placed F d c) p hp (u 0) ⊗ₘ f))
      (ih (Fin.tail u))).trans (leftUnitor_inv_comp_ofUnit (X := placed F d c) hp
        (degree_powIndex_point hp n) (u 0) _ (degree_powIndex_point hp (n + 1)))

variable (F d c) {I : Type*}

/-- An exterior power is the object at an index of the tensor power. -/
def exteriorPowObjIso (q : I → (Z ⟶ E)) : (l : List I) →
    ((exteriorProduct (fun j => F.map (q j)) l).obj (fun _ => c) ≅
      (tensorPow (placed F d c) l.length).obj (powIndex F d c l.length fun a => q (l.get a)))
  | [] => Iso.refl _
  | i :: l => whiskerLeftIso ((F.map (q i)).obj c) (exteriorPowObjIso q l)

variable {F c}

theorem exteriorVector_comp_exteriorPowObjIso {q : I → (Z ⟶ E)} {o : 𝟙_ S ⟶ Z}
    (ho : ∀ j, o ≫ q j = p) (u : I → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)) (l : List I)
    (H : (tensorPow (placed F d c) l.length).restrict o
      (powIndex F d c l.length fun a => q (l.get a)) = powIndex F d c l.length fun _ => p) :
    exteriorVector (F.map o) (fun j => u j ≫ (F.comp (ho j)).inv.app c) l ≫
        (F.map o).map (exteriorPowObjIso F d c q l).hom ≫
          ((tensorPow (placed F d c) l.length).iso o H).hom =
      powVector d fun a => u (l.get a) := by
  induction l with
  | nil =>
    change ε (F.map o) ≫ (F.map o).map (𝟙 _) ≫ η (F.map o) = 𝟙 _
    simp
  | cons i l ih =>
    have key {V W : 𝒜 Z} {V' W' : 𝒜 (𝟙_ S)} (a : 𝟙_ _ ⟶ (F.map o).obj V)
        (b : 𝟙_ _ ⟶ (F.map o).obj W) (x : (F.map o).obj V ⟶ V') (y : (F.map o).obj W ⟶ W') :
        vectorMul (F.map o) a b ≫ δ (F.map o) V W ≫ (x ⊗ₘ y) =
          (λ_ _).inv ≫ ((a ≫ x) ⊗ₘ (b ≫ y)) := by
      simp [vectorMul, tensorHom_comp_tensorHom]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (vectorMul_whiskerLeft _ _ _)).trans ((key _ _ _ _).trans
        (congrArg ((λ_ _).inv ≫ ·) (congrArg₂ (· ⊗ₘ ·) ?_ ?_))))
    · exact (Category.assoc _ _ _).trans ((congrArg (u i ≫ ·)
        ((F.comp (ho i)).inv_hom_id_app c)).trans (Category.comp_id _))
    · exact (Category.assoc _ _ _).trans (ih (Prod.ext_iff.1 H).2)

end Vectors

variable {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U} [BraidedCategory S] [IsCommMonObj U]
  [E'.IsEquivalence] [HasConvolution F U]

/-- **Tensor powers of a pushforward** are pushforwards of exterior powers. -/
theorem exists_tensorPow_iso (h : HasPush F d c E') {p : 𝟙_ S ⟶ E} (hp : p ≫ d = 1) {I : Type*}
    {l : List I} (hl : l.Nodup) {q : I → (Z ⟶ E)}
    (hq : ∀ T, Function.Bijective fun (f : T ⟶ Z) (j : {j // j ∈ l}) => f ≫ q j) {e : Z ⟶ U}
    (he : (l.map fun j => q j ≫ d).prod = e) {o : 𝟙_ S ⟶ Z} (ho : ∀ j, o ≫ q j = p)
    (he₁ : o ≫ e = 1) :
    letI := convolution F E'
    ∃ (h' : HasPush F e ((exteriorProduct (fun j => F.map (q j)) l).obj fun _ => c) E')
      (i : h'.push ≅ tensorPow h.push l.length),
      ∀ u : I → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c),
        h'.coeff he₁ (exteriorVector (F.map o) (fun j => u j ≫ (F.comp (ho j)).inv.app c) l) ≫
          i.hom = unitPow l.length fun j => h.coeff hp (u (l.get j)) := by
  classical
  let := convolution F E'
  let G := Reflected.reflection (E' ⋙ overBase F U)
  let J := (tensorReflected (E' ⋙ overBase F U)).ι ⋙ (represented F U).ι
  let n := l.length
  let Y := tensorPow (placed F d c) n
  let j := powIndex F d c n fun a => q (l.get a)
  have hj : Y.IsUniversal j := isUniversal_powIndex fun {B} v => by
    have h₁ : Function.Bijective fun (f : B ⟶ Z) (a : Fin n) => f ≫ q (l.get a) :=
      ((hl.getEquiv l).arrowCongr (Equiv.refl _)).symm.bijective.comp (hq B)
    exact (existsUnique_congr fun f => funext_iff).1 (h₁.existsUnique v)
  have hd : Y.degree j = e := (degree_powIndex_eq_prod n _).trans
    ((Fin.prod_univ_fun_getElem l fun j => q j ≫ d).trans he)
  let τ := tensorPowIso J h.obj n
  let θ := placedIsoOfIndex hj hd (exteriorPowObjIso F d c q l) ≪≫ τ
  have h' : HasPush F e ((exteriorProduct (fun j => F.map (q j)) l).obj fun _ => c) E' :=
    (tensorReflected _).prop_of_iso (isoMk _ θ).symm (tensorPow h.obj n).property
  let Θ : h'.obj ≅ tensorPow h.obj n := isoMk _ (isoMk _ θ)
  refine ⟨h', G.mapIso Θ ≪≫ (tensorPowIso G h.obj n).symm, fun u => ?_⟩
  let w := exteriorVector (F.map o) (fun j => u j ≫ (F.comp (ho j)).inv.app c) l
  let x (a : Fin n) : 𝟙_ _ ⟶ h.obj := mapOfUnit h.obj (j := p) hp (u (l.get a))
  have H : Y.restrict o j = powIndex F d c n fun _ => p :=
    (restrict_powIndex o n _).trans (congrArg (powIndex F d c n) (funext fun a => ho _))
  have key₁ : ofUnit (Y := placed F e _) o he₁ w ≫
      (placedIsoOfIndex hj hd (exteriorPowObjIso F d c q l)).hom =
        unitPow n fun a => ofUnit (Y := placed F d c) p hp (u (l.get a)) :=
    ((ofUnit_comp_ofIndex he₁ w hd _ H (degree_powIndex_point hp n)).trans (congrArg
      (ofUnit (Y := Y) _ (degree_powIndex_point hp n))
        (exteriorVector_comp_exteriorPowObjIso d ho u l H))).trans (unitPow_ofUnit hp _).symm
  have key₂ : unitPow n (fun a => J.map (x a)) = J.map (unitPow n x) ≫ τ.inv := by
    have h₁ {Q : GradedSystem F U} (f : J.obj (𝟙_ _) ⟶ Q) : ε J ≫ f = f :=
      (congrArg (· ≫ f) (Category.id_comp _)).trans (Category.id_comp f)
    exact (congrArg (unitPow n) (funext fun a => (h₁ (J.map (x a))).symm)).trans
      ((unitPow_comp_tensorPowIso J n x).symm.trans (h₁ _))
  have key : mapOfUnit h'.obj (j := o) he₁ w ≫ Θ.hom = unitPow n x :=
    J.map_injective ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.hom)
      (key₁.trans key₂)).trans ((Category.assoc _ _ _).trans ((congrArg (J.map (unitPow n x) ≫ ·)
        τ.inv_hom_id).trans (Category.comp_id _)))))
  refine Eq.trans ?_ (unitPow_comp_tensorPowIso G n x)
  rw [← key, G.map_comp]
  exact (Category.assoc _ _ _).trans (congrArg (ε G ≫ ·) (Category.assoc _ _ _).symm)

end SatakeTheory.CoarseFunctor

end
