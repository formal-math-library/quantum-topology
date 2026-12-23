import Canon.Lemmas.LanglandsSatake.Convolution.CompositeClassHoms
import Canon.Lemmas.LanglandsSatake.Convolution.ProductImageInvariance
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphDimensions
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.RestrictedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.UniversalDegrees

/-!
# Classes of products on the graphs of loops

A universal convolution pairing consists of classes on the products of the graphs of lattices.  The
graphs of loops lie in one component, where the composition has one relative dimension, so the
pairing has one degree at wide levels, and its restrictions to these components are classes of the
products of the objects: natural, associative, and such that maps into a product are classes.

## Main definitions

* `SatakeTheory.loopLift`: lifts of modules to the component of the graphs of loops.
* `SatakeTheory.loopDegree`: the degree of the classes.

## Main results

* `SatakeTheory.IsSelfDual.exists_isUniversalInDegree`: a universal pairing has one degree.
* `SatakeTheory.nonempty_loopProductClasses`: the classes of products on the components.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsSatake LanglandsSatake.PairingWindows LanglandsStatement MonoidalCategory

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section Transport

variable {k : Type u} [Field k]

/-- Universality in one degree does not depend on the spelling of the space. -/
theorem isUniversalInDegree_of_heq {X : Over (Spec (CommRingCat.of k))} {S : SmoothSpace k}
    (e : X = S.toOver) {D : Type*} [Category* D]
    {F : D ⥤ SheafOfModules.{u} (differentialOperatorSheaf X)} {F' : D ⥤ S.Modules} (hF : HEq F F')
    {T : D} {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {N' : S.Modules} (hN : HEq N N')
    {z : ∀ n, Ext (F.obj T) N n} {z' : ∀ n, Ext (F'.obj T) N' n} (hz : HEq z' z) {d : ℕ}
    {p : D → Prop} (h : IsUniversalInDegree F z d p) : IsUniversalInDegree F' z' d p := by
  subst e; cases hF; cases hN; cases hz
  exact h

end Transport

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_prod

section Windows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a b c : ℕ}

variable (ρ) in
/-- The degree of the classes: the relative dimension of the composition less that of the jets. -/
def loopDegree (a b c : ℕ) : ℕ :=
  2 * (b ^ 2 + a * b + (b - a) * c) * ∑ j, ρ.size j ^ 2 - jetsDimension k H (2 * b)

/-- The degree and the dimension of the jets add up to the relative dimension. -/
theorem jetsDimension_add_loopDegree (hab : a ≤ b) : (jetsDimension k H (2 * b) : ℤ) +
    loopDegree ρ a b c = ((b + c) ^ 2 + (a + b) ^ 2 - (a + c) ^ 2) * ∑ j, ρ.size j ^ 2 := by
  have h : jetsDimension k H (2 * b) ≤ 2 * (b ^ 2 + a * b + (b - a) * c) * ∑ j, ρ.size j ^ 2 := by
    refine (Nat.mul_le_mul_left _ (finrank_kaehlerDifferential_le ρ)).trans ?_
    simp only [← sq]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ?_)
    nlinarith [Nat.le_self_pow two_ne_zero b]
  rw [loopDegree, Nat.cast_sub h]
  push_cast [Nat.cast_sub hab]
  ring

variable [CharZero k]

/-- Products of lifts vanish off the pairs of graphs of loops. -/
theorem isZeroOn_liftProduct_of_disjoint
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (V : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left.Opens)
    (hV : Disjoint (V : Set (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left)
      (OneLabel.pairLocus ρ a b c)) : IsZeroOn (liftProduct ρ a b c A B) V := by
  have hvan : ∀ (p q : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient q k))) (V : (graphAmbient ρ p q).left.Opens),
      Disjoint (V : Set (graphAmbient ρ p q).left) (graphLocus ρ p q : Set _) →
        IsZeroOn ((graphLift ρ p q).obj M) V := fun p q M V hV O hO =>
    isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ p q M) O
      fun x hx => Set.disjoint_left.1 hV (hO hx)
  exact isZeroOn_externalProduct (graphLocus ρ b c).isClosed (graphLocus ρ a b).isClosed
    (hvan b c A) (hvan a b B) V hV

variable [IsAlgClosed k]

/-- Products of lifts live on the part of one relative dimension. -/
theorem IsSelfDual.isZeroOn_liftProduct_compl (hρ : IsSelfDual ρ) (hab : a ≤ b) (hbc : b ≤ c)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :
    IsZeroOn (liftProduct ρ a b c A B) ⟨(codimensionLocus (graphComp ρ a b c)
      (jetsDimension k H (2 * b)) (loopDegree ρ a b c) : Set
        (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left)ᶜ,
          (isClosed_codimensionLocus _ _ _).isOpen_compl⟩ := by
  refine isZeroOn_liftProduct_of_disjoint A B _ (Set.disjoint_left.2 fun x hx hx' => hx ?_)
  rw [codimensionLocus_eq_relativeDimensionPart, jetsDimension_add_loopDegree hab]
  exact hρ.mem_relativeDimensionPart hab hbc hx'

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

/-- **A universal pairing is universal in one degree** at wide levels. -/
theorem IsSelfDual.exists_isUniversalInDegree (hρ : IsSelfDual ρ) (hψ : IsUniversalPairing ρ P ψ)
    (A B : ρ.SatakeCategory P) : ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      IsUniversalInDegree (graphLift ρ a c ⋙ modulePullback (graphComp ρ a b c)) (ψ A B a b c)
        (loopDegree ρ a b c)
        fun Y => ρ.IsSatakeModule P c Y ∧ VanishesOffLevel ρ P (c - a) c Y := by
  obtain ⟨n, hn⟩ := hψ.exists_bijOn A B
  obtain ⟨N, -, hN⟩ := exists_hasSatakeLevel ρ P (A ⊗ B)
  refine ⟨n + N, fun a b c hab hbc => ?_⟩
  have h := hn a b c (by omega) (by omega)
  obtain ⟨hS, hV⟩ := hN c (by omega)
  exact isUniversalInDegree_of_bijOn (hρ.isZeroOn_liftProduct_compl (a := a) (b := b)
    (c := c) (by omega) (by omega) (StableSystem.obj A.obj c) (StableSystem.obj B.obj b))
      (graphLift ρ a c) ⟨hS, hV.mono (by omega)⟩ fun Y hY => h Y hY.1 hY.2

variable {psi : PsiFamily (systemMult ρ) (windowObj ρ P)}

/-- A family that spells a universal pairing is universal in one degree at wide levels. -/
theorem IsSelfDual.exists_isUniversalInDegree_of_heq (hρ : IsSelfDual ρ)
    (hψ : IsUniversalPairing ρ P ψ) (hpsi : ∀ A B : ρ.SatakeCategory P,
      ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → HEq (psi A B a b c) (ψ A B a b c))
    (A B : ρ.SatakeCategory P) : ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      IsUniversalInDegree (graphLift ρ a c ⋙ (smoothPullbackSystem k).pull (systemMult ρ a b c))
        (psi A B a b c) (loopDegree ρ a b c)
        fun Y => ρ.IsSatakeModule P c Y ∧ VanishesOffLevel ρ P (c - a) c Y := by
  refine Exists.elim (hρ.exists_isUniversalInDegree hψ A B) fun n hn =>
    Exists.elim (hpsi A B) fun m hm => ⟨n + m, fun a b c hab hbc => ?_⟩
  exact isUniversalInDegree_of_heq (X := graphAmbient ρ b c ⨯ graphAmbient ρ a b)
    (S := ((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b)) rfl
    (F := graphLift ρ a c ⋙ modulePullback (graphComp ρ a b c))
    (F' := graphLift ρ a c ⋙ (smoothPullbackSystem k).pull (systemMult ρ a b c)) HEq.rfl
    (obj_obj_heq (modules_tensor_windowSpace ρ a b c) HEq.rfl (ext_windowSpace_heq ρ a b c)
      _ _).symm (hm a b c (by omega) (by omega)) (hn a b c (by omega) (by omega))

omit [CharZero k] [IsAlgClosed k] in
/-- The component of the graphs of loops is closed. -/
theorem IsSelfDual.isClosed_range_loopι (hρ : IsSelfDual ρ) (hab : a ≤ b) :
    IsClosed (Set.range (loopι ρ a b).map.left) :=
  (loopPart ρ a b).range_ι.symm ▸ (hρ.loopPart_spec hab).1

omit [CharZero k] [IsAlgClosed k] in
/-- The lifts of modules vanish off the component of the graphs of loops. -/
theorem IsSelfDual.isZeroOn_graphLift (hρ : IsSelfDual ρ) (hab : a ≤ b)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (V : (graphAmbient ρ a b).left.Opens)
    (hV : Disjoint (V : Set (graphAmbient ρ a b).left) (Set.range (loopι ρ a b).map.left)) :
    IsZeroOn ((graphLift ρ a b).obj M) V := fun O hO =>
  isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ a b M) O fun _ hx h =>
    Set.disjoint_left.1 hV (hO hx) ((loopPart ρ a b).range_ι.ge ((hρ.loopPart_spec hab).2.2 h))

/-- The composition on the components is the restriction of the one on the windows. -/
theorem loopMult_comp_loopι (hρ : IsSelfDual ρ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    loopMult hρ hab hbc ≫ loopι ρ a c =
      (smoothExternalSystem k).tmap (loopι ρ b c) (loopι ρ a b) ≫ systemMult ρ a b c :=
  (loopMult_loopι hρ hab hbc).trans (congrArg (· ≫ _) (tmap_eq_prodMap _ _).symm)

attribute [local instance] isIso_compMap_app isIso_theta

/-- **The classes on the components are universal** in one degree at wide levels. -/
theorem IsSelfDual.exists_isUniversalInDegree_restrictFamily (hρ : IsSelfDual ρ)
    (hψ : IsUniversalPairing ρ P ψ) (hpsi : ∀ A B : ρ.SatakeCategory P,
      ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → HEq (psi A B a b c) (ψ A B a b c))
    (A B : ρ.SatakeCategory P) : ∃ n, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
      IsUniversalInDegree ((graphLift ρ a c ⋙ (smoothPullbackSystem k).pull (loopι ρ a c)) ⋙
          (smoothPullbackSystem k).pull (loopMult hρ (by omega) (by omega)))
        (restrictFamily (loopMult_comp_loopι hρ) psi A B (by omega : a ≤ b) (by omega : b ≤ c))
          (loopDegree ρ a b c)
        fun Y => ρ.IsSatakeModule P c Y ∧ VanishesOffLevel ρ P (c - a) c Y := by
  refine Exists.elim (hρ.exists_isUniversalInDegree_of_heq hψ hpsi A B) fun n hn =>
    ⟨max n (max (satakeLevel ρ P A) (satakeLevel ρ P B)), fun a b c hab hbc => ?_⟩
  have hab' : a ≤ b := by omega
  have hbc' : b ≤ c := by omega
  have hA := windowModules_member (P := P) (ρ := ρ) (A := A) hbc' (by omega)
  have hB := windowModules_member (P := P) (ρ := ρ) (A := B) hab' (by omega)
  refine (smoothExternalSystem k).isUniversalInDegree_restrictClass (P := windowSpace ρ b c)
    (Q := windowSpace ρ a b) (U := windowSpace ρ a c) (loopMult_comp_loopι hρ hab' hbc')
      (hn a b c (by omega) (by omega)) fun Z => ?_
  exact bijective_mapExactFunctor_pull_tmap (S := windowSpace ρ b c) (T := windowSpace ρ a b)
    (loopι ρ b c) (loopι ρ a b)
    (hρ.isClosed_range_loopι hbc') (hρ.isClosed_range_loopι hab')
    (isHolonomicDModule_graphLift ρ hA.1.1) (isHolonomicDModule_graphLift ρ hB.1.1)
    (hρ.isZeroOn_graphLift hbc' _) (hρ.isZeroOn_graphLift hab' _) _ _


variable (ρ) in
/-- The lift of a module to the component of the graphs of loops. -/
@[reducible]
def loopLift (a b : ℕ) : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
    (loopSpace ρ a b).Modules :=
  graphLift ρ a b ⋙ (smoothPullbackSystem k).pull (loopι ρ a b)

/-- **The classes of products on the components of the graphs of loops.** -/
theorem nonempty_loopProductClasses (hρ : IsSelfDual ρ)
    (he : IsEvenFamily psi) (hn : IsNaturalFamily (windowHom ρ P) psi)
    (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)
    (hψ : IsUniversalPairing ρ P ψ) (hpsi : ∀ A B : ρ.SatakeCategory P,
      ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → HEq (psi A B a b c) (ψ A B a b c)) :
    Nonempty (ProductClasses (smoothAssociatorSystem k) (loopMult_assoc hρ) (loopDegree ρ)
      (ρ.IsSatakeSystem P) (loopLift ρ)) := by
  refine ⟨.ofRestrictFamily (space := windowSpace ρ) (mult := systemMult ρ) (L := graphLift ρ)
    (ι := fun a b => (loopι ρ a b : loopSpace ρ a b ⟶ windowSpace ρ a b)) (psi := psi)
    (hom := fun f a b => windowHom ρ P f a b)
    (fun f => ⟨representative ρ P f, mk_representative ρ P f, fun _ _ => rfl⟩)
    (loopMult_comp_loopι hρ) (loopMult_assoc hρ) he @hn ha
    (hρ.exists_isUniversalInDegree_restrictFamily hψ hpsi) fun A => ?_⟩
  obtain ⟨n, -, hn⟩ := exists_hasSatakeLevel ρ P A
  exact ⟨n, fun a b c hab hbc => ⟨(hn c (by omega)).1, (hn c (by omega)).2.mono (by omega)⟩⟩

end Windows

end SatakeTheory
