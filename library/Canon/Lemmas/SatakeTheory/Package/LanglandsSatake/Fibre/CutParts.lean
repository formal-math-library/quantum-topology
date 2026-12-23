import Canon.Lemmas.LanglandsSatake.Fibre.Constant
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ComponentSplitHolonomic
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutRestriction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutUniversal

/-!
# Cuts over the parts of a finite disjoint open cover

A smooth variety need not have one dimension, so a smooth map need not have one relative dimension.
When the maps of `T` are given part by part on open parts `T_n`, restriction to a fibre and the
universal class of a cut need the shifted inverse image as left adjoint only on each part. The
direct image from a part is a retract of the direct image from `T`, so it may replace a constant
one.

## Main results

* `LanglandsSatake.bijective_precomp_of_constant_push_parts`
* `LanglandsSatake.exists_universal_precomp_parts`
* `LanglandsSatake.bijective_extClass_comp_of_parts`
* `LanglandsSatake.exists_universal_cut_of_parts`
-/

universe w w' u v t

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry TopologicalSpace
  DerivedCategory Abelian ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- Bijectivity of a functor on the maps to an object passes to its retracts. -/
theorem bijective_map_of_retract {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {A B R : C}
    (r : Retract R B) (h : Function.Bijective fun f : A ⟶ B => G.map f) :
    Function.Bijective fun f : A ⟶ R => G.map f := by
  refine ⟨fun f f' hf => ?_, fun g => ?_⟩
  · have := h.1 (a₁ := f ≫ r.i) (a₂ := f' ≫ r.i) (by simp only [Functor.map_comp] at hf ⊢; rw [hf])
    simpa using congrArg (· ≫ r.r) this
  · obtain ⟨f, hf⟩ := h.2 (g ≫ G.map r.i)
    refine ⟨f ≫ r.r, ?_⟩
    simp only [Functor.map_comp] at hf ⊢
    rw [hf, Category.assoc, ← G.map_comp, r.retract, G.map_id, Category.comp_id]

section Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] {O : Operations H}
  {T S : SmoothVariety k} {ι : Type t} {P : ι → SmoothVariety k} (j : ∀ n, P n ⟶ T)
  (hsplit : ∀ A K : H T, Function.Bijective fun (x : A ⟶ K) n => (O.pull (j n)).map x)

include hsplit in
/-- Precomposition is bijective when it is on every part. -/
theorem bijective_precomp_of_parts {Γ A K : H T} (a : Γ ⟶ A)
    (h : ∀ n, Function.Bijective fun x : (O.pull (j n)).obj A ⟶ (O.pull (j n)).obj K =>
      (O.pull (j n)).map a ≫ x) : Function.Bijective fun x : A ⟶ K => a ≫ x := by
  refine (Function.Bijective.of_comp_iff' (hsplit Γ K) _).1 ?_
  refine (congrArg Function.Bijective (funext fun x => funext fun n => ?_)).mp
    ((Function.Bijective.piMap h).comp (hsplit A K))
  simp [Function.comp_apply, Pi.map]

include hsplit in
/-- **Restriction to the fibre, part by part.** -/
theorem bijective_precomp_of_constant_push_parts [(O.pull (toPoint S)).Full]
    [(O.pull (toPoint S)).Faithful] {U : T.obj.left.Opens} (π : T ⟶ S) (p : point ⟶ S)
    {P₀ : ι → SmoothVariety k} (i : ∀ n, P₀ n ⟶ P n)
    [∀ n, IsClosedImmersion (toSchemeHom (i n))]
    (h : ∀ n, IsPullback (toSchemeHom (i n)) (toSchemeHom (toPoint (P₀ n)))
      (toSchemeHom (j n ≫ π)) (toSchemeHom p)) (d : ι → ℤ)
    (adj : ∀ n, O.pull (j n ≫ π) ⋙ shiftFunctor (H (P n)) (d n) ⊣ O.push (j n ≫ π))
    (adj₀ : ∀ n, O.pull (toPoint (P₀ n)) ⋙ shiftFunctor (H (P₀ n)) (d n) ⊣
      O.push (toPoint (P₀ n))) {A₀ : ι → H S} {Γ A K : H T}
    (hA₀ : ∀ n, constantObjects O S (A₀ n))
    (eA : ∀ n, (O.pull (j n)).obj A ≅ ((O.pull (j n ≫ π)).obj (A₀ n))⟦d n⟧)
    (hr : ∀ n, Nonempty (Retract ((O.push (j n)).obj ((O.pull (j n)).obj K)) K))
    (hK : constantObjects O S ((O.push π).obj K)) {a : Γ ⟶ A} (ha : IsSupportPart O U a)
    (hi : ∀ n M, IsSupportPart O (toSchemeHom (j n) ⁻¹ᵁ U) ((O.bangAdj (i n)).counit.app M)) :
    Function.Bijective fun x : A ⟶ K => a ≫ x := by
  refine bijective_precomp_of_parts j hsplit a fun n => ?_
  refine bijective_precomp_supportPart (i n) (ha.pull (j n)) (hi n _) ?_
  let r : Retract ((O.push (j n ≫ π)).obj ((O.pull (j n)).obj K)) ((O.push π).obj K) :=
    ((O.pushComp (j n) π).some.symm.app _).retract.trans ((hr n).some.map (O.push π))
  have hb := bijective_pull_map_of_push O (i n) _ (j n ≫ π) p (h n) (d n) (adj n) (adj₀ n) (A₀ n)
    ((O.pull (j n)).obj K)
    (bijective_map_of_retract (O.pull p) r (bijective_pull_map_of_constant O p (hA₀ n) hK))
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    ((((O.pull (i n)).mapIso (eA n).symm).homCongr (Iso.refl _)).bijective.comp
      (hb.comp ((eA n).homCongr (Iso.refl ((O.pull (j n)).obj K))).bijective))
  simp [Iso.homCongr]

include hsplit in
/-- **A universal map to the supported part, part by part.** -/
theorem exists_universal_precomp_parts (π : T ⟶ S) (p : point ⟶ S) {U₀ : S.obj.left.Opens}
    (hp : ∀ M, IsSupportPart O U₀ ((O.bangAdj p).counit.app M)) (d : ι → ℤ) (m : ℤ)
    (adj : ∀ n, O.pull (j n ≫ π) ⋙ shiftFunctor (H (P n)) (d n) ⊣ O.push (j n ≫ π))
    (adjS : O.pull (toPoint S) ⋙ shiftFunctor (H S) m ⊣ O.push (toPoint S)) (W : ι → H point)
    {Γ A : H T} (eA : ∀ n, (O.pull (j n)).obj A ≅
      ((O.pull (j n ≫ π)).obj ((O.pull (toPoint S)).obj (W n)))⟦d n⟧) {a : Γ ⟶ A}
    (ha : IsSupportPart O (toSchemeHom π ⁻¹ᵁ U₀) a) :
    ∃ e : A ⟶ Γ⟦-m⟧, ∀ N : H T, O.vanishesOn T (toSchemeHom π ⁻¹ᵁ U₀) N →
      Function.Bijective fun f : Γ⟦-m⟧ ⟶ N => e ≫ f := by
  have hU : ∀ n, toSchemeHom (j n ≫ π) ⁻¹ᵁ U₀ =
      toSchemeHom (j n) ⁻¹ᵁ (toSchemeHom π ⁻¹ᵁ U₀) := fun _ => rfl
  choose e he using fun n => exists_universal_precomp (j n ≫ π) p hp (d n) m (adj n) adjS (W n)
    (eA n) (Γ := (O.pull (j n)).obj Γ) (a := (O.pull (j n)).map a) (by rw [hU]; exact ha.pull (j n))
  let c := fun n => ((O.pull (j n)).commShiftIso (-m)).app Γ
  obtain ⟨f, hf⟩ := (hsplit A (Γ⟦-m⟧)).2 fun n => e n ≫ (c n).inv
  refine ⟨f, fun N hN => bijective_precomp_of_parts j hsplit f fun n => ?_⟩
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((he n _ (by rw [hU]; exact O.vanishesOn_pull (j n) hN)).comp
      ((c n).homCongr (Iso.refl ((O.pull (j n)).obj N))).bijective)
  have := congrFun hf n
  simp only at this
  simp [this, c, Iso.homCongr]

/-- **The third map of a triangle, part by part**, when the inverse images on the parts and the
direct images from them split the category. -/
private theorem bijective_shift_precomp_of_split [Finite ι] [HasFiniteBiproducts (H T)]
    {r : ∀ n, H T ⥤ H (P n)} {e : ∀ n, H (P n) ⥤ H T} (Sp : SplitFamily r e)
    (hr : (fun n => O.pull (j n)) = r) (he : (fun n => O.push (j n)) = e)
    [(O.pull (toPoint S)).Full] [(O.pull (toPoint S)).Faithful] {U : T.obj.left.Opens} (π : T ⟶ S)
    (p : point ⟶ S) {P₀ : ι → SmoothVariety k} (i : ∀ n, P₀ n ⟶ P n)
    [∀ n, IsClosedImmersion (toSchemeHom (i n))]
    (h : ∀ n, IsPullback (toSchemeHom (i n)) (toSchemeHom (toPoint (P₀ n)))
      (toSchemeHom (j n ≫ π)) (toSchemeHom p)) (d : ι → ℤ)
    (adj : ∀ n, O.pull (j n ≫ π) ⋙ shiftFunctor (H (P n)) (d n) ⊣ O.push (j n ≫ π))
    (adj₀ : ∀ n, O.pull (toPoint (P₀ n)) ⋙ shiftFunctor (H (P₀ n)) (d n) ⊣
      O.push (toPoint (P₀ n))) {A G C : H T} {f : A ⟶ G} {g : G ⟶ C} {δ : C ⟶ A⟦(1 : ℤ)⟧}
    (hD : Triangle.mk f g δ ∈ distTriang _) (hC : O.vanishesOn T U C) (hG : comesFrom O U G)
    {A₀ : ι → H S} (hA₀ : ∀ n, constantObjects O S (A₀ n))
    (eA : ∀ n, (O.pull (j n)).obj A ≅ ((O.pull (j n ≫ π)).obj (A₀ n))⟦d n⟧) {K : H T}
    (hK : constantObjects O S ((O.push π).obj K)) (m : ℤ)
    (hi : ∀ n M, IsSupportPart O (toSchemeHom (j n) ⁻¹ᵁ U) ((O.bangAdj (i n)).counit.app M)) :
    Function.Bijective fun x : A ⟶ K⟦m⟧ => δ ≫ x⟦(1 : ℤ)⟧' := by
  subst hr he
  have hK' : constantObjects O S ((O.push π).obj (K⟦m⟧)) := by
    obtain ⟨V, ⟨eV⟩⟩ := hK
    exact ⟨V⟦m⟧, ⟨((O.pull (toPoint S)).commShiftIso m).app V ≪≫
      (shiftFunctor _ m).mapIso eV ≪≫ (((O.push π).commShiftIso m).app K).symm⟩⟩
  exact bijective_shift_precomp (Triangle.mk f g δ) hD hC hG fun a ha =>
    bijective_precomp_of_constant_push_parts j (fun A K => (Sp.homEquiv A K).bijective) π p i h d
      adj adj₀ hA₀ eA (fun n => ⟨⟨Sp.partι _ n, (Sp.adj n).unit.app _, Sp.partι_unit _ n⟩⟩) hK' ha
          hi

include hsplit in
/-- **A universal map out of the first term of a triangle, part by part.** -/
private theorem exists_universal_shift_precomp (π : T ⟶ S) (p : point ⟶ S) {U₀ : S.obj.left.Opens}
    (hp : ∀ M, IsSupportPart O U₀ ((O.bangAdj p).counit.app M)) (d : ι → ℤ)
    (adj : ∀ n, O.pull (j n ≫ π) ⋙ shiftFunctor (H (P n)) (d n) ⊣ O.push (j n ≫ π))
    (adjS : O.pull (toPoint S) ⋙ shiftFunctor (H S) (-2 : ℤ) ⊣ O.push (toPoint S))
    (W : ι → H point) {A G C : H T} {f : A ⟶ G} {g : G ⟶ C} {δ : C ⟶ A⟦(1 : ℤ)⟧}
    (hD : Triangle.mk f g δ ∈ distTriang _) (hC : O.vanishesOn T (toSchemeHom π ⁻¹ᵁ U₀) C)
    (hG : comesFrom O (toSchemeHom π ⁻¹ᵁ U₀) G) (eA : ∀ n, (O.pull (j n)).obj A ≅
      ((O.pull (j n ≫ π)).obj ((O.pull (toPoint S)).obj (W n)))⟦d n⟧) :
    ∃ δ₁ : A ⟶ C⟦(1 : ℤ)⟧, ∀ N : H T, O.vanishesOn T (toSchemeHom π ⁻¹ᵁ U₀) N → ∀ n : ℤ,
      Function.Bijective fun x : C ⟶ N⟦n⟧ => δ₁ ≫ x⟦(1 : ℤ)⟧' := by
  obtain ⟨e₁, he₁⟩ := exists_universal_precomp_parts j hsplit π p hp d (-2) adj adjS W eA
    (isSupportPart_of_distTriang O _ (inv_rot_of_distTriang _ hD) (vanishesOn_shift O hC (-1)) hG)
  let q : (C⟦(-1 : ℤ)⟧)⟦(-(-2) : ℤ)⟧ ≅ C⟦(1 : ℤ)⟧ :=
    ((shiftFunctorAdd' (H T) (-1 : ℤ) (-(-2)) 1 (by norm_num)).app C).symm
  refine ⟨e₁ ≫ q.hom, fun N hN n => ?_⟩
  have hb := he₁ _ (vanishesOn_shift O (vanishesOn_shift O hN n) 1)
  let F := (Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (H T) (1 : ℤ))).homEquiv (X := C) (Y := N⟦n⟧)
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    (hb.comp ((q.homCongr (Iso.refl _)).symm.bijective.comp F.bijective))
  simp only [F]
  exact (congrArg (e₁ ≫ ·) (congrArg (q.hom ≫ ·) (Category.comp_id _))).trans
    (Category.assoc e₁ q.hom _).symm

end Operations

/-- Maps to shifts of modules in a triangulated class are classes of degree one. -/
private theorem exists_ext_hom_eq {M : Type*} [Category M] [Abelian M] [HasExt.{w'} M]
    [HasDerivedCategory.{w} M] (Q : ObjectProperty (DerivedCategory M)) [Q.IsTriangulated]
    {B C : M} {hB : Q ((singleFunctor M 0).obj B)} {hC : Q ((singleFunctor M 0).obj C)}
    (δ : (⟨_, hB⟩ : Q.FullSubcategory) ⟶ (⟨_, hC⟩ : Q.FullSubcategory)⟦(1 : ℤ)⟧) :
    ∃ η : Ext B C 1, Q.ι.map δ = η.hom ≫
      ((Q.ι.commShiftIso (1 : ℤ)).app (⟨_, hC⟩ : Q.FullSubcategory)).inv :=
  ⟨Ext.homEquiv.symm (Q.ι.map δ ≫ ((Q.ι.commShiftIso (1 : ℤ)).app _).hom),
    (Iso.eq_comp_inv _).2 (Ext.homEquiv.apply_symm_apply _).symm⟩

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T S : SmoothVariety k}
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))] {ι : Type t} [Finite ι]
  {V : ι → SmoothVariety k} (j : ∀ n, V n ⟶ T) [∀ n, IsOpenImmersion (toSchemeHom (j n))]
  (hdisj : Pairwise fun n n' =>
    (toSchemeHom (j n)).opensRange ⊓ (toSchemeHom (j n')).opensRange = ⊥)
  (hcov : ⨆ n, (toSchemeHom (j n)).opensRange = ⊤)

include hdisj hcov in
/-- **The connecting class of a fibre, part by part.** -/
theorem bijective_extClass_comp_of_parts [(I.operations.pull (toPoint S)).Full]
    [(I.operations.pull (toPoint S)).Faithful] {U : T.obj.left.Opens} (π : T ⟶ S) (p : point ⟶ S)
    {V₀ : ι → SmoothVariety k} (i : ∀ n, V₀ n ⟶ V n)
    [∀ n, IsClosedImmersion (toSchemeHom (i n))]
    (h : ∀ n, IsPullback (toSchemeHom (i n)) (toSchemeHom (toPoint (V₀ n)))
      (toSchemeHom (j n ≫ π)) (toSchemeHom p)) (d : ι → ℤ)
    (adj : ∀ n, I.operations.pull (j n ≫ π) ⋙ shiftFunctor (Hol.{w} (V n)) (d n) ⊣
      I.operations.push (j n ≫ π))
    (adj₀ : ∀ n, I.operations.pull (toPoint (V₀ n)) ⋙ shiftFunctor (Hol.{w} (V₀ n)) (d n) ⊣
      I.operations.push (toPoint (V₀ n)))
    (hi : ∀ n M, IsSupportPart I.operations (toSchemeHom (j n) ⁻¹ᵁ U)
      ((I.operations.bangAdj (i n)).counit.app M))
    {A : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf T.obj))} (hA : A.ShortExact)
    (h₁ : IsHolonomicDModule A.X₁) (h₂ : IsHolonomicDModule A.X₂) (h₃ : IsHolonomicDModule A.X₃)
    (hU : IsZeroOn A.X₃ U)
    (hE : ∀ C, IsHolonomicDModule C → IsZeroOn C U → ∀ n, Subsingleton (Ext C A.X₂ n))
    {A₀ : ι → Hol.{w} S} (hA₀ : ∀ n, constantObjects I.operations S (A₀ n))
    (eA : ∀ n, (I.operations.pull (j n)).obj
        (⟨(singleFunctor _ 0).obj A.X₁, holonomicComplexes_single _ h₁⟩ : Hol.{w} T) ≅
      ((I.operations.pull (j n ≫ π)).obj (A₀ n))⟦d n⟧)
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K)
    (hKc : constantObjects I.operations S ((I.operations.push π).obj
      ⟨(singleFunctor _ 0).obj K, holonomicComplexes_single _ hK⟩))
    (m : ℕ) : Function.Bijective fun x : Ext A.X₁ K m =>
      hA.extClass.comp x (add_comm 1 m) := by
  obtain ⟨δ, hD, hδ⟩ := exists_singleTriangle (holonomicComplexes T.obj) hA
    (holonomicComplexes_single _ h₁) (holonomicComplexes_single _ h₂)
    (holonomicComplexes_single _ h₃)
  exact bijective_comp_of_shift (holonomicComplexes T.obj) hA.extClass
    (holonomicComplexes_single _ h₃) (holonomicComplexes_single _ h₁)
    (holonomicComplexes_single _ hK) m δ hδ
    (bijective_shift_precomp_of_split (H := Hol.{w}) (O := I.operations) j
      (P.holSplitFamily j hdisj hcov) rfl rfl π p i h d adj adj₀ hD
      ((vanishesOn_single_iff I U (⟨_, holonomicComplexes_single _ h₃⟩ : Hol.{w} T)
        h₃.isQuasicoherent (Iso.refl _)).2 hU) (comesFrom_single I h₂ hE) hA₀ eA hKc m hi)

include hdisj hcov in
/-- **The universal class of a cut, part by part.** -/
theorem exists_universal_cut_of_parts (π : T ⟶ S) (p : point ⟶ S) {U₀ : S.obj.left.Opens}
    (hp : ∀ M, IsSupportPart I.operations U₀ ((I.operations.bangAdj p).counit.app M)) (d : ι → ℤ)
    (adj : ∀ n, I.operations.pull (j n ≫ π) ⋙ shiftFunctor (Hol.{w} (V n)) (d n) ⊣
      I.operations.push (j n ≫ π))
    (adjS : I.operations.pull (toPoint S) ⋙ shiftFunctor (Hol.{w} S) (-2 : ℤ) ⊣
      I.operations.push (toPoint S)) (W : ι → Hol.{w} (point (k := k)))
    {A : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf T.obj))} (hA : A.ShortExact)
    (h₁ : IsHolonomicDModule A.X₁) (h₂ : IsHolonomicDModule A.X₂) (h₃ : IsHolonomicDModule A.X₃)
    (hU : IsZeroOn A.X₃ (toSchemeHom π ⁻¹ᵁ U₀))
    (hE : ∀ C, IsHolonomicDModule C → IsZeroOn C (toSchemeHom π ⁻¹ᵁ U₀) →
      ∀ n, Subsingleton (Ext C A.X₂ n))
    (eA : ∀ n, (I.operations.pull (j n)).obj
        (⟨(singleFunctor _ 0).obj A.X₁, holonomicComplexes_single _ h₁⟩ : Hol.{w} T) ≅
      ((I.operations.pull (j n ≫ π)).obj ((I.operations.pull (toPoint S)).obj (W n)))⟦d n⟧) :
    ∃ e : Ext A.X₁ A.X₃ 1, ∀ N, IsHolonomicDModule N → IsZeroOn N (toSchemeHom π ⁻¹ᵁ U₀) →
      ∀ n, Function.Bijective fun f : Ext A.X₃ N n => e.comp f (add_comm 1 n) := by
  obtain ⟨δ, hD, -⟩ := exists_singleTriangle (holonomicComplexes T.obj) hA
    (holonomicComplexes_single _ h₁) (holonomicComplexes_single _ h₂)
    (holonomicComplexes_single _ h₃)
  have hvan : ∀ {N} (hN : IsHolonomicDModule N), IsZeroOn N (toSchemeHom π ⁻¹ᵁ U₀) →
      I.operations.vanishesOn T (toSchemeHom π ⁻¹ᵁ U₀)
        (⟨(singleFunctor _ 0).obj N, holonomicComplexes_single _ hN⟩ : Hol.{w} T) :=
    fun hN hNU => (vanishesOn_single_iff I _ _ hN.isQuasicoherent (Iso.refl _)).2 hNU
  obtain ⟨δ₁, h₀⟩ := exists_universal_shift_precomp (H := Hol.{w}) (O := I.operations) j
    (fun A K => ((P.holSplitFamily j hdisj hcov).homEquiv A K).bijective) π p hp d adj adjS W hD
    (hvan h₃ hU) (comesFrom_single I h₂ hE) eA
  obtain ⟨η, hη⟩ := exists_ext_hom_eq (holonomicComplexes T.obj) δ₁
  exact ⟨η, fun N hN hNU n => bijective_comp_of_shift (holonomicComplexes T.obj) η
    (holonomicComplexes_single _ h₁) (holonomicComplexes_single _ h₃)
    (holonomicComplexes_single _ hN) n δ₁ hη (h₀ _ (hvan hN hNU) n)⟩

end SatakePackage.LanglandsSatake

end
