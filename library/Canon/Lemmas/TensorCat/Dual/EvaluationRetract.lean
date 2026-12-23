/-
The action of a projective object on the evaluation of a duality is a natural retract of a
functor that factors through the dualized category by tensoring with a projective object.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeUnitComparison
import Canon.Lemmas.TensorCat.Dual.DeligneProjective
import Canon.Lemmas.TensorCat.Dual.DeligneSlices
import Canon.Lemmas.TensorCat.Dual.EvaluationExact
import Canon.Lemmas.TensorCat.Dual.ExternalProductNaturality
import Canon.Lemmas.TensorCat.Dual.ProjectiveActionInjective
import Canon.Lemmas.TensorCat.Dual.ZigzagFaithful

/-!
# Projective objects act on the evaluation through the dualized category

Let `D` be a dual of a finite tensor category `C`, with evaluation `ev` and coevaluation
`coev`, and let `x` be a projective object of `C ⊠ D`. Then the functor `m ↦ x ⊙ₗ m` on `ev`
is a natural retract of a composite of a right exact functor `K` from `ev` to `C` and a right
exact functor back, where `K` is isomorphic both to a right exact functor followed by
`c ↦ a ⊗ c` and to one followed by `c ↦ c ⊗ q`, for projective objects `a` and `q`
(`TensorCat.FinTensorCat.exists_retract_evaluation_action`).

It suffices to take `x = p ⊠ d` with `p`, `d` projective. Let `q ⟶ 𝟙` be a projective cover
in `C` and `i₀ = q ⊠ n₀` for a projective generator `n₀` of `coev`.

* `K m` is the image in `C` of `i₀ ⊠ ((x ⊙ₗ m) ⊠ q)` under the equivalence of the first
  zigzag. Since `(x ⊙ₗ m) ⊠ q` is `((x ⊙ₗ m) ⊠ 𝟙) ⊙ᵣ q` and `(x ⊠ q) ⊙ₗ (m ⊠ 𝟙)`, and
  `i₀ ⊙ᵣ (x ⊠ q)` is `(q ⊗ p) ⊙ₗ (𝟙 ⊠ (n₀ ⊙ᵣ (d ⊠ q)))`, it has the two forms.
* The way back is `G` of `TensorCat.FinBimodCat.Composite.exists_unit_comparison`, followed by
  the right adjoint `R` of `n ↦ n ⊠ q`. With `y = x ⊠ q`, the object `a ⊗ y` is a retract of
  some `e ⊠ c`, the coordinates `R (n ⊠ c) ⟶ n` in a basis of `Hom (q, c)` are natural, and
  the coordinates `x ⟶ e` of the unit `y ⟶ e ⊠ c` are jointly monomorphic by the second
  zigzag (`TensorCat.FinTensorCat.eq_zero_of_forall_coevaluation_action_eq_zero`). As `x` is
  injective they have retractions, which give the retraction.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- Three inverse pairs cancel in the middle of a composite. -/
private theorem comp_cancel_middle {A : Type*} [Category A] {X₁ X₂ X₃ X₄ X₅ X₆ Y Y' : A}
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) {c : X₃ ⟶ X₄} {d : X₄ ⟶ X₅} {e : X₅ ⟶ X₆} {e' : X₆ ⟶ X₅}
    {d' : X₅ ⟶ X₄} {c' : X₄ ⟶ X₃} (f : X₃ ⟶ Y) (g : Y ⟶ Y') (hc : c ≫ c' = 𝟙 _)
    (hd : d ≫ d' = 𝟙 _) (he : e ≫ e' = 𝟙 _) :
    (a ≫ b ≫ c ≫ d ≫ e) ≫ e' ≫ d' ≫ c' ≫ f ≫ g = a ≫ (b ≫ f) ≫ g := by
  simp [reassoc_of% he, reassoc_of% hd, reassoc_of% hc]

/-- A finite linear abelian category has a projective object `G` such that a natural
transformation out of a right exact linear functor is zero as soon as it is zero at `G`. -/
theorem IsFiniteAbelian.exists_projective_natTrans_eq_zero (k : Type w) [Field k]
    (N : Type (w + 1)) [Category.{w} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N] :
    ∃ G : N, Projective G ∧ ∀ {F F' : N ⥤ N}, IsRightExactLinear k F → ∀ τ : F ⟶ F',
      τ.app G = 0 → ∀ n, τ.app n = 0 := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst ha
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := N)
  obtain ⟨G, hG, hdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := N))
    (IsFiniteAbelian.finite_simples (k := k) (C := N))
  refine ⟨G, hG, fun {F F'} hF τ hτ n => ?_⟩
  have := IsLocallyFinite.finite_hom (k := k) G n
  have : HasFiniteBiproducts N := Abelian.hasFiniteBiproducts
  let b := Module.finBasis k (G ⟶ n)
  let π : (⨁ fun _ : Fin (Module.finrank k (G ⟶ n)) => G) ⟶ n :=
    ∑ i, biproduct.π _ i ≫ b i
  have hπ : Epi π := Preadditive.epi_of_cancel_zero _ fun {z} f hf => by
    refine FiniteModules.eq_zero_of_forall_comp_eq_zero G hdet f fun g => ?_
    have hb : ∀ i, b i ≫ f = 0 := fun i => by
      have h : biproduct.ι (fun _ => G) i ≫ π = b i := by
        simp only [π, Preadditive.comp_sum]
        rw [Finset.sum_eq_single i, biproduct.ι_π_self_assoc]
        · intro j _ hj
          rw [biproduct.ι_π_ne_assoc _ hj.symm, zero_comp]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [← h, Category.assoc, hf, comp_zero]
    rw [← b.sum_repr g, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Linear.smul_comp, hb, smul_zero]
  have := hF.1
  have := hF.2.2
  have : Epi (F.map π) := inferInstance
  rw [← cancel_epi (F.map π), comp_zero]
  simp only [π, Functor.map_sum, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Functor.map_comp, Category.assoc, τ.naturality, hτ, zero_comp, comp_zero]

/-- In a finite tensor category a finite family of morphisms out of a projective object that
is jointly monomorphic has a family of retractions: projective objects are injective. -/
theorem IsFiniteAbelian.exists_sum_comp_eq_id_of_projective {A : Type (w + 1)} [Category.{w} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [IsFiniteAbelian k A]
    (hrigid : Nonempty (RigidCategory A)) (hA : IsRightExactBilinear k (curriedTensor A))
    {x : A} (hx : Projective x) {r : ℕ} {y : Fin r → A} (a : ∀ i, x ⟶ y i)
    (h : ∀ (z : A) (g : z ⟶ x), (∀ i, g ≫ a i = 0) → g = 0) :
    ∃ t : ∀ i, y i ⟶ x, ∑ i, a i ≫ t i = 𝟙 x := by
  obtain ⟨_⟩ := hrigid
  obtain ⟨a', ha'⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  subst ha'
  have : HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
  have h1 : Injective (x ⊗ 𝟙_ A) :=
    injective_actionObj_of_projective_actionObj (A := A) (M := A) (fun c => (hA.1 c).1)
      (fun q c hq => projective_rightActionObj (D := A) q c) x (𝟙_ A) hx
  have : Injective x := Injective.of_iso (ρ_ x) h1
  exact exists_sum_comp_eq_id_of_injective a h

namespace FinTensorCat

open FinBimodCat

variable {C D E E' : FinTensorCat.{w, w, w + 1} k}

/-- **Projective objects act on the evaluation through `C`.** If `D` is a dual of `C`,
presented by the two zigzags, then for a projective object `x` of `C ⊠ D` the functor
`m ↦ x ⊙ₗ m` on the evaluation is a natural retract of `K ⋙ Λ` for right exact linear functors
`K : ev ⥤ C` and `Λ : C ⥤ ev`, where `K` is both a right exact linear functor followed by the
left tensoring with a projective object and one followed by the right tensoring with a
projective object. -/
theorem exists_retract_evaluation_action {P : Product C D E} {P' : Product D C E'}
    {ev : FinBimodCat k E (vect k)} {coev : FinBimodCat k (vect k) E'}
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C)))
    (hz' : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product D E W) (T' : Product E' D W)
      (U : Product D (vect k) D) (U' : Product (vect k) D D)
      (I : FinBimodCat k D W) (J : FinBimodCat k W D) (Z : FinBimodCat k D D),
      Product.IsAssociative P' P T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct coev (regular D) U' T' I) ∧
          Nonempty (ExternalProduct (regular D) ev T U J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular D)))
    (x : E.carrier) (hx : Projective x) :
    ∃ (K : ev.carrier ⥤ C.carrier) (Λ : C.carrier ⥤ ev.carrier)
      (ν : MonoidalLeftAction.actionLeft ev.carrier x ⟶ K ⋙ Λ)
      (ρ : K ⋙ Λ ⟶ MonoidalLeftAction.actionLeft ev.carrier x),
      IsRightExactLinear k K ∧ IsRightExactLinear k Λ ∧ ν ≫ ρ = 𝟙 _ ∧
        (∃ (a : C.carrier) (S : ev.carrier ⥤ C.carrier), Projective a ∧
          IsRightExactLinear k S ∧ Nonempty (K ≅ S ⋙ tensorLeft a)) ∧
        ∃ (q : C.carrier) (S : ev.carrier ⥤ C.carrier), Projective q ∧
          IsRightExactLinear k S ∧ Nonempty (K ≅ S ⋙ tensorRight q) := by
  obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨cZ⟩, ⟨Φ⟩⟩ := hz
  obtain ⟨W₂, T₂, T₂', U₂, U₂', I₂, J₂, Z₂, hT₂, hU₂, -, ⟨eI₂⟩, ⟨eJ₂⟩, ⟨cZ₂⟩, ⟨Φ₂⟩⟩ := hz'
  obtain ⟨p, d, s₀, r₀, hp, hd, hsr₀⟩ :=
    P.isDeligneTensorProduct.exists_retract_of_projective x hx
  let A₀ := MonoidalLeftAction.curriedAction E.carrier ev.carrier
  suffices h : ∃ (K : ev.carrier ⥤ C.carrier) (Λ : C.carrier ⥤ ev.carrier)
      (ν : A₀.obj (P.functor.obj (p, d)) ⟶ K ⋙ Λ) (ρ : K ⋙ Λ ⟶ A₀.obj (P.functor.obj (p, d))),
      IsRightExactLinear k K ∧ IsRightExactLinear k Λ ∧ ν ≫ ρ = 𝟙 _ ∧
        (∃ (a : C.carrier) (S : ev.carrier ⥤ C.carrier), Projective a ∧
          IsRightExactLinear k S ∧ Nonempty (K ≅ S ⋙ tensorLeft a)) ∧
        ∃ (q : C.carrier) (S : ev.carrier ⥤ C.carrier), Projective q ∧
          IsRightExactLinear k S ∧ Nonempty (K ≅ S ⋙ tensorRight q) by
    obtain ⟨K, Λ, ν, ρ, hK, hΛ, hνρ, hl, hr⟩ := h
    refine ⟨K, Λ, A₀.map s₀ ≫ ν, ρ ≫ A₀.map r₀, hK, hΛ, ?_, hl, hr⟩
    rw [Category.assoc, reassoc_of% hνρ]
    exact (A₀.map_comp _ _).symm.trans ((congrArg A₀.map hsr₀).trans (A₀.map_id x))
  clear s₀ r₀ hsr₀ hx x
  let x : E.carrier := P.functor.obj (p, d)
  have hx : Projective x := P.isDeligneTensorProduct.projective_obj_obj hp hd
  obtain ⟨_⟩ := W.rigid
  obtain ⟨_⟩ := C.rigid
  -- the objects `q`, `n₀`, `i₀` and `y`
  have := C.isFiniteAbelian.enoughProjectives
  let q : C.carrier := Projective.over (𝟙_ C.carrier)
  let π : q ⟶ 𝟙_ C.carrier := Projective.π _
  have hq : Projective q := inferInstance
  obtain ⟨n₀, hn₀, hgen⟩ :=
    IsFiniteAbelian.exists_projective_natTrans_eq_zero k coev.carrier
  let i₀ : I.carrier := (eI.functor.obj q).obj n₀
  have hi₀ : Projective i₀ := eI.isDeligneTensorProduct.projective_obj_obj hq hn₀
  obtain ⟨A, μ, G, eG, hμ, hG, heG⟩ := cZ.exists_unit_comparison i₀ hi₀
  let y : W.carrier := T'.functor.obj (x, q)
  have hy : Projective y := T'.isDeligneTensorProduct.projective_obj_obj hx hq
  have hAy : Projective (A ⊗ y) := Ostrik.projective_actionObj (B := W.carrier) (q := y) A
  obtain ⟨e, c, s, r, -, -, hsr⟩ :=
    T'.isDeligneTensorProduct.exists_retract_of_projective (A ⊗ y) hAy
  let we : W.carrier := T'.functor.obj (e, c)
  let se : A ⊗ y ⟶ we := s
  have hse : Mono se := mono_of_mono_fac hsr
  let F := eJ.functor.flip.obj (𝟙_ C.carrier : (regular C).carrier)
  -- the left isomorphisms of `J` at `e' ⊠ c'` and `z ⊠ 𝟙`
  let L : ∀ (e' : E.carrier) (c' : C.carrier) (z : ev.carrier),
      (eJ.functor.obj (e' ⊙ₗ z)).obj c' ≅ T'.functor.obj (e', c') ⊙ₗ F.obj z := fun e' c' z =>
    (eJ.functor.obj (e' ⊙ₗ z)).mapIso
      (show (c' : C.carrier) ≅ (c' ⊗ 𝟙_ C.carrier : C.carrier) from (ρ_ c').symm) ≪≫
      eJ.leftIso e' c' z (𝟙_ C.carrier : (regular C).carrier)
  have hL : ∀ {x₁ x₂ : E.carrier} {c₁ c₂ : C.carrier} (g : x₁ ⟶ x₂) (h : c₁ ⟶ c₂)
      (z : ev.carrier),
      ((eJ.functor.map (g ⊵ₗ z)).app c₁ ≫ (eJ.functor.obj (x₂ ⊙ₗ z)).map h) ≫ (L x₂ c₂ z).hom =
        (L x₁ c₁ z).hom ≫ T'.functor.map (Prod.mkHom g h) ⊵ₗ F.obj z := by
    intro x₁ x₂ c₁ c₂ g h z
    let α := eJ.functor.map (g ⊵ₗ z)
    let r : ∀ c' : C.carrier, c' ⟶ (c' ⊗ 𝟙_ C.carrier : C.carrier) := fun c' => (ρ_ c').inv
    let h' : (c₁ ⊗ 𝟙_ C.carrier : C.carrier) ⟶ c₂ ⊗ 𝟙_ C.carrier := h ▷ 𝟙_ C.carrier
    have hr : h ≫ r c₂ = r c₁ ≫ h' := rightUnitor_inv_naturality h
    have e₁ : (α.app c₁ ≫ (eJ.functor.obj (x₂ ⊙ₗ z)).map h) ≫
        (eJ.functor.obj (x₂ ⊙ₗ z)).map (r c₂) =
        (eJ.functor.obj (x₁ ⊙ₗ z)).map (r c₁) ≫ α.app _ ≫
          (eJ.functor.obj (x₂ ⊙ₗ z)).map h' :=
      (Category.assoc _ _ _).trans ((congrArg (fun t => α.app c₁ ≫ t)
        (((Functor.map_comp _ _ _).symm.trans (congrArg _ hr)).trans
          (Functor.map_comp _ _ _))).trans
        ((α.naturality_assoc (r c₁) _).symm))
    have e₂ := (Category.assoc _ _ _).trans
      (eJ.leftIso_hom_naturality_acting g h z (𝟙_ C.carrier : (regular C).carrier))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) e₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) e₂).trans
        (Category.assoc _ _ _).symm)))
  have hL' : ∀ (e' : E.carrier) (c' : C.carrier) {z z' : ev.carrier} (g : z ⟶ z'),
      (eJ.functor.map (e' ⊴ₗ g)).app c' ≫ (L e' c' z').hom =
        (L e' c' z).hom ≫ T'.functor.obj (e', c') ⊴ₗ F.map g := by
    intro e' c' z z' g
    have e₁ := ((eJ.functor.map (e' ⊴ₗ g)).naturality
      (show (c' : C.carrier) ⟶ (c' ⊗ 𝟙_ C.carrier : C.carrier) from (ρ_ c').inv)).symm
    have e₂ := eJ.leftIso_hom_naturality_obj e' c' g (𝟙_ C.carrier : (regular C).carrier)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) e₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) e₂).trans
        (Category.assoc _ _ _).symm)))
  -- coordinates
  have := IsLocallyFinite.finite_hom (k := k) q c
  let bq := Module.finBasis k (q ⟶ c)
  obtain ⟨S, hS, -, hSl, hSinj⟩ := T'.isDeligneTensorProduct.exists_coordinates bq
  obtain ⟨SJ, hSJ, hSJr, hSJl, -⟩ :=
    eJ.isDeligneTensorProduct.exists_coordinates (n := q) (n' := c) bq
  let v : Fin (Module.finrank k (q ⟶ c)) → (x ⟶ e) := S x e (μ y ≫ se)
  have hcoord : ∀ (m : ev.carrier) (u : y ⟶ we) i,
      SJ (x ⊙ₗ m) (e ⊙ₗ m) ((L x q m).hom ≫ u ⊵ₗ F.obj m ≫ (L e c m).inv) i =
        S x e u i ⊵ₗ m := by
    intro m u i
    have ha₁ := (J.leftAction_bilinear.2 (F.obj m)).1
    have ha₂ := (ev.leftAction_bilinear.2 m).1
    have ha₃ := (ev.leftAction_bilinear.2 m).2.1
    have hadd₁ : ∀ u u' : y ⟶ we, (u + u') ⊵ₗ F.obj m = u ⊵ₗ F.obj m + u' ⊵ₗ F.obj m :=
      fun u u' => ha₁.map_add
    have hzero : (0 : y ⟶ we) ⊵ₗ F.obj m = 0 :=
      Functor.map_zero ((MonoidalLeftAction.curriedAction W.carrier J.carrier).flip.obj _) _ _
    have hadd₂ : ∀ u u' : x ⟶ e, (u + u') ⊵ₗ m = u ⊵ₗ m + u' ⊵ₗ m :=
      fun u u' => ha₂.map_add
    have hzero₂ : (0 : x ⟶ e) ⊵ₗ m = 0 :=
      Functor.map_zero ((MonoidalLeftAction.curriedAction E.carrier ev.carrier).flip.obj _) _ _
    induction u using T'.isDeligneTensorProduct.hom_induction with
    | zero => simp [hzero, hzero₂]
    | pure g h =>
      rw [hS]
      have h1 : T'.functor.map (Prod.mkHom g h) =
          (((Functor.curry.obj T'.functor).map g).app q ≫
            ((Functor.curry.obj T'.functor).obj e).map h) := by
        simp [← Functor.map_comp]
      rw [← h1]
      have h2 : (L x q m).hom ≫ T'.functor.map (Prod.mkHom g h) ⊵ₗ F.obj m ≫ (L e c m).inv =
          (eJ.functor.map (g ⊵ₗ m)).app q ≫ (eJ.functor.obj (e ⊙ₗ m)).map h := by
        rw [← reassoc_of% (hL g h m), Iso.hom_inv_id, Category.comp_id]
      exact (congrArg (fun t => SJ _ _ t i) h2).trans
        ((hSJ (g ⊵ₗ m) h i).trans (ha₃.map_smul g _).symm)
    | add u u' hu hu' =>
      simp only [hadd₁, Preadditive.add_comp, Preadditive.comp_add, map_add, Pi.add_apply, hu,
        hu', hadd₂]
  -- the coordinates of `μ y ≫ se` are jointly monomorphic
  have hv : ∀ (z : E.carrier) (g : z ⟶ x), (∀ i, g ≫ v i = 0) → g = 0 := by
    suffices h : ∀ (R : C.carrier) (S' : D.carrier) (g : P.functor.obj (R, S') ⟶ x),
        (∀ i, g ≫ v i = 0) → g = 0 by
      intro z g hg
      obtain ⟨R, S', π', hπ'⟩ := P.isDeligneTensorProduct.exists_epi z
      have := hπ'
      rw [← cancel_epi π', comp_zero]
      exact h R S' (π' ≫ g) fun i => by rw [Category.assoc, hg i, comp_zero]
    intro R S' g hg
    have h1 : ((Functor.curry.obj T'.functor).map g).app q ≫ μ y = 0 := by
      rw [← cancel_mono se, zero_comp, Category.assoc]
      refine hSinj _ _ ?_
      rw [map_zero]
      exact funext fun i => (hSl g (μ y ≫ se) i).trans (hg i)
    have h2 := hμ _ h1
    obtain ⟨φ, hφ, -, -⟩ := hT
    let F₁ := (Functor.curry.obj P'.functor).flip.obj q
    let F₂ := (MonoidalRightAction.curriedAction E'.carrier coev.carrier).flip.obj n₀
    let F₃ := (curriedTensor C.carrier).obj q
    have h₁ := P'.isDeligneTensorProduct.isRightExactBilinear.2 q
    have h₂ : IsRightExactLinear k F₂ := coev.rightAction_bilinear.2 n₀
    have h₃ : IsRightExactLinear k F₃ := C.tensor_bilinear.1 q
    have := h₁.1
    have := h₁.2.1
    have := h₂.1
    have := h₂.2.1
    have := h₂.2.2
    have := h₃.1
    have := h₃.2.1
    have hφ₀ : Function.Injective (F₃.mapLinearMap k (X := R) (Y := p)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      have ha' : q ◁ a = 0 := ha
      have : Epi (π ▷ R) := by
        have := (C.tensor_bilinear.2 R).2.2
        exact inferInstanceAs (Epi (((curriedTensor C.carrier).flip.obj R).map π))
      have h1 : 𝟙_ C.carrier ◁ a = 0 := by
        rw [← cancel_epi (π ▷ R), ← whisker_exchange, ha', zero_comp, comp_zero]
      rw [← cancel_epi (λ_ R).hom, ← leftUnitor_naturality, h1, zero_comp, comp_zero]
    have hψ₀ : Function.Injective ((F₁ ⋙ F₂).mapLinearMap k (X := S') (Y := d)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro b' hb'
      have hb : n₀ ⊴ᵣ P'.functor.map (Prod.mkHom b' (𝟙 q)) = 0 := hb'
      refine eq_zero_of_forall_coevaluation_action_eq_zero hT₂ hU₂ eI₂ eJ₂ cZ₂ Φ₂ b' fun n =>
        hgen (coev.rightAction_bilinear.1 _)
          ((MonoidalRightAction.curriedAction E'.carrier coev.carrier).map
            (P'.functor.map (Prod.mkHom b' (𝟙 (𝟙_ C.carrier))))) ?_ n
      have := (P'.isDeligneTensorProduct.isRightExactBilinear.1 S').2.2
      have he : Epi (n₀ ⊴ᵣ P'.functor.map (Prod.mkHom (𝟙 S') π)) :=
        inferInstanceAs (Epi (F₂.map (((Functor.curry.obj P'.functor).obj S').map π)))
      have hc : Prod.mkHom (𝟙 S') π ≫ Prod.mkHom b' (𝟙 (𝟙_ C.carrier)) =
          Prod.mkHom b' (𝟙 q) ≫ Prod.mkHom (𝟙 d) π := Prod.ext (by simp) (by simp)
      change n₀ ⊴ᵣ P'.functor.map (Prod.mkHom b' (𝟙 (𝟙_ C.carrier))) = 0
      rw [← cancel_epi (n₀ ⊴ᵣ P'.functor.map (Prod.mkHom (𝟙 S') π)), comp_zero,
        ← MonoidalRightAction.actionHomRight_comp, ← Functor.map_comp, hc, Functor.map_comp,
        MonoidalRightAction.actionHomRight_comp, hb, zero_comp]
    let κ : ∀ (a : C.carrier) (a' : D.carrier), i₀ ⊙ᵣ T'.functor.obj (P.functor.obj (a, a'), q) ≅
        (eI.functor.obj (q ⊗ a : C.carrier)).obj (n₀ ⊙ᵣ P'.functor.obj (a', q)) := fun a a' =>
      ((MonoidalRightAction.curriedAction W.carrier I.carrier).mapIso (φ a a' q).symm).app i₀ ≪≫
        (eI.rightIso q n₀ a (P'.functor.obj (a', q))).symm
    let G₁ := (Functor.curry.obj T'.functor).flip.obj q
    let G₂ := (MonoidalRightAction.curriedAction W.carrier I.carrier).flip.obj i₀
    have hG₁ := T'.isDeligneTensorProduct.isRightExactBilinear.2 q
    have hG₂ : IsRightExactLinear k G₂ := I.rightAction_bilinear.2 i₀
    have := hG₁.1
    have := hG₂.1
    let Γ : (P.functor.obj (R, S') ⟶ P.functor.obj (p, d)) →+
        ((eI.functor.obj (q ⊗ R : C.carrier)).obj (n₀ ⊙ᵣ P'.functor.obj (S', q)) ⟶
          (eI.functor.obj (q ⊗ p : C.carrier)).obj (n₀ ⊙ᵣ P'.functor.obj (d, q))) :=
      AddMonoidHom.mk' (fun u => (κ R S').inv ≫ (G₁ ⋙ G₂).map u ≫ (κ p d).hom) fun u u' =>
        (congrArg (fun t => (κ R S').inv ≫ t ≫ (κ p d).hom) ((G₁ ⋙ G₂).map_add)).trans
          ((congrArg (fun t => (κ R S').inv ≫ t) (Preadditive.add_comp _ _ _ _ _ _)).trans
            (Preadditive.comp_add _ _ _ _ _ _))
    refine P.isDeligneTensorProduct.eq_zero_of_map_eq_zero eI.isDeligneTensorProduct
      (m' := (q ⊗ R : C.carrier)) (m₁' := (q ⊗ p : C.carrier))
      (F₃.mapLinearMap k) hφ₀ ((F₁ ⋙ F₂).mapLinearMap k) hψ₀ Γ (fun a b' => ?_) ?_
    · have hc : ((Functor.curry.obj P.functor).map a).app S' ≫
          ((Functor.curry.obj P.functor).obj p).map b' = P.functor.map (Prod.mkHom a b') := by
        simp [← Functor.map_comp]
      refine (congrArg (fun t => (κ R S').inv ≫ (G₁ ⋙ G₂).map t ≫ (κ p d).hom) hc).trans
        ((Iso.inv_comp_eq _).2 ?_)
      have e₁ : T'.functor.map (Prod.mkHom (P.functor.map (Prod.mkHom a b')) (𝟙 q)) ≫
          (φ p d q).inv = (φ R S' q).inv ≫
            T.functor.map (Prod.mkHom a (P'.functor.map (Prod.mkHom b' (𝟙 q)))) := by
        rw [Iso.comp_inv_eq, Category.assoc, hφ a b' (𝟙 q), Iso.inv_hom_id_assoc]
      have e₁' : i₀ ⊴ᵣ T'.functor.map (Prod.mkHom (P.functor.map (Prod.mkHom a b')) (𝟙 q)) ≫
          i₀ ⊴ᵣ (φ p d q).inv = i₀ ⊴ᵣ (φ R S' q).inv ≫
            i₀ ⊴ᵣ T.functor.map (Prod.mkHom a (P'.functor.map (Prod.mkHom b' (𝟙 q)))) :=
        (MonoidalRightAction.actionHomRight_comp i₀ _ _).symm.trans
          ((congrArg (fun t => i₀ ⊴ᵣ t) e₁).trans
            (MonoidalRightAction.actionHomRight_comp i₀ _ _))
      have e₂ := eI.rightIso_inv_naturality_acting (q : (regular C).carrier) n₀ a
        (P'.functor.map (Prod.mkHom b' (𝟙 q)))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) e₁').trans
        ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) e₂).trans
          (Category.assoc _ _ _).symm)))
    · change (κ R S').inv ≫ (G₁ ⋙ G₂).map g ≫ (κ p d).hom = 0
      exact (congrArg (fun t => (κ R S').inv ≫ t ≫ (κ p d).hom) h2).trans (by simp)
  obtain ⟨t, ht⟩ :=
    IsFiniteAbelian.exists_sum_comp_eq_id_of_projective E.rigid E.tensor_bilinear hx v hv
  -- the functors
  let Fq := eJ.functor.flip.obj q
  let Fc := eJ.functor.flip.obj c
  have hFq : IsRightExactLinear k Fq := eJ.isDeligneTensorProduct.isRightExactBilinear.2 q
  obtain ⟨R, ⟨adjR⟩, hR⟩ := IsFiniteAbelian.exists_rightAdjoint_of_projective hFq fun n hn =>
    eJ.isDeligneTensorProduct.projective_obj_obj hn hq
  let Ax := MonoidalLeftAction.actionLeft ev.carrier x
  have hAx : IsRightExactLinear k Ax := ev.leftAction_bilinear.1 x
  let Z₀ := cZ.functor.functor.obj i₀
  have hZ₀ : IsRightExactLinear k Z₀ := cZ.functor.isRightExactBilinear.1 i₀
  let Φf : Z.carrier ⥤ C.carrier := Φ.hom.toFunctor
  have hΦ : Φf.IsEquivalence := isEquivalence_of_equivalence Φ
  let Φi := Φf.asEquivalence.inverse
  let η := Φf.asEquivalence.unitIso
  let Γ := Ax ⋙ Fq
  let K := Γ ⋙ Z₀ ⋙ Φf
  let Λ := Φi ⋙ G ⋙ R
  have hΦr : IsRightExactLinear k Φf := Φ.hom.isRightExactLinear
  have hΦi : IsRightExactLinear k Φi := by
    have : Φf.asEquivalence.functor.Additive := hΦr.1
    have : Φf.asEquivalence.functor.Linear k := hΦr.2.1
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  let eZ : ∀ m, G.obj (Z₀.obj (Γ.obj m)) ≅ A ⊙ₗ Γ.obj m := fun m => eG (Γ.obj m)
  let lm : ∀ m, Γ.obj m ≅ y ⊙ₗ F.obj m := fun m => L x q m
  have hlm : ∀ {m m'} (g : m ⟶ m'), Γ.map g ≫ (lm m').hom = (lm m).hom ≫ y ⊴ₗ F.map g :=
    fun g => hL' x q g
  -- the morphisms into and out of `G (i₀ ⊠ ((x ⊙ₗ m) ⊠ q))`
  let τ : Γ ⟶ Γ ⋙ Z₀ ⋙ G :=
    { app := fun m => (lm m).hom ≫ μ y ⊵ₗ F.obj m ≫ (αₗ A y (F.obj m)).hom ≫
        A ⊴ₗ (lm m).inv ≫ (eZ m).inv
      naturality := fun {m m'} g => by
        have h₁ : A ⊴ₗ (y ⊴ₗ F.map g) ≫ A ⊴ₗ (lm m').inv =
            A ⊴ₗ (lm m).inv ≫ A ⊴ₗ Γ.map g := by
          rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp]
          exact congrArg (fun t => A ⊴ₗ t)
            (by rw [Iso.comp_inv_eq, Category.assoc, hlm g, Iso.inv_hom_id_assoc])
        have h₂ : A ⊴ₗ Γ.map g ≫ (eZ m').inv = (eZ m).inv ≫ (Z₀ ⋙ G).map (Γ.map g) :=
          (Iso.comp_inv_eq _).2 (((congrArg (fun t => (eZ m).inv ≫ t) (heG (Γ.map g))).trans
            (Iso.inv_hom_id_assoc _ _)).symm.trans (Category.assoc _ _ _).symm)
        have h₀ : (A ⊗ y) ⊴ₗ F.map g ≫ (αₗ A y (F.obj m')).hom =
            (αₗ A y (F.obj m)).hom ≫ A ⊴ₗ (y ⊴ₗ F.map g) := by simp
        exact comm_square_comp (hlm g) (comm_square_comp (MonoidalLeftAction.action_exchange _ _)
          (comm_square_comp h₀ (comm_square_comp h₁ h₂))) }
  let ω : Γ ⋙ Z₀ ⋙ G ⟶ MonoidalLeftAction.actionLeft ev.carrier e ⋙ Fc :=
    { app := fun m => (eZ m).hom ≫ A ⊴ₗ (lm m).hom ≫ (αₗ A y (F.obj m)).inv ≫
        se ⊵ₗ F.obj m ≫ (L e c m).inv
      naturality := fun {m m'} g => by
        have h₁ : A ⊴ₗ Γ.map g ≫ A ⊴ₗ (lm m').hom =
            A ⊴ₗ (lm m).hom ≫ A ⊴ₗ (y ⊴ₗ F.map g) := by
          rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            hlm g]
        have h₂ : A ⊴ₗ (y ⊴ₗ F.map g) ≫ (αₗ A y (F.obj m')).inv =
            (αₗ A y (F.obj m)).inv ≫ (A ⊗ y) ⊴ₗ F.map g := by simp
        have h₃ : we ⊴ₗ F.map g ≫ (L e c m').inv =
            (L e c m).inv ≫ Fc.map (e ⊴ₗ g) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact (hL' e c g).symm
        exact comm_square_comp (heG (Γ.map g)) (comm_square_comp h₁ (comm_square_comp h₂
          (comm_square_comp (MonoidalLeftAction.action_exchange _ _) h₃))) }
  have hτω : ∀ m, τ.app m ≫ ω.app m =
      (L x q m).hom ≫ (μ y ≫ se) ⊵ₗ F.obj m ≫ (L e c m).inv := fun m => by
    rw [MonoidalLeftAction.comp_actionHomLeft]
    refine comp_cancel_middle (lm m).hom (μ y ⊵ₗ F.obj m) (se ⊵ₗ F.obj m) (L e c m).inv
      (αₗ A y (F.obj m)).hom_inv_id ?_ (eZ m).inv_hom_id
    rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id]
  -- the coordinates `R (n ⊠ c) ⟶ n`
  let π' : ∀ i, Fc ⋙ R ⟶ 𝟭 ev.carrier := fun i =>
    { app := fun n => SJ (R.obj (Fc.obj n)) n (adjR.counit.app (Fc.obj n)) i
      naturality := fun {n n'} g =>
        (hSJl (R.map (Fc.map g)) (adjR.counit.app (Fc.obj n')) i).symm.trans
          ((congrArg (fun u => SJ _ _ u i) (adjR.counit.naturality (Fc.map g))).trans
            (hSJr (adjR.counit.app (Fc.obj n)) g i)) }
  have hπ' : ∀ {n' n : ev.carrier} (u : Fq.obj n' ⟶ Fc.obj n) i,
      adjR.homEquiv _ _ u ≫ (π' i).app n = SJ n' n u i := fun u i =>
    (hSJl _ _ i).symm.trans (congrArg (fun u => SJ _ _ u i)
      ((adjR.homEquiv_counit _ _ _).symm.trans ((adjR.homEquiv _ _).symm_apply_apply u)))
  let ν : Ax ⟶ K ⋙ Λ :=
    { app := fun m => adjR.homEquiv _ _ (τ.app m ≫ G.map (η.hom.app (Z₀.obj (Γ.obj m))))
      naturality := fun {m m'} g => by
        have h₁ := ((G.map_comp _ _).symm.trans
          (congrArg G.map (η.hom.naturality (Z₀.map (Γ.map g))))).trans (G.map_comp _ _)
        exact (adjR.homEquiv_naturality_left (Ax.map g) _).symm.trans
          ((congrArg (adjR.homEquiv _ _) (comm_square_comp (τ.naturality g) h₁)).trans
            (adjR.homEquiv_naturality_right _ _)) }
  let ρ₁ : K ⋙ Λ ⟶ MonoidalLeftAction.actionLeft ev.carrier e ⋙ Fc ⋙ R :=
    { app := fun m => R.map (G.map (η.inv.app (Z₀.obj (Γ.obj m))) ≫ ω.app m)
      naturality := fun {m m'} g => by
        have h₁ := ((G.map_comp _ _).symm.trans
          (congrArg G.map (η.inv.naturality (Z₀.map (Γ.map g))))).trans (G.map_comp _ _)
        exact (R.map_comp _ _).symm.trans
          ((congrArg R.map (comm_square_comp h₁ (ω.naturality g))).trans (R.map_comp _ _)) }
  let A₁ := MonoidalLeftAction.curriedAction E.carrier ev.carrier
  let ρ : K ⋙ Λ ⟶ Ax := ρ₁ ≫
    ∑ i, (Functor.whiskerLeft (MonoidalLeftAction.actionLeft ev.carrier e) (π' i) ≫
      A₁.map (t i) : MonoidalLeftAction.actionLeft ev.carrier e ⋙ Fc ⋙ R ⟶ Ax)
  have hνρ : ν ≫ ρ = 𝟙 Ax := by
    ext m
    have h₁ : ν.app m ≫ ρ₁.app m = adjR.homEquiv _ _ (τ.app m ≫ ω.app m) := by
      refine (adjR.homEquiv_naturality_right _ _).symm.trans (congrArg (adjR.homEquiv _ _) ?_)
      exact (Category.assoc _ _ _).trans (congrArg (fun t => τ.app m ≫ t)
        ((G.mapIso (η.app (Z₀.obj (Γ.obj m)))).hom_inv_id_assoc (ω.app m)))
    have h₂ : ∀ i, (ν.app m ≫ ρ₁.app m) ≫ (π' i).app (e ⊙ₗ m) ≫ t i ⊵ₗ m =
        (v i ≫ t i) ⊵ₗ m := fun i => by
      rw [h₁, MonoidalLeftAction.comp_actionHomLeft]
      exact (Category.assoc _ _ _).symm.trans <| congrArg (fun u => u ≫ t i ⊵ₗ m) ((hπ' _ i).trans
        ((congrArg (fun u => SJ _ _ u i) (hτω m)).trans (hcoord m _ i)))
    have := (ev.leftAction_bilinear.2 m).1
    simp only [ρ, NatTrans.comp_app, NatTrans.id_app, NatTrans.app_sum, Preadditive.comp_sum]
    exact (Finset.sum_congr rfl fun i _ => (Category.assoc _ _ _).symm.trans (h₂ i)).trans
      (((A₁.flip.obj m).map_sum _ _).symm.trans
        ((congrArg (fun t => t ⊵ₗ m) ht).trans (MonoidalLeftAction.id_actionHomLeft x m)))
  refine ⟨K, Λ, ν, ρ, (hAx.comp hFq).comp (hZ₀.comp hΦr), hΦi.comp (hG.comp hR), hνρ, ?_, ?_⟩
  · -- `i₀ ⊙ᵣ (x ⊠ q) ≅ (q ⊗ p) ⊙ₗ (𝟙 ⊠ (n₀ ⊙ᵣ (d ⊠ q)))`
    obtain ⟨φ, -, -, -⟩ := hT
    obtain ⟨ψ, -, -, -⟩ := hU
    let u' : coev.carrier := n₀ ⊙ᵣ P'.functor.obj (d, q)
    let a' : C.carrier := q ⊗ p
    let i₁ : I.carrier := (eI.functor.obj (𝟙_ C.carrier)).obj u'
    let k₁ : i₀ ⊙ᵣ y ≅ a' ⊙ₗ i₁ :=
      ((MonoidalRightAction.curriedAction W.carrier I.carrier).mapIso (φ p d q).symm).app i₀ ≪≫
        (eI.rightIso q n₀ p (P'.functor.obj (d, q))).symm ≪≫
          (eI.functor.mapIso (show a' ≅ (a' ⊗ 𝟙_ C.carrier : C.carrier) from (ρ_ a').symm)).app
            u' ≪≫
            (eI.functor.obj (a' ⊗ 𝟙_ C.carrier : C.carrier)).mapIso (λₗ u').symm ≪≫
              eI.leftIso a' (𝟙_ (vect k).carrier) (𝟙_ C.carrier) u' ≪≫
                ((MonoidalLeftAction.curriedAction C.carrier I.carrier).mapIso (ψ a')).app i₁
    let Z₁ := cZ.functor.functor.obj i₁
    let _ := Φ.hom.leftLinear
    have hb : ∀ {j j' : J.carrier} (g : j ⟶ j'),
        (cZ.functor.functor.obj i₀).map (y ⊴ₗ g) ≫ (cZ.functor.balancing i₀ y j').inv =
          (cZ.functor.balancing i₀ y j).inv ≫ (cZ.functor.functor.obj (i₀ ⊙ᵣ y)).map g := by
      intro j j' g
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      have h := cZ.functor.balancing_naturality (𝟙 i₀) (𝟙 y) g
      simp at h
      exact h.symm
    let e₁ : Ax ⋙ Fq ⋙ Z₀ ≅ F ⋙ cZ.functor.functor.obj (i₀ ⊙ᵣ y) :=
      NatIso.ofComponents (fun m => Z₀.mapIso (lm m) ≪≫ (cZ.functor.balancing i₀ y _).symm)
        fun {m m'} g => by
          exact comm_square_comp (((Z₀.map_comp _ _).symm.trans (congrArg Z₀.map (hlm g))).trans
            (Z₀.map_comp _ _)) (hb (F.map g))
    let e₂ : cZ.functor.functor.obj (a' ⊙ₗ i₁) ⋙ Φf ≅ Z₁ ⋙ Φf ⋙ tensorLeft a' :=
      NatIso.ofComponents (fun j =>
          Φf.mapIso (Functor.LeftLinear.μₗIso (cZ.functor.functor.flip.obj j) a' i₁).symm ≪≫
            (Functor.LeftLinear.μₗIso Φ.hom.toFunctor a' (Z₁.obj j)).symm)
        fun {j j'} g => by
          have h₁ := cZ.isBimoduleBalanced.1 a' i₁ g
          have h₂ := Functor.OplaxLeftLinear.δₗ_naturality_right Φ.hom.toFunctor a' (Z₁.map g)
          exact comm_square_comp ((Φf.map_comp _ _).symm.trans ((congrArg Φf.map h₁).trans
            (Φf.map_comp _ _))) h₂
    refine ⟨a', F ⋙ Z₁ ⋙ Φf, Ostrik.projective_actionObj (B := C.carrier) (q := p) q,
      (eJ.isDeligneTensorProduct.isRightExactBilinear.2 _).comp
        ((cZ.functor.isRightExactBilinear.1 i₁).comp hΦr), ⟨?_⟩⟩
    exact Functor.isoWhiskerRight e₁ Φf ≪≫
      Functor.isoWhiskerLeft F (Functor.isoWhiskerRight (cZ.functor.functor.mapIso k₁) Φf ≪≫ e₂)
  · -- `(m' ⊠ q) ≅ (m' ⊠ 𝟙) ⊙ᵣ q`
    obtain ⟨ψ', -, -, -⟩ := hU'
    let ι : Fq ≅ F ⋙ MonoidalRightAction.actionRight J.carrier q :=
      NatIso.ofComponents (fun m =>
          (eJ.functor.mapIso (ρᵣ m).symm).app q ≪≫
            (eJ.functor.obj (m ⊙ᵣ 𝟙_ (vect k).carrier)).mapIso
              (show (q : C.carrier) ≅ (𝟙_ C.carrier ⊗ q : C.carrier) from (λ_ q).symm) ≪≫
              eJ.rightIso m (𝟙_ C.carrier : (regular C).carrier) (𝟙_ (vect k).carrier) q ≪≫
                ((MonoidalRightAction.curriedAction C.carrier J.carrier).mapIso (ψ' q)).app _)
        fun {m m'} g => by
          let β := eJ.functor.map (g ⊵ᵣ 𝟙_ (vect k).carrier)
          have e₁ : (eJ.functor.map g).app q ≫ (eJ.functor.map (ρᵣ m').inv).app q =
              (eJ.functor.map (ρᵣ m).inv).app q ≫ β.app q := by
            exact NatTrans.congr_app (((Functor.map_comp _ _ _).symm.trans (congrArg eJ.functor.map
              (show g ≫ (ρᵣ m').inv = (ρᵣ m).inv ≫ g ⊵ᵣ 𝟙_ (vect k).carrier by simp))).trans
              (Functor.map_comp _ _ _)) q
          have e₂ := β.naturality
            (show (q : C.carrier) ⟶ (𝟙_ C.carrier ⊗ q : C.carrier) from (λ_ q).inv)
          have e₃ := eJ.rightIso_hom_naturality_obj g (𝟙_ C.carrier : (regular C).carrier)
            (𝟙_ (vect k).carrier) q
          have e₄ := ((MonoidalRightAction.curriedAction C.carrier J.carrier).map
            (ψ' q).hom).naturality (F.map g)
          exact comm_square_comp e₁ (comm_square_comp e₂.symm (comm_square_comp e₃ e₄))
    let _ := Φ.hom.rightLinear
    let e₂ : MonoidalRightAction.actionRight J.carrier q ⋙ Z₀ ⋙ Φf ≅
        Z₀ ⋙ Φf ⋙ tensorRight q :=
      NatIso.ofComponents (fun j => Φf.mapIso (Functor.RightLinear.μᵣIso Z₀ j q).symm ≪≫
          (Functor.RightLinear.μᵣIso Φ.hom.toFunctor (Z₀.obj j) q).symm)
        fun {j j'} g => by
          have h₁ := Functor.OplaxRightLinear.δᵣ_naturality_left Z₀ g q
          have h₂ := Functor.OplaxRightLinear.δᵣ_naturality_left Φ.hom.toFunctor (Z₀.map g) q
          exact comm_square_comp ((Φf.map_comp _ _).symm.trans ((congrArg Φf.map h₁).trans
            (Φf.map_comp _ _))) h₂
    refine ⟨q, Ax ⋙ F ⋙ Z₀ ⋙ Φf, hq, hAx.comp
      ((eJ.isDeligneTensorProduct.isRightExactBilinear.2 _).comp (hZ₀.comp hΦr)), ⟨?_⟩⟩
    exact Functor.isoWhiskerLeft Ax (Functor.isoWhiskerRight ι (Z₀ ⋙ Φf) ≪≫
      Functor.isoWhiskerLeft F e₂)

end FinTensorCat

end TensorCat
