import Canon.Lemmas.InfinityCat.HoProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UniversalTransformation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ValuesOnModules

/-!
# Transformations of orbits from arrows of modules

Let `P` be a family of maps from `M` over a base, for instance the colours that act on modules
without labels.  An edge of `M` gives a transformation over the base between the values at its ends.
For colours and an arrow from a module to the image of another one under a map `Φ` that keeps the
colours, this is a transformation of orbits.  It is universal at a colour for the arrows to a module
if the value of the arrow is, on homotopy categories.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.hoValues`: a family of maps on homotopy categories.
* `SatakeTheory.CoarseFunctor.exists_transformation_of_values`: the transformation given by an edge.
* `SatakeTheory.CoarseFunctor.exists_orbitTransformation_of_edge`: the transformation of orbits.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)
open SSet.Truncated (HomotopyCategory)
open SimplicialObject.Truncated
open SatakeTheory.ColourEmbedding (relabelledMap relabelledMap_snd)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

section Families

variable {K M M' X X' B : SSet.{w}} {q : X ⟶ B} {q' : X' ⟶ B} {t : K ⟶ B}

/-- A family of maps over the base on homotopy categories, as a functor of pairs. -/
def hoValues (P : K ⊗ M ⟶ X) (hP : P ≫ q = fst _ _ ≫ t) (s : B _⦋0⦌) :
    ((truncation 2).obj (fibre t s : SSet.{w})).HomotopyCategory ×
      ((truncation 2).obj M).HomotopyCategory ⥤
        ((truncation 2).obj (fibre q s : SSet.{w})).HomotopyCategory :=
  hoPair _ _ ⋙ mapHo (fibreTransformation P hP s)

/-- The values of a family at one parameter lie over the base. -/
theorem lift_const_comp {P : K ⊗ M ⟶ X} (hP : P ≫ q = fst _ _ ≫ t) (m : M _⦋0⦌) :
    (lift (𝟙 K) (SSet.const m) ≫ P) ≫ q = t := by
  rw [Category.assoc, hP, lift_fst_assoc, Category.id_comp]

/-- Transformations that are equivalent are invertible together. -/
theorem isInvertibleTransformation_iff_of_equivalent [Quasicategory K] [Quasicategory X]
    {H G : K ⊗ Δ[1] ⟶ X} (h : AreNaturallyEquivalent H G) :
    IsInvertibleTransformation H ↔ IsInvertibleTransformation G := by
  have : Quasicategory (Δ[1] : SSet.{w}) := ChainColimit.quasicategory_stdSimplex 1
  have := quasicategory_tensorObj K Δ[1]
  obtain ⟨α⟩ := h.nonempty_iso_hoFunctor
  rw [← Category.id_comp H, ← Category.id_comp G,
    isInvertibleTransformation_comp_iff (Category.comp_id ι₀) (Category.comp_id ι₁),
    isInvertibleTransformation_comp_iff (Category.comp_id ι₀) (Category.comp_id ι₁)]
  exact forall_congr' fun k => NatIso.isIso_map_iff α _

/-- An invertible transformation is invertible on homotopy categories. -/
theorem isIso_homotopyHo_app [Quasicategory X] {T : K ⊗ Δ[1] ⟶ X} {f g : K ⟶ X} (T₀ : ι₀ ≫ T = f)
    (T₁ : ι₁ ≫ T = g) (hT : IsInvertibleTransformation T) (k : K _⦋0⦌) :
    IsIso ((homotopyHo T T₀ T₁).app (HomotopyCategory.mk k)) :=
  (MapEdge.isInvertibleTransformation_iff T T₀ T₁).1 hT k

/-- An invertible transformation over the base is invertible on the fibres. -/
theorem isInvertibleTransformation_fibreTransformation [InnerFibration q] {T : K ⊗ Δ[1] ⟶ X}
    (hT : T ≫ q = fst _ _ ≫ t) (h : IsInvertibleTransformation T) (s : B _⦋0⦌) :
    IsInvertibleTransformation (fibreTransformation T hT s) := by
  intro k
  have hk : (lift (SSet.const k) (𝟙 Δ[1]) ≫ fibreTransformation T hT s) ≫ (fibre q s).ι =
      lift (SSet.const ((fibre t s).ι.app _ k)) (𝟙 Δ[1]) ≫ T := by
    rw [Category.assoc, fibreTransformation_ι, lift_whiskerRight_assoc, const_comp]
  obtain ⟨e, he, hi⟩ := exists_invertible_fibre_edge (q := q) (s := s)
    (h ((fibre t s).ι.app _ k)) (by
      refine (yonedaEquiv_comp _ _).symm.trans ?_
      rw [← hk, Category.assoc, fibre_ι_comp, comp_const]
      exact congrArg (fun a => B.map (Quiver.Hom.op a) s) (Subsingleton.elim _ _))
  have : e = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ fibreTransformation T hT s) :=
    Subtype.ext (he.trans ((congrArg yonedaEquiv hk).symm.trans (yonedaEquiv_comp _ _)))
  exact this ▸ hi

/-- Edges with the same simplex give the same morphism. -/
theorem homMk_eq_of_edge_eq {V : Truncated.{w} 2} {x y x' y' : V _⦋0⦌₂} (e : Truncated.Edge x y)
    (e' : Truncated.Edge x' y') (h : e.edge = e'.edge) :
    ∃ (hx : HomotopyCategory.mk x = HomotopyCategory.mk x')
      (hy : HomotopyCategory.mk y' = HomotopyCategory.mk y),
      HomotopyCategory.homMk e = eqToHom hx ≫ HomotopyCategory.homMk e' ≫ eqToHom hy := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨e', rfl, rfl⟩ := e'
  obtain rfl : e = e' := h
  exact ⟨rfl, rfl, by simp⟩

/-- Arrows that are isomorphic are universal together. -/
theorem bijective_comp_map_iff {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a a' x : C}
    {b b' c : D} (A : a ≅ a') (B : b ≅ b') {θ : b ⟶ F.obj a} {τ : b' ⟶ c} {l : c ⟶ F.obj a'}
    (h : θ = B.hom ≫ τ ≫ l ≫ F.map A.inv) :
    (Function.Bijective fun g : a ⟶ x => θ ≫ F.map g) ↔
      Function.Bijective fun g : a' ⟶ x => τ ≫ l ≫ F.map g := by
  have key : (fun g : a ⟶ x => θ ≫ F.map g) =
      B.symm.homFromEquiv ∘ (fun g : a' ⟶ x => τ ≫ l ≫ F.map g) ∘ A.homFromEquiv := by
    funext g
    simp [h]
  rw [key, Equiv.comp_bijective, Equiv.bijective_comp]

/-- Equalities of objects inside a composite cancel. -/
theorem comp_eqToHom_comp {C : Type*} [Category* C] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : C} (b : x₀ ⟶ x₁)
    (u₀ : x₁ = x₂) (r : x₂ ⟶ x₃) (u₁ : x₃ = x₄) (v₀ : x₄ = x₃) (g : x₃ ⟶ x₅) (v₁ : x₅ = x₆)
    (a : x₆ ⟶ x₇) : ((b ≫ eqToHom u₀ ≫ r ≫ eqToHom u₁) ≫ eqToHom v₀ ≫ g ≫ eqToHom v₁) ≫ a =
      (b ≫ eqToHom u₀) ≫ r ≫ g ≫ eqToHom v₁ ≫ a := by
  subst u₀ u₁ v₁
  simp

variable [InnerFibration q'] {P : K ⊗ M ⟶ X} (hP : P ≫ q = fst _ _ ≫ t)
  {P' : K ⊗ M' ⟶ X'} (hP' : P' ≫ q' = fst _ _ ≫ t) {φ : M ⟶ M'} {Ψ : X ⟶ X'} (hΨ : Ψ ≫ q' = q)

/-- Equivalent families of maps over the base have isomorphic values. -/
theorem exists_hoValues_iso {s : B _⦋0⦌} {G : ((fibre t s : SSet.{w}) ⊗ M) ⊗ Δ[1] ⟶ fibre q' s}
    (G₀ : ι₀ ≫ G = (fibre t s : SSet.{w}) ◁ φ ≫ fibreTransformation P' hP' s)
    (G₁ : ι₁ ≫ G = fibreTransformation P hP s ≫ fibreMap Ψ hΨ s)
    (hG : IsInvertibleTransformation G) :
    ∃ l : hoValues P hP s ⋙ mapHo (fibreMap Ψ hΨ s) ≅
        (𝟭 _).prod (mapHo φ) ⋙ hoValues P' hP' s, ∀ (v : (fibre t s : SSet.{w}) _⦋0⦌) (m : M _⦋0⦌),
      l.inv.app (HomotopyCategory.mk v, HomotopyCategory.mk m) = (homotopyHo G G₀ G₁).app
        (HomotopyCategory.mk (V := (truncation 2).obj (_ ⊗ M)) (v, m)) := by
  have hi (x) : IsIso ((homotopyHo G G₀ G₁).app x) := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    exact isIso_homotopyHo_app G₀ G₁ hG x
  have : IsIso (homotopyHo G G₀ G₁) := NatIso.isIso_of_isIso_app _
  have e₀ : (𝟭 _).prod (mapHo φ) ⋙ hoValues P' hP' s =
      hoPair _ _ ⋙ mapHo ((fibre t s : SSet.{w}) ◁ φ ≫ fibreTransformation P' hP' s) := by
    rw [mapHo_comp]
    have h : (𝟭 _).prod (mapHo φ) ⋙ hoPair (fibre t s : SSet.{w}) M' =
        hoPair _ _ ⋙ mapHo ((fibre t s : SSet.{w}) ◁ φ) :=
      HomotopyCategory.BinaryProduct.id_prod_mapHomotopyCategory_comp_inverse
        ((truncation 2).obj (fibre t s : SSet.{w})) ((truncation 2).map φ)
    exact congrArg (· ⋙ mapHo (fibreTransformation P' hP' s)) h
  have e₁ : hoValues P hP s ⋙ mapHo (fibreMap Ψ hΨ s) =
      hoPair _ _ ⋙ mapHo (fibreTransformation P hP s ≫ fibreMap Ψ hΨ s) := by
    rw [mapHo_comp]
    rfl
  refine ⟨eqToIso e₁ ≪≫ Functor.isoWhiskerLeft (hoPair _ _) (asIso (homotopyHo G G₀ G₁)).symm ≪≫
    eqToIso e₀.symm, fun v m => ?_⟩
  simp only [Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Iso.symm_inv, asIso_hom]
  refine (Category.comp_id _).trans (Category.id_comp _)

/-- **The values of a family on an edge** give a transformation over the base between maps that are
equivalent to the values at its ends. -/
theorem exists_transformation_of_values [Quasicategory K] [Quasicategory X] [Quasicategory X']
    [InnerFibration q]
    (h : AreNaturallyEquivalentOver q' (K ◁ φ ≫ P') (P ≫ Ψ)) {y : M _⦋0⦌} {y' : M' _⦋0⦌}
    (u : Edge y' (φ.app _ y)) {o : K ⟶ X} {o' : K ⟶ X'} (hoq : o ≫ q = t) (hoq' : o' ≫ q' = t)
    (ho : AreNaturallyEquivalentOver q (lift (𝟙 K) (SSet.const y) ≫ P) o)
    (ho' : AreNaturallyEquivalentOver q' o' (lift (𝟙 K) (SSet.const y') ≫ P')) :
    ∃ (θ : K ⊗ Δ[1] ⟶ X') (θ₀ : ι₀ ≫ θ = o') (θ₁ : ι₁ ≫ θ = o ≫ Ψ) (hθ : θ ≫ q' = fst _ _ ≫ t),
      (∀ {Z : SSet.{w}} [Quasicategory Z] {c : X' ⟶ Z} {κ : K ⟶ Z},
        AreNaturallyEquivalent (P' ≫ c) (fst _ _ ≫ κ) → IsInvertibleTransformation (θ ≫ c)) ∧
      ∀ s, ∃ l : hoValues P hP s ⋙ mapHo (fibreMap Ψ hΨ s) ≅
          (𝟭 _).prod (mapHo φ) ⋙ hoValues P' hP' s, ∀ v : (fibre t s : SSet.{w}) _⦋0⦌,
        ∃ (A : (mapHo (fibreMap o hoq s)).obj (HomotopyCategory.mk v) ≅
            (hoValues P hP s).obj (HomotopyCategory.mk v, HomotopyCategory.mk y))
          (B : (mapHo (fibreMap o' hoq' s)).obj (HomotopyCategory.mk v) ≅
            (hoValues P' hP' s).obj (HomotopyCategory.mk v, HomotopyCategory.mk y')),
          (homotopyHo (f := fibreMap o' hoq' s) (g := fibreMap o hoq s ≫ fibreMap Ψ hΨ s)
            (fibreTransformation θ hθ s) (ι₀_fibreTransformation hθ _ hoq' θ₀)
            (ι₁_fibreTransformation_comp hθ _ hoq hΨ θ₁)).app (HomotopyCategory.mk v) =
          B.hom ≫ (hoValues P' hP' s).map
              (Prod.mkHom (𝟙 _) (HomotopyCategory.homMk u.toTruncated)) ≫
            l.inv.app (HomotopyCategory.mk v, HomotopyCategory.mk y) ≫
              (mapHo (fibreMap Ψ hΨ s)).map A.inv := by
  obtain ⟨H, H₀, H₁, hH, hHi⟩ := h.exists_invertibleTransformation
  obtain ⟨a, a₀, a₁, ha, hai⟩ := ho.exists_invertibleTransformation
  obtain ⟨b, b₀, b₁, hb, hbi⟩ := ho'.exists_invertibleTransformation
  rw [lift_const_comp hP] at ha
  rw [hoq'] at hb
  rw [Category.assoc, hP', whiskerLeft_fst_assoc] at hH
  have U₀ : ι₀ ≫ K ◁ SSet.yonedaEquiv.symm u.edge ≫ P' = lift (𝟙 K) (SSet.const y') ≫ P' := by
    rw [← Category.assoc]
    refine congrArg (· ≫ P') (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, whiskerLeft_snd, lift_snd]
    exact (ι₀_snd_yonedaEquiv_symm u.edge).trans (congrArg SSet.const u.src_eq)
  have U₁ : ι₁ ≫ K ◁ SSet.yonedaEquiv.symm u.edge ≫ P' =
      lift (𝟙 K) (SSet.const (φ.app _ y)) ≫ P' := by
    rw [← Category.assoc]
    refine congrArg (· ≫ P') (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, whiskerLeft_snd, lift_snd]
    exact (ι₁_snd_yonedaEquiv_symm u.edge).trans (congrArg SSet.const u.tgt_eq)
  have L₀ : ι₀ ≫ lift (𝟙 K) (SSet.const y) ▷ Δ[1] ≫ H =
      lift (𝟙 K) (SSet.const (φ.app _ y)) ≫ P' := by
    rw [ι₀_comp_assoc, H₀, lift_whiskerLeft_assoc, const_comp]
  have L₁ : ι₁ ≫ lift (𝟙 K) (SSet.const y) ▷ Δ[1] ≫ H =
      (lift (𝟙 K) (SSet.const y) ≫ P) ≫ Ψ := by
    rw [ι₁_comp_assoc, H₁, Category.assoc]
  have hU : (K ◁ SSet.yonedaEquiv.symm u.edge ≫ P') ≫ q' = fst _ _ ≫ t := by
    rw [Category.assoc, hP', whiskerLeft_fst_assoc]
  have hL : (lift (𝟙 K) (SSet.const y) ▷ Δ[1] ≫ H) ≫ q' = fst _ _ ≫ t := by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]
  have haΨ : (a ≫ Ψ) ≫ q' = fst _ _ ≫ t := by rw [Category.assoc, hΨ, ha]
  have A₀ : ι₀ ≫ a ≫ Ψ = (lift (𝟙 K) (SSet.const y) ≫ P) ≫ Ψ := by rw [← a₀, Category.assoc]
  have A₁ : ι₁ ≫ a ≫ Ψ = o ≫ Ψ := by rw [← a₁, Category.assoc]
  obtain ⟨c, c₀, c₁, hc, ec, hc'⟩ := exists_comp_over b₀ b₁ U₀ U₁ hb hU
  obtain ⟨d, d₀, d₁, hd, ed, hd'⟩ := exists_comp_over c₀ c₁ L₀ L₁ hc hL
  obtain ⟨θ, θ₀, θ₁, hθ, eθ, hθ'⟩ := exists_comp_over d₀ d₁ A₀ A₁ hd haΨ
  refine ⟨θ, θ₀, θ₁, hθ, fun {Z} _ z κ hz => ?_, fun s => ?_⟩
  · have hUi : IsInvertibleTransformation ((K ◁ SSet.yonedaEquiv.symm u.edge ≫ P') ≫ z) := by
      rw [Category.assoc]
      refine (isInvertibleTransformation_iff_of_equivalent (hz.comp_left _)).2 ?_
      rw [whiskerLeft_fst_assoc]
      exact fun k => isInvertibleEdge_of_edge_eq (f := Edge.id (κ.app _ k))
        (component_fst_comp κ k).symm (isInvertibleEdge_id _)
    refine (isInvertibleTransformation_comp_iff θ₀ θ₁ z).2 fun k => ?_
    rw [eθ, ed, ec]
    simp only [NatTrans.comp_app, Functor.map_comp]
    have i₀ := isIso_homotopyHo_app b₀ b₁ hbi k
    have i₁ := (isInvertibleTransformation_comp_iff U₀ U₁ z).1 hUi k
    have i₂ := isIso_homotopyHo_app L₀ L₁ (hHi.restrict _) k
    have i₃ := isIso_homotopyHo_app A₀ A₁ (hai.image Ψ) k
    infer_instance
  · let κ : (fibre t s : SSet.{w}) ⊗ M ⟶ fibre (fst K M ≫ t) s :=
      fibreTransformation (𝟙 _) (Category.id_comp _) s
    have hκ : κ ≫ (fibre (fst K M ≫ t) s).ι = (fibre t s).ι ▷ M :=
      (fibreTransformation_ι _ _ _).trans (Category.comp_id _)
    have G₀ : ι₀ ≫ κ ▷ Δ[1] ≫ fibreTransformation H hH s =
        (fibre t s : SSet.{w}) ◁ φ ≫ fibreTransformation P' hP' s := by
      rw [← cancel_mono (fibre q' s).ι]
      simp only [Category.assoc, fibreTransformation_ι]
      rw [← comp_whiskerRight_assoc, hκ, ι₀_comp_assoc, H₀, whisker_exchange_assoc]
    have G₁ : ι₁ ≫ κ ▷ Δ[1] ≫ fibreTransformation H hH s =
        fibreTransformation P hP s ≫ fibreMap Ψ hΨ s := by
      rw [← cancel_mono (fibre q' s).ι]
      simp only [Category.assoc, fibreTransformation_ι]
      rw [← comp_whiskerRight_assoc, hκ, ι₁_comp_assoc, H₁, fibreMap, Subcomplex.lift_ι,
        reassoc_of% fibreTransformation_ι P hP s]
    obtain ⟨l, hl⟩ := exists_hoValues_iso hP hP' hΨ G₀ G₁
      ((isInvertibleTransformation_fibreTransformation hH hHi s).restrict κ)
    refine ⟨l, fun v => ?_⟩
    have hA₀ : ι₀ ≫ fibreTransformation (a ≫ Ψ) haΨ s =
        fibreMap (lift (𝟙 K) (SSet.const y) ≫ P) (lift_const_comp hP y) s ≫ fibreMap Ψ hΨ s := by
      rw [ι₀_fibreTransformation haΨ s (by rw [Category.assoc, hΨ, lift_const_comp hP]) A₀,
        ← cancel_mono (fibre q' s).ι]
      simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    -- the composite on the fibre
    rw [hθ' s (g' := fibreMap (lift (𝟙 K) (SSet.const y) ≫ P) (lift_const_comp hP y) s ≫
          fibreMap Ψ hΨ s) (ι₀_fibreTransformation hd s hoq' d₀)
        (ι₁_fibreTransformation_comp hd s _ hΨ d₁)
        hA₀ (ι₁_fibreTransformation_comp haΨ s hoq hΨ A₁),
      hd' s (g' := fibreMap (lift (𝟙 K) (SSet.const (φ.app _ y)) ≫ P') (lift_const_comp hP' _) s)
        (ι₀_fibreTransformation hc s hoq' c₀) (ι₁_fibreTransformation hc s _ c₁)
        (ι₀_fibreTransformation hL s _ L₀) (ι₁_fibreTransformation_comp hL s _ hΨ L₁),
      hc' s (g' := fibreMap (lift (𝟙 K) (SSet.const y') ≫ P') (lift_const_comp hP' _) s)
        (ι₀_fibreTransformation hb s hoq' b₀) (ι₁_fibreTransformation hb s _ b₁)
        (ι₀_fibreTransformation hU s _ U₀) (ι₁_fibreTransformation hU s _ U₁)]
    -- the value of the edge and the comparison
    obtain ⟨u₀, u₁, eU⟩ := homMk_eq_of_edge_eq
      (MapEdge.component _ (ι₀_fibreTransformation hU s (lift_const_comp hP' _) U₀)
        (ι₁_fibreTransformation hU s (lift_const_comp hP' _) U₁) v).toTruncated
      (Truncated.Edge.map (X := (truncation 2).obj ((fibre t s : SSet.{w}) ⊗ M'))
        ((Truncated.Edge.id (X := (truncation 2).obj (fibre t s : SSet.{w})) v).tensor
          u.toTruncated) ((truncation 2).map (fibreTransformation P' hP' s)))
      (Subtype.ext (congrArg (P'.app _) (Prod.ext
        (congrArg (fun a => K.map (Quiver.Hom.op a) v.1) (Subsingleton.elim _ _))
        (SSet.yonedaEquiv.apply_symm_apply u.edge))))
    obtain ⟨v₀, v₁, eL⟩ := homMk_eq_of_edge_eq
      (MapEdge.component _ (ι₀_fibreTransformation hL s (lift_const_comp hP' _) L₀)
        (ι₁_fibreTransformation_comp hL s (lift_const_comp hP y) hΨ L₁) v).toTruncated
      (MapEdge.component _ G₀ G₁ (v, y)).toTruncated rfl
    have w : HomotopyCategory.mk (V := (truncation 2).obj (fibre q s : SSet.{w}))
        ((fibreTransformation P hP s).app (op ⦋0⦌) (v, y)) = HomotopyCategory.mk
          ((fibreMap (lift (𝟙 K) (SSet.const y) ≫ P) (lift_const_comp hP y) s).app (op ⦋0⦌) v) :=
      congrArg HomotopyCategory.mk
        (Subtype.ext (congrArg (P.app _) (Prod.ext rfl (const_app_zero y _).symm)))
    let α := (homotopyHo (fibreTransformation a ha s)
      (ι₀_fibreTransformation ha s (lift_const_comp hP y) a₀)
      (ι₁_fibreTransformation ha s hoq a₁)).app (HomotopyCategory.mk v)
    let β := (homotopyHo (fibreTransformation b hb s) (ι₀_fibreTransformation hb s hoq' b₀)
      (ι₁_fibreTransformation hb s (lift_const_comp hP' _) b₁)).app (HomotopyCategory.mk v)
    have : IsIso α :=
      isIso_homotopyHo_app _ _ (isInvertibleTransformation_fibreTransformation ha hai s) v
    have : IsIso β :=
      isIso_homotopyHo_app _ _ (isInvertibleTransformation_fibreTransformation hb hbi s) v
    refine ⟨(asIso α).symm ≪≫ eqToIso w.symm, asIso β ≪≫ eqToIso u₀, ?_⟩
    rw [hl, Iso.trans_inv, Functor.map_comp]
    refine Eq.trans ?_ ((comp_eqToHom_comp β u₀ _ u₁ v₀ _ v₁ _).trans
      (congrArg (_ ≫ _ ≫ _ ≫ ·) (congrArg (· ≫ (mapHo (fibreMap Ψ hΨ s)).map α)
        (eqToHom_map (mapHo (fibreMap Ψ hΨ s)) w).symm)))
    exact congrArg₂ (fun i j => ((β ≫ i) ≫ j) ≫ (mapHo (fibreMap Ψ hΨ s)).map α) eU eL

end Families

variable {E₁ E₂ R : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
  {y₁ : (fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
  {y₂ : (fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
  (Y₁ : OrbitEmbedding q₁ r col₁ y₁) (Y₂ : OrbitEmbedding q₂ r col₂ y₂)
  {P₁ : newColours r ⊗ (fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) ⟶
    relabelled q₁} (h₁ : ActsWithValues q₁ r col₁ (fst _ _) (snd _ _ ≫ (fibre q₁ _).ι) P₁)
  {P₂ : newColours r ⊗ (fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) ⟶
    relabelled q₂} (h₂ : ActsWithValues q₂ r col₂ (fst _ _) (snd _ _ ≫ (fibre q₂ _).ι) P₂)
  [InnerFibration (pullback.snd q₁ (nerveMap LabelledOperator.relabel))]
  [InnerFibration (pullback.snd q₂ (nerveMap LabelledOperator.relabel))]

/-- **An arrow from one module to the image of another** gives a transformation of orbits, which is
universal at a colour if the values of the arrow are. -/
theorem exists_orbitTransformation_of_edge (hq₁ : IsCoCartesianFibration q₁)
    (hq₂ : IsCoCartesianFibration q₂) (hr : IsCoCartesianFibration r)
    (hcol₁ : col₁ ≫ r = q₁ ≫ nerveMap PlainOperator.colours)
    (hcol₂ : col₂ ≫ r = q₂ ≫ nerveMap PlainOperator.colours)
    (hcc₁ : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge r (col₁.app _ e))
    (hcc₂ : ∀ e, IsCoCartesianEdge q₂ e → IsCoCartesianEdge r (col₂.app _ e))
    (hid₁ : ∀ P : FactorisationOperad.{w}, ∃ F : (fibre q₁ (nerveEquiv.symm
        (PlainOperator.besideModule.obj P)) : SSet.{w}) ⟶
        fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      IsAssociatedFunctor q₁ (nerve.edgeMk (PlainOperator.forgetColours.app P)) F ∧
        IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol₁ _) F))
    (hid₂ : ∀ P : FactorisationOperad.{w}, ∃ F : (fibre q₂ (nerveEquiv.symm
        (PlainOperator.besideModule.obj P)) : SSet.{w}) ⟶
        fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      IsAssociatedFunctor q₂ (nerve.edgeMk (PlainOperator.forgetColours.app P)) F ∧
        IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol₂ _) F))
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (hΦc : AreNaturallyEquivalentOver r (Φ ≫ col₂) col₁)
    (u : Edge y₂ ((fibreMap Φ hΦ _).app _ y₁)) :
    ∃ (θ : newColours r ⊗ Δ[1] ⟶ relabelled q₂) (θ₀ : ι₀ ≫ θ = Y₂.orbit)
      (θ₁ : ι₁ ≫ θ = Y₁.orbit ≫ relabelledMap Φ hΦ)
      (hθ : θ ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _),
      IsInvertibleTransformation (θ ≫ pullback.fst _ _ ≫ col₂) ∧
      ∀ S : LabelledOperator.{w}, ∃ l : hoValues P₁ h₁.comp_eq (nerveEquiv.symm S) ⋙
          mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _) ≅
            (𝟭 _).prod (mapHo (fibreMap Φ hΦ _)) ⋙ hoValues P₂ h₂.comp_eq (nerveEquiv.symm S),
        ∀ (v : (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
            (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌)
          (x : (fibre (pullback.snd q₁ (nerveMap LabelledOperator.relabel))
            (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌),
          IsUniversalAt (Y₁ := Y₁.toColourEmbedding) (Y₂ := Y₂.toColourEmbedding) hΦ θ₀ θ₁ hθ v x ↔
            Function.Bijective fun g : (hoValues P₁ h₁.comp_eq (nerveEquiv.symm S)).obj
                (HomotopyCategory.mk v, HomotopyCategory.mk y₁) ⟶ HomotopyCategory.mk x =>
              (hoValues P₂ h₂.comp_eq (nerveEquiv.symm S)).map
                  (Prod.mkHom (𝟙 _) (HomotopyCategory.homMk u.toTruncated)) ≫
                l.inv.app (HomotopyCategory.mk v, HomotopyCategory.mk y₁) ≫
                  (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).map g := by
  have := hq₁.1
  have := hq₂.1
  have := Y₁.quasicategory_newColours
  have := Y₁.quasicategory_relabelled
  have := Y₂.quasicategory_relabelled
  have := hr.1
  have := quasicategory_of_innerFibration r
  have hι : (newColours r ◁ fibreMap Φ hΦ _) ≫ snd _ _ ≫
      (fibre q₂ (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι =
        (snd (newColours r) _ ≫ (fibre q₁ _).ι) ≫ Φ := by
    rw [whiskerLeft_snd_assoc, Category.assoc]
    exact congrArg (snd _ _ ≫ ·) (Subcomplex.lift_ι _ _)
  have hΛ := (h₂.comp_left (newColours r ◁ fibreMap Φ hΦ _)).equivalent hq₂ hr hcol₂ hcc₂ hid₂
    (h₁.comp_over hr hΦ hc hΦc) (hι ▸ CatTransfer.areNaturallyEquivalentOver_rfl _)
  have hα := (h₁.comp_left (lift (𝟙 _) (SSet.const y₁))).equivalent hq₁ hr hcol₁ hcc₁ hid₁
    (actsWithValues_orbit hq₁ hr Y₁) (CatTransfer.areNaturallyEquivalentOver_rfl _)
  have hβ := (actsWithValues_orbit hq₂ hr Y₂).equivalent hq₂ hr hcol₂ hcc₂ hid₂
    (h₂.comp_left (lift (𝟙 _) (SSet.const y₂))) (CatTransfer.areNaturallyEquivalentOver_rfl _)
  obtain ⟨θ, θ₀, θ₁, hθ, hθc, h⟩ := exists_transformation_of_values h₁.comp_eq h₂.comp_eq
    (relabelledMap_snd hΦ) hΛ u Y₁.orbit_comp Y₂.orbit_comp hα hβ
  refine ⟨θ, θ₀, θ₁, hθ, hθc (h₂.kept hr hcol₂ hcc₂ Y₂.isTransportOf_kept).areNaturallyEquivalent,
    fun S => ?_⟩
  obtain ⟨l, hl⟩ := h (nerveEquiv.symm S)
  refine ⟨l, fun v x => ?_⟩
  obtain ⟨A, B, e⟩ := hl v
  exact bijective_comp_map_iff (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)) A B
    (l := l.inv.app (HomotopyCategory.mk v, HomotopyCategory.mk y₁)) e

end SatakeTheory.CoarseFunctor

end
