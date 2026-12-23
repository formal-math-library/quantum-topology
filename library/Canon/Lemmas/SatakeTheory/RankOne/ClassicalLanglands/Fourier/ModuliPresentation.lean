import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.TorsorCoordinates
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionRepresentable
import Canon.Lemmas.ClassicalLanglands.Fourier.AbelianSetup
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationCoordinates
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Connection.ConnectionUniversal
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Connection.InvariantDifferentialFrame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.UntwistLocal

/-!
# The monomial presentation of the universal family

Let `V` represent the connections on the pullbacks of a rigidified family `M` on `A × B` with
fibres in `Pic⁰`. Over a small affine open `W` of `B` where `M` has commuting derivatives, the
tuple translating them to the universal ones is coordinates on the preimage of `W`, and in them
the universal connection is a derivation of `M` plus the coordinates. So the monomials in the
covariant derivatives of the universal family present it on `(U × W)`, for `U` affine in `A`.

## Main results

* `ClassicalLanglands.exists_cover_isMonomialPresentation`: the presentations.
-/

noncomputable section

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory MonoidalCategory
  CartesianMonoidalCategory MonObj Opposite TopologicalSpace DerivedGeometry Limits

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules

/-- The image of the first projection of a cartesian square is the preimage of the image. -/
theorem range_fst_of_isPullback {P X Y Z : Scheme.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (H : IsPullback p₁ p₂ f g) : Set.range p₁ = f ⁻¹' Set.range g := by
  rw [← H.isoPullback_hom_fst, ← Scheme.Pullback.range_fst f g]
  exact H.isoPullback.hom.surjective.range_comp (pullback.fst f g)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- Near every point of an open an invertible module has a generator on a smaller affine open. -/
theorem IsInvertible.exists_isAffineOpen_isGenerator {X : Scheme.{u}} {M : X.Modules}
    (hM : M.IsInvertible) {D : X.Opens} {x : X} (hx : x ∈ D) :
    ∃ D' : X.Opens, D' ≤ D ∧ x ∈ D' ∧ IsAffineOpen D' ∧ ∃ g : Γ(M, D'), IsGenerator M g := by
  obtain ⟨U, hxU, g, hg⟩ := hM.exists_isGenerator x
  obtain ⟨D', hD', hxD', hle⟩ := exists_isAffineOpen_mem_and_subset (U := D ⊓ U) (x := x) ⟨hx, hxU⟩
  exact ⟨D', fun y hy => (hle hy).1, hxD', hD', M.res (fun y hy => (hle hy).2) g, hg.res _⟩

/-- A function on an open subscheme, pulled back along a map over the inclusion. -/
theorem appLE_top_eq_appLE_topIso {Z Z' S : Scheme.{u}} {O : S.Opens} (G : Z' ⟶ Z) (q : Z ⟶ S)
    (q' : Z' ⟶ O.toScheme) (w : G ≫ q = q' ≫ O.ι) {D : Z.Opens} {D' : Z'.Opens}
    (h : D' ≤ q' ⁻¹ᵁ ⊤) (hD : D' ≤ G ⁻¹ᵁ D) (hO : D ≤ q ⁻¹ᵁ O) (t : Γ(O.toScheme, ⊤)) :
    q'.appLE ⊤ D' h t = G.appLE D D' hD (q.appLE O D hO (O.topIso.hom t)) := by
  have ht : O.topIso.hom ≫ O.ι.appLE O ⊤ (by simp) = 𝟙 _ := by
    simp [Scheme.Opens.topIso, Scheme.Hom.appLE, ← Functor.map_comp]
    exact (congrArg S.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans (S.presheaf.map_id _)
  conv_lhs => rw [← ConcreteCategory.id_apply t, ← ht]
  simp only [← ConcreteCategory.comp_apply, Category.assoc, Scheme.Hom.appLE_comp_appLE, w]

/-- Coordinates of the restriction of a morphism over an affine open give polynomial functions
over that open. -/
theorem bijective_eval₂Hom_of_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) {W : Y.Opens}
    (hW : IsAffineOpen W) {n : ℕ} (δ : Fin n → Γ((f ⁻¹ᵁ W).toScheme, ⊤))
    (h : IsCoordinates (f ∣_ W) δ) :
    Function.Bijective (MvPolynomial.eval₂Hom (f.app W).hom
      fun i => (f ⁻¹ᵁ W).topIso.hom (δ i)) := by
  have : IsAffine W.toScheme := hW
  have hr : W.topIso.inv ≫ (f ∣_ W).appTop ≫ (f ⁻¹ᵁ W).topIso.hom = f.app W := by
    rw [morphismRestrict_appTop]
    simp [Scheme.Opens.topIso, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map,
      Scheme.Hom.map_appLE]
  have key : (MvPolynomial.eval₂Hom (f.app W).hom fun i => (f ⁻¹ᵁ W).topIso.hom (δ i)) =
      ((f ⁻¹ᵁ W).topIso.hom.hom.comp (MvPolynomial.eval₂Hom ((f ∣_ W).app ⊤).hom fun i =>
          ((f ⁻¹ᵁ W).toScheme.presheaf.map (homOfLE (le_top : (f ∣_ W) ⁻¹ᵁ ⊤ ≤ ⊤)).op).hom
            (δ i))).comp
        (MvPolynomial.mapEquiv _ W.topIso.symm.commRingCatIsoToRingEquiv).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C,
        MvPolynomial.eval₂Hom_C]
      exact (ConcreteCategory.congr_hom hr r).symm
    · simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X,
        MvPolynomial.eval₂Hom_X']
      refine congrArg (f ⁻¹ᵁ W).topIso.hom.hom ?_
      rw [show (homOfLE (le_top : (f ∣_ W) ⁻¹ᵁ ⊤ ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id]
      rfl
  rw [key]
  exact ((ConcreteCategory.bijective_of_isIso (f ⁻¹ᵁ W).topIso.hom).comp
    (h ⊤ (isAffineOpen_top _))).comp (RingEquiv.bijective _)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] [IsCommMonObj A] (F : InvariantFrame A) {M : (A ⊗ B).left.Modules}
  (hM : Scheme.Modules.IsInvertible M) {V : Over B.left}
  (e : (connectionFunctor F hM).RepresentableBy V)

include e in
/-- Over an affine open with commuting derivatives, the base has coordinates in which the
universal derivatives are pulled back ones plus the coordinates. -/
theorem exists_coordinates_universalDerivatives {W : B.left.Opens} (hW : IsAffineOpen W)
    (a : FrameDerivative F
      ((Scheme.Modules.pullback (A ◁ point (Over.mk W.ι)).left).obj M)) :
    ∃ ξ : Fin F.rank → Γ(V.left, V.hom ⁻¹ᵁ W),
      Function.Bijective (MvPolynomial.eval₂Hom (V.hom.app W).hom ξ) ∧
      ∀ (i : Fin F.rank) (U : (A ⊗ B).left.Opens) (s : Γ(M, U)),
        Scheme.Modules.IsGenerator M s → U ≤ (snd A B).left ⁻¹ᵁ W →
          ∀ (hO : (A ◁ point V).left ⁻¹ᵁ U ≤
          (snd A ((Over.map B.hom).obj V)).left ⁻¹ᵁ (V.hom ⁻¹ᵁ W))
        (c : Γ((A ⊗ (Over.map B.hom).obj V).left, (A ◁ point V).left ⁻¹ᵁ U)),
        (e.homEquiv (𝟙 V)).op i _
            (Scheme.Modules.pullbackSectionHom (A ◁ point V).left M
              (le_refl ((A ◁ point V).left ⁻¹ᵁ U)) s) =
          c • Scheme.Modules.pullbackSectionHom (A ◁ point V).left M
              (le_refl ((A ◁ point V).left ⁻¹ᵁ U)) s →
        ∃ b : Γ((A ⊗ B).left, U), c = (A ◁ point V).left.app U b +
          pullSection (snd A ((Over.map B.hom).obj V)) hO (ξ i) := by
  let act : ∀ Y : Over B.left, (ULift.{u} (Fin F.rank) → Γ(Y.left, ⊤)) →
      (connectionFunctor F hM).obj (op Y) → (connectionFunctor F hM).obj (op Y) :=
    fun Y v b => FrameDerivative.translate b fun i => v ⟨i⟩
  have H : IsPullback (V.hom ⁻¹ᵁ W).ι (V.hom ∣_ W) V.hom (Over.mk W.ι).hom :=
    (isPullback_morphismRestrict V.hom W).flip
  obtain ⟨δ, hδ, hiso⟩ := RepresentableLocal.exists_coordinates_of_section
    (ULift.{u} (Fin F.rank)) e act
    (fun {Y Z} g v b => restrictDerivatives_eq F hM g
      ((isPullbackDerivative_restrictDerivatives F hM g b).translate hM fun i => v ⟨i⟩))
    (fun Y b => (FrameDerivative.bijective_translate (hM.pullback _) b).comp
      ((Equiv.ulift.arrowCongr (Equiv.refl _)).bijective)) (Over.mk W.ι) a H
  refine ⟨fun i => (V.hom ⁻¹ᵁ W).topIso.hom (δ ⟨i⟩),
    Scheme.Modules.bijective_eval₂Hom_of_morphismRestrict V.hom hW _
      (@Scheme.Modules.isCoordinates_of_isIso_homOfVector _ _ (V.hom ∣_ W) _ (fun i => δ ⟨i⟩)
        hiso), fun i U s hs hU hO c hc => ?_⟩
  let Y : Over B.left := Over.mk ((V.hom ∣_ W) ≫ W.ι)
  let g₁ : Y ⟶ V := Over.homMk (V.hom ⁻¹ᵁ W).ι H.w
  let g₂ : Y ⟶ Over.mk W.ι := Over.homMk (V.hom ∣_ W) rfl
  have h₁ : e.homEquiv g₁ = restrictDerivatives F hM g₁ (e.homEquiv (𝟙 V)) := e.homEquiv_eq g₁
  let f₁ := (Over.map B.hom).map g₁
  let f₂ := (Over.map B.hom).map g₂
  let s₀ := Scheme.Modules.pullbackSectionHom (A ◁ point (Over.mk W.ι)).left M
    (le_refl ((A ◁ point (Over.mk W.ι)).left ⁻¹ᵁ U)) s
  obtain ⟨c₀, hc₀⟩ := exists_eq_smul_pulledSection hM a i hs
  have e₁ := isPullbackDerivative_restrictDerivatives F hM g₁ (e.homEquiv (𝟙 V)) i U s hs c hc
  have e₂ := isPullbackDerivative_restrictDerivatives F hM g₂ a i U s hs c₀ hc₀
  have hleY₁ := preimage_le_preimage_whiskerLeft (A := A) (map_comp_point g₁) U
  have hleY₂ := preimage_le_preimage_whiskerLeft (A := A) (map_comp_point g₂) U
  have hrel : (A ◁ f₁).left.appLE _ _ hleY₁ c = (A ◁ f₂).left.appLE _ _ hleY₂ c₀ +
      pullGlobal ((A ◁ point Y).left ⁻¹ᵁ U) (δ ⟨i⟩) := by
    refine (isGenerator_pulledSection hM (point Y) hs _ le_rfl).1 ?_
    simp only [Scheme.Modules.res_self]
    rw [add_smul]
    refine e₁.symm.trans ?_
    refine (congrArg (fun d : FrameDerivative F _ => d.op i _ (Scheme.Modules.pullbackSectionHom
      (A ◁ point Y).left M (le_refl ((A ◁ point Y).left ⁻¹ᵁ U)) s)) (h₁.symm.trans hδ.symm)).trans
      ?_
    change (FrameDerivative.translate (restrictDerivatives F hM g₂ a) fun i => δ ⟨i⟩).op i _ _ = _
    rw [FrameDerivative.translate_apply, e₂]
  -- the coefficient over `W` comes from `A × B`
  let G₀ := (A ◁ point (Over.mk W.ι)).left
  have H₀ := ClassicalLanglands.isPullback_whiskerLeft_left (A := A) (point (Over.mk W.ι))
  have : IsOpenImmersion G₀ := MorphismProperty.of_isPullback H₀.flip
    (inferInstanceAs (IsOpenImmersion W.ι))
  have hU₀ : U ≤ G₀.opensRange := fun x hx => by
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, Scheme.Modules.range_fst_of_isPullback H₀]
    exact Scheme.Opens.range_ι W ▸ hU hx
  have := G₀.isIso_app U hU₀
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (G₀.app U)).2 c₀
  refine ⟨b, ?_⟩
  -- the inclusion of the part over `W` restricts injectively
  let G₁ := (A ◁ f₁).left
  have H₁ := ClassicalLanglands.isPullback_whiskerLeft_left (A := A) f₁
  have : IsOpenImmersion G₁ := MorphismProperty.of_isPullback H₁.flip
    (inferInstanceAs (IsOpenImmersion (V.hom ⁻¹ᵁ W).ι))
  have hU₁ : (A ◁ point V).left ⁻¹ᵁ U ≤ G₁.opensRange := fun x hx => by
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, Scheme.Modules.range_fst_of_isPullback H₁]
    exact Scheme.Opens.range_ι (V.hom ⁻¹ᵁ W) ▸ hO hx
  have := G₁.isIso_app _ hU₁
  have hinj : ∀ x y, G₁.appLE _ _ hleY₁ x = G₁.appLE _ _ hleY₁ y → x = y := by
    have key : ∀ (D : (A ⊗ (Over.map B.hom).obj Y).left.Opens)
        (h : D ≤ G₁ ⁻¹ᵁ ((A ◁ point V).left ⁻¹ᵁ U)),
        G₁ ⁻¹ᵁ ((A ◁ point V).left ⁻¹ᵁ U) = D →
          Function.Injective (G₁.appLE ((A ◁ point V).left ⁻¹ᵁ U) D h) := by
      rintro D h rfl
      rw [Scheme.Hom.appLE_eq_app]
      exact (ConcreteCategory.bijective_of_isIso (G₁.app _)).1
    refine fun x y h => key _ hleY₁ ?_ h
    rw [← Scheme.Hom.comp_preimage, whiskerLeft_comp_left (map_comp_point g₁)]
  refine hinj _ _ (hrel.trans ?_)
  rw [map_add, ← hb]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [G₀, G₁, f₁, f₂, whiskerLeft_comp_left (map_comp_point g₁),
      whiskerLeft_comp_left (map_comp_point g₂)]
  · exact Scheme.Modules.appLE_top_eq_appLE_topIso G₁ _ _ H₁.w _ hleY₁ hO _

omit [IsAlgClosed k] [IsAbelianVariety A] in
/-- Derivatives with coefficient a pulled back function plus `ξ` on a pulled back generator take
pulled back sections to pulled back sections plus `ξ` times them. -/
theorem exists_frameAct_eq_add_smul {T : Over (Spec (CommRingCat.of k))} {y : T ⟶ B}
    {P : ConnectionLineBundle A T} (φ₀ : (Scheme.Modules.pullback (A ◁ y).left).obj M ≅ P.obj)
    {D : (A ⊗ B).left.Opens} {g : Γ(M, D)} (hg : Scheme.Modules.IsGenerator M g) {i : Fin F.rank}
    (b : Γ((A ⊗ B).left, D)) {O : T.left.Opens}
    (hO : (A ◁ y).left ⁻¹ᵁ D ≤ (snd A T).left ⁻¹ᵁ O) (ξ : Γ(T.left, O))
    (hc : ((FrameDerivative.ofConnection (F := F) P.connection).congrIso φ₀).op i _
        (Scheme.Modules.pullbackSectionHom (A ◁ y).left M (le_refl ((A ◁ y).left ⁻¹ᵁ D)) g) =
      ((A ◁ y).left.app D b + pullSection (snd A T) hO ξ) •
        Scheme.Modules.pullbackSectionHom (A ◁ y).left M (le_refl ((A ◁ y).left ⁻¹ᵁ D)) g)
    (t : Γ(M, D)) :
    ∃ t' : Γ(M, D), F.frameAct P.connection i ((A ◁ y).left ⁻¹ᵁ D)
        ((((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ y).left).homEquiv _ _ φ₀.hom).app
          D).hom t) =
      (show Γ(P.obj, (A ◁ y).left ⁻¹ᵁ D) from
        (((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ y).left).homEquiv _ _ φ₀.hom).app
          D).hom t') +
      pullSection (snd A T) hO ξ • (show Γ(P.obj, (A ◁ y).left ⁻¹ᵁ D) from
        (((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ y).left).homEquiv _ _ φ₀.hom).app
          D).hom t) := by
  obtain ⟨r, hr⟩ := (hg D le_rfl).2 t
  simp only [Scheme.Modules.res_self] at hr
  subst hr
  let G := (A ◁ y).left
  let a := (FrameDerivative.ofConnection (F := F) P.connection).congrIso φ₀
  let z := Scheme.Modules.pullbackSectionHom G M (le_refl (G ⁻¹ᵁ D))
  let σ := pullSection (snd A T) hO ξ
  let φ : Γ((Scheme.Modules.pullback G).obj M, G ⁻¹ᵁ D) →+ Γ(P.obj, G ⁻¹ᵁ D) :=
    (φ₀.hom.app (G ⁻¹ᵁ D)).hom
  have hι : ∀ u : Γ(M, D), (show Γ(P.obj, G ⁻¹ᵁ D) from
      (((Scheme.Modules.pullbackPushforwardAdjunction G).homEquiv _ _ φ₀.hom).app D).hom u) =
      φ (z u) := fun u => Scheme.Modules.pushApp_homEquiv G φ₀.hom u
  have hzs : ∀ (r : Γ((A ⊗ B).left, D)) (u : Γ(M, D)), z (r • u) = G.app D r • z u := fun r u => by
    refine (Scheme.Modules.pullbackSection_smul M le_rfl r u).trans ?_
    rw [Scheme.Hom.appLE_eq_app]
  have hact : ∀ w, F.frameAct P.connection i (G ⁻¹ᵁ D) (φ w) = φ (a.op i (G ⁻¹ᵁ D) w) := fun w =>
    (FrameDerivative.app_congrIso_op φ₀ (FrameDerivative.ofConnection (F := F) P.connection) i
      (G ⁻¹ᵁ D) w).symm
  have hD₀ : globalDerivation (F.lift T i) (G ⁻¹ᵁ D) (G.app D r) =
      G.app D (globalDerivation (F.lift B i) D r) :=
    (F.isLiftedField_lift B i).app_whiskerLeft (F.isLiftedField_lift T i) y D r
  refine ⟨globalDerivation (F.lift B i) D r • g + (r * b) • g, ?_⟩
  refine (congrArg (F.frameAct P.connection i (G ⁻¹ᵁ D)) (hι (r • g))).trans ?_
  rw [hι (r • g), hι (globalDerivation (F.lift B i) D r • g + (r * b) • g), hact]
  refine Eq.trans ?_ (congrArg (φ _ + ·) (Scheme.Modules.Hom.app_smul φ₀.hom σ (z (r • g))))
  refine (congrArg φ ?_).trans (map_add φ _ _)
  rw [map_add, hzs, hzs, hzs, (a.isDerivativeAlong i).smul, hD₀, hc, map_mul, add_smul, smul_add,
    smul_smul, smul_smul, smul_smul, mul_comm σ, add_assoc]

include e in
/-- Over an affine open with commuting derivatives, the base has coordinates in which the
universal connection takes sections of the family to sections plus the coordinates times them. -/
theorem exists_coordinates_frameAct {W : B.left.Opens} (hW : IsAffineOpen W)
    (a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ point (Over.mk W.ι)).left).obj M))
    {P : ConnectionLineBundle A ((Over.map B.hom).obj V)}
    (φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj M ≅ P.obj)
    (hφ₀ : (FrameDerivative.ofConnection (F := F) P.connection).congrIso φ₀ = e.homEquiv (𝟙 V)) :
    ∃ ξ : Fin F.rank → Γ(V.left, V.hom ⁻¹ᵁ W),
      Function.Bijective (MvPolynomial.eval₂Hom (V.hom.app W).hom ξ) ∧
      ∀ (D : (A ⊗ B).left.Opens), D ≤ (snd A B).left ⁻¹ᵁ W → ∀ (g : Γ(M, D)),
        Scheme.Modules.IsGenerator M g → ∀ (hO : (A ◁ point V).left ⁻¹ᵁ D ≤
          (snd A ((Over.map B.hom).obj V)).left ⁻¹ᵁ (V.hom ⁻¹ᵁ W)) (i : Fin F.rank) (t : Γ(M, D)),
        ∃ t' : Γ(M, D), F.frameAct P.connection i ((A ◁ point V).left ⁻¹ᵁ D)
            ((((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ point V).left).homEquiv _ _
              φ₀.hom).app D).hom t) =
          (show Γ(P.obj, (A ◁ point V).left ⁻¹ᵁ D) from
            (((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ point V).left).homEquiv _ _
              φ₀.hom).app D).hom t') +
          pullSection (snd A ((Over.map B.hom).obj V)) hO (ξ i) •
            (show Γ(P.obj, (A ◁ point V).left ⁻¹ᵁ D) from
              (((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ point V).left).homEquiv _ _
                φ₀.hom).app D).hom t) := by
  obtain ⟨ξ, hξ, hcoef⟩ := exists_coordinates_universalDerivatives F hM e hW a
  refine ⟨ξ, hξ, fun D hD g hg hO i t => ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_pulledSection (y := point V) hM
    ((FrameDerivative.ofConnection (F := F) P.connection).congrIso φ₀) i hg
  obtain ⟨b, rfl⟩ := hcoef i D g hg hD hO c (by rw [← hφ₀]; exact hc)
  exact exists_frameAct_eq_add_smul F φ₀ hg b hO (ξ i) hc t

variable [IsAffineHom (point V).left]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include e in
/-- Over an affine open `W` with commuting derivatives the monomials in the covariant derivatives
present the universal family on every affine open of `A × W` in a frame. -/
theorem isMonomialPresentation_universal {W : B.left.Opens} (hW : IsAffineOpen W)
    (a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ point (Over.mk W.ι)).left).obj M))
    {P : ConnectionLineBundle A ((Over.map B.hom).obj V)}
    (φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj M ≅ P.obj)
    (hφ₀ : (FrameDerivative.ofConnection (F := F) P.connection).congrIso φ₀ = e.homEquiv (𝟙 V))
    (C : ConnectionAlong (A ◁ point V ≫ fst A B) (snd A ((Over.map B.hom).obj V)) P.obj)
    (hC : ∀ (i : Fin F.rank) (D : (A ⊗ (Over.map B.hom).obj V).left.Opens)
      (h : D ≤ (A ◁ point V ≫ fst A B).left ⁻¹ᵁ ⊤) (s : Γ(P.obj, D)),
      C.act h (F.field i) s = F.frameAct P.connection i D s)
    {U' : A.left.Opens} (Φ : DifferentialFrame Γ(A.left, U') (differentialOperatorsOn A U') F.rank)
    (hΦ : ∀ r, Φ.coeff r = mulOn A U' r)
    (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F.field j)).1)
    {D : (A ⊗ B).left.Opens} (hD : IsAffineOpen D) (hDU : D ≤ (fst A B).left ⁻¹ᵁ U')
    (hDW : D ≤ (snd A B).left ⁻¹ᵁ W) :
    ConnectionAlong.IsMonomialPresentation (fst A B) (A ◁ point V)
      ((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ point V).left).homEquiv _ _ φ₀.hom)
      hDU Φ hΦ F.field hv C := by
  have H := ClassicalLanglands.isPullback_whiskerLeft_left (A := A) (point V)
  obtain ⟨ξ, hξ, hact⟩ := exists_coordinates_frameAct F hM e hW a φ₀ hφ₀
  let G := (A ◁ point V).left
  let ι₀ := (Scheme.Modules.pullbackPushforwardAdjunction G).homEquiv _ _ φ₀.hom
  have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction G).homEquiv _ _).symm ι₀) := by
    rw [Equiv.symm_apply_apply]
    infer_instance
  have := hM.isQuasicoherent
  have hsq : (A ◁ point V).left ≫ (snd A B).left =
      (snd A ((Over.map B.hom).obj V)).left ≫ (point V).left := H.w
  have hO : ∀ {E : (A ⊗ B).left.Opens}, E ≤ (snd A B).left ⁻¹ᵁ W →
      G ⁻¹ᵁ E ≤ (snd A ((Over.map B.hom).obj V)).left ⁻¹ᵁ ((point V).left ⁻¹ᵁ W) := fun {E} hE =>
    (G.preimage_mono hE).trans (le_of_eq (congrArg (· ⁻¹ᵁ W) hsq))
  refine ConnectionAlong.isMonomialPresentation_of_local (fst A B) (A ◁ point V) _ H hDU Φ hΦ
    F.field hv C hD hW hDW ξ hξ (hO hDW) fun x hx => ?_
  obtain ⟨D', hD'D, hxD', hD', g, hg⟩ := hM.exists_isAffineOpen_isGenerator hx
  refine ⟨D', hD'D, hxD', hD', fun i t => ?_⟩
  have hD'W : D' ≤ (snd A B).left ⁻¹ᵁ W := hD'D.trans hDW
  obtain ⟨t', ht'⟩ := hact D' hD'W g hg (hO hD'W) i t
  exact ⟨t', (C.act_restrict le_top _ _ _).trans ((hC i _ _ _).trans ht')⟩

variable [CharZero k] [AlgebraicGeometry.IsReduced B.left] [LocallyOfFiniteType B.hom]
    [Smooth A.hom]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include e in
/-- **The monomial presentations of the universal family**: `B` is covered by opens over whose
affine opens the monomials in the covariant derivatives present the universal family on the
products with the intersections of an affine cover of `A`. -/
theorem exists_cover_isMonomialPresentation
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A B).left).obj M ≅
      SheafOfModules.unit B.left.ringCatSheaf))
    (hpic : HasPicZeroFibres M) {P : ConnectionLineBundle A ((Over.map B.hom).obj V)}
    (φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj M ≅ P.obj)
    (hφ₀ : (FrameDerivative.ofConnection (F := F) P.connection).congrIso φ₀ = e.homEquiv (𝟙 V))
    (C : ConnectionAlong (A ◁ point V ≫ fst A B) (snd A ((Over.map B.hom).obj V)) P.obj)
    (hC : ∀ (i : Fin F.rank) (D : (A ⊗ (Over.map B.hom).obj V).left.Opens)
      (h : D ≤ (A ◁ point V ≫ fst A B).left ⁻¹ᵁ ⊤) (s : Γ(P.obj, D)),
      C.act h (F.field i) s = F.frameAct P.connection i D s)
    {κ : Type} (U : κ → A.left.Opens) (hU : ∀ i, IsAffineOpen (U i)) :
    ∃ O : B.left → B.left.Opens, ⨆ b, O b = ⊤ ∧
      ∀ W : B.left.Opens, IsAffineOpen W → (∃ b, W ≤ O b) → ∀ s : Finset κ, s.Nonempty →
        ∃ (U' : A.left.Opens)
          (h : (s.inf fun i => (fst A B).left ⁻¹ᵁ U i) ⊓ (snd A B).left ⁻¹ᵁ W ≤
            (fst A B).left ⁻¹ᵁ U')
          (Φ : DifferentialFrame Γ(A.left, U') (differentialOperatorsOn A U') F.rank)
          (hΦ : ∀ r, Φ.coeff r = mulOn A U' r)
          (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F.field j)).1),
          IsAffineOpen U' ∧
            IsAffineOpen ((s.inf fun i => (fst A B).left ⁻¹ᵁ U i) ⊓ (snd A B).left ⁻¹ᵁ W) ∧
            IsAffineOpen ((A ◁ point V).left ⁻¹ᵁ
              ((s.inf fun i => (fst A B).left ⁻¹ᵁ U i) ⊓ (snd A B).left ⁻¹ᵁ W)) ∧
            ConnectionAlong.IsMonomialPresentation (fst A B) (A ◁ point V)
              ((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ point V).left).homEquiv _ _
                φ₀.hom) h Φ hΦ F.field hv C := by
  choose O hOaff hbO hsec using exists_commuting_derivatives_chart F
    (isUnit_iff_ne_zero.2 two_ne_zero) hM hzero hpic
  refine ⟨O, top_le_iff.1 fun b _ => Opens.mem_iSup.2 ⟨b, hbO b⟩, fun W hW ⟨b, hWO⟩ κs hs => ?_⟩
  have : A.left.IsSeparated := ⟨by rw [← terminal.comp_from A.hom]; infer_instance⟩
  let U' := κs.inf U
  have hU' : IsAffineOpen U' := Scheme.Modules.isAffineOpen_finsetInf hU hs
  obtain ⟨Φ, hΦ, hv⟩ := F.exists_differentialFrame hU'
  let D := (κs.inf fun i => (fst A B).left ⁻¹ᵁ U i) ⊓ (snd A B).left ⁻¹ᵁ W
  have heq : D = (fst A B).left ⁻¹ᵁ U' ⊓ (snd A B).left ⁻¹ᵁ W :=
    congrArg (· ⊓ _) (Scheme.Modules.preimage_finsetInf (U := U) _ κs).symm
  have hD : IsAffineOpen D := heq ▸ isAffineOpen_preimage_fst_inf_preimage_snd hU' hW
  have hDU : D ≤ (fst A B).left ⁻¹ᵁ U' := heq.trans_le inf_le_left
  have H := ClassicalLanglands.isPullback_whiskerLeft_left (A := A) (point V)
  have : IsAffineHom (A ◁ point V).left :=
    MorphismProperty.of_isPullback H.flip ‹IsAffineHom (point V).left›
  refine ⟨U', hDU, Φ, hΦ, hv, hU', hD, hD.preimage _, ?_⟩
  obtain ⟨a, ha, hcomm⟩ := hsec b (point (Over.mk W.ι)) fun x => hWO x.2
  exact isMonomialPresentation_universal F hM e hW ⟨a, ha, hcomm⟩ φ₀ hφ₀ C hC Φ hΦ hv hD hDU
    inf_le_right

end SatakeTheory.RankOne.ClassicalLanglands

end
