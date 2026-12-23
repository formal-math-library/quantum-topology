import Canon.Lemmas.LanglandsSatake.Fibre.GysinProducts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.ClosedPushNatural
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ExternalProjection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericGysin
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GysinExternalDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairClassesKunneth

/-!
# Moved classes at a generic fibre are products

Let `s : E ⟶ T₁` and `ι : T₀ ⟶ T` be closed immersions and `h : E × Y ⟶ T₀` lie over
`π : T₁ × Y ⟶ T`, a projection from the product with an affine variety.  If inverse images along
`h` of the classes `K (x ⊗ y)` are products of `f x` and `g y`, then a Gysin class of `ι` moved by
a family by codimension is the product of the Gysin classes of `f` along `s` and of `g`, read from
`K⁻¹` of the class followed by one endomorphism for each parity of the degree.

## Main results

* `LanglandsSatake.exists_gradedMap_gysin_comp_eq_lift_productClasses`
-/

noncomputable section

universe u v v'

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison CategoryTheory.Abelian

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_prodVariety quasiCompact_prodVariety

section Abstract

universe t w v₁ v₁' v₂ v₀ v₃ v₄ v₅ u₁ u₁' u₂ u₀ u₃ u₄ u₅

variable {k : Type t} [Field k] {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D]
  [HasExt.{w} D] {D₀ : Type u₄} [Category.{v₄} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  (j' : D₀ ⥤ D) [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
  {A : D} {P Q : D₀} {Γ : ∀ c, Ext.{w} A (j'.obj P) c} (u₀ : P ⟶ Q)

omit [Linear k D] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀] [j'.Additive]
  [PreservesFiniteLimits j'] [PreservesFiniteColimits j'] in
/-- A natural endomorphism passes a map after a family. -/
theorem gradedPost_gradedPost_map_eq {p : P ⟶ P} {p' : Q ⟶ Q} (h : u₀ ≫ p' = p ≫ u₀) :
    gradedPost (gradedPost Γ (j'.map u₀)) (j'.map p') =
      gradedPost (gradedPost Γ (j'.map p)) (j'.map u₀) := by
  rw [gradedPost_gradedPost, gradedPost_gradedPost, ← j'.map_comp, ← j'.map_comp, h]

omit [Linear k D] [Linear k D₀] in
/-- A family stays onto after an isomorphism. -/
theorem exists_gradedComp_gradedPost_map_eq [IsIso u₀]
    (hΓ : ∀ x : ∀ n, Ext.{w} A (j'.obj P) n, ∃ w, gradedComp Γ (LanglandsSatake.gradedMap j' w) = x)
    (x : ∀ n, Ext.{w} A (j'.obj Q) n) :
    ∃ w, gradedComp (gradedPost Γ (j'.map u₀)) (LanglandsSatake.gradedMap j' w) = x := by
  obtain ⟨w, hw⟩ := hΓ (gradedPost x (inv (j'.map u₀)))
  refine ⟨gradedPre (inv u₀) (gradedPost w u₀), ?_⟩
  rw [gradedPost_gradedComp, ← gradedMap_gradedPre, gradedPre_gradedPre, IsIso.hom_inv_id,
    gradedPre_id, gradedMap_gradedPost, gradedComp_gradedPost, hw, gradedPost_gradedPost,
    IsIso.inv_hom_id, gradedPost_id]

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [HasExt.{w} C₁]
  {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀] [HasExt.{w} C₁₀]
  [EnoughInjectives C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂]
  [HasExt.{w} C₂] [EnoughInjectives C₂]
  {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [Linear k C₀] [HasExt.{w} C₀]
  (j : C₁₀ ⥤ C₁) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B₀ : C₁₀ ⥤ C₂ ⥤ D₀) [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  (H : C₀ ⥤ D₀) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {X : C₁} {O₀ M : C₁₀} {Y Y' : C₂} {O N : C₀} (γ : ∀ c, Ext.{w} X (j.obj O₀) c)
  (ν : B₀.flip.obj Y ⋙ j' ⟶ j ⋙ B.flip.obj Y) [IsIso (ν.app O₀)]
  (μ : B₀.obj M ⋙ j' ⟶ B.obj (j.obj M)) (hμ : μ.app Y = ν.app M) [IsIso (μ.app Y')]
  {X' : C₁} (eX : X' ⟶ j.obj M) [IsIso eX]
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA →ₗ[k] ∀ n, Ext.{w} O₀ M n) (g : HB →ₗ[k] ∀ n, Ext.{w} Y Y' n)
  (source : HA →ₗ[k] ∀ n, Ext.{w} X X' n)
  (hsource : ∀ a, source a = gradedPost (gradedComp γ (LanglandsSatake.gradedMap j (f a))) (inv eX))
  (Kmap : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{w} O N n) (v₀ : (B₀.obj O₀).obj Y ⟶ H.obj O)
  (e : H.obj N ⟶ (B₀.obj M).obj Y') [IsIso e]
  (hKmap : ∀ x y, gradedPre v₀ (gradedPost (LanglandsSatake.gradedMap H (Kmap (x ⊗ₜ y))) e) =
    productClasses k B₀ O₀ M Y Y' (f x) (g y))

include hμ hsource hKmap in
/-- A family that becomes, in the direct image, the Gysin class of the inverse image of `z` is the
product read from `Kmap⁻¹ z`. -/
theorem eq_lift_productClasses_of_gradedPost_eq {W : D}
    {L : ∀ i, Ext.{w} ((B.obj X).obj Y) W i} (a : W ⟶ (B.obj X').obj Y') (z : ∀ n, Ext.{w} O N n)
    (h : gradedPost (gradedPost L a) (inv (j'.map e ≫ μ.app Y' ≫ (B.map (inv eX)).app Y')) =
      gradedComp (gradedPost (gradedPost (LanglandsSatake.gradedMap (B.flip.obj Y) γ)
          (inv (ν.app O₀)))
        (j'.map v₀)) (LanglandsSatake.gradedMap j' (LanglandsSatake.gradedMap H z))) :
    gradedPost L a = TensorProduct.lift ((productClasses k B X X' Y Y').compl₂ g)
      (source.rTensor HB (Kmap.symm z)) := by
  have hK : ∀ τ, gradedPre v₀ (gradedPost (LanglandsSatake.gradedMap H (Kmap τ)) e) =
      TensorProduct.lift ((productClasses k B₀ O₀ M Y Y').compl₂ g) (f.rTensor HB τ) := fun τ => by
    induction τ using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact funext fun n => by simp [gradedPre, gradedPost, LanglandsSatake.gradedMap]
    | tmul x y => simpa using hKmap x y
    | add a b ha hb =>
      simp only [map_add, gradedMap_add, ← ha, ← hb]
      exact funext fun n => by simp [gradedPre, gradedPost]
  rw [← gradedPost_gysin_lift_productClasses j j' B B₀ γ ν μ hμ eX f g source hsource, ← hK,
    LinearEquiv.apply_symm_apply]
  have hz := congrArg (gradedPost · (j'.map e ≫ μ.app Y' ≫ (B.map (inv eX)).app Y')) h
  rw [gradedPost_gradedPost (gradedPost L a), IsIso.inv_hom_id, gradedPost_id,
    gradedPost_gradedComp, ← gradedMap_gradedPre] at hz
  rw [hz, ← gradedPre_gradedPost, gradedMap_gradedPost]
  simp only [gradedComp_gradedPost, gradedPost_gradedPost]

variable {C' : Type u₅} [Category.{v₅} C'] [Abelian C'] [HasExt.{w} C'] [EnoughInjectives C₀]
  [EnoughInjectives D] [EnoughInjectives D₀]
  {I : C₀ ⥤ C'} [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  {F : C' ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {q₁ : ℤ → ℕ → (𝟭 C₁ ⟶ 𝟭 C₁)} {q₁₀ : ℤ → ℕ → (𝟭 C₁₀ ⟶ 𝟭 C₁₀)} {q₂ : ℤ → ℕ → (𝟭 C₂ ⟶ 𝟭 C₂)}
  {q : ℤ → ℕ → (𝟭 D ⟶ 𝟭 D)} {r : ℤ → ℕ → (𝟭 D₀ ⟶ 𝟭 D₀)} {q₀ : ℤ → ℕ → (𝟭 C₀ ⟶ 𝟭 C₀)}

include hsource hKmap in
/-- **Moved classes at a generic fibre are products**, after one endomorphism for each parity of
the degree, for categories with decompositions by dimension. -/
theorem exists_moved_eq_lift_productClasses [IsIso v₀]
    (p : ObjectProperty C₁₀) (p' : ObjectProperty C₂)
    (hexists : ∃ ν : B₀.flip.obj Y ⋙ j' ⟶ j ⋙ B.flip.obj Y, ∀ L, p L → IsIso (ν.app L) ∧
      ∃ μ : B₀.obj L ⋙ j' ⟶ B.obj (j.obj L), μ.app Y = ν.app L ∧ ∀ Z, p' Z → IsIso (μ.app Z))
    (hO₀ : p O₀) (hM : p M) (hY' : p' Y')
    (hγ : ∀ a : ∀ n, Ext.{w} X (j.obj O₀) n, ∃ x, gradedComp γ (LanglandsSatake.gradedMap j x) = a)
    (hsurj : Function.Surjective (TensorProduct.lift (productClasses k B X (j.obj O₀) Y Y)))
    -- the parts of the product
    (hB : IsProductParts B q₁ q₂ q) (hB₀ : IsProductParts B₀ q₁₀ q₂ r) (hq₂ : IsDegreeParts q₂)
    (hr : IsDegreeParts r) (hq : IsDegreeParts q) (hS : HasFiniteParts q₁₀ O₀)
    (hS₂ : HasFiniteParts q₂ Y) {P : ℕ → (O₀ ⟶ O₀)}
    (hP : ∀ m : ℕ, (q₁₀ (-(m : ℤ)) 0).app O₀ = P m)
    (hγP : ∀ m : ℕ, HasDegree q₁ (-(m : ℤ)) (gradedPost γ (j.map (P m))))
    -- the parts of the target
    (hq₀ : IsDegreeParts q₀) (hS₀ : HasFiniteParts q₀ O) {P₀ : ℕ → (O ⟶ O)}
    (hP₀ : ∀ m : ℕ, (q₀ (-(m : ℤ)) 0).app O = P₀ m) {d : ℕ}
    (hH : ∀ m, H.map (P₀ m) = (r (-((d + m : ℕ) : ℤ)) 0).app (H.obj O))
    (hfull : Function.Surjective fun a : O ⟶ O => H.map a)
    (hcentral : ∀ a : O ⟶ O, ∃ θ : 𝟭 C₀ ⟶ 𝟭 C₀, θ.app O = a)
    -- the moving family
    {O' : C'} {v : (B.obj X).obj Y ⟶ F.obj O'} {Γι : ∀ n, Ext.{w} O' (I.obj O) n}
    {b : ∀ n, Ext.{w} (F.obj (I.obj O)) (j'.obj (H.obj O)) n}
    (hb : ∀ m n : ℕ, HasDegree q (-((d + m : ℕ) : ℤ)) (gradedPre v (gradedComp
      (LanglandsSatake.gradedMap F (gradedPost Γι (I.map (P₀ m)))) (gradedSingle (b n)))))
    {ψ : ∀ n, Ext.{w} (F.obj (I.obj N)) ((B.obj X').obj Y') n}
        (hψ : ∃ s : Finset ℕ, ∀ n ∉ s, ψ n = 0)
    (htr : ∀ w : (B.obj X').obj Y' ⟶ j'.obj (H.obj N),
      ∃ φ : ∀ n, Ext.{w} (F.obj (I.obj N)) (j'.obj (H.obj N)) n, gradedPost ψ w = φ ∧
        ∀ n : ℕ, ∃ g : N ⟶ N, ∀ (m : ℕ) (y : Ext.{w} O N m) (l : ℕ) (hl : m + n = l),
          ((y.mapExactFunctor I).mapExactFunctor F).comp (φ n) hl =
            ((-1 : ℤ) ^ (n * m)) • (b n).comp (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor
              H).mapExactFunctor j') (show n + m = l by omega)) :
    ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z : ∀ n, Ext.{w} O N n,
      gradedPre v (gradedComp (LanglandsSatake.gradedMap F (gradedComp Γι
          (LanglandsSatake.gradedMap I z))) ψ) =
        TensorProduct.lift ((productClasses k B X X' Y Y').compl₂ g)
          (source.rTensor HB (Kmap.symm fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l))) := by
  obtain ⟨ν, hν⟩ := hexists
  obtain ⟨_, μ₀, hμ₀, -⟩ := hν O₀ hO₀
  obtain ⟨-, μ, hμ, hμY⟩ := hν M hM
  have := hμY Y' hY'
  let Γ := gradedPost (gradedPost (LanglandsSatake.gradedMap (B.flip.obj Y) γ)
      (inv (ν.app O₀))) (j'.map v₀)
  have hΓ : ∀ m : ℕ, HasDegree q (-(m : ℤ))
      (gradedPost Γ (j'.map ((r (-(m : ℤ)) 0).app (H.obj O)))) := fun m => by
    have h := (hasDegree_gradedPost_external (ε := inv (ν.app O₀)) (F' := j') (B₀ := B₀)
      (fun g => by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact (ν.naturality g).symm)
      (fun g => by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← hμ₀]
        exact (μ₀.naturality g).symm) hB hB₀ hq₂ hr hS hS₂ hP hγP m).gradedPost (j'.map v₀)
    rwa [← gradedPost_gradedPost_map_eq j' v₀ ((r (-(m : ℤ)) 0).naturality v₀)] at h
  have hΓs := exists_gradedComp_gradedPost_map_eq j' v₀
    (exists_gradedComp_external_eq j j' B B₀ γ ν μ₀ hμ₀ hγ hsurj)
  let w : (B.obj X').obj Y' ⟶ j'.obj (H.obj N) :=
    inv (j'.map e ≫ μ.app Y' ≫ (B.map (inv eX)).app Y')
  obtain ⟨_, rfl, htr⟩ := htr w
  have hPP : ∀ m, P₀ m ≫ P₀ m = P₀ m := fun m => by
    rw [← hP₀ m]
    exact congrArg (fun θ : 𝟭 C₀ ⟶ 𝟭 C₀ => θ.app O) ((hq₀ (-(m : ℤ)) (-(m : ℤ)) 0 0).1 rfl)
  obtain ⟨u, hu, hw⟩ := exists_sum_gysin_eq (Γι := Γι) (v := v) (Γ := Γ) (φ := gradedPost ψ w) hPP
    (hS₀.imp fun S hS => by rwa [← Finset.sum_congr rfl fun m _ => hP₀ m])
        (hψ.imp fun s hs n hn => by rw [gradedPost, hs n hn, Ext.zero_comp])
    fun m n => exists_gysin_step_eq hq (hH m) (hPP m) (by rw [hH]; exact hΓ (d + m)) hfull hcentral
      hΓs (hb m n) (htr n)
  refine ⟨u, hu, fun z => ?_⟩
  rw [← gradedPost_id (gradedPre v _)]
  exact eq_lift_productClasses_of_gradedPost_eq j' j B B₀ H γ ν μ hμ eX f g source hsource Kmap v₀ e
    hKmap _ _ (by
      rw [gradedPost_id, gradedPre_gradedPost, ← gradedComp_gradedPost]
      exact hw z)

end Abstract

variable {k : Type u} [Field k]

section Parts

/-- The projections to two parts absorb that to a part containing their intersection. -/
private theorem clopenProjection_comp_comp {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {U V W : Opens T}
    (hU : IsClosed (U : Set T)) (hV : IsClosed (V : Set T)) (hW : IsClosed (W : Set T))
    (h : U ⊓ V ≤ W) :
    (clopenProjection R hU ≫ clopenProjection R hV) ≫ clopenProjection R hW =
      clopenProjection R hU ≫ clopenProjection R hV := by
  rw [clopenProjection_comp, clopenProjection_comp, clopenProjection_congr (inf_eq_left.2 h)]

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth (X ⨯ Y).hom]

/-- A bifunctor carrying the projections onto parts to those onto their preimages carries products
of parts into parts. -/
private theorem isProductParts_of_map (B : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))
    (hl : ∀ M N (W : X.left.Opens) (hW : IsClosed (W : Set X.left)),
      (B.map ((clopenProjection _ hW).app M)).app N =
        (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
          (W := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ W)
          (hW.preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous)).app ((B.obj M).obj N))
    (hr : ∀ M N (W : Y.left.Opens) (hW : IsClosed (W : Set Y.left)),
      (B.obj M).map ((clopenProjection _ hW).app N) =
        (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
          (W := (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ W)
          (hW.preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous)).app ((B.obj M).obj N)) :
    IsProductParts B (degreePart X) (degreePart Y) (degreePart (X ⨯ Y)) :=
  fun e e' i j M N _ _ hf hg =>
    comp_comp_app_eq (hl M N (degreeLocus X e i) (isClosed_degreeLocus e i))
      (hr M N (degreeLocus Y e' j) (isClosed_degreeLocus e' j))
      (clopenProjection_comp_comp _ _ (isClosed_degreeLocus (e + e') (i + j)) fun x hx => by
        obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) ((prod.fst : X ⨯ Y ⟶ X).left x)
        obtain ⟨m', hm'⟩ := exists_mem_dimensionLocus (X := Y) ((prod.snd : X ⨯ Y ⟶ Y).left x)
        have := (mem_degreeLocus_iff hm).1 hx.1
        have := (mem_degreeLocus_iff hm').1 hx.2
        exact (mem_degreeLocus_iff (mem_dimensionLocus_prod hm hm')).2 (by push_cast; omega)) hf hg

/-- External products carry products of parts into parts. -/
theorem isProductParts_externalProduct [CharZero k] : IsProductParts (externalProduct X Y)
    (degreePart X) (degreePart Y) (degreePart (X ⨯ Y)) :=
  isProductParts_of_map (externalProduct X Y) externalProduct_map_clopenProjection_app
    externalProduct_obj_map_clopenProjection

omit [Smooth (X ⨯ Y).hom] in
/-- A functor along a smooth map of relative dimension `d` that carries the projections onto parts
to those onto their preimages raises the numbers of the parts by `d`. -/
theorem map_eq_degreePart_app (h : X ⟶ Y) {d : ℕ} [SmoothOfRelativeDimension d h.left]
    (G : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X))
    (hG : ∀ (W : Y.left.Opens) (hW : IsClosed (W : Set Y.left))
      (hV : IsClosed ((h.left ⁻¹ᵁ W : X.left.Opens) : Set X.left)) (M),
      G.map ((clopenProjection (differentialOperatorSheaf Y) hW).app M) =
        (clopenProjection (differentialOperatorSheaf X) hV).app (G.obj M))
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} {P : M ⟶ M} {m : ℕ}
    (hP : (clopenProjection (differentialOperatorSheaf Y) (isClosed_dimensionLocus' Y m)).app M =
      P) : G.map P = (degreePart X (-((d + m : ℕ) : ℤ)) 0).app (G.obj M) := by
  subst hP
  have hV : IsClosed ((h.left ⁻¹ᵁ dimensionLocus Y m : X.left.Opens) : Set X.left) :=
    (isClosed_dimensionLocus' Y m).preimage h.left.continuous
  refine (hG _ (isClosed_dimensionLocus' Y m) hV M).trans
    (congrArg (fun p => NatTrans.app p (G.obj M)) ((clopenProjection_congr (le_antisymm
      (preimage_dimensionLocus_le_add h m) fun x hx => ?_) _
        (isClosed_dimensionLocus' X (d + m))).trans (degreePart_neg X (d + m)).symm))
  obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := Y) (h.left x)
  have e : d + n = d + m := dimensionLocus_unique (preimage_dimensionLocus_le_add h n hn) hx
  obtain rfl : n = m := by omega
  exact hn

end Parts

/-- The part of dimension `m` of the functions. -/
theorem degreePart_app_structureModule {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [CompactSpace X.left] (m : ℕ) : (degreePart X (-(m : ℤ)) 0).app (structureModule X) =
      dimensionProjection X m :=
  (congrArg (fun p => NatTrans.app p (structureModule X)) (degreePart_neg X m)).trans
    (clopenProjection_app_structureModule m)

variable [∀ X : Over (Spec (CommRingCat.of k)),
  HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]

section Square

variable [CharZero k] [IsAlgClosed k] {T T₀ : SmoothVariety k}
  {S S₀ : Over (Spec (CommRingCat.of k))} (hS : ∃ V : SmoothVariety k, V.obj = S)
  (hS₀ : ∃ V : SmoothVariety k, V.obj = S₀) (π : S ⟶ T.obj) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T)
  (h : S₀ ⟶ T₀.obj) (hcomm : γ ≫ π = h ≫ ι.hom) [IsClosedImmersion γ.left]
  [IsClosedImmersion (toSchemeHom ι)] [Smooth S.hom] [Smooth T.obj.hom] [Smooth S₀.hom]
  [Smooth T₀.obj.hom] [Smooth π.left] {d : ℕ} [SmoothOfRelativeDimension d h.left]
  [PreservesFiniteLimits (pushforwardDModule γ)] [PreservesFiniteColimits (pushforwardDModule γ)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (modulePullback π)] [PreservesFiniteColimits (modulePullback π)]
  [PreservesFiniteLimits (modulePullback h)] [PreservesFiniteColimits (modulePullback h)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : S₀.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback h.left q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hN : IsHolonomicDModule N)
  {Γι : ∀ c, Ext.{u} (structureModule T.obj)
    ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)) c}
  (hι : ∀ m : ℕ, gradedPost Γι ((pushforwardDModule ι.hom).map (dimensionProjection T₀.obj m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T.obj)
      ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)))
  {O'' W : SheafOfModules.{u} (differentialOperatorSheaf S)}
  (v : O'' ⟶ (modulePullback π).obj (structureModule T.obj))
  {ψ : ∀ i, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι.hom).obj N)) W i}
  (hψ : ψ ∈ codimensionClasses π d ((pushforwardDModule ι.hom).obj N) W)

set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
-- the linter does not finish on the proof term
include hS hS₀ hcomm ε q hq hN hι hψ in
/-- One family serves all maps that follow the given family by codimension, and it lowers the
degrees of the parts of the Gysin family. -/
theorem exists_transfer_of_mem_codimensionClasses :
    ∃ b : ∀ n, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι.hom).obj
        (structureModule T₀.obj))) ((pushforwardDModule γ).obj ((modulePullback h).obj
          (structureModule T₀.obj))) n,
      (∀ m n : ℕ, HasDegree (degreePart S) (-((d + m : ℕ) : ℤ)) (gradedPre v (gradedComp
        (LanglandsSatake.gradedMap (modulePullback π) (gradedPost Γι ((pushforwardDModule ι.hom).map
          (dimensionProjection T₀.obj m)))) (gradedSingle (b n))))) ∧
      ∀ w : W ⟶ (pushforwardDModule γ).obj ((modulePullback h).obj N),
        ∃ φ : ∀ n, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι.hom).obj N))
          ((pushforwardDModule γ).obj ((modulePullback h).obj N)) n, gradedPost ψ w = φ ∧
        ∀ n : ℕ, ∃ g : N ⟶ N, ∀ (m : ℕ) (y : Ext.{u} (structureModule T₀.obj) N m) (l : ℕ)
          (hl : m + n = l), ((y.mapExactFunctor (pushforwardDModule ι.hom)).mapExactFunctor
            (modulePullback π)).comp (φ n) hl =
          ((-1 : ℤ) ^ (n * m)) • (b n).comp (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor
            (modulePullback h)).mapExactFunctor (pushforwardDModule γ))
              (show n + m = l by omega) := by
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨S₀, rfl⟩ := hS₀
  obtain ⟨π, rfl⟩ : ∃ π' : S ⟶ T, π'.hom = π := ⟨ObjectProperty.homMk π, rfl⟩
  obtain ⟨γ, rfl⟩ : ∃ γ' : S₀ ⟶ S, γ'.hom = γ := ⟨ObjectProperty.homMk γ, rfl⟩
  obtain ⟨h, rfl⟩ : ∃ h' : S₀ ⟶ T₀, h'.hom = h := ⟨ObjectProperty.homMk h, rfl⟩
  have : IsClosedImmersion (toSchemeHom γ) := ‹IsClosedImmersion γ.hom.left›
  obtain ⟨b, hb, htr⟩ := exists_codimensionTransfer_eq (d := d) π γ ι h
    (ObjectProperty.hom_ext _ hcomm) ε q hq
    (O := structureModule T₀.obj) (N := N) isHolonomicDModule_structureModule hN
  refine ⟨b, fun m n => ?_, fun w =>
    ⟨_, ?_, htr _ (gradedPost_mem_codimensionClasses w hψ)⟩⟩
  rotate_left
  · rfl
  have e := (degreeProjection_pullback_comp π.hom (gradedSingle_mem_codimensionClasses hb n)
    (gradedPost Γι ((pushforwardDModule ι.hom).map (dimensionProjection T₀.obj m)))
    (-(m : ℤ))).trans (congrArg (fun x => gradedComp (LanglandsSatake.gradedMap (modulePullback
        π.hom) x)
      (gradedSingle (b n))) (mem_degreeClasses_iff.1 (hι m)))
  have hm : -(m : ℤ) - d = -((d + m : ℕ) : ℤ) := by push_cast; ring
  rw [hm] at e
  exact HasDegree.gradedPre (mem_degreeClasses_iff_hasDegree.1 (mem_degreeClasses_iff.2 e)) v

end Square

/-- The product of two smooth varieties underlies a smooth variety. -/
private theorem exists_smoothVariety_obj_eq_prod [CharZero k] [IsAlgClosed k]
    (X Y : SmoothVariety k) : ∃ V : SmoothVariety k, V.obj = (X.obj ⨯ Y.obj) :=
  ⟨prodVariety X Y, rfl⟩

variable [CharZero k] [IsAlgClosed k] {E T₁ Y T₀ T : SmoothVariety k} (s : E ⟶ T₁)
  [IsClosedImmersion (toSchemeHom s)] (ι : T₀ ⟶ T) [IsClosedImmersion (toSchemeHom ι)]
  (π : T₁.obj ⨯ Y.obj ⟶ T.obj) (h : E.obj ⨯ Y.obj ⟶ T₀.obj)
  (hcomm : prod.map s.hom (𝟙 Y.obj) ≫ π = h ≫ ι.hom)
  [Smooth E.obj.hom] [Smooth T₁.obj.hom] [Smooth Y.obj.hom] [Smooth T₀.obj.hom] [Smooth T.obj.hom]
  [Smooth (E.obj ⨯ Y.obj).hom] [Smooth (T₁.obj ⨯ Y.obj).hom]
  [Smooth π.left] {d : ℕ} [SmoothOfRelativeDimension d h.left]
  [PreservesFiniteLimits (pushforwardDModule s.hom)]
  [PreservesFiniteColimits (pushforwardDModule s.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (modulePullback π)] [PreservesFiniteColimits (modulePullback π)]
  [PreservesFiniteLimits (modulePullback h)] [PreservesFiniteColimits (modulePullback h)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : (E.obj ⨯ Y.obj).left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback h.left q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {M : SheafOfModules.{u} (differentialOperatorSheaf E.obj)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  (hM : IsHolonomicDModule M) (hB : IsHolonomicDModule B) (hN : IsHolonomicDModule N)
  {HA : Type v} {HB : Type v'} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA →ₗ[k] ∀ n, Ext.{u} (structureModule E.obj) M n)
  (g : HB →ₗ[k] ∀ n, Ext.{u} (structureModule Y.obj) B n)
  -- the classes of `N` are products on `E × Y`
  (Kmap : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{u} (structureModule T₀.obj) N n)
  (u₀ : ((externalProduct E.obj Y.obj).obj (structureModule E.obj)).obj (structureModule Y.obj) ⟶
    (modulePullback h).obj (structureModule T₀.obj)) [IsIso u₀]
  (e : (modulePullback h).obj N ⟶ ((externalProduct E.obj Y.obj).obj M).obj B) [IsIso e]
  (hKmap : ∀ x y, gradedPre u₀ (gradedPost (LanglandsSatake.gradedMap (modulePullback h)
      (Kmap (x ⊗ₜ y))) e) =
    productClasses k (externalProduct E.obj Y.obj) (structureModule E.obj) M
      (structureModule Y.obj) B (f x) (g y))
  -- the classes of the first factor at the fibre
  {Γs : ∀ c, Ext.{u} (structureModule T₁.obj)
    ((pushforwardDModule s.hom).obj (structureModule E.obj)) c}
  (hΓs : ∀ a : ∀ c, Ext.{u} (structureModule T₁.obj)
      ((pushforwardDModule s.hom).obj (structureModule E.obj)) c,
    ∃ x, gradedComp Γs (LanglandsSatake.gradedMap (pushforwardDModule s.hom) x) = a)
  (hs : ∀ m : ℕ, gradedPost Γs ((pushforwardDModule s.hom).map (dimensionProjection E.obj m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T₁.obj)
      ((pushforwardDModule s.hom).obj (structureModule E.obj)))
  {X' : SheafOfModules.{u} (differentialOperatorSheaf T₁.obj)}
  (eX : X' ⟶ (pushforwardDModule s.hom).obj M) [IsIso eX]
  (source : HA →ₗ[k] ∀ n, Ext.{u} (structureModule T₁.obj) X' n)
  (hsource : ∀ a, source a =
    gradedPost (gradedComp Γs (LanglandsSatake.gradedMap (pushforwardDModule s.hom) (f a))) (inv
        eX))
  -- the Gysin family of the target and the moving family
  {Γι : ∀ c, Ext.{u} (structureModule T.obj)
    ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)) c}
  (hι : ∀ m : ℕ, gradedPost Γι ((pushforwardDModule ι.hom).map (dimensionProjection T₀.obj m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T.obj)
      ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)))
  (v : ((externalProduct T₁.obj Y.obj).obj (structureModule T₁.obj)).obj (structureModule Y.obj) ⟶
    (modulePullback π).obj (structureModule T.obj))
  {ψ : ∀ i, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι.hom).obj N))
    (((externalProduct T₁.obj Y.obj).obj X').obj B) i}
  (hψ : ψ ∈ codimensionClasses π d ((pushforwardDModule ι.hom).obj N)
    (((externalProduct T₁.obj Y.obj).obj X').obj B))

set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
-- the linter does not finish on the proof term
include hcomm ε q hq hM hB hN hKmap hΓs hs hsource hι hψ in
/-- **Moved classes at a generic fibre are products**, after one endomorphism for each parity of
the degree. -/
theorem exists_gradedMap_gysin_comp_eq_lift_productClasses :
    ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z : ∀ i, Ext.{u} (structureModule T₀.obj) N i,
      gradedPre v (gradedComp (LanglandsSatake.gradedMap (modulePullback π)
          (gradedComp Γι (LanglandsSatake.gradedMap (pushforwardDModule ι.hom) z))) ψ) =
        TensorProduct.lift ((productClasses k (externalProduct T₁.obj Y.obj)
          (structureModule T₁.obj) X' (structureModule Y.obj) B).compl₂ g)
            (source.rTensor HB (Kmap.symm fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l))) := by
  have := E.property.2.2
  have := T₁.property.2.2
  have := Y.property.2.2
  have := T₀.property.2.2
  have : CompactSpace E.obj.left := compactSpace_of_quasiCompact E.obj
  have : CompactSpace Y.obj.left := compactSpace_of_quasiCompact Y.obj
  have : CompactSpace T₀.obj.left := compactSpace_of_quasiCompact T₀.obj
  have : QuasiCompact (T₁.obj ⨯ Y.obj).hom := quasiCompact_prodVariety T₁ Y
  have : CompactSpace (T₁.obj ⨯ Y.obj).left := compactSpace_of_quasiCompact (T₁.obj ⨯ Y.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf E.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T₀.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (T₁.obj ⨯ Y.obj))
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (E.obj ⨯ Y.obj))
  have : QuasiCompact (E.obj ⨯ Y.obj).hom := quasiCompact_prodVariety E Y
  have : IsClosedImmersion (prod.map s.hom (𝟙 Y.obj)).left := isClosedImmersion_prodVarietyMap s Y
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (prod.map s.hom (𝟙 Y.obj))
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion
    (prod.map s.hom (𝟙 Y.obj))
  have hsO : IsHolonomicDModule ((pushforwardDModule s.hom).obj (structureModule E.obj)) :=
    letI : ∀ X : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
      fun _ => HasDerivedCategory.standard _
    isHolonomicDModule_pushforward s isHolonomicDModule_structureModule
  obtain ⟨b, hb, htr⟩ := exists_transfer_of_mem_codimensionClasses
    (exists_smoothVariety_obj_eq_prod T₁ Y) (exists_smoothVariety_obj_eq_prod E Y) π
    (prod.map s.hom (𝟙 Y.obj)) ι h hcomm ε q hq hN hι v hψ
  exact exists_moved_eq_lift_productClasses (pushforwardDModule (prod.map s.hom (𝟙 Y.obj)))
    (pushforwardDModule s.hom) (externalProduct T₁.obj Y.obj) (externalProduct E.obj Y.obj)
    (modulePullback h) Γs eX f g source hsource Kmap u₀ e hKmap IsHolonomicDModule
    IsHolonomicDModule (exists_externalProduct_pushforward_natTrans (Y := Y) s)
    isHolonomicDModule_structureModule hM hB hΓs
    (bijective_lift_productClasses (X := T₁) (Y := Y)
      (A := (pushforwardDModule s.hom).obj (structureModule E.obj)) (B := structureModule Y.obj)
      hsO.isQuasicoherent isHolonomicDModule_structureModule.isQuasicoherent).2
    (I := pushforwardDModule ι.hom) (F := modulePullback π) (O' := structureModule T.obj) (v := v)
    (Γι := Γι) (b := b) (ψ := ψ) (d := d) (q₁ := degreePart T₁.obj) (q₁₀ := degreePart E.obj)
    (q₂ := degreePart Y.obj) (q := degreePart (T₁.obj ⨯ Y.obj)) (r := degreePart (E.obj ⨯ Y.obj))
    (q₀ := degreePart T₀.obj) isProductParts_externalProduct isProductParts_externalProduct
        (isDegreeParts_degreePart Y.obj)
    (isDegreeParts_degreePart (E.obj ⨯ Y.obj)) (isDegreeParts_degreePart (T₁.obj ⨯ Y.obj))
    (hasFiniteParts_degreePart (structureModule E.obj))
    (hasFiniteParts_degreePart (structureModule Y.obj)) (P := dimensionProjection E.obj)
    degreePart_app_structureModule (fun m => mem_degreeClasses_iff_hasDegree.1 (hs m))
    (isDegreeParts_degreePart T₀.obj) (hasFiniteParts_degreePart (structureModule T₀.obj))
    (P₀ := dimensionProjection T₀.obj) degreePart_app_structureModule
    (fun m => map_eq_degreePart_app h (modulePullback h)
      (fun W hW hV M => sheafTensorOnSheaves_map_clopenProjection (transferBimodule h) hW hV M)
      (clopenProjection_app_structureModule m))
    (bijective_map_transferPullback h d ε q hq (structureModule T₀.obj)
      isHolonomicDModule_structureModule.isQuasicoherent).2
    exists_natTrans_app_structureModule hb (exists_finset_forall_notMem_eq_zero π hψ) htr

end SatakePackage.LanglandsSatake

end
