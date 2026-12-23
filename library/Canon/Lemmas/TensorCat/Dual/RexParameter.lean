/-
Extension of right exact functors out of a Deligne tensor product, with parameters.
-/
import Canon.Lemmas.TensorCat.Dual.Generation

/-!
# The universal property of the Deligne tensor product, with parameters

Let `T : M × N → P` exhibit `P` as the Deligne tensor product of two finite linear abelian
categories over a field `k`.

* `isRightExactLinear_of_cokernel`: a functor that is, objectwise, the cokernel of a natural
  transformation between right exact linear functors is right exact linear.
* `IsDeligneTensorProduct.isRightExactLinear_flip_obj`: let `G : J × P → L` be right exact
  linear in the variable in `P`. If it is right exact linear in the variable in `J` at the
  objects `T (m, n)`, then it is so at every object of `P`.
* `IsDeligneTensorProduct.exists_functor_iso`: a family of right exact bilinear functors
  `M × N → L`, functorial in a parameter in a category `J`, is the restriction of a family
  of right exact linear functors `P → L`, functorial in the parameter.
* `IsDeligneTensorProduct.exists_bifunctor_iso_left`: a functor `(M × N) × Q → L` that is
  right exact linear in each of the three variables extends to a functor `P × Q → L` that
  is right exact linear in each variable.
* `IsDeligneTensorProduct.exists_bifunctor_iso`: for a second Deligne tensor product
  `T' : M' × N' → P'`, a functor `(M × N) × (M' × N') → L` that is right exact linear in
  each of the four variables extends to a functor `P × P' → L` that is right exact linear
  in each variable.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section Cokernel

variable {k : Type w} [Field k]
variable {J : Type u} [Category.{v} J] [Preadditive J] [Linear k J]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Let `φ : F₁ ⟶ F₀` be a natural transformation between right exact linear functors
between linear abelian categories and let `ψ : F₀ ⟶ F` be a natural transformation whose
component at every object is a cokernel of the component of `φ`. Then `F` is right exact
linear. -/
theorem isRightExactLinear_of_cokernel
    (hJ : ∃ a : Abelian J, a.toPreadditive = ‹Preadditive J›)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {F₁ F₀ F : J ⥤ L}
    (φ : F₁ ⟶ F₀) (ψ : F₀ ⟶ F) (w : ∀ j, φ.app j ≫ ψ.app j = 0)
    (hc : ∀ j, Nonempty (IsColimit (CokernelCofork.ofπ (ψ.app j) (w j))))
    (h₁ : IsRightExactLinear k F₁) (h₀ : IsRightExactLinear k F₀) :
    IsRightExactLinear k F := by
  obtain ⟨aJ, haJ⟩ := hJ
  subst haJ
  obtain ⟨aL, haL⟩ := hL
  subst haL
  obtain ⟨h₁a, -, h₁c⟩ := h₁
  obtain ⟨h₀a, h₀l, h₀c⟩ := h₀
  have hepi : ∀ j, Epi (ψ.app j) := fun j => epi_of_isColimit_cofork (hc j).some
  have hadd : F.Additive := ⟨fun {j j'} {f g} => by
    rw [← cancel_epi (ψ.app j), Preadditive.comp_add, ← ψ.naturality, ← ψ.naturality,
      ← ψ.naturality, F₀.map_add, Preadditive.add_comp]⟩
  have hlin : F.Linear k := ⟨fun {j j'} f r => by
    rw [← cancel_epi (ψ.app j), Linear.comp_smul, ← ψ.naturality, ← ψ.naturality,
      F₀.map_smul, Linear.smul_comp]⟩
  refine ⟨hadd, hlin, ?_⟩
  have hcok : ∀ {X Y : J} (u : X ⟶ Y), PreservesColimit (parallelPair u 0) F := by
    intro X Y u
    refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel u) ?_
    refine (isColimitMapCoconeCoforkEquiv' F (cokernel.condition u)).symm ?_
    have c₀ : IsColimit (CokernelCofork.ofπ (F₀.map (cokernel.π u))
        (by rw [← F₀.map_comp, cokernel.condition, F₀.map_zero])) :=
      isColimitMapCoconeCoforkEquiv' F₀ (cokernel.condition u)
        (isColimitOfPreserves F₀ (cokernelIsCokernel u))
    have e₁ : Epi (F₁.map (cokernel.π u)) := inferInstance
    have e₀ : Epi (F₀.map (cokernel.π u)) := inferInstance
    have eF : Epi (F.map (cokernel.π u)) := by
      have : Epi (ψ.app Y ≫ F.map (cokernel.π u)) := by
        rw [← ψ.naturality]
        exact epi_comp _ _
      exact epi_of_epi (ψ.app Y) _
    have key : ∀ {W : L} (g : F.obj Y ⟶ W), F.map u ≫ g = 0 →
        ∃ d : F.obj (cokernel u) ⟶ W, F.map (cokernel.π u) ≫ d = g := by
      intro W g hg
      have h1 : F₀.map u ≫ ψ.app Y ≫ g = 0 := by
        rw [← Category.assoc, ψ.naturality, Category.assoc, hg, comp_zero]
      let g' : F₀.obj (cokernel u) ⟶ W := c₀.desc (CokernelCofork.ofπ (ψ.app Y ≫ g) h1)
      have hg' : F₀.map (cokernel.π u) ≫ g' = ψ.app Y ≫ g :=
        c₀.fac (CokernelCofork.ofπ (ψ.app Y ≫ g) h1) WalkingParallelPair.one
      have h2 : φ.app (cokernel u) ≫ g' = 0 := by
        rw [← cancel_epi (F₁.map (cokernel.π u)), ← Category.assoc, φ.naturality,
          Category.assoc, hg', ← Category.assoc, w, zero_comp, comp_zero]
      let g'' : F.obj (cokernel u) ⟶ W := (hc (cokernel u)).some.desc (CokernelCofork.ofπ g' h2)
      have hg'' : ψ.app (cokernel u) ≫ g'' = g' :=
        (hc (cokernel u)).some.fac (CokernelCofork.ofπ g' h2) WalkingParallelPair.one
      refine ⟨g'', ?_⟩
      rw [← cancel_epi (ψ.app Y), ← Category.assoc, ← ψ.naturality, Category.assoc, hg'', hg']
    exact CokernelCofork.IsColimit.ofπ _ _ (fun g hg => (key g hg).choose)
      (fun g hg => (key g hg).choose_spec)
      (fun g hg m hm => by
        rw [← cancel_epi (F.map (cokernel.π u)), hm, (key g hg).choose_spec])
  exact Functor.preservesFiniteColimits_of_preservesCokernels F

end Cokernel

section Parameter

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Restriction of functors on `P` to functors of two variables along `T : M × N → P`:
the functor `G ↦ G ∘ T` from `P ⥤ L` to `M ⥤ N ⥤ L`. -/
abbrev restrictGenerators (T : M ⥤ N ⥤ P) (L : Type u) [Category.{v} L] :
    (P ⥤ L) ⥤ M ⥤ N ⥤ L :=
  Functor.whiskeringRight N P L ⋙ (Functor.whiskeringLeft M (N ⥤ P) (N ⥤ L)).obj T

/-- The universal property of the Deligne tensor product with a parameter: a functor from a
category `J` to functors of two variables `M × N → L`, each of them right exact bilinear,
is isomorphic to the restriction along `T` of a functor from `J` to right exact linear
functors `P → L`. -/
theorem IsDeligneTensorProduct.exists_functor_iso {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {J : Type*} [Category J]
    (F : J ⥤ M ⥤ N ⥤ L) (hF : ∀ j, IsRightExactBilinear k (F.obj j)) :
    ∃ G : J ⥤ P ⥤ L, (∀ j, IsRightExactLinear k (G.obj j)) ∧
      Nonempty (G ⋙ restrictGenerators T L ≅ F) := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hT.isEquivalence L
  let Φ := postcompBilinear k L T hT.isRightExactBilinear
  let F' : J ⥤ (rightExactBilinear k M N L).FullSubcategory :=
    (rightExactBilinear k M N L).lift F hF
  refine ⟨F' ⋙ Φ.inv ⋙ (rightExactLinear k P L).ι,
    fun j => ((F' ⋙ Φ.inv).obj j).property, ⟨?_⟩⟩
  have e₁ : (rightExactLinear k P L).ι ⋙ restrictGenerators T L ≅
      Φ ⋙ (rightExactBilinear k M N L).ι := Iso.refl _
  exact Functor.isoWhiskerLeft F' (Functor.isoWhiskerLeft Φ.inv e₁ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight Φ.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _) ≪≫
    (rightExactBilinear k M N L).liftCompιIso F hF

/-- Restriction along `T`, followed by passage to functors on the product category `M × N`,
is composition with the functor `M × N ⥤ P` of `T`. -/
def restrictGeneratorsUncurryIso (T : M ⥤ N ⥤ P) (L : Type u) [Category.{v} L] :
    restrictGenerators T L ⋙ Functor.uncurry ≅
      (Functor.whiskeringLeft (M × N) P L).obj (Functor.uncurry.obj T) :=
  NatIso.ofComponents
    (fun G => NatIso.ofComponents (fun x => Iso.refl _) (fun {x y} f => by
      dsimp
      rw [Category.comp_id, Category.id_comp, G.map_comp]))
    (fun {G G'} τ => by
      ext x
      dsimp
      rw [Category.comp_id, Category.id_comp])

/-- The universal property of the Deligne tensor product with a parameter, for functors on
the product category: a functor from a category `J` to functors `M × N ⥤ L`, each of them
right exact linear in each variable, is isomorphic to the restriction along `T` of a
functor from `J` to right exact linear functors `P ⥤ L`. -/
theorem IsDeligneTensorProduct.exists_functor_iso_uncurry {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {J : Type*} [Category J]
    (F : J ⥤ M × N ⥤ L) (hF : ∀ j, IsRightExactBilinear k (Functor.curry.obj (F.obj j))) :
    ∃ G : J ⥤ P ⥤ L, (∀ j, IsRightExactLinear k (G.obj j)) ∧
      Nonempty (G ⋙ (Functor.whiskeringLeft (M × N) P L).obj (Functor.uncurry.obj T) ≅ F) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := hT.exists_functor_iso hL (F ⋙ Functor.curry) hF
  refine ⟨G, hG, ⟨?_⟩⟩
  exact Functor.isoWhiskerLeft G (restrictGeneratorsUncurryIso T L).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e Functor.uncurry ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F Functor.currying.counitIso ≪≫
    Functor.rightUnitor F

end Parameter

section Transfer

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type (v + 1)} [Category.{v} L] [Preadditive L] [Linear k L]
variable {J : Type (v + 1)} [Category.{v} J] [Preadditive J] [Linear k J]

/-- Let `T : M × N → P` be a Deligne tensor product of finite linear abelian categories and
let `G : J × P → L` be a functor of two variables that is right exact linear in the
variable in `P`. If `G` is right exact linear in the variable in `J` at each object
`T (m, n)` of `P`, then it is so at every object of `P`. -/
theorem IsDeligneTensorProduct.isRightExactLinear_flip_obj {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hJ : ∃ a : Abelian J, a.toPreadditive = ‹Preadditive J›)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (G : J ⥤ P ⥤ L)
    (hG : ∀ j, IsRightExactLinear k (G.obj j))
    (h : ∀ (m : M) (n : N), IsRightExactLinear k (G.flip.obj ((T.obj m).obj n))) (p : P) :
    IsRightExactLinear k (G.flip.obj p) := by
  obtain ⟨m₁, n₁, m₀, n₀, f, π, w, ⟨hc⟩⟩ := hT.exists_cokernel p
  have hw : ∀ j, (G.flip.map f).app j ≫ (G.flip.map π).app j = 0 := fun j => by
    have := (hG j).1
    change (G.obj j).map f ≫ (G.obj j).map π = 0
    rw [← Functor.map_comp, w, Functor.map_zero]
  refine isRightExactLinear_of_cokernel hJ hL (G.flip.map f) (G.flip.map π) hw (fun j => ?_)
    (h m₁ n₁) (h m₀ n₀)
  have := (hG j).1
  have := (hG j).2.2
  exact ⟨(CokernelCofork.ofπ π w).mapIsColimit hc (G.obj j)⟩

/-- Let `T : M × N → P` be a Deligne tensor product of finite linear abelian categories and
`J`, `L` linear abelian categories. A functor `(M × N) × J → L` that is right exact linear
in each of the three variables is the restriction along `T` of a functor `P × J → L` that
is right exact linear in each variable. -/
theorem IsDeligneTensorProduct.exists_bifunctor_iso_left {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hJ : ∃ a : Abelian J, a.toPreadditive = ‹Preadditive J›)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (F : M × N ⥤ J ⥤ L)
    (hF : ∀ x, IsRightExactLinear k (F.obj x))
    (hF' : ∀ j, IsRightExactBilinear k (Functor.curry.obj (F.flip.obj j))) :
    ∃ G : P ⥤ J ⥤ L, IsRightExactBilinear k G ∧
      Nonempty (Functor.uncurry.obj T ⋙ G ≅ F) := by
  obtain ⟨G₁, hG₁, ⟨e⟩⟩ := hT.exists_functor_iso_uncurry hL F.flip hF'
  have e' : Functor.uncurry.obj T ⋙ G₁.flip ≅ F :=
    (flipFunctor _ _ _).mapIso e
  refine ⟨G₁.flip, ⟨fun p => ?_, hG₁⟩, ⟨e'⟩⟩
  refine hT.isRightExactLinear_flip_obj hJ hL G₁ hG₁ (fun m n => ?_) p
  exact IsRightExactLinear.of_iso (e'.app (m, n)).symm (hF (m, n))

end Transfer

section Bifunctor

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {M' : Type (v + 1)} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [IsFiniteAbelian k M']
variable {N' : Type (v + 1)} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [IsFiniteAbelian k N']
variable {P' : Type (v + 1)} [Category.{v} P'] [Preadditive P'] [Linear k P']
variable {L : Type (v + 1)} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Let `T : M × N → P` and `T' : M' × N' → P'` be Deligne tensor products of finite linear
abelian categories and `L` a linear abelian category. A functor `(M × N) × (M' × N') → L`
that is right exact linear in each of the four variables is the restriction along `T` and
`T'` of a functor `P × P' → L` that is right exact linear in each variable. -/
theorem IsDeligneTensorProduct.exists_bifunctor_iso {T : M ⥤ N ⥤ P} {T' : M' ⥤ N' ⥤ P'}
    (hT : IsDeligneTensorProduct k T) (hT' : IsDeligneTensorProduct k T')
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (F : M × N ⥤ M' × N' ⥤ L)
    (hF : ∀ x, IsRightExactBilinear k (Functor.curry.obj (F.obj x)))
    (hF' : ∀ x', IsRightExactBilinear k (Functor.curry.obj (F.flip.obj x'))) :
    ∃ G : P ⥤ P' ⥤ L, IsRightExactBilinear k G ∧
      Nonempty (Functor.uncurry.obj T ⋙ G ⋙
        (Functor.whiskeringLeft (M' × N') P' L).obj (Functor.uncurry.obj T') ≅ F) := by
  obtain ⟨G₁, hG₁, ⟨e₁⟩⟩ := hT'.exists_functor_iso_uncurry hL F hF
  have hM := IsLocallyFinite.abelian (k := k) (C := M)
  have hN := IsLocallyFinite.abelian (k := k) (C := N)
  have hB : ∀ p', IsRightExactBilinear k (Functor.curry.obj (G₁.flip.obj p')) := by
    intro p'
    constructor
    · intro m
      have h := hT'.isRightExactLinear_flip_obj hN hL (Prod.sectR m N ⋙ G₁)
        (fun n => hG₁ (m, n)) (fun m' n' => by
          have i : (Prod.sectR m N ⋙ G₁).flip.obj ((T'.obj m').obj n') ≅
              (Functor.curry.obj (F.flip.obj (m', n'))).obj m :=
            NatIso.ofComponents (fun n => (e₁.app (m, n)).app (m', n')) (fun {n n₂} g =>
              congrArg (fun t => t.app (m', n')) (e₁.hom.naturality ((Prod.sectR m N).map g)))
          exact IsRightExactLinear.of_iso i.symm ((hF' (m', n')).1 m)) p'
      exact IsRightExactLinear.of_iso (NatIso.ofComponents (fun n => Iso.refl _)) h
    · intro n
      have h := hT'.isRightExactLinear_flip_obj hM hL (Prod.sectL M n ⋙ G₁)
        (fun m => hG₁ (m, n)) (fun m' n' => by
          have i : (Prod.sectL M n ⋙ G₁).flip.obj ((T'.obj m').obj n') ≅
              (Functor.curry.obj (F.flip.obj (m', n'))).flip.obj n :=
            NatIso.ofComponents (fun m => (e₁.app (m, n)).app (m', n')) (fun {m m₂} g =>
              congrArg (fun t => t.app (m', n')) (e₁.hom.naturality ((Prod.sectL M n).map g)))
          exact IsRightExactLinear.of_iso i.symm ((hF' (m', n')).2 n)) p'
      exact IsRightExactLinear.of_iso (NatIso.ofComponents (fun m => Iso.refl _)) h
  obtain ⟨G, hG, ⟨e₂⟩⟩ := hT.exists_bifunctor_iso_left hT'.abelian hL G₁ hG₁ hB
  exact ⟨G, hG, ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₂ _ ≪≫ e₁⟩⟩

end Bifunctor

end TensorCat
