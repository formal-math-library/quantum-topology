/-
Pentagon scalars of two families of presentations of the same products.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorNaturality
import Canon.Lemmas.TensorCat.GradedExtension.PentagonCocycle

/-!
# Changing the presentations and associativity isomorphisms

Two presentations induced by the same functor differ by comparisons `θ`, and so do presentations
of the products of two equivalent families of bimodule categories whose equivalences `Φ g` induce
one another. Through the comparisons two families of associativity isomorphisms differ by scalars
`β (g, h, l)`, and their pentagon scalars by the differential of `β`.

* `TensorCat.FinBimodCat.Composite.exists_isInducedIso_id`: the comparisons.
* `TensorCat.BimodClass.AssocIso.exists_change_scalar_of_isEquivalence`: the scalar `β`.
* `TensorCat.BimodClass.exists_change_scalar_family`: the scalars over a family.
* `TensorCat.BimodClass.IsPentagonScalar.eq_mul_differential`, `exists_eq_mul_differential`: the
  change of the pentagon scalars.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open PrTensorLemmas (restrictBalanced)

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

namespace FinBimodCat

variable {M N Q Q' : FinBimodCat k C C} {c : Composite M N Q} {c₁ c₂ : Composite M N Q'}
  {K : Q ⟶ Q'}

/-- Two composites to which one functor carries a third are related by comparisons. -/
theorem Composite.exists_isInducedIso_id (h : c.IsInduced c₁ (𝟙 M) (𝟙 N) K)
    (h' : c.IsInduced c₂ (𝟙 M) (𝟙 N) K) :
    ∃ θ, c₁.IsInducedIso c₂ (𝟙 M) (𝟙 N) (𝟙 Q') θ := by
  obtain ⟨e, hn, hb, hl, hr⟩ := h
  obtain ⟨e', hn', hb', hl', hr'⟩ := h'
  let E : ∀ m n, K.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c₁.functor.functor.obj m).obj n := e
  let E' : ∀ m n, K.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c₂.functor.functor.obj m).obj n := e'
  refine ⟨fun m n => (E m n).symm ≪≫ E' m n, fun {m m' n n'} f g => ?_, fun m β n => ?_,
    fun α m n => ?_, fun m n d => ?_⟩
  · have h₁ : _ ≫ (E m' n').hom = (E m n).hom ≫ (c₁.functor.functor.map f).app n ≫
      (c₁.functor.functor.obj m').map g := hn f g
    have h₂ : _ ≫ (E' m' n').hom = (E' m n).hom ≫ (c₂.functor.functor.map f).app n ≫
      (c₂.functor.functor.obj m').map g := hn' f g
    change ((c₁.functor.functor.map f).app n ≫ (c₁.functor.functor.obj m').map g) ≫
        (E m' n').inv ≫ (E' m' n').hom =
      ((E m n).inv ≫ (E' m n).hom) ≫ (c₂.functor.functor.map f).app n ≫
        (c₂.functor.functor.obj m').map g
    rw [← cancel_epi (E m n).hom]
    simp only [Category.assoc, ← reassoc_of% h₁, Iso.hom_inv_id_assoc]
    exact h₂
  · have h₁ := hb m β n
    have h₂ := hb' m β n
    change _ ≫ (E m _).hom ≫ (c₁.functor.functor.obj m).map (𝟙 _) = (E _ n).hom ≫
      (c₁.functor.functor.map (𝟙 _)).app n ≫ (c₁.functor.balancing m β n).hom at h₁
    change _ ≫ (E' m _).hom ≫ (c₂.functor.functor.obj m).map (𝟙 _) = (E' _ n).hom ≫
      (c₂.functor.functor.map (𝟙 _)).app n ≫ (c₂.functor.balancing m β n).hom at h₂
    change (c₁.functor.balancing m β n).hom ≫ ((E m _).inv ≫ (E' m _).hom) ≫
        (c₂.functor.functor.obj m).map (𝟙 _) =
      ((E _ n).inv ≫ (E' _ n).hom) ≫ (c₂.functor.functor.map (𝟙 _)).app n ≫
        (c₂.functor.balancing m β n).hom
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp, Category.assoc] at h₁ h₂ ⊢
    rw [← cancel_epi (E _ n).hom, ← reassoc_of% h₁, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc]
    exact h₂
  · have h₁ := hl α m n
    have h₂ := hl' α m n
    change _ ≫ _ ≫ α ⊴ₗ (E m n).hom = (E _ n).hom ≫ (c₁.functor.functor.map (𝟙 _)).app n ≫
      δₗ (c₁.functor.functor.flip.obj n) α m at h₁
    change _ ≫ _ ≫ α ⊴ₗ (E' m n).hom = (E' _ n).hom ≫ (c₂.functor.functor.map (𝟙 _)).app n ≫
      δₗ (c₂.functor.functor.flip.obj n) α m at h₂
    change δₗ (c₁.functor.functor.flip.obj n) α m ≫ 𝟙 _ ≫
        α ⊴ₗ ((E m n).inv ≫ (E' m n).hom) =
      ((E _ n).inv ≫ (E' _ n).hom) ≫ (c₂.functor.functor.map (𝟙 _)).app n ≫
        δₗ (c₂.functor.functor.flip.obj n) α m
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.assoc] at h₁ h₂ ⊢
    rw [← cancel_epi (E _ n).hom, ← reassoc_of% h₁, Iso.hom_inv_id_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_assoc]
    exact h₂
  · have h₁ := hr m n d
    have h₂ := hr' m n d
    change _ ≫ _ ≫ (E m n).hom ⊵ᵣ d = (E m _).hom ≫ (c₁.functor.functor.obj m).map (𝟙 _) ≫
      δᵣ (c₁.functor.functor.obj m) n d at h₁
    change _ ≫ _ ≫ (E' m n).hom ⊵ᵣ d = (E' m _).hom ≫ (c₂.functor.functor.obj m).map (𝟙 _) ≫
      δᵣ (c₂.functor.functor.obj m) n d at h₂
    change δᵣ (c₁.functor.functor.obj m) n d ≫ 𝟙 _ ≫
        ((E m n).inv ≫ (E' m n).hom) ⊵ᵣ d =
      ((E m _).inv ≫ (E' m _).hom) ≫ (c₂.functor.functor.obj m).map (𝟙 _) ≫
        δᵣ (c₂.functor.functor.obj m) n d
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc] at h₁ h₂ ⊢
    rw [← cancel_epi (E m _).hom, ← reassoc_of% h₁, Iso.hom_inv_id_assoc,
      ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id_assoc]
    exact h₂

end FinBimodCat

namespace BimodClass

open FinBimodCat

section Change

variable {M₁ M₂ M₃ M₁₂ M₂₃ X M₁' M₂' M₃' M₁₂' M₂₃' X' : FinBimodCat k C C}
  {cP : Composite M₁ M₂ M₁₂} {cX : Composite M₁₂ M₃ X}
  {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X}

/-- Through comparisons along bimodule functors, the last an equivalence, two associativity
isomorphisms with invertible target differ by a scalar. -/
theorem AssocIso.exists_change_scalar_of_isEquivalence [Simple (𝟙_ C.carrier)]
    [Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))]
    {cP' : Composite M₁' M₂' M₁₂'} {cX' : Composite M₁₂' M₃' X'}
    {cQ' : Composite M₂' M₃' M₂₃'} {cY' : Composite M₁' M₂₃' X'}
    {F₁ : M₁ ⟶ M₁'} {F₂ : M₂ ⟶ M₂'} {F₃ : M₃ ⟶ M₃'} {F₁₂ : M₁₂ ⟶ M₁₂'}
    {F₂₃ : M₂₃ ⟶ M₂₃'} {FX : X ⟶ X'} (hFX : FX.toFunctor.IsEquivalence)
    (hX : X.IsInvertible) (e : AssocIso cP cX cQ cY) (e' : AssocIso cP' cX' cQ' cY')
    (θP : ∀ u v, F₁₂.toFunctor.obj ((cP.functor.functor.obj u).obj v) ≅
      (cP'.functor.functor.obj (F₁.toFunctor.obj u)).obj (F₂.toFunctor.obj v))
    (hP : cP.IsInducedIso cP' F₁ F₂ F₁₂ θP)
    (θX : ∀ u v, FX.toFunctor.obj ((cX.functor.functor.obj u).obj v) ≅
      (cX'.functor.functor.obj (F₁₂.toFunctor.obj u)).obj (F₃.toFunctor.obj v))
    (hXi : cX.IsInducedIso cX' F₁₂ F₃ FX θX)
    (θQ : ∀ u v, F₂₃.toFunctor.obj ((cQ.functor.functor.obj u).obj v) ≅
      (cQ'.functor.functor.obj (F₂.toFunctor.obj u)).obj (F₃.toFunctor.obj v))
    (hQ : cQ.IsInducedIso cQ' F₂ F₃ F₂₃ θQ)
    (θY : ∀ u v, FX.toFunctor.obj ((cY.functor.functor.obj u).obj v) ≅
      (cY'.functor.functor.obj (F₁.toFunctor.obj u)).obj (F₂₃.toFunctor.obj v))
    (hY : cY.IsInducedIso cY' F₁ F₂₃ FX θY) :
    ∃ β : kˣ, ∀ m n x,
      FX.toFunctor.map (e.iso m n x).hom ≫ (θY m ((cQ.functor.functor.obj n).obj x)).hom ≫
          (cY'.functor.functor.obj (F₁.toFunctor.obj m)).map (θQ n x).hom =
        (β : k) • ((θX ((cP.functor.functor.obj m).obj n) x).hom ≫
          (cX'.functor.functor.map (θP m n).hom).app (F₃.toFunctor.obj x) ≫
            (e'.iso (F₁.toFunctor.obj m) (F₂.toFunctor.obj n) (F₃.toFunctor.obj x)).hom) := by
  let I₁ : BimoduleFunctor k C.carrier C.carrier M₁.carrier M₁'.carrier := F₁
  let I₂ : BimoduleFunctor k C.carrier C.carrier M₂.carrier M₂'.carrier := F₂
  let I₃ : BimoduleFunctor k C.carrier C.carrier M₃.carrier M₃'.carrier := F₃
  let I₁₂ : BimoduleFunctor k C.carrier C.carrier M₁₂.carrier M₁₂'.carrier := F₁₂
  let I₂₃ : BimoduleFunctor k C.carrier C.carrier M₂₃.carrier M₂₃'.carrier := F₂₃
  let IX : BimoduleFunctor k C.carrier C.carrier X.carrier X'.carrier := FX
  have hbY := PrTensorLemmas.restrictBalanced_isBimoduleBalanced cY'.functor I₁
    (BimoduleFunctor.id k C.carrier C.carrier M₂₃'.carrier) cY'.isBimoduleBalanced
  have hP' : IsInducedFunctorIso cP.functor cP'.functor I₁ I₂ I₁₂ θP := hP
  have hX' : IsInducedFunctorIso cX.functor cX'.functor I₁₂ I₃ IX θX := hXi
  have hQ' : IsInducedFunctorIso cQ.functor cQ'.functor I₂ I₃ I₂₃ θQ := hQ
  have hY' : IsInducedFunctorIso cY.functor cY'.functor I₁ I₂₃ IX θY := hY
  have h₁ := IsAssociatorIso.precomp e'.isAssociatorIso cX'.isBimoduleBalanced hP' hX'
  have h₂ := IsAssociatorIso.comp e.isAssociatorIso hbY
    (PrTensorLemmas.isBalancedComparison_of_isInducedFunctorIso hQ') hQ'.2.2.1 hQ'.2.2.2
    (IsInducedFunctorIso.restrict_left hY')
  obtain ⟨η, hη⟩ := IsAssociatorIso.exists_hom cP.isRelativeDeligneProduct
    cX.isRelativeDeligneProduct X'.isFiniteAbelian.abelian
    (fun γ => M₁₂.rightAction_bilinear.1 γ) (fun α => X.leftAction_bilinear.1 α)
    (fun d => X.rightAction_bilinear.1 d) (fun α => X'.leftAction_bilinear.1 α)
    (fun d => X'.rightAction_bilinear.1 d) h₂ h₁
  let l₁ : 𝟙 X ≫ FX ≅ FX := Bicategory.leftUnitor _
  let l₂ : FX ≫ 𝟙 X' ≅ FX := Bicategory.rightUnitor _
  obtain ⟨b, hb⟩ := hX.exists_eq_smul_of_isEquivalence hFX (l₁.inv ≫ η ≫ l₂.hom)
  let L := fun m n x => FX.toFunctor.mapIso (e.iso m n x) ≪≫
    θY m ((cQ.functor.functor.obj n).obj x) ≪≫
      (cY'.functor.functor.obj (F₁.toFunctor.obj m)).mapIso (θQ n x)
  let R := fun m n x => θX ((cP.functor.functor.obj m).obj n) x ≪≫
    (cX'.functor.functor.mapIso (θP m n)).app (F₃.toFunctor.obj x) ≪≫
      e'.iso (F₁.toFunctor.obj m) (F₂.toFunctor.obj n) (F₃.toFunctor.obj x)
  have key : ∀ m n x, (L m n x).hom = b • (R m n x).hom := fun m n x => by
    have h := hb ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x)
    have h' : 𝟙 _ ≫ η.1.app _ ≫ 𝟙 _ = b • 𝟙 (FX.toFunctor.obj
        ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x)) := h
    rw [hη m n x] at h'
    rw [← cancel_mono (R m n x).inv, Linear.smul_comp, Iso.hom_inv_id, ← h']
    change _ = 𝟙 _ ≫ ((FX.toFunctor.map (e.iso m n x).hom ≫ (θY m _).hom ≫
        (cY'.functor.functor.obj (F₁.toFunctor.obj m)).map (θQ n x).hom) ≫
      (e'.iso _ _ _).inv ≫ (cX'.functor.functor.map (θP m n).inv).app (F₃.toFunctor.obj x) ≫
        (θX _ x).inv) ≫ 𝟙 _
    simp [L, R]
  obtain ⟨p, hp⟩ := hX.exists_not_isZero
  obtain ⟨q, x, π, hπ⟩ := cX.exists_epi_pure p
  obtain ⟨m, n, π', hπ'⟩ := cP.exists_epi_pure q
  have := cX.epi_map_app π' x
  have hne : b ≠ 0 := fun h => hp <| IsZero.of_epi
    ((cX.functor.functor.map π').app x ≫ π) ((IsZero.iff_id_eq_zero _).2 (by
      obtain ⟨_, -, -⟩ := FX.isRightExactLinear
      apply FX.toFunctor.map_injective
      rw [CategoryTheory.Functor.map_id, ← (L m n x).hom_inv_id, key m n x, h, zero_smul,
        zero_comp, FX.toFunctor.map_zero]))
  exact ⟨Units.mk0 b hne, key⟩

/-- Through comparisons of the composites, two associativity isomorphisms with invertible
target differ by a scalar. -/
theorem AssocIso.exists_change_scalar [Simple (𝟙_ C.carrier)]
    [Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))]
    {cP' : Composite M₁ M₂ M₁₂} {cX' : Composite M₁₂ M₃ X} {cQ' : Composite M₂ M₃ M₂₃}
    {cY' : Composite M₁ M₂₃ X} (hX : X.IsInvertible) (e : AssocIso cP cX cQ cY)
    (e' : AssocIso cP' cX' cQ' cY')
    (θP : ∀ u v, (cP.functor.functor.obj u).obj v ≅ (cP'.functor.functor.obj u).obj v)
    (hP : cP.IsInducedIso cP' (𝟙 M₁) (𝟙 M₂) (𝟙 M₁₂) θP)
    (θX : ∀ u v, (cX.functor.functor.obj u).obj v ≅ (cX'.functor.functor.obj u).obj v)
    (hXi : cX.IsInducedIso cX' (𝟙 M₁₂) (𝟙 M₃) (𝟙 X) θX)
    (θQ : ∀ u v, (cQ.functor.functor.obj u).obj v ≅ (cQ'.functor.functor.obj u).obj v)
    (hQ : cQ.IsInducedIso cQ' (𝟙 M₂) (𝟙 M₃) (𝟙 M₂₃) θQ)
    (θY : ∀ u v, (cY.functor.functor.obj u).obj v ≅ (cY'.functor.functor.obj u).obj v)
    (hY : cY.IsInducedIso cY' (𝟙 M₁) (𝟙 M₂₃) (𝟙 X) θY) :
    ∃ β : kˣ, ∀ m n x,
      (e.iso m n x).hom ≫ (θY m ((cQ.functor.functor.obj n).obj x)).hom ≫
          (cY'.functor.functor.obj m).map (θQ n x).hom =
        (β : k) • ((θX ((cP.functor.functor.obj m).obj n) x).hom ≫
          (cX'.functor.functor.map (θP m n).hom).app x ≫ (e'.iso m n x).hom) :=
  exists_change_scalar_of_isEquivalence (F₁ := 𝟙 M₁) (F₂ := 𝟙 M₂) (F₃ := 𝟙 M₃) (F₁₂ := 𝟙 M₁₂)
    (F₂₃ := 𝟙 M₂₃) (FX := 𝟙 X) (inferInstanceAs (𝟭 X.carrier).IsEquivalence) hX e e'
    θP hP θX hXi θQ hQ θY hY

end Change

variable {G : Type t} [Group G] {M M' : G → FinBimodCat k C C}
  {t : ∀ {g h m : G}, g * h = m → Composite (M g) (M h) (M m)}
  {t' : ∀ {g h m : G}, g * h = m → Composite (M' g) (M' h) (M' m)}
  {a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m), AssocIso (t p) (t p') (t q) (t q')}
  {a' : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m), AssocIso (t' p) (t' p') (t' q) (t' q')}
  {z z' : G → G → G → G → kˣ}

/-- Through comparisons along equivalences of the families, the associativity isomorphisms differ
by scalars depending on the three degrees alone. -/
theorem exists_change_scalar_family [Simple (𝟙_ C.carrier)]
    [Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))]
    (hM : ∀ g, (M g).IsInvertible) (Φ : ∀ g, M g ⟶ M' g)
    (hΦ : ∀ g, (Φ g).toFunctor.IsEquivalence)
    (θ : ∀ {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier),
      (Φ m).toFunctor.obj (((t p).functor.functor.obj u).obj v) ≅
        ((t' p).functor.functor.obj ((Φ g).toFunctor.obj u)).obj ((Φ h).toFunctor.obj v))
    (hθ : ∀ {g h m : G} (p : g * h = m),
      (t p).IsInducedIso (t' p) (Φ g) (Φ h) (Φ m) (θ p)) :
    ∃ β : G → G → G → kˣ, ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
      (p' : gh * l = m) (q' : g * hl = m) (u : (M g).carrier) (v : (M h).carrier)
      (r : (M l).carrier),
      (Φ m).toFunctor.map ((a p q p' q').iso u v r).hom ≫
          (θ q' u (((t q).functor.functor.obj v).obj r)).hom ≫
            ((t' q').functor.functor.obj ((Φ g).toFunctor.obj u)).map (θ q v r).hom =
        (β g h l : k) • ((θ p' (((t p).functor.functor.obj u).obj v) r).hom ≫
          ((t' p').functor.functor.map (θ p u v).hom).app ((Φ l).toFunctor.obj r) ≫
            ((a' p q p' q').iso ((Φ g).toFunctor.obj u) ((Φ h).toFunctor.obj v)
              ((Φ l).toFunctor.obj r)).hom) := by
  have H : ∀ g h l : G, ∃ β : kˣ, ∀ m n x, _ = (β : k) • _ := fun g h l =>
    AssocIso.exists_change_scalar_of_isEquivalence (hΦ _) (hM _)
      (a (rfl : g * h = g * h) (rfl : h * l = h * l) rfl (mul_assoc g h l).symm)
      (a' rfl rfl rfl (mul_assoc g h l).symm) _ (hθ _) _ (hθ _) _ (hθ _) _ (hθ _)
  choose β hβ using H
  refine ⟨β, fun {g h l gh hl m} p q p' q' u v r => ?_⟩
  subst p q p'
  exact hβ g h l u v r

/-- Scalars between associativity isomorphisms over equivalent families change pentagon scalars
by their differential. -/
theorem IsPentagonScalar.eq_mul_differential [Simple (𝟙_ C.carrier)]
    [Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))]
    (hM : ∀ g, (M g).IsInvertible) (hz : IsPentagonScalar t a z)
    (hz' : IsPentagonScalar t' a' z') (Φ : ∀ g, M g ⟶ M' g)
    (hΦ : ∀ g, (Φ g).toFunctor.IsEquivalence)
    (θ : ∀ {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier),
      (Φ m).toFunctor.obj (((t p).functor.functor.obj u).obj v) ≅
        ((t' p).functor.functor.obj ((Φ g).toFunctor.obj u)).obj ((Φ h).toFunctor.obj v))
    (hθ : ∀ {g h m : G} (p : g * h = m),
      (t p).IsInducedIso (t' p) (Φ g) (Φ h) (Φ m) (θ p))
    (β : G → G → G → kˣ)
    (hβ : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) (u : (M g).carrier) (v : (M h).carrier) (r : (M l).carrier),
      (Φ m).toFunctor.map ((a p q p' q').iso u v r).hom ≫
          (θ q' u (((t q).functor.functor.obj v).obj r)).hom ≫
            ((t' q').functor.functor.obj ((Φ g).toFunctor.obj u)).map (θ q v r).hom =
        (β g h l : k) • ((θ p' (((t p).functor.functor.obj u).obj v) r).hom ≫
          ((t' p').functor.functor.map (θ p u v).hom).app ((Φ l).toFunctor.obj r) ≫
            ((a' p q p' q').iso ((Φ g).toFunctor.obj u) ((Φ h).toFunctor.obj v)
              ((Φ l).toFunctor.obj r)).hom))
    (g h l n : G) :
    z' g h l n * (β g h (l * n) * β (g * h) l n) =
      z g h l n * (β h l n * β g (h * l) n * β g h l) := by
  have θ₁ : ∀ {g h m : G} (p : g * h = m) {u u' : (M g).carrier} (f : u ⟶ u')
      (v : (M h).carrier),
      (Φ m).toFunctor.map (((t p).functor.functor.map f).app v) ≫ (θ p u' v).hom =
        (θ p u v).hom ≫ ((t' p).functor.functor.map ((Φ g).toFunctor.map f)).app
          ((Φ h).toFunctor.obj v) := fun {g h m} p {u u'} f v => by
    simpa using (hθ p).1 f (𝟙 v)
  have θ₂ : ∀ {g h m : G} (p : g * h = m) (u : (M g).carrier) {v v' : (M h).carrier}
      (f : v ⟶ v'), (Φ m).toFunctor.map (((t p).functor.functor.obj u).map f) ≫ (θ p u v').hom =
        (θ p u v).hom ≫ ((t' p).functor.functor.obj ((Φ g).toFunctor.obj u)).map
          ((Φ h).toFunctor.map f) := fun {g h m} p u {v v'} f => by
    simpa using (hθ p).1 (𝟙 u) f
  obtain ⟨gh, p₁⟩ : ∃ x, g * h = x := ⟨_, rfl⟩
  obtain ⟨hl, p₂⟩ : ∃ x, h * l = x := ⟨_, rfl⟩
  obtain ⟨ln, p₃⟩ : ∃ x, l * n = x := ⟨_, rfl⟩
  obtain ⟨ghl, p₄⟩ : ∃ x, gh * l = x := ⟨_, rfl⟩
  obtain ⟨hln, p₆⟩ : ∃ x, hl * n = x := ⟨_, rfl⟩
  obtain ⟨m, p₈⟩ : ∃ x, ghl * n = x := ⟨_, rfl⟩
  have p₅ : g * hl = ghl := by simp only [← p₁, ← p₂, ← p₄, mul_assoc]
  have p₇ : h * ln = hln := by simp only [← p₂, ← p₃, ← p₆, mul_assoc]
  have p₉ : gh * ln = m := by simp only [← p₁, ← p₃, ← p₄, ← p₈, mul_assoc]
  have p₁₀ : g * hln = m := by simp only [← p₁, ← p₂, ← p₄, ← p₆, ← p₈, mul_assoc]
  rw [p₁, p₂, p₃]
  obtain ⟨A, B, Γ, D, hne⟩ := exists_quad_not_isZero (t := t) hM p₁ p₄ p₈
  let AB := ((t p₁).functor.functor.obj A).obj B
  let BC := ((t p₂).functor.functor.obj B).obj Γ
  let CD := ((t p₃).functor.functor.obj Γ).obj D
  let A₀ := (Φ g).toFunctor.obj A
  let B₀ := (Φ h).toFunctor.obj B
  let Γ₀ := (Φ l).toFunctor.obj Γ
  let D₀ := (Φ n).toFunctor.obj D
  let W := θ p₈ (((t p₄).functor.functor.obj AB).obj Γ) D ≪≫
    ((t' p₈).functor.functor.mapIso (θ p₄ AB Γ)).app D₀ ≪≫
      ((t' p₈).functor.functor.mapIso (((t' p₄).functor.functor.mapIso (θ p₁ A B)).app Γ₀)).app D₀
  let A' := ((t' p₁).functor.functor.obj A₀).obj B₀
  let BC' := ((t' p₂).functor.functor.obj B₀).obj Γ₀
  let CD' := ((t' p₃).functor.functor.obj Γ₀).obj D₀
  let bot' := ((t' p₈).functor.functor.mapIso ((a' p₁ p₂ p₄ p₅).iso A₀ B₀ Γ₀)).app D₀ ≪≫
    (a' p₅ p₆ p₈ p₁₀).iso A₀ BC' D₀ ≪≫
      ((t' p₁₀).functor.functor.obj A₀).mapIso ((a' p₂ p₃ p₆ p₇).iso B₀ Γ₀ D₀)
  let Wend := (θ p₁₀ A (((t p₇).functor.functor.obj B).obj CD)).hom ≫
    ((t' p₁₀).functor.functor.obj A₀).map (θ p₇ B CD).hom ≫
      ((t' p₁₀).functor.functor.obj A₀).map (((t' p₇).functor.functor.obj B₀).map (θ p₃ Γ D).hom)
  let TOP := (Φ m).toFunctor.map
    (((a p₄ p₃ p₈ p₉).iso AB Γ D).hom ≫ ((a p₁ p₇ p₉ p₁₀).iso A B CD).hom)
  let TOP' := ((a' p₄ p₃ p₈ p₉).iso A' Γ₀ D₀).hom ≫ ((a' p₁ p₇ p₉ p₁₀).iso A₀ B₀ CD').hom
  have h₁ : TOP ≫ Wend = ((β g h ln * β gh l n : kˣ) : k) • (W.hom ≫ TOP') := by
    simp only [TOP, TOP', Wend, Functor.map_comp, Category.assoc]
    rw [reassoc_of% hβ p₁ p₇ p₉ p₁₀ A B CD]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [← AssocIso.naturality₃, ← (((t' p₉).functor.functor.map
      (θ p₁ A B).hom).naturality_assoc (θ p₃ Γ D).hom), reassoc_of% hβ p₄ p₃ p₈ p₉ AB Γ D]
    simp only [Linear.smul_comp, smul_smul, Category.assoc, W, AB, A', CD', A₀, B₀, Γ₀, D₀,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, AssocIso.naturality₁_assoc, Units.val_mul]
  have h₂ : TOP ≫ Wend = ((z g h l n * (β h l n * β g hl n * β g h l) : kˣ) : k) •
      (W.hom ≫ bot'.hom) := by
    obtain ⟨_, _, -⟩ := (Φ m).isRightExactLinear
    have r := hz p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ A B Γ D
    have s := congrArg ((t' p₁₀).functor.functor.obj A₀).map (hβ p₂ p₃ p₆ p₇ B Γ D)
    have s' := congrArg (fun f => ((t' p₈).functor.functor.map f).app D₀) (hβ p₁ p₂ p₄ p₅ A B Γ)
    simp only [Functor.map_comp, NatTrans.comp_app, Composite.map_smul_right,
      Composite.map_smul_left] at s s'
    simp only [TOP, Wend]
    rw [r, Functor.map_smul]
    simp only [Functor.map_comp, Linear.smul_comp, Category.assoc]
    rw [reassoc_of% θ₂ p₁₀ A ((a p₂ p₃ p₆ p₇).iso B Γ D).hom, s]
    simp only [Linear.comp_smul, smul_smul]
    rw [reassoc_of% hβ p₅ p₆ p₈ p₁₀ A BC D]
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc]
    rw [reassoc_of% θ₁ p₈ ((a p₁ p₂ p₄ p₅).iso A B Γ).hom D, ← AssocIso.naturality₂_assoc,
      reassoc_of% s']
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc, W, bot', BC',
      A₀, B₀, Γ₀, D₀, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Units.val_mul]
    congr 1
    ring
  have h₃ : TOP' = (z' g h l n : k) • bot'.hom :=
    hz' p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ A₀ B₀ Γ₀ D₀
  rw [h₃, Linear.comp_smul, smul_smul] at h₁
  have hne' : ¬ IsZero ((Φ m).toFunctor.obj (((t p₈).functor.functor.obj
      (((t p₄).functor.functor.obj AB).obj Γ)).obj D)) := fun h' => hne (by
    obtain ⟨_, _, -⟩ := (Φ m).isRightExactLinear
    have := hΦ m
    exact (IsZero.iff_id_eq_zero _).2 ((Φ m).toFunctor.map_injective (by
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]
      exact (IsZero.iff_id_eq_zero _).1 h')))
  refine Units.ext ?_
  rw [Units.val_mul, mul_comm]
  exact smul_iso_hom_injective hne' (W ≪≫ bot') (h₁.symm.trans h₂)

/-- Pentagon scalars of two choices over equivalent families differ by a differential. -/
theorem IsPentagonScalar.exists_eq_mul_differential [Simple (𝟙_ C.carrier)]
    [Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))]
    (hM : ∀ g, (M g).IsInvertible) (hz : IsPentagonScalar t a z)
    (hz' : IsPentagonScalar t' a' z') (Φ : ∀ g, M g ⟶ M' g)
    (hΦ : ∀ g, (Φ g).toFunctor.IsEquivalence)
    (θ : ∀ {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier),
      (Φ m).toFunctor.obj (((t p).functor.functor.obj u).obj v) ≅
        ((t' p).functor.functor.obj ((Φ g).toFunctor.obj u)).obj ((Φ h).toFunctor.obj v))
    (hθ : ∀ {g h m : G} (p : g * h = m),
      (t p).IsInducedIso (t' p) (Φ g) (Φ h) (Φ m) (θ p)) :
    ∃ β : G → G → G → kˣ, ∀ g h l n,
      z' g h l n * (β g h (l * n) * β (g * h) l n) =
        z g h l n * (β h l n * β g (h * l) n * β g h l) := by
  obtain ⟨β, hβ⟩ := exists_change_scalar_family (a := a) (a' := a') hM Φ hΦ @θ @hθ
  exact ⟨β, hz.eq_mul_differential hM hz' Φ hΦ @θ @hθ β @hβ⟩

end BimodClass

end TensorCat

end
