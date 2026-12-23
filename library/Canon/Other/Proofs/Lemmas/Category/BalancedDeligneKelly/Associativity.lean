import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Family
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule

/-!
# Associativity of balanced Deligne–Kelly products

Let `X` be the balanced product of `M` and `N` over `A`, let `Y` be that of `N` and `R` over `E`,
where `A` and `E` act compatibly on `N`, and let `T` be the balanced product of `X` and `R` over
`E`. A balanced functor `M × Y ⥤ T` which agrees with the iterated product on triples, compatibly
with both balancings, exhibits `T` as the balanced product of `M` and `Y` over `A`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u₁ u₂ u u'

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {E : Type u₂} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N] [MonoidalRightAction E N] [BimoduleCategory k A E N]
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalLeftAction E R]

namespace BalancedFunctor

section Comparisons

variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalRightAction E X]
  {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction A Y]

/-- Coherent comparisons of an action of `E` on the values of a balanced functor with the action
on the second factor. -/
structure RightComparison (x : BalancedFunctor k A M N X) where
  /-- The comparison. -/
  iso (m : M) (n : N) (e : E) :
    (x.toFunctor.obj m).obj n ⊙ᵣ e ≅ (x.toFunctor.obj m).obj (n ⊙ᵣ e)
  /-- The comparison is natural in the object of `M`. -/
  naturality_left {m m' : M} (g : m ⟶ m') (n : N) (e : E) :
    (x.toFunctor.map g).app n ⊵ᵣ e ≫ (iso m' n e).hom =
      (iso m n e).hom ≫ (x.toFunctor.map g).app (n ⊙ᵣ e)
  /-- The comparison is natural in the object of `N`. -/
  naturality_middle (m : M) {n n' : N} (h : n ⟶ n') (e : E) :
    (x.toFunctor.obj m).map h ⊵ᵣ e ≫ (iso m n' e).hom =
      (iso m n e).hom ≫ (x.toFunctor.obj m).map (h ⊵ᵣ e)
  /-- The comparison is natural in the object of `E`. -/
  naturality_right (m : M) (n : N) {e e' : E} (f : e ⟶ e') :
    (x.toFunctor.obj m).obj n ⊴ᵣ f ≫ (iso m n e').hom =
      (iso m n e).hom ≫ (x.toFunctor.obj m).map (n ⊴ᵣ f)
  /-- The comparison respects the associativity constraints of the actions. -/
  assoc (m : M) (n : N) (e e' : E) :
    (iso m n (e ⊗ e')).hom ≫
        (x.toFunctor.obj m).map (MonoidalRightAction.actionAssocIso n e e').hom =
      (MonoidalRightAction.actionAssocIso ((x.toFunctor.obj m).obj n) e e').hom ≫
        (iso m n e).hom ⊵ᵣ e' ≫ (iso m (n ⊙ᵣ e) e').hom
  /-- The comparison respects the unit constraints of the actions. -/
  unit (m : M) (n : N) :
    (iso m n (𝟙_ E)).hom ≫
        (x.toFunctor.obj m).map (MonoidalRightAction.actionUnitIso n).hom =
      (MonoidalRightAction.actionUnitIso ((x.toFunctor.obj m).obj n)).hom
  /-- The comparison commutes with the balancing. -/
  balance_comm (m : M) (a : A) (n : N) (e : E) :
    (x.balance m a n).hom ⊵ᵣ e ≫ (iso m (a ⊙ₗ n) e).hom =
      (iso (m ⊙ᵣ a) n e).hom ≫ (x.balance m a (n ⊙ᵣ e)).hom ≫
        (x.toFunctor.obj m).map (BimoduleCategory.middle k a n e).inv

/-- Coherent comparisons of an action of `A` on the values of a balanced functor with the action
on the first factor. -/
structure LeftComparison (y : BalancedFunctor k E N R Y) where
  /-- The comparison. -/
  iso (a : A) (n : N) (r : R) :
    a ⊙ₗ (y.toFunctor.obj n).obj r ≅ (y.toFunctor.obj (a ⊙ₗ n)).obj r
  /-- The comparison is natural in the object of `A`. -/
  naturality_left {a a' : A} (f : a ⟶ a') (n : N) (r : R) :
    f ⊵ₗ (y.toFunctor.obj n).obj r ≫ (iso a' n r).hom =
      (iso a n r).hom ≫ (y.toFunctor.map (f ⊵ₗ n)).app r
  /-- The comparison is natural in the object of `N`. -/
  naturality_middle (a : A) {n n' : N} (g : n ⟶ n') (r : R) :
    a ⊴ₗ (y.toFunctor.map g).app r ≫ (iso a n' r).hom =
      (iso a n r).hom ≫ (y.toFunctor.map (a ⊴ₗ g)).app r
  /-- The comparison is natural in the object of `R`. -/
  naturality_right (a : A) (n : N) {r r' : R} (h : r ⟶ r') :
    a ⊴ₗ (y.toFunctor.obj n).map h ≫ (iso a n r').hom =
      (iso a n r).hom ≫ (y.toFunctor.obj (a ⊙ₗ n)).map h
  /-- The comparison respects the associativity constraints of the actions. -/
  assoc (a a' : A) (n : N) (r : R) :
    (iso (a ⊗ a') n r).hom ≫
        (y.toFunctor.map (MonoidalLeftAction.actionAssocIso a a' n).hom).app r =
      (MonoidalLeftAction.actionAssocIso a a' ((y.toFunctor.obj n).obj r)).hom ≫
        a ⊴ₗ (iso a' n r).hom ≫ (iso a (a' ⊙ₗ n) r).hom
  /-- The comparison respects the unit constraints of the actions. -/
  unit (n : N) (r : R) :
    (iso (𝟙_ A) n r).hom ≫
        (y.toFunctor.map (MonoidalLeftAction.actionUnitIso n).hom).app r =
      (MonoidalLeftAction.actionUnitIso ((y.toFunctor.obj n).obj r)).hom
  /-- The comparison commutes with the balancing. -/
  balance_comm (a : A) (n : N) (e : E) (r : R) :
    a ⊴ₗ (y.balance n e r).hom ≫ (iso a n (e ⊙ₗ r)).hom =
      (iso a (n ⊙ᵣ e) r).hom ≫
        (y.toFunctor.map (BimoduleCategory.middle k a n e).inv).app r ≫
          (y.balance (a ⊙ₗ n) e r).hom

variable {T : Type u'} [Category.{v} T] [Preadditive T] [Linear k T]

/-- An identification on triples of the iterated balanced functor `t (x m n) r` with
`s m (y n r)`, compatible with the balancings over `A` and over `E`. -/
structure TripleComparison {x : BalancedFunctor k A M N X} (ρ : x.RightComparison (E := E))
    {y : BalancedFunctor k E N R Y} (l : y.LeftComparison (A := A))
    (t : BalancedFunctor k E X R T) (s : BalancedFunctor k A M Y T) where
  /-- The identification. -/
  iso (m : M) (n : N) (r : R) :
    (t.toFunctor.obj ((x.toFunctor.obj m).obj n)).obj r ≅
      (s.toFunctor.obj m).obj ((y.toFunctor.obj n).obj r)
  /-- The identification is natural in the object of `M`. -/
  naturality_left {m m' : M} (f : m ⟶ m') (n : N) (r : R) :
    (t.toFunctor.map ((x.toFunctor.map f).app n)).app r ≫ (iso m' n r).hom =
      (iso m n r).hom ≫ (s.toFunctor.map f).app _
  /-- The identification is natural in the object of `N`. -/
  naturality_middle (m : M) {n n' : N} (g : n ⟶ n') (r : R) :
    (t.toFunctor.map ((x.toFunctor.obj m).map g)).app r ≫ (iso m n' r).hom =
      (iso m n r).hom ≫ (s.toFunctor.obj m).map ((y.toFunctor.map g).app r)
  /-- The identification is natural in the object of `R`. -/
  naturality_right (m : M) (n : N) {r r' : R} (h : r ⟶ r') :
    (t.toFunctor.obj _).map h ≫ (iso m n r').hom =
      (iso m n r).hom ≫ (s.toFunctor.obj m).map ((y.toFunctor.obj n).map h)
  /-- The identification commutes with the balancings over `A`. -/
  balance_left (m : M) (a : A) (n : N) (r : R) :
    (t.toFunctor.map (x.balance m a n).hom).app r ≫ (iso m (a ⊙ₗ n) r).hom =
      (iso (m ⊙ᵣ a) n r).hom ≫ (s.balance m a ((y.toFunctor.obj n).obj r)).hom ≫
        (s.toFunctor.obj m).map (l.iso a n r).hom
  /-- The identification commutes with the balancings over `E`. -/
  balance_right (m : M) (n : N) (e : E) (r : R) :
    (t.balance ((x.toFunctor.obj m).obj n) e r).hom ≫ (iso m n (e ⊙ₗ r)).hom =
      (t.toFunctor.map (ρ.iso m n e).hom).app r ≫ (iso m (n ⊙ᵣ e) r).hom ≫
        (s.toFunctor.obj m).map (y.balance n e r).hom

end Comparisons

variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalRightAction E X]
  {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y] [MonoidalLeftAction A Y]
  {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T]
  {x : BalancedFunctor k A M N X} {ρ : x.RightComparison (E := E)}
  {y : BalancedFunctor k E N R Y} {l : y.LeftComparison (A := A)}
  {t : BalancedFunctor k E X R T} {s : BalancedFunctor k A M Y T}
  (θ : TripleComparison ρ l t s)
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]

section Test

variable (F : CocontinuousBalancedFunctor k A M Y L)

/-- The family, indexed by `R`, of balanced functors `(m, n) ↦ F m (y n r)`. -/
noncomputable def tripleFamily (hy : IsCocontinuousBilinear k y.toFunctor) :
    R ⥤ CocontinuousBalancedFunctor k A M N L where
  obj r :=
    ⟨{ toFunctor := F.obj.toFunctor ⋙ (Functor.whiskeringLeft N Y L).obj (y.toFunctor.flip.obj r)
       rightExactLinear_left := fun m => by
        have h := (hy.cocontinuousLinear_right r)
        obtain ⟨_, _, _⟩ := IsCocontinuousLinear.isRightExactLinear k h
        obtain ⟨_, _, _⟩ := F.obj.rightExactLinear_left m
        exact ⟨inferInstanceAs (y.toFunctor.flip.obj r ⋙ F.obj.toFunctor.obj m).Additive,
          inferInstanceAs ((y.toFunctor.flip.obj r ⋙ F.obj.toFunctor.obj m).Linear k),
          comp_preservesFiniteColimits (y.toFunctor.flip.obj r) (F.obj.toFunctor.obj m)⟩
       rightExactLinear_right := fun n => F.obj.rightExactLinear_right _
       balance := fun m a n => F.obj.balance m a ((y.toFunctor.obj n).obj r) ≪≫
         (F.obj.toFunctor.obj m).mapIso (l.iso a n r)
       balance_naturality_left := fun {m m'} f a n => by
        change (F.obj.toFunctor.map (f ⊵ᵣ a)).app ((y.toFunctor.obj n).obj r) ≫ _ ≫ _ =
          (_ ≫ _) ≫ (F.obj.toFunctor.map f).app ((y.toFunctor.obj (a ⊙ₗ n)).obj r)
        erw [reassoc_of% F.obj.balance_naturality_left f a ((y.toFunctor.obj n).obj r)]
        simp
       balance_naturality_middle := fun m {a a'} g n => by
        change (F.obj.toFunctor.map (m ⊴ᵣ g)).app ((y.toFunctor.obj n).obj r) ≫ _ ≫ _ =
          (_ ≫ _) ≫ (F.obj.toFunctor.obj m).map ((y.toFunctor.map (g ⊵ₗ n)).app r)
        erw [reassoc_of% F.obj.balance_naturality_middle m g ((y.toFunctor.obj n).obj r)]
        simp [← Functor.map_comp, l.naturality_left]
       balance_naturality_right := fun m a {n n'} h => by
        change (F.obj.toFunctor.obj (m ⊙ᵣ a)).map ((y.toFunctor.map h).app r) ≫ _ ≫ _ =
          (_ ≫ _) ≫ (F.obj.toFunctor.obj m).map ((y.toFunctor.map (a ⊴ₗ h)).app r)
        erw [reassoc_of% F.obj.balance_naturality_right m a ((y.toFunctor.map h).app r)]
        simp [← Functor.map_comp, l.naturality_middle]
       pentagon := fun m a a' n => by
        change (_ ≫ (F.obj.toFunctor.obj m).map (l.iso (a ⊗ a') n r).hom) ≫
            (F.obj.toFunctor.obj m).map
              ((y.toFunctor.map (MonoidalLeftAction.actionAssocIso a a' n).hom).app r) =
          (F.obj.toFunctor.map (MonoidalRightAction.actionAssocIso m a a').hom).app
              ((y.toFunctor.obj n).obj r) ≫ (_ ≫ _) ≫ (_ ≫ _)
        rw [Category.assoc, ← Functor.map_comp, l.assoc, Functor.map_comp, Functor.map_comp]
        erw [reassoc_of% F.obj.pentagon m a a' ((y.toFunctor.obj n).obj r),
          ← reassoc_of% F.obj.balance_naturality_right m a (l.iso a' n r).hom]
        simp
       triangle := fun m n => by
        change (_ ≫ (F.obj.toFunctor.obj m).map (l.iso (𝟙_ A) n r).hom) ≫
            (F.obj.toFunctor.obj m).map
              ((y.toFunctor.map (MonoidalLeftAction.actionUnitIso n).hom).app r) =
          (F.obj.toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app
              ((y.toFunctor.obj n).obj r)
        rw [Category.assoc, ← Functor.map_comp, l.unit]
        exact F.obj.triangle m _ },
      { cocontinuousLinear_left := fun m => by
          obtain ⟨_, _, _⟩ := hy.cocontinuousLinear_right r
          obtain ⟨_, _, _⟩ := F.property.cocontinuousLinear_left m
          exact ⟨inferInstanceAs (y.toFunctor.flip.obj r ⋙ F.obj.toFunctor.obj m).Additive,
            inferInstanceAs ((y.toFunctor.flip.obj r ⋙ F.obj.toFunctor.obj m).Linear k),
            inferInstanceAs (PreservesColimitsOfSize.{v, v}
              (y.toFunctor.flip.obj r ⋙ F.obj.toFunctor.obj m))⟩
        cocontinuousLinear_right := fun n => F.property.cocontinuousLinear_right _ }⟩
  map {r r'} h :=
    ObjectProperty.homMk
      { toNatTrans :=
          { app := fun m =>
              { app := fun n => (F.obj.toFunctor.obj m).map ((y.toFunctor.obj n).map h)
                naturality := fun n n' g => by
                  change (F.obj.toFunctor.obj m).map ((y.toFunctor.map g).app r) ≫ _ =
                    _ ≫ (F.obj.toFunctor.obj m).map ((y.toFunctor.map g).app r')
                  rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality] }
            naturality := fun m m' f => NatTrans.ext (funext fun n =>
              ((F.obj.toFunctor.map f).naturality ((y.toFunctor.obj n).map h)).symm) }
        comm := fun m a n => by
          change (_ ≫ _) ≫ (F.obj.toFunctor.obj m).map ((y.toFunctor.obj (a ⊙ₗ n)).map h) =
            (F.obj.toFunctor.obj (m ⊙ᵣ a)).map ((y.toFunctor.obj n).map h) ≫ (_ ≫ _)
          erw [reassoc_of% F.obj.balance_naturality_right m a ((y.toFunctor.obj n).map h)]
          simp [← Functor.map_comp, l.naturality_right] }
  map_id r := ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext
    (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => by
      change (F.obj.toFunctor.obj m).map ((y.toFunctor.obj n).map (𝟙 r)) = 𝟙 _
      simp))))
  map_comp f g := ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext
    (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => by
      change (F.obj.toFunctor.obj m).map ((y.toFunctor.obj n).map (f ≫ g)) =
        (F.obj.toFunctor.obj m).map _ ≫ (F.obj.toFunctor.obj m).map _
      simp))))

end Test

namespace TripleComparison

section Universal

variable [IsLocallyPresentable.{v} L] [Small.{max u (v + 1)} L]
  (hx : x.IsBalancedDeligneKellyProduct) (hy : y.IsBalancedDeligneKellyProduct)
  (ht : t.IsBalancedDeligneKellyProduct) (hs : IsCocontinuousBilinear k s.toFunctor)

/-- The inverse identification commutes with the balancings over `E`. -/
@[reassoc]
theorem balance_right_inv (m : M) (n : N) (e : E) (r : R) :
    (s.toFunctor.obj m).map (y.balance n e r).hom ≫ (θ.iso m n (e ⊙ₗ r)).inv =
      (θ.iso m (n ⊙ᵣ e) r).inv ≫ (t.toFunctor.map (ρ.iso m n e).inv).app r ≫
        (t.balance ((x.toFunctor.obj m).obj n) e r).hom := by
  have h₁ : (t.toFunctor.map (ρ.iso m n e).inv).app r ≫
      (t.toFunctor.map (ρ.iso m n e).hom).app r = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp]; simp
  rw [Iso.eq_inv_comp, ← cancel_mono (θ.iso m n (e ⊙ₗ r)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [θ.balance_right, reassoc_of% h₁]

/-- The inverse identification commutes with the balancings over `A`. -/
@[reassoc]
theorem balance_left_inv (m : M) (a : A) (n : N) (r : R) :
    (s.balance m a ((y.toFunctor.obj n).obj r)).hom ≫ (s.toFunctor.obj m).map (l.iso a n r).hom =
      (θ.iso (m ⊙ᵣ a) n r).inv ≫ (t.toFunctor.map (x.balance m a n).hom).app r ≫
        (θ.iso m (a ⊙ₗ n) r).hom := by
  rw [θ.balance_left, Iso.inv_hom_id_assoc]

include θ hx ht in
/-- Transformations out of `T` agree as soon as they agree on the values of `s`. -/
theorem postcomp_faithful : (cocontinuousPostcomp hs L).Faithful where
  map_injective {G G'} η η' h := by
    have hη : ∀ m z, η.hom.app ((s.toFunctor.obj m).obj z) =
        η'.hom.app ((s.toFunctor.obj m).obj z) := fun m z =>
      congrArg (fun q => ((BalancedTransformation.toNatTrans q.hom).app m).app z) h
    refine ObjectProperty.hom_ext _ (ht.natTrans_ext G.property G'.property fun p r => ?_)
    obtain ⟨_, _, _⟩ := ht.isCocontinuousBilinear.cocontinuousLinear_right r
    obtain ⟨_, _, _⟩ := G.property
    obtain ⟨_, _, _⟩ := G'.property
    refine congr_app (hx.natTrans_ext (F := t.toFunctor.flip.obj r ⋙ G.obj)
      (G := t.toFunctor.flip.obj r ⋙ G'.obj) ⟨inferInstance, inferInstance, inferInstance⟩
      ⟨inferInstance, inferInstance, inferInstance⟩
      (α := Functor.whiskerLeft _ η.hom) (β := Functor.whiskerLeft _ η'.hom) fun m n => ?_) p
    change η.hom.app _ = η'.hom.app _
    rw [← cancel_mono (G'.obj.map (θ.iso m n r).hom), ← η.hom.naturality, ← η'.hom.naturality, hη]

include θ hx hy ht in
/-- A balanced transformation on the values of `s` extends to a transformation out of `T`. -/
theorem postcomp_full (hρ : ∀ e : E, IsCocontinuousLinear k
    (MonoidalRightAction.actionRight X e)) : (cocontinuousPostcomp hs L).Full where
  map_surjective {G G'} τ := by
    let ψ : ∀ m z, G.obj.obj ((s.toFunctor.obj m).obj z) ⟶
        G'.obj.obj ((s.toFunctor.obj m).obj z) := fun m z =>
      ((BalancedTransformation.toNatTrans τ.hom).app m).app z
    have ψ₁ : ∀ {m m' : M} (f : m ⟶ m') z, G.obj.map ((s.toFunctor.map f).app z) ≫ ψ m' z =
        ψ m z ≫ G'.obj.map ((s.toFunctor.map f).app z) := fun f z =>
      congr_app ((BalancedTransformation.toNatTrans τ.hom).naturality f) z
    have ψ₂ : ∀ m {z z' : Y} (f : z ⟶ z'), G.obj.map ((s.toFunctor.obj m).map f) ≫ ψ m z' =
        ψ m z ≫ G'.obj.map ((s.toFunctor.obj m).map f) := fun m _ _ f =>
      ((BalancedTransformation.toNatTrans τ.hom).app m).naturality f
    have ψ₃ : ∀ m a z, G.obj.map (s.balance m a z).hom ≫ ψ m (a ⊙ₗ z) =
        ψ (m ⊙ᵣ a) z ≫ G'.obj.map (s.balance m a z).hom := τ.hom.comm
    let φ : ∀ m n r, G.obj.obj ((t.toFunctor.obj ((x.toFunctor.obj m).obj n)).obj r) ⟶
        G'.obj.obj ((t.toFunctor.obj ((x.toFunctor.obj m).obj n)).obj r) := fun m n r =>
      G.obj.map (θ.iso m n r).hom ≫ ψ m _ ≫ G'.obj.map (θ.iso m n r).inv
    have cocont : ∀ (K : CocontinuousLinearFunctor k T L) (r : R),
        IsCocontinuousLinear k (t.toFunctor.flip.obj r ⋙ K.obj) := fun K r => by
      obtain ⟨_, _, _⟩ := ht.isCocontinuousBilinear.cocontinuousLinear_right r
      obtain ⟨_, _, _⟩ := K.property
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    have inv₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (r : R), (s.toFunctor.map f).app _ ≫
        (θ.iso m' n r).inv = (θ.iso m n r).inv ≫
          (t.toFunctor.map ((x.toFunctor.map f).app n)).app r := fun f n r => by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, θ.naturality_left]
    have inv₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') (r : R),
        (s.toFunctor.obj m).map ((y.toFunctor.map g).app r) ≫ (θ.iso m n' r).inv =
          (θ.iso m n r).inv ≫ (t.toFunctor.map ((x.toFunctor.obj m).map g)).app r :=
      fun m _ _ g r => by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, θ.naturality_middle]
    have inv₃ : ∀ (m : M) (n : N) {r r' : R} (h : r ⟶ r'),
        (s.toFunctor.obj m).map ((y.toFunctor.obj n).map h) ≫ (θ.iso m n r').inv =
          (θ.iso m n r).inv ≫ (t.toFunctor.obj _).map h := fun m n _ _ h => by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, θ.naturality_right]
    choose α hα using fun r => hx.exists_natTrans (cocont G r) (cocont G' r) (fun m n => φ m n r)
      (fun {m m'} f n => by
        dsimp [φ]
        simp only [Category.assoc, ← Functor.map_comp_assoc, θ.naturality_left]
        rw [Functor.map_comp_assoc, reassoc_of% ψ₁, ← Functor.map_comp, ← Functor.map_comp, inv₁])
      (fun m {n n'} g => by
        dsimp [φ]
        simp only [Category.assoc, ← Functor.map_comp_assoc, θ.naturality_middle]
        rw [Functor.map_comp_assoc, reassoc_of% ψ₂, ← Functor.map_comp, ← Functor.map_comp, inv₂])
      (fun m a n => by
        dsimp [φ]
        simp only [Category.assoc, ← Functor.map_comp_assoc, θ.balance_left]
        simp only [Functor.map_comp, Category.assoc]
        rw [reassoc_of% ψ₂, reassoc_of% ψ₃, ← Functor.map_comp, ← Functor.map_comp,
          ← Functor.map_comp, θ.balance_left_inv_assoc, Iso.hom_inv_id, Category.comp_id])
    have αr : ∀ {r r' : R} (h : r ⟶ r') p, G.obj.map ((t.toFunctor.obj p).map h) ≫ (α r').app p =
        (α r).app p ≫ G'.obj.map ((t.toFunctor.obj p).map h) := fun {r r'} h p => by
      refine hx.hom_ext (cocont G r) (cocont G' r')
        (fun p => G.obj.map ((t.toFunctor.obj p).map h) ≫ (α r').app p)
        (fun p => (α r).app p ≫ G'.obj.map ((t.toFunctor.obj p).map h))
        (fun {p p'} u => ?_) (fun {p p'} u => ?_) (fun m n => ?_) p
      · have := (α r').naturality u
        dsimp at this ⊢
        rw [← Functor.map_comp_assoc, ← (t.toFunctor.map u).naturality h, Functor.map_comp_assoc,
          this, Category.assoc]
      · have := (α r).naturality u
        dsimp at this ⊢
        rw [reassoc_of% this]
        simp [← Functor.map_comp]
      · dsimp
        rw [hα, hα]
        dsimp [φ]
        simp only [Category.assoc, ← Functor.map_comp_assoc, θ.naturality_right]
        rw [Functor.map_comp_assoc, reassoc_of% ψ₂, ← Functor.map_comp, ← Functor.map_comp, inv₃]
    have αE : ∀ p e r, G.obj.map (t.balance p e r).hom ≫ (α (e ⊙ₗ r)).app p =
        (α r).app (p ⊙ᵣ e) ≫ G'.obj.map (t.balance p e r).hom := fun p e r => by
      obtain ⟨_, _, _⟩ := hρ e
      obtain ⟨_, _, _⟩ := cocont G r
      refine hx.hom_ext (F := MonoidalRightAction.actionRight X e ⋙
          t.toFunctor.flip.obj r ⋙ G.obj) ⟨inferInstance, inferInstance, inferInstance⟩
        (cocont G' (e ⊙ₗ r))
        (fun p => G.obj.map (t.balance p e r).hom ≫ (α (e ⊙ₗ r)).app p)
        (fun p => (α r).app (p ⊙ᵣ e) ≫ G'.obj.map (t.balance p e r).hom)
        (fun {p p'} u => ?_) (fun {p p'} u => ?_) (fun m n => ?_) p
      · have := (α (e ⊙ₗ r)).naturality u
        dsimp at this
        change G.obj.map ((t.toFunctor.map (u ⊵ᵣ e)).app r) ≫ _ ≫ _ =
          (_ ≫ _) ≫ G'.obj.map ((t.toFunctor.map u).app (e ⊙ₗ r))
        erw [← Functor.map_comp_assoc, t.balance_naturality_left, Functor.map_comp_assoc, this]
        exact (Category.assoc _ _ _).symm
      · have := (α r).naturality (u ⊵ᵣ e)
        dsimp at this
        change G.obj.map ((t.toFunctor.map (u ⊵ᵣ e)).app r) ≫ _ ≫ _ =
          (_ ≫ _) ≫ G'.obj.map ((t.toFunctor.map u).app (e ⊙ₗ r))
        erw [reassoc_of% this, ← Functor.map_comp, t.balance_naturality_left, Functor.map_comp]
        simp
      · have hn := (α r).naturality (ρ.iso m n e).inv
        dsimp at hn ⊢
        have e₁ : G.obj.map ((t.toFunctor.map (ρ.iso m n e).hom).app r) ≫
            G.obj.map ((t.toFunctor.map (ρ.iso m n e).inv).app r) = 𝟙 _ := by
          rw [← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp]; simp
        have hn' : (α r).app ((x.toFunctor.obj m).obj n ⊙ᵣ e) =
            G.obj.map ((t.toFunctor.map (ρ.iso m n e).hom).app r) ≫
              (α r).app ((x.toFunctor.obj m).obj (n ⊙ᵣ e)) ≫
                G'.obj.map ((t.toFunctor.map (ρ.iso m n e).inv).app r) := by
          rw [← hn, reassoc_of% e₁]
        rw [hn', hα, hα]
        dsimp [φ]
        simp only [Category.assoc]
        have e₂ := congrArg G.obj.map (θ.balance_right m n e r)
        simp only [Functor.map_comp] at e₂
        erw [reassoc_of% e₂, reassoc_of% ψ₂]
        simp only [← Functor.map_comp, θ.balance_right_inv]
        simp only [Functor.map_comp]
        erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        rfl
    obtain ⟨η, hη⟩ := ht.exists_natTrans G.property G'.property (fun p r => (α r).app p)
      (fun u r => (α r).naturality u) (fun p _ _ h => αr h p) αE
    refine ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext
      (NatTrans.ext (funext fun m => ?_)))⟩
    obtain ⟨_, _, _⟩ := hs.cocontinuousLinear_left m
    obtain ⟨_, _, _⟩ := G.property
    obtain ⟨_, _, _⟩ := G'.property
    refine hy.natTrans_ext (F := s.toFunctor.obj m ⋙ G.obj) (G := s.toFunctor.obj m ⋙ G'.obj)
      ⟨inferInstance, inferInstance, inferInstance⟩
      ⟨inferInstance, inferInstance, inferInstance⟩ fun n r => ?_
    change η.app _ = ψ m _
    rw [← cancel_epi (G.obj.map (θ.iso m n r).hom), η.naturality, hη, hα]
    simp [φ, ← Functor.map_comp]

end Universal

end TripleComparison

section Iterated

variable [IsLocallyPresentable.{v} L] [Small.{max u (v + 1)} L]

/-- A balanced functor out of `M` and `Y` is on triples an iterated balanced functor out of `X`
and `R`. -/
theorem exists_tripleComparison (hx : x.IsBalancedDeligneKellyProduct)
    (hy : IsCocontinuousBilinear k y.toFunctor)
    (hρ : ∀ e : E, IsCocontinuousLinear k (MonoidalRightAction.actionRight X e))
    (F : CocontinuousBalancedFunctor k A M Y L) :
    ∃ τ : BalancedFunctor k E X R L, IsCocontinuousBilinear k τ.toFunctor ∧
      Nonempty (TripleComparison ρ l τ F.obj) := by
  let Φ : R ⥤ CocontinuousBalancedFunctor k A M N L := tripleFamily (l := l) F hy
  let H := hx.liftFamily Φ
  have hH : ∀ r, IsCocontinuousLinear k (H.obj r) := hx.isCocontinuousLinear_liftFamily_obj Φ
  let i : ∀ m n r, (H.obj r).obj ((x.toFunctor.obj m).obj n) ≅
      (F.obj.toFunctor.obj m).obj ((y.toFunctor.obj n).obj r) := fun m n r =>
    hx.liftFamilyIso Φ r m n
  have i₁ : ∀ {m m' : M} (f : m ⟶ m') n r, (H.obj r).map ((x.toFunctor.map f).app n) ≫
      (i m' n r).hom = (i m n r).hom ≫ (F.obj.toFunctor.map f).app _ := fun f n r =>
    hx.liftFamilyIso_naturality_left Φ r f n
  have i₂ : ∀ m {n n' : N} (g : n ⟶ n') r, (H.obj r).map ((x.toFunctor.obj m).map g) ≫
      (i m n' r).hom = (i m n r).hom ≫ (F.obj.toFunctor.obj m).map ((y.toFunctor.map g).app r) :=
    fun m _ _ g r => hx.liftFamilyIso_naturality_right Φ r m g
  have i₃ : ∀ m n {r r' : R} (h : r ⟶ r'), (H.map h).app _ ≫ (i m n r').hom =
      (i m n r).hom ≫ (F.obj.toFunctor.obj m).map ((y.toFunctor.obj n).map h) := fun m n _ _ h =>
    hx.liftFamilyIso_naturality_param Φ h m n
  have iA : ∀ m a n r, (H.obj r).map (x.balance m a n).hom ≫ (i m (a ⊙ₗ n) r).hom =
      (i (m ⊙ᵣ a) n r).hom ≫ (F.obj.balance m a ((y.toFunctor.obj n).obj r)).hom ≫
        (F.obj.toFunctor.obj m).map (l.iso a n r).hom := fun m a n r =>
    hx.liftFamilyIso_balance Φ r m a n
  have hflip : ∀ p, IsCocontinuousLinear k (H.flip.obj p) :=
    hx.isCocontinuousLinear_liftFamily_flip Φ
      (fun m n => y.toFunctor.obj n ⋙ F.obj.toFunctor.obj m)
      (fun m n => by
        obtain ⟨_, _, _⟩ := hy.cocontinuousLinear_left n
        obtain ⟨_, _, _⟩ := F.property.cocontinuousLinear_left m
        exact ⟨inferInstance, inferInstance, inferInstance⟩)
      (fun r m n => i m n r) (fun h m n => i₃ m n h)
  have hact : ∀ e r, IsCocontinuousLinear k (MonoidalRightAction.actionRight X e ⋙ H.obj r) :=
    fun e r => by
      obtain ⟨_, _, _⟩ := hρ e
      obtain ⟨_, _, _⟩ := hH r
      exact ⟨inferInstance, inferInstance, inferInstance⟩
  let b₀ : ∀ m n e r, (H.obj r).obj ((x.toFunctor.obj m).obj n ⊙ᵣ e) ≅
      (H.obj (e ⊙ₗ r)).obj ((x.toFunctor.obj m).obj n) := fun m n e r =>
    (H.obj r).mapIso (ρ.iso m n e) ≪≫ i m (n ⊙ᵣ e) r ≪≫
      (F.obj.toFunctor.obj m).mapIso (y.balance n e r) ≪≫ (i m n (e ⊙ₗ r)).symm
  have b₁ : ∀ {m m' : M} (f : m ⟶ m') n e r,
      (H.obj r).map ((x.toFunctor.map f).app n ⊵ᵣ e) ≫ (b₀ m' n e r).hom =
        (b₀ m n e r).hom ≫ (H.obj (e ⊙ₗ r)).map ((x.toFunctor.map f).app n) :=
    fun {m m'} f n e r => by
    dsimp [b₀]
    rw [← Functor.map_comp_assoc, ρ.naturality_left, Functor.map_comp_assoc,
      reassoc_of% i₁, ← NatTrans.naturality_assoc]
    simp only [Category.assoc]
    congr 3
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, i₁]
  have b₂ : ∀ m {n n' : N} (g : n ⟶ n') e r,
      (H.obj r).map ((x.toFunctor.obj m).map g ⊵ᵣ e) ≫ (b₀ m n' e r).hom =
        (b₀ m n e r).hom ≫ (H.obj (e ⊙ₗ r)).map ((x.toFunctor.obj m).map g) :=
    fun m {n n'} g e r => by
    dsimp [b₀]
    rw [← Functor.map_comp_assoc, ρ.naturality_middle, Functor.map_comp_assoc,
      reassoc_of% i₂, ← Functor.map_comp_assoc, y.balance_naturality_left, Functor.map_comp_assoc]
    simp only [Category.assoc]
    congr 3
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, i₂]
  have b₃ : ∀ m a n e r,
      (H.obj r).map ((x.balance m a n).hom ⊵ᵣ e) ≫ (b₀ m (a ⊙ₗ n) e r).hom =
        (b₀ (m ⊙ᵣ a) n e r).hom ≫ (H.obj (e ⊙ₗ r)).map (x.balance m a n).hom := fun m a n e r => by
    dsimp [b₀]
    have h₄ : (F.obj.toFunctor.obj m).map (l.iso a n (e ⊙ₗ r)).hom ≫
        (i m (a ⊙ₗ n) (e ⊙ₗ r)).inv =
        (F.obj.balance m a ((y.toFunctor.obj n).obj (e ⊙ₗ r))).inv ≫
          (i (m ⊙ᵣ a) n (e ⊙ₗ r)).inv ≫ (H.obj (e ⊙ₗ r)).map (x.balance m a n).hom := by
      rw [Iso.eq_inv_comp, Iso.eq_inv_comp, ← cancel_mono (i m (a ⊙ₗ n) (e ⊙ₗ r)).hom]
      simp [iA]
    rw [← Functor.map_comp_assoc, ρ.balance_comm, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% i₂, reassoc_of% iA, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, ← l.balance_comm, Functor.map_comp_assoc, h₄,
      ← reassoc_of% F.obj.balance_naturality_right m a (y.balance n e r).hom]
    simp
  choose β hβ using fun e r => hx.exists_natIso (hact e r) (hH (e ⊙ₗ r))
    (fun m n => (b₀ m n e r).hom) (fun f n => b₁ f n e r) (fun m _ _ g => b₂ m g e r)
    (fun m a n => b₃ m a n e r) (fun m n => (b₀ m n e r).isIso_hom)
  let β' : ∀ p e r, (H.obj r).obj (p ⊙ᵣ e) ≅ (H.obj (e ⊙ₗ r)).obj p := fun p e r =>
    (β e r).app p
  have β₁ : ∀ {p p'} (u : p ⟶ p') e r, (H.obj r).map (u ⊵ᵣ e) ≫ (β' p' e r).hom =
      (β' p e r).hom ≫ (H.obj (e ⊙ₗ r)).map u := fun u e r => (β e r).hom.naturality u
  have hβ' : ∀ m n e r, (β' ((x.toFunctor.obj m).obj n) e r).hom =
      (H.obj r).map (ρ.iso m n e).hom ≫ (i m (n ⊙ᵣ e) r).hom ≫
        (F.obj.toFunctor.obj m).map (y.balance n e r).hom ≫ (i m n (e ⊙ₗ r)).inv :=
    fun m n e r => hβ e r m n
  have hext : ∀ {e : E} {r r' : R} (f g : ∀ p, (H.obj r).obj (p ⊙ᵣ e) ⟶ (H.obj r').obj p),
      (∀ {p p'} (u : p ⟶ p'), (H.obj r).map (u ⊵ᵣ e) ≫ f p' = f p ≫ (H.obj r').map u) →
      (∀ {p p'} (u : p ⟶ p'), (H.obj r).map (u ⊵ᵣ e) ≫ g p' = g p ≫ (H.obj r').map u) →
      (∀ m n, f ((x.toFunctor.obj m).obj n) = g ((x.toFunctor.obj m).obj n)) → ∀ p, f p = g p :=
    fun {e r r'} f g hf hg h => hx.hom_ext (hact e r) (hH r') f g hf hg h
  have inv₃ : ∀ m n {r r' : R} (h : r ⟶ r'), (F.obj.toFunctor.obj m).map
      ((y.toFunctor.obj n).map h) ≫ (i m n r').inv = (i m n r).inv ≫ (H.map h).app _ :=
    fun m n _ _ h => by rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, i₃]
  refine ⟨{ toFunctor := H.flip
            rightExactLinear_left := fun p => (hflip p).isRightExactLinear
            rightExactLinear_right := fun r => (hH r).isRightExactLinear
            balance := β'
            balance_naturality_left := fun u e r => β₁ u e r
            balance_naturality_middle := fun p {e e'} g r => hext
              (fun p => (H.obj r).map (p ⊴ᵣ g) ≫ (β' p e' r).hom)
              (fun p => (β' p e r).hom ≫ (H.map (g ⊵ₗ r)).app p)
              (fun {p p'} u => ?_) (fun {p p'} u => ?_) (fun m n => ?_) p
            balance_naturality_right := fun p e {r r'} h => hext
              (fun p => (H.map h).app (p ⊙ᵣ e) ≫ (β' p e r').hom)
              (fun p => (β' p e r).hom ≫ (H.map (e ⊴ₗ h)).app p)
              (fun {p p'} u => ?_) (fun {p p'} u => ?_) (fun m n => ?_) p
            pentagon := fun p e e' r => hext
              (fun p => (β' p (e ⊗ e') r).hom ≫
                (H.map (MonoidalLeftAction.actionAssocIso e e' r).hom).app p)
              (fun p => (H.obj r).map (MonoidalRightAction.actionAssocIso p e e').hom ≫
                (β' (p ⊙ᵣ e) e' r).hom ≫ (β' p e (e' ⊙ₗ r)).hom)
              (fun {p p'} u => ?_) (fun {p p'} u => ?_) (fun m n => ?_) p
            triangle := fun p r => hext
              (fun p => (β' p (𝟙_ E) r).hom ≫
                (H.map (MonoidalLeftAction.actionUnitIso r).hom).app p)
              (fun p => (H.obj r).map (MonoidalRightAction.actionUnitIso p).hom)
              (fun {p p'} u => ?_) (fun {p p'} u => ?_) (fun m n => ?_) p },
    ⟨hflip, hH⟩,
    ⟨{ iso := i
       naturality_left := i₁
       naturality_middle := i₂
       naturality_right := fun m n _ _ h => i₃ m n h
       balance_left := iA
       balance_right := fun m n e r => ?_ }⟩⟩
  · rw [← Functor.map_comp_assoc, ← MonoidalRightAction.action_exchange, Functor.map_comp_assoc,
      β₁, Category.assoc]
  · rw [reassoc_of% (β₁ u e r), (H.map (g ⊵ₗ r)).naturality, Category.assoc]
  · rw [hβ', hβ', ← Functor.map_comp_assoc, ρ.naturality_right, Functor.map_comp_assoc,
      reassoc_of% i₂, ← Functor.map_comp_assoc, y.balance_naturality_middle,
      Functor.map_comp_assoc, inv₃]
    simp only [Category.assoc]
  · rw [(H.map h).naturality_assoc, β₁, Category.assoc]
  · rw [reassoc_of% (β₁ u e r), (H.map (e ⊴ₗ h)).naturality, Category.assoc]
  · rw [hβ', hβ', ← (H.map h).naturality_assoc, reassoc_of% i₃, ← Functor.map_comp_assoc,
      y.balance_naturality_right, Functor.map_comp_assoc, inv₃]
    simp only [Category.assoc]
  · rw [reassoc_of% (β₁ u (e ⊗ e') r), (H.map _).naturality, Category.assoc]
  · rw [← Functor.map_comp_assoc, MonoidalRightAction.actionHomLeft_tensor,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp_assoc,
      reassoc_of% (β₁ (u ⊵ᵣ e) e' r), β₁]
    simp only [Category.assoc]
  · have hn : (β' ((x.toFunctor.obj m).obj n ⊙ᵣ e) e' r).hom =
        (H.obj r).map ((ρ.iso m n e).hom ⊵ᵣ e') ≫
          (β' ((x.toFunctor.obj m).obj (n ⊙ᵣ e)) e' r).hom ≫
            (H.obj (e' ⊙ₗ r)).map (ρ.iso m n e).inv := by
      rw [reassoc_of% (β₁ (ρ.iso m n e).hom e' r), ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    simp only [hn, hβ', Category.assoc]
    rw [← Functor.map_comp_assoc (H.obj (e' ⊙ₗ r)), Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc (F.obj.toFunctor.obj m),
      ← Functor.map_comp_assoc (H.obj r), ← Functor.map_comp_assoc (H.obj r),
      Category.assoc, ← ρ.assoc,
      Functor.map_comp_assoc, reassoc_of% i₂, ← Functor.map_comp_assoc (F.obj.toFunctor.obj m),
      ← y.pentagon, Functor.map_comp_assoc, inv₃]
  · rw [reassoc_of% (β₁ u (𝟙_ E) r), (H.map _).naturality, Category.assoc]
  · rw [← Functor.map_comp, ← Functor.map_comp,
      MonoidalRightAction.actionUnitIso_hom_naturality]
  · rw [hβ', ← ρ.unit, Functor.map_comp, ← cancel_mono (i m n r).hom]
    simp only [Category.assoc, i₃, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp, y.triangle, i₂]
  · change (β' _ e r).hom ≫ _ = _
    rw [hβ']
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

end Iterated

section Main

include θ in
/-- Every balanced functor out of `M` and `Y` factors through `s`. -/
theorem TripleComparison.postcomp_essSurj [IsLocallyPresentable.{v} L] [Small.{max u (v + 1)} L]
    (hx : x.IsBalancedDeligneKellyProduct) (hy : y.IsBalancedDeligneKellyProduct)
    (ht : t.IsBalancedDeligneKellyProduct) (hs : IsCocontinuousBilinear k s.toFunctor)
    (hρ : ∀ e : E, IsCocontinuousLinear k (MonoidalRightAction.actionRight X e)) :
    (cocontinuousPostcomp hs L).EssSurj where
  mem_essImage F := by
    obtain ⟨τ, hτ, ⟨j⟩⟩ := exists_tripleComparison (l := l) (ρ := ρ) hx hy.isCocontinuousBilinear
      hρ F
    obtain ⟨G, hG, i, hi₁, hi₂, hi₃⟩ := ht.exists_extension τ hτ
    obtain ⟨_, _, _⟩ := hG
    have hsG : ∀ m, IsCocontinuousLinear k (s.toFunctor.obj m ⋙ G) := fun m => by
      obtain ⟨_, _, _⟩ := hs.cocontinuousLinear_left m
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    let φ : ∀ m n r, G.obj ((s.toFunctor.obj m).obj ((y.toFunctor.obj n).obj r)) ≅
        (F.obj.toFunctor.obj m).obj ((y.toFunctor.obj n).obj r) := fun m n r =>
      G.mapIso (θ.iso m n r).symm ≪≫ i _ r ≪≫ j.iso m n r
    have inv₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (r : R), (s.toFunctor.map f).app _ ≫
        (θ.iso m' n r).inv = (θ.iso m n r).inv ≫
          (t.toFunctor.map ((x.toFunctor.map f).app n)).app r := fun f n r => by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, θ.naturality_left]
    have φ₂ : ∀ m {n n' : N} (g : n ⟶ n') r,
        G.map ((s.toFunctor.obj m).map ((y.toFunctor.map g).app r)) ≫ (φ m n' r).hom =
          (φ m n r).hom ≫ (F.obj.toFunctor.obj m).map ((y.toFunctor.map g).app r) :=
      fun m {n n'} g r => by
      have h : (s.toFunctor.obj m).map ((y.toFunctor.map g).app r) ≫ (θ.iso m n' r).inv =
          (θ.iso m n r).inv ≫ (t.toFunctor.map ((x.toFunctor.obj m).map g)).app r := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, θ.naturality_middle]
      dsimp [φ]
      rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, reassoc_of% hi₁,
        j.naturality_middle]
      simp
    have φ₃ : ∀ m n {r r' : R} (h : r ⟶ r'),
        G.map ((s.toFunctor.obj m).map ((y.toFunctor.obj n).map h)) ≫ (φ m n r').hom =
          (φ m n r).hom ≫ (F.obj.toFunctor.obj m).map ((y.toFunctor.obj n).map h) :=
      fun m n {r r'} f => by
      have h : (s.toFunctor.obj m).map ((y.toFunctor.obj n).map f) ≫ (θ.iso m n r').inv =
          (θ.iso m n r).inv ≫ (t.toFunctor.obj _).map f := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, θ.naturality_right]
      dsimp [φ]
      rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, reassoc_of% hi₂,
        j.naturality_right]
      simp
    have φE : ∀ m n e r,
        G.map ((s.toFunctor.obj m).map (y.balance n e r).hom) ≫ (φ m n (e ⊙ₗ r)).hom =
          (φ m (n ⊙ᵣ e) r).hom ≫ (F.obj.toFunctor.obj m).map (y.balance n e r).hom :=
      fun m n e r => by
      dsimp [φ]
      rw [← Functor.map_comp_assoc, θ.balance_right_inv, Functor.map_comp_assoc,
        Functor.map_comp_assoc, reassoc_of% hi₃, j.balance_right, reassoc_of% hi₁,
        ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
      simp
    choose η hη using fun m => hy.exists_natIso (hsG m) (F.property.cocontinuousLinear_left m)
      (fun n r => (φ m n r).hom) (fun g r => φ₂ m g r) (fun n _ _ h => φ₃ m n h)
      (fun n e r => φE m n e r) (fun n r => (φ m n r).isIso_hom)
    have η₁ : ∀ {m m' : M} (f : m ⟶ m') z, G.map ((s.toFunctor.map f).app z) ≫ (η m').hom.app z =
        (η m).hom.app z ≫ (F.obj.toFunctor.map f).app z := fun {m m'} f z => by
      refine congr_app (hy.natTrans_ext (hsG m) (F.property.cocontinuousLinear_left m')
        (α := Functor.whiskerRight (s.toFunctor.map f) G ≫ (η m').hom)
        (β := (η m).hom ≫ F.obj.toFunctor.map f) fun n r => ?_) z
      change G.map ((s.toFunctor.map f).app _) ≫ (η m').hom.app _ = (η m).hom.app _ ≫ _
      rw [hη, hη]
      dsimp [φ]
      rw [← Functor.map_comp_assoc, inv₁, Functor.map_comp_assoc, reassoc_of% hi₁,
        j.naturality_left]
      simp
    have ηA : ∀ m a z, G.map (s.balance m a z).hom ≫ (η m).hom.app (a ⊙ₗ z) =
        (η (m ⊙ᵣ a)).hom.app z ≫ (F.obj.balance m a z).hom := fun m a z => by
      rw [← Iso.comp_inv_eq, Category.assoc]
      refine hy.hom_ext (hsG (m ⊙ᵣ a)) (F.property.cocontinuousLinear_left (m ⊙ᵣ a))
        (fun z => G.map (s.balance m a z).hom ≫ (η m).hom.app (a ⊙ₗ z) ≫
          (F.obj.balance m a z).inv)
        (fun z => (η (m ⊙ᵣ a)).hom.app z) (fun {z z'} u => ?_)
        (fun u => (η (m ⊙ᵣ a)).hom.naturality u) (fun n r => ?_) z
      · have h := (η m).hom.naturality (a ⊴ₗ u)
        dsimp at h ⊢
        rw [← Functor.map_comp_assoc, s.balance_naturality_right, Functor.map_comp_assoc,
          reassoc_of% h]
        simp only [Category.assoc]
        congr 2
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, F.obj.balance_naturality_right]
      · have h := (η m).hom.naturality (l.iso a n r).hom
        dsimp at h
        rw [hη] at h
        dsimp
        rw [← cancel_mono (F.obj.balance m a ((y.toFunctor.obj n).obj r)).hom,
          ← cancel_mono ((F.obj.toFunctor.obj m).map (l.iso a n r).hom), hη]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← h]
        dsimp [φ]
        rw [← Functor.map_comp_assoc, θ.balance_left_inv]
        simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
        rw [reassoc_of% hi₁, j.balance_left]
    have ηA' : ∀ m a z, (F.obj.balance m a z).hom ≫ (η m).inv.app (a ⊙ₗ z) =
        (η (m ⊙ᵣ a)).inv.app z ≫ G.map (s.balance m a z).hom := fun m a z => by
      rw [← cancel_epi ((η (m ⊙ᵣ a)).hom.app z), ← reassoc_of% ηA]
      simp
    have η₁' : ∀ {m m' : M} (f : m ⟶ m') z, (F.obj.toFunctor.map f).app z ≫ (η m').inv.app z =
        (η m).inv.app z ≫ G.map ((s.toFunctor.map f).app z) := fun {m m'} f z => by
      rw [← cancel_epi ((η m).hom.app z), ← reassoc_of% η₁]
      simp
    exact ⟨⟨G, ⟨inferInstance, inferInstance, inferInstance⟩⟩, ⟨ObjectProperty.isoMk _
      { hom :=
          { toNatTrans :=
              { app := fun m => (η m).hom
                naturality := fun _ _ f => NatTrans.ext (funext fun z => η₁ f z) }
            comm := ηA }
        inv :=
          { toNatTrans :=
              { app := fun m => (η m).inv
                naturality := fun _ _ f => NatTrans.ext (funext fun z => η₁' f z) }
            comm := ηA' }
        hom_inv_id := BalancedFunctor.hom_ext (NatTrans.ext (funext fun m => (η m).hom_inv_id))
        inv_hom_id := BalancedFunctor.hom_ext
          (NatTrans.ext (funext fun m => (η m).inv_hom_id)) }⟩⟩

include θ in
/-- **Associativity of balanced Deligne–Kelly products**: a balanced functor agreeing on triples
with the iterated product is itself a balanced Deligne–Kelly product. -/
theorem TripleComparison.isBalancedDeligneKellyProduct
    (hx : x.IsBalancedDeligneKellyProduct) (hy : y.IsBalancedDeligneKellyProduct)
    (ht : t.IsBalancedDeligneKellyProduct) (hs : IsCocontinuousBilinear k s.toFunctor)
    (hρ : ∀ e : E, IsCocontinuousLinear k (MonoidalRightAction.actionRight X e)) :
    s.IsBalancedDeligneKellyProduct where
  isLocallyPresentable := ht.isLocallyPresentable
  isCocontinuousBilinear := hs
  isEquivalence _ _ _ _ _ :=
    { faithful := θ.postcomp_faithful hx ht hs
      full := θ.postcomp_full hx hy ht hs hρ
      essSurj := θ.postcomp_essSurj hx hy ht hs hρ }

end Main


end BalancedFunctor

end Canon
