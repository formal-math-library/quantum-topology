import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Balanced Deligne–Kelly products by splitting

Let `B` be a balanced functor from `M` and `N` to `P`, and `n₀` an object of `N` of which every
object of `N` is naturally a direct summand after acting, through `u n : W n ⊙ₗ n₀ ⟶ n`. If every
object `p` of `P` is a natural direct summand of `B (J p) n₀`, with `J (B m n) ≅ m ⊙ᵣ W n`
compatibly with the balancings and summands, then `B` is a balanced Deligne–Kelly product: a
balanced functor out of `M` and `N` extends to `p` as the image of an idempotent on its value at
`(J p, n₀)`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u u' u₁ u₂ u₃

variable {k : Type w} [CommRing k]

/-- A direct summand of a cocontinuous linear functor is cocontinuous linear. -/
theorem IsCocontinuousLinear.of_retract {P : Type u₁} [Category.{v} P] [Preadditive P]
    [Linear k P] {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] {F K : P ⥤ L}
    (h : IsCocontinuousLinear k K) (r : Retract F K) : IsCocontinuousLinear k F := by
  have hr : ∀ p, r.i.app p ≫ r.r.app p = 𝟙 (F.obj p) := fun p ↦ congr_app r.retract p
  have hmap : ∀ {p p'} (f : p ⟶ p'), F.map f = r.i.app p ≫ K.map f ≫ r.r.app p' := fun f ↦ by
    rw [r.r.naturality, reassoc_of% hr]
  have := h.additive
  have := h.linear
  have := h.preservesColimits
  refine ⟨⟨fun {_ _ f g} ↦ by rw [hmap, hmap f, hmap g]; simp⟩,
    ⟨fun {_ _} f c ↦ by rw [hmap, hmap f]; simp⟩, ⟨fun {J} _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩⟩
  have hK := isColimitOfPreserves K hc
  exact
    { desc := fun s ↦ r.i.app c.pt ≫ hK.desc ((Cocone.precompose (D.whiskerLeft r.r)).obj s)
      fac := fun s j ↦ by
        change F.map (c.ι.app j) ≫ r.i.app c.pt ≫ _ = s.ι.app j
        refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (r.i.naturality _)).trans
          (Category.assoc _ _ _))).trans ((congrArg (_ ≫ ·) (hK.fac _ j)).trans ?_)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ s.ι.app j) (hr (D.obj j))).trans (Category.id_comp _))
      uniq := fun s m hm ↦ by
        have : r.r.app c.pt ≫ m = hK.desc ((Cocone.precompose (D.whiskerLeft r.r)).obj s) :=
          hK.hom_ext fun j ↦ by
            rw [hK.fac]
            change K.map (c.ι.app j) ≫ r.r.app c.pt ≫ m = r.r.app (D.obj j) ≫ s.ι.app j
            exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) (r.r.naturality _)).trans
              (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) (hm j))
        rw [← this, reassoc_of% hr] }

/-- Three commuting squares paste to one. -/
private theorem paste_squares {L : Type u₁} [Category.{v} L] {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : L}
    {x₁ : a₁ ⟶ b₁} {x₂ : a₂ ⟶ b₂} {x₃ : a₃ ⟶ b₃} {x₄ : a₄ ⟶ b₄} {s : a₁ ⟶ a₂} {t : a₂ ⟶ a₃}
    {r : a₃ ⟶ a₄} {s' : b₁ ⟶ b₂} {t' : b₂ ⟶ b₃} {r' : b₃ ⟶ b₄} (h₁ : x₁ ≫ s' = s ≫ x₂)
    (h₂ : x₂ ≫ t' = t ≫ x₃) (h₃ : x₃ ≫ r' = r ≫ x₄) :
    x₁ ≫ s' ≫ t' ≫ r' = (s ≫ t ≫ r) ≫ x₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

namespace BalancedFunctor

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] (B : BalancedFunctor k A M N P)

/-- Data splitting a balanced functor off its values at a fixed object of the second factor. -/
structure Splitting where
  /-- Every object of `P` is a summand of the value at this functor and the fixed object. -/
  J : P ⥤ M
  isCocontinuousLinear_J : IsCocontinuousLinear k J
  /-- The fixed object. -/
  n₀ : N
  /-- The coefficient of an object of the second factor at the fixed object. -/
  W : N ⥤ A
  /-- The coefficient is lax linear. -/
  κ (a : A) (n : N) : a ⊗ W.obj n ⟶ W.obj (a ⊙ₗ n)
  /-- Values of `B` lead back to the first factor. -/
  ω (m : M) (n : N) : J.obj ((B.toFunctor.obj m).obj n) ≅ m ⊙ᵣ W.obj n
  ω_naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    J.map ((B.toFunctor.map f).app n) ≫ (ω m' n).hom = (ω m n).hom ≫ f ⊵ᵣ W.obj n
  ω_naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    J.map ((B.toFunctor.obj m).map g) ≫ (ω m n').hom = (ω m n).hom ≫ m ⊴ᵣ W.map g
  ω_balance (m : M) (a : A) (n : N) :
    J.map (B.balance m a n).hom ≫ (ω m (a ⊙ₗ n)).hom =
      (ω (m ⊙ᵣ a) n).hom ≫ (αᵣ m a (W.obj n)).inv ≫ m ⊴ᵣ κ a n
  /-- Evaluation at the fixed object. -/
  u (n : N) : W.obj n ⊙ₗ n₀ ⟶ n
  u_naturality {n n' : N} (g : n ⟶ n') : W.map g ⊵ₗ n₀ ≫ u n' = u n ≫ g
  u_linear (a : A) (n : N) : κ a n ⊵ₗ n₀ ≫ u (a ⊙ₗ n) = (αₗ a (W.obj n) n₀).hom ≫ a ⊴ₗ u n
  /-- Its sections. -/
  v (n : N) : n ⟶ W.obj n ⊙ₗ n₀
  v_u (n : N) : v n ≫ u n = 𝟙 n
  /-- The inclusion of an object in the value. -/
  s : 𝟭 P ⟶ J ⋙ B.toFunctor.flip.obj n₀
  /-- The projection. -/
  r : J ⋙ B.toFunctor.flip.obj n₀ ⟶ 𝟭 P
  s_r : s ≫ r = 𝟙 _
  s_app (m : M) (n : N) : s.app ((B.toFunctor.obj m).obj n) =
    (B.toFunctor.obj m).map (v n) ≫ (B.balance m (W.obj n) n₀).inv ≫
      (B.toFunctor.map (ω m n).inv).app n₀
  r_app (m : M) (n : N) : r.app ((B.toFunctor.obj m).obj n) =
    (B.toFunctor.map (ω m n).hom).app n₀ ≫ (B.balance m (W.obj n) n₀).hom ≫
      (B.toFunctor.obj m).map (u n)

namespace Splitting

variable {B} (S : B.Splitting) {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]
  (F F' : BalancedFunctor k A M N L)

/-- The projection onto a value of a balanced functor. -/
def proj (m : M) (n : N) :
    (F.toFunctor.obj (S.J.obj ((B.toFunctor.obj m).obj n))).obj S.n₀ ⟶
      (F.toFunctor.obj m).obj n :=
  (F.toFunctor.map (S.ω m n).hom).app S.n₀ ≫ (F.balance m (S.W.obj n) S.n₀).hom ≫
    (F.toFunctor.obj m).map (S.u n)

/-- The inclusion of a value of a balanced functor. -/
def incl (m : M) (n : N) :
    (F.toFunctor.obj m).obj n ⟶
      (F.toFunctor.obj (S.J.obj ((B.toFunctor.obj m).obj n))).obj S.n₀ :=
  (F.toFunctor.obj m).map (S.v n) ≫ (F.balance m (S.W.obj n) S.n₀).inv ≫
    (F.toFunctor.map (S.ω m n).inv).app S.n₀

theorem incl_proj (m : M) (n : N) : S.incl F m n ≫ S.proj F m n = 𝟙 _ := by
  simp only [incl, proj, Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp, Iso.inv_hom_id_assoc, ← Functor.map_comp, S.v_u,
    CategoryTheory.Functor.map_id]

theorem proj_naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    (F.toFunctor.map (S.J.map ((B.toFunctor.map f).app n))).app S.n₀ ≫ S.proj F m' n =
      S.proj F m n ≫ (F.toFunctor.map f).app n := by
  simp only [proj, Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, S.ω_naturality_left, Functor.map_comp,
    NatTrans.comp_app_assoc, reassoc_of% F.balance_naturality_left f,
        (F.toFunctor.map f).naturality]

theorem proj_naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    (F.toFunctor.map (S.J.map ((B.toFunctor.obj m).map g))).app S.n₀ ≫ S.proj F m n' =
      S.proj F m n ≫ (F.toFunctor.obj m).map g := by
  simp only [proj, Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, S.ω_naturality_right, Functor.map_comp,
    NatTrans.comp_app_assoc, reassoc_of% F.balance_naturality_middle m (S.W.map g),
    ← Functor.map_comp, S.u_naturality, Functor.map_comp]

theorem proj_balance (m : M) (a : A) (n : N) :
    (F.toFunctor.map (S.J.map (B.balance m a n).hom)).app S.n₀ ≫ S.proj F m (a ⊙ₗ n) =
      S.proj F (m ⊙ᵣ a) n ≫ (F.balance m a n).hom := by
  simp only [proj, Category.assoc]
  rw [F.balance_naturality_right m a (S.u n), ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    S.ω_balance, Functor.map_comp, Functor.map_comp, NatTrans.comp_app_assoc,
    NatTrans.comp_app_assoc, reassoc_of% F.balance_naturality_middle m (S.κ a n),
    ← Functor.map_comp, S.u_linear, Functor.map_comp, reassoc_of% F.pentagon]
  simp

theorem proj_balance_inv (m : M) (a : A) (n : N) :
    (F.toFunctor.map (S.J.map (B.balance m a n).inv)).app S.n₀ ≫ S.proj F (m ⊙ᵣ a) n =
      S.proj F m (a ⊙ₗ n) ≫ (F.balance m a n).inv := by
  rw [← cancel_mono (F.balance m a n).hom, Category.assoc, Category.assoc, ← S.proj_balance]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- A balanced transformation commutes with the projections. -/
theorem app_proj (τ : F ⟶ F') (m : M) (n : N) :
    (τ.toNatTrans.app _).app S.n₀ ≫ S.proj F' m n =
      S.proj F m n ≫ (τ.toNatTrans.app m).app n := by
  simp only [proj, Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← τ.toNatTrans.naturality, NatTrans.comp_app_assoc,
    ← reassoc_of% τ.comm, (τ.toNatTrans.app m).naturality]

/-- The idempotent of a balanced functor at an object of `P`. -/
def idem : S.J ⋙ F.toFunctor.flip.obj S.n₀ ⟶ S.J ⋙ F.toFunctor.flip.obj S.n₀ where
  app p := (F.toFunctor.map (S.J.map (S.s.app p))).app S.n₀ ≫ S.proj F (S.J.obj p) S.n₀
  naturality p p' f := by
    change (F.toFunctor.map (S.J.map f)).app S.n₀ ≫ _ = _ ≫ (F.toFunctor.map (S.J.map f)).app S.n₀
    rw [Category.assoc, ← S.proj_naturality_left, ← NatTrans.comp_app_assoc,
      ← NatTrans.comp_app_assoc, ← F.toFunctor.map_comp, ← F.toFunctor.map_comp,
      ← S.J.map_comp, ← S.J.map_comp]
    exact congrArg (fun t ↦ (F.toFunctor.map (S.J.map t)).app S.n₀ ≫ _) (S.s.naturality f)

/-- At a value the idempotent is the projection followed by the inclusion. -/
theorem idem_app (m : M) (n : N) :
    (S.idem F).app ((B.toFunctor.obj m).obj n) = S.proj F m n ≫ S.incl F m n := by
  change (F.toFunctor.map (S.J.map (S.s.app _))).app S.n₀ ≫ _ = _
  rw [S.s_app]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, incl]
  rw [S.proj_naturality_left, reassoc_of% S.proj_balance_inv,
    reassoc_of% S.proj_naturality_right]

theorem idem_idem (p : P) : (S.idem F).app p ≫ (S.idem F).app p = (S.idem F).app p := by
  let q := (B.toFunctor.obj (S.J.obj p)).obj S.n₀
  let K := S.J ⋙ F.toFunctor.flip.obj S.n₀
  have hsr : S.s.app p ≫ S.r.app p = 𝟙 p := congr_app S.s_r p
  have hn : (S.idem F).app q ≫ K.map (S.r.app p) = K.map (S.r.app p) ≫ (S.idem F).app p :=
    ((S.idem F).naturality (S.r.app p)).symm
  have h : (S.idem F).app p = K.map (S.s.app p) ≫ (S.idem F).app q ≫ K.map (S.r.app p) := by
    rw [hn, ← K.map_comp_assoc, hsr]
    exact ((congrArg (· ≫ _) (K.map_id p)).trans (Category.id_comp _)).symm
  have hq : (S.idem F).app q ≫ (S.idem F).app q = (S.idem F).app q := by
    rw [S.idem_app, Category.assoc, reassoc_of% S.incl_proj]
  calc (S.idem F).app p ≫ (S.idem F).app p
      = K.map (S.s.app p) ≫ (S.idem F).app q ≫ K.map (S.r.app p) ≫ (S.idem F).app p :=
        (congrArg (· ≫ _) h).trans (by simp only [Category.assoc])
    _ = K.map (S.s.app p) ≫ (S.idem F).app q ≫ (S.idem F).app q ≫ K.map (S.r.app p) := by
        rw [hn]
    _ = (S.idem F).app p := by
        rw [reassoc_of% hq, ← h]

end Splitting

/-- A balanced functor with a splitting is a balanced Deligne–Kelly product. -/
theorem Splitting.isBalancedDeligneKellyProduct {B : BalancedFunctor k A M N P}
    (S : B.Splitting) [IsLocallyPresentable.{v} P] (hB : IsCocontinuousBilinear k B.toFunctor) :
    B.IsBalancedDeligneKellyProduct where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hB
  isEquivalence L _ _ _ _ := by
    let Q := cocontinuousPostcomp hB L
    have hsr : ∀ p, S.s.app p ≫ S.r.app p = 𝟙 p := fun p ↦ congr_app S.s_r p
    have hfaith : Q.Faithful := ⟨fun {G G' η η'} h ↦ by
      have hval : ∀ m n, η.hom.app ((B.toFunctor.obj m).obj n) =
          η'.hom.app ((B.toFunctor.obj m).obj n) := fun m n ↦
        congr((($h).hom.toNatTrans.app m).app n)
      apply ObjectProperty.hom_ext
      ext p
      have : ∀ ζ : G ⟶ G', ζ.hom.app p = G.obj.map (S.s.app p) ≫
          ζ.hom.app ((B.toFunctor.obj (S.J.obj p)).obj S.n₀) ≫ G'.obj.map (S.r.app p) := fun ζ ↦ by
        refine Eq.trans ?_ (congrArg (G.obj.map (S.s.app p) ≫ ·)
          (ζ.hom.naturality (S.r.app p)))
        refine Eq.trans ?_ (G.obj.map_comp_assoc _ _ _)
        exact ((congrArg (G.obj.map · ≫ ζ.hom.app p) (hsr p)).trans
          ((congrArg (· ≫ _) (G.obj.map_id p)).trans (Category.id_comp _))).symm
      rw [this η, this η', hval]⟩
    have hfull : Q.Full := ⟨fun {G G'} τ ↦ by
      let t := τ.hom.toNatTrans
      refine ⟨ObjectProperty.homMk
        { app := fun p ↦ G.obj.map (S.s.app p) ≫ (t.app (S.J.obj p)).app S.n₀ ≫
            G'.obj.map (S.r.app p)
          naturality := fun p p' f ↦ ?_ }, ?_⟩
      · have h₁ : G.obj.map f ≫ G.obj.map (S.s.app p') = G.obj.map (S.s.app p) ≫
            G.obj.map ((B.toFunctor.map (S.J.map f)).app S.n₀) := by
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg G.obj.map (S.s.naturality f)
        have h₂ : G.obj.map ((B.toFunctor.map (S.J.map f)).app S.n₀) ≫
            (t.app (S.J.obj p')).app S.n₀ = (t.app (S.J.obj p)).app S.n₀ ≫
              G'.obj.map ((B.toFunctor.map (S.J.map f)).app S.n₀) :=
          congr_app (t.naturality (S.J.map f)) S.n₀
        have h₃ : G'.obj.map ((B.toFunctor.map (S.J.map f)).app S.n₀) ≫
            G'.obj.map (S.r.app p') = G'.obj.map (S.r.app p) ≫ G'.obj.map f := by
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg G'.obj.map (S.r.naturality f)
        exact paste_squares h₁ h₂ h₃
      · apply ObjectProperty.hom_ext
        ext m n
        change G.obj.map (S.s.app _) ≫ (t.app _).app S.n₀ ≫ G'.obj.map (S.r.app _) = _
        have hr : G'.obj.map (S.r.app ((B.toFunctor.obj m).obj n)) =
            S.proj (Q.obj G').obj m n := by
          rw [S.r_app, Functor.map_comp, Functor.map_comp]
          rfl
        have hs : G.obj.map (S.s.app ((B.toFunctor.obj m).obj n)) =
            S.incl (Q.obj G).obj m n := by
          rw [S.s_app, Functor.map_comp, Functor.map_comp]
          rfl
        rw [hr, hs]
        exact (congrArg (_ ≫ ·) (S.app_proj _ _ τ.hom m n)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (S.incl_proj _ m n)).trans
            (Category.id_comp _)))⟩
    have hess : Q.EssSurj := ⟨fun ⟨F, hF⟩ ↦ by
      obtain ⟨c, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} L
      have : HasColimitsOfSize.{v, v} L := IsCardinalLocallyPresentable.toHasColimitsOfSize c
      have : HasColimitsOfSize.{0, 0} L := hasSmallestColimitsOfHasColimits L
      let K := S.J ⋙ F.toFunctor.flip.obj S.n₀
      let π := coequalizer.π (S.idem F) (𝟙 K)
      let ι := coequalizer.desc (f := S.idem F) (g := 𝟙 K) (S.idem F) (by
        rw [Category.id_comp]
        exact NatTrans.ext (funext (S.idem_idem F)))
      have hπι : π ≫ ι = S.idem F := coequalizer.π_desc _ _
      have hιπ : ι ≫ π = 𝟙 _ := by
        rw [← cancel_epi π, reassoc_of% hπι, coequalizer.condition, Category.id_comp,
          Category.comp_id]
      let Φ : CocontinuousLinearFunctor k P L := ⟨_,
        (S.isCocontinuousLinear_J.comp (hF.cocontinuousLinear_right S.n₀)).of_retract ⟨ι, π, hιπ⟩⟩
      have hιπ' : ∀ q, ι.app q ≫ π.app q = 𝟙 _ := fun q ↦ congr_app hιπ q
      have hπι' : ∀ q, π.app q ≫ ι.app q = (S.idem F).app q := fun q ↦ congr_app hπι q
      let e : ∀ m n, Φ.obj.obj ((B.toFunctor.obj m).obj n) ≅ (F.toFunctor.obj m).obj n :=
        fun m n ↦
          { hom := ι.app _ ≫ S.proj F m n
            inv := S.incl F m n ≫ π.app _
            hom_inv_id := by
              rw [Category.assoc, ← Category.assoc (S.proj F m n), ← S.idem_app, ← hπι',
                Category.assoc, hιπ', Category.comp_id, hιπ']
            inv_hom_id := by
              rw [Category.assoc, ← Category.assoc (π.app _), hπι',
                S.idem_app, Category.assoc, reassoc_of% S.incl_proj, S.incl_proj] }
      have hl : ∀ {m m' : M} (f : m ⟶ m') n, Φ.obj.map ((B.toFunctor.map f).app n) ≫
          (e m' n).hom = (e m n).hom ≫ (F.toFunctor.map f).app n := fun f n ↦ by
        change Φ.obj.map _ ≫ ι.app _ ≫ _ = _
        rw [ι.naturality_assoc, Category.assoc, ← S.proj_naturality_left]
        rfl
      have hr : ∀ m {n n' : N} (g : n ⟶ n'), Φ.obj.map ((B.toFunctor.obj m).map g) ≫
          (e m n').hom = (e m n).hom ≫ (F.toFunctor.obj m).map g := fun m {n n'} g ↦ by
        change Φ.obj.map _ ≫ ι.app _ ≫ _ = _
        rw [ι.naturality_assoc, Category.assoc, ← S.proj_naturality_right]
        rfl
      have hb : ∀ m a n, Φ.obj.map (B.balance m a n).hom ≫ (e m (a ⊙ₗ n)).hom =
          (e (m ⊙ᵣ a) n).hom ≫ (F.balance m a n).hom := fun m a n ↦ by
        change Φ.obj.map _ ≫ ι.app _ ≫ _ = _
        rw [ι.naturality_assoc, Category.assoc, ← S.proj_balance]
        rfl
      let i : (Q.obj Φ).obj.toFunctor ≅ F.toFunctor := NatIso.ofComponents
        (fun m ↦ NatIso.ofComponents (e m) fun g ↦ hr m g)
        fun f ↦ NatTrans.ext (funext fun n ↦ hl f n)
      refine ⟨Φ, ⟨ObjectProperty.isoMk _
        { hom := { toNatTrans := i.hom, comm := hb }
          inv := { toNatTrans := i.inv, comm := fun m a n ↦ ?_ }
          hom_inv_id := BalancedFunctor.hom_ext i.hom_inv_id
          inv_hom_id := BalancedFunctor.hom_ext i.inv_hom_id }⟩⟩
      change (F.balance m a n).hom ≫ (e m (a ⊙ₗ n)).inv =
        (e (m ⊙ᵣ a) n).inv ≫ Φ.obj.map (B.balance m a n).hom
      rw [Iso.comp_inv_eq, Category.assoc, hb, Iso.inv_hom_id_assoc]⟩
    exact { }


end BalancedFunctor

end Canon
