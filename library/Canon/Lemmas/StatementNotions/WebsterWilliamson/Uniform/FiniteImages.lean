import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Generated
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Projective systems of modules with finite images

The stalks of a constructible `ℓ`-adic sheaf form a projective system of finite modules with a
finitely generated limit. This file has the form of both properties that does not see the systems
that are zero in the sense of Artin and Rees.

## Main definitions

* `WebsterWilliamson.hasFiniteImages`: the maps between members of some distance have finite
  images.
* `WebsterWilliamson.hasFiniteLimit`: the limit is finitely generated, too.
-/

open CategoryTheory Limits Opposite

namespace WebsterWilliamson

variable {R : Type} [CommRing R]

/-- In a projective system of modules, nonempty finite subsets that the transition maps preserve
contain the members of an element of the limit. -/
theorem exists_limit_π_mem {N : ℕᵒᵖ ⥤ ModuleCat.{0} R} {T : ∀ m, Set (N.obj m)}
    [∀ m, Finite (T m)] (hT : ∀ m, (T m).Nonempty)
    (h : ∀ {m n} (f : m ⟶ n), Set.MapsTo (N.map f) (T m) (T n)) :
    ∃ y : (limit N : ModuleCat R), ∀ m, limit.π N m y ∈ T m := by
  let G : ℕᵒᵖ ⥤ Type :=
    { obj m := T m
      map f := ↾fun x ↦ ⟨N.map f x.1, h f x.2⟩
      map_id m := by ext; simp
      map_comp f g := by ext; simp }
  have (m : ℕᵒᵖ) : Finite (G.obj m) := inferInstanceAs (Finite (T m))
  have (m : ℕᵒᵖ) : Nonempty (G.obj m) := (hT m).to_subtype
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system G
  have hu' {m n : ℕᵒᵖ} (f : m ⟶ n) : N.map f (u m).1 = (u n).1 := congrArg Subtype.val (hu f)
  let s : Cone N :=
    { pt := .of R R
      π.app m := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (u m).1)
      π.naturality m n f := by
        ext
        simpa using (hu' f).symm }
  refine ⟨limit.lift N s (1 : R), fun m ↦ ?_⟩
  have h₁ : limit.π N m (limit.lift N s (1 : R)) = (u m).1 :=
    (congr($(limit.lift_π s m) (1 : R))).trans (one_smul R _)
  rw [h₁]
  exact (u m).2

theorem exact_app {N₁ N₂ N₃ : ℕᵒᵖ ⥤ ModuleCat.{0} R} {f : N₁ ⟶ N₂} {g : N₂ ⟶ N₃} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact) (m : ℕᵒᵖ) :
    Function.Exact (f.app m).hom (g.app m).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h.map ((evaluation _ _).obj m))

/-- The projective systems of modules where the maps between members of some distance have finite
images. -/
def hasFiniteImages : ObjectProperty (ℕᵒᵖ ⥤ ModuleCat.{0} R) := fun M ↦
  ∃ r : ℕ, ∀ m : ℕ, (Set.range (M.map (homOfLE (m.le_add_right r)).op)).Finite

instance : (hasFiniteImages (R := R)).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, 0, fun m ↦
    have := ModuleCat.subsingleton_of_isZero ((isZero_zero (ℕᵒᵖ ⥤ ModuleCat.{0} R)).obj (op m))
    Set.toFinite _⟩

instance : IsClosedUnderExact (hasFiniteImages (R := R)) where
  prop_of_exact {_ M₂ M₃ M₄ _ _ f g _ _ _ _} _ h _ _ h₂ h₄ _ := by
    obtain ⟨r, hr⟩ := h₂
    obtain ⟨s, hs⟩ := h₄
    have key {m l : ℕ} (h' : m ≤ l) (e : m + r + s = l) :
        (Set.range (M₃.map (homOfLE h').op)).Finite := by
      subst e
      let t := M₃.map (homOfLE ((m + r).le_add_right s)).op
      let ρ : M₄.obj (op (m + r)) → M₃.obj (op (m + r + s)) :=
        Function.invFun fun x ↦ g.app (op (m + r)) (t x)
      refine ((hs (m + r)).image2 (fun y u ↦ M₃.map (homOfLE (m.le_add_right r)).op (t (ρ y)) +
        f.app (op m) u) (hr m)).subset ?_
      rintro _ ⟨x, rfl⟩
      have hx : g.app (op (m + r)) (t (ρ (g.app _ (t x)))) = g.app _ (t x) :=
        Function.invFun_eq (f := fun x ↦ g.app (op (m + r)) (t x)) ⟨x, rfl⟩
      obtain ⟨v, hv⟩ := (exact_app h (op (m + r)) (t x - t (ρ (g.app _ (t x))))).1
        (by rw [map_sub, sub_eq_zero]; exact hx.symm)
      refine ⟨_, ⟨g.app _ x, congr($(g.naturality (homOfLE ((m + r).le_add_right s)).op) x).symm⟩,
        _, ⟨v, rfl⟩, ?_⟩
      have h₁ := congr($(f.naturality (homOfLE (m.le_add_right r)).op) v)
      change _ + f.app (op m) (M₂.map (homOfLE (m.le_add_right r)).op v) = _
      refine (congrArg (_ + ·) (h₁.trans (congrArg (M₃.map _) hv))).trans ?_
      rw [map_sub]
      refine (add_sub_cancel _ _).trans ?_
      exact congr($(M₃.map_comp (homOfLE ((m + r).le_add_right s)).op
        (homOfLE (m.le_add_right r)).op) x).symm
    exact ⟨r + s, fun m ↦ key _ (add_assoc m r s)⟩

/-- The projective systems of modules with a finitely generated limit, where the maps between
members of some distance have finite images. -/
def hasFiniteLimit : ObjectProperty (ℕᵒᵖ ⥤ ModuleCat.{0} R) := fun M ↦
  hasFiniteImages M ∧ Module.Finite R (limit M : ModuleCat R)

/-- The limits of an exact sequence are exact, if the maps between members of the first system of
some distance have finite images. -/
theorem exact_limMap_of_hasFiniteImages {N₁ N₂ N₃ : ℕᵒᵖ ⥤ ModuleCat.{0} R} {f : N₁ ⟶ N₂}
    {g : N₂ ⟶ N₃} {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact)
    (h₁ : hasFiniteImages N₁) : Function.Exact (limMap f).hom (limMap g).hom := by
  have hw : limMap f ≫ limMap g = 0 := limit.hom_ext fun m ↦ by
    simp [← NatTrans.comp_app, w]
  obtain ⟨r, hr⟩ := h₁
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · let T (m : ℕᵒᵖ) : Set (N₁.obj m) :=
      Set.range (N₁.map (homOfLE (m.unop.le_add_right r)).op) ∩ {x | f.app m x = limit.π N₂ m y}
    have (m : ℕᵒᵖ) : Finite (T m) := (hr m.unop).inter_of_left _
    have hT (m : ℕᵒᵖ) : (T m).Nonempty := by
      obtain ⟨x, hx⟩ := (exact_app h (op (m.unop + r)) (limit.π N₂ _ y)).1
        ((congr($(limMap_π g _) y)).symm.trans ((congrArg (limit.π N₃ _) hy).trans (map_zero _)))
      exact ⟨_, ⟨x, rfl⟩, (congr($(f.naturality (homOfLE (m.unop.le_add_right r)).op) x)).trans
        ((congrArg (N₂.map _) hx).trans congr($(limit.w N₂ _) y))⟩
    obtain ⟨x, hx⟩ := exists_limit_π_mem hT fun {m n} i ↦ by
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      refine ⟨⟨N₁.map (homOfLE (Nat.add_le_add_right (leOfHom i.unop) r)).op x, ?_⟩,
        (congr($(f.naturality i) _)).trans
          ((congrArg (N₂.map i) hx).trans congr($(limit.w N₂ i) y))⟩
      exact (congr($(N₁.map_comp (homOfLE (Nat.add_le_add_right (leOfHom i.unop) r)).op
        (homOfLE (n.unop.le_add_right r)).op) x)).symm.trans
          congr($(N₁.map_comp (homOfLE (m.unop.le_add_right r)).op i) x)
    exact ⟨x, Concrete.limit_ext _ _ _ fun m ↦ (congr($(limMap_π f m) x)).trans (hx m).2⟩
  · rintro ⟨x, rfl⟩
    exact congr($hw x)

instance [IsNoetherianRing R] : IsClosedUnderExact (hasFiniteLimit (R := R)) where
  prop_of_exact {_ _ _ _ _ _ f g _ _ _ _} h₁ h h₃ H₁ H₂ H₄ H₅ := by
    have := H₂.2
    have := H₄.2
    have := isNoetherian_of_range_eq_ker (limMap f).hom (limMap g).hom
      (exact_limMap_of_hasFiniteImages h H₂.1).linearMap_ker_eq.symm
    exact ⟨IsClosedUnderExact.prop_of_exact h₁ h h₃ H₁.1 H₂.1 H₄.1 H₅.1, inferInstance⟩

/-- The limit is zero, if the maps between members of some distance are zero. -/
theorem hasFiniteLimit_of_map_eq_zero {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} {r : ℕ}
    (h : ∀ m : ℕ, M.map (homOfLE (m.le_add_right r)).op = 0) : hasFiniteLimit M := by
  have h' (x : (limit M : ModuleCat R)) (m : ℕᵒᵖ) : limit.π M m x = 0 :=
    congr($(limit.w M (homOfLE (m.unop.le_add_right r)).op) x).symm.trans congr($(h m.unop) _)
  have : Subsingleton (limit M : ModuleCat R) :=
    ⟨fun x y ↦ Concrete.limit_ext _ _ _ fun m ↦ (h' x m).trans (h' y m).symm⟩
  refine ⟨⟨r, fun m ↦ (Set.finite_singleton 0).subset ?_⟩, inferInstance⟩
  rintro _ ⟨x, rfl⟩
  exact congr($(h m) x)

instance : (hasFiniteLimit (R := R)).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, hasFiniteLimit_of_map_eq_zero (r := 0) fun m ↦
    ((isZero_zero (ℕᵒᵖ ⥤ ModuleCat.{0} R)).obj (op m)).eq_of_tgt _ _⟩

end WebsterWilliamson
