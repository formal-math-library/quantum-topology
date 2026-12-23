/-
Induced functors compose, and an induced functor is unique up to isomorphism of bimodule
functors.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Composition and uniqueness of induced functors

* `TensorCat.IsInducedFunctorIso.comp`, `TensorCat.IsInducedFunctor.comp`: if `H` is induced
  by `(F, G)` with respect to `b` and `b'`, and `H'` is induced by `(F', G')` with respect to
  `b'` and `b''`, then the composite of `H` and `H'` is induced by the pair of composites,
  with respect to `b` and `b''`.
* `TensorCat.IsInducedFunctor.of_iso`: a bimodule functor isomorphic to an induced functor is
  induced by the same pair.
* `TensorCat.IsInducedFunctor.nonempty_iso`: when `b` is a relative Deligne tensor product,
  two bimodule functors induced by the same pair are isomorphic bimodule functors.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']
variable {M'' : Type u} [Category.{v} M''] [Preadditive M''] [Linear k M'']
  [MonoidalLeftAction A M''] [MonoidalRightAction B M''] [BimoduleCategory A B M'']
variable {N'' : Type u} [Category.{v} N''] [Preadditive N''] [Linear k N'']
  [MonoidalLeftAction B N''] [MonoidalRightAction C N''] [BimoduleCategory B C N'']
variable {P'' : Type u} [Category.{v} P''] [Preadditive P''] [Linear k P'']
  [MonoidalLeftAction A P''] [MonoidalRightAction C P''] [BimoduleCategory A C P'']

section Composition

variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
  {b'' : BalancedFunctor k B M'' N'' P''}
  [∀ n : N'', Functor.LeftLinear (b''.functor.flip.obj n) A]
  [∀ m : M'', Functor.RightLinear (b''.functor.obj m) C]
  {F : BimoduleFunctor k A B M M'} {G : BimoduleFunctor k B C N N'}
  {H : BimoduleFunctor k A C P P'} {F' : BimoduleFunctor k A B M' M''}
  {G' : BimoduleFunctor k B C N' N''} {H' : BimoduleFunctor k A C P' P''}

/-- Induced functors compose: if the isomorphisms `e` exhibit `H` as induced by `(F, G)` and
the isomorphisms `e'` exhibit `H'` as induced by `(F', G')`, then the isomorphisms
`H' (H (b (m, n))) ≅ H' (b' (F m, G n)) ≅ b'' (F' (F m), G' (G n))` exhibit the composite of
`H` and `H'` as induced by the composites of `F` and `F'` and of `G` and `G'`. -/
theorem IsInducedFunctorIso.comp
    {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    {e' : ∀ (m : M') (n : N'), H'.toFunctor.obj ((b'.functor.obj m).obj n) ≅
      (b''.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n)}
    (h : IsInducedFunctorIso b b' F G H e) (h' : IsInducedFunctorIso b' b'' F' G' H' e') :
    IsInducedFunctorIso b b'' (F.comp F') (G.comp G') (H.comp H')
      (fun m n => H'.toFunctor.mapIso (e m n) ≪≫
        e' (F.toFunctor.obj m) (G.toFunctor.obj n)) := by
  obtain ⟨hnat, hbal, hl, hr⟩ := h
  obtain ⟨hnat', hbal', hl', hr'⟩ := h'
  have hnat₁ : ∀ {m m' : M'} (f : m ⟶ m') (n : N'),
      H'.toFunctor.map ((b'.functor.map f).app n) ≫ (e' m' n).hom =
        (e' m n).hom ≫ (b''.functor.map (F'.toFunctor.map f)).app (G'.toFunctor.obj n) := by
    intro m m' f n
    simpa using hnat' f (𝟙 n)
  have hnat₂ : ∀ (m : M') {n n' : N'} (g : n ⟶ n'),
      H'.toFunctor.map ((b'.functor.obj m).map g) ≫ (e' m n').hom =
        (e' m n).hom ≫ (b''.functor.obj (F'.toFunctor.obj m)).map (G'.toFunctor.map g) := by
    intro m n n' g
    simpa using hnat' (𝟙 m) g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m m' n n' f g
    change H'.toFunctor.map (H.toFunctor.map
          ((b.functor.map f).app n ≫ (b.functor.obj m').map g)) ≫
        H'.toFunctor.map (e m' n').hom ≫ (e' (F.toFunctor.obj m') (G.toFunctor.obj n')).hom =
      (H'.toFunctor.map (e m n).hom ≫ (e' (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ≫
        (b''.functor.map (F'.toFunctor.map (F.toFunctor.map f))).app
            (G'.toFunctor.obj (G.toFunctor.obj n)) ≫
          (b''.functor.obj (F'.toFunctor.obj (F.toFunctor.obj m'))).map
            (G'.toFunctor.map (G.toFunctor.map g))
    rw [← Category.assoc, ← Functor.map_comp, hnat f g, Functor.map_comp, Category.assoc,
      hnat' (F.toFunctor.map f) (G.toFunctor.map g), Category.assoc]
  · intro m β n
    have h1 := congrArg H'.toFunctor.map (hbal m β n)
    have h2 := hbal' (F.toFunctor.obj m) β (G.toFunctor.obj n)
    have h3 := hnat₂ (F.toFunctor.obj m) (δₗ G.toFunctor β n)
    have h4 := hnat₁ (δᵣ F.toFunctor m β) (G.toFunctor.obj n)
    simp only [Functor.map_comp] at h1
    change H'.toFunctor.map (H.toFunctor.map (b.balancing m β n).hom) ≫
        (H'.toFunctor.map (e m (β ⊙ₗ n)).hom ≫
          (e' (F.toFunctor.obj m) (G.toFunctor.obj (β ⊙ₗ n))).hom) ≫
          (b''.functor.obj (F'.toFunctor.obj (F.toFunctor.obj m))).map
            (G'.toFunctor.map (δₗ G.toFunctor β n) ≫
              δₗ G'.toFunctor β (G.toFunctor.obj n)) =
      (H'.toFunctor.map (e (m ⊙ᵣ β) n).hom ≫
          (e' (F.toFunctor.obj (m ⊙ᵣ β)) (G.toFunctor.obj n)).hom) ≫
        (b''.functor.map (F'.toFunctor.map (δᵣ F.toFunctor m β) ≫
            δᵣ F'.toFunctor (F.toFunctor.obj m) β)).app
            (G'.toFunctor.obj (G.toFunctor.obj n)) ≫
          (b''.balancing (F'.toFunctor.obj (F.toFunctor.obj m)) β
            (G'.toFunctor.obj (G.toFunctor.obj n))).hom
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← reassoc_of% h3, reassoc_of% h1, h2, reassoc_of% h4]
  · intro a m n
    have h1 := congrArg H'.toFunctor.map (hl a m n)
    have h2 := hl' a (F.toFunctor.obj m) (G.toFunctor.obj n)
    have h3 := δₗ_naturality_right H'.toFunctor a (e m n).hom
    have h4 := hnat₁ (δₗ F.toFunctor a m) (G.toFunctor.obj n)
    simp only [Functor.map_comp] at h1
    change H'.toFunctor.map (H.toFunctor.map (δₗ (b.functor.flip.obj n) a m)) ≫
        (H'.toFunctor.map (δₗ H.toFunctor a ((b.functor.obj m).obj n)) ≫
          δₗ H'.toFunctor a (H.toFunctor.obj ((b.functor.obj m).obj n))) ≫
          (a ⊴ₗ (H'.toFunctor.map (e m n).hom ≫
            (e' (F.toFunctor.obj m) (G.toFunctor.obj n)).hom)) =
      (H'.toFunctor.map (e (a ⊙ₗ m) n).hom ≫
          (e' (F.toFunctor.obj (a ⊙ₗ m)) (G.toFunctor.obj n)).hom) ≫
        (b''.functor.map (F'.toFunctor.map (δₗ F.toFunctor a m) ≫
            δₗ F'.toFunctor a (F.toFunctor.obj m))).app
            (G'.toFunctor.obj (G.toFunctor.obj n)) ≫
          δₗ (b''.functor.flip.obj (G'.toFunctor.obj (G.toFunctor.obj n))) a
            (F'.toFunctor.obj (F.toFunctor.obj m))
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [← reassoc_of% h3, reassoc_of% h1, h2, reassoc_of% h4]
  · intro m n c
    have h1 := congrArg H'.toFunctor.map (hr m n c)
    have h2 := hr' (F.toFunctor.obj m) (G.toFunctor.obj n) c
    have h3 := δᵣ_naturality_left H'.toFunctor (e m n).hom c
    have h4 := hnat₂ (F.toFunctor.obj m) (δᵣ G.toFunctor n c)
    simp only [Functor.map_comp] at h1
    change H'.toFunctor.map (H.toFunctor.map (δᵣ (b.functor.obj m) n c)) ≫
        (H'.toFunctor.map (δᵣ H.toFunctor ((b.functor.obj m).obj n) c) ≫
          δᵣ H'.toFunctor (H.toFunctor.obj ((b.functor.obj m).obj n)) c) ≫
          ((H'.toFunctor.map (e m n).hom ≫
            (e' (F.toFunctor.obj m) (G.toFunctor.obj n)).hom) ⊵ᵣ c) =
      (H'.toFunctor.map (e m (n ⊙ᵣ c)).hom ≫
          (e' (F.toFunctor.obj m) (G.toFunctor.obj (n ⊙ᵣ c))).hom) ≫
        (b''.functor.obj (F'.toFunctor.obj (F.toFunctor.obj m))).map
            (G'.toFunctor.map (δᵣ G.toFunctor n c) ≫
              δᵣ G'.toFunctor (G.toFunctor.obj n) c) ≫
          δᵣ (b''.functor.obj (F'.toFunctor.obj (F.toFunctor.obj m)))
            (G'.toFunctor.obj (G.toFunctor.obj n)) c
    simp only [Functor.map_comp, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← reassoc_of% h3, reassoc_of% h1, h2, reassoc_of% h4]

/-- Induced functors compose: if `H` is induced by `(F, G)` with respect to `b` and `b'`, and
`H'` is induced by `(F', G')` with respect to `b'` and `b''`, then the composite of `H` and
`H'` is induced by the composites of `F` and `F'` and of `G` and `G'`, with respect to `b`
and `b''`. -/
theorem IsInducedFunctor.comp (h : IsInducedFunctor b b' F G H)
    (h' : IsInducedFunctor b' b'' F' G' H') :
    IsInducedFunctor b b'' (F.comp F') (G.comp G') (H.comp H') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨_, he.comp he'⟩

end Composition

section Isomorphism

variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
  {F : BimoduleFunctor k A B M M'} {G : BimoduleFunctor k B C N N'}
  {H H' : BimoduleFunctor k A C P P'}

/-- A bimodule functor isomorphic to a functor induced by `(F, G)` is induced by `(F, G)`. -/
theorem IsInducedFunctor.of_iso (η : H ≅ H') (h : IsInducedFunctor b b' F G H) :
    IsInducedFunctor b b' F G H' := by
  obtain ⟨e, hnat, hbal, hl, hr⟩ := h
  have hinv : ∀ p : P, η.inv.1.app p ≫ η.hom.1.app p = 𝟙 _ := fun p =>
    congrArg (fun t : H' ⟶ H' => t.1.app p) η.inv_hom_id
  have hhom : ∀ p : P, η.hom.1.app p ≫ η.inv.1.app p = 𝟙 _ := fun p =>
    congrArg (fun t : H ⟶ H => t.1.app p) η.hom_inv_id
  let ι : ∀ p : P, H'.toFunctor.obj p ≅ H.toFunctor.obj p := fun p =>
    ⟨η.inv.1.app p, η.hom.1.app p, hinv p, hhom p⟩
  refine ⟨fun m n => ι ((b.functor.obj m).obj n) ≪≫ e m n, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' f g
    have h1 := η.inv.1.naturality ((b.functor.map f).app n ≫ (b.functor.obj m').map g)
    change H'.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫
        η.inv.1.app ((b.functor.obj m').obj n') ≫ (e m' n').hom =
      (η.inv.1.app ((b.functor.obj m).obj n) ≫ (e m n).hom) ≫
        (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
          (b'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g)
    rw [reassoc_of% h1, hnat f g, Category.assoc]
  · intro m β n
    have h1 := η.inv.1.naturality (b.balancing m β n).hom
    change H'.toFunctor.map (b.balancing m β n).hom ≫
        (η.inv.1.app ((b.functor.obj m).obj (β ⊙ₗ n)) ≫ (e m (β ⊙ₗ n)).hom) ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n) =
      (η.inv.1.app ((b.functor.obj (m ⊙ᵣ β)).obj n) ≫ (e (m ⊙ᵣ β) n).hom) ≫
        (b'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom
    rw [Category.assoc, reassoc_of% h1, hbal m β n, Category.assoc]
  · intro a m n
    have h1 := η.inv.1.naturality (δₗ (b.functor.flip.obj n) a m)
    have h2 := η.inv.2.1 a ((b.functor.obj m).obj n)
    change H'.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
        δₗ H'.toFunctor a ((b.functor.obj m).obj n) ≫
          (a ⊴ₗ (η.inv.1.app ((b.functor.obj m).obj n) ≫ (e m n).hom)) =
      (η.inv.1.app ((b.functor.obj (a ⊙ₗ m)).obj n) ≫ (e (a ⊙ₗ m) n).hom) ≫
        (b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m)
    rw [MonoidalLeftAction.actionHomRight_comp, reassoc_of% h2, Category.assoc, ← hl a m n]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫
        (a ⊴ₗ (e m n).hom)) h1).trans (Category.assoc _ _ _))
  · intro m n c
    have h1 := η.inv.1.naturality (δᵣ (b.functor.obj m) n c)
    have h2 := η.inv.2.2 ((b.functor.obj m).obj n) c
    change H'.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
        δᵣ H'.toFunctor ((b.functor.obj m).obj n) c ≫
          ((η.inv.1.app ((b.functor.obj m).obj n) ≫ (e m n).hom) ⊵ᵣ c) =
      (η.inv.1.app ((b.functor.obj m).obj (n ⊙ᵣ c)) ≫ (e m (n ⊙ᵣ c)).hom) ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) c
    rw [MonoidalRightAction.comp_actionHomLeft, reassoc_of% h2, Category.assoc, ← hr m n c]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫
        ((e m n).hom ⊵ᵣ c)) h1).trans (Category.assoc _ _ _))

end Isomorphism

section Uniqueness

variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
  {F : BimoduleFunctor k A B M M'} {G : BimoduleFunctor k B C N N'}
  {H H' : BimoduleFunctor k A C P P'}

/-- The induced functor is unique up to isomorphism of bimodule functors: when `b` is a
relative Deligne tensor product, the outer actions on `P` and `P'` are right exact linear in
the module variable and the target `P'` is abelian, two bimodule functors induced by the
same pair of bimodule functors are isomorphic. -/
theorem IsInducedFunctor.nonempty_iso (hb : IsRelativeDeligneProduct k b)
    (hP' : ∃ ab : Abelian P', ab.toPreadditive = ‹Preadditive P'›)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (h : IsInducedFunctor b b' F G H) (h' : IsInducedFunctor b b' F G H') :
    Nonempty (H ≅ H') := by
  obtain ⟨e, hnat, hbal, hl, hr⟩ := h
  obtain ⟨e', hnat', hbal', hl', hr'⟩ := h'
  obtain ⟨φ, hφ⟩ := hb.exists_iso hP' H.isRightExactLinear H'.isRightExactLinear
    (fun m n => e m n ≪≫ (e' m n).symm)
    (fun {m m' n n'} f g => by
      change H.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫
          (e m' n').hom ≫ (e' m' n').inv =
        ((e m n).hom ≫ (e' m n).inv) ≫
          H'.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g)
      rw [← Category.assoc, hnat f g, Category.assoc, Category.assoc, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
      exact (hnat' f g).symm)
    (fun m β n => by
      change H.toFunctor.map (b.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom ≫
          (e' m (β ⊙ₗ n)).inv =
        ((e (m ⊙ᵣ β) n).hom ≫ (e' (m ⊙ᵣ β) n).inv) ≫
          H'.toFunctor.map (b.balancing m β n).hom
      rw [← cancel_mono ((e' m (β ⊙ₗ n)).hom ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n))]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hbal m β n, hbal' m β n, Iso.inv_hom_id_assoc])
  have hφe : ∀ (m : M) (n : N),
      φ.hom.app ((b.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := hφ
  -- the isomorphism is compatible with the left lineators
  have hleft : ∀ (a : A) (p : P),
      δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.hom.app p) = φ.hom.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p := by
    intro a p
    let τ₁ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A P').obj a :=
      { app := fun p => δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.hom.app p)
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ δₗ H.toFunctor a p' ≫ (a ⊴ₗ φ.hom.app p') =
            (δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.hom.app p)) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [δₗ_naturality_right_assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            φ.hom.naturality] }
    let τ₂ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A P').obj a :=
      { app := fun p => φ.hom.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ φ.hom.app (a ⊙ₗ p') ≫ δₗ H'.toFunctor a p' =
            (φ.hom.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [← Category.assoc, φ.hom.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have key : τ₁ = τ₂ := by
      refine hb.natTrans_ext hP' ((hPl a).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (hP'l a)) (fun m n => ?_)
      change δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫
          (a ⊴ₗ φ.hom.app ((b.functor.obj m).obj n)) =
        φ.hom.app (a ⊙ₗ (b.functor.obj m).obj n) ≫
          δₗ H'.toFunctor a ((b.functor.obj m).obj n)
      have h1 := φ.hom.naturality (δₗ (b.functor.flip.obj n) a m)
      change H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
          φ.hom.app (a ⊙ₗ (b.functor.obj m).obj n) =
        φ.hom.app ((b.functor.obj (a ⊙ₗ m)).obj n) ≫
          H'.toFunctor.map (δₗ (b.functor.flip.obj n) a m) at h1
      have h2 := hl a m n
      have h3 := hl' a m n
      rw [← cancel_epi (H.toFunctor.map (δₗ (b.functor.flip.obj n) a m)), reassoc_of% h1,
        hφe, hφe, MonoidalLeftAction.actionHomRight_comp, reassoc_of% h2, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← reassoc_of% h3, ← MonoidalLeftAction.actionHomRight_comp,
        Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    exact congrArg (fun t => t.app p) key
  -- and with the right lineators
  have hright : ∀ (p : P) (c : C),
      δᵣ H.toFunctor p c ≫ (φ.hom.app p ⊵ᵣ c) = φ.hom.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c := by
    intro p c
    let τ₁ : (MonoidalRightAction.curriedAction C P).obj c ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C P').obj c :=
      { app := fun p => δᵣ H.toFunctor p c ≫ (φ.hom.app p ⊵ᵣ c)
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ c) ≫ δᵣ H.toFunctor p' c ≫ (φ.hom.app p' ⊵ᵣ c) =
            (δᵣ H.toFunctor p c ≫ (φ.hom.app p ⊵ᵣ c)) ≫ (H'.toFunctor.map f ⊵ᵣ c)
          rw [δᵣ_naturality_left_assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            φ.hom.naturality] }
    let τ₂ : (MonoidalRightAction.curriedAction C P).obj c ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C P').obj c :=
      { app := fun p => φ.hom.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ c) ≫ φ.hom.app (p' ⊙ᵣ c) ≫ δᵣ H'.toFunctor p' c =
            (φ.hom.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c) ≫ (H'.toFunctor.map f ⊵ᵣ c)
          rw [← Category.assoc, φ.hom.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have key : τ₁ = τ₂ := by
      refine hb.natTrans_ext hP' ((hPr c).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (hP'r c)) (fun m n => ?_)
      change δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫
          (φ.hom.app ((b.functor.obj m).obj n) ⊵ᵣ c) =
        φ.hom.app ((b.functor.obj m).obj n ⊙ᵣ c) ≫
          δᵣ H'.toFunctor ((b.functor.obj m).obj n) c
      have h1 := φ.hom.naturality (δᵣ (b.functor.obj m) n c)
      have h2 := hr m n c
      have h3 := hr' m n c
      rw [← cancel_epi (H.toFunctor.map (δᵣ (b.functor.obj m) n c)), reassoc_of% h1, hφe,
        hφe, MonoidalRightAction.comp_actionHomLeft, reassoc_of% h2, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← reassoc_of% h3, ← MonoidalRightAction.comp_actionHomLeft,
        Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    exact congrArg (fun t => t.app p) key
  let η : H ⟶ H' := ⟨φ.hom, hleft, hright⟩
  have hη : IsIso η := BimoduleFunctor.isIso_of_isIso_val η (inferInstanceAs (IsIso φ.hom))
  exact ⟨asIso η⟩

end Uniqueness

end TensorCat
