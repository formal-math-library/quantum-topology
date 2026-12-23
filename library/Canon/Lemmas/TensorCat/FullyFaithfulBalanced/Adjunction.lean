/-
The triangle identities on balanced products.
-/
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.Lemmas.TensorCat.FullyFaithfulBalanced.Transformation

/-!
# Triangle identities on balanced products

Let `b : M × N → P` and `b' : M' × N' → P'` be balanced functors such that natural transformations
between right exact functors out of `P` and `P'` are determined at pure tensors. If functors between
`P` and `P'` are given on pure tensors by functors between the factors, the triangle identities for
these give those for the functors between `P` and `P'`.

* `TensorCat.BalancedFunctor.triangles`
-/

namespace TensorCat.BalancedFunctor

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {M M' : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction B M']
  {N N' : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction B N']
  {P P' : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [Category.{v} P'] [Preadditive P']
  [Linear k P'] {b : BalancedFunctor k B M N P} {b' : BalancedFunctor k B M' N' P'}
  [(b.postcompFunctor P').Faithful] [(b'.postcompFunctor P).Faithful]
  {F : M ⥤ M'} {F' : M' ⥤ M} {G : N ⥤ N'} {G' : N' ⥤ N} {H : P ⥤ P'} {H' : P' ⥤ P}
  {e : ∀ (m : M) (n : N),
    H.obj ((b.functor.obj m).obj n) ≅ (b'.functor.obj (F.obj m)).obj (G.obj n)}
  {e' : ∀ (m : M') (n : N'),
    H'.obj ((b'.functor.obj m).obj n) ≅ (b.functor.obj (F'.obj m)).obj (G'.obj n)}

/-- The triangle identities of functors of `P` and `P'` follow from those of functors of the
factors. -/
theorem triangles (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (he : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫ (e m' n').hom =
        (e m n).hom ≫ (b'.functor.map (F.map f)).app (G.obj n) ≫
          (b'.functor.obj (F.obj m')).map (G.map g))
    (he' : ∀ {m m' : M'} {n n' : N'} (f : m ⟶ m') (g : n ⟶ n'),
      H'.map ((b'.functor.map f).app n ≫ (b'.functor.obj m').map g) ≫ (e' m' n').hom =
        (e' m n).hom ≫ (b.functor.map (F'.map f)).app (G'.obj n) ≫
          (b.functor.obj (F'.obj m')).map (G'.map g))
    {u : ∀ m : M, m ⟶ F'.obj (F.obj m)} {v : ∀ m : M', F.obj (F'.obj m) ⟶ m}
    (huv : ∀ m, F.map (u m) ≫ v (F.obj m) = 𝟙 _) (hvu : ∀ m, u (F'.obj m) ≫ F'.map (v m) = 𝟙 _)
    {u' : ∀ n : N, n ⟶ G'.obj (G.obj n)} {v' : ∀ n : N', G.obj (G'.obj n) ⟶ n}
    (huv' : ∀ n, G.map (u' n) ≫ v' (G.obj n) = 𝟙 _)
    (hvu' : ∀ n, u' (G'.obj n) ≫ G'.map (v' n) = 𝟙 _)
    {η : ∀ p : P, p ⟶ H'.obj (H.obj p)} {ε : ∀ p : P', H.obj (H'.obj p) ⟶ p}
    (nη : ∀ {p q : P} (f : p ⟶ q), f ≫ η q = η p ≫ H'.map (H.map f))
    (nε : ∀ {p q : P'} (f : p ⟶ q), H.map (H'.map f) ≫ ε q = ε p ≫ f)
    (hη : ∀ (m : M) (n : N), η ((b.functor.obj m).obj n) ≫ H'.map (e m n).hom ≫
      (e' (F.obj m) (G.obj n)).hom = (b.functor.map (u m)).app n ≫
        (b.functor.obj (F'.obj (F.obj m))).map (u' n))
    (hε : ∀ (m : M') (n : N'), ε ((b'.functor.obj m).obj n) = H.map (e' m n).hom ≫
      (e (F'.obj m) (G'.obj n)).hom ≫ (b'.functor.map (v m)).app (G.obj (G'.obj n)) ≫
        (b'.functor.obj m).map (v' n)) :
    (∀ p : P, H.map (η p) ≫ ε (H.obj p) = 𝟙 _) ∧
      ∀ p : P', η (H'.obj p) ≫ H'.map (ε p) = 𝟙 _ := by
  let t : H ⟶ H :=
    { app p := H.map (η p) ≫ ε (H.obj p)
      naturality p q f := by
        rw [Category.assoc, ← nε, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, nη] }
  let t' : H' ⟶ H' :=
    { app p := η (H'.obj p) ≫ H'.map (ε p)
      naturality p q f := by
        rw [reassoc_of% nη, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, nε] }
  have ht : t = 𝟙 _ := natTrans_ext (b := b) hH hH fun m n => by
    have h₁ := (congrArg (H.map · ≫ (e _ _).hom) (hη m n)).trans (he _ _)
    have h₂ := curry_map_comp b'.functor (F.map (u m)) (v (F.obj m)) (G.map (u' n)) (v' (G.obj n))
    simp only [huv, huv', Functor.map_comp, Category.assoc] at h₁ h₂
    change H.map (η _) ≫ ε (H.obj _) = 𝟙 _
    rw [← cancel_mono (e m n).hom, Category.assoc, ← nε, hε, reassoc_of% h₁, h₂]
    simp
  have ht' : t' = 𝟙 _ := natTrans_ext (b := b') hH' hH' fun m n => by
    have h₁ := he' (v m) (v' n)
    have h₂ := curry_map_comp b.functor (u (F'.obj m)) (F'.map (v m)) (u' (G'.obj n))
      (G'.map (v' n))
    simp only [hvu, hvu', Functor.map_comp, Category.assoc] at h₁ h₂
    change η (H'.obj _) ≫ H'.map (ε _) = 𝟙 _
    rw [← cancel_mono (e' m n).hom, hε]
    simp only [Functor.map_comp, Category.assoc]
    rw [h₁, ← reassoc_of% nη, reassoc_of% hη, h₂]
    simp
  exact ⟨fun p => congrArg (fun s => s.app p) ht, fun p => congrArg (fun s => s.app p) ht'⟩

end TensorCat.BalancedFunctor
