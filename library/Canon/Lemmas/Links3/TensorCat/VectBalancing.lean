/-
The balancing over the vector spaces of a cocontinuous bilinear functor: existence and uniqueness.
-/
import Canon.Lemmas.BraidedDualizability.BilinearBalancing
import Canon.Lemmas.BraidedDualizability.RelativeProductUnit

/-!
# The balancing over the vector spaces

Let the vector spaces over `k` act on `M` from the right and on `N` from the left, linearly and
cocontinuously. A functor `F` of two variables `M × N → L` that is linear and cocontinuous in each
variable has exactly one balancing `F (m ⊙ᵣ V, n) ≅ F (m, V ⊙ₗ n)` over the vector spaces.

* `Published3.TensorCat.exists_vectBalancing`: existence, in terms of `F`.
* `Published3.TensorCat.eq_of_functor_eq`: uniqueness.
* `Published3.TensorCat.balancing_unit_hom`: its values on vectors.
-/

universe u

namespace Published3.TensorCat

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (ModuleCat.{u} k) M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (ModuleCat.{u} k) N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A functor of two variables that is linear and cocontinuous in each has a balancing over the
vector spaces. -/
theorem exists_vectBalancing
    (hM : ∀ m : M, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m))
    (hN : ∀ n : N, IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj n))
    {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) :
    ∃ b : ∀ (m : M) (V : ModuleCat.{u} k) (n : N),
        (F.obj (m ⊙ᵣ V)).obj n ≅ (F.obj m).obj (V ⊙ₗ n),
      (∀ {m m' : M} {V V' : ModuleCat.{u} k} {n n' : N} (f : m ⟶ m') (g : V ⟶ V') (h : n ⟶ n'),
        (F.map (f ⊙ᵣₘ g)).app n ≫ (F.obj (m' ⊙ᵣ V')).map h ≫ (b m' V' n').hom =
          (b m V n).hom ≫ (F.map f).app (V ⊙ₗ n) ≫ (F.obj m').map (g ⊙ₗₘ h)) ∧
      (∀ (m : M) (V W : ModuleCat.{u} k) (n : N),
        (F.map (αᵣ m V W).hom).app n ≫ (b (m ⊙ᵣ V) W n).hom ≫ (b m V (W ⊙ₗ n)).hom =
          (b m (V ⊗ W) n).hom ≫ (F.obj m).map (αₗ V W n).hom) ∧
      ∀ (m : M) (n : N),
        (b m (𝟙_ (ModuleCat.{u} k)) n).hom ≫ (F.obj m).map (λₗ n).hom =
          (F.map (ρᵣ m).hom).app n := by
  obtain ⟨B, rfl⟩ := BraidedDualizability.exists_balancedFunctor_of_bilinear hM hN hF
  exact ⟨B.balancing, B.balancing_naturality, B.pentagon, B.triangle⟩

/-- Two balanced functors over the vector spaces with the same underlying functor are equal, if this
is linear and cocontinuous in each variable. -/
theorem eq_of_functor_eq
    (hM : ∀ m : M, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m))
    {B B' : _root_.TensorCat.BalancedFunctor k (ModuleCat.{u} k) M N L}
    (hB : IsCocontinuousBilinear k B.functor) (h : B.functor = B'.functor) : B = B' := by
  have key : ∀ {F F' : _root_.TensorCat.BalancedFunctor k (ModuleCat.{u} k) M N L}
      (_ : IsCocontinuousBilinear k F.functor) (τ : F.functor ⟶ F'.functor) (m : M)
      (V : ModuleCat.{u} k) (n : N), (F.balancing m V n).hom ≫ (τ.app m).app (V ⊙ₗ n) =
        (τ.app (m ⊙ᵣ V)).app n ≫ (F'.balancing m V n).hom :=
    fun hF τ => BraidedDualizability.balancing_comm
      (fun hG _ _ e => BraidedDualizability.natTrans_ext_at_tensorUnit hG e) hM hF τ
  obtain ⟨F, h₁, b, h₂, h₃, h₄⟩ := B
  obtain ⟨F', h₁', b', h₂', h₃', h₄'⟩ := B'
  obtain rfl : F = F' := h
  obtain rfl : b = b' := by
    funext m V n
    ext
    simpa using key (F := ⟨F, h₁, b, h₂, h₃, h₄⟩) (F' := ⟨F, h₁', b', h₂', h₃', h₄'⟩) hB (𝟙 F) m V n
  rfl

/-- A balancing moves a morphism `v` from the unit object, acting on the first variable, to the
second variable. -/
theorem balancing_unit_hom (B : _root_.TensorCat.BalancedFunctor k (ModuleCat.{u} k) M N L) (m : M)
    {V : ModuleCat.{u} k} (v : 𝟙_ (ModuleCat.{u} k) ⟶ V) (n : N) :
    (B.functor.map ((ρᵣ m).inv ≫ m ⊴ᵣ v)).app n ≫ (B.balancing m V n).hom =
      (B.functor.obj m).map ((λₗ n).inv ≫ v ⊵ₗ n) := by
  have h1 : (B.functor.map (m ⊴ᵣ v)).app n ≫ (B.balancing m V n).hom =
      (B.balancing m (𝟙_ _) n).hom ≫ (B.functor.obj m).map (v ⊵ₗ n) := by
    simpa using B.balancing_naturality (𝟙 m) v (𝟙 n)
  have h2 : (B.balancing m (𝟙_ _) n).hom =
      (B.functor.map (ρᵣ m).hom).app n ≫ (B.functor.obj m).map (λₗ n).inv := by
    rw [← Functor.mapIso_inv, Iso.eq_comp_inv]
    exact B.triangle m n
  rw [B.functor.map_comp, NatTrans.comp_app, Category.assoc, h1, h2, Category.assoc,
    ← NatTrans.comp_app_assoc, ← B.functor.map_comp, Iso.inv_hom_id, B.functor.map_id,
    Functor.map_comp]
  exact Category.id_comp _

end Published3.TensorCat
