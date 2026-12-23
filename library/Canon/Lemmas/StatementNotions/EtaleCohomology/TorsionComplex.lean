/-
The complex of torsion elements of a flasque complex.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalToGlobal
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionEquiv

/-!
# The complex of torsion elements

The elements of a flasque complex killed by `N`, as a complex of functors with integral degrees, and
the criterion for equivalences of torsion cohomology at strict localisations.
-/

universe u v w v₁ u₁

open CategoryTheory MonoidalCategory TensorProduct

namespace StatementNotions.EtaleCohomology

namespace FunctorComplex

variable {C : Type u₁} [Category.{v₁} C] {G : FunctorComplex.{w} C} {E E' : C} {f : E ⟶ E'}

/-- Equivalences in all degrees are the maps that induce isomorphisms of cohomology. -/
lemma forall_isEquivAt_iff : (∀ n, G.IsEquivAt n f) ↔ ∀ n,
    (∀ x : G.obj (n + 1) E, G.d _ _ x = 0 → (∃ y, G.d _ _ y = G.map _ f x) → ∃ w, G.d _ _ w = x) ∧
    ∀ y : G.obj (n + 1) E', G.d _ _ y = 0 →
      ∃ x, G.d _ _ x = 0 ∧ ∃ v, G.d _ _ v = y - G.map _ f x := by
  refine ⟨fun h n ↦ ⟨?_, fun y hy ↦ ?_⟩, fun h n x y hx hy ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro x hx ⟨y, hy⟩
    obtain ⟨w, -, hw, -⟩ := h m x y hx hy.symm
    exact ⟨w, hw⟩
  · obtain ⟨w, v, hw, hv⟩ := h n 0 y (map_zero _) (by rw [map_zero, hy])
    exact ⟨w, hw, -v, by rw [← hv, map_neg]; abel⟩
  · obtain ⟨w, hw⟩ := (h (n + 1)).1 x hx ⟨y, hy.symm⟩
    obtain ⟨x', hx', v, hv⟩ := (h n).2 (G.map _ f w - y) (by
      rw [map_sub, d_map, hw, hy, sub_self])
    exact ⟨w - x', v, by rw [map_sub, hw, hx', sub_zero], by rw [map_sub, hv]; abel⟩

end FunctorComplex

namespace FlasqueComplex

variable {k : Type u} [CommRing k] (J : FlasqueComplex.{u, v} k) (N : ℕ)

/-- The elements killed by `N` in degree `n`; zero in negative degrees. -/
def torsionX : ℤ → CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}
  | .ofNat n => torsionFunctor (J.X n) N
  | .negSucc _ => (Functor.const _).obj (.of PUnit)

/-- The differential on the elements killed by `N`. -/
def torsionD (n : ℕ) : torsionFunctor (J.X n) N ⟶ torsionFunctor (J.X (n + 1)) N where
  app E := AddCommGrpCat.ofHom (torsionMap N ((J.differential n).app E).hom)
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom ((J.differential n).naturality f) x.1)

/-- The complex of the elements killed by `N`. -/
def torsionComplex : FunctorComplex.{v} (CommAlgCat.{u} k) where
  X := J.torsionX N
  differential
    | .ofNat n => J.torsionD N n
    | .negSucc _ => 0
  differential_comp
    | .ofNat n => NatTrans.ext <| funext fun E ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom
          (congr_arg (fun f ↦ f.app E) (J.differential_comp n)) x.1)
    | .negSucc _ => Limits.zero_comp

lemma isFlasque_torsionComplex (n : ℤ) : IsFlasque ((J.torsionComplex N).X n) := by
  match n with
  | .ofNat n => exact (J.isFlasque n).torsion N
  | .negSucc _ => exact isFlasque_zero

variable {J N} {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Equivalences of torsion cohomology are the equivalences of the complex of torsion elements. -/
theorem isTorsionEquiv_iff {f : R →ₐ[k] S} :
    J.IsTorsionEquiv N f ↔ ∀ n, (J.torsionComplex N).IsEquivAt n (CommAlgCat.ofHom f) := by
  rw [FunctorComplex.forall_isEquivAt_iff]
  refine ⟨fun h n ↦ ?_, fun h ↦ ⟨fun n x hNx hx hfx ↦ ?_, fun n y hNy hy ↦ ?_⟩⟩
  · match n with
    | .ofNat n =>
      refine ⟨fun x hx ⟨y, hy⟩ ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨w, hNw, hw⟩ := h.injective (n + 1) x.1 x.2 (congr_arg Subtype.val hx)
          ⟨y.1, y.2, congr_arg Subtype.val hy⟩
        exact ⟨⟨w, hNw⟩, Subtype.ext hw⟩
      · obtain ⟨x, hNx, hx, v, hNv, hv⟩ := h.surjective (n + 1) y.1 y.2 (congr_arg Subtype.val hy)
        exact ⟨⟨x, hNx⟩, Subtype.ext hx, ⟨v, hNv⟩, Subtype.ext hv⟩
    | .negSucc 0 =>
      refine ⟨fun x hx ⟨y, hy⟩ ↦ ?_, fun y hy ↦ ?_⟩
      · have hx' : x.1 = 0 := h.injective 0 x.1 x.2 (congr_arg Subtype.val hx)
          (congr_arg Subtype.val hy).symm
        exact ⟨0, (Subtype.ext hx').symm⟩
      · obtain ⟨x, hNx, hx, hv⟩ := h.surjective 0 y.1 y.2 (congr_arg Subtype.val hy)
        have hv : y.1 - J.map 0 f x = 0 := hv
        exact ⟨⟨x, hNx⟩, Subtype.ext hx, 0, (Subtype.ext hv).symm⟩
    | .negSucc (n + 1) => exact ⟨fun _ _ _ ↦ ⟨0, rfl⟩, fun _ _ ↦ ⟨0, rfl, 0, rfl⟩⟩
  · match n with
    | 0 =>
      have hfx : J.map 0 f x = 0 := hfx
      obtain ⟨w, hw⟩ := (h (.negSucc 0)).1 ⟨x, hNx⟩ (Subtype.ext hx) ⟨0, (Subtype.ext hfx).symm⟩
      exact (congr_arg Subtype.val hw).symm
    | n + 1 =>
      obtain ⟨y, hNy, hy⟩ := hfx
      obtain ⟨w, hw⟩ := (h (.ofNat n)).1 ⟨x, hNx⟩ (Subtype.ext hx) ⟨⟨y, hNy⟩, Subtype.ext hy⟩
      exact ⟨w.1, w.2, congr_arg Subtype.val hw⟩
  · match n with
    | 0 =>
      obtain ⟨x, hx, v, hv⟩ := (h (.negSucc 0)).2 ⟨y, hNy⟩ (Subtype.ext hy)
      exact ⟨x.1, x.2, congr_arg Subtype.val hx, (congr_arg Subtype.val hv).symm⟩
    | n + 1 =>
      obtain ⟨x, hx, v, hv⟩ := (h (.ofNat n)).2 ⟨y, hNy⟩ (Subtype.ext hy)
      exact ⟨x.1, x.2, congr_arg Subtype.val hx, v.1, v.2, congr_arg Subtype.val hv⟩

end FlasqueComplex

end StatementNotions.EtaleCohomology
