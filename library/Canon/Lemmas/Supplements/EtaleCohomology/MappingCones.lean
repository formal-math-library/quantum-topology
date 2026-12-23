import Canon.Lemmas.StatementNotions.EtaleCohomology.ConeDescent
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionComplex

/-!
# Exactness of mapping cones in all degrees

Let `E → T E` be natural. If a morphism `f` is an equivalence for the complex of the mapping cones
along `E → T E`, then it is an equivalence for the complex itself if `T f` is.

## Main definitions

* `EtaleCohomology.IsExact G E`: exactness at `E` in all degrees.
* `EtaleCohomology.IsEquiv G f`: the mapping cone of `f` is exact in all degrees.

## Main results

* `EtaleCohomology.IsEquiv.of_cone`: from the mapping cones to the complex itself.
-/

universe v₁ u₁ w

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.EtaleCohomology.FunctorComplex

namespace Supplements.EtaleCohomology

variable {C : Type u₁} [Category.{v₁} C] (G : FunctorComplex.{w} C) {E E' : C}

/-- A complex of functors is exact at an object in all degrees. -/
def IsExact (E : C) : Prop := ∀ n, G.IsExactAt n E

/-- The mapping cone of a morphism is exact in all degrees. -/
def IsEquiv (f : E ⟶ E') : Prop := ∀ n, G.IsEquivAt n f

variable {G} {f : E ⟶ E'}

/-- A morphism between objects where the complex is exact is an equivalence. -/
theorem IsExact.isEquiv (h : IsExact G E) (h' : IsExact G E') (f : E ⟶ E') : IsEquiv G f :=
  fun n ↦ (h (n + 1)).isEquivAt (h' n) f

/-- Isomorphisms are equivalences. -/
theorem isEquiv_of_isIso (f : E ⟶ E') [IsIso f] : IsEquiv G f := fun n x y _ hy ↦ by
  refine ⟨G.map _ (inv f) y, 0, ?_, ?_⟩
  · rw [d_map, ← hy, ← map_comp, IsIso.hom_inv_id, map_id]
  · rw [← map_comp, IsIso.inv_hom_id, map_id, map_zero, sub_zero]

/-- If `g` and `f ≫ g` are equivalences, so is `f`. -/
theorem IsEquiv.of_comp {E'' : C} {g : E' ⟶ E''} (h : IsEquiv G (f ≫ g)) (hg : IsEquiv G g) :
    IsEquiv G f := by
  have h₁ := forall_isEquivAt_iff.1 h
  have h₂ := forall_isEquivAt_iff.1 hg
  refine forall_isEquivAt_iff.2 fun n ↦ ⟨fun x hx ⟨y, hy⟩ ↦ (h₁ n).1 x hx ⟨G.map _ g y, ?_⟩,
    fun y hy ↦ ?_⟩
  · rw [d_map, hy, map_comp]
  · obtain ⟨x, hx, v, hv⟩ := (h₁ n).2 (G.map _ g y) (by rw [d_map, hy, map_zero])
    obtain ⟨w, hw⟩ := (h₂ n).1 (y - G.map _ f x)
      (by rw [map_sub, hy, d_map, hx, map_zero, sub_zero]) ⟨v, by rw [hv, map_sub, map_comp]⟩
    exact ⟨x, hx, w, hw⟩

variable {T : C ⥤ C} (η : 𝟭 C ⟶ T)

theorem isExact_cone_iff : IsExact (G.cone η) E ↔ IsEquiv G (toObj η E) :=
  forall_congr' fun _ ↦ isExactAt_cone_iff η

/-- The mapping cones along `E → T E` are exact where the complex is exact at `E` and at `T E`. -/
theorem IsExact.cone (h : IsExact G E) (h' : IsExact G (T.obj E)) : IsExact (G.cone η) E :=
  (isExact_cone_iff η).2 (h.isEquiv h' _)

/-- Mapping cones preserve equivalences. -/
theorem IsEquiv.cone (h : IsEquiv G f) (h' : IsEquiv G (T.map f)) : IsEquiv (G.cone η) f :=
  fun n ↦ (h (n + 1)).cone η (h' n)

/-- An equivalence for the mapping cones and after `T` is an equivalence. -/
theorem IsEquiv.of_cone (h : IsEquiv (G.cone η) f) (h' : IsEquiv G (T.map f)) : IsEquiv G f := by
  intro n x y hx hy
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, v, hu, hv⟩ := h' (n + 1) (G.map _ (toObj η E) x) (G.map _ (toObj η E') y)
    (by rw [d_map, hx, map_zero])
    (by rw [← map_comp, ← toObj_naturality, map_comp, hy, d_map])
  exact (h n).exists_of_cone η hx hy hu hv

end Supplements.EtaleCohomology
