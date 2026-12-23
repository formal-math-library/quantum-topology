/-
Families of submonoids as families of types.
-/
import Canon.InfinityCat.Models.TypeProductsTotal
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Families of submonoids as families of types

For a commutative monoid `M` a functor to pointed finite sets with a submonoid of `M` at each index,
growing along the maps of indices, gives a functor to the families of types with the cartesian
product: elements are added along the maps.

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.sums σ N hN`: the functor.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable {M : Type} [AddCommMonoid M]

/-- The sums over the fibres of a composite of pointed maps. -/
theorem sum_fibre_comp {k l m : ℕ} (α : Fin k → Option (Fin l)) (β : Fin l → Option (Fin m))
    (x : Fin k → M) (c : Fin m) :
    (∑ b with β b = some c, ∑ a with α a = some b, x a) = ∑ a with (α a).bind β = some c, x a := by
  rw [Finset.sum_comm' (t' := {a | (α a).bind β = some c}) (s' := fun a => {b | α a = some b})]
  · refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.1 (Finset.mem_filter.1 ha).2
    rw [show ({b | α a = some b} : Finset (Fin l)) = {b} from
      Finset.ext fun b' => by simp [hb, eq_comm], Finset.sum_singleton]
  · intro b a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, h'⟩ => ⟨h', by rw [h']; exact h⟩, fun ⟨h, h'⟩ => ⟨by rwa [h] at h', h⟩⟩

section Functor

variable {J : Type 1} [Category.{0} J] (σ : J ⥤ FinPtd.{1})
  (N : ∀ j, Fin (σ.obj j).card → AddSubmonoid M)

/-- The sums along a pointed map, of elements of submonoids that grow along it. -/
def sumMap {k l : ℕ} (α : Fin k → Option (Fin l)) {P : Fin k → AddSubmonoid M}
    {Q : Fin l → AddSubmonoid M} (h : ∀ a b, α a = some b → P a ≤ Q b) (x : ∀ a, P a) (b : Fin l) :
    Q b :=
  ⟨∑ a with α a = some b, (x a : M), (Q b).sum_mem fun a ha =>
    h a b (Finset.mem_filter.1 ha).2 (x a).2⟩

/-- A sum only depends on the elements over its index. -/
theorem isLocal_sumMap {k l : ℕ} (α : Fin k → Option (Fin l)) {P : Fin k → AddSubmonoid M}
    {Q : Fin l → AddSubmonoid M} (h : ∀ a b, α a = some b → P a ≤ Q b) :
    TypeProd.IsLocal (X := fun a => P a) (Y := fun b => Q b) α (sumMap α h) :=
  fun b x x' hx => Subtype.ext (show (∑ a with α a = some b, (x a : M)) =
    ∑ a with α a = some b, (x' a : M) from Finset.sum_congr rfl fun a ha =>
      congrArg Subtype.val (hx a (Finset.mem_filter.1 ha).2))

/-- The sums are coCartesian when over each index at most one submonoid is not trivial, and this is
the submonoid of the index. -/
theorem isCoCartesianEdge_sumMap {k l : ℕ} {α : Fin k → Option (Fin l)} {P : Fin k → AddSubmonoid M}
    {Q : Fin l → AddSubmonoid M} (h : ∀ a b, α a = some b → P a ≤ Q b)
    (H : ∀ b, Q b = ⊥ ∨ ∃ a, α a = some b ∧ P a = Q b ∧ ∀ a', α a' = some b → a' ≠ a → P a' = ⊥) :
    IsCoCartesianEdge TypeProd.proj (ComposableArrows.mk₁
      (TypeProd.ofTotal (X := fun a => P a) (Y := fun b => Q b) α (sumMap α h))) := by
  have hzero : ∀ {N : AddSubmonoid M} (_ : N = ⊥) (x : N), (x : M) = 0 := by
    rintro _ rfl x
    exact AddSubmonoid.mem_bot.1 x.2
  have hsum {b a} (ha : α a = some b) (h' : ∀ a', α a' = some b → a' ≠ a → P a' = ⊥)
      (x : ∀ a, P a) : (sumMap α h x b : M) = x a :=
    Finset.sum_eq_single a (fun a' ha' hne => hzero (h' a' (Finset.mem_filter.1 ha').2 hne) _)
      fun hn => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩ : a ∈ Finset.univ.filter _) hn
  refine TypeProd.isCoCartesianEdge_ofTotal (isLocal_sumMap α h) (fun b y => ?_)
    fun b x x' hx a ha => Subtype.ext ?_
  · obtain hQ | ⟨a, ha, hP, h'⟩ := H b
    · exact ⟨0, Subtype.ext ((hzero hQ _).trans (hzero hQ _).symm)⟩
    · have hy : (y : M) ∈ P a := by rw [hP]; exact y.2
      refine ⟨Pi.single a ⟨y, hy⟩, Subtype.ext ((hsum ha h' _).trans ?_)⟩
      rw [Pi.single_eq_same]
  · obtain hQ | ⟨a₀, ha₀, -, h'⟩ := H b
    · have hP : P a = ⊥ := le_bot_iff.1 (hQ ▸ h a b ha)
      exact (hzero hP _).trans (hzero hP _).symm
    · by_cases hne : a = a₀
      · subst hne
        exact (hsum ha h' x).symm.trans ((congrArg Subtype.val hx).trans (hsum ha h' x'))
      · exact (hzero (h' a ha hne) _).trans (hzero (h' a ha hne) _).symm

/-- The functor to the families of types given by submonoids of `M` that grow along the maps of
indices. -/
def sums (hN : ∀ {i j : J} (f : i ⟶ j) a b, σ.map f a = some b → N i a ≤ N j b) : J ⥤ TypeProd where
  obj j := ⟨(σ.obj j).card, fun a => N j a⟩
  map {i j} f := TypeProd.ofTotal (σ.map f) (sumMap (σ.map f) (hN f))
  map_id j := by
    refine Eq.trans ?_ (TypeProd.ofTotal_id (X := fun a => N j a))
    have h : ∀ (α : Fin (σ.obj j).card → Option (Fin (σ.obj j).card)) (_ : α = some) (hα),
        TypeProd.ofTotal (X := fun a => N j a) (Y := fun a => N j a) α (sumMap α hα) =
          TypeProd.ofTotal some fun x => x := by
      rintro _ rfl hα
      refine congrArg (TypeProd.ofTotal some) (funext fun x => funext fun b => Subtype.ext ?_)
      change (∑ a with some a = some b, (x a : M)) = x b
      rw [show ({a | some a = some b} : Finset (Fin (σ.obj j).card)) = {b} from
        Finset.ext fun a => by simp, Finset.sum_singleton]
    exact h _ (σ.map_id j) _
  map_comp {i j k} f g := by
    refine Eq.trans ?_
      (TypeProd.ofTotal_comp (isLocal_sumMap _ (hN f)) (isLocal_sumMap _ (hN g))).symm
    have h : ∀ (γ : Fin (σ.obj i).card → Option (Fin (σ.obj k).card))
        (_ : γ = fun a => (σ.map f a).bind (σ.map g)) (hγ),
        TypeProd.ofTotal (X := fun a => N i a) (Y := fun a => N k a) γ (sumMap γ hγ) =
          TypeProd.ofTotal (fun a => (σ.map f a).bind (σ.map g)) fun x =>
            sumMap _ (hN g) (sumMap _ (hN f) x) := by
      rintro _ rfl hγ
      refine congrArg (TypeProd.ofTotal _) (funext fun x => funext fun c => Subtype.ext ?_)
      exact (sum_fibre_comp (σ.map f) (σ.map g) (fun a => (x a : M)) c).symm
    exact h _ (σ.map_comp f g) _

end Functor

end FurtherNotions.SetEndomorphisms

end
