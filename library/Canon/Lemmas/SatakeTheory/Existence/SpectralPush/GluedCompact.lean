import Canon.Lemmas.CategoryTheory.Triangulated.FamilyGenerators
import Canon.Lemmas.Triangulated.FiniteFactorization

/-!
# Compactness from localisations and a functor that sees what they kill

Let finitely many localisations of a triangulated category preserve what the others kill.  An
object whose images are compact is compact as soon as the maps from it to the objects that all the
localisations kill are seen by one more functor with coproducts that keeps the object compact.

## Main results

* `SatakeTheory.factorsFiniteSums_of_kernel`: compactness.
* `SatakeTheory.small_hom_of_kernel`: the maps out of the object form small sets.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace SatakeTheory

open CategoryTheory Category Limits Pretriangulated Triangulated CompactThick

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  {l : ∀ i, T ⥤ B i} [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated]
  {r : ∀ i, B i ⥤ T} (adj : ∀ i, l i ⊣ r i) [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  (hcomm : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))))
  {A : Type u₃} [Category.{v₃} A] [Preadditive A] (m : T ⥤ A) [m.Additive] {X : T}
  (hm : ∀ N, (∀ i, IsZero ((l i).obj N)) → ∀ f : X ⟶ N, m.map f = 0 → f = 0)

include adj hcomm hm

/-- **Compactness from localisations and a functor that sees what they kill.** -/
theorem factorsFiniteSums_of_kernel [Finite ι] [HasCoproducts.{w} T] [∀ i, HasCoproducts.{w} (B i)]
    [HasCoproducts.{w} A] [∀ i, ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (r i)]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) m]
    (hX : ∀ i, factorsFiniteSums.{w} (B i) ((l i).obj X))
    (hXm : factorsFiniteSums.{w} A (m.obj X)) : factorsFiniteSums.{w} T X := by
  have : ∀ i, PreservesColimitsOfSize.{w, w} (l i) := fun i => (adj i).leftAdjoint_preservesColimits
  suffices main : ∀ (t : List ι) {J : Type w} (N : J → T),
      (∀ j k, k ∉ t → IsZero ((l k).obj (N j))) →
      ∀ f : X ⟶ ∐ N, ∃ s : Finset J, f ≫ sigmaRestrict N s = f by
    intro J N _ f
    have := Fintype.ofFinite ι
    exact main Finset.univ.toList N (fun j k hk => absurd (by simp) hk) f
  intro t
  induction t with
  | nil =>
    intro J N hN f
    obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict m N hXm (m.map f)
    refine ⟨s, (sub_eq_zero.1 (hm _ (fun i => ?_) _ ?_)).symm⟩
    · have hi : IsZero (∐ fun j => (l i).obj (N j)) := (IsZero.iff_id_eq_zero _).2
        (Sigma.hom_ext _ _ fun j => (hN j i List.not_mem_nil).eq_of_src _ _)
      exact hi.of_iso (PreservesCoproduct.iso (l i) N)
    · rw [Functor.map_sub, m.map_comp, hs, sub_self]
  | cons i t ih =>
    intro J N hN f
    choose F a δ hF hF₀ using fun j => exists_fibre_triangle (adj i) (N j)
    refine exists_sigmaRestrict_of_triangles X (fun j => Triangle.mk (a j) _ (δ j)) hF
      (ih F fun j k hk => ?_) (fun g => ?_) f
    · rcases eq_or_ne k i with rfl | hki
      · exact hF₀ j
      · have hk' : IsZero ((l k).obj (N j)) := hN j k (by simp [hk, hki])
        exact Triangle.isZero₁_of_isZero₂₃ _ ((l k).map_distinguished _ (hF j)) hk'
          (hcomm i k _ hk')
    · let Y : J → B i := fun j => (l i).obj (N j)
      change X ⟶ ∐ fun j => (r i).obj (Y j) at g
      obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict (l i) _ (hX i) ((l i).map g)
      have hd := comp_eq_zero_of_map_eq_zero (adj i) (g := g - g ≫ sigmaRestrict _ s)
        (by rw [Functor.map_sub, (l i).map_comp, hs, sub_self]) (sigmaComparison (r i) Y)
      exact ⟨s, (sub_eq_zero.1 ((cancel_mono (sigmaComparison (r i) Y)).1
        (hd.trans zero_comp.symm))).symm⟩

/-- **The maps out of an object form small sets** if those out of its images do and the maps to
what the localisations kill are seen by one more functor. -/
theorem small_hom_of_kernel [Finite ι] (hX : ∀ i (b : B i), Small.{w} ((l i).obj X ⟶ b))
    (hXm : ∀ a : A, Small.{w} (m.obj X ⟶ a)) (N : T) : Small.{w} (X ⟶ N) := by
  suffices main : ∀ (t : List ι) (N : T), (∀ k, k ∉ t → IsZero ((l k).obj N)) →
      Small.{w} (X ⟶ N) by
    have := Fintype.ofFinite ι
    exact main Finset.univ.toList N fun k hk => absurd (by simp) hk
  intro t
  induction t with
  | nil =>
    intro N hN
    have := hXm (m.obj N)
    refine small_of_injective (f := (m.map : (X ⟶ N) → (m.obj X ⟶ m.obj N))) fun a b h =>
      sub_eq_zero.1 (hm N (fun i => hN i List.not_mem_nil) _ ?_)
    rw [Functor.map_sub, sub_eq_zero]
    exact h
  | cons i t ih =>
    intro N hN
    obtain ⟨F, a, δ, hF, hF₀⟩ := exists_fibre_triangle (adj i) N
    have := ih F fun k hk => by
      rcases eq_or_ne k i with rfl | hki
      · exact hF₀
      · have hk' : IsZero ((l k).obj N) := hN k (by simp [hk, hki])
        exact Triangle.isZero₁_of_isZero₂₃ _ ((l k).map_distinguished _ hF) hk' (hcomm i k _ hk')
    have := hX i ((l i).obj N)
    have : Small.{w} (X ⟶ (r i).obj ((l i).obj N)) := small_map ((adj i).homEquiv _ _).symm
    classical
    let s : (X ⟶ (r i).obj ((l i).obj N)) → (X ⟶ N) := fun c =>
      if h : ∃ b, b ≫ (adj i).unit.app N = c then h.choose else 0
    refine small_of_surjective (f := fun x : (X ⟶ F) × (X ⟶ (r i).obj ((l i).obj N)) =>
      x.1 ≫ a + s x.2) fun b => ?_
    have hb : ∃ b', b' ≫ (adj i).unit.app N = b ≫ (adj i).unit.app N := ⟨b, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : X ⟶ F, b - s (b ≫ (adj i).unit.app N) = c ≫ a :=
      Triangle.coyoneda_exact₂ _ hF _ (by
        change (b - s (b ≫ (adj i).unit.app N)) ≫ (adj i).unit.app N = 0
        rw [Preadditive.sub_comp, sub_eq_zero, show s (b ≫ (adj i).unit.app N) = hb.choose from
          dif_pos hb, hb.choose_spec])
    exact ⟨(c, b ≫ (adj i).unit.app N), by simp only [← hc, sub_add_cancel]⟩

end SatakeTheory
