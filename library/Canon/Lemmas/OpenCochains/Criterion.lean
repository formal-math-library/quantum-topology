/-
Criteria for the exactness of a cone of cochain systems.
-/
import Canon.Lemmas.OpenCochains.System

/-!
# Criteria for exactness

* `OpenCochains.CochainSystem.Restriction`: a surjective restriction of cochains to a part of the
  base; exactness passes back along it.
* `OpenCochains.CochainSystem.isExactAt_cone`: the cone of a map is exact when the map is
  injective and surjective on classes.
* `OpenCochains.CochainSystem.injective_of_isExactAt_cone`,
  `OpenCochains.CochainSystem.surjective_of_isExactAt_cone`: the converse.
* `OpenCochains.CochainSystem.exists_primitive_vanish`: exactness relative to a subset.
-/

universe u v v' w

namespace OpenCochains.CochainSystem

variable {R : Type w} [CommRing R] {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B']
  {S T : CochainSystem.{u, v} R B} {S' T' : CochainSystem.{u, v'} R B'}

/-- A restriction of a system over `B` to a system over `B'`, with kernel the cochains vanishing
over `U`. -/
structure Restriction (S : CochainSystem.{u, v} R B) (S' : CochainSystem.{u, v'} R B')
    (U : Set B) where
  /-- The restriction in degree `n`. -/
  res : ∀ n, S.M n →ₗ[R] S'.M n
  res_d : ∀ n x, res (n + 1) (S.d n x) = S'.d n (res n x)
  surjective : ∀ n, Function.Surjective (res n)
  mem_iff : ∀ n x, res n x ∈ S'.vanish Set.univ n ↔ x ∈ S.vanish U n

/-- Exactness over the whole of the smaller base gives exactness over the subset. -/
theorem IsExactAt.of_restriction {U : Set B} (r : Restriction S S' U) :
    ∀ {n}, S'.IsExactAt Set.univ n → S.IsExactAt U n
  | 0, h => fun x hx => by
    refine (r.mem_iff 0 x).1 (h _ ?_)
    rw [← r.res_d]
    exact (r.mem_iff 1 _).2 hx
  | n + 1, h => fun x hx => by
    obtain ⟨y', hy'⟩ := h (r.res (n + 1) x) (by
      rw [← r.res_d]
      exact (r.mem_iff (n + 2) _).2 hx)
    obtain ⟨y, rfl⟩ := r.surjective n y'
    refine ⟨y, (r.mem_iff (n + 1) _).1 ?_⟩
    rwa [map_sub, r.res_d]

/-- Restrictions of two systems that commute with maps of degree one give a restriction of the
cones. -/
def Restriction.cone {U : Set B} {f : Hom S T} {f' : Hom S' T'} (r : Restriction S S' U)
    (r' : Restriction T T' U) (h : ∀ n a, r'.res (n + 1) (f.app n a) = f'.app n (r.res n a)) :
    Restriction (CochainSystem.cone f) (CochainSystem.cone f') U where
  res n := (r.res n).prodMap (r'.res n)
  res_d n x := by
    refine Prod.ext (r.res_d n x.1) ?_
    change r'.res (n + 1) (f.app n x.1 - T.d n x.2) = f'.app n _ - T'.d n _
    rw [map_sub, h, r'.res_d]
    rfl
  surjective n := Prod.map_surjective.2 ⟨r.surjective n, r'.surjective n⟩
  mem_iff n x := and_congr (r.mem_iff n x.1) (r'.mem_iff n x.2)

/-- A map whose target is exact in degree `0` and which is injective and surjective on classes
over `U` has a cone exact over `U`. -/
theorem isExactAt_cone (f : Hom S T) (U : Set B) (h0 : T.IsExactAt U 0)
    (hinj₀ : ∀ a b, S.d 0 a ∈ S.vanish U 1 → f.app 0 a - T.d 0 b ∈ T.vanish U 1 →
      a ∈ S.vanish U 0)
    (hinj : ∀ n (a : S.M (n + 1)) (b : T.M (n + 1)), S.d (n + 1) a ∈ S.vanish U (n + 2) →
      f.app (n + 1) a - T.d (n + 1) b ∈ T.vanish U (n + 2) →
      ∃ y, a - S.d n y ∈ S.vanish U (n + 1))
    (hsurj : ∀ n (c : T.M (n + 1)), T.d (n + 1) c ∈ T.vanish U (n + 2) →
      ∃ a e, S.d n a ∈ S.vanish U (n + 1) ∧ c - f.app n a - T.d n e ∈ T.vanish U (n + 1)) :
    ∀ n, (CochainSystem.cone f).IsExactAt U n
  | 0 => fun x hx => by
    have ha := hinj₀ x.1 x.2 hx.1 hx.2
    refine ⟨ha, h0 _ ?_⟩
    have h := Submodule.sub_mem _ (f.app_mem U _ _ ha) hx.2
    change f.app 0 x.1 - (f.app 0 x.1 - T.d 0 x.2) ∈ _ at h
    rwa [sub_sub_cancel] at h
  | n + 1 => fun x hx => by
    obtain ⟨y, hy⟩ := hinj n x.1 x.2 hx.1 hx.2
    have hd : T.d (n + 1) (x.2 - f.app n y) ∈ T.vanish U (n + 2) := by
      have h := Submodule.sub_mem _ (f.app_mem _ _ _ hy) hx.2
      change f.app (n + 1) (x.1 - S.d n y) - (f.app (n + 1) x.1 - T.d (n + 1) x.2) ∈ _ at h
      rwa [map_sub, sub_sub_sub_cancel_left, ← f.d_app, ← map_sub] at h
    obtain ⟨a, e, ha, he⟩ := hsurj n _ hd
    refine ⟨(y + a, -e), ?_, ?_⟩
    · change x.1 - S.d n (y + a) ∈ _
      rw [map_add, ← sub_sub]
      exact Submodule.sub_mem _ hy ha
    · change x.2 - (f.app n (y + a) - T.d n (-e)) ∈ _
      rw [map_neg, sub_neg_eq_add, map_add, ← sub_sub, ← sub_sub]
      exact he

/-- Exactness of the cone gives injectivity on classes. -/
theorem injective_of_isExactAt_cone (f : Hom S T) {U : Set B} {n : ℕ}
    (h : (CochainSystem.cone f).IsExactAt U (n + 1)) {a : S.M (n + 1)} {b : T.M (n + 1)}
    (ha : S.d (n + 1) a ∈ S.vanish U (n + 2))
    (hb : f.app (n + 1) a - T.d (n + 1) b ∈ T.vanish U (n + 2)) :
    ∃ y, a - S.d n y ∈ S.vanish U (n + 1) :=
  let ⟨y, hy⟩ := h (a, b) ⟨ha, hb⟩
  ⟨y.1, hy.1⟩

/-- Exactness of the cone in degree `0` gives exactness of the target in degree `0`. -/
theorem isExactAt_zero_of_isExactAt_cone (f : Hom S T) {U : Set B}
    (h : (CochainSystem.cone f).IsExactAt U 0) : T.IsExactAt U 0 := fun b hb => by
  refine (h (0, b) ⟨?_, ?_⟩).2
  · change S.d 0 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  · change f.app 0 0 - T.d 0 b ∈ _
    rw [map_zero, zero_sub]
    exact Submodule.neg_mem _ hb

/-- Exactness of the cone gives surjectivity on classes. -/
theorem surjective_of_isExactAt_cone (f : Hom S T) {U : Set B} {n : ℕ}
    (h : (CochainSystem.cone f).IsExactAt U (n + 1)) {c : T.M (n + 1)}
    (hc : T.d (n + 1) c ∈ T.vanish U (n + 2)) :
    ∃ a e, S.d n a ∈ S.vanish U (n + 1) ∧ c - f.app n a - T.d n e ∈ T.vanish U (n + 1) := by
  obtain ⟨y, hy₁, hy₂⟩ := h (0, c) ⟨by
    change S.d (n + 1) 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _, by
    change f.app (n + 1) 0 - T.d (n + 1) c ∈ _
    rw [map_zero, zero_sub]
    exact Submodule.neg_mem _ hc⟩
  refine ⟨y.1, -y.2, ?_, ?_⟩
  · change (0 : S.M (n + 1)) - S.d n y.1 ∈ _ at hy₁
    rw [zero_sub] at hy₁
    simpa using Submodule.neg_mem _ hy₁
  · change c - (f.app n y.1 - T.d n y.2) ∈ _ at hy₂
    rwa [map_neg, sub_neg_eq_add, ← sub_add] at *

/-- Exactness over the whole space and over a subset gives exactness relative to the subset. -/
theorem exists_primitive_vanish {V : Set B} {n : ℕ} (huniv : S.IsExactAt Set.univ (n + 1))
    (hV : S.IsExactAt V n) {x : S.M (n + 1)} (hx : x ∈ S.vanish V (n + 1))
    (hdx : S.d (n + 1) x ∈ S.vanish Set.univ (n + 2)) :
    ∃ y ∈ S.vanish V n, x - S.d n y ∈ S.vanish Set.univ (n + 1) := by
  obtain ⟨y, hy⟩ := huniv x hdx
  have hd : S.d n y ∈ S.vanish V (n + 1) := by
    have h := Submodule.sub_mem _ hx (S.mono (Set.subset_univ V) _ hy)
    rwa [sub_sub_cancel] at h
  cases n with
  | zero => exact ⟨y, hV y hd, hy⟩
  | succ m =>
    obtain ⟨z, hz⟩ := hV y hd
    refine ⟨y - S.d m z, hz, ?_⟩
    rwa [map_sub, S.d_d, sub_zero]

end OpenCochains.CochainSystem
