/-
The cup product with a relative cocycle of any positive degree.
-/
import Canon.Lemmas.OpenCochains.Gysin

/-!
# The product with a relative cocycle of any positive degree

For a map `f : W → B` and a relative cocycle `η` of `(W, D)` of degree `l + 1`, the map
`φ ↦ f^* φ ⌣ η` from the cochains of `B`, shifted by `l` degrees, to the cochains of `W` vanishing
on `D`.  Its cone is exact exactly when the product with `η` is an isomorphism in the sense of
`OpenCochains.HasThomIso`.  Exactness passes from the parts over the open subsets of the members of
a countable open cover to the whole base.

## Main definitions

* `OpenCochains.CochainSystem.shiftBy`: the system shifted by `l` degrees.
* `OpenCochains.degreeHom`: the map.

## Main results

* `OpenCochains.hasThomIso_iff`: the isomorphism and exactness of the cone.
* `OpenCochains.isExactAt_degreeHom_of_restrict`: exactness over a subset.
* `OpenCochains.hasThomIso_of_cover`: the isomorphism is a local property.
-/

universe u v w

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

namespace CochainSystem

variable {R : Type w} [CommRing R] {B : Type u} [TopologicalSpace B] (S : CochainSystem.{u, v} R B)
  (l : ℕ)

/-- The differential of the shifted system. -/
def shiftByD (n : ℕ) :
    (∀ j : {j : ℕ // j + l = n}, S.M j.1) →ₗ[R] ∀ j : {j : ℕ // j + l = n + 1}, S.M j.1 :=
  LinearMap.pi fun j => match j with
    | ⟨0, _⟩ => 0
    | ⟨i + 1, h⟩ => (S.d i).comp (LinearMap.proj (⟨i, by omega⟩ : {j : ℕ // j + l = n}))

/-- The system shifted by `l` degrees: in degree `n` the cochains of degree `j` with
`j + l = n`. -/
def shiftBy : CochainSystem.{u, v} R B where
  M n := ∀ j : {j : ℕ // j + l = n}, S.M j.1
  d := S.shiftByD l
  d_d n x := funext fun j => match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => map_zero (S.d 0)
    | ⟨i + 2, h⟩ => S.d_d i _
  vanish U n := Submodule.pi univ fun j => S.vanish U j.1
  d_mem U n x hx j _ := match j with
    | ⟨0, _⟩ => Submodule.zero_mem _
    | ⟨i + 1, h⟩ => S.d_mem U i _ (hx ⟨i, by omega⟩ trivial)
  mono U V h n x hx j _ := S.mono h _ (hx j trivial)
  exists_add U V n x hx := by
    choose a ha b hb hab using fun j => S.exists_add U V _ (x j) (hx j trivial)
    exact ⟨a, fun j _ => ha j, b, fun j _ => hb j, funext hab⟩
  small_zero U V hU hV x h₁ h₂ h₃ := by
    rintro ⟨j, hj⟩ -
    obtain rfl : j = 0 := by omega
    exact S.small_zero hU hV _ (h₁ ⟨0, hj⟩ trivial) (h₂ ⟨0, hj⟩ trivial)
      (h₃ ⟨1, by omega⟩ trivial)
  small_succ U V hU hV n x h₁ h₂ h₃ := by
    choose y hyU hyV hy using fun i : {j : ℕ // j + l = n} =>
      S.small_succ hU hV i.1 (x ⟨i.1 + 1, by omega⟩) (h₁ ⟨i.1 + 1, by omega⟩ trivial)
        (h₂ ⟨i.1 + 1, by omega⟩ trivial) (h₃ ⟨i.1 + 2, by omega⟩ trivial)
    refine ⟨y, fun i _ => hyU i, fun i _ => hyV i, ?_⟩
    rintro ⟨_ | i, hj⟩ -
    · change x ⟨0, hj⟩ - 0 ∈ S.vanish (U ∪ V) 0
      rw [sub_zero]
      exact S.small_zero hU hV _ (h₁ ⟨0, hj⟩ trivial) (h₂ ⟨0, hj⟩ trivial)
        (h₃ ⟨1, by omega⟩ trivial)
    · exact hy ⟨i, by omega⟩
  exists_limit V hm hV n x hx := by
    choose y hy using fun j => S.exists_limit V hm hV _ (fun k => x k j) fun k => hx k j trivial
    exact ⟨y, fun k j _ => hy j k⟩
  mem_iUnion V hm hV n x hx j _ := S.mem_iUnion V hm hV _ _ fun k => hx k j trivial

end CochainSystem

variable {R : Type} [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
  {f : C(W, B)} {D : Set W} {l : ℕ}

/-- The map of `degreeHom` in one degree. -/
noncomputable def degreeApp (f : C(W, B)) (η : relativeCocycles R W R D (l + 1)) (n : ℕ) :
    ((base R B).shiftBy l).M n →ₗ[R] relativeCochains R W R D (n + 1) :=
  if h : l ≤ n then
    (cupApp f η (n - l) (n + 1)).comp
      (LinearMap.proj (φ := fun j : {j : ℕ // j + l = n} => relativeCochains R B R (∅ : Set B) j.1)
        ⟨n - l, by omega⟩)
  else 0

/-- The map in a degree `j + l`. -/
theorem degreeApp_of_eq (η : relativeCocycles R W R D (l + 1)) {n j : ℕ} (h : j + l = n)
    (x : ((base R B).shiftBy l).M n) :
    degreeApp f η n x = cupApp f η j (n + 1) (x ⟨j, h⟩) := by
  obtain rfl : j = n - l := by omega
  rw [degreeApp, dif_pos (by omega)]
  rfl

/-- The map in a degree below `l`. -/
theorem degreeApp_of_lt (η : relativeCocycles R W R D (l + 1)) {n : ℕ} (h : n < l) :
    degreeApp f η n = 0 :=
  dif_neg (by omega)

/-- The map `φ ↦ f^* φ ⌣ η` for a relative cocycle `η` of degree `l + 1`, on the shifted
cochains. -/
noncomputable def degreeHom (f : C(W, B)) (η : relativeCocycles R W R D (l + 1)) :
    CochainSystem.Hom ((base R B).shiftBy l) (pair R f D) where
  app := degreeApp f η
  d_app n x := by
    rcases lt_or_ge n l with h | h
    · rw [degreeApp_of_lt η h, LinearMap.zero_apply, map_zero]
      rcases Nat.lt_or_ge (n + 1) l with h' | h'
      · rw [degreeApp_of_lt η h', LinearMap.zero_apply]
      · rw [degreeApp_of_eq η (j := 0) (by omega)]
        exact (map_zero (cupApp f η 0 (n + 1 + 1))).symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [degreeApp_of_eq η rfl, degreeApp_of_eq η (j := j + 1) (by omega)]
      refine Subtype.ext ((singularCoboundary_cochainCupAux_of_cocycle (p := j) (q := l + 1)
        (singularCochainMap R R j f (x ⟨j, rfl⟩).1) η.2.2).trans ?_)
      rw [← singularCochainMap_singularCoboundary]
      rfl
  app_mem U n x hx := by
    rcases lt_or_ge n l with h | h
    · rw [degreeApp_of_lt η h]
      exact Submodule.zero_mem _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [degreeApp_of_eq η rfl]
      exact cupApp_mem f η j (j + l + 1) U _ (hx ⟨j, rfl⟩ trivial)

/-- A cochain of degree `j` as a cochain of degree `j + l` of the shifted system. -/
def CochainSystem.toShiftBy {S : CochainSystem.{0, 0} R B} {n j : ℕ} (h : j + l = n) (y : S.M j) :
    (S.shiftBy l).M n :=
  fun k => (show j = k.1 by have := k.2; omega) ▸ y

/-- The cochain of `toShiftBy`. -/
theorem CochainSystem.toShiftBy_apply {S : CochainSystem.{0, 0} R B} {n j : ℕ} (h : j + l = n)
    (y : S.M j) : CochainSystem.toShiftBy h y ⟨j, h⟩ = y :=
  rfl

/-- A component of a cocycle of the shifted system is a cocycle. -/
theorem singularCoboundary_component {n j : ℕ} (h : j + l = n) {a : ((base R B).shiftBy l).M n}
    (ha : ((base R B).shiftBy l).d n a ∈ ((base R B).shiftBy l).vanish univ (n + 1)) :
    singularCoboundary R B R j (a ⟨j, h⟩).1 = 0 :=
  mem_pairVanish_univ_iff.1 (ha ⟨j + 1, by omega⟩ trivial)

variable {η : relativeCocycles R W R D (l + 1)}

/-- A cocycle of the base whose product with `η` is a relative coboundary is a coboundary. -/
theorem HasThomIso.mem_of_eq (h : HasThomIso f η) {n N : ℕ} (hN : n + l = N)
    {φ : singularCochain B R n} (hφ : singularCoboundary R B R n φ = 0)
    (b : relativeCochains R W R D N)
    (hb : (cupApp f η n (N + 1) ⟨φ, mem_relativeCochains_empty φ⟩).1 =
      singularCoboundary R W R N b.1) : φ ∈ singularCoboundariesB R B R n := by
  subst hN
  exact h.injective n ⟨φ, LinearMap.mem_ker.2 hφ⟩ b hb.symm

/-- A relative cocycle is a product with `η` up to a relative coboundary. -/
theorem HasThomIso.exists_of_eq (h : HasThomIso f η) {n N : ℕ} (hN : n + l = N)
    (c : relativeCochains R W R D (N + 1)) (hc : singularCoboundary R W R (N + 1) c.1 = 0) :
    ∃ (a : relativeCochains R B R (∅ : Set B) n) (e : relativeCochains R W R D N),
      singularCoboundary R B R n a.1 = 0 ∧
        c.1 = (cupApp f η n (N + 1) a).1 + singularCoboundary R W R N e.1 := by
  subst hN
  obtain ⟨a, e, he⟩ := h.cup_add n c hc
  exact ⟨⟨a.1, mem_relativeCochains_empty _⟩, e, LinearMap.mem_ker.1 a.2, he⟩

/-- A component of a cocycle of an exact cone is a coboundary. -/
theorem component_mem {n N : ℕ} (hN : n + l = N)
    (h : (CochainSystem.cone (degreeHom f η)).IsExactAt univ N)
    (x : (CochainSystem.cone (degreeHom f η)).M N)
    (hx : (CochainSystem.cone (degreeHom f η)).d N x ∈
      (CochainSystem.cone (degreeHom f η)).vanish univ (N + 1)) :
    (x.1 ⟨n, hN⟩).1 ∈ singularCoboundariesB R B R n := by
  cases N with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact mem_singularCoboundaries_zero_iff.2
      (mem_pairVanish_univ_iff.1 ((h x hx).1 ⟨0, hN⟩ trivial))
  | succ m =>
    obtain ⟨y, hy⟩ := h x hx
    have h' := mem_pairVanish_univ_iff.1 (hy.1 ⟨n, hN⟩ trivial)
    cases n with
    | zero => exact mem_singularCoboundaries_zero_iff.2 ((sub_zero _).symm.trans h')
    | succ i =>
      exact mem_singularCoboundaries_succ_iff.2 ⟨(y.1 ⟨i, by omega⟩).1, (sub_eq_zero.1 h').symm⟩

/-- The product with `η` is an isomorphism exactly when the cone of the map is exact. -/
theorem hasThomIso_iff :
    HasThomIso f η ↔ ∀ n, (CochainSystem.cone (degreeHom f η)).IsExactAt univ n := by
  refine ⟨fun h => CochainSystem.isExactAt_cone _ univ ?_ ?_ ?_ ?_, fun h => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun b hb => mem_pairVanish_univ_iff.2 (h.zero b (mem_pairVanish_univ_iff.1 hb))
  · rintro a b ha hb ⟨j, hj⟩ -
    obtain rfl : j = 0 := by omega
    refine mem_pairVanish_univ_iff.2 (mem_singularCoboundaries_zero_iff.1
      (h.mem_of_eq hj (singularCoboundary_component hj ha) b ?_))
    have h' := mem_pairVanish_univ_iff.1 hb
    rw [show (degreeHom f η).app 0 a = _ from degreeApp_of_eq η hj a] at h'
    exact sub_eq_zero.1 h'
  · intro n a b ha hb
    rcases lt_or_ge (n + 1) l with hl | hl
    · exact ⟨0, fun j _ => absurd j.2 (by omega)⟩
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hl
      have h' := mem_pairVanish_univ_iff.1 hb
      rw [show (degreeHom f η).app (n + 1) a = _ from degreeApp_of_eq η hj.symm a] at h'
      have hm := h.mem_of_eq hj.symm (singularCoboundary_component hj.symm ha) b
        (sub_eq_zero.1 h')
      match j, hj, hm with
      | 0, hj, hm =>
        refine ⟨0, ?_⟩
        rintro ⟨k, hk⟩ -
        obtain rfl : k = 0 := by omega
        rw [map_zero, sub_zero]
        exact mem_pairVanish_univ_iff.2 (mem_singularCoboundaries_zero_iff.1 hm)
      | i + 1, hj, hm =>
        obtain ⟨y, hy⟩ := mem_singularCoboundaries_succ_iff.1 hm
        refine ⟨CochainSystem.toShiftBy (by omega) ⟨y, mem_relativeCochains_empty y⟩, ?_⟩
        rintro ⟨k, hk⟩ -
        obtain rfl : k = i + 1 := by omega
        exact mem_pairVanish_univ_iff.2 (sub_eq_zero.2 hy.symm)
  · intro n c hc
    have hc' := mem_pairVanish_univ_iff.1 hc
    rcases lt_or_ge n l with hl | hl
    · obtain ⟨e, he⟩ := h.primitive n hl c hc'
      refine ⟨0, e, ?_, ?_⟩
      · rw [map_zero]
        exact Submodule.zero_mem _
      · rw [map_zero, sub_zero]
        exact mem_pairVanish_univ_iff.2 (sub_eq_zero.2 he)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hl
      obtain ⟨a, e, ha, he⟩ := h.exists_of_eq hj.symm c hc'
      refine ⟨CochainSystem.toShiftBy hj.symm a, e, ?_, ?_⟩
      · rintro ⟨k, hk⟩ -
        obtain rfl : k = j + 1 := by omega
        exact mem_pairVanish_univ_iff.2 ha
      · rw [show (degreeHom f η).app n _ = _ from degreeApp_of_eq η hj.symm _]
        exact mem_pairVanish_univ_iff.2 (by
          change c.1 - (cupApp f η j (n + 1) a).1 - singularCoboundary R W R n e.1 = 0
          rw [he, add_sub_cancel_left, sub_self])
  · exact fun c hc => mem_pairVanish_univ_iff.1
      (CochainSystem.isExactAt_zero_of_isExactAt_cone _ (h 0) c (mem_pairVanish_univ_iff.2 hc))
  · intro n hn c hc
    obtain ⟨a, e, -, he⟩ := CochainSystem.surjective_of_isExactAt_cone _ (h (n + 1)) (c := c)
      (mem_pairVanish_univ_iff.2 hc)
    rw [show (degreeHom f η).app n = 0 from degreeApp_of_lt η hn, LinearMap.zero_apply,
      sub_zero] at he
    exact ⟨e, sub_eq_zero.1 (mem_pairVanish_univ_iff.1 he)⟩
  · intro n c hc
    obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone _ (h (n + l + 1)) (c := c)
      (mem_pairVanish_univ_iff.2 hc)
    refine ⟨⟨(a ⟨n, rfl⟩).1, LinearMap.mem_ker.2 (singularCoboundary_component rfl ha)⟩, e, ?_⟩
    rw [show (degreeHom f η).app (n + l) a = _ from degreeApp_of_eq η rfl a] at he
    have h' := mem_pairVanish_univ_iff.1 he
    change c.1 - (cupApp f η n (n + l + 1) (a ⟨n, rfl⟩)).1 -
      singularCoboundary R W R (n + l) e.1 = 0 at h'
    rw [sub_sub, sub_eq_zero] at h'
    exact h'
  · intro n φ b hb
    refine component_mem rfl (h (n + l))
      (CochainSystem.toShiftBy rfl ⟨φ.1, mem_relativeCochains_empty φ.1⟩, b) ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩ -
      obtain rfl : k = n + 1 := by omega
      exact mem_pairVanish_univ_iff.2 (LinearMap.mem_ker.1 φ.2)
    · refine mem_pairVanish_univ_iff.2 ?_
      change ((degreeHom f η).app (n + l) _).1 - singularCoboundary R W R (n + l) b.1 = 0
      rw [show (degreeHom f η).app (n + l) _ = _ from degreeApp_of_eq η rfl _, hb]
      exact sub_self _

/-- The restriction of shifted systems. -/
def CochainSystem.Restriction.shiftBy {B' : Type} [TopologicalSpace B']
    {S : CochainSystem.{0, 0} R B} {S' : CochainSystem.{0, 0} R B'} {U : Set B}
    (r : CochainSystem.Restriction S S' U) (l : ℕ) :
    CochainSystem.Restriction (S.shiftBy l) (S'.shiftBy l) U where
  res n := LinearMap.pi fun j =>
    (r.res j.1).comp (LinearMap.proj (φ := fun j : {j : ℕ // j + l = n} => S.M j.1) j)
  res_d n x := funext fun j => match j with
    | ⟨0, _⟩ => map_zero (r.res 0)
    | ⟨i + 1, h⟩ => r.res_d i _
  surjective n y := by
    choose x hx using fun j : {j : ℕ // j + l = n} => r.surjective j.1 (y j)
    exact ⟨x, funext hx⟩
  mem_iff n x := forall₂_congr fun j _ => r.mem_iff j.1 (x j)

/-- The cone of the product is exact over `U` when that of the restricted product is exact. -/
theorem isExactAt_degreeHom_of_restrict {U : Set B} {n : ℕ}
    (h : (CochainSystem.cone (degreeHom (overMap f U) (restrictCocycle f U η))).IsExactAt univ n) :
    (CochainSystem.cone (degreeHom f η)).IsExactAt U n :=
  h.of_restriction (((baseRestriction U).shiftBy l).cone (f := degreeHom f η)
    (f' := degreeHom (overMap f U) (restrictCocycle f U η)) (pairRestriction f D U)
    fun m a => by
    rcases lt_or_ge m l with hl | hl
    · rw [show (degreeHom f η).app m = 0 from degreeApp_of_lt η hl,
        show (degreeHom (overMap f U) (restrictCocycle f U η)).app m = 0 from degreeApp_of_lt _ hl]
      exact map_zero _
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hl
      rw [show (degreeHom f η).app m a = _ from degreeApp_of_eq η hj.symm a,
        show (degreeHom (overMap f U) (restrictCocycle f U η)).app m _ = _ from
          degreeApp_of_eq _ hj.symm _]
      exact restrictOver_cupApp f U η j (m + 1) _)

/-- **The Thom isomorphism is local**: it holds for a map when it holds over every open set
contained in a member of a countable open cover. -/
theorem hasThomIso_of_cover {U : ℕ → Set B} (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (h : ∀ i (V : Set B), IsOpen V → V ⊆ U i → HasThomIso (overMap f V) (restrictCocycle f V η)) :
    HasThomIso f η :=
  hasThomIso_iff.2 fun n => CochainSystem.isExactAt_univ hU hcover (n := n)
    (fun i V hV hVi m _ => isExactAt_degreeHom_of_restrict (hasThomIso_iff.1 (h i V hV hVi) m)) n
    le_rfl

/-- The isomorphism passes along homeomorphisms of the total spaces. -/
theorem HasThomIso.of_homeomorph {W' : Type} [TopologicalSpace W'] {f' : C(W', B)} {D' : Set W'}
    {h : W' ≃ₜ W} (hf : ∀ x, f' x = f (h x)) (hD : D' = h ⁻¹' D)
    {η' : relativeCocycles R W' R D' (l + 1)}
    (hη : η'.1 = singularCochainMap R R (l + 1) (h : C(W', W)) η.1) (he : HasThomIso f' η') :
    HasThomIso f η :=
  hasThomIso_iff.2 fun n => (hasThomIso_iff.1 he n).of_restriction
    ((CochainSystem.Restriction.refl ((base R B).shiftBy l)).cone (f := degreeHom f η)
      (f' := degreeHom f' η') (homeomorphRestriction hD) fun m a => by
      rcases lt_or_ge m l with hl | hl
      · rw [show (degreeHom f η).app m = 0 from degreeApp_of_lt η hl,
          show (degreeHom f' η').app m = 0 from degreeApp_of_lt _ hl]
        exact map_zero _
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hl
        rw [show (degreeHom f η).app m a = _ from degreeApp_of_eq η hj.symm a,
          show (degreeHom f' η').app m _ = _ from degreeApp_of_eq _ hj.symm _]
        exact homeomorphRestriction_cupApp hf hD hη j (m + 1) _)

/-- The coboundary of the product of a cocycle with a cochain, with the sign of the cocycle. -/
theorem singularCoboundary_cup_of_cocycle {n q : ℕ} {a : singularCochain W R n}
    (ha : singularCoboundary R W R n a = 0) (z : singularCochain W R q) :
    singularCoboundary R W R (n + q)
        ((-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n q (n + q) a z) =
      cochainCupAux (LinearMap.mul R R) n (q + 1) (n + q + 1) a (singularCoboundary R W R q z) := by
  rw [map_zsmul, singularCoboundary_cochainCupAux, ha, map_zero, LinearMap.zero_apply, zero_add,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The isomorphism depends on the class of the cocycle only. -/
theorem HasThomIso.congr (h : HasThomIso f η) {η' : relativeCocycles R W R D (l + 1)}
    (hη : (Submodule.Quotient.mk η : relativeCohomology R W R D (l + 1)) =
      Submodule.Quotient.mk η') : HasThomIso f η' := by
  obtain ⟨e₀, he₀, hd⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff _ _).1 hη)
  have hcoc : ∀ {n : ℕ} (a : singularCocyclesB R B R n),
      singularCoboundary R W R n (singularCochainMap R R n f a.1) = 0 := fun a => by
    rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 a.2, map_zero]
  have key : ∀ {n : ℕ} (a : singularCocyclesB R B R n),
      singularCoboundary R W R (n + l) ((-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n l (n + l)
          (singularCochainMap R R n f a.1) e₀) =
        cochainCupAux (LinearMap.mul R R) n (l + 1) (n + (l + 1))
            (singularCochainMap R R n f a.1) η.1 -
          cochainCupAux (LinearMap.mul R R) n (l + 1) (n + (l + 1))
            (singularCochainMap R R n f a.1) η'.1 := fun a => by
    rw [singularCoboundary_cup_of_cocycle (hcoc a), hd, map_sub]
    rfl
  have hmem : ∀ {n : ℕ} (a : singularCochain W R n), (-1 : ℤ) ^ n •
      cochainCupAux (LinearMap.mul R R) n l (n + l) a e₀ ∈ relativeCochains R W R D (n + l) :=
    fun a => zsmul_mem (mem_relativeCochains_iff_isVanishingOn.2
      ((mem_relativeCochains_iff_isVanishingOn.1 he₀).cochainCupAux_right (LinearMap.mul R R) _ _
        a)) _
  refine ⟨h.zero, h.primitive, fun n c hc => ?_, fun n φ b hb => ?_⟩
  · obtain ⟨a, e, he⟩ := h.cup_add n c hc
    refine ⟨a, e + ⟨_, hmem (singularCochainMap R R n f a.1)⟩, ?_⟩
    change c.1 = _ + singularCoboundary R W R (n + l) (e.1 + _)
    rw [map_add, key, he]
    abel
  · refine h.injective n φ (b + ⟨_, hmem (singularCochainMap R R n f φ.1)⟩) ?_
    change singularCoboundary R W R (n + l) (b.1 + _) = _
    rw [map_add, key, hb, add_sub_cancel]

end OpenCochains
