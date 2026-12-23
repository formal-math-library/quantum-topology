import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Shift.Linear
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Isomorphisms on finite modules are seen at closed points

Let a noetherian ring `R` act on a triangulated category, and let `φ` be a map between homological
functors to the modules over `R` whose values at the shifts of an object `U` are finite.  Then `φ`
is bijective at the shifts of `U` as soon as it is so at the objects built from `U` on which a power
of some maximal ideal acts by zero.

## Main results

* `SatakeTheory.MainEquivalence.bijective_of_maximalIdeals`
-/

universe v

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

variable {R : Type*} [CommRing R]

/-- **Nakayama's lemma** for a finite module that some elements off a maximal ideal carry to its
multiples. -/
theorem exists_smul_eq_zero_of_smul_mem {K : Type*} [AddCommGroup K] [Module R K]
    [Module.Finite R K] {m : Ideal R} (hm : m.IsMaximal)
    (h : ∀ x : K, ∃ s ∉ m, s • x ∈ m • (⊤ : Submodule R K)) : ∃ s ∉ m, ∀ x : K, s • x = 0 := by
  have h₁ : (⊤ : Submodule R K) ≤ m • ⊤ := fun x _ => by
    obtain ⟨s, hs, hx⟩ := h x
    obtain ⟨a, b, hb, hab⟩ := hm.exists_inv hs
    have : x = a • s • x + b • x := by rw [smul_smul, ← add_smul, hab, one_smul]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem_smul hb trivial)
  obtain ⟨r, hr, h₀⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤
    Module.Finite.fg_top h₁
  exact ⟨r, fun hrm => hm.ne_top ((Ideal.eq_top_iff_one _).2 (by
    simpa using m.sub_mem hrm hr)), fun x => h₀ x trivial⟩

variable {T : Type*} [Category* T]

section Local

variable {H₁ H₂ : T ⥤ ModuleCat.{v} R} (φ : H₁ ⟶ H₂) (m : Ideal R) {X Y : T}

/-- A map of functors is injective at an object after localisation at `m`. -/
def IsInjectiveAt (X : T) : Prop :=
  ∀ x : H₁.obj X, φ.app X x = 0 → ∃ s ∉ m, s • x = 0

/-- A map of functors is surjective at an object after localisation at `m`. -/
def IsSurjectiveAt (X : T) : Prop :=
  ∀ y : H₂.obj X, ∃ s ∉ m, ∃ x, φ.app X x = s • y

variable {φ m}

/-- The maps of an isomorphism are inverse to each other on elements. -/
theorem map_hom_map_inv (H : T ⥤ ModuleCat.{v} R) (e : X ≅ Y) (y : H.obj Y) :
    H.map e.hom (H.map e.inv y) = y := by
  rw [← ModuleCat.comp_apply, ← H.map_comp, e.inv_hom_id, H.map_id]; rfl

/-- Injectivity at `m` is stable under isomorphisms. -/
theorem IsInjectiveAt.of_iso (e : X ≅ Y) (h : IsInjectiveAt φ m X) : IsInjectiveAt φ m Y :=
  fun x hx => by
    obtain ⟨s, hs, h₀⟩ := h (H₁.map e.inv x) (by rw [NatTrans.naturality_apply, hx, map_zero])
    exact ⟨s, hs, by rw [← map_hom_map_inv H₁ e x, ← map_smul, h₀, map_zero]⟩

/-- Surjectivity at `m` is stable under isomorphisms. -/
theorem IsSurjectiveAt.of_iso (e : X ≅ Y) (h : IsSurjectiveAt φ m X) : IsSurjectiveAt φ m Y :=
  fun y => by
    obtain ⟨s, hs, x, h₀⟩ := h (H₂.map e.inv y)
    exact ⟨s, hs, H₁.map e.hom x, by
      rw [NatTrans.naturality_apply, h₀, map_smul, map_hom_map_inv]⟩

end Local

variable [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T]

/-- Exactness of a homological functor to modules, on elements. -/
theorem exists_map_eq_of_map_eq_zero (H : T ⥤ ModuleCat.{v} R) [H.IsHomological] {X Y Z : T}
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧} (h : Triangle.mk f g δ ∈ distTriang T)
    (y : H.obj Y) (hy : H.map g y = 0) : ∃ x, H.map f x = y :=
  (ShortComplex.moduleCat_exact_iff _).1 (H.map_distinguished_exact _ h) y hy

/-- Composites in a triangle act by zero. -/
theorem map_map_eq_zero (H : T ⥤ ModuleCat.{v} R) [H.IsHomological] {X Y Z : T}
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧} (h : Triangle.mk f g δ ∈ distTriang T)
    (x : H.obj X) : H.map g (H.map f x) = 0 := by
  have : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ h
  rw [← ModuleCat.comp_apply, ← H.map_comp, this, H.map_zero]; rfl

variable [Linear R T] {H₁ H₂ : T ⥤ ModuleCat.{v} R} [H₁.IsHomological] [H₂.IsHomological]
  [H₁.Additive] [H₂.Additive] [H₁.Linear R] [H₂.Linear R] {φ : H₁ ⟶ H₂} {m : Ideal R}

omit [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] in
/-- A scalar on an object goes to the scalar on its value. -/
theorem map_smul_id (H : T ⥤ ModuleCat.{v} R) [H.Additive] [H.Linear R] (r : R) {M : T}
    (x : H.obj M) : H.map (r • 𝟙 M) x = r • x := by
  rw [H.map_smul, H.map_id]; rfl

section Cone

variable (hm : m.IsMaximal) {r : R} (hr : r ∈ m) {M N : T} {p : M ⟶ N} {d : N ⟶ M⟦(1 : ℤ)⟧}
  (h : Triangle.mk (r • 𝟙 M) p d ∈ distTriang T)

include hm hr h

/-- Injectivity at the cone of an element of `m` gives injectivity. -/
theorem isInjectiveAt_of_cone [IsNoetherianRing R] [Module.Finite R (H₁.obj M)]
    (h₀ : IsInjectiveAt φ m N) (h₁ : IsSurjectiveAt φ m (N⟦(-1 : ℤ)⟧)) : IsInjectiveAt φ m M := by
  obtain ⟨g, δ, h'⟩ : ∃ (g : N⟦(-1 : ℤ)⟧ ⟶ M) (δ : M ⟶ (N⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧),
      Triangle.mk g (r • 𝟙 M) δ ∈ distTriang T := by
    obtain ⟨δ, hδ⟩ : ∃ δ, Triangle.mk _ (r • 𝟙 M) δ ∈ distTriang T := ⟨_, inv_rot_of_distTriang _ h⟩
    exact ⟨_, δ, hδ⟩
  obtain ⟨s, hs, hK⟩ := exists_smul_eq_zero_of_smul_mem (K := LinearMap.ker (φ.app M).hom) hm
    (fun ⟨x, hx⟩ => by
      have hx : φ.app M x = 0 := hx
      obtain ⟨s, hs, hsx⟩ := h₀ (H₁.map p x) (by rw [NatTrans.naturality_apply, hx, map_zero])
      obtain ⟨a, ha⟩ := exists_map_eq_of_map_eq_zero H₁ h (s • x) (by rw [map_smul]; exact hsx)
      rw [map_smul_id] at ha
      obtain ⟨b, hb⟩ := exists_map_eq_of_map_eq_zero H₂ h' (φ.app M a) (by
        rw [map_smul_id, ← map_smul, ha, map_smul, hx, smul_zero])
      obtain ⟨t, ht, c, hc⟩ := h₁ b
      let z : H₁.obj M := t • a - H₁.map g c
      have hz : φ.app M z = 0 := by
        rw [map_sub, map_smul, NatTrans.naturality_apply, hc, map_smul, hb, sub_self]
      have hrz : r • z = (t * s) • x := by
        have : r • H₁.map g c = 0 := (map_smul_id H₁ r _).symm.trans (map_map_eq_zero H₁ h' c)
        rw [smul_sub, this, sub_zero, smul_comm, ha, smul_smul]
      refine ⟨t * s, fun hts => (hm.isPrime.mem_or_mem hts).elim ht hs, ?_⟩
      rw [show (t * s) • (⟨x, hx⟩ : LinearMap.ker (φ.app M).hom) = r • ⟨z, hz⟩ from
        Subtype.ext hrz.symm]
      exact Submodule.smul_mem_smul hr trivial)
  exact fun x hx => ⟨s, hs, congrArg Subtype.val (hK ⟨x, hx⟩)⟩

omit [H₁.Additive] [H₁.Linear R] in
/-- Surjectivity at the cone of an element of `m` gives surjectivity. -/
theorem isSurjectiveAt_of_cone [Module.Finite R (H₂.obj M)] (h₀ : IsSurjectiveAt φ m N)
    (h₁ : IsInjectiveAt φ m (M⟦(1 : ℤ)⟧)) : IsSurjectiveAt φ m M := by
  obtain ⟨δ, h'⟩ : ∃ δ, Triangle.mk p d δ ∈ distTriang T := ⟨_, rot_of_distTriang _ h⟩
  let K := LinearMap.range (φ.app M).hom
  obtain ⟨s, hs, hK⟩ := exists_smul_eq_zero_of_smul_mem (K := H₂.obj M ⧸ K) hm (fun y => by
    obtain ⟨y, rfl⟩ := K.mkQ_surjective y
    obtain ⟨s, hs, a, ha⟩ := h₀ (H₂.map p y)
    obtain ⟨t, ht, hta⟩ := h₁ (H₁.map d a) (by
      rw [NatTrans.naturality_apply, ha, map_smul, map_map_eq_zero H₂ h', smul_zero])
    obtain ⟨x, hx⟩ := exists_map_eq_of_map_eq_zero H₁ h' (t • a) (by rw [map_smul, hta])
    obtain ⟨b, hb⟩ := exists_map_eq_of_map_eq_zero H₂ h ((t * s) • y - φ.app M x) (by
      rw [map_sub, map_smul, ← NatTrans.naturality_apply, hx, map_smul, ha, smul_smul, sub_self])
    refine ⟨t * s, fun hts => (hm.isPrime.mem_or_mem hts).elim ht hs, ?_⟩
    have : (t * s) • K.mkQ y = r • K.mkQ b := by
      rw [← map_smul, ← map_smul, ← map_smul_id H₂ r b, hb, map_sub, eq_comm, sub_eq_self]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    rw [this]
    exact Submodule.smul_mem_smul hr trivial)
  exact fun y => by
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero K).1 (hK (K.mkQ y))
    exact ⟨s, hs, x, hx⟩

end Cone

variable [∀ n : ℤ, Functor.Linear R (shiftFunctor T n)]

omit [H₁.IsHomological] [H₂.IsHomological] [H₁.Additive] [H₂.Additive] [H₁.Linear R]
  [H₂.Linear R] in
/-- Shifts of the cones of scalars are cones of scalars. -/
theorem exists_shift_cone {r : R} (hr : r ∈ m) {M N : T} {p : M ⟶ N} {d : N ⟶ M⟦(1 : ℤ)⟧}
    (h : Triangle.mk (r • 𝟙 M) p d ∈ distTriang T) (i : ℤ) :
    ∃ r' ∈ m, ∃ (p' : M⟦i⟧ ⟶ N⟦i⟧) (d' : N⟦i⟧ ⟶ (M⟦i⟧)⟦(1 : ℤ)⟧),
      Triangle.mk (r' • 𝟙 (M⟦i⟧)) p' d' ∈ distTriang T := by
  have e : i.negOnePow • (shiftFunctor T i).map (r • 𝟙 M) =
      (((i.negOnePow : ℤ) : R) * r) • 𝟙 (M⟦i⟧) := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Units.smul_def, mul_smul,
      Int.cast_smul_eq_zsmul]
  obtain ⟨p', d', h'⟩ : ∃ (p' : M⟦i⟧ ⟶ N⟦i⟧) (d' : N⟦i⟧ ⟶ (M⟦i⟧)⟦(1 : ℤ)⟧),
      Triangle.mk (i.negOnePow • (shiftFunctor T i).map (r • 𝟙 M)) p' d' ∈ distTriang T :=
    ⟨_, _, Triangle.shift_distinguished _ h i⟩
  exact ⟨_, m.mul_mem_left _ hr, p', d', e ▸ h'⟩

variable [IsNoetherianRing R]

/-- **The cone of an element of `m`**: bijectivity at its shifts gives bijectivity. -/
theorem isBijectiveAt_of_cone (hm : m.IsMaximal) {r : R} (hr : r ∈ m) {M N : T} {p : M ⟶ N}
    {d : N ⟶ M⟦(1 : ℤ)⟧} (h : Triangle.mk (r • 𝟙 M) p d ∈ distTriang T)
    (h₁ : ∀ i : ℤ, Module.Finite R (H₁.obj (M⟦i⟧))) (h₂ : ∀ i : ℤ, Module.Finite R (H₂.obj (M⟦i⟧)))
    (hN : ∀ i : ℤ, IsInjectiveAt φ m (N⟦i⟧) ∧ IsSurjectiveAt φ m (N⟦i⟧)) (i : ℤ) :
    IsInjectiveAt φ m (M⟦i⟧) ∧ IsSurjectiveAt φ m (M⟦i⟧) := by
  have hi : ∀ i : ℤ, IsInjectiveAt φ m (M⟦i⟧) := fun i => by
    obtain ⟨r', hr', p', d', h'⟩ := exists_shift_cone hr h i
    exact isInjectiveAt_of_cone hm hr' h' (hN i).1
      ((hN (i - 1)).2.of_iso ((shiftFunctorAdd' T i (-1) (i - 1) (by omega)).app N))
  obtain ⟨r', hr', p', d', h'⟩ := exists_shift_cone hr h i
  exact ⟨hi i, isSurjectiveAt_of_cone hm hr' h' (hN i).2
    ((hi (i + 1)).of_iso ((shiftFunctorAdd T i 1).app M))⟩

omit [H₂.IsHomological] [H₁.IsHomological] [H₁.Additive] [H₂.Additive] [H₁.Linear R]
  [H₂.Linear R] [IsNoetherianRing R] in
/-- Elements that act on an object by zero act on its cones with square zero, and an element acts on
its own cone with square zero. -/
theorem smul_smul_id_eq_zero {r s : R} {M N : T} {p : M ⟶ N} {d : N ⟶ M⟦(1 : ℤ)⟧}
    (h : Triangle.mk (r • 𝟙 M) p d ∈ distTriang T) (hs : s • 𝟙 M = 0 ∨ s = r) :
    (s * s) • 𝟙 N = 0 := by
  have h₁ : s • p = 0 := by
    obtain hs | rfl := hs
    · rw [← Category.id_comp p, ← Linear.smul_comp, hs, zero_comp]
    · rw [← Category.id_comp p, ← Linear.smul_comp]
      exact comp_distTriang_mor_zero₁₂ _ h
  have h₂ : s • d = 0 := by
    obtain hs | rfl := hs
    · rw [← Category.comp_id d, ← CategoryTheory.Functor.map_id, ← Linear.comp_smul,
        ← Functor.map_smul, hs, Functor.map_zero, comp_zero]
    · rw [← Category.comp_id d, ← CategoryTheory.Functor.map_id, ← Linear.comp_smul,
        ← Functor.map_smul]
      exact comp_distTriang_mor_zero₃₁ _ h
  obtain ⟨g, hg⟩ : ∃ g, s • 𝟙 N = d ≫ g := Triangle.yoneda_exact₃ _ h (s • 𝟙 N)
    ((Linear.comp_smul _ _ _ p s (𝟙 N)).trans ((congrArg (s • ·) (Category.comp_id p)).trans h₁))
  rw [mul_smul, hg, ← Linear.smul_comp, h₂, zero_comp]

omit [H₂.IsHomological] [H₂.Additive] [H₁.Additive] [H₁.Linear R] [H₂.Linear R] in
/-- Values at the cones of scalars are finite if those at the object are. -/
theorem finite_obj_cone {r : R} {M N : T} {p : M ⟶ N} {d : N ⟶ M⟦(1 : ℤ)⟧}
    (h : Triangle.mk (r • 𝟙 M) p d ∈ distTriang T) (h₁ : ∀ i : ℤ, Module.Finite R (H₁.obj (M⟦i⟧)))
    (i : ℤ) : Module.Finite R (H₁.obj (N⟦i⟧)) := by
  obtain ⟨r', -, p', d', h'⟩ := exists_shift_cone (m := ⊤) trivial h i
  obtain ⟨δ, h''⟩ : ∃ δ, Triangle.mk p' d' δ ∈ distTriang T := ⟨_, rot_of_distTriang _ h'⟩
  have : Module.Finite R (H₁.obj ((M⟦i⟧)⟦(1 : ℤ)⟧)) :=
    Module.Finite.equiv (H₁.mapIso ((shiftFunctorAdd T i 1).app M)).toLinearEquiv
  have := isNoetherian_of_range_eq_ker (H₁.map p').hom (H₁.map d').hom (le_antisymm
    (by rintro _ ⟨x, rfl⟩; exact map_map_eq_zero H₁ h'' x)
    fun y hy => exists_map_eq_of_map_eq_zero H₁ h'' y hy)
  infer_instance

/-- **Isomorphisms on finite modules are seen at closed points.**  Let `Q` be a class of objects
that is closed under cones and contains `U`, and let the values of two homological functors at the
shifts of `U` be finite.  A map between them is bijective at the shifts of `U` if it is so at the
objects in `Q` on which a power of a maximal ideal is zero. -/
theorem bijective_of_maximalIdeals (Q : ObjectProperty T)
    (hQ : ∀ {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang T → Q X → Q Y → Q Z) {U : T} (hU : Q U)
    (h₁ : ∀ i : ℤ, Module.Finite R (H₁.obj (U⟦i⟧))) (h₂ : ∀ i : ℤ, Module.Finite R (H₂.obj (U⟦i⟧)))
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ X, Q X → (∃ n, ∀ r ∈ m ^ n, r • 𝟙 X = 0) →
      ∀ i : ℤ, Function.Bijective (φ.app (X⟦i⟧))) (i : ℤ) :
    Function.Bijective (φ.app (U⟦i⟧)) := by
  have key (m : Ideal R) (hm : m.IsMaximal) (l : List R) (hl : ∀ r ∈ l, r ∈ m) : ∀ M : T, Q M →
      (∀ i : ℤ, Module.Finite R (H₁.obj (M⟦i⟧))) → (∀ i : ℤ, Module.Finite R (H₂.obj (M⟦i⟧))) →
      ∃ N : T, Q N ∧ (∀ r : R, (r ∈ l ∨ ∃ n, r ^ n • 𝟙 M = 0) → ∃ n, r ^ n • 𝟙 N = 0) ∧
        ((∀ i : ℤ, IsInjectiveAt φ m (N⟦i⟧) ∧ IsSurjectiveAt φ m (N⟦i⟧)) →
          ∀ i : ℤ, IsInjectiveAt φ m (M⟦i⟧) ∧ IsSurjectiveAt φ m (M⟦i⟧)) := by
    induction l with
    | nil => exact fun M hM _ _ => ⟨M, hM, fun r hr => hr.elim (by simp) id, id⟩
    | cons r l ih =>
      intro M hM h₁ h₂
      obtain ⟨N₁, p, d, hT⟩ := distinguished_cocone_triangle (r • 𝟙 M)
      obtain ⟨N, hN, hN', hb⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) N₁
        (hQ _ _ _ hT hM hM) (finite_obj_cone hT h₁) (finite_obj_cone hT h₂)
      refine ⟨N, hN, fun s hs => hN' s ?_, fun h =>
        isBijectiveAt_of_cone hm (hl r List.mem_cons_self) hT h₁ h₂ (hb h)⟩
      obtain hs | ⟨n, hn⟩ := hs
      · obtain rfl | hs := List.mem_cons.1 hs
        · exact Or.inr ⟨2, by rw [pow_two]; exact smul_smul_id_eq_zero hT (Or.inr rfl)⟩
        · exact Or.inl hs
      · exact Or.inr ⟨n + n, by rw [pow_add]; exact smul_smul_id_eq_zero hT (Or.inl hn)⟩
  have hloc (m : Ideal R) (hm : m.IsMaximal) :
      IsInjectiveAt φ m (U⟦i⟧) ∧ IsSurjectiveAt φ m (U⟦i⟧) := by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian m
    have hsm : ∀ r ∈ s, r ∈ m := fun r hr => hs ▸ Submodule.subset_span hr
    obtain ⟨N, hN, hN', hb⟩ := key m hm s.toList (fun r hr => hsm r (by simpa using hr)) U hU h₁ h₂
    let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R (N ⟶ N) (𝟙 N))
    have hJ : m ≤ J.radical := by
      refine hs ▸ Submodule.span_le.2 fun r hr => ?_
      obtain ⟨n, hn⟩ := hN' r (Or.inl (by simpa using hr))
      exact ⟨n, hn⟩
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ (IsNoetherian.noetherian m)
    have h₀ := h m hm N hN ⟨n, fun r hr => hn hr⟩
    have h1 : (1 : R) ∉ m := fun h1 => hm.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    exact hb (fun j => ⟨fun x hx => ⟨1, h1, by
      rw [one_smul]; exact (h₀ j).1 (hx.trans (map_zero _).symm)⟩, fun y => by
        obtain ⟨x, hx⟩ := (h₀ j).2 y
        exact ⟨1, h1, x, by rw [one_smul, hx]⟩⟩) i
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R _ x)
    have hJ : J = ⊤ := by
      by_contra hJ
      obtain ⟨m, hm, hJm⟩ := J.exists_le_maximal hJ
      obtain ⟨s, hs, h₀⟩ := (hloc m hm).1 x hx
      exact hs (hJm h₀)
    have h1 : (1 : R) ∈ J := hJ ▸ trivial
    exact (one_smul R x).symm.trans h1
  · let K := LinearMap.range (φ.app (U⟦i⟧)).hom
    let J : Ideal R := K.comap (LinearMap.toSpanSingleton R _ y)
    have hJ : J = ⊤ := by
      by_contra hJ
      obtain ⟨m, hm, hJm⟩ := J.exists_le_maximal hJ
      obtain ⟨s, hs, x, h₀⟩ := (hloc m hm).2 y
      exact hs (hJm ⟨x, h₀⟩)
    obtain ⟨x, hx⟩ : (1 : R) ∈ J := hJ ▸ trivial
    exact ⟨x, hx.trans (one_smul R y)⟩

end SatakeTheory.MainEquivalence
