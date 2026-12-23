import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.TriangleLimit
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The cohomology of a limit of complexes

Let a complex be the limit of a sequence of complexes with surjective maps between them. Suppose
that the members of the sequence have finite cohomology in degree `i - 1`. Then the cohomology of
the limit in degree `i` is the limit of the cohomology of the members.

## Main result

* `Supplements.Towers.existsUnique_homology`
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace Supplements.Towers

/-- A sequence that is compatible up to the image of `d` has a compatible correction. -/
theorem exists_compatible_add {X Y : ℕ → Type*} [∀ m, AddCommGroup (X m)]
    [∀ m, AddCommGroup (Y m)] (d : ∀ m, Y m →+ X m) (t : ∀ m, X (m + 1) →+ X m)
    (s : ∀ m, Y (m + 1) →+ Y m) (hs : ∀ m, Function.Surjective (s m))
    (h : ∀ m y, t m (d (m + 1) y) = d m (s m y)) {x : ∀ m, X m}
    (hx : ∀ m, ∃ y, d m y = t m (x (m + 1)) - x m) :
    ∃ y : ∀ m, Y m, ∀ m, t m (x (m + 1) + d (m + 1) (y (m + 1))) = x m + d m (y m) := by
  choose b hb using hx
  choose r hr using hs
  refine ⟨fun m ↦ m.rec 0 fun m y ↦ r m (y - b m), fun m ↦ ?_⟩
  rw [map_add, h, hr, map_sub, hb]
  abel

section Represents

variable {B : Type*} [Category* B] [Abelian B] {R : Type*} [Ring R] (V : B ⥤ ModuleCat R)

/-- An element of a complex that represents a cohomology class. -/
def Represents (C : CochainComplex B ℤ) (i : ℤ) (x : V.obj (C.X i)) (h : V.obj (C.homology i)) :
    Prop :=
  ∃ z : V.obj (C.cycles i), V.map (C.iCycles i) z = x ∧ V.map (C.homologyπ i) z = h

variable {V} {C D : CochainComplex B ℤ} {i : ℤ} {x y : V.obj (C.X i)} {g h : V.obj (C.homology i)}

theorem Represents.add [V.Additive] (hx : Represents V C i x g) (hy : Represents V C i y h) :
    Represents V C i (x + y) (g + h) := by
  obtain ⟨z, rfl, rfl⟩ := hx
  obtain ⟨w, rfl, rfl⟩ := hy
  exact ⟨z + w, map_add _ _ _, map_add _ _ _⟩

theorem Represents.sub [V.Additive] (hx : Represents V C i x g) (hy : Represents V C i y h) :
    Represents V C i (x - y) (g - h) := by
  obtain ⟨z, rfl, rfl⟩ := hx
  obtain ⟨w, rfl, rfl⟩ := hy
  exact ⟨z - w, map_sub _ _ _, map_sub _ _ _⟩

omit [Abelian B] in
theorem map_comp_apply {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (x : V.obj X) :
    V.map (f ≫ g) x = V.map g (V.map f x) :=
  congr($(V.map_comp f g) x)

theorem Represents.map (hx : Represents V C i x h) (f : C ⟶ D) :
    Represents V D i (V.map (f.f i) x) (V.map (homologyMap f i) h) := by
  obtain ⟨z, rfl, rfl⟩ := hx
  refine ⟨V.map (cyclesMap f i) z, ?_, ?_⟩
  · rw [← map_comp_apply, ← map_comp_apply, cyclesMap_i]
  · rw [← map_comp_apply, ← map_comp_apply, homologyπ_naturality]

theorem Represents.d_eq_zero [V.Additive] (hx : Represents V C i x h) (j : ℤ) :
    V.map (C.d i j) x = 0 := by
  obtain ⟨z, rfl, rfl⟩ := hx
  rw [← map_comp_apply, iCycles_d, V.map_zero]
  rfl

variable [PreservesFiniteLimits V] [PreservesFiniteColimits V]

variable (h) in
theorem exists_represents : ∃ x, Represents V C i x h :=
  let ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (V.map (C.homologyπ i))).1 inferInstance h
  ⟨_, z, rfl, hz⟩

theorem exists_class [V.Additive] {j : ℤ} (hij : i + 1 = j) (hx : V.map (C.d i j) x = 0) :
    ∃ h, Represents V C i x h := by
  have h := ((ShortComplex.mk (C.iCycles i) (C.d i j) (by simp)).exact_of_f_is_kernel
    (C.cyclesIsKernel i j (by simp [hij]))).map V
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 h x hx
  exact ⟨_, z, hz, rfl⟩

theorem represents_zero_iff [V.Additive] :
    Represents V C i x 0 ↔ ∃ y, V.map (C.d (i - 1) i) y = x := by
  have h := ((ShortComplex.mk (C.toCycles (i - 1) i) (C.homologyπ i)
    (by simp)).exact_of_g_is_cokernel (C.homologyIsCokernel (i - 1) i (by simp))).map V
  constructor
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 h z hz
    exact ⟨y, congr(V.map $(C.toCycles_i (i - 1) i) y).symm.trans (map_comp_apply ..)⟩
  · rintro ⟨y, rfl⟩
    refine ⟨V.map (C.toCycles (i - 1) i) y, ?_, ?_⟩
    · rw [← map_comp_apply, toCycles_i]
    · rw [← map_comp_apply, toCycles_comp_homologyπ, V.map_zero]
      rfl

omit [PreservesFiniteColimits V] in
theorem Represents.eq [V.Additive] (hg : Represents V C i x g) (hh : Represents V C i x h) :
    g = h := by
  obtain ⟨z, hz, h⟩ := hg.sub hh
  rw [sub_self, ← map_zero (V.map (C.iCycles i)).hom] at hz
  rw [← sub_eq_zero, ← h, (ModuleCat.mono_iff_injective (V.map (C.iCycles i))).1 inferInstance hz,
    map_zero]

end Represents

section Limit

variable {B : Type*} [Category* B] [Abelian B] {R : Type*} [Ring R] {V : B ⥤ ModuleCat R}
  [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] {C : CochainComplex B ℤ}
  {D : ℕ → CochainComplex B ℤ} {t : ∀ m, D (m + 1) ⟶ D m} {p : ∀ m, C ⟶ D m}

/-- Let a complex be the limit of a sequence of complexes with surjective maps. If the members of
the sequence have finite cohomology in degree `i - 1`, then the cohomology of the limit in degree
`i` is the limit of the cohomology of the members. -/
theorem existsUnique_homology (hp : ∀ m, p (m + 1) ≫ t m = p m)
    (hC : ∀ (i : ℤ) (x : ∀ m, V.obj ((D m).X i)), (∀ m, V.map ((t m).f i) (x (m + 1)) = x m) →
      ∃! y : V.obj (C.X i), ∀ m, V.map ((p m).f i) y = x m)
    (ht : ∀ m i, Function.Surjective (V.map ((t m).f i))) {i : ℤ}
    (hD : ∀ m, Finite (V.obj ((D m).homology (i - 1)))) {h : ∀ m, V.obj ((D m).homology i)}
    (hh : ∀ m, V.map (homologyMap (t m) i) (h (m + 1)) = h m) :
    ∃! g : V.obj (C.homology i), ∀ m, V.map (homologyMap (p m) i) g = h m := by
  have hd {C D : CochainComplex B ℤ} (f : C ⟶ D) (i j : ℤ) (x : V.obj (C.X i)) :
      V.map (f.f j) (V.map (C.d i j) x) = V.map (D.d i j) (V.map (f.f i) x) := by
    rw [← map_comp_apply, ← map_comp_apply, f.comm]
  have hdd (C : CochainComplex B ℤ) (i j k : ℤ) (x : V.obj (C.X i)) :
      V.map (C.d j k) (V.map (C.d i j) x) = 0 := by
    rw [← map_comp_apply, C.d_comp_d, V.map_zero]
    rfl
  have hC' {i : ℤ} {x y : V.obj (C.X i)} (h : ∀ m, V.map ((p m).f i) x = V.map ((p m).f i) y) :
      x = y :=
    (hC i (fun m ↦ V.map ((p m).f i) y) fun m ↦ by
      rw [← map_comp_apply, ← comp_f, hp]).unique h fun _ ↦ rfl
  -- elements that are compatible up to coboundaries
  have key {i : ℤ} {x : ∀ m, V.obj ((D m).X i)}
      (hx : ∀ m, ∃ y, V.map ((D m).d (i - 1) i) y = V.map ((t m).f i) (x (m + 1)) - x m) :
      ∃ (c : V.obj (C.X i)) (y : ∀ m, V.obj ((D m).X (i - 1))),
        ∀ m, V.map ((p m).f i) c = x m + V.map ((D m).d (i - 1) i) (y m) := by
    obtain ⟨y, hy⟩ := exists_compatible_add (fun m ↦ (V.map ((D m).d (i - 1) i)).hom.toAddMonoidHom)
      (fun m ↦ (V.map ((t m).f i)).hom.toAddMonoidHom)
      (fun m ↦ (V.map ((t m).f (i - 1))).hom.toAddMonoidHom) (fun m ↦ ht m _)
      (fun m y ↦ hd (t m) _ _ y) hx
    obtain ⟨c, hc, -⟩ := hC i (fun m ↦ x m + V.map ((D m).d (i - 1) i) (y m)) hy
    exact ⟨c, y, hc⟩
  refine existsUnique_of_exists_of_unique ?_ fun g g' hg hg' ↦ ?_
  · choose x hx using fun m ↦ exists_represents (h m)
    obtain ⟨c, y, hc⟩ := key fun m ↦ represents_zero_iff.1 (by
      have := ((hx (m + 1)).map (t m)).sub (hx m)
      rwa [hh, sub_self] at this)
    obtain ⟨g, hg⟩ := exists_class rfl (hC' (y := 0) fun m ↦ by
      rw [hd, hc, map_add, (hx m).d_eq_zero, hdd, add_zero, map_zero])
    refine ⟨g, fun m ↦ (hg.map (p m)).eq ?_⟩
    have := (hx m).sub (represents_zero_iff.2 ⟨-y m, rfl⟩)
    rwa [map_neg, sub_neg_eq_add, sub_zero, ← hc] at this
  · obtain ⟨c, hc⟩ := exists_represents (g - g')
    choose b hb using fun m ↦ represents_zero_iff.1 (by
      have := hc.map (p m)
      rwa [map_sub, hg, hg', sub_self] at this)
    choose e he using fun m ↦ exists_class (V := V) (C := D m) (sub_add_cancel i 1)
      (x := V.map ((t m).f (i - 1)) (b (m + 1)) - b m) (by
        rw [map_sub, ← hd, hb, hb, ← map_comp_apply, ← comp_f, hp, sub_self])
    obtain ⟨k, hk⟩ := exists_compatible (H := fun m ↦ V.obj ((D m).homology (i - 1)))
      fun m k ↦ V.map (homologyMap (t m) (i - 1)) k + e m
    choose z hz using fun m ↦ exists_represents (k m)
    obtain ⟨c', y, hc'⟩ := key (x := fun m ↦ b m + z m) fun m ↦ represents_zero_iff.1 (by
      have := (((hz (m + 1)).map (t m)).add (he m)).sub (hz m)
      rw [hk, sub_self] at this
      convert this using 1
      rw [map_add]
      abel)
    exact sub_eq_zero.1 (hc.eq (represents_zero_iff.2 ⟨c', hC' fun m ↦ by
      rw [hd, hc', map_add, map_add, hb, (hz m).d_eq_zero, hdd, add_zero, add_zero]⟩))

end Limit

end Supplements.Towers
