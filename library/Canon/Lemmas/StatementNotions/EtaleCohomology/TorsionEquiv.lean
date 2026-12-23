/-
Isomorphisms of the cohomology of torsion elements of a flasque complex.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Framework

/-!
# Equivalences of torsion cohomology

The elements `x` of a flasque complex `J` with `N x = 0` form a complex `J[N]`. A homomorphism of
algebras is an equivalence if it induces isomorphisms of the cohomology of `J[N]`.

## Main results

* `EtaleCohomology.FlasqueComplex.IsTorsionEquiv.comp`, `of_comp_left`, `of_comp_right`: two of
  three.
* `EtaleCohomology.FlasqueComplex.isTorsionEquiv_algEquiv`: isomorphisms are equivalences.
-/

universe u v

namespace StatementNotions.EtaleCohomology.FlasqueComplex

variable {k : Type u} [CommRing k] (J : FlasqueComplex.{u, v} k) (N : ℕ)

/-- `x` is the differential of an element killed by `N`. -/
def IsTorsionBoundary : ∀ (n : ℕ) {R : Type u} [CommRing R] [Algebra k R], J.obj n R → Prop
  | 0, _, _, _, x => x = 0
  | n + 1, R, _, _, x => ∃ y : J.obj n R, N • y = 0 ∧ J.d n R y = x

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra k R] [Algebra k S]
  [Algebra k T]

/-- The homomorphism induces isomorphisms of the cohomology of the elements killed by `N`. -/
structure IsTorsionEquiv (f : R →ₐ[k] S) : Prop where
  injective (n : ℕ) (x : J.obj n R) (hNx : N • x = 0) (hx : J.d n R x = 0)
    (h : J.IsTorsionBoundary N n (J.map n f x)) : J.IsTorsionBoundary N n x
  surjective (n : ℕ) (y : J.obj n S) (hNy : N • y = 0) (hy : J.d n S y = 0) :
    ∃ x : J.obj n R, N • x = 0 ∧ J.d n R x = 0 ∧ J.IsTorsionBoundary N n (y - J.map n f x)

variable {J N}

namespace IsTorsionBoundary

variable {n : ℕ} {x y : J.obj n R}

lemma zero : J.IsTorsionBoundary N n (0 : J.obj n R) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, smul_zero _, map_zero _⟩

lemma add (hx : J.IsTorsionBoundary N n x) (hy : J.IsTorsionBoundary N n y) :
    J.IsTorsionBoundary N n (x + y) := by
  cases n with
  | zero =>
    obtain rfl : x = 0 := hx
    obtain rfl : y = 0 := hy
    exact add_zero _
  | succ n =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, by rw [smul_add, ha, hb, add_zero], map_add _ _ _⟩

lemma neg (hx : J.IsTorsionBoundary N n x) : J.IsTorsionBoundary N n (-x) := by
  cases n with
  | zero =>
    obtain rfl : x = 0 := hx
    exact neg_zero
  | succ n =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨-a, by rw [smul_neg, ha, neg_zero], map_neg _ _⟩

lemma sub (hx : J.IsTorsionBoundary N n x) (hy : J.IsTorsionBoundary N n y) :
    J.IsTorsionBoundary N n (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma map (hx : J.IsTorsionBoundary N n x) (f : R →ₐ[k] S) :
    J.IsTorsionBoundary N n (J.map n f x) := by
  cases n with
  | zero =>
    obtain rfl : x = 0 := hx
    exact map_zero _
  | succ n =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨J.map n f a, by rw [← map_nsmul, ha, map_zero], J.d_map _ _ _⟩

lemma smul_eq_zero (hx : J.IsTorsionBoundary N n x) : N • x = 0 := by
  cases n with
  | zero =>
    obtain rfl : x = 0 := hx
    exact smul_zero _
  | succ n =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [← map_nsmul, ha, map_zero]

end IsTorsionBoundary

/-- Isomorphisms are equivalences. -/
lemma isTorsionEquiv_algEquiv (e : R ≃ₐ[k] S) : J.IsTorsionEquiv N (e : R →ₐ[k] S) where
  injective n x _ _ h := by
    have h' := h.map (e.symm : S →ₐ[k] R)
    rwa [← J.map_comp, AlgEquiv.symm_comp, J.map_id] at h'
  surjective n y hNy hy := by
    refine ⟨J.map n (e.symm : S →ₐ[k] R) y, by rw [← map_nsmul, hNy, map_zero],
      by rw [J.d_map, hy, map_zero], ?_⟩
    rw [← J.map_comp, AlgEquiv.comp_symm, J.map_id, sub_self]
    exact .zero

namespace IsTorsionEquiv

variable {f : R →ₐ[k] S} {g : S →ₐ[k] T}

/-- Compositions of equivalences are equivalences. -/
lemma comp (hg : J.IsTorsionEquiv N g) (hf : J.IsTorsionEquiv N f) :
    J.IsTorsionEquiv N (g.comp f) where
  injective n x hNx hx h := by
    rw [J.map_comp] at h
    exact hf.injective n x hNx hx (hg.injective n _ (by rw [← map_nsmul, hNx, map_zero])
      (by rw [J.d_map, hx, map_zero]) h)
  surjective n z hNz hz := by
    obtain ⟨y, hNy, hy, h⟩ := hg.surjective n z hNz hz
    obtain ⟨x, hNx, hx, h'⟩ := hf.surjective n y hNy hy
    refine ⟨x, hNx, hx, ?_⟩
    have h'' := h.add (h'.map g)
    rwa [map_sub, sub_add_sub_cancel, ← J.map_comp] at h''

/-- If `g` and `g ∘ f` are equivalences, so is `f`. -/
lemma of_comp_left (hg : J.IsTorsionEquiv N g) (h : J.IsTorsionEquiv N (g.comp f)) :
    J.IsTorsionEquiv N f where
  injective n x hNx hx h' := h.injective n x hNx hx (by rw [J.map_comp]; exact h'.map g)
  surjective n y hNy hy := by
    obtain ⟨x, hNx, hx, h'⟩ := h.surjective n (J.map n g y) (by rw [← map_nsmul, hNy, map_zero])
      (by rw [J.d_map, hy, map_zero])
    refine ⟨x, hNx, hx, hg.injective n _
      (by rw [smul_sub, hNy, ← map_nsmul, hNx, map_zero, sub_zero])
      (by rw [map_sub, hy, J.d_map, hx, map_zero, sub_zero]) ?_⟩
    rwa [map_sub, ← J.map_comp]

/-- If `f` and `g ∘ f` are equivalences, so is `g`. -/
lemma of_comp_right (hf : J.IsTorsionEquiv N f) (h : J.IsTorsionEquiv N (g.comp f)) :
    J.IsTorsionEquiv N g where
  injective n y hNy hy h' := by
    obtain ⟨x, hNx, hx, hxy⟩ := hf.surjective n y hNy hy
    have h1 := h'.sub (hxy.map g)
    rw [map_sub, sub_sub_cancel, ← J.map_comp] at h1
    have h2 := hxy.add ((h.injective n x hNx hx h1).map f)
    rwa [sub_add_cancel] at h2
  surjective n z hNz hz := by
    obtain ⟨x, hNx, hx, h'⟩ := h.surjective n z hNz hz
    refine ⟨J.map n f x, by rw [← map_nsmul, hNx, map_zero], by rw [J.d_map, hx, map_zero], ?_⟩
    rwa [← J.map_comp]

/-- If torsion classes of `R` in one degree vanish, so do those of `S`. -/
lemma isTorsionBoundary (hf : J.IsTorsionEquiv N f) {n : ℕ}
    (h : ∀ x : J.obj n R, N • x = 0 → J.d n R x = 0 → J.IsTorsionBoundary N n x) {y : J.obj n S}
    (hNy : N • y = 0) (hy : J.d n S y = 0) : J.IsTorsionBoundary N n y := by
  obtain ⟨x, hNx, hx, hxy⟩ := hf.surjective n y hNy hy
  simpa using hxy.add ((h x hNx hx).map f)

/-- Equivalences do not change under isomorphisms. -/
lemma of_algEquiv {R' S' : Type u} [CommRing R'] [CommRing S'] [Algebra k R'] [Algebra k S']
    (hf : J.IsTorsionEquiv N f) (e : R ≃ₐ[k] R') (e' : S ≃ₐ[k] S') {f' : R' →ₐ[k] S'}
    (h : f'.comp (e : R →ₐ[k] R') = (e' : S →ₐ[k] S').comp f) : J.IsTorsionEquiv N f' :=
  .of_comp_right (isTorsionEquiv_algEquiv e) (h ▸ (isTorsionEquiv_algEquiv e').comp hf)

end IsTorsionEquiv

end StatementNotions.EtaleCohomology.FlasqueComplex
