/-
Carrying a linking transport of a family of bands along a homeomorphism.
-/
import Canon.Lemmas.Skein.LinkingSign.Defs

/-!
# Linking transports under a homeomorphism

Let `φ` be a homeomorphism of a manifold `M` which carries the centre lines of a family of
bands `b` onto the centre lines of a family of bands `b'`, line by line in some order.  It
carries the complement of the first centre lines onto the complement of the second ones, and a
path transport on the first complement becomes a path transport on the second.

* `Skein.exists_isLinkingTransport_of_image_core`: a linking transport `τ` of `b` is carried to
  a linking transport `τ'` of `b'` whose value on the image of a path is the value of `τ` on
  the path.  Only the sets of points of the centre lines matter: the bands may be numbered and
  parametrised differently.
* `Skein.IsBandFamily.exists_isLinkingTransport_of_homeomorph`: if `φ` carries `b` onto `b'`
  band by band and point by point, the two transports have the same push-off sign.
* `Skein.IsBandFamily.IsNull.of_homeomorph`: if the centre lines of `b` are null-homologous
  modulo two, so are the centre lines of `b'`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}

section Sets

variable {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

omit [TopologicalSpace M] in
/-- An injective map which carries the centre lines of a family of bands onto those of another
one, line by line in some order, carries exactly the points of the first centre lines to points
of the second. -/
theorem apply_mem_coreSet_iff {φ : M → M} (hinj : Function.Injective φ) (σ : Fin n ≃ Fin n')
    (hφ : ∀ i, φ '' range (fun s : ℝ => b i (s, 0)) = range fun s : ℝ => b' (σ i) (s, 0))
    (x : M) : φ x ∈ coreSet b' ↔ x ∈ coreSet b := by
  constructor
  · rintro ⟨j, s, h⟩
    obtain ⟨i, rfl⟩ := σ.surjective j
    have hx : φ x ∈ φ '' range (fun s : ℝ => b i (s, 0)) := by
      rw [hφ i]
      exact ⟨s, h⟩
    obtain ⟨_, ⟨s', rfl⟩, hy⟩ := hx
    exact ⟨i, s', hinj hy⟩
  · rintro ⟨i, s, rfl⟩
    have hx : φ (b i (s, 0)) ∈ range fun s : ℝ => b' (σ i) (s, 0) := by
      rw [← hφ i]
      exact mem_image_of_mem φ ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hx
    exact ⟨σ i, s', hs'⟩

omit [TopologicalSpace M] in
/-- An injective map which carries the centre lines of a family of bands onto those of another
one, line by line in some order, does the same for the centre lines other than one of them. -/
theorem apply_mem_coreSetOff_iff {φ : M → M} (hinj : Function.Injective φ)
    (σ : Fin n ≃ Fin n')
    (hφ : ∀ i, φ '' range (fun s : ℝ => b i (s, 0)) = range fun s : ℝ => b' (σ i) (s, 0))
    (i : Fin n) (x : M) : φ x ∈ coreSetOff b' (σ i) ↔ x ∈ coreSetOff b i := by
  constructor
  · rintro ⟨j, s, hj, h⟩
    obtain ⟨k, rfl⟩ := σ.surjective j
    have hx : φ x ∈ φ '' range (fun s : ℝ => b k (s, 0)) := by
      rw [hφ k]
      exact ⟨s, h⟩
    obtain ⟨_, ⟨s', rfl⟩, hy⟩ := hx
    exact ⟨k, s', fun hk => hj (congrArg σ hk), hinj hy⟩
  · rintro ⟨k, s, hk, rfl⟩
    have hx : φ (b k (s, 0)) ∈ range fun s : ℝ => b' (σ k) (s, 0) := by
      rw [← hφ k]
      exact mem_image_of_mem φ ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hx
    exact ⟨σ k, s', fun h => hk (σ.injective h), hs'⟩

/-- **Carrying a linking transport along a homeomorphism.**  Let a homeomorphism `φ` of the
space carry the centre lines of the family `b` onto the centre lines of the family `b'`, the
`i`-th one onto the `σ i`-th one as sets of points.  A linking transport `τ` of `b` is carried
to a linking transport `τ'` of `b'`: the value of `τ'` on a path `γ'` whose points are the
images under `φ` of the points of a path `γ` is the value of `τ` on `γ`.  In particular `τ'`
and `τ` agree on every path which `φ` fixes pointwise. -/
theorem exists_isLinkingTransport_of_image_core (φ : M ≃ₜ M) (σ : Fin n ≃ Fin n')
    (hφ : ∀ i, φ '' range (fun s : ℝ => b i (s, 0)) = range fun s : ℝ => b' (σ i) (s, 0))
    {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ) :
    ∃ τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ, IsLinkingTransport b' τ' ∧
      ∀ {x y : ↥(coreSet b)ᶜ} {x' y' : ↥(coreSet b')ᶜ} (γ : Path x y) (γ' : Path x' y'),
        (∀ t, φ (γ t : M) = (γ' t : M)) → τ'.toFun γ' = τ.toFun γ := by
  have hmem : ∀ x, φ x ∈ coreSet b' ↔ x ∈ coreSet b :=
    apply_mem_coreSet_iff φ.injective σ hφ
  have hmemOff : ∀ i x, φ x ∈ coreSetOff b' (σ i) ↔ x ∈ coreSetOff b i :=
    apply_mem_coreSetOff_iff φ.injective σ hφ
  -- the maps induced by `φ` and by its inverse between the complements
  let F : C(↥(coreSet b)ᶜ, ↥(coreSet b')ᶜ) :=
    ⟨fun x => ⟨φ x, fun h => x.2 ((hmem x).1 h)⟩, by fun_prop⟩
  let Finv : C(↥(coreSet b')ᶜ, ↥(coreSet b)ᶜ) :=
    ⟨fun x => ⟨φ.symm x, fun h => x.2 (by
      have := (hmem (φ.symm x)).2 h
      rwa [φ.apply_symm_apply] at this)⟩, by fun_prop⟩
  let Foff : ∀ i, C(↥(coreSetOff b i)ᶜ, ↥(coreSetOff b' (σ i))ᶜ) := fun i =>
    ⟨fun x => ⟨φ x, fun h => x.2 ((hmemOff i x).1 h)⟩, by fun_prop⟩
  -- the value of the carried transport on the image of a path
  have key : ∀ {x y : ↥(coreSet b)ᶜ} {x' y' : ↥(coreSet b')ᶜ} (γ : Path x y)
      (γ' : Path x' y'), (∀ t, φ (γ t : M) = (γ' t : M)) →
      (τ.comap Finv).toFun γ' = τ.toFun γ := by
    intro x y x' y' γ γ' h
    refine τ.toFun_congr _ _ fun t => Subtype.ext ?_
    change φ.symm (γ' t : M) = (γ t : M)
    rw [← h t, φ.symm_apply_apply]
  refine ⟨τ.comap Finv, ?_, key⟩
  intro j
  obtain ⟨i, rfl⟩ := σ.surjective j
  rintro ⟨ρ, hρ⟩
  refine hτ i ⟨ρ.comap (Foff i), PathTransport.ext' fun {x y} γ => ?_⟩
  have h1 : (ρ.comap (coreComplInclusion b' (σ i))).toFun (γ.map F.continuous) =
      τ.toFun γ := by
    rw [hρ]
    exact key γ _ fun t => rfl
  rw [← h1]
  exact ρ.toFun_congr _ _ fun t => rfl

end Sets

namespace IsBandFamily

variable {b b' : Fin n → ℝ × ℝ → M}

/-- **Carrying a linking transport along a homeomorphism of bands.**  Let a homeomorphism `φ`
of the manifold carry the family of bands `b` onto the family `b'`, point by point.  A linking
transport `τ` of `b` is carried to a linking transport `τ'` of `b'` with the same push-off
sign; the value of `τ'` on a path `γ'` whose points are the images under `φ` of the points of
a path `γ` is the value of `τ` on `γ`. -/
theorem exists_isLinkingTransport_of_homeomorph (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (φ : M ≃ₜ M)
    (hφ : ∀ i s t, |t| ≤ 1 → φ (b i (s, t)) = b' i (s, t))
    {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ) :
    ∃ τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ, IsLinkingTransport b' τ' ∧
      hb'.pushOffSign τ' = hb.pushOffSign τ ∧
      ∀ {x y : ↥(coreSet b)ᶜ} {x' y' : ↥(coreSet b')ᶜ} (γ : Path x y) (γ' : Path x' y'),
        (∀ t, φ (γ t : M) = (γ' t : M)) → τ'.toFun γ' = τ.toFun γ := by
  have hcore : ∀ i, φ '' range (fun s : ℝ => b i (s, 0)) =
      range fun s : ℝ => b' (Equiv.refl (Fin n) i) (s, 0) := by
    intro i
    rw [← range_comp]
    exact congrArg range (funext fun s => hφ i s 0 (by simp))
  obtain ⟨τ', hτ', key⟩ := exists_isLinkingTransport_of_image_core φ (Equiv.refl _) hcore hτ
  refine ⟨τ', hτ', ?_, key⟩
  unfold pushOffSign
  refine Finset.prod_congr rfl fun i _ => key _ _ fun t => ?_
  exact hφ i t 1 (by simp)

/-- The image under a homeomorphism of a family of bands whose centre lines are null-homologous
modulo two is such a family. -/
theorem IsNull.of_homeomorph {hb : IsBandFamily I b} (hnull : hb.IsNull)
    (hb' : IsBandFamily I b') (φ : M ≃ₜ M) (hφ : ∀ i s, φ (b i (s, 0)) = b' i (s, 0)) :
    hb'.IsNull := by
  intro ρ
  rw [← hnull (ρ.comap ⟨φ, φ.continuous⟩)]
  refine Finset.prod_congr rfl fun i _ => ρ.toFun_congr _ _ fun t => ?_
  exact (hφ i t).symm

end IsBandFamily

end Skein
