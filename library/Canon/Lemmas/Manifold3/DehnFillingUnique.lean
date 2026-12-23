/-
Uniqueness of Dehn filling.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.Topology.SolidTorusExtension
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Dehn filling is determined by the slope curves

The relation `Manifold3.IsDehnFilling N T c M` describes the filled space `M` only through
embeddings of `N` and of solid tori. This file shows that it nevertheless determines `M` up to
homeomorphism.

* `Manifold3.IsDehnFillingGluing.exists_homeomorph`: two fillings of `N` along the same tori with
  the same slope curves are homeomorphic by a homeomorphism commuting with the inclusions of `N`
  and matching the meridian discs `D² × {1}` of the solid tori.
* `Manifold3.IsDehnFillingGluing.exists_homeomorph_image_union`: so a subset of `N` capped off by
  the meridian discs in one filling is carried onto the same subset capped off in the other.
* `Manifold3.IsDehnFillingVia.exists_homeomorph`: two fillings of `N` along the same tori with the
  same slope curves are homeomorphic by a homeomorphism commuting with the inclusions of `N`.
* `Manifold3.IsDehnFilling.nonempty_homeomorph`: the filled space is unique up to homeomorphism.

The proof compares the two attaching maps of each solid torus. They differ by a homeomorphism of
the boundary torus which fixes the meridian pointwise; by
`SolidTorusExtension.exists_homeomorph_extension` it extends over the solid torus. The two filled
spaces are then quotients of the same disjoint union with the same fibres.
-/

open Set Topology Metric

namespace Manifold3

open SolidTorusExtension

/-- If an embedding `b : A → M` has the same range as the image of a set `T` under an embedding
`j : N → M`, then `b` factors through a homeomorphism of `A` onto `T`. -/
theorem exists_homeomorph_of_range_eq_image {A N M : Type*} [TopologicalSpace A]
    [TopologicalSpace N] [TopologicalSpace M] {b : A → M} {j : N → M} (hb : IsEmbedding b)
    (hj : IsEmbedding j) {T : Set N} (h : range b = j '' T) :
    ∃ a : A ≃ₜ T, ∀ p, j (a p) = b p := by
  let e1 : A ≃ₜ range b := hb.toHomeomorph
  let e2 : range b ≃ₜ j '' T := Homeomorph.setCongr h
  let e3 : T ≃ₜ j '' T := hj.homeomorphImage T
  refine ⟨e1.trans (e2.trans e3.symm), fun p => ?_⟩
  have h1 : e3 (e3.symm (e2 (e1 p))) = e2 (e1 p) := e3.apply_symm_apply _
  have h2 : ((e3 (e3.symm (e2 (e1 p))) : j '' T) : M) = j (e3.symm (e2 (e1 p))) := rfl
  have h3 : ((e2 (e1 p) : j '' T) : M) = b p := rfl
  show j (e3.symm (e2 (e1 p))) = b p
  rw [← h2, h1, h3]

/-- The meridian of the solid torus is the curve `u ↦ (u, 1)` of the torus. -/
theorem torusToSolidTorus_one (u : Circle) : torusToSolidTorus (u, 1) = solidTorusMeridian u :=
  rfl

variable {N M M' : Type*} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace M']

/-- Two ways of attaching a solid torus to a space `N` along the same torus `T` with the same
meridian curve `c` differ by a homeomorphism of the solid torus: it matches the two attaching
maps along the torus, and it fixes the meridian disc `D² × {1}` pointwise. -/
theorem exists_homeomorph_solidTorus_of_meridian {j : N → M} {j' : N → M'}
    {g : closedBall (0 : ℂ) 1 × Circle → M} {g' : closedBall (0 : ℂ) 1 × Circle → M'}
    {T : Set N} {c : Circle → N} (hj : IsEmbedding j) (hj' : IsEmbedding j')
    (hg : IsEmbedding g) (hg' : IsEmbedding g')
    (hint : range j ∩ range g = j '' T) (hint' : range j' ∩ range g' = j' '' T)
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' T) (hbd' : g' '' {x | ‖(x.1 : ℂ)‖ = 1} = j' '' T)
    (hmer : ∀ u, g (solidTorusMeridian u) = j (c u))
    (hmer' : ∀ u, g' (solidTorusMeridian u) = j' (c u)) :
    ∃ Ψ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x y, g x = j y ↔ g' (Ψ x) = j' y) ∧ ∀ w : closedBall (0 : ℂ) 1, Ψ (w, 1) = (w, 1) := by
  have hr : range (g ∘ torusToSolidTorus) = j '' T := by
    rw [range_comp, range_torusToSolidTorus, hbd]
  have hr' : range (g' ∘ torusToSolidTorus) = j' '' T := by
    rw [range_comp, range_torusToSolidTorus, hbd']
  obtain ⟨a, ha⟩ := exists_homeomorph_of_range_eq_image
    (hg.comp isEmbedding_torusToSolidTorus) hj hr
  obtain ⟨a', ha'⟩ := exists_homeomorph_of_range_eq_image
    (hg'.comp isEmbedding_torusToSolidTorus) hj' hr'
  have hψ : ∀ u : Circle, (a.trans a'.symm) (u, 1) = (u, 1) := by
    intro u
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
    apply Subtype.ext
    have h1 : (a (u, 1) : N) = c u := hj.injective ((ha (u, 1)).trans (hmer u))
    have h2 : (a' (u, 1) : N) = c u := hj'.injective ((ha' (u, 1)).trans (hmer' u))
    rw [h1, h2]
  obtain ⟨Ψ, hΨ, hΨ1⟩ := exists_homeomorph_extension (a.trans a'.symm) hψ
  have hΨ' : ∀ p : Circle × Circle,
      Ψ (torusToSolidTorus p) = torusToSolidTorus ((a.trans a'.symm) p) := fun p => hΨ p.1 p.2
  have key : ∀ p : Circle × Circle,
      g (torusToSolidTorus p) = j (a p) ∧ g' (Ψ (torusToSolidTorus p)) = j' (a p) := by
    intro p
    refine ⟨(ha p).symm, ?_⟩
    rw [hΨ' p]
    have h1 := ha' ((a.trans a'.symm) p)
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] at h1
    exact h1.symm
  refine ⟨Ψ, fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩, hΨ1⟩
  · have hmem : g x ∈ g '' {x | ‖(x.1 : ℂ)‖ = 1} := by
      rw [hbd, ← hint]
      exact ⟨⟨y, hxy.symm⟩, mem_range_self x⟩
    obtain ⟨x', hx', hxx'⟩ := hmem
    rw [hg.injective hxx', ← range_torusToSolidTorus] at hx'
    obtain ⟨p, rfl⟩ := hx'
    have hy : y = a p := hj.injective (hxy.symm.trans (key p).1)
    rw [hy]
    exact (key p).2
  · have hmem : g' (Ψ x) ∈ g' '' {x | ‖(x.1 : ℂ)‖ = 1} := by
      rw [hbd', ← hint']
      exact ⟨⟨y, hxy.symm⟩, mem_range_self _⟩
    obtain ⟨x', hx', hxx'⟩ := hmem
    rw [hg'.injective hxx', ← range_torusToSolidTorus] at hx'
    obtain ⟨p', hp'⟩ := hx'
    have hx : x = torusToSolidTorus ((a.trans a'.symm).symm p') := by
      apply Ψ.injective
      rw [hΨ', Homeomorph.apply_symm_apply, hp']
    rw [hx] at hxy ⊢
    have hy : y = a ((a.trans a'.symm).symm p') :=
      hj'.injective (hxy.symm.trans (key _).2)
    rw [hy]
    exact (key _).1

/-- A space covered by the images of a closed embedding `j` and of finitely many closed
embeddings `g i` is a quotient of the disjoint union of their sources. -/
theorem isQuotientMap_sumElim_sigma {ι : Type*} [Finite ι] {V : Type*} [TopologicalSpace V]
    {j : N → M} {g : ι → V → M} (hj : IsClosedEmbedding j) (hg : ∀ i, IsClosedEmbedding (g i))
    (hcov : (range j ∪ ⋃ i, range (g i)) = univ) :
    IsQuotientMap (Sum.elim j (fun p : Σ _ : ι, V => g p.1 p.2)) := by
  have hc : Continuous (fun p : Σ _ : ι, V => g p.1 p.2) :=
    continuous_sigma fun i => (hg i).continuous
  have hcl : IsClosedMap (fun p : Σ _ : ι, V => g p.1 p.2) := by
    intro C hC
    have : (fun p : Σ _ : ι, V => g p.1 p.2) '' C =
        ⋃ i, g i '' ((fun x => (⟨i, x⟩ : Σ _ : ι, V)) ⁻¹' C) := by
      ext m
      constructor
      · rintro ⟨⟨i, x⟩, hx, rfl⟩
        exact mem_iUnion.2 ⟨i, x, hx, rfl⟩
      · intro hm
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hm
        exact ⟨⟨i, x⟩, hx, rfl⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      (hg i).isClosedMap _ (hC.preimage continuous_sigmaMk)
  refine (hj.isClosedMap.sumElim hcl).isQuotientMap (hj.continuous.sumElim hc) ?_
  intro m
  have hm : m ∈ range j ∪ ⋃ i, range (g i) := hcov ▸ mem_univ m
  rcases hm with ⟨y, rfl⟩ | hm
  · exact ⟨Sum.inl y, rfl⟩
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hm
    exact ⟨Sum.inr ⟨i, x⟩, rfl⟩

variable {ι : Type*} [Finite ι] {T : ι → Set N} {c : ι → Circle → N}

/-- **Uniqueness of Dehn filling, with the gluing maps.** Two spaces obtained from `N` by
attaching solid tori along the same tori with the same meridian curves are homeomorphic, by a
homeomorphism which commutes with the two inclusions of `N` and carries each meridian disc
`D² × {1}` of the first filling onto the corresponding meridian disc of the second, pointwise. -/
theorem IsDehnFillingGluing.exists_homeomorph {j : N → M} {j' : N → M'}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} {g' : ι → closedBall (0 : ℂ) 1 × Circle → M'}
    (h : IsDehnFillingGluing j g T c) (h' : IsDehnFillingGluing j' g' T c) :
    ∃ e : M ≃ₜ M', (∀ y, e (j y) = j' y) ∧
      ∀ (i : ι) (w : closedBall (0 : ℂ) 1), e (g i (w, 1)) = g' i (w, 1) := by
  obtain ⟨hj, hg, hd, hcov, hint, hbd, hmer⟩ := h
  obtain ⟨hj', hg', hd', hcov', hint', hbd', hmer'⟩ := h'
  have hex : ∀ i, ∃ Ψ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x y, g i x = j y ↔ g' i (Ψ x) = j' y) ∧ ∀ w : closedBall (0 : ℂ) 1, Ψ (w, 1) = (w, 1) :=
    fun i =>
    exists_homeomorph_solidTorus_of_meridian hj.isEmbedding hj'.isEmbedding (hg i).isEmbedding
      (hg' i).isEmbedding (hint i) (hint' i) (hbd i) (hbd' i) (hmer i) (hmer' i)
  choose Ψ hΨ hΨ1 using hex
  have hF := isQuotientMap_sumElim_sigma hj hg hcov
  have hF' := isQuotientMap_sumElim_sigma hj'
    (fun i => (hg' i).comp (Ψ i).isClosedEmbedding) (by
      rw [← hcov']
      congr 1
      refine iUnion_congr fun i => ?_
      exact (Ψ i).surjective.range_comp (g' i))
  have hker : ∀ s t, Sum.elim j (fun p : Σ _ : ι, closedBall (0 : ℂ) 1 × Circle => g p.1 p.2) s =
      Sum.elim j (fun p : Σ _ : ι, closedBall (0 : ℂ) 1 × Circle => g p.1 p.2) t ↔
      Sum.elim j' (fun p : Σ _ : ι, closedBall (0 : ℂ) 1 × Circle => (g' p.1 ∘ Ψ p.1) p.2) s =
      Sum.elim j' (fun p : Σ _ : ι, closedBall (0 : ℂ) 1 × Circle => (g' p.1 ∘ Ψ p.1) p.2) t := by
    rintro (y | ⟨i, x⟩) (y' | ⟨k, x'⟩)
    · exact hj.injective.eq_iff.trans hj'.injective.eq_iff.symm
    · exact eq_comm.trans ((hΨ k x' y).trans eq_comm)
    · exact hΨ i x y'
    · by_cases hik : i = k
      · subst hik
        exact (hg i).injective.eq_iff.trans
          (((Ψ i).injective.eq_iff.symm).trans (hg' i).injective.eq_iff.symm)
      · constructor
        · intro hx
          exact absurd (show g i x = g k x' from hx) fun hx =>
            Set.disjoint_left.1 (hd i k hik) (mem_range_self x) ⟨x', hx.symm⟩
        · intro hx
          exact absurd (show g' i (Ψ i x) = g' k (Ψ k x') from hx) fun hx =>
            Set.disjoint_left.1 (hd' i k hik) (mem_range_self (Ψ i x)) ⟨Ψ k x', hx.symm⟩
  refine ⟨hF.homeomorphOfKerEq hF' hker,
    fun y => hF.homeomorphOfKerEq_apply hF' hker (Sum.inl y), fun i w => ?_⟩
  have h1 := hF.homeomorphOfKerEq_apply hF' hker (Sum.inr ⟨i, (w, 1)⟩)
  simp only [Sum.elim_inr, Function.comp_apply, hΨ1 i w] at h1
  exact h1

/-- A subset `A` of `N` capped off by the meridian discs `D² × {1}` of the solid tori: the
homeomorphism between two fillings of `N` along the same tori with the same slope curves carries
the capped-off set of the first filling onto that of the second. So the capped-off set does not
depend on the gluing maps, up to a homeomorphism of the filled spaces. -/
theorem IsDehnFillingGluing.exists_homeomorph_image_union {j : N → M} {j' : N → M'}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} {g' : ι → closedBall (0 : ℂ) 1 × Circle → M'}
    (h : IsDehnFillingGluing j g T c) (h' : IsDehnFillingGluing j' g' T c) (A : Set N) :
    ∃ e : M ≃ₜ M', (∀ y, e (j y) = j' y) ∧
      e '' (j '' A ∪ ⋃ i, g i '' {x | x.2 = 1}) = j' '' A ∪ ⋃ i, g' i '' {x | x.2 = 1} := by
  obtain ⟨e, he, hdisc⟩ := h.exists_homeomorph h'
  refine ⟨e, he, ?_⟩
  rw [image_union, image_iUnion, image_image]
  congr 1
  · exact image_congr fun y _ => he y
  · refine iUnion_congr fun i => ?_
    rw [image_image]
    refine image_congr fun x hx => ?_
    obtain ⟨w, v⟩ := x
    have hv : v = 1 := hx
    subst hv
    exact hdisc i w

/-- **Uniqueness of Dehn filling, relative form.** Two spaces obtained from `N` by attaching solid
tori along the same tori with the same meridian curves are homeomorphic, by a homeomorphism which
commutes with the two inclusions of `N`. -/
theorem IsDehnFillingVia.exists_homeomorph {j : N → M} {j' : N → M'}
    (h : IsDehnFillingVia j T c) (h' : IsDehnFillingVia j' T c) :
    ∃ e : M ≃ₜ M', ∀ y, e (j y) = j' y := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  obtain ⟨e, he, -⟩ := hg.exists_homeomorph hg'
  exact ⟨e, he⟩

/-- **Uniqueness of Dehn filling.** The space obtained from `N` by Dehn filling along given tori
with given slope curves is determined up to homeomorphism. -/
theorem IsDehnFilling.nonempty_homeomorph (h : IsDehnFilling N T c M)
    (h' : IsDehnFilling N T c M') : Nonempty (M ≃ₜ M') := by
  obtain ⟨-, -, j, hj⟩ := h
  obtain ⟨-, -, j', hj'⟩ := h'
  obtain ⟨e, -⟩ := hj.exists_homeomorph hj'
  exact ⟨e⟩

end Manifold3
