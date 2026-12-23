import Canon.Lemmas.StatementNotions.PLProducts.FibreTransport
import Canon.Lemmas.StatementNotions.PLProducts.Regions
import Canon.StatementNotions.PLFields

/-!
# Products with an interval

A pinched product with an interval that lies in `Y × ℝ` is the region between `0` and a function on
`Y` that is zero exactly where the product is pinched.

## Main definitions

* `PLBlob.IsIntervalProduct P π`: the projection of a region between `0` and a function that is zero
  exactly on `P`.

## Main results

* `PLBlob.IsIntervalProduct.isProduct`: the projection of a region is a pinched product.
* `PLBlob.IsProduct.isIntervalProduct`: the pinched products with an interval that lie in `Y × ℝ`
  are regions.
* `PLBlob.SystemOfFields.exists_restricts_product`: product fields.
-/

open Set Topology FurtherNotions.PinchedProducts
open scoped Manifold

noncomputable section

namespace PLBlob

variable {k l : ℕ} {Y : Manifold k}

namespace IsProduct

variable {E : Manifold l} {π : E → Y}

/-- The projection of a pinched product is piecewise linear. -/
theorem isPL (h : IsProduct π) : IsPL π :=
  PLProducts.isPL_proj fun y ↦ let ⟨s, b, hs, h⟩ := h.2 y; ⟨s, b, hs, h⟩

/-- The projection of a pinched product is continuous. -/
theorem continuous (h : IsProduct π) : Continuous π := h.isPL.continuous

end IsProduct

variable {E : Manifold (k + 1)} {P : Set Y} {π : E → Y}

/-- A fibre of a degeneracy map that doubles one vertex is a point exactly if the coordinate of this
vertex is zero. -/
theorem subsingleton_preimage_iff {s : Fin (k + 2) → Fin (k + 1)} (hs : Function.Surjective s)
    {b : stdSimplex ℝ (Fin (k + 1))} : (stdSimplex.map s ⁻¹' {b}).Subsingleton ↔
      ∃ a, (s ⁻¹' {a}).Nontrivial ∧ b.1 a = 0 := by
  obtain ⟨v, X, hv, hXb, hXv, hXΔ, hX⟩ := exists_fibreMap hs
  simp only [hv, exists_eq_left]
  refine ⟨fun h ↦ ?_, fun h x hx z hz ↦ ?_⟩
  · have key {μ} (hμ : μ ∈ Icc 0 (b.1 (s v))) : (⟨_, hXΔ _ b.2 μ hμ⟩ : stdSimplex ℝ (Fin (k + 2))) ∈
        stdSimplex.map s ⁻¹' {b} := Subtype.ext (hXb _ _)
    have h := congrArg (·.1 v) (h (key ⟨le_rfl, b.2.1 _⟩) (key ⟨b.2.1 _, le_rfl⟩))
    exact ((hXv _ _).symm.trans (h.trans (hXv _ _))).symm
  · have key {x : stdSimplex ℝ (Fin (k + 2))} (hx : stdSimplex.map s x = b) : X (b.1, 0) = x.1 := by
      have hb : FunOnFinite.linearMap ℝ ℝ s x.1 = b.1 := congrArg Subtype.val hx
      have h1 := hX x.1
      rw [hb, h] at h1
      rw [← h1.1, le_antisymm (h1.2 x.2.1) (x.2.1 v)]
    exact Subtype.ext ((key hx).symm.trans (key hz))

/-- The map `π : E → Y` is the projection of **the region between `0` and a function** on `Y` that
is zero exactly on `P`. -/
def IsIntervalProduct (P : Set Y) (π : E → Y) : Prop :=
  ∃ φ : Y → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) φ ∧ (∀ y ∈ P, φ y = 0) ∧ (∀ y ∉ P, 0 < φ y) ∧
    ∃ e : PLHomeo E.carrier (regionBelow φ), ∀ x, (e x).1.1 = π x

namespace IsIntervalProduct

/-- The region between `0` and a function that is zero exactly on the boundary, or nowhere, is a
**pinched product**. -/
theorem isProduct (h : IsIntervalProduct P π) (hP : P = ∅ ∨ P = Y.rim) : IsProduct π := by
  obtain ⟨φ, hφ, h0, h1, e, he⟩ := h
  have h2 (y) : φ y = 0 ↔ y ∈ P := ⟨fun h ↦ by_contra fun hy ↦ (h1 y hy).ne' h, h0 y⟩
  refine ⟨k.lt_succ_self, fun y ↦ ?_⟩
  obtain ⟨s, b, hs, h3, -⟩ := exists_degeneracy hφ (hP.imp (by rintro rfl y; exact h1 y id)
    (by rintro rfl y; exact ⟨(em _).elim (fun h ↦ (h0 y h).ge) fun h ↦ (h1 y h).le, h2 y⟩)) e he y
  exact ⟨s, b, hs, h3⟩

/-- A region lies in `Y × ℝ`. -/
theorem exists_height (h : IsIntervalProduct P π) :
    ∃ g : E → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) g ∧ ∀ y, InjOn g (π ⁻¹' {y}) := by
  obtain ⟨φ, -, -, -, e, he⟩ := h
  refine ⟨fun x ↦ (e x).1.2, IsPL.comp (g := fun p : regionBelow φ ↦ (⟨p.1.2, trivial⟩ : univ))
    (isPL_of_affine (by fun_prop) AffineMap.snd fun _ ↦ rfl) e.isPL, fun y x hx x' hx' h ↦ ?_⟩
  refine EquivLike.injective e (Subtype.ext (Prod.ext ?_ h))
  rw [he, he, show π x = y from hx, show π x' = y from hx']

/-- The fibre over a point is a point if and only if the product is pinched there. -/
theorem subsingleton_iff (h : IsIntervalProduct P π) {y : Y} :
    (π ⁻¹' {y}).Subsingleton ↔ y ∈ P := by
  obtain ⟨φ, -, h0, h1, e, he⟩ := h
  constructor
  · intro h
    by_contra hy
    have key {t} (ht : t ∈ Icc 0 (φ y)) : e.symm ⟨(y.1, t), y.2, ht⟩ ∈ π ⁻¹' {y} :=
      Subtype.ext ((he _).symm.trans (by rw [e.apply_symm_apply]))
    have h := h (key ⟨le_rfl, (h1 y hy).le⟩) (key ⟨(h1 y hy).le, le_rfl⟩)
    exact (h1 y hy).ne (congrArg (fun p ↦ p.1.2) (EquivLike.injective e.symm h))
  · intro hy x hx x' hx'
    have key {x} (hx : π x = y) : (e x).1 = (y.1, 0) := by
      obtain ⟨h2, h3⟩ := (e x).2
      have h4 : (e x).1.1 = y := (he x).trans (congrArg Subtype.val hx)
      rw [(Subtype.ext h4 : (⟨_, h2⟩ : Y) = y), h0 y hy] at h3
      exact Prod.ext h4 (le_antisymm h3.2 h3.1)
    exact EquivLike.injective e (Subtype.ext ((key hx).trans (key hx').symm))

end IsIntervalProduct

namespace IsProduct

variable (h : IsProduct π)

include h

/-- A pinched product is only pinched over boundary points. -/
theorem mem_rim_of_subsingleton {y : Y} (hy : (π ⁻¹' {y}).Subsingleton) : y ∈ Y.rim := by
  obtain ⟨s, b, hs, i, j, hi, -, rfl, B, hB, hBc, hiB, hiB', h⟩ := h.2 y
  have h := h b (mem_of_mem_nhds hB)
  obtain ⟨a, -, ha⟩ := (subsingleton_preimage_iff hs (b := b)).1 fun x hx z hz ↦
    h.injOn hx hz (hy (h.mapsTo hx) (h.mapsTo hz))
  exact (PLProducts.mem_rim_iff_of_injOn (L := PLProducts.simplex k) hi hB hBc hiB hiB').2
    (PLProducts.mem_rim_simplex_iff.2 ⟨a, ha⟩)

/-- **A pinched product with an interval that lies in `Y × ℝ` is a region** between `0` and a
function. -/
theorem isIntervalProduct {g : E → ℝ} (hg : PL.IsPLMap 𝓘(ℝ, ℝ) g)
    (hinj : ∀ y, InjOn g (π ⁻¹' {y})) : IsIntervalProduct {y | (π ⁻¹' {y}).Subsingleton} π := by
  obtain ⟨φ, hφ, hP, he⟩ := exists_region (P := {y | (π ⁻¹' {y}).Subsingleton}) (fun y ↦ by
    obtain ⟨s, b, hs, i, j, hi, hj, rfl, B, hB, hBc, hiB, hiB', h⟩ := h.2 y
    have h' := h b (mem_of_mem_nhds hB)
    exact ⟨s, b, hs, ⟨i, j, hi, hj, rfl, B, hB, hBc, hiB, hiB', h⟩, Iff.trans
      ⟨fun h x hx z hz ↦ h'.injOn hx hz (h (h'.mapsTo hx) (h'.mapsTo hz)),
        fun h ↦ (h.image j).anti h'.surjOn⟩ (subsingleton_preimage_iff hs)⟩) hg hinj
  exact ⟨φ, hφ, fun y ↦ (hP y).2.2, fun y hy ↦ (hP y).1.lt_of_ne' fun h ↦ hy ((hP y).2.1 h), he⟩

/-- A pinched product with an interval that lies in `Y × ℝ` and is pinched over the whole boundary
of `Y`. -/
theorem isIntervalProduct_rim (hg : ∃ g : E → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) g ∧ ∀ y, InjOn g (π ⁻¹' {y}))
    (hπ : ∀ y ∈ Y.rim, (π ⁻¹' {y}).Subsingleton) : IsIntervalProduct Y.rim π := by
  obtain ⟨g, hg, hinj⟩ := hg
  have h' : {y | (π ⁻¹' {y}).Subsingleton} = Y.rim :=
    Set.ext fun y ↦ ⟨h.mem_rim_of_subsingleton, hπ y⟩
  exact h' ▸ h.isIntervalProduct hg hinj

end IsProduct

/-- The collar of a collaring homeomorphism. -/
theorem CollaringHomeo.isIntervalProduct_proj {M : Manifold (k + 1)} (C : CollaringHomeo M) :
    IsIntervalProduct C.glue.seam.rim C.proj :=
  C.isProduct_proj.isIntervalProduct_rim C.exists_height C.subsingleton_proj

/-- The inner half of the bicollar of a collaring homeomorphism. -/
theorem CollaringHomeo.isIntervalProduct_innerProj {M : Manifold (k + 1)} (C : CollaringHomeo M) :
    IsIntervalProduct C.glue.seam.rim C.innerProj :=
  C.isProduct_innerProj.isIntervalProduct_rim C.exists_innerHeight C.subsingleton_innerProj

/-- **Product fields**, on products with an interval that are pinched nowhere or over the whole
boundary. -/
theorem SystemOfFields.exists_restricts_product {n : ℕ} (S : SystemOfFields n) (hk : k < n)
    (h : IsIntervalProduct ∅ π ∨ IsIntervalProduct Y.rim π) (y : S.Field Y) :
    ∃ x, S.Restricts π y x := by
  obtain ⟨g, hg, hinj⟩ := h.elim IsIntervalProduct.exists_height IsIntervalProduct.exists_height
  refine S.exists_productField hk (h.elim (·.isProduct (.inl rfl)) (·.isProduct (.inr rfl)))
    hg hinj (h.imp (fun h y _ ↦ ?_) fun h y hy ↦ h.subsingleton_iff.2 hy) y
  exact not_subsingleton_iff.1 fun h' ↦ h.subsingleton_iff.1 h'

end PLBlob
