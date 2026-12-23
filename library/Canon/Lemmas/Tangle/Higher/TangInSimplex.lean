import Canon.Tangle.Higher.TangInSimplex
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Tangle.Higher.TangSimplex

/-!
# The conditions on framed tangles in a framed manifold under the structure maps

Extensionality for the simplices `HigherTangle.TangInSimplex`, and the facts that make their
pullback along a map of extended simplices and their restriction to selected intervals well
defined.
-/

open scoped Manifold ContDiff

open HigherBord

namespace HigherTangle

universe u

variable {r : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]

section Family

variable {d l m : ℕ} {k : Fin d → ℕ}

/-- The map of `V × ℝ^d × |Δ^m|_e` to `V × ℝ^d × |Δ^l|_e` induced by a map of vertex sets. -/
def paramMap (f : Fin (m + 1) → Fin (l + 1)) (x : V × (Fin d → ℝ) × ExtSimplex m) :
    V × (Fin d → ℝ) × ExtSimplex l :=
  (x.1, x.2.1, ExtSimplex.map f x.2.2)

/-- The induced maps are continuous. -/
theorem continuous_paramMap (f : Fin (m + 1) → Fin (l + 1)) :
    Continuous (paramMap (V := V) (d := d) f) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((ExtSimplex.continuous_map f).comp (continuous_snd.comp continuous_snd)))

/-- The coordinates in a chart of an image under an induced map. -/
theorem coordinatesAt_paramMap (f : Fin (m + 1) → Fin (l + 1)) (v : V)
    (x : V × (Fin d → ℝ) × ExtSimplex m) :
    coordinatesAt v (paramMap f x) = Ambient.map r d f (coordinatesAt v x) :=
  rfl

/-- Pulling a family back commutes with reading it in a chart. -/
theorem map_preimage_familyInChart (f : Fin (m + 1) → Fin (l + 1)) (v : V)
    (M : Set (V × (Fin d → ℝ) × ExtSimplex l)) :
    Ambient.map r d f ⁻¹' familyInChart v M = familyInChart v (paramMap f ⁻¹' M) := by
  ext e
  constructor
  · rintro ⟨⟨w, t, s⟩, ⟨hM, hw⟩, he⟩
    rw [Ambient.map_apply] at he
    simp only [coordinatesAt, Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    have hsum : ∑ i, e.2.2 i = 1 := by
      rw [← ExtSimplex.sum_pushforward f, ← h3]
      exact s.2
    have hs : ExtSimplex.map f ⟨e.2.2, hsum⟩ = s := Subtype.ext h3.symm
    refine ⟨(w, t, ⟨e.2.2, hsum⟩), ⟨?_, hw⟩, ?_⟩
    · change (w, t, ExtSimplex.map f ⟨e.2.2, hsum⟩) ∈ M
      rw [hs]
      exact hM
    · exact Prod.ext h1 (Prod.ext h2 rfl)
  · rintro ⟨x, ⟨hM, hw⟩, rfl⟩
    exact ⟨paramMap f x, ⟨hM, hw⟩, rfl⟩

/-- Cutting a family down to boxes is, in a chart, an intersection with the subset of the ambient
space that cuts out the boxes. -/
theorem familyInChart_inter_box (v : V) (M : Set (V × (Fin d → ℝ) × ExtSimplex l))
    (I : ∀ i : Fin d, IntSimplex (k i) l) {W : Set (Ambient r d l)}
    (hW : ∀ x : Total r d l, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I) :
    familyInChart v (M ∩ Prod.snd ⁻¹' boxFamily I) = familyInChart v M ∩ W := by
  ext e
  constructor
  · rintro ⟨x, ⟨⟨hM, hI⟩, hx⟩, rfl⟩
    exact ⟨⟨x, ⟨hM, hx⟩, rfl⟩, (hW (_, x.2)).2 hI⟩
  · rintro ⟨⟨x, ⟨hM, hx⟩, rfl⟩, hxW⟩
    exact ⟨x, ⟨⟨hM, (hW (_, x.2)).1 hxW⟩, hx⟩, rfl⟩

/-- A pullback of a family closed over boxes is closed over the pulled back boxes. -/
theorem paramMap_preimage_isClosed {I : ∀ i : Fin d, IntSimplex (k i) l}
    {M : Set (V × (Fin d → ℝ) × ExtSimplex l)}
    (hM : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M) (f : Fin (m + 1) → Fin (l + 1))
    (x : V × (Fin d → ℝ) × ExtSimplex m) (hx : x ∈ closure (paramMap f ⁻¹' M))
    (hbox : x.2 ∈ boxFamily fun i => (I i).spatial f) : paramMap f x ∈ M :=
  hM _ ((continuous_paramMap f).closure_preimage_subset _ hx) hbox

/-- A pullback of a family compact over compact sets of box points has the same property. -/
theorem paramMap_preimage_proper {I : ∀ i : Fin d, IntSimplex (k i) l}
    {M : Set (V × (Fin d → ℝ) × ExtSimplex l)}
    (hM : ∀ K ⊆ boxFamily I, IsCompact K → IsCompact (M ∩ Prod.snd ⁻¹' K))
    (f : Fin (m + 1) → Fin (l + 1)) (K : Set ((Fin d → ℝ) × ExtSimplex m))
    (hK : K ⊆ boxFamily fun i => (I i).spatial f) (hKc : IsCompact K) :
    IsCompact (paramMap f ⁻¹' M ∩ Prod.snd ⁻¹' K) := by
  set φ : (Fin d → ℝ) × ExtSimplex m → (Fin d → ℝ) × ExtSimplex l :=
    fun q => (q.1, ExtSimplex.map f q.2)
  have hφ : Continuous φ :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)
  have hC : IsCompact (M ∩ Prod.snd ⁻¹' (φ '' K)) :=
    hM _ (Set.image_subset_iff.2 hK) (hKc.image hφ)
  -- the pairs of a point of the compact piece and a parameter with the same image
  let P := ((M ∩ Prod.snd ⁻¹' (φ '' K)) ×ˢ K) ∩ {p | p.1.2 = φ p.2}
  have hP : IsCompact P :=
    (hC.prod hKc).inter_right (isClosed_eq (continuous_snd.comp continuous_fst)
      (hφ.comp continuous_snd))
  convert hP.image (continuous_fst.comp continuous_fst |>.prodMk continuous_snd) using 1
  ext x
  constructor
  · rintro ⟨hxM, hxK⟩
    exact ⟨(paramMap f x, x.2), ⟨⟨⟨hxM, x.2, hxK, rfl⟩, hxK⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨y, q⟩, ⟨⟨⟨hy, -⟩, hq⟩, hyq⟩, rfl⟩
    refine ⟨?_, hq⟩
    have h : paramMap f (y.1, q) = y := Prod.ext rfl hyq.symm
    exact h.symm ▸ hy

end Family

variable [IsManifold (𝓡 r) ∞ V]
  {τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))} {k l : ℕ}
  {n : Fin (0 + k) → ℕ}

/-- Two simplices with the same intervals, the same family and the same homotopies are equal. -/
theorem TangInSimplex.ext_framing {σ σ' : TangInSimplex τ k n l} (hI : σ.I = σ'.I)
    (hM : σ.M = σ'.M)
    (h : ∀ s v (hv : v ∈ member σ.M s) (hv' : v ∈ member σ'.M s) t,
      (σ.framing s).toFun ⟨v, hv⟩ t = (σ'.framing s).toFun ⟨v, hv'⟩ t) : σ = σ' := by
  obtain ⟨I, M, a1, a2, a3, a4, a5, a6, F, a7⟩ := σ
  obtain ⟨I', M', b1, b2, b3, b4, b5, b6, F', b7⟩ := σ'
  obtain rfl : I = I' := hI
  obtain rfl : M = M' := hM
  obtain rfl : F = F' := funext fun s => Framing.ext_toFun fun x t => h s x.1 x.2 x.2 t
  rfl

/-- The homotopy of a simplex may be evaluated at equal parameters. -/
theorem TangInSimplex.framing_congr (σ : TangInSimplex τ k n l) {s s' : ExtSimplex l}
    (h : s = s') (v : V × EuclideanSpace ℝ (Fin (0 + k))) (hv : v ∈ member σ.M s)
    (hv' : v ∈ member σ.M s') (t : unitInterval) :
    (σ.framing s).toFun ⟨v, hv⟩ t = (σ.framing s').toFun ⟨v, hv'⟩ t := by
  subst h
  rfl

end HigherTangle
