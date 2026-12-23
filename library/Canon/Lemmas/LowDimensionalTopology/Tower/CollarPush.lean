/-
One push of an external collar into a polyhedron, with a count of affine pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ConeExtension
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.OrderClosed

/-!
# One push of an external collar

A set `X` with a collar of height `G` below a part `B` is the set of the pairs `(x, 0)` and of the
pairs `(x, s)` with `x` in `B` and `-G x ≤ s ≤ 0`.  Let `X` be the union of closed sets `C`, `R`,
and let `C` be carried onto the pyramid `0 ≤ h ≤ 1 - L z` over the triangle, the common part of `C`
and `R` into the base, and let `Λ` be the part of `C` over the roof.  In the coordinates
`(z, h - s)` the collar over `Λ` stands on the roof, and `H ↦ min H ((H + F) / 2)` takes off one
roof height: the collar of height `F + δ`, with `δ` the height on `Λ` and zero on the part in `R`,
is carried onto the collar of height `F` by a bijection with boundedly many pieces.

## Main definitions

* `LowDimensionalTopology.Tower.collared`: a set with a collar below a part of it.
* `LowDimensionalTopology.Tower.pyramid`: the pyramid over the triangle.

## Main results

* `LowDimensionalTopology.Tower.exists_collarPush`: **the push**.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace HasPiecesOn

variable {K L : ℕ} {X : Set U}

/-- The pieces of a minimum are those of the two functions. -/
theorem min {f g : U → ℝ} (hf : HasPiecesOn K f X) (hg : HasPiecesOn L g X) :
    HasPiecesOn (K + L) (fun x => min (f x) (g x)) X := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨fun p => Sum.elim A B (finSumFinEquiv.symm p), fun x hx => ?_⟩
  rcases le_total (f x) (g x) with h | h
  · obtain ⟨i, hi⟩ := hA x hx
    exact ⟨finSumFinEquiv (.inl i), by simpa [min_eq_left h] using hi⟩
  · obtain ⟨i, hi⟩ := hB x hx
    exact ⟨finSumFinEquiv (.inr i), by simpa [min_eq_right h] using hi⟩

/-- An affine map after a map keeps the pieces. -/
theorem affine_comp {f : U → V} (A : V →ᵃ[ℝ] W) (hf : HasPiecesOn K f X) :
    HasPiecesOn K (fun x => A (f x)) X :=
  ((hasPiecesOn_affine A univ).comp hf (mapsTo_univ _ _)).mono (one_mul K).le

end HasPiecesOn

variable {b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)}

/-- The roof over a triangle has three pieces. -/
theorem hasPiecesOn_roof (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)) (X : Set (Fin 2 → ℝ)) :
    HasPiecesOn 4 (fun z => 1 - coneLevel b z) X := by
  have h : HasPiecesOn 3 (fun z => 1 - coneLevel b z) X := by
    refine ⟨fun i => (3 : ℝ) • b.coord i, fun z _ => ?_⟩
    obtain ⟨i, hi⟩ := exists_coneLevel_eq b z
    exact ⟨i, by simp [hi]⟩
  exact h.mono (by norm_num)

/-- The pyramid over a triangle. -/
def pyramid (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)) : Set ((Fin 2 → ℝ) × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 - coneLevel b q.1}

/-- A set with a collar of height `G` below its part `B`. -/
def collared (X B : Set V) (G : V → ℝ) : Set (V × ℝ) :=
  {p | p.1 ∈ X ∧ p.2 = 0 ∨ p.1 ∈ B ∧ -G p.1 ≤ p.2 ∧ p.2 ≤ 0}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Collars of unions are unions of collars. -/
theorem collared_union (C R B B' : Set V) (G : V → ℝ) :
    collared (C ∪ R) (B ∪ B') G = collared C B G ∪ collared R B' G := by
  ext p
  simp only [collared, mem_union, mem_ofPred_eq]
  tauto

omit [NormedSpace ℝ V] in
/-- A collar of continuous height over closed sets is closed. -/
theorem isClosed_collared {X B : Set V} {G : V → ℝ} (hX : IsClosed X) (hB : IsClosed B)
    (hG : ContinuousOn G B) : IsClosed (collared X B G) := by
  have hle : IsClosed {p ∈ B ×ˢ (univ : Set ℝ) | -G p.1 ≤ p.2} :=
    (hB.prod isClosed_univ).isClosed_le (hG.neg.comp continuousOn_fst fun p hp => hp.1)
      continuousOn_snd
  convert ((hX.preimage continuous_fst).inter
    (isClosed_eq (f := fun p : V × ℝ => p.2) (g := fun _ => (0 : ℝ)) continuous_snd
      continuous_const)).union
    (hle.inter (isClosed_le (f := fun p : V × ℝ => p.2) (g := fun _ => (0 : ℝ)) continuous_snd
      continuous_const)) using 1
  ext p
  simp [collared, and_assoc]

/-- The height above the roof coordinates: `(z, h - s)`. -/
def roofCoords (chart : V → (Fin 2 → ℝ) × ℝ) (p : V × ℝ) : (Fin 2 → ℝ) × ℝ :=
  ((chart p.1).1, (chart p.1).2 - p.2)

/-- The point with given roof coordinates. -/
def ofRoofCoords (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)) (e : (Fin 2 → ℝ) × ℝ → V)
    (q : (Fin 2 → ℝ) × ℝ) : V × ℝ :=
  (e (q.1, min q.2 (1 - coneLevel b q.1)), min 0 (1 - coneLevel b q.1 - q.2))

/-- The push in the coordinates: above `f` the excess is halved. -/
def halvePush (f : (Fin 2 → ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : (Fin 2 → ℝ) × ℝ :=
  (q.1, min q.2 ((q.2 + f q.1) / 2))

/-- The half space over the triangle. -/
def overBase (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)) : Set ((Fin 2 → ℝ) × ℝ) :=
  {q | coneLevel b q.1 ≤ 1 ∧ 0 ≤ q.2}

/-- The push keeps the half space over the triangle. -/
theorem mapsTo_halvePush {f : (Fin 2 → ℝ) → ℝ} (hf : ∀ z, coneLevel b z ≤ 1 → 0 ≤ f z) :
    MapsTo (halvePush f) (overBase b) (overBase b) :=
  fun q hq => ⟨hq.1, le_min hq.2 (by linarith [hq.2, hf _ hq.1])⟩

/-- The push is injective. -/
theorem injective_halvePush (f : (Fin 2 → ℝ) → ℝ) : Function.Injective (halvePush f) := by
  intro q q' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  change q.1 = q'.1 at h1
  simp only [halvePush, h1] at h2
  refine Prod.ext h1 ?_
  rcases le_total q.2 (f q'.1) with a | a <;> rcases le_total q'.2 (f q'.1) with b | b <;>
    simp only [min_def] at h2 <;> split_ifs at h2 <;> linarith

/-- A point under the roof of the half space is in the (pyramid b). -/
theorem min_mem_pyramid {q : (Fin 2 → ℝ) × ℝ} (hq : q ∈ overBase b) :
    (q.1, min q.2 (1 - coneLevel b q.1)) ∈ pyramid b :=
  ⟨le_min hq.2 (sub_nonneg.2 hq.1), min_le_right _ _⟩

/-- The pieces of the push in the coordinates of a chart. -/
theorem hasPiecesOn_push {N M : ℕ} {C : Set V} {P : Set (V × ℝ)}
    {chart : V → (Fin 2 → ℝ) × ℝ} {e : (Fin 2 → ℝ) × ℝ → V} {F : V → ℝ} {B : Set V}
    (hcK : HasPiecesOn N chart C) (heK : HasPiecesOn N e (pyramid b)) (hFK : HasPiecesOn M F B)
    (hf : ∀ z : Fin 2 → ℝ, coneLevel b z ≤ 1 →
      e (z, 1 - coneLevel b z) ∈ B ∧ 0 ≤ F (e (z, 1 - coneLevel b z)))
    (hPC : ∀ p ∈ P, p.1 ∈ C ∧ roofCoords chart p ∈ overBase b) :
    HasPiecesOn (25 * N * (1 + 4 * N * M) * N)
      (fun p => ofRoofCoords b e
        (halvePush (fun z => F (e (z, 1 - coneLevel b z))) (roofCoords chart p)))
      P := by
  have hρ : HasPiecesOn 4 (fun q : (Fin 2 → ℝ) × ℝ => 1 - coneLevel b q.1) (overBase b) :=
    (((hasPiecesOn_roof b univ).comp
      (hasPiecesOn_affine (AffineMap.fst : (Fin 2 → ℝ) × ℝ →ᵃ[ℝ] (Fin 2 → ℝ)) (overBase b))
        (mapsTo_univ _ _)).mono (mul_one 4).le).congr fun q _ => rfl
  have hsnd : HasPiecesOn 1 (fun q : (Fin 2 → ℝ) × ℝ => q.2) (overBase b) :=
    (hasPiecesOn_affine (AffineMap.snd : (Fin 2 → ℝ) × ℝ →ᵃ[ℝ] ℝ) _).congr fun q _ => rfl
  have hfst : HasPiecesOn 1 (fun q : (Fin 2 → ℝ) × ℝ => q.1) (overBase b) :=
    (hasPiecesOn_affine (AffineMap.fst : (Fin 2 → ℝ) × ℝ →ᵃ[ℝ] (Fin 2 → ℝ)) _).congr
      fun q _ => rfl
  have hJ : HasPiecesOn N (roofCoords chart) P := by
    have h1 : HasPiecesOn N (fun p : V × ℝ => (chart p.1, p.2)) P :=
      ((((hcK.comp (hasPiecesOn_affine (LinearMap.fst ℝ V ℝ).toAffineMap _)
        fun p hp => (hPC p hp).1).mono (mul_one N).le).prodMk
          (hasPiecesOn_affine (LinearMap.snd ℝ V ℝ).toAffineMap _)).mono (mul_one N).le).congr
            fun q _ => rfl
    let L : ((Fin 2 → ℝ) × ℝ) × ℝ →ₗ[ℝ] (Fin 2 → ℝ) × ℝ :=
      ((LinearMap.fst ℝ _ ℝ).comp (LinearMap.fst ℝ _ ℝ)).prod
        ((LinearMap.snd ℝ _ ℝ).comp (LinearMap.fst ℝ _ ℝ) - LinearMap.snd ℝ _ ℝ)
    exact (h1.affine_comp L.toAffineMap).congr fun q _ => rfl
  have hf' : HasPiecesOn (4 * N * M) (fun q : (Fin 2 → ℝ) × ℝ => F (e (q.1, 1 - coneLevel b q.1)))
      (overBase b) := by
    have h1 : HasPiecesOn (N * (1 * 4)) (fun q : (Fin 2 → ℝ) × ℝ => e (q.1, 1 - coneLevel b q.1))
        (overBase b) :=
      heK.comp (hfst.prodMk hρ) fun q hq =>
        (⟨sub_nonneg.2 hq.1, le_rfl⟩ : (q.1, 1 - coneLevel b q.1) ∈ pyramid b)
    exact (hFK.comp h1 fun q hq => (hf _ hq.1).1).mono (le_of_eq (by ring))
  have hpush : HasPiecesOn (1 + 4 * N * M) (halvePush fun z => F (e (z, 1 - coneLevel b z)))
      (overBase b) := by
    have h1 := (hsnd.prodMk hf').affine_comp
      ((2 : ℝ)⁻¹ • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)).toAffineMap
    have h2 : HasPiecesOn (4 * N * M)
        (fun q : (Fin 2 → ℝ) × ℝ => (q.2 + F (e (q.1, 1 - coneLevel b q.1))) / 2) (overBase b) :=
      (h1.mono (one_mul _).le).congr fun q _ => by simp [div_eq_inv_mul, mul_add]
    exact (hfst.prodMk (hsnd.min h2)).mono (one_mul _).le
  have hJ' : HasPiecesOn (25 * N) ((ofRoofCoords b e)) (overBase b) := by
    have h1 : HasPiecesOn (N * (1 * (1 + 4)))
        (fun q : (Fin 2 → ℝ) × ℝ => e (q.1, min q.2 (1 - coneLevel b q.1))) (overBase b) :=
      heK.comp (hfst.prodMk (hsnd.min hρ)) fun q hq => min_mem_pyramid hq
    have h2 : HasPiecesOn (1 + 4 * 1)
        (fun q : (Fin 2 → ℝ) × ℝ => min 0 (1 - coneLevel b q.1 - q.2)) (overBase b) :=
      (hasPiecesOn_affine (AffineMap.const ℝ _ (0 : ℝ)) (overBase b)).min
        ((hρ.prodMk hsnd).affine_comp (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap)
    exact (h1.prodMk h2).mono (le_of_eq (by ring))
  exact (hJ'.comp hpush (mapsTo_halvePush fun z hz => (hf z hz).2)).comp hJ fun p hp => (hPC p hp).2

/-- **The push.**  The collar of height `F + δ` is carried onto the collar of height `F`, the
bottom onto the bottom. -/
theorem exists_collarPush {N M : ℕ} {C R Λ Br : Set V} {F δ : V → ℝ}
    {chart : V → (Fin 2 → ℝ) × ℝ} {e : (Fin 2 → ℝ) × ℝ → V}
    (hC : IsClosed C) (hR : IsClosed R) (hBr : Br ⊆ R) (hBrc : IsClosed Br)
    (hchart : BijOn chart C (pyramid b)) (hcc : ContinuousOn chart C)
    (hcK : HasPiecesOn N chart C) (hinv : LeftInvOn e chart C) (hec : ContinuousOn e (pyramid b))
    (heK : HasPiecesOn N e (pyramid b)) (hbase : ∀ x ∈ C ∩ R, (chart x).2 = 0)
    (hΛ : Λ = {x | x ∈ C ∧ (chart x).2 = 1 - coneLevel b (chart x).1})
    (hF : ContinuousOn F (Λ ∪ Br)) (hF0 : ∀ x ∈ Λ ∪ Br, 0 ≤ F x)
    (hFK : HasPiecesOn M F (Λ ∪ Br))
    (hδΛ : ∀ x ∈ Λ, δ x = (chart x).2) (hδBr : ∀ x ∈ Br, δ x = 0) :
    ∃ Ψ : V × ℝ → V × ℝ,
      HasPiecesOn (25 * N * (1 + 4 * N * M) * N + 1) Ψ
        (collared (C ∪ R) (Λ ∪ Br) fun x => F x + δ x) ∧
      ContinuousOn Ψ (collared (C ∪ R) (Λ ∪ Br) fun x => F x + δ x) ∧
      BijOn Ψ (collared (C ∪ R) (Λ ∪ Br) fun x => F x + δ x)
        (collared (C ∪ R) (Λ ∪ Br) F) ∧
      ∀ x ∈ Λ ∪ Br, Ψ (x, -(F x + δ x)) = (x, -F x) := by
  classical
  have hΛC : Λ ⊆ C := hΛ ▸ fun x hx => hx.1
  have hroof : ∀ {x}, x ∈ Λ → (chart x).2 = 1 - coneLevel b (chart x).1 := fun {x} hx => by
    rw [hΛ] at hx
    exact hx.2
  have hpyr : ∀ {x}, x ∈ C → 0 ≤ (chart x).2 ∧ (chart x).2 ≤ 1 - coneLevel b (chart x).1 :=
    fun {x} hx => hchart.mapsTo hx
  -- the point of the roof over a point of the triangle
  set S : Set (Fin 2 → ℝ) := {z | coneLevel b z ≤ 1}
  let top : (Fin 2 → ℝ) → V := fun z => e (z, 1 - coneLevel b z)
  have htopP : MapsTo (fun z : Fin 2 → ℝ => (z, 1 - coneLevel b z)) S (pyramid b) :=
    fun z (hz : coneLevel b z ≤ 1) => ⟨by dsimp only; linarith, le_rfl⟩
  have heC : ∀ {q}, q ∈ pyramid b → e q ∈ C ∧ chart (e q) = q := fun {q} hq => by
    obtain ⟨x, hx, rfl⟩ := hchart.surjOn hq
    exact ⟨by rw [hinv hx]; exact hx, congrArg chart (hinv hx)⟩
  have htop : MapsTo top S Λ := fun z hz => by
    obtain ⟨hm, he⟩ := heC (htopP hz)
    rw [hΛ]
    exact ⟨hm, by rw [he]⟩
  have htop' : ∀ {x}, x ∈ Λ → top (chart x).1 = x := fun {x} hx => by
    simp only [top, ← hroof hx]
    exact hinv (hΛC hx)
  have hS : ∀ {x}, x ∈ C → (chart x).1 ∈ S := fun {x} hx => by
    show coneLevel b _ ≤ 1
    linarith [(hpyr hx).1, (hpyr hx).2]
  let f : (Fin 2 → ℝ) → ℝ := fun z => F (top z)
  have hL : Continuous (coneLevel b) := continuous_coneLevel b
  have hfc : ContinuousOn f S := hF.comp (hec.comp (by fun_prop) htopP)
    fun z hz => Or.inl (htop hz)
  have hf0 : ∀ z ∈ S, 0 ≤ f z := fun z hz => hF0 _ (Or.inl (htop hz))
  -- the coordinates and the push
  let J : V × ℝ → (Fin 2 → ℝ) × ℝ := roofCoords chart
  let J' : (Fin 2 → ℝ) × ℝ → V × ℝ := (ofRoofCoords b e)
  let push : (Fin 2 → ℝ) × ℝ → (Fin 2 → ℝ) × ℝ := halvePush f
  let φ : V × ℝ → V × ℝ := fun p => J' (push (J p))
  set G : V → ℝ := fun x => F x + δ x
  set P₁ := collared C Λ G
  set P₂ := collared R Br G
  set Q₁ := collared C Λ F
  have hcases : ∀ {H : V → ℝ} {p : V × ℝ}, p ∈ collared C Λ H →
      p.1 ∈ C ∧ p.2 ≤ 0 ∧ (p.2 = 0 ∨ p.1 ∈ Λ) := by
    rintro H p (⟨hp, h⟩ | ⟨hp, -, h⟩)
    exacts [⟨hp, h.le, Or.inl h⟩, ⟨hΛC hp, h, Or.inr hp⟩]
  have hJD : ∀ {H : V → ℝ} {p}, p ∈ collared C Λ H → J p ∈ overBase b := fun {H p} hp => by
    obtain ⟨hC', hs, -⟩ := hcases hp
    exact ⟨hS hC', by simp only [J, roofCoords]; linarith [(hpyr hC').1]⟩
  have hJ'J : ∀ {H : V → ℝ} {p}, p ∈ collared C Λ H → J' (J p) = p := fun {H p} hp => by
    obtain ⟨hC', hs, h⟩ := hcases hp
    rcases h with h | h
    · simp only [J, J', roofCoords, ofRoofCoords, h, sub_zero, min_eq_left (hpyr hC').2,
        min_eq_left (sub_nonneg.2 (hpyr hC').2)]
      exact Prod.ext (hinv hC') h.symm
    · simp only [J, J', roofCoords, ofRoofCoords, hroof h]
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      refine Prod.ext ?_ (by simp)
      simp only [← hroof h]
      exact hinv hC'
  have hJJ' : ∀ {q}, q ∈ overBase b → J (J' q) = q := fun {q} hq => by
    obtain ⟨-, he⟩ := heC (min_mem_pyramid hq)
    refine Prod.ext (by simp [J, J', roofCoords, ofRoofCoords, he]) ?_
    simp only [J, J', roofCoords, ofRoofCoords, he]
    rcases le_total q.2 (1 - coneLevel b q.1) with h | h
    · rw [min_eq_left h, min_eq_left (sub_nonneg.2 h)]
      simp
    · rw [min_eq_right h, min_eq_right (sub_nonpos.2 h)]
      simp
  -- the images of the collars
  have hmem : ∀ {H : V → ℝ}, (∀ x ∈ Λ, 0 ≤ H x) → ∀ {q}, q ∈ overBase b →
      (J' q ∈ collared C Λ H ↔ q.2 ≤ 1 - coneLevel b q.1 + H (top q.1)) := by
    intro H hH q hq
    obtain ⟨hm, he⟩ := heC (min_mem_pyramid hq)
    rcases le_or_gt q.2 (1 - coneLevel b q.1) with h | h
    · have : J' q = (e (q.1, q.2), 0) := by
        simp [J', ofRoofCoords, min_eq_left h, min_eq_left (sub_nonneg.2 h)]
      rw [min_eq_left h] at hm
      simp only [this, collared, mem_ofPred_eq, hm, and_self, true_or, true_iff]
      linarith [hH _ (htop hq.1)]
    · have : J' q = (top q.1, 1 - coneLevel b q.1 - q.2) := by
        simp [J', ofRoofCoords, top, min_eq_right h.le, min_eq_right (sub_nonpos.2 h.le)]
      simp only [this, collared, mem_ofPred_eq, htop hq.1, true_and]
      constructor
      · rintro (⟨-, h'⟩ | ⟨h', -⟩) <;> linarith
      · intro h'
        exact Or.inr ⟨by linarith, by linarith⟩
  have hG0 : ∀ x ∈ Λ, 0 ≤ G x := fun x hx => by
    simp only [G, hδΛ x hx]
    linarith [hF0 x (Or.inl hx), (hpyr (hΛC hx)).1]
  have hGtop : ∀ z ∈ S, G (top z) = f z + (1 - coneLevel b z) := fun z hz => by
    simp only [G, hδΛ _ (htop hz)]
    show F (top z) + (chart (e (z, 1 - coneLevel b z))).2 = _
    rw [(heC (htopP hz)).2]
  have hJP₁ : ∀ {p}, p ∈ P₁ → (J p).2 ≤ 2 * (1 - coneLevel b (J p).1) + f (J p).1 :=
      fun {p} hp => by
    have h := (hmem hG0 (hJD hp)).1 (by rw [hJ'J hp]; exact hp)
    rw [hGtop _ (hJD hp).1] at h
    linarith
  have hpushD : MapsTo push (overBase b) (overBase b) := mapsTo_halvePush hf0
  have hφ : BijOn φ P₁ Q₁ := by
    refine ⟨fun p hp => ?_, fun p hp p' hp' h => ?_, fun y hy => ?_⟩
    · refine (hmem (fun x hx => hF0 x (Or.inl hx)) (hpushD (hJD hp))).2 ?_
      refine (min_le_right _ _).trans ?_
      have h := hJP₁ hp
      simp only [push, halvePush]
      show _ ≤ _ + f (J p).1
      linarith
    · have he : push (J p) = push (J p') := by
        rw [← hJJ' (hpushD (hJD hp)), ← hJJ' (hpushD (hJD hp'))]
        exact congrArg J h
      rw [← hJ'J hp, ← hJ'J hp', injective_halvePush f he]
    · have hyD := hJD hy
      have hle : (J y).2 ≤ 1 - coneLevel b (J y).1 + f (J y).1 :=
        (hmem (fun x hx => hF0 x (Or.inl hx)) hyD).1 (by rw [hJ'J hy]; exact hy)
      let q : (Fin 2 → ℝ) × ℝ := ((J y).1, max (J y).2 (2 * (J y).2 - f (J y).1))
      have hqD : q ∈ overBase b := ⟨hyD.1, le_max_of_le_left hyD.2⟩
      have hqP : J' q ∈ P₁ := (hmem hG0 hqD).2 (by
        rw [hGtop _ hyD.1]
        exact max_le (by linarith [sub_nonneg.2 (show coneLevel b (J y).1 ≤ 1 from hyD.1)])
          (by linarith))
      refine ⟨J' q, hqP, ?_⟩
      have hpush : push q = J y := by
        refine Prod.ext rfl ?_
        simp only [push, halvePush, q]
        rcases le_total (J y).2 (f (J y).1) with h | h
        · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          ring
      simp only [φ, hJJ' hqD, hpush, hJ'J hy]
  -- on the common part nothing moves
  have hfix : ∀ {p}, p ∈ P₁ → p ∈ P₂ → φ p = p := fun {p} hp hp' => by
    obtain ⟨hC', hs, h⟩ := hcases hp
    have hR' : p.1 ∈ R := hp'.elim (·.1) fun h => hBr h.1
    have h0 := hbase _ ⟨hC', hR'⟩
    have hle : (J p).2 ≤ f (J p).1 := by
      rcases h with h | h
      · simpa [J, roofCoords, h0, h] using hf0 _ (hS hC')
      · show (chart p.1).2 - p.2 ≤ F (top (chart p.1).1)
        rw [htop' h, h0, zero_sub]
        rcases hp with ⟨-, hp⟩ | ⟨-, hp, -⟩
        · simpa [hp] using hF0 _ (Or.inl h)
        · simp only [G, hδΛ _ h, h0, add_zero] at hp
          linarith
    show J' (push (J p)) = p
    rw [show push (J p) = J p from Prod.ext rfl (min_eq_left (by linarith)), hJ'J hp]
  have hQ₁P₁ : ∀ {p}, p ∈ Q₁ → p ∈ P₁ := by
    rintro p (h | ⟨h, h', h''⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_, h''⟩
      simp only [G, hδΛ _ h]
      linarith [(hpyr (hΛC h)).1]
  have hP₂ : P₂ = collared R Br F := by
    ext p
    simp only [P₂, collared, mem_ofPred_eq, G]
    refine or_congr Iff.rfl (and_congr_right fun h => ?_)
    rw [hδBr _ h, add_zero]
  -- the map, and the bound for its pieces
  let Ψ : V × ℝ → V × ℝ := P₁.piecewise φ id
  have hΨ₁ : EqOn Ψ φ P₁ := piecewise_eqOn _ _ _
  have hΨ₂ : EqOn Ψ id P₂ := fun p hp => by
    by_cases h : p ∈ P₁
    · rw [hΨ₁ h, hfix h hp]; rfl
    · exact piecewise_eq_of_notMem _ _ _ h
  have hΛc : IsClosed Λ := hΛ ▸ hC.isClosed_eq (continuous_snd.comp_continuousOn hcc)
    ((continuous_const.sub ((continuous_coneLevel b).comp continuous_fst)).comp_continuousOn hcc)
  have hGc : ContinuousOn G Λ := (hF.mono subset_union_left).add
    ((continuous_snd.comp_continuousOn (hcc.mono hΛC)).congr hδΛ)
  have hφc : ContinuousOn φ P₁ := by
    have hJ : ContinuousOn J P₁ :=
      (continuous_fst.comp_continuousOn
        (hcc.comp continuousOn_fst fun p hp => (hcases hp).1)).prodMk
        ((continuous_snd.comp_continuousOn
          (hcc.comp continuousOn_fst fun p hp => (hcases hp).1)).sub continuousOn_snd)
    have hp : ContinuousOn push (overBase b) := continuousOn_fst.prodMk (continuousOn_snd.inf
      ((continuousOn_snd.add (hfc.comp continuousOn_fst fun q hq => hq.1)).div_const 2))
    have hJ' : ContinuousOn J' (overBase b) :=
      (hec.comp (by fun_prop) fun q hq => min_mem_pyramid hq).prodMk (by fun_prop)
    exact hJ'.comp (hp.comp hJ fun p hp => hJD hp) fun p hp => hpushD (hJD hp)
  rw [collared_union, collared_union]
  refine ⟨Ψ, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hφK := hasPiecesOn_push hcK heK hFK
      (fun z hz => ⟨Or.inl (htop hz), hf0 z hz⟩) (P := P₁)
      fun p hp => ⟨(hcases hp).1, hJD hp⟩
    exact (hφK.congr hΨ₁.symm).union ((hasPiecesOn_affine (AffineMap.id ℝ _) _).congr hΨ₂.symm)
  · refine (hφc.congr hΨ₁).union_of_isClosed (continuousOn_id.congr hΨ₂)
      (isClosed_collared hC hΛc hGc) ?_
    show IsClosed P₂
    rw [hP₂]
    exact isClosed_collared hR hBrc (hF.mono subset_union_right)
  · rintro p (hp | hp)
    · rw [hΨ₁ hp]; exact Or.inl (hφ.mapsTo hp)
    · rw [hΨ₂ hp, ← hP₂]; exact Or.inr hp
  · rintro p (hp | hp) p' (hp' | hp') h
    · rw [hΨ₁ hp, hΨ₁ hp'] at h; exact hφ.injOn hp hp' h
    · rw [hΨ₁ hp, hΨ₂ hp', id] at h
      have h1 := hQ₁P₁ (h ▸ hφ.mapsTo hp)
      exact hφ.injOn hp h1 (h.trans (hfix h1 hp').symm)
    · rw [hΨ₂ hp, hΨ₁ hp', id] at h
      have h1 := hQ₁P₁ (h.symm ▸ hφ.mapsTo hp')
      exact hφ.injOn h1 hp' ((hfix h1 hp).trans h)
    · rw [hΨ₂ hp, hΨ₂ hp'] at h; exact h
  · rintro y (hy | hy)
    · obtain ⟨p, hp, rfl⟩ := hφ.surjOn hy
      exact ⟨p, Or.inl hp, hΨ₁ hp⟩
    · rw [← hP₂] at hy
      exact ⟨y, Or.inr hy, hΨ₂ hy⟩
  · rintro x (hx | hx)
    · have hp : ((x, -G x) : V × ℝ) ∈ P₁ := Or.inr ⟨hx, le_rfl, neg_nonpos.2 (hG0 x hx)⟩
      show Ψ (x, -G x) = _
      rw [hΨ₁ hp]
      have hy : ((x, -F x) : V × ℝ) ∈ Q₁ :=
        Or.inr ⟨hx, le_rfl, neg_nonpos.2 (hF0 x (Or.inl hx))⟩
      have key : push (J (x, -G x)) = J (x, -F x) := by
        refine Prod.ext rfl ?_
        show min ((chart x).2 - -G x) (((chart x).2 - -G x + F (top (chart x).1)) / 2) =
          (chart x).2 - -F x
        rw [htop' hx]
        simp only [G, hδΛ x hx]
        rw [min_eq_right (by linarith [(hpyr (hΛC hx)).1])]
        ring
      exact (congrArg J' key).trans (hJ'J hy)
    · rw [hΨ₂ (Or.inr ⟨hx, le_rfl, by linarith [hF0 x (Or.inr hx), hδBr x hx]⟩), id,
        hδBr x hx, add_zero]

end LowDimensionalTopology.Tower
