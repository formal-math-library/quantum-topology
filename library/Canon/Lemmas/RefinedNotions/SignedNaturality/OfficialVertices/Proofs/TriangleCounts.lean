/-
Official signed counts of triangles with a chain in one corner are those of the absolute signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopParities
import Canon.Lemmas.RefinedNotions.SignedNaturality.SameCircles.Proofs.OfficialTriangles
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedCounts

/-!
# Official counts of triangles

The signed numbers of triangles are formed with any systems of orientations at the three corners
that are coherent for the triangles.  If these have the absolute signs, up to signs of the
generators, then the sum of such numbers over a chain in one corner is the coefficient of the map
that the absolute signs have for this chain, with signs at the two other corners.  Only the part of
level zero of the chain enters.

## Main definitions

* `RefinedNotions.SignedNaturality.zeroPart`: the part of level zero.

## Main results

* `RefinedNotions.SignedNaturality.exists_sum_eq_upperMap`: a chain in the second corner.
* `RefinedNotions.SignedNaturality.exists_sum_eq_lowerMap`: a chain in the first corner.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence FarFloer.Signs Supplements.TriangleRatio
open FloerTheory.TriangleLevels (HasTriangleAntichain)
open FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N}

/-- The part of level zero of the chain `θ`, after the change of signs by `q`. -/
def zeroPart (m : Fin D.k) (q : D.Generator i j → ℤˣ) (θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ) :
    torsionGenerators D m i j →₀ ℤ :=
  signChange (fun y => q y.1) (θ.comapDomain (fun y => (y.1, ⟨0, mem_Iic.2 le_rfl⟩))
    fun _ _ _ _ h => Subtype.ext (congrArg Prod.fst h))

/-- The coordinates of the part of level zero. -/
@[simp] theorem zeroPart_apply (q : D.Generator i j → ℤˣ)
    (θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ) (y : torsionGenerators D m i j) :
    zeroPart m q θ y = q y.1 * θ (y.1, ⟨0, mem_Iic.2 le_rfl⟩) :=
  signChange_apply _ _

/-- **The sum over a chain** is one over its part of level zero, when the terms of negative levels
vanish. -/
theorem sum_eq_finsum_zeroPart (q : D.Generator i j → ℤˣ)
    {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : ∀ t ∈ θ.support, t.1 ∈ torsionGenerators D m i j) {F : D.Generator i j → ℤ → ℤ}
    (hF : ∀ y ∈ torsionGenerators D m i j, ∀ n < 0, F y n = 0) :
    (θ.sum fun t k => k * F t.1 (0 + t.2)) =
      ∑ᶠ y : torsionGenerators D m i j, zeroPart m q θ y * (q y.1 * F y.1 0) := by
  have hs : Function.support (fun t => θ t * F t.1 (0 + t.2)) ⊆ θ.support := fun t ht =>
    Finsupp.mem_support_iff.2 fun h => ht (by simp only [h, zero_mul])
  have hι : Function.Injective fun y : torsionGenerators D m i j =>
      (y.1, (⟨0, mem_Iic.2 le_rfl⟩ : ↥(Iic (0 : ℤ)))) :=
    fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  refine (finsum_eq_sum_of_support_subset _ hs).symm.trans ((finsum_mem_univ _).symm.trans
    ((finsum_mem_inter_support_eq _ _ (range fun y : torsionGenerators D m i j =>
      (y.1, (⟨0, mem_Iic.2 le_rfl⟩ : ↥(Iic (0 : ℤ))))) ?_).trans
        ((finsum_mem_range hι).trans (finsum_congr fun y => ?_))))
  · ext t
    refine and_congr_left fun ht => iff_of_true (mem_univ _) ?_
    refine ⟨⟨t.1, hθ t (hs ht)⟩, Prod.ext rfl (Subtype.ext (le_antisymm (not_lt.1 fun h => ht ?_)
      t.2.2))⟩
    simp only [hF _ (hθ t (hs ht)) _ ((zero_add _).trans_lt h), mul_zero]
  · rw [zeroPart_apply]
    rcases Int.units_eq_one_or (q y.1) with h | h <;> simp [h]

variable (Δ : MultiAnalyticData D) (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (r₁ : Δ.IsRegularPath p i j hij (J i j))
  (r₂ : Δ.IsRegularPath p j l hjl (J j l)) (r₃ : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hk : D.k = 1) (σ : SignRule D.Surface D.d)

include hij hjl hil hp hp' r₁ r₂ r₃ hK hk

/-- **The official count** of triangles that avoid the basepoint, when their official signs are
those of the rule `σ` times `c`. -/
theorem levelCount_eq_mul_triangles {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (h : HasTriangleAntichain ∅ x y v) {c : ℤ}
    (hc : ∀ t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v,
      τ.triangleSign (x := x) (y := y) (v := v) K t.1.1 t.2.1 = c * σ.triangle t) :
    τ.levelCount (D.w m) K x y v 0 = c * σ.triangles m K x y v := by
  have := FloerTheory.TriangleLevels.finite_levelTriangle_of_antichain Δ hij hjl hil hp hp' r₁ r₂ r₃
    hK hk m h 0
  rw [FurtherProofs.ContactClass.levelCount_eq_signedTriangles Δ hij hjl hil hp hp' r₁ r₂ r₃ hK τ
    hk m h, SignRule.triangles, FloerTheory.SignedRectangles.levelCount]
  exact (finsum_congr fun t : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l)
    (D.w m) K x y v 0 => hc t.1).trans (mul_finsum _ _).symm

omit hk in
/-- **No triangles** have negative multiplicities. -/
theorem levelCount_of_neg (hk : D.k = 1) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (h : HasTriangleAntichain ∅ x y v) {n : ℤ} (hn : n < 0) :
    τ.levelCount (D.w m) K x y v n = 0 := by
  rw [FurtherProofs.ContactClass.levelCount_eq_signedTriangles Δ hij hjl hil hp hp' r₁ r₂ r₃ hK τ
    hk m h]
  obtain ⟨-, T, -, hfam⟩ := hK
  exact finsum_eq_zero_of_forall_eq_zero fun t => (hn.not_ge (Δ.multiplicity_nonneg_of_triangle hfam
    t.1.2.2 (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) t.2).1).elim

omit hij hjl hil hp hp' r₁ r₂ r₃ hK hk

/-- The powers of the sign change of the odd points multiply the coordinates by signs. -/
theorem involution_pow_apply {S : Set (D.Generator i j)} (n : ℕ) (s : S →₀ ℤ) (x : S) :
    (σ.involution S ^ n) s x = (-1) ^ (n * σ.parity _ _ x.1).val * s x := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hs, ht, mul_add]
  | single y r =>
    rw [SignRule.involution_pow_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]

/-- The entries of the map of a chain in the second corner. -/
theorem upperMap_single_apply [Finite (D.Generator j l)] [Finite (D.Generator i l)]
    {K : D.FamilyOn} {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (θ : torsionGenerators D m j l →₀ ℤ) (x : S₁) (v : S₃) :
    σ.upperMap m K S₁ S₃ θ (Finsupp.single x 1) v =
      ∑ᶠ y : torsionGenerators D m j l, θ y * σ.triangles m K x.1 y.1 v.1 := by
  rw [SignRule.upperMap, LinearMap.flip_apply, SignRule.product, productMap_single, one_smul,
    matrixMap_apply]

/-- The entries of the map of a chain in the first corner. -/
theorem lowerMap_single_apply [Finite (D.Generator i j)] [Finite (D.Generator i l)]
    {K : D.FamilyOn} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} (n : ℕ) (θ : torsionGenerators D m i j →₀ ℤ) (y : S₂) (v : S₃) :
    σ.lowerMap m K S₂ S₃ n θ (Finsupp.single y 1) v = (-1) ^ (n * σ.parity _ _ y.1).val *
      ∑ᶠ x : torsionGenerators D m i j, θ x * σ.triangles m K x.1 y.1 v.1 := by
  rw [SignRule.lowerMap, LinearMap.comp_apply, SignRule.involution_pow_single, one_mul,
    SignRule.product, productMap_apply, mul_finsum]
  refine finsum_congr fun x => ?_
  rw [matrixMap_single_apply, mul_left_comm]

/-- The degree of the first corner is determined when a disc at the second one is odd. -/
theorem pow_eq_one_of_hasCornerLaw {Δ : MultiAnalyticData D} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hab : Jab ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric)
    (hbc : Jbc ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric)
    (hac : Jac ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric)
    {o : TriangleDeterminantOrientation (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (families Δ i j l Jab Jbc Jac)}
    {𝒥bc : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hbc' : Jbc ∈ 𝒥bc)
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {x : D.Generator i j} {a e : ZMod 2} (ho : o.HasCornerLaw obc Jab Jbc Jac x a)
    (ho' : o.HasCornerLaw obc Jab Jbc Jac x (a + e)) {g : D.Generator j l → ℤˣ}
    (hg : FloerTheory.TriangleSystems.IsIndexParity (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) Jbc g) {y y' : D.Generator j l} {v : D.Generator i l}
    (ψ : D.TriClass x y v) (φ : D.DiscClass y' y) (h𝒦 : (families Δ i j l Jab Jbc Jac).Nonempty) :
    (g y' * g y) ^ e.val = 1 := by
  obtain ⟨K, hK⟩ := h𝒦
  have hone : ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      (ψ : D.TriClass x y v), IsClassRatio Δ o o ψ 1 := fun ψ K _ r _ b _ => (one_mul _).symm
  have h := ((hone ψ).spliceSecond hij hjl hil hab hbc hac hbc' hbc' ho ho' hg (φ := φ) (δ := 1)
    fun r b _ _ => (one_mul _).symm).unique hij hjl hil (hone _) hK
  simpa using h

section Corners

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {J : Fin N → Fin N → D.PathOn}
  {K : D.FamilyOn} {A : Set (D.Generator i j)} {B : Set (D.Generator j l)}
  {C : Set (D.Generator i l)}
  (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
    windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve l)) ⊓
      windingSpan (range (range ∘ D.curve i)) ⊔ windingSpan (range (range ∘ D.curve j)))
  {𝒥ab 𝒥bc : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (hab : J i j ∈ 𝒥ab) (hbc : J j l ∈ 𝒥bc)
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {G : Set (D.Generator i j)} {χ : ClassCharacter D.Surface D.d}
  {p : D.Generator i j → ℤˣ} {q : D.Generator j l → ℤˣ} {r : D.Generator i l → ℤˣ}

include hs hab hbc

/-- **The official numbers of triangles** for systems with the absolute signs. -/
theorem exists_levelCount_eq (H : IsProductSetting D m .hat .hat .hat A B C)
    (r₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (r₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (r₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l)
      (families Δ i j l (J i j) (J j l) (J i l)) G)
    (hA : ∀ x ∈ A, ∀ x' ∈ A, Nonempty (D.DiscClass x x'))
    (hB : ∀ y ∈ B, ∀ y' ∈ B, Nonempty (D.DiscClass y y'))
    (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (D.DiscClass v v'))
    (hp : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j H.ne.1) oab χ A p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve D j) (isSmoothFamily_curve D l)
      (D.transverse j l H.ne.2.1) obc χ B q)
    (hr : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D l)
      (D.transverse i l H.ne.2.2) oac χ C r) {e : ZMod 2}
    (he : ∀ x ∈ A, τ.toTriangleDeterminantOrientation.HasCornerLaw obc (J i j) (J j l) (J i l) x
      (endParity (crossingFrame (D.curve i) (D.curve j) x.1).1 + e)) :
    ∃ c : ℤˣ, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, τ.levelCount (D.w m) K x y v 0 =
      (c * (p x * q y * r v) *
        (-1) ^ (e * endParity (crossingFrame (D.curve j) (D.curve l) y.1).1).val : ℤˣ) *
          ((absoluteRule _ _).twist χ).triangles m K x y v := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨c, hτ⟩ := exists_triangleSign_eq H.ne.1 H.ne.2.1 H.ne.2.2 r₁.path r₂.path r₃.path hab hbc
    H.one hA hB hC hs τ hp hq hr he
  refine ⟨c, fun x hx y hy v hv => ?_⟩
  have hpow : ∀ z e : ZMod 2, ((-1 : ℤˣ) ^ z.val) ^ e.val = (-1) ^ (e * z).val := by decide
  rw [levelCount_eq_mul_triangles Δ H.ne.1 H.ne.2.1 H.ne.2.2 (by norm_num) ENNReal.ofNat_ne_top r₁
    r₂ r₃ hK τ H.one ((absoluteRule _ _).twist χ) (H.triangles x hx y hy v hv) fun t =>
      hτ x hx y hy v hv K ⟨T, hfam⟩ t, hpow]

/-- **A chain in the second corner** of the official triangles acts as a sign change of its part of
level zero does by the absolute signs. -/
theorem exists_sum_eq_upperMap
    (H : IsProductSetting D m .hat .hat .hat A (torsionGenerators D m j l) C)
    (r₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (r₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (r₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l)
      (families Δ i j l (J i j) (J j l) (J i l)) G)
    (hA : ∀ x ∈ A, ∀ x' ∈ A, Nonempty (D.DiscClass x x')) (hone : HasOneTorsionClass D m j l)
    (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (D.DiscClass v v'))
    (hp : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j H.ne.1) oab χ A p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve D j) (isSmoothFamily_curve D l)
      (D.transverse j l H.ne.2.1) obc χ (torsionGenerators D m j l) q)
    (hr : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D l)
      (D.transverse i l H.ne.2.2) oac χ C r)
    {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : ∀ t ∈ θ.support, t.1 ∈ torsionGenerators D m j l) :
    ∃ (c : ℤˣ) (n : ℕ), ∀ (x : A) (v : C),
      (θ.sum fun t k => k * τ.levelCount (D.w m) K x.1 t.1 v.1 (0 + t.2)) =
        (c * (p x * r v) : ℤˣ) * ((absoluteRule _ _).twist χ).upperMap m K A C
          ((((absoluteRule _ _).twist χ).involution _ ^ n) (zeroPart m q θ))
            (Finsupp.single x 1) v := by
  have : Finite (D.Generator j l) := (D.pair j l H.ne.2.1).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l H.ne.2.2).finite_generator
  obtain ⟨e, he⟩ := exists_hasCornerLaw H.ne.1 H.ne.2.1 H.ne.2.2 r₁.path hA τ
  obtain ⟨c, hc⟩ := exists_levelCount_eq hs hab hbc H r₁ r₂ r₃ hK τ hA
    (fun y hy y' hy' => joinedPoints_of_hasOneTorsionClass hone ⟨y, hy⟩ ⟨y', hy'⟩) hC hp hq hr he
  refine ⟨c, e.val, fun x v => ?_⟩
  rw [sum_eq_finsum_zeroPart (m := m) q hθ (F := fun y n => τ.levelCount (D.w m) K x.1 y v.1 n)
    fun y hy n hn => levelCount_of_neg Δ H.ne.1 H.ne.2.1 H.ne.2.2 (by norm_num)
      ENNReal.ofNat_ne_top r₁ r₂ r₃ hK τ H.one (H.triangles _ x.2 _ hy _ v.2) hn,
    upperMap_single_apply, mul_finsum]
  refine finsum_congr fun y => ?_
  have alg : ∀ (p q r c s : ℤˣ) (z t : ℤ), z * (q * ((c * (p * q * r) * s : ℤˣ) * t)) =
      (c * (p * r) : ℤˣ) * (s * z * t) := fun p q r c s z t => by
    rcases Int.units_eq_one_or q with rfl | rfl <;> push_cast <;> ring
  rw [hc x.1 x.2 y.1 y.2 v.1 v.2, alg, involution_pow_apply, ZMod.natCast_zmod_val]
  push_cast
  rfl

/-- **A chain in the first corner** of the official triangles acts as its part of level zero does by
the absolute signs, with as many sign changes as its parity says. -/
theorem exists_sum_eq_lowerMap {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (H : IsProductSetting D m .hat .hat .hat (torsionGenerators D m i j) B C)
    (r₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (r₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (r₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l)
      (families Δ i j l (J i j) (J j l) (J i l)) {x | ∃ k, (x, k) ∈ θ.support})
    (hone : HasOneTorsionClass D m i j) (hB : ∀ y ∈ B, ∀ y' ∈ B, Nonempty (D.DiscClass y y'))
    (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (D.DiscClass v v'))
    (hp : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j H.ne.1) oab χ (torsionGenerators D m i j) p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve D j) (isSmoothFamily_curve D l)
      (D.transverse j l H.ne.2.1) obc χ B q)
    (hr : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D l)
      (D.transverse i l H.ne.2.2) oac χ C r)
    (hθ : ∀ t ∈ θ.support, t.1 ∈ torsionGenerators D m i j) {n₀ : ℕ}
    (hn₀ : ((absoluteRule _ _).twist χ).HasParity m (J i j) (zeroPart m p θ) n₀) :
    ∃ (c : ℤˣ) (n : ℕ), ((absoluteRule _ _).twist χ).HasParity m (J i j) (zeroPart m p θ) n ∧
      ∀ (y : B) (v : C), (θ.sum fun t k => k * τ.levelCount (D.w m) K t.1 y.1 v.1 (0 + t.2)) =
        (c * (q y * r v) : ℤˣ) * ((absoluteRule _ _).twist χ).lowerMap m K B C n (zeroPart m p θ)
          (Finsupp.single y 1) v := by
  have : Finite (D.Generator i j) := (D.pair i j H.ne.1).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l H.ne.2.1).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l H.ne.2.2).finite_generator
  have hA := fun x hx x' hx' => joinedPoints_of_hasOneTorsionClass hone ⟨x, hx⟩ ⟨x', hx'⟩
  obtain ⟨e, he⟩ := exists_hasCornerLaw H.ne.1 H.ne.2.1 H.ne.2.2 r₁.path hA τ
  obtain ⟨c, hc⟩ := exists_levelCount_eq hs hab hbc H r₁ r₂ r₃ hK τ hA hB hC hp hq hr he
  let par : D.Generator j l → ZMod 2 := fun y =>
    endParity (crossingFrame (D.curve j) (D.curve l) y.1).1
  -- it remains to find the number of sign changes
  suffices h : ∃ (c : ℤˣ) (n : ℕ),
      ((absoluteRule _ _).twist χ).HasParity m (J i j) (zeroPart m p θ) n ∧
        ∀ (x : torsionGenerators D m i j) (y : B) (v : C), Nonempty (D.TriClass x.1 y.1 v.1) →
          (-1 : ℤˣ) ^ (e * par y).val = c * (-1) ^ (n * par y).val by
    obtain ⟨c', n, hn, hc'⟩ := h
    refine ⟨c * c', n, hn, fun y v => ?_⟩
    rw [sum_eq_finsum_zeroPart (m := m) p hθ (F := fun x n => τ.levelCount (D.w m) K x y.1 v.1 n)
      fun x hx n hn => levelCount_of_neg Δ H.ne.1 H.ne.2.1 H.ne.2.2 (by norm_num)
        ENNReal.ofNat_ne_top r₁ r₂ r₃ hK τ H.one (H.triangles _ hx _ y.2 _ v.2) hn,
      lowerMap_single_apply, mul_finsum, mul_finsum]
    refine finsum_congr fun x => ?_
    rw [hc x.1 x.2 y.1 y.2 v.1 v.2]
    rcases isEmpty_or_nonempty (D.TriClass x.1 y.1 v.1) with h0 | h0
    · rw [SignRule.triangles, FloerTheory.SignedRectangles.levelCount,
        finsum_eq_zero_of_forall_eq_zero fun t => h0.elim t.1.1]
      simp
    have hy : (-1 : ℤˣ) ^ (e * endParity (crossingFrame (D.curve j) (D.curve l) y.1.1).1).val = _ :=
      hc' x y v h0
    have alg : ∀ (p q r c c' s : ℤˣ) (z t : ℤ), z * (p * ((c * (p * q * r) * (c' * s) : ℤˣ) * t)) =
        (c * c' * (q * r) : ℤˣ) * (s * (z * t)) := fun p q r c c' s z t => by
      rcases Int.units_eq_one_or p with rfl | rfl <;> push_cast <;> ring
    rw [hy, alg]
    push_cast
    rfl
  by_cases hpar : ∀ y y' : B, par y = par y'
  · rcases isEmpty_or_nonempty B with h0 | ⟨⟨y₀⟩⟩
    · exact ⟨1, n₀, hn₀, fun _ y => h0.elim y⟩
    · exact ⟨(-1) ^ (e * par y₀).val * (-1) ^ (n₀ * par y₀).val, n₀, hn₀, fun _ y _ _ => by
        rw [hpar y y₀, mul_assoc, Int.units_mul_self, mul_one]⟩
  obtain ⟨y₁, h₁⟩ := not_forall.1 hpar
  obtain ⟨y₂, h₁₂⟩ := not_forall.1 h₁
  by_cases hex : ∃ (x : torsionGenerators D m i j) (y : B) (v : C),
      Nonempty (D.TriClass x.1 y.1 v.1)
  · obtain ⟨x₀, y₀, v₀, ⟨ψ₀⟩⟩ := hex
    obtain ⟨-, T, -, hfam⟩ := id hK
    have hx : ∀ x : D.Generator i j, (∃ k, (x, k) ∈ θ.support) →
        endParity (crossingFrame (D.curve i) (D.curve j) x.1).1 = e := fun x hx => by
      have hxA : x ∈ torsionGenerators D m i j := hθ _ hx.choose_spec
      obtain ⟨φ₀⟩ := hA x hxA x₀.1 x₀.2
      obtain ⟨y', hy'⟩ : ∃ y' : B, par y' ≠ par y₀ := by
        by_contra! h
        exact h₁₂ ((h y₁).trans (h y₂).symm)
      obtain ⟨φ⟩ := hB y'.1 y'.2 y₀.1 y₀.2
      have h := pow_eq_one_of_hasCornerLaw H.ne.1 H.ne.2.1 H.ne.2.2 r₁.path r₂.path r₃.path hbc
        (he x hxA) (by rw [CharTwo.add_self_eq_zero]; exact τ.hasCornerLaw_zero hx)
        (FloerTheory.TriangleSystems.isIndexParity_endParity _
          ((areCrossing_curve_triple (D := D) H.ne.1 H.ne.2.1 H.ne.2.2).extendsLocally_tori
            (i := 1) (j := 2) (by decide)) (StatementNotions.isTamedPath_of_mem Δ H.ne.2.1 r₂.path))
        (spliceFirst φ₀ ψ₀) φ ⟨K, T, hfam⟩
      exact CharTwo.add_eq_zero.1 ((by decide : ∀ a b z : ZMod 2, a ≠ b →
        ((-1 : ℤˣ) ^ a.val * (-1) ^ b.val) ^ z.val = 1 → z = 0) _ _ _ hy' h)
    have h0 : ((absoluteRule _ _).twist χ).involution _ (zeroPart m p θ) =
        (-1 : ℤˣ) ^ e.val • zeroPart m p θ := Finsupp.ext fun x => by
      have h := involution_pow_apply (σ := (absoluteRule _ _).twist χ) 1 (zeroPart m p θ) x
      rw [pow_one, Nat.cast_one, one_mul] at h
      rw [h, Units.smul_def, Finsupp.smul_apply, smul_eq_mul, zeroPart_apply]
      by_cases hx₀ : θ (x.1, ⟨0, mem_Iic.2 le_rfl⟩) = 0
      · rw [hx₀, mul_zero, mul_zero, mul_zero]
      · rw [← hx x.1 ⟨_, Finsupp.mem_support_iff.2 hx₀⟩]
        push_cast
        rfl
    refine ⟨1, e.val, ?_, fun _ y _ _ => by rw [one_mul, ZMod.natCast_zmod_val]⟩
    rw [SignRule.HasParity, h0, sub_self]
    exact zero_mem _
  · exact ⟨1, n₀, hn₀, fun x y v h => (hex ⟨x, y, v, h⟩).elim⟩

end Corners

end RefinedNotions.SignedNaturality

end
