/-
The ends of the rectangles of the hat theory in the proofs are modelled on the broken rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakings
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndsOfRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.Links5.Proofs.RectangleEnds
import Canon.Published5.HatRectangleEnds

/-!
# The ends of the rectangles that the hat theory counts

Let the classes with holomorphic representatives have no negative multiplicity at a basepoint, and
let their index be bounded below as for regular families: by one for discs that are not constant, by
zero for triangles, and by minus one for rectangles, whose index does not count the shape.  Then a
counted class of rectangles breaks only into counted classes, and the ends of its space in the
proofs are those modelled on the broken rectangles.

## Main results

* `Links5.selectsBroken_countedSelection`: the broken rectangles of a counted class are counted.
* `Links5.hasModelledEnds_iff_hasRectangleEnds`: the ends for one class.
* `Links5.hasModelledHatEnds_iff`: the ends for all classes of the hat theory.
* `Links5.hasModelledHatEnds_iff_of_regular`: the same for regular families.
-/

open Set Topology FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Links5

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l o : Fin n}
  {J : Fin n → Fin n → D.PathOn} {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  {K : Fin 4 → Fin 4 → Fin 4 → D.FamilyOn} (hij : i < j) (hjl : j < l) (hlo : l < o)
  (hJ : ∀ a b, a < b →
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
  (hR : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (R : D.RectClass x y z v), (FloerAnalysis.rectangleModuli Jr R).Nonempty →
      D.HasRectangleBound R (-1))
  (h₁ : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (ψ : D.TriClass x y v),
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K 0 1 2) ψ).Nonempty → D.HasIndexBound ψ 0)
  (h₂ : ∀ (x : D.Generator i l) (y : D.Generator l o) (v : D.Generator i o) (ψ : D.TriClass x y v),
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K 0 2 3) ψ).Nonempty → D.HasIndexBound ψ 0)
  (h₃ : ∀ (x : D.Generator j l) (y : D.Generator l o) (v : D.Generator j o) (ψ : D.TriClass x y v),
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K 1 2 3) ψ).Nonempty → D.HasIndexBound ψ 0)
  (h₄ : ∀ (x : D.Generator i j) (y : D.Generator j o) (v : D.Generator i o) (ψ : D.TriClass x y v),
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K 0 1 3) ψ).Nonempty → D.HasIndexBound ψ 0)
include hij hjl hlo hJ hpos hR h₁ h₂ h₃ h₄

/-- **The broken rectangles of a counted class are counted.** -/
theorem selectsBroken_countedSelection {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) {A : ∀ a b, D.Generator a b → ℚ}
    (hA : D.IsLevelSystem Z A) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} {k : D.RectClass x y z v} (hk : D.IsCountedRectangle Z A 0 k) :
    SelectsBroken (D.countedSelection Z A) J Jr (K 0 1 2) (K 0 2 3) (K 1 2 3) (K 0 1 3) k := by
  have hio := (hij.trans hjl).trans hlo
  have off : ∀ {q : D.Surface}, q ∉ (⋃ e, familySet D.curve e) → ∀ e c,
      q ∉ (range ∘ D.curve e) c := fun hq e c => D.notMem_circle hq e c
  refine ⟨fun x' φ R h hu hq => ?_, fun y' φ R h hu hq => ?_, fun z' φ R h hu hq => ?_,
    fun v' φ R h hu hq => ?_, fun w ψ ψ' h hf hg => ?_, fun w ψ ψ' h hf hg => ?_⟩
  · have := Δ.isCountedRectangle_of_splice hZ hA hij.ne hjl.ne hlo.ne hio.ne hij (hJ i j hij)
      (hpos i j hij) (fun t ht n s => hasRectangleWinding_spliceRectangleFirst (off ht i) (off ht j)
        (off ht l) (off ht o)) (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleFirst
          (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.transverse i j hij.ne))
      (by ring) hu (hR _ _ _ _ R hq) le_rfl (h ▸ hk)
    exact ⟨⟨this.2.1, this.2.2.1⟩, this.2.2.2⟩
  · have := Δ.isCountedRectangle_of_splice hZ hA hij.ne hjl.ne hlo.ne hio.ne hjl (hJ j l hjl)
      (hpos j l hjl) (fun t ht n s => hasRectangleWinding_spliceRectangleSecond (off ht i)
        (off ht j) (off ht l) (off ht o))
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleSecond (D.isCurveFamily_curve j)
        (D.isCurveFamily_curve l) (D.transverse j l hjl.ne))
      (by ring) hu (hR _ _ _ _ R hq) le_rfl (h ▸ hk)
    exact ⟨⟨this.2.1, this.2.2.1⟩, this.2.2.2⟩
  · have := Δ.isCountedRectangle_of_splice hZ hA hij.ne hjl.ne hlo.ne hio.ne hlo (hJ l o hlo)
      (hpos l o hlo) (fun t ht n s => hasRectangleWinding_spliceRectangleThird (off ht i)
        (off ht j) (off ht l) (off ht o))
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleThird (D.isCurveFamily_curve l)
        (D.isCurveFamily_curve o) (D.transverse l o hlo.ne))
      (by ring) hu (hR _ _ _ _ R hq) le_rfl (h ▸ hk)
    exact ⟨⟨this.2.1, this.2.2.1⟩, this.2.2.2⟩
  · have := Δ.isCountedRectangle_of_splice hZ hA hij.ne hjl.ne hlo.ne hio.ne hio (hJ i o hio)
      (hpos i o hio) (fun t ht n s hn hs => add_comm n s ▸ hasRectangleWinding_spliceRectangleLast
        (off ht i) (off ht j) (off ht l) (off ht o) hs hn)
      (fun ρ ν h₁ h₂ => add_comm ρ ν ▸ Polygon.isRectangleClassIndex_spliceRectangleLast
        (D.isCurveFamily_curve i) (D.isCurveFamily_curve o) (D.transverse i o hio.ne) h₂ h₁)
      (by ring) hu (hR _ _ _ _ R hq) le_rfl (h ▸ hk)
    exact ⟨⟨this.2.1, this.2.2.1⟩, this.2.2.2⟩
  · obtain ⟨-, h1, h2, h3, h4⟩ := MultiAnalyticData.isWFree_pieces_spliceFirstPair hij hjl hlo
      (h₁ _ _ _ ψ hf) (h₂ _ _ _ ψ' hg) le_rfl (h ▸ hk)
    exact ⟨⟨h1, h2, trivial⟩, h3, h4, trivial⟩
  · obtain ⟨-, h1, h2, h3, h4⟩ := MultiAnalyticData.isWFree_pieces_spliceSecondPair hij hjl hlo
      (h₃ _ _ _ ψ hf) (h₄ _ _ _ ψ' hg) le_rfl (h ▸ hk)
    exact ⟨⟨h1, h2, trivial⟩, h3, h4, trivial⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
  (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
    𝓘(ℝ, Fin D.d → ℂ).tangent ∞
    (fun a : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
      (⟨a.2.1, Jr a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
    (rectangleDomain ×ˢ univ))
  (hns : ∀ p ∈ rectangleDomain,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => Jr p)
include he hsmooth hns

/-- **The ends of a counted class in the proofs are modelled on the broken rectangles.** -/
theorem hasModelledEnds_iff_hasRectangleEnds {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) {A : ∀ a b, D.Generator a b → ℚ}
    (hA : D.IsLevelSystem Z A) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} (φ : Published5.RectangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x.1 y.1 z.1 v.1)
    (hk : D.IsCountedRectangle Z A 0 (rectangleClassEquiv _ _ _ _ _ _ _ _ φ)) :
    HasModelledEnds J Jr K φ Published5.IsRectangleEnd ↔
      D.HasRectangleEnds he Z A J Jr (K 0 1 2) (K 0 2 3) (K 1 2 3) (K 0 1 3)
        (rectangleClassEquiv _ _ _ _ _ _ _ _ φ) :=
  hasModelledEnds_iff Δ (he := he) hij.ne hjl.ne hlo.ne ((hij.trans hjl).trans hlo).ne hsmooth hns φ
    (selectsBroken_countedSelection Δ hij hjl hlo hJ hpos hR h₁ h₂ h₃ h₄ hZ hA hk)

/-- **The ends of the hat theory in the proofs are modelled on the broken rectangles.** -/
theorem hasModelledHatEnds_iff :
    (∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
      (φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1),
      Published5.IsWFreeRectangle D.w φ → Published5.IsRectangleIndex (range ∘ D.curve i)
        (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) φ 1 →
          HasModelledEnds J Jr K φ (Published5.IsHatRectangleEnd
            (a := fun m => range ∘ D.curve (![i, j, l, o] m)) D.w)) ↔
      ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
        (k : D.RectClass x y z v), D.IsCountedRectangle ∅ 0 0 k →
          D.HasRectangleEnds he ∅ 0 J Jr (K 0 1 2) (K 0 2 3) (K 1 2 3) (K 0 1 3) k := by
  have hio := (hij.trans hjl).trans hlo
  have hA : D.IsLevelSystem ∅ 0 := by simp [MultiDiagram.IsLevelSystem]
  have hcount : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
      {v : D.Generator i o} (φ : Published5.RectangleClass (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
        x.1 y.1 z.1 v.1), Published5.IsWFreeRectangle D.w φ ∧
      Published5.IsRectangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        (range ∘ D.curve o) φ 1 ↔
          D.IsCountedRectangle ∅ 0 0 (rectangleClassEquiv _ _ _ _ _ _ _ _ φ) := fun φ => by
    refine and_congr ?_ ((isRectangleIndex_iff (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse i j hij.ne)
      (D.transverse j l hjl.ne) (D.transverse l o hlo.ne) (D.transverse i o hio.ne) φ 0).trans
        (and_iff_left ⟨0, by simp, by simp⟩).symm)
    refine forall_congr' fun m => ?_
    have off := D.w_notMem_circle' m
    simp only [isRectangleMultiplicity_iff (off i) (off j) (off l) (off o)]
    exact ⟨fun h => (h 0).2 rfl, fun h n => ⟨fun h' => (existsUnique_hasRectangleWinding (off i)
      (off j) (off l) (off o) _).unique h' h, fun h' => h' ▸ h⟩⟩
  refine ⟨fun H x y z v k hk => ?_, fun H x y z v φ h1 h2 => ?_⟩
  · obtain ⟨φ, rfl⟩ := (rectangleClassEquiv _ _ _ _ _ _ _ _).surjective k
    obtain ⟨h1, h2⟩ := (hcount φ).2 hk
    exact (hasModelledEnds_iff_hasRectangleEnds Δ hij hjl hlo hJ hpos hR h₁ h₂ h₃ h₄ he hsmooth hns
      (by simp) hA φ hk).1 ((H _ _ _ _ φ h1 h2).mono fun _ _ h => h.2.2)
  · have hk := (hcount φ).1 ⟨h1, h2⟩
    exact ((hasModelledEnds_iff_hasRectangleEnds Δ hij hjl hlo hJ hpos hR h₁ h₂ h₃ h₄ he hsmooth hns
      (by simp) hA φ hk).2 (H _ _ _ _ _ hk)).mono fun _ _ h => ⟨h1, h2, h⟩

omit hJ hpos hR h₁ h₂ h₃ h₄ hsmooth hns in
/-- **For regular families the ends of the hat theory in the proofs are modelled on the broken
rectangles.** -/
theorem hasModelledHatEnds_iff_of_regular {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
    (h₁ : Δ.IsRegularFamily p J i j l (K 0 1 2)) (h₂ : Δ.IsRegularFamily p J i l o (K 0 2 3))
    (h₃ : Δ.IsRegularFamily p J j l o (K 1 2 3)) (h₄ : Δ.IsRegularFamily p J i j o (K 0 1 3))
    {P : Fin 4 → D.PathOn} {σ : ℝ → ℝ}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr)
    (hreg : D.HasRegularRectangles p i j l o Jr) :
    (∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
      (φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1),
      Published5.IsWFreeRectangle D.w φ → Published5.IsRectangleIndex (range ∘ D.curve i)
        (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) φ 1 →
          HasModelledEnds J Jr K φ (Published5.IsHatRectangleEnd
            (a := fun m => range ∘ D.curve (![i, j, l, o] m)) D.w)) ↔
      ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
        (k : D.RectClass x y z v), D.IsCountedRectangle ∅ 0 0 k →
          D.HasRectangleEnds he ∅ 0 J Jr (K 0 1 2) (K 0 2 3) (K 1 2 3) (K 0 1 3) k := by
  have hio := (hij.trans hjl).trans hlo
  have tri : ∀ {a b c : Fin n} (hab : a < b) (hbc : b < c) {L : D.FamilyOn},
      Δ.IsRegularFamily p J a b c L → ∀ (x : D.Generator a b) (y : D.Generator b c)
        (v : D.Generator a c) (ψ : D.TriClass x y v),
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ).Nonempty → D.HasIndexBound ψ 0 :=
    fun hab hbc L hL x y v ψ hψ => Δ.hasIndexBound_of_mem_regular hab.ne hbc.ne (hab.trans hbc).ne
      (hJ _ _ hab) (hJ _ _ hbc) (hJ _ _ (hab.trans hbc)) (fun T _ => Δ.hasTriangleFredholmIndex
        hab.ne hbc.ne (hab.trans hbc).ne (hJ _ _ hab).path (hJ _ _ hbc).path
          (hJ _ _ (hab.trans hbc)).path hp hp' T) hL hψ
  refine hasModelledHatEnds_iff Δ hij hjl hlo (fun a b h => (hJ a b h).path)
    (fun a b h => (hJ a b h).positive) (fun x y z v R hne => ⟨fun m N hN =>
      Δ.winding_nonneg_of_rectangleModuli hJr R hne.to_subtype _ (Δ.w_mem m) N hN, fun hw => ?_⟩)
    (tri hij hjl h₁) (tri (hij.trans hjl) hlo h₂) (tri hjl hlo h₃) (tri hij (hjl.trans hlo) h₄) he
    hJr.smooth hJr.nearlySymmetric
  obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isRectangleClassIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
    (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse l o hlo.ne)
    (D.transverse i o hio.ne) R
  exact ⟨ν, hν, D.neg_one_le_rectangleIndex hij.ne hio.ne hreg hw hne.to_subtype hν⟩

end Links5

end
