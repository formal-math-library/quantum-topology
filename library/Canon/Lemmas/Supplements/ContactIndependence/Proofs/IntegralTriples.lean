/-
Chain maps over the integers of triples whose last two families are in subordinate position.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.SystemsAtCorners
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedCorner
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedCounts
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.SubordinateClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.IntegralCoefficients
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedPaths

/-!
# Chain maps over the integers of triples in subordinate position

In an admissible triple let the last two families be in subordinate position.  Then for some regular
path of the middle corner, some systems of orientations and some regular family over the triangle
one generator is a top generator over the integers, and the signed counts of the triangles through
it are a chain map.  At generators that are joined to each other the first system is a given one.

## Main results

* `Supplements.ContactIndependence.exists_signedTop`: the top generator.
* `Supplements.ContactIndependence.exists_signedTriangleMap_of_isRegularFamily`: the chain map.
* `Supplements.ContactIndependence.isUnit_levelCount`: an entry of it with one triangle.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
  FloerAnalysis.Orientation FloerAnalysis.Degeneration
open FarFloer.ContactIndependence (TriangleOrientation triangleFamilies IsIntegralTopGenerator)
open FarFloer.Signs (restrictPaths isTamedPath_of_isPath IsTamedTriangleFamily
  diskSign_eq_of_sign_eq diskSign_eq_mul_of_hasSignRatio)
open FloerTheory.NegativeDefinite (exists_twist_weightCount_lenses exists_systems_of_signs)
open FloerTheory.TriangleLevels (signedDiscs signedTriangles levelEnds_and_signedLeibniz
  triangleWeightCount_of_neg)
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Supplements.ContactIndependence

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N)
  {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

/-- A system for all tamed paths, read on the paths of data. -/
abbrev onData {a b : Fin n} (hab : a ≠ b) (o : TamedOrientations (N.pair a b hab)) :
    CoherentOrientation {P | (Δ.pairData a b hab).IsPath P}
      (torus (range ∘ N.curve a)) (torus (range ∘ N.curve b)) :=
  restrictPaths o fun P (h : (Δ.pairData a b hab).IsPath P) => isTamedPath_of_isPath h

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Its signed counts of discs are those of the system. -/
theorem pairCount_onData {a b : Fin n} (hab : a ≠ b) (o : TamedOrientations (N.pair a b hab))
    {P : N.PathOn} (h : (Δ.pairData a b hab).IsPath P) (z : N.Surface) :
    pairCount Δ hab (onData Δ hab o) P z =
      discCount (range ∘ N.curve a) (range ∘ N.curve b) z o P := by
  funext x y
  refine congrArg (AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
    (range ∘ N.curve a) (range ∘ N.curve b) z P x.1 y.1) (funext₂ fun φ O => ?_)
  exact diskSign_eq_of_sign_eq (o := o) (o' := onData Δ hab o) (isTamedPath_of_isPath h) h
    (fun _ _ _ _ => rfl) O

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The families over the triangle of data are tamed. -/
theorem triangleFamilies_subset (Jab Jbc Jac : N.PathOn) :
    triangleFamilies (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric Jab Jbc Jac ⊆
      {K | IsTamedTriangleFamily (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
        (torus (range ∘ N.curve l)) K} := fun _ hK => by
  have hs : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => N.curve a k (Circle.exp t) :=
    fun a k => (N.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  exact FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) (hs i) (hs j) (hs l) hK.choose_spec

/-- The generator `top` is a *top generator over the integers* for the path `J` and all systems of
orientations that agree with `o₂` at the discs from it, and all signed counts of discs from it
vanish. -/
def IsSignedTop (m : Fin N.k) (J : N.PathOn) (top : N.Generator j l)
    (o₂ : TamedOrientations (N.pair j l hjl)) : Prop :=
  ∀ o : TamedOrientations (N.pair j l hjl),
    (∀ (y : N.Generator j l) (φ : Cls (N.curve j) (N.curve l) top y), HasSignRatio o₂ o φ 1) →
    IsIntegralTopGenerator (range ∘ N.curve j) (range ∘ N.curve l) (N.w m) Δ.marked
        (V := Δ.nearDiagonal) (g := Δ.metric) (onData Δ hjl o) J
        (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) ∧
      ∀ y k, signedDiscs (onData Δ hjl o) J (N.w m) top y k = 0

include hij hil in
/-- **The top generator over the integers of a table of lenses**: near the complex structure the
generator of the upper corners is one for generic paths, for some system of orientations and all
that agree with it near the generator. -/
theorem exists_nhds_signedTop (hk : N.k = 1) (m : Fin N.k) (hadm : N.IsAdmissible)
    (htc : FurtherProofs.FloerNaturality.HasTopClass (N.pair j l hjl) m) {q : ℕ}
    (T : RegionTable (range ∘ N.curve j) (range ∘ N.curve l) (range N.w) (Fin q × Bool)
      ((Fin q × Bool) ⊕ Unit))
    (hq : ∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hq' : ∀ j, T.quarter (.inr ()) j = none) (hd : Nonempty (Fin q) → 2 ≤ N.d)
    (hcl : ∀ c, Nonempty (closure (T.region c) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hch : ∀ x : N.Generator j l, IsBandChoice T Sum.inl x.1) {top : N.Generator j l}
    (htop : lowerCount T Sum.inl top.1 = 0)
    (huniq : ∀ x : N.Generator j l, lowerCount T Sum.inl x.1 = 0 → x = top) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
      (Δ.pairData j l hjl).HoldsForGenericPath fun J => J ∈ V →
        Δ.IsRegularPath 3 j l hjl J ∧ ∃ o₂, IsSignedTop Δ hjl m J top o₂ := by
  have : CompactSpace N.Surface := N.isOfType.compactSpace
  have : Subsingleton (Fin N.k) := by rw [hk]; infer_instance
  have hne : ∀ c ∉ range Sum.inl, ∀ k, T.quarter c k = none := by
    rintro (c | ⟨⟩) hc <;> [exact absurd ⟨c, rfl⟩ hc; exact hq']
  have hidx := fun {x y : N.Generator j l} {φ : Cls (N.curve j) (N.curve l) x y} {μ r : ℤ} =>
    index_eq_lowerCount (D := N.pair j l hjl) (x := x) (y := y) (φ := φ) (μ := μ) (n := r)
      Sum.inl_injective hq hne hk hch m
  -- the systems for all signs of the bands
  choose z hz hoff using fun a : Fin q =>
    exists_mem_region_notMem (D := N) (j := j) (l := l) (T.region_mem (a, true))
  obtain ⟨o₀, _, oβ, _, hsys⟩ := exists_systems_of_signs Δ hij hjl hil hoff (z := N.w m)
    fun r k hk => N.w_notMem m r (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨V, hV, htwist⟩ := exists_twist_weightCount_lenses Sum.inl_injective hq hne hk hch
    (Δ.pairData j l hjl) top m (fun y φ r hμ hr => by
      have := hidx hμ hr
      rw [htop] at this
      omega) o₀ hz
  obtain ⟨G, hG, hdense, hP⟩ := (Δ.holdsForGenericPath_isRegularPath (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top hjl).and_of_compactSpace (holdsForGenericPath_count_eq_zero
      Sum.inl_injective hq hne hk hch hd (fun c => hcl c) (Δ.pairData j l hjl) m)
  refine ⟨V, hV, G, hG, hdense, fun ⟨J, hJ⟩ hJG hJV => ?_⟩
  obtain ⟨h₂, hc⟩ := hP _ hJG
  refine ⟨h₂, ?_⟩
  obtain ⟨s, hs'⟩ := htwist J hJV h₂.path (fun x y φ hμ O hO => Int.isUnit_iff.2
    (FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc (Δ.pairData j l hjl) (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top (fun _ hK => hK) o₀ h₂.path hμ (fun u hu => h₂.regular h₂.path x y u
        (TR.mem_moduliSpace_iff_isDisc.1 hu).1 (GLUA.exists_ne_of_isMaslovIndex
          (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) (N.transverse j l hjl) x.2 hμ
          one_ne_zero hu.2.choose hu.2.choose_spec.1)) hO)) (hc top htop)
  obtain ⟨o₂, ho₂⟩ := exists_tamedExtension (A := Δ.pairData j l hjl) (oβ s)
  refine ⟨o₂, fun o ho => ?_⟩
  have hzero : ∀ y k, signedDiscs (onData Δ hjl o) J (N.w m) top y k = 0 := fun y k => by
    refine Eq.trans (finsum_congr fun t => ?_) (hs' (oβ s) (hsys s).1 y k)
    have ht := isTamedPath_of_isPath (A := Δ.pairData j l hjl) h₂.path
    refine (diskSign_eq_of_sign_eq (o := o) (o' := onData Δ hjl o) ht h₂.path
      (fun _ _ _ _ => rfl) _).trans ?_
    refine (diskSign_eq_mul_of_hasSignRatio (ho y t.1.1.1) _ _).trans ?_
    rw [Units.val_one, one_mul]
    exact diskSign_eq_of_sign_eq h₂.path ht (fun r b hr hb => ho₂ _ _ r b h₂.path hr hb) _
  have hθ := htc.exists_isTopGenerator_of_isRegularPath hk hadm h₂
  refine ⟨isIntegralTopGenerator_of_isPlusRegular (P := N.pair j l hjl) (A := Δ.pairData j l hjl) hk
    ⟨h₂.path, h₂.isMinusRegular⟩ m
    (FlavourLevels.hasDomainAntichain_of_isAdmissible (hadm.pair hjl) univ)
    (fun x φ μ r hμ hr => by simpa using hidx hμ hr) (fun y => ?_) hzero hθ, hzero⟩
  have htor : ∀ x, IsTorsionGenerator (range ∘ N.curve j) (range ∘ N.curve l) (N.w m) x :=
    fun x φ μ r hμ hr => by simpa using hidx hμ hr
  have hw := (N.pair j l hjl).w_notMem
  rcases Nat.lt_or_ge N.d 2 with h | h
  · have : IsEmpty (Fin q) := not_nonempty_iff.1 fun hq => h.not_ge (hd hq)
    obtain rfl := huniq y (Finset.sum_of_isEmpty _)
    exact ⟨_, 0, MaslovSplice.maslovIndex_refl (N.isCurveFamily_curve j) (N.isCurveFamily_curve l)
      (N.transverse j l hjl) y.2,
      ((FarFloer.Signs.isDomain_refl y.2).isWFree_iff hw).2 fun _ => rfl, le_rfl⟩
  · obtain ⟨φ, -, -, -⟩ := hθ.choose_spec.1 top y (htor top) (htor y)
    obtain ⟨ψ, f, hf, hfw⟩ :=
      PointedDiagram.exists_isDomain_apply_w (D := N.pair j l hjl) h φ fun _ => 0
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (N.isCurveFamily_curve j)
      (N.isCurveFamily_curve l) (N.transverse j l hjl) ψ
    refine ⟨ψ, μ, hμ, (hf.isWFree_iff hw).2 hfw, ?_⟩
    have := hidx hμ ((hf _ (hw m) 0).2 (hfw m).symm)
    rw [htop] at this
    omega

include hij hil in
/-- **A top generator over the integers** of a pair in subordinate position: one generator, for some
regular path and some system of orientations, and for all that agree with it near the generator. -/
theorem exists_signedTop (hk : N.k = 1) (m : Fin N.k) (hadm : N.IsAdmissible)
    (hs : HasSubordinatePosition (N.curve j) (N.curve l) (N.w m) 1) :
    ∃ (J₂ : N.PathOn) (top : N.Generator j l) (o₂ : TamedOrientations (N.pair j l hjl)),
      Δ.IsRegularPath 3 j l hjl J₂ ∧ IsSignedTop Δ hjl m J₂ top o₂ := by
  have htc := hasTopClass_of_hasSubordinatePosition (E := N.pair j l hjl) hk (hadm.pair hjl) m hs
  obtain ⟨P₀, hP₀⟩ := (Δ.holdsForGenericPath_isRegularPath (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top hjl).exists_path
  obtain ⟨θ₀, hθ₀⟩ := htc.exists_isTopGenerator_of_isRegularPath hk hadm hP₀
  obtain ⟨t, ht⟩ := exists_isTorsionAt (P := N.pair j l hjl) hk m hθ₀
  obtain ⟨q, π, k₀, em, H, hH⟩ := exists_isOnceCrossed (B := N.pair j l hjl) hk m hs ht
  obtain ⟨T, -, hq, hq', hd, hcl, hch, -, top, htop, huniq⟩ := hH.exists_lensTable hk
  obtain ⟨V, hV, hgen⟩ :=
    exists_nhds_signedTop Δ hij hjl hil hk m hadm htc T hq hq' hd hcl hch htop huniq
  obtain ⟨J₂, hJV, -, h⟩ :=
    (Δ.pairData j l hjl).toNearlySymmetricData.exists_generic_near_complexStructure hgen hV
  obtain ⟨h₂, o₂, h⟩ := h hJV
  exact ⟨J₂, top, o₂, h₂, h⟩

/-- **The chain map of a triple for given systems**: the signed count of the triangles of a regular
family through one generator, if the discs from it cancel. -/
theorem convolve_levelCount_of_isRegularFamily (hk : N.k = 1) (m : Fin N.k) (hadm : N.IsAdmissible)
    {J : Fin n → Fin n → N.PathOn} (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
    {K : N.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K) {top : N.Generator j l}
    {oab : TamedOrientations (N.pair i j hij)} {obc : TamedOrientations (N.pair j l hjl)}
    {oac : TamedOrientations (N.pair i l hil)}
    (hcyc : ∀ y k, signedDiscs (onData Δ hjl obc) (J j l) (N.w m) top y k = 0)
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) {K | IsTamedTriangleFamily
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) K} ∅) :
    (∀ x v r, r < 0 → τ.levelCount (N.w m) K x top v r = 0) ∧
      FlavourLevels.convolve (discCount (range ∘ N.curve i) (range ∘ N.curve j) (N.w m) oab (J i j))
          (fun x v => τ.levelCount (N.w m) K x top v) =
        FlavourLevels.convolve (fun x v => τ.levelCount (N.w m) K x top v)
          (discCount (range ∘ N.curve i) (range ∘ N.curve l) (N.w m) oac (J i l)) := by
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hK' : K ∈ triangleFamilies (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) := by
    obtain ⟨-, T, -, hT⟩ := id hK
    exact ⟨T, hT⟩
  -- the system for triangles on the data
  let τ' := StatementNotions.restrictTriangles (G := ∅) τ
    (fun P (h : (Δ.pairData i j hij).IsPath P) => isTamedPath_of_isPath h)
    (fun P (h : (Δ.pairData j l hjl).IsPath P) => isTamedPath_of_isPath h)
    (fun P (h : (Δ.pairData i l hil).IsPath P) => isTamedPath_of_isPath h)
    (triangleFamilies_subset Δ (J i j) (J j l) (J i l)) fun x hx => absurd hx (notMem_empty x)
  have good := fun {a b : Fin n} (hab : a ≠ b) {P : N.PathOn} (h : Δ.IsRegularPath 3 a b hab P) =>
    FurtherTheory.FloerNaturality.isGoodPath_of_isRegularPath Δ h2 h3 hab (hadm.pair hab) h
  obtain ⟨hends, hleib⟩ := levelEnds_and_signedLeibniz Δ hij hjl hil h2 h3 hK hk m τ' hK'
    (good hij h₁) (good hjl h₂) (good hil h₃) hadm
  have hcount : ∀ x v, τ.levelCount (N.w m) K x top v = signedTriangles τ' K (N.w m) x top v :=
    fun x v => funext fun r => (StatementNotions.signedCount_restrictTriangles τ _ _ _ _ _
      hK' _).symm.trans (levelCount_eq_signedTriangles Δ hij hjl hil h2 h3 h₁ h₂ h₃ hK τ' hk m
        (FurtherProofs.FloerNaturality.hasTriangleAntichain_of_isAdmissible hadm hij hjl hil x top
          v) r)
  refine ⟨fun x v r hr => ?_, ?_⟩
  · rw [hcount]
    exact triangleWeightCount_of_neg hends x top v hr
  · rw [← pairCount_onData Δ hij oab h₁.path, ← pairCount_onData Δ hil oac h₃.path,
      pairCount_eq_signedDiscs Δ hij hk m hadm h2 h3 h₁,
      pairCount_eq_signedDiscs Δ hil hk m hadm h2 h3 h₃]
    simp only [hcount]
    funext x v r
    refine (add_zero _).symm.trans ((congrArg _ (mul_eq_zero_of_right _ ?_).symm).trans
      (hleib x top v r))
    exact finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ =>
      mul_eq_zero_of_left (hcyc y k) _

/-- **The chain map of a triple for given choices**: the signed count of the triangles of a regular
family through one top generator.  At the joined generators `S` the first system is a given one. -/
theorem exists_signedTriangleMap_of_isRegularFamily (hk : N.k = 1) (m : Fin N.k)
    (hadm : N.IsAdmissible) {J : Fin n → Fin n → N.PathOn} (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
    {K : N.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K) {top : N.Generator j l}
    {o₂ : TamedOrientations (N.pair j l hjl)} (htop : IsSignedTop Δ hjl m (J j l) top o₂)
    (o₁ : TamedOrientations (N.pair i j hij)) {S : Set (N.Generator i j)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, Nonempty (Cls (N.curve i) (N.curve j) x y)) :
    ∃ (oab : TamedOrientations (N.pair i j hij)) (obc : TamedOrientations (N.pair j l hjl))
      (oac : TamedOrientations (N.pair i l hil))
      (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) {K | IsTamedTriangleFamily
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) K} ∅),
      (∀ ⦃x y : N.Generator i j⦄ (φ : Cls (N.curve i) (N.curve j) x y), y ∈ S →
        HasSignRatio o₁ oab φ 1) ∧
      IsIntegralTopGenerator (range ∘ N.curve j) (range ∘ N.curve l) (N.w m) Δ.marked
        (V := Δ.nearDiagonal) (g := Δ.metric) (onData Δ hjl obc) (J j l)
        (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) ∧
      (∀ x v r, r < 0 → τ.levelCount (N.w m) K x top v r = 0) ∧
      FlavourLevels.convolve (discCount (range ∘ N.curve i) (range ∘ N.curve j) (N.w m) oab (J i j))
          (fun x v => τ.levelCount (N.w m) K x top v) =
        FlavourLevels.convolve (fun x v => τ.levelCount (N.w m) K x top v)
          (discCount (range ∘ N.curve i) (range ∘ N.curve l) (N.w m) oac (J i l)) := by
  obtain ⟨oab, obc, oac, hab, hbc, hτ⟩ := exists_systems_at hk hij hjl hil o₁ o₂ hS top
  obtain ⟨hθ, hcyc⟩ := htop obc fun y φ => hbc φ ⟨φ⟩
  obtain ⟨τ⟩ := hτ _ (isTamedPath_of_isPath (A := Δ.pairData i j hij) h₁.path) _
    (isTamedPath_of_isPath (A := Δ.pairData j l hjl) h₂.path) (J i l) ∅ subsingleton_empty
  exact ⟨oab, obc, oac, τ, hab, hθ,
    convolve_levelCount_of_isRegularFamily Δ hij hjl hil hk m hadm h₁ h₂ h₃ hK hcyc τ⟩

section Entries

variable {𝒥ij 𝒥jl 𝒥il : Set N.PathOn}
  {oij : CoherentOrientation 𝒥ij (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {ojl : CoherentOrientation 𝒥jl (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oil : CoherentOrientation 𝒥il (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {𝒦 : Set N.FamilyOn} {P : Set (N.Generator i j)} {J : Fin n → Fin n → N.PathOn} {K : N.FamilyOn}
  {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A signed count of the triangles that miss the basepoint is zero if there are none. -/
theorem exists_triangle_of_levelCount_ne_zero {Jij Jjl Jil : N.PathOn}
    (τ : TriangleOrientation oij ojl oil Jij Jjl Jil 𝒦 P) (z : N.Surface)
    (h : τ.levelCount z K x y v 0 ≠ 0) :
    ∃ ψ : N.TriClass x y v,
      IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0 ∧
        IsTriangleMultiplicity z ψ 0 ∧ (triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ).Nonempty := by
  by_contra! hE
  refine h (finsum_eq_zero_of_forall_eq_zero fun ψ => ?_)
  split_ifs with hψ
  · rw [hE ψ ((hψ.1 0).2 rfl) ((hψ.2 0).2 rfl), finsum_mem_empty]
  · rfl

include hij hjl hil in
/-- A signed count of the triangles that miss the basepoint is a unit if there is one. -/
theorem isUnit_levelCount (hk : N.k = 1) (m : Fin N.k)
    (τ : TriangleOrientation oij ojl oil (J i j) (J j l) (J i l) 𝒦 P)
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K) (hK' : K ∈ 𝒦)
    (h : {u | ∃ ψ : N.TriClass x y v, IsTriangleMultiplicity (N.w m) ψ 0 ∧
      (∀ μ, IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ}.ncard = 1) :
    IsUnit (τ.levelCount (N.w m) K x y v 0) := by
  classical
  have key : ∀ P : N.TriClass x y v → Prop,
      (∀ ψ, P ψ → IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0) →
      {u | ∃ ψ, P ψ ∧ u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ}.ncard = 1 →
      IsUnit (τ.signedCount K x y v P) := fun P hP h => by
    refine FarFloer.Signs.isUnit_finsum_of_ncard_eq_one (fun ψ ψ' u hu hu' => ?_)
      ((congrArg ncard (ext fun u => ?_)).trans h) fun ψ hψ u hu =>
        FarFloer.Signs.triangleSign_eq_one_or τ
          (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil (by norm_num)
            ENNReal.ofNat_ne_top h₁ h₂ h₃ hK τ hK' (hP ψ hψ) hu)
    · obtain ⟨_, rfl, -⟩ := hu
      obtain ⟨_, rfl, -⟩ := hu'
      rfl
    · simp only [mem_iUnion₂, mem_ofPred_eq, exists_prop]
  have : Subsingleton (Fin N.k) := by rw [hk]; infer_instance
  refine key _ (fun ψ hψ => (hψ.1 0).2 rfl) ((congrArg ncard (ext fun u => exists_congr fun ψ =>
    ⟨fun h => ⟨(h.1.2 0).2 rfl, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, N.isWFreeTriangle_of_zero
      (fun r => by rw [Subsingleton.elim r m]; exact h.1) m⟩, h.2.2⟩⟩)).trans h)

end Entries

end Supplements.ContactIndependence

end
