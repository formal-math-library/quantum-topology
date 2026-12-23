/-
Small Seifert fibrations read on smooth Seifert blocks.
-/
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.SeifertThree.Blocks
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration
import Canon.Lemmas.Manifold3.SeifertFibred.MatchedTubes
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Smoothing
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Topology.SphereReflectionIsotopy
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Cases
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.FibrePreserving
import Canon.Manifold3.SeifertInvariants.Proofs.SphericalChirality

/-!
# Small Seifert fibrations on Seifert blocks

A closed oriented manifold is homeomorphic to a smooth one with the same orientation. If it has a
small fibration, the smooth one carries Seifert blocks whose orbit fibration is the image of the
given one, and a homeomorphism becomes a diffeomorphism after an isotopy. So the search for a
fibre whose image is isotopic to a fibre of the same index may be made for diffeomorphisms of
manifolds with blocks.

## Main results

* `Manifold3.SeifertIsotopy.exists_smoothModel`
* `Manifold3.SeifertFibration.HasInvariants.exists_blocks_model`
* `Manifold3.SeifertFibration.exists_isotopic_image_core_of_blocks`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A closed oriented manifold of class `C¹` is homeomorphic, with its orientation, to a smooth
one in the lowest universe. -/
theorem exists_smoothModel {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N) (e : M ≃ₜ N),
      o.HomeomorphPreserves oN e := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hor : Canon.IsOrientableManifold 3 M :=
    Canon.isOrientableManifold_of_manifoldOrientation o.toOther
  obtain ⟨X, _, ⟨e₁⟩⟩ := hor.1.exists_homeomorph_type
  have := e₁.compactSpace
  let j : (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) → X := fun z =>
    absurd z.2 (notMem_empty _)
  have : IsEmpty (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun z => absurd z.2 (notMem_empty _)⟩
  obtain ⟨N, h, -⟩ := Canon.exists_closedOrientedManifold_extending (hor.of_homeomorph e₁)
    (Canon.manifoldBoundary_eq_empty_iff.2 (by
      rw [← Canon.image_manifoldInterior e₁, Canon.manifoldInterior_eq_univ_of_chartedSpace,
        image_univ_of_surjective e₁.surjective])) (j := j)
    (.of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 isEmptyElim) isEmptyElim
      fun s _ => by rw [eq_empty_of_isEmpty s]; simp) isCompact_empty
  let e : M ≃ₜ N.carrier := e₁.trans h
  have := e.compactSpace
  have : ConnectedSpace N.carrier := e.surjective.connectedSpace e.continuous
  have : T2Space N.carrier := e.t2Space
  rcases NormalSurfaces.SeifertClass.preserving_or_neg o.toOther N.orientation e with he | he
  · exact ⟨N.carrier, inferInstance, ‹_›, ‹_›, ‹_›, inferInstance, inferInstance,
      Manifold.Orientation.ofOther N.orientation, e,
      (o.homeomorphPreserves_toOther_iff _ e).1 (by simpa using he)⟩
  · exact ⟨N.carrier, inferInstance, ‹_›, ‹_›, ‹_›, inferInstance, inferInstance,
      -Manifold.Orientation.ofOther N.orientation, e,
      (o.homeomorphPreserves_toOther_iff _ e).1 (by simpa using he)⟩

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertFibration

/-- If `x y` is `± 1` modulo `q` and so is `x`, then so is `y`. -/
theorem dvd_sub_or_add_of_mul {q x y : ℤ} (hxy : q ∣ x * y - 1 ∨ q ∣ x * y + 1)
    (hx : q ∣ x - 1 ∨ q ∣ x + 1) : q ∣ y - 1 ∨ q ∣ y + 1 := by
  rcases hx with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases hxy with ⟨l, hl⟩ | ⟨l, hl⟩
  · exact .inl ⟨l - k * y, by linear_combination hl - y * hk⟩
  · exact .inr ⟨l - k * y, by linear_combination hl - y * hk⟩
  · exact .inr ⟨k * y - l, by linear_combination y * hk - hl⟩
  · exact .inl ⟨k * y - l, by linear_combination y * hk - hl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Being exceptional is carried along positive homeomorphisms. -/
theorem not_hasExceptionalSymbol_of_homeomorph {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    {oN : Manifold.Orientation (𝓡 3) N} {e : M ≃ₜ N} (he : o.HomeomorphPreserves oN e)
    (hX : ¬HasExceptionalSymbol o) : ¬HasExceptionalSymbol oN := by
  rintro ⟨T, J, hJ, hT, hexc⟩
  refine hX ⟨T.map e.symm, J, hJ, hT.of_homeomorph e.symm (fun x y => ?_) ?_, hexc⟩
  · show T.fibres x y ↔ T.fibres (e.symm.symm (e.symm x)) (e.symm.symm (e.symm y))
    simp
  · exact he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint

/-- **A small fibration on Seifert blocks.** A manifold with a small fibration, not excluded and
not exceptional, is homeomorphic, with its orientation, to a smooth one with Seifert blocks of
multiplicities at least two, only the first of which may be two, the first with a unit residue
if one has, such that the homeomorphism carries the fibres to the orbits. -/
theorem HasInvariants.exists_blocks_model (hX : ¬HasExceptionalSymbol o) {S : SeifertFibration M}
    {I : SeifertSymbol} (hS : S.HasInvariants o I) (hsmall : I.IsSmallBase)
    (he : ¬I.IsIsotopyExcluded) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N) (α β a b : Fin 3 → ℤ)
      (B : SeifertBlocks oN α β a b) (hβ : ∀ i, 0 < β i) (e : M ≃ₜ N),
      (∀ i, 2 ≤ β i) ∧ (∀ i, i ≠ 0 → 3 ≤ β i) ∧
        (∀ j, (β j ∣ b j - 1 ∨ β j ∣ b j + 1) → (β 0 ∣ b 0 - 1 ∨ β 0 ∣ b 0 + 1)) ∧
        o.HomeomorphPreserves oN e ∧ ¬HasExceptionalSymbol oN ∧
        (B.fibration hβ).HasInvariants oN I ∧
        ∀ x y, S.fibres x y ↔ (B.fibration hβ).fibres (e x) (e y) := by
  obtain ⟨ho, hg, hc, -⟩ := hsmall
  obtain ⟨N, _, _, _, _, _, _, oN, h, hpres⟩ := SeifertIsotopy.exists_smoothModel o
  have hfib : ∀ x y, S.fibres x y ↔ (S.map h).fibres (h x) (h y) := fun x y => by
    show _ ↔ S.fibres (h.symm (h x)) (h.symm (h y))
    simp
  have hXN := not_hasExceptionalSymbol_of_homeomorph hpres hX
  have hT : (S.map h).HasInvariants oN I := hS.of_homeomorph h hfib hpres
  set T := S.map h
  obtain ⟨hB, r, V, σ, β₀, hV, hpos, hσ, hβσ, -, hpairs⟩ := id hT
  rw [if_pos ho, hg] at hB
  obtain rfl : r = 3 := by simpa [hpairs] using hc
  have := T.t2Space_fibreSpace
  obtain ⟨_⟩ := T.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient T.fibres) :=
    T.fibreMk_surjective.connectedSpace T.continuous_fibreMk
  have hbase : Nonempty (Quotient T.fibres ≃ₜ OnePoint ℂ) :=
    Surface.nonempty_homeomorph_of_closedType (b := true) (by simpa using hB)
      (by simpa using Surface.isOfType_onePoint_complex)
  obtain ⟨h₀⟩ := hbase
  -- the first fibre has multiplicity two, or a unit index if one has
  let U : Fin 3 → Prop := fun i =>
    ((V i.succ).α : ℤ) ∣ β₀ i.succ - 1 ∨ ((V i.succ).α : ℤ) ∣ β₀ i.succ + 1
  obtain ⟨i₀, hi₀, hU⟩ : ∃ i₀ : Fin 3, (∀ i, i ≠ i₀ → 3 ≤ (V i.succ).α) ∧
      ((V i₀.succ).α = 2 ∨ ∀ i, U i → U i₀) := by
    by_cases htwo : ∃ i₀ : Fin 3, (V i₀.succ).α = 2
    swap
    · have h3 : ∀ i : Fin 3, 3 ≤ (V i.succ).α := fun i => by
        have h2 := hV.2.2.1 i
        have hne : (V i.succ).α ≠ 2 := fun h => htwo ⟨i, h⟩
        omega
      by_cases hU : ∃ i, U i
      · obtain ⟨i₀, hi⟩ := hU
        exact ⟨i₀, fun i _ => h3 i, .inr fun _ _ => hi⟩
      · exact ⟨0, fun i _ => h3 i, .inr fun i hi => absurd ⟨i, hi⟩ hU⟩
    obtain ⟨i, hi⟩ := htwo
    refine ⟨i, ?_, .inl hi⟩
    by_contra hall
    push Not at hall
    obtain ⟨j, hij, hj⟩ := hall
    have hi' := hV.2.2.1 i
    have hj' := hV.2.2.1 j
    refine he (Or.inr (Or.inl ⟨ho, hg, hc, ?_⟩))
    rw [hpairs, Multiset.map_map, Multiset.count_map]
    refine le_trans ?_ (Finset.card_le_card (s := {i, j}) fun k hk => Finset.mem_filter.2
      ⟨Finset.mem_univ k, ?_⟩)
    · rw [Finset.card_pair hij.symm]
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · simp; omega
      · rw [Finset.mem_singleton.1 hk]; simp; omega
  set π := Equiv.swap (0 : Fin 3) i₀
  set x : Fin 3 → Quotient T.fibres := fun k => T.fibreMk (V (π k).succ).centre
  have hx : Injective x :=
    hV.injective_centre.comp ((Fin.succ_injective 3).comp π.injective)
  obtain ⟨r, hr, htube⟩ := T.exists_isSeifertManifold_of_three oN h₀ hx fun y hy => by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, y = T.fibreMk (V i.succ).centre := by
      simpa [hV.mem_regularPart_iff] using hy
    exact ⟨π.symm i, by simp [x, hi]⟩
  have hden : ∀ k, (r k).den = (V (π k).succ).α := fun k => by
    obtain ⟨p, φ, hφ, hφx, -⟩ := htube k
    obtain ⟨c, hc', hcφ, -⟩ := hφ.exists_chart
    obtain ⟨j, hj, hj0⟩ := (V (π k).succ).exists_isTubeChart
    refine IsTubeChart.multiplicity_eq ⟨hφ, hc', hcφ⟩ hj ?_
    rw [hj0]
    exact Eq.trans (by rw [← hcφ]; simp [tubeProj, hφ.ne_zero]) hφx
  obtain ⟨α, a, b, ⟨B⟩, hα⟩ := exists_seifertBlocks_of_isSeifertManifold oN r hr
  have hβ : ∀ k, (0 : ℤ) < (r k).den := fun k => by exact_mod_cast (r k).pos
  have hβ2 : ∀ k, (2 : ℤ) ≤ (r k).den := fun k => by
    exact_mod_cast (hden k).symm ▸ hV.2.2.1 (π k)
  have hβ3 : ∀ k, k ≠ 0 → (3 : ℤ) ≤ (r k).den := fun k hk => by
    exact_mod_cast (hden k).symm ▸ hi₀ (π k) fun h =>
      hk (π.injective (h.trans (Equiv.swap_apply_left (0 : Fin 3) i₀).symm))
  -- the residue of a block is a unit exactly when the index of its fibre is
  obtain ⟨s, hs, hidx⟩ := exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβσ
  have hres : ∀ k, (((r k).den : ℤ) ∣ b k - 1 ∨ ((r k).den : ℤ) ∣ b k + 1) ↔ U (π k) := fun k => by
    obtain ⟨p, φ, hφ, hφx, hnum⟩ := htube k
    obtain ⟨c, hc', hcφ, -⟩ := hφ.exists_chart
    have hch : T.IsTubeChart p (r k).den φ c := ⟨hφ, hc', hcφ⟩
    have hd : T.HasIndex oN s (c 0) (-β₀ (π k).succ) := by
      convert hidx (π k).succ using 1
      exact Eq.trans (by rw [← hcφ]; simp [tubeProj, hφ.ne_zero]) hφx
    have hprod : ((r k).den : ℤ) ∣ β₀ (π k).succ * p - 1 ∨
        ((r k).den : ℤ) ∣ β₀ (π k).succ * p + 1 := by
      rcases forall_isPositiveAt_or_invTorus oN hch.isTube.isOpenEmbedding with hp | hp
      · obtain ⟨n, hn⟩ := hch.exists_det_index (hp _) hs hd
        exact .inl ⟨-n, by linarith⟩
      · obtain ⟨n, hn⟩ := hch.inv.exists_det_index (hp _) hs hd
        exact .inr ⟨n, by linarith⟩
    have hdet : ((r k).den : ℤ) ∣ α k * b k - 1 := ⟨a k, by linarith [B.det k]⟩
    simp only [U, ← hden k]
    have hnum' : ((r k).den : ℤ) ∣ α k * p - 1 ∨ ((r k).den : ℤ) ∣ α k * p + 1 := by
      rcases hα k with h | h <;> rw [h]
      · exact hnum
      · rw [neg_mul]
        exact hnum.symm.imp
          (fun ⟨n, hn⟩ => ⟨-n, by linarith⟩) fun ⟨n, hn⟩ => ⟨-n, by linarith⟩
    constructor <;> intro h
    · exact dvd_sub_or_add_of_mul (mul_comm (β₀ _) p ▸ hprod) <| dvd_sub_or_add_of_mul hnum' <|
        dvd_sub_or_add_of_mul (.inl (mul_comm (α k) (b k) ▸ hdet)) h
    · exact dvd_sub_or_add_of_mul (.inl hdet) <| dvd_sub_or_add_of_mul
        (mul_comm (α k) p ▸ hnum') <| dvd_sub_or_add_of_mul hprod h
  have hres0 : ∀ j, (((r j).den : ℤ) ∣ b j - 1 ∨ ((r j).den : ℤ) ∣ b j + 1) →
      (((r 0).den : ℤ) ∣ b 0 - 1 ∨ ((r 0).den : ℤ) ∣ b 0 + 1) := fun j hj => by
    rcases hU with h2 | hU
    · have hd0 : ((r 0).den : ℤ) = 2 := by
        rw [hden, show π 0 = i₀ from Equiv.swap_apply_left _ _, h2]
        norm_num
      rcases Int.emod_two_eq_zero_or_one (b 0) with h | h
      · obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h
        have hdet := B.det 0
        rw [hd0, hm] at hdet
        have : 2 * (α 0 * m - a 0) = 1 := by linarith
        omega
      · exact .inl (by rw [hd0]; omega)
    · exact (hres 0).2 ((show π 0 = i₀ from Equiv.swap_apply_left _ _) ▸ hU _ ((hres j).1 hj))
  obtain ⟨g, hg', hgfib⟩ :=
    exists_fibrewise_homeomorph_of_not_exceptional hXN T (B.fibration hβ)
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oN, α, _, a, b, B, hβ, h.trans g, hβ2, hβ3,
    hres0,
    hpres.trans_of_isInteriorPoint hg' fun x _ => BoundarylessManifold.isInteriorPoint, hXN,
    hT.of_homeomorph g hgfib hg', fun x y => (hfib x y).trans (hgfib _ _)⟩

/-- Conjugation carries isotopies to the identity over. -/
theorem isotopicThrough_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {k : Y ≃ₜ Y} (hk : Homeomorph.IsotopicThrough ⊤ k 1) :
    Homeomorph.IsotopicThrough ⊤ ((e.trans k).trans e.symm) 1 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hk
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => e.symm (F (p.1, e p.2)), by fun_prop⟩,
    fun x => ?_, fun x => ?_, fun t => ?_⟩
  · simp [h0]
  · simp [h1]
  · obtain ⟨q, -, hq⟩ := hF t
    exact ⟨(e.trans q).trans e.symm, Subgroup.mem_top _, fun x => by simp [hq]⟩

/-- **Reduction to diffeomorphisms of Seifert blocks.** If a positive diffeomorphism of a
manifold with small blocks always sends some fibre to an isotopic copy of a fibre of the same
index, then so does a positive homeomorphism of a manifold with a small fibration. -/
theorem exists_isotopic_image_core_of_blocks
    (hblocks : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oN : Manifold.Orientation (𝓡 3) N) (α β a b : Fin 3 → ℤ)
      (B : SeifertBlocks oN α β a b) (hβ : ∀ i, 0 < β i) (I : SeifertSymbol),
      (∀ i, 2 ≤ β i) → (∀ i, i ≠ 0 → 3 ≤ β i) →
      (∀ j, (β j ∣ b j - 1 ∨ β j ∣ b j + 1) → (β 0 ∣ b 0 - 1 ∨ β 0 ∣ b 0 + 1)) →
      ¬HasExceptionalSymbol oN → I.IsNormalised →
      (B.fibration hβ).HasInvariants oN I → I.IsSmallBase → ¬I.IsIsotopyExcluded →
      ∀ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, oN.Preserves oN Φ →
        ∃ V W : (B.fibration hβ).FibredTube, V.α = W.α ∧ ∃ k : N ≃ₜ N,
          Homeomorph.IsotopicThrough ⊤ k 1 ∧ k '' (Φ '' V.core) = W.core)
    (hX : ¬HasExceptionalSymbol o) {S : SeifertFibration M} {I : SeifertSymbol}
    (hI : I.IsNormalised) (hS : S.HasInvariants o I) (hsmall : I.IsSmallBase)
    (he : ¬I.IsIsotopyExcluded) (f : M ≃ₜ M) (hf : o.HomeomorphPreserves o f) :
    ∃ V W : S.FibredTube, V.α = W.α ∧ ∃ k : M ≃ₜ M,
      Homeomorph.IsotopicThrough ⊤ k 1 ∧ k '' (f '' V.core) = W.core := by
  obtain ⟨N, _, _, _, _, _, _, oN, α, β, a, b, B, hβ, e, hβ2, hβ3, hres, hpres, hXN, hB, hfib⟩ :=
    hS.exists_blocks_model hX hsmall he
  have hpres' : oN.HomeomorphPreserves o e.symm :=
    hpres.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint
  set F : N ≃ₜ N := (e.symm.trans f).trans e
  have hF : oN.HomeomorphPreserves oN F :=
    (hpres'.trans_of_isInteriorPoint hf fun x _ => BoundarylessManifold.isInteriorPoint)
      |>.trans_of_isInteriorPoint hpres fun x _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨Φ, hΦ⟩ := SimplyConnectedFour.exists_diffeomorph_isotopicB F
  obtain ⟨V, W, hVW, k, hk, himg⟩ := hblocks N oN α β a b B hβ I hβ2 hβ3 hres hXN hI hB hsmall he Φ
    (SimplyConnectedFour.preserves_of_isotopicB Φ hF hΦ)
  set d : N ≃ₜ N := k * (Φ.toHomeomorph * F⁻¹) with hd
  have hd1 : Homeomorph.IsotopicThrough ⊤ d 1 := by
    have h1 : Homeomorph.IsotopicThrough ⊤ (Φ.toHomeomorph * F⁻¹) 1 := by
      simpa using ((Sphere.isotopicThrough_top_iff).2 hΦ).mul
        (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top F⁻¹))
    exact hk.mul_one h1
  have hback : ∀ x y, (B.fibration hβ).fibres x y ↔ S.fibres (e.symm x) (e.symm y) :=
    fun x y => by simp [hfib]
  refine ⟨V.map e.symm hback, W.map e.symm hback, hVW, (e.trans d).trans e.symm,
    isotopicThrough_conj e hd1, ?_⟩
  rw [FibredTube.core_map, FibredTube.core_map, ← himg]
  simp only [image_image]
  refine image_congr fun x _ => ?_
  simp [hd, F]

end Manifold3.SeifertFibration

end
